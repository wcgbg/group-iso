import GroupIso.Deg2.W6Cl.ShiftAlg
import GroupIso.Deg2.W6Cl.Bridge
import GroupIso.Deg2.W5Cl.Rhat
import GroupIso.Deg2.W5Cl.FixedData

/-!
# The scalar-shift tuples in odd characteristic: decoding

Decoding lemmas for the list algorithm of `W6Cl/ShiftAlg.lean`, over a prime `P`:

* `cvec_lmulMat`: `lmulMat` is the prime-field matrix of left multiplication by a matrix over the
  summand field, in the power-basis coordinates `cvec`;
* `semEq_iff`: the prime-field scalar-shift equation of a summand (`SemEq`, `W6Cl/Bridge.lean`)
  holds exactly when the decoded residual `N U' - (W' + M') N` of the algorithm vanishes.
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

variable {P : ℕ} [hP : Fact P.Prime]

local notation "M[" n "] " A => decMat (decFp P) n n A

/-! ### Casting coordinates -/

/-- A vector indexed by `Fin D` read on `Fin n`, for `D = n`. -/
def castv {D n : ℕ} (h : D = n) (w : Fin D → ZMod P) : Fin n → ZMod P :=
  fun r => w (Fin.cast h.symm r)

omit hP in
theorem castv_injective {D n : ℕ} (h : D = n) : Function.Injective (castv (P := P) h) := by
  intro w w' hw
  funext r
  have := congrFun hw (Fin.cast h r)
  simpa [castv] using this

omit hP in
theorem decMat_cast_mulVec {m D n : ℕ} (h : D = n) (A : FMat) (w : Fin D → ZMod P) :
    decMat (decFp P) m n A *ᵥ castv h w = decMat (decFp P) m D A *ᵥ w := by
  subst h; rfl

omit hP in
theorem castv_decMat_mulVec {D n : ℕ} (h : D = n) (A : FMat) (w : Fin D → ZMod P) :
    castv h ((M[D] A) *ᵥ w) = decMat (decFp P) n D A *ᵥ w := by
  subst h; rfl

theorem cast_md_of_eq {q : ℕ} (h : q = P) (e : ℕ) : ((md q e : ℕ) : ZMod P) = e := by
  subst h; exact cast_md e

/-! ### The field of a summand -/

section Field

variable {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = P)
include hp

/-- The prime field into the summand field. -/
def iota : ZMod P →+* S.L :=
  (algebraMap (ZMod S.field.p) S.L).comp (ZMod.castHom (by rw [hp]) (ZMod S.field.p))

theorem iota_apply (z : ZMod P) : iota hp z = (((z.val : ℕ) : ZMod S.field.p) : S.L) := by
  simp only [iota, RingHom.comp_apply, ZMod.castHom_apply]
  rw [ZMod.cast_eq_val]
  rfl

theorem cvec_iota (a : ℕ) (w : Fin (a * S.field.deg) → ZMod P) (x : Fin a) :
    cvec P S a w x = ∑ t : Fin S.field.deg, iota hp (w (finProdFinEquiv (x, t))) *
      AdjoinRoot.root S.field.toPoly ^ (t : ℕ) := by
  simp only [cvec, iota_apply]

omit hp in
/-- A field element in normal form, by its coefficients. -/
theorem dec_eq_coef (e : FElt) (he : e.length = S.field.deg) :
    S.field.dec e = ∑ t : Fin S.field.deg, ((e.getD t 0 : ZMod S.field.p) : S.L) *
      AdjoinRoot.root S.field.toPoly ^ (t : ℕ) := by
  unfold FieldPres.dec
  rw [← Fin.sum_congr' _ he]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.val_cast]
  rw [List.getD_eq_getElem _ _ t.2]
  rfl

omit hP hp in
theorem length_mulE (a b : FElt) : (MTC.Alg.mulE S.field a b).length = S.field.deg := by
  unfold MTC.Alg.mulE
  suffices h : ∀ (l : List ℕ) (r : FElt), r.length = S.field.deg →
      (l.foldl (MTC.Alg.mulStep S.field (MTC.Alg.rd S.field b)) r).length = S.field.deg from
    h _ _ (MTC.Alg.length_rd (F := S.field) _)
  intro l
  induction l with
  | nil => intro r h; exact h
  | cons c l ih => intro r _; exact ih _ (MTC.Alg.length_rd (F := S.field) _)

omit hp in
theorem dec_thetaPow (t : ℕ) :
    S.field.dec (thetaPow t) = AdjoinRoot.root S.field.toPoly ^ t := by
  unfold FieldPres.dec thetaPow
  have hl : (List.replicate t 0 ++ [1]).length = t + 1 := by simp
  set f : Fin (t + 1) → S.L := fun j => (((List.replicate t 0 ++ [1]).getD j 0 : ZMod S.field.p) :
    S.L) * AdjoinRoot.root S.field.toPoly ^ (j : ℕ)
  calc _ = ∑ i : Fin (List.replicate t 0 ++ [1]).length, f (Fin.cast hl i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [f, Fin.val_cast]
        rw [List.getD_eq_getElem _ _ i.2]
        rfl
    _ = ∑ j : Fin (t + 1), f j := Fin.sum_congr' f hl
    _ = _ := by
        rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero]
        · simp [f]
        · intro i _
          simp only [f, Fin.val_castSucc]
          rw [List.getD_append _ _ _ _ (by simp)]
          simp

theorem iota_natCast (n : ℕ) : iota hp (n : ZMod P) = (n : S.L) := map_natCast _ n

include hV in
/-- **Left multiplication in coordinates**: `lmulMat` is the prime-field matrix of
`v ↦ A v` on `L^a` in the power-basis coordinates `cvec`. -/
theorem cvec_lmulMat {a D : ℕ} (hD : D = a * S.field.deg) (A : FMat) (w : Fin D → ZMod P) :
    cvec P S a (castv hD ((M[D] (lmulMat S.field.p S.field.poly D (degL S) A)) *ᵥ w)) =
      decMat S.field.dec a a A *ᵥ cvec P S a (castv hD w) := by
  have hF : (⟨S.field.p, S.field.poly⟩ : FieldPres) = S.field := rfl
  have hsumD : ∀ G : Fin D → S.L, ∑ c, G c =
      ∑ y : Fin a, ∑ t' : Fin S.field.deg, G (Fin.cast hD.symm (finProdFinEquiv (y, t'))) := by
    intro G
    rw [← Fin.sum_congr' G hD.symm]
    exact sum_fpf (m := a) (n := S.field.deg) (fun i => G (Fin.cast hD.symm i))
  have hent : ∀ (x y : Fin a) (t t' : Fin S.field.deg),
      (M[D] (lmulMat S.field.p S.field.poly D (degL S) A)) (Fin.cast hD.symm (finProdFinEquiv (x, t)))
        (Fin.cast hD.symm (finProdFinEquiv (y, t'))) =
      (((MTC.Alg.mulE S.field (ent A x y) (thetaPow t')).getD t 0 : ℕ) : ZMod P) := by
    intro x y t t'
    have hr := (Fin.cast hD.symm (finProdFinEquiv (x, t))).2
    have hc := (Fin.cast hD.symm (finProdFinEquiv (y, t'))).2
    simp only [decMat, lmulMat]
    rw [getD_map_range _ _ hr, getD_map_range _ _ hc, decFp_singleton, lmulEnt,
      cast_md_of_eq hp]
    simp only [Fin.val_cast, finProdFinEquiv_apply_val]
    have h1 : ∀ (u : ℕ) (v : Fin S.field.deg), (v + S.field.deg * u) / degL S = u := by
      intro u v
      show (v + S.field.deg * u) / S.field.deg = u
      rw [Nat.add_mul_div_left _ _ (by have := v.2; omega), Nat.div_eq_of_lt v.2, zero_add]
    have h2 : ∀ (u : ℕ) (v : Fin S.field.deg), (v + S.field.deg * u) % degL S = v := by
      intro u v
      show (v + S.field.deg * u) % S.field.deg = v
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
    rw [h1, h1, h2, h2, hF]
  set wv : Fin a → Fin S.field.deg → S.L := fun y t' =>
    iota hp (w (Fin.cast hD.symm (finProdFinEquiv (y, t'))))
  set co : Fin a → Fin a → Fin S.field.deg → Fin S.field.deg → S.L := fun x y t t' =>
    (((MTC.Alg.mulE S.field (ent A x y) (thetaPow t')).getD t 0 : ℕ) : S.L)
  have hco : ∀ (x y : Fin a) (t' : Fin S.field.deg),
      ∑ t : Fin S.field.deg, co x y t t' * AdjoinRoot.root S.field.toPoly ^ (t : ℕ) =
        S.field.dec (ent A x y) * AdjoinRoot.root S.field.toPoly ^ (t' : ℕ) := by
    intro x y t'
    rw [← dec_thetaPow (S := S), ← MTC.Alg.dec_mulE hV, dec_eq_coef _ (length_mulE _ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [co, map_natCast]
  funext x
  calc cvec P S a (castv hD ((M[D] (lmulMat S.field.p S.field.poly D (degL S) A)) *ᵥ w)) x
      = ∑ t : Fin S.field.deg, (∑ y : Fin a, ∑ t' : Fin S.field.deg, co x y t t' * wv y t') *
          AdjoinRoot.root S.field.toPoly ^ (t : ℕ) := by
        rw [cvec_iota hp]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        simp only [castv, mulVec, dotProduct]
        rw [map_sum, hsumD]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t' _ => ?_
        rw [map_mul, hent, iota_natCast]
    _ = ∑ y : Fin a, ∑ t' : Fin S.field.deg, wv y t' *
          (S.field.dec (ent A x y) * AdjoinRoot.root S.field.toPoly ^ (t' : ℕ)) := by
        simp_rw [← hco, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = (decMat S.field.dec a a A *ᵥ cvec P S a (castv hD w)) x := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [cvec_iota hp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        simp only [wv, castv, decMat, ent]
        ring

end Field

/-! ### The equation of a summand -/

section Summand

variable {R : ReprRedInst} [hR : Fact R.p.Prime] {S : SumPres} (hV : S.field.Valid)
  (hp : S.field.p = R.p) {i : ℕ} {δ : Bool} {ρ : R.grp →* GL (Fin S.a) S.L}
  (hB : R.BasicOK S.field S.a (some (i, δ)) S.coord₁ ρ)

local notation "MD[" A "]" => decMat (decFp R.p) (R.d i) (R.d i) A

include hV hp hB

theorem coordD_isUnit : IsUnit (MD[S.coord₁]) := by
  have hD := dim_eq_of_basicOK hV hp hB
  obtain ⟨-, hbij, -⟩ := hB
  rw [← mulVec_injective_iff_isUnit]
  intro v v' h
  apply hbij.1
  simp only [presCoord_eq, ← castv_decMat_mulVec hD]
  rw [h]

/-- The coordinates `P = presCoord E` through the `D × D` matrix `E`. -/
theorem presCoord_eq_castv (v : Fin (R.d i) → ZMod R.p) :
    presCoord S.field S.a S.coord₁ v =
      cvec R.p S S.a (castv (dim_eq_of_basicOK hV hp hB) (MD[S.coord₁] *ᵥ v)) := by
  rw [presCoord_eq, castv_decMat_mulVec]

/-- **The equation matrix carries the multiplication**: `P (uMat A · v) = A · P v`. -/
theorem presCoord_uMat (A : FMat) (v : Fin (R.d i) → ZMod R.p) :
    presCoord S.field S.a S.coord₁ (MD[uMat R.p (R.d i) S A] *ᵥ v) =
      decMat S.field.dec S.a S.a A *ᵥ presCoord S.field S.a S.coord₁ v := by
  have hD := dim_eq_of_basicOK hV hp hB
  have hE := coordD_isUnit hV hp hB
  have hinv : MD[matInvP R.p (R.d i) S.coord₁] = (MD[S.coord₁])⁻¹ :=
    decMat_matInvP _ _ (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hE))
  rw [uMat, decMat_matMulP, decMat_matMulP, hinv, presCoord_eq_castv hV hp hB,
    presCoord_eq_castv hV hp hB, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec (M := MD[S.coord₁]), mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hE),
    one_mulVec]
  exact cvec_lmulMat hV hp hD A _

omit hV hB in
theorem presCoord_add (v w : Fin (R.d i) → ZMod R.p) :
    presCoord S.field S.a S.coord₁ (v + w) =
      presCoord S.field S.a S.coord₁ v + presCoord S.field S.a S.coord₁ w :=
  (presHom S.field hp S.a (R.d i) S.coord₁).map_add v w

omit hV hp hB in
theorem trIf_decode (A : FMat) :
    MD[trIf R.p (R.d i) δ A] = if δ then (MD[A])ᵀ else MD[A] := by
  unfold trIf
  split_ifs
  · exact transL_decode _ _
  · rfl

/-- **The prime-field scalar-shift equation of a summand, in matrices**: `SemEq` holds exactly when
`N U' = (W' + M') N` for the equation matrices of the algorithm (transposed for a dual module). -/
theorem semEq_iff (X Y Lm : FMat) {l : S.L} (hl : decMat S.field.dec S.a S.a Lm = l • 1)
    (N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) :
    SemEq R S.field S.a S.coord₁ i δ (decMat S.field.dec S.a S.a X) (decMat S.field.dec S.a S.a Y)
        N l ↔
      N * MD[trIf R.p (R.d i) δ (uMat R.p (R.d i) S X)] =
        (MD[trIf R.p (R.d i) δ (uMat R.p (R.d i) S Y)] +
          MD[trIf R.p (R.d i) δ (uMat R.p (R.d i) S Lm)]) * N := by
  have hinj : Function.Injective (presCoord S.field S.a S.coord₁ :
      (Fin (R.d i) → ZMod R.p) → Fin S.a → S.L) := hB.2.1.1
  have hU := presCoord_uMat hV hp hB X
  have hW := presCoord_uMat hV hp hB Y
  have hM : ∀ v, presCoord S.field S.a S.coord₁ (MD[uMat R.p (R.d i) S Lm] *ᵥ v) =
      l • presCoord S.field S.a S.coord₁ v := fun v => by
    rw [presCoord_uMat hV hp hB, hl, smul_mulVec, one_mulVec]
  have hWM : ∀ v, presCoord S.field S.a S.coord₁ ((MD[uMat R.p (R.d i) S Y] +
      MD[uMat R.p (R.d i) S Lm]) *ᵥ v) =
      (decMat S.field.dec S.a S.a Y + l • 1) *ᵥ presCoord S.field S.a S.coord₁ v := fun v => by
    rw [add_mulVec, presCoord_add hp, hW, hM, add_mulVec, smul_mulVec, one_mulVec]
  rw [trIf_decode, trIf_decode, trIf_decode]
  rcases δ with _ | _
  · simp only [SemEq, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => hinj ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, h v _ (hU v), hWM]
    · intro h v w hw
      have hw' : w = MD[uMat R.p (R.d i) S X] *ᵥ v := hinj (by rw [hw, hU])
      rw [hw', mulVec_mulVec, h, ← mulVec_mulVec, hWM]
  · simp only [SemEq, ite_true]
    rw [← transpose_add]
    constructor
    · intro h
      have h' : Nᵀ * (MD[uMat R.p (R.d i) S Y] + MD[uMat R.p (R.d i) S Lm]) =
          MD[uMat R.p (R.d i) S X] * Nᵀ := by
        refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => hinj ?_
        rw [← mulVec_mulVec, ← mulVec_mulVec, hU, h v _ (hWM v)]
      have := congrArg Matrix.transpose h'
      simpa [transpose_mul] using this.symm
    · intro h v w hw
      have h' : MD[uMat R.p (R.d i) S X] * Nᵀ =
          Nᵀ * (MD[uMat R.p (R.d i) S Y] + MD[uMat R.p (R.d i) S Lm]) := by
        have := congrArg Matrix.transpose h
        simpa [transpose_mul] using this
      have hw' : w = (MD[uMat R.p (R.d i) S Y] + MD[uMat R.p (R.d i) S Lm]) *ᵥ v :=
        hinj (by rw [hw, hWM])
      rw [hw', mulVec_mulVec, ← h', ← mulVec_mulVec, hU]

end Summand

end

end GroupIso.W6Cl
