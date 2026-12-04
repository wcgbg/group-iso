import GroupIso.MTC.Leaves.W8.FormInstPolyTime
import GroupIso.MTC.Leaves.W7.SQTau

/-!
# Isometries of `σ`-Hermitian forms from normal forms

For `GroupIso.W8MTC.form_isom` (`lem:semisimple-quotient`). From an algorithm `fN` computing `P` with
`P^{σt} B P = nfMat σ B` (`form_normal`) and an algorithm `fG` listing generators of the isometry
group of `nfMat σ B` (`normal_gens`), `isomAlg fN fG`:

* decides whether `B` and `B'` have the same normal form, by comparing whether they are
  alternating (`altL`: `σ = 1` and zero diagonal); if so, `P_B P_{B'}⁻¹` is an isometry; if not,
  there is none, since congruence preserves alternation (`isAltF_iff_of_congr`; `lem:semisimple-quotient`: "These reductions produce either different normal forms or the required isometry");
* conjugates the generators back: `g ↦ P_B g P_B⁻¹` (`conj_isom_iff`; `lem:semisimple-quotient`: "conjugating
  back through the computed changes of basis gives the generators in its original coordinates").

`isomAlg_spec` and `isomAlg_polyTime`. All proved.
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM GroupIso.MTC.Alg GroupIso.FqLA Matrix

/-! ### Definitions -/

/-- Whether two field elements are equal (equal reduced forms). -/
def eqE (F : FieldPres) (a b : FElt) : Bool := red F a == red F b

/-- Whether the listed values `σ(θ^l)`, `l < deg`, are those of the identity. -/
def sigIdL (F : FieldPres) (sig : FVec) : Bool :=
  (List.range F.deg).all fun l => eqE F (sig.getD l []) (List.replicate l 0 ++ [1])

/-- Whether an `r × r` matrix has zero diagonal. -/
def diagZL (F : FieldPres) (r : ℕ) (A : FMat) : Bool :=
  (List.range r).all fun i => eqE F (entry A i i) []

/-- Whether the form `A` of the instance `x` is alternating. -/
def altL (x : HermInst) (A : FMat) : Bool := sigIdL x.F x.sig && diagZL x.F x.r A

/-- `P g P⁻¹`. -/
def conjL (F : FieldPres) (r : ℕ) (P g : FMat) : FMat :=
  matMul F r (matMul F r P g) (invMat F r P)

/-- **The algorithm of `form_isom`** from `fN` (`form_normal`) and `fG` (`normal_gens`). -/
def isomAlg (fN : HermInst → FMat) (fG : HermInst → List FMat) (x : HermInst) : HermOut :=
  (if altL x x.B == altL x x.B' then
      some (matMul x.F x.r (fN x) (invMat x.F x.r (fN (swapB x))))
    else none,
    (fG x).map (conjL x.F x.r (fN x)))

/-! ### Forms -/

section Math

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] {σ : K →+* K}

omit [Fintype n] [DecidableEq n] in
theorem conjT_id (Y : Matrix n n K) : conjT (RingHom.id K) Y = Yᵀ := by
  ext a b
  rfl

theorem conjT_inv_mul {P : Matrix n n K} (hP : IsUnit P.det) :
    conjT σ P⁻¹ * conjT σ P = 1 := by
  rw [← conjT_mul, Matrix.mul_nonsing_inv _ hP, conjT_one]

theorem conjT_mul_inv {P : Matrix n n K} (hP : IsUnit P.det) :
    conjT σ P * conjT σ P⁻¹ = 1 := by
  rw [← conjT_mul, Matrix.nonsing_inv_mul _ hP, conjT_one]

/-- **Change of basis.** If `P^{σt} B P = N`, then `P g P⁻¹` preserves `B` iff `g` preserves `N`. -/
theorem conj_isom_iff {B N P : Matrix n n K} (hP : IsUnit P.det) (hN : conjT σ P * B * P = N)
    (g : Matrix n n K) :
    conjT σ (P * g * P⁻¹) * B * (P * g * P⁻¹) = B ↔ conjT σ g * N * g = N := by
  have e1 : conjT σ (P * g * P⁻¹) * B * (P * g * P⁻¹) =
      conjT σ P⁻¹ * (conjT σ g * N * g) * P⁻¹ := by
    rw [← hN, conjT_mul, conjT_mul]
    simp only [Matrix.mul_assoc]
  rw [e1]
  constructor
  · intro h
    have h2 := congrArg (fun M => conjT σ P * M * P) h
    rw [hN] at h2
    have key : ∀ X, conjT σ P * (conjT σ P⁻¹ * X * P⁻¹) * P = X := by
      intro X
      simp only [← Matrix.mul_assoc]
      rw [conjT_mul_inv hP, Matrix.one_mul, Matrix.mul_assoc _ P⁻¹ P, Matrix.nonsing_inv_mul _ hP,
        Matrix.mul_one]
    exact (key _).symm.trans h2
  · intro h
    rw [h, ← hN]
    simp only [← Matrix.mul_assoc]
    rw [conjT_inv_mul hP, Matrix.one_mul, Matrix.mul_assoc _ P P⁻¹, Matrix.mul_nonsing_inv _ hP,
      Matrix.mul_one]

/-- **Composition of normal forms.** If `P^{σt} B P = N = P'^{σt} B' P'`, then `P P'⁻¹` is an
isometry from `B` to `B'`. -/
theorem isom_of_normal {B B' N P P' : Matrix n n K} (hP' : IsUnit P'.det)
    (hN : conjT σ P * B * P = N) (hN' : conjT σ P' * B' * P' = N) :
    conjT σ (P * P'⁻¹) * B * (P * P'⁻¹) = B' := by
  rw [conjT_mul]
  calc conjT σ P'⁻¹ * conjT σ P * B * (P * P'⁻¹)
      = conjT σ P'⁻¹ * (conjT σ P * B * P) * P'⁻¹ := by simp only [Matrix.mul_assoc]
    _ = conjT σ P'⁻¹ * conjT σ P' * B' * (P' * P'⁻¹) := by rw [hN, ← hN']; simp only [Matrix.mul_assoc]
    _ = B' := by rw [conjT_inv_mul hP', Matrix.mul_nonsing_inv _ hP', Matrix.one_mul, Matrix.mul_one]

variable [LinearOrder n]

omit [DecidableEq n] in
/-- In characteristic two, a congruence `Qᵗ B Q` of a symmetric matrix with zero diagonal has zero
diagonal. -/
theorem diag_congr_eq_zero (h2 : (2 : K) = 0) {B : Matrix n n K} (hB : Bᵀ = B)
    (hd : ∀ i, B i i = 0) (Q : Matrix n n K) (i : n) : (Qᵀ * B * Q) i i = 0 := by
  set U : Matrix n n K := Matrix.of fun a b => if a < b then B a b else 0
  have hU : B = U + Uᵀ := by
    ext a b
    simp only [U, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy a b with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
    · subst h
      rw [ite_eq_right (lt_irrefl a), add_zero, hd]
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add]
      exact congrFun (congrFun hB b) a
  have e : Qᵀ * B * Q = Qᵀ * U * Q + (Qᵀ * U * Q)ᵀ := by
    rw [hU, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.add_apply, Matrix.transpose_apply, ← two_mul, h2, zero_mul]

end Math

section MathFin

variable {K : Type*} [Field K] {r : ℕ} {σ : K →+* K}

/-- Congruence preserves alternation. -/
theorem isAltF_of_congr (h2 : (2 : K) = 0) {B B' Q : Matrix (Fin r) (Fin r) K} (hB : conjT σ B = B)
    (hQ : conjT σ Q * B * Q = B') (h : IsAltF σ B) : IsAltF σ B' := by
  obtain ⟨rfl, hd⟩ := h
  refine ⟨rfl, fun i => ?_⟩
  rw [conjT_id] at hB hQ
  rw [← hQ]
  exact diag_congr_eq_zero h2 hB hd Q i

/-- **Congruent forms are both alternating or both not.** -/
theorem isAltF_iff_of_congr (h2 : (2 : K) = 0) {B B' Q : Matrix (Fin r) (Fin r) K} (hB : conjT σ B = B)
    (hB' : conjT σ B' = B') (hu : IsUnit B') (hQ : conjT σ Q * B * Q = B') :
    IsAltF σ B ↔ IsAltF σ B' := by
  refine ⟨isAltF_of_congr h2 hB hQ, fun h => isAltF_of_congr h2 hB' (Q := Q⁻¹) ?_ h⟩
  have hdet : IsUnit Q.det := by
    have h1 : IsUnit (conjT σ Q * B * Q).det := by rw [hQ]; exact (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  rw [← hQ]
  simp only [← Matrix.mul_assoc]
  rw [conjT_inv_mul hdet, Matrix.one_mul, Matrix.mul_assoc _ Q Q⁻¹, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one]

end MathFin

/-! ### Decoding -/

section Decode

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem eqE_iff (hF : F.Valid) (a b : FElt) : eqE F a b = true ↔ F.dec a = F.dec b := by
  rw [eqE, beq_iff_eq]
  refine ⟨fun h => ?_, W7MTC.red_eq_of_dec_eq hF⟩
  rw [← dec_red hF a, h, dec_red hF]

/-- A ring endomorphism of the presented field is determined by its values on the power basis. -/
theorem ringHom_eq_of_pow (hF : F.Valid) {σ σ' : F.K →+* F.K}
    (h : ∀ l < F.deg, σ (θ ^ l) = σ' (θ ^ l)) : σ = σ' := by
  have := Fact.mk hF.prime
  have halg : ∀ (τ : F.K →+* F.K) (c : ZMod F.p) (y : F.K), τ (c • y) = c • τ y := by
    intro τ c y
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod (τ.comp (algebraMap _ _))
      (algebraMap (ZMod F.p) F.K))) c
  refine RingHom.ext fun a => ?_
  rw [← (powBasis hF).sum_repr a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [halg, halg, powBasis_apply, h i i.isLt]

theorem sigIdL_iff (hF : F.Valid) (sig : FVec) (σ : F.K →+* F.K)
    (hsig : ∀ l < F.deg, F.dec (sig.getD l []) = σ (θ ^ l)) :
    sigIdL F sig = true ↔ σ = RingHom.id F.K := by
  rw [sigIdL, List.all_eq_true]
  constructor
  · intro h
    refine ringHom_eq_of_pow hF fun l hl => ?_
    have := (eqE_iff hF _ _).1 (h l (List.mem_range.2 hl))
    rw [← hsig l hl, this, dec_replicate_append, dec_one, mul_one]
    rfl
  · rintro rfl l hl
    rw [eqE_iff hF, hsig l (List.mem_range.1 hl), dec_replicate_append, dec_one, mul_one]
    rfl

theorem diagZL_iff (hF : F.Valid) (r : ℕ) (A : FMat) :
    diagZL F r A = true ↔ ∀ i, decMat F.dec r r A i i = 0 := by
  rw [diagZL, List.all_eq_true]
  constructor
  · intro h i
    have := (eqE_iff hF _ _).1 (h i (List.mem_range.2 i.isLt))
    rw [dec_nil] at this
    exact this
  · intro h i hi
    rw [eqE_iff hF, dec_nil]
    exact h ⟨i, List.mem_range.1 hi⟩

end Decode

/-! ### Correctness -/

section Spec

variable {x : HermInst}

theorem HermInst.two_eq_zero (hx : x.Valid) : (2 : x.F.K) = 0 := by
  have h : ((x.F.p : ℕ) : x.F.K) = 0 := natCast_p
  have hp : x.F.p = 2 := hx.1
  have h2 := congrArg (fun m : ℕ => (m : x.F.K)) hp
  simp only [Nat.cast_ofNat] at h2
  rw [← h2, h]

theorem HermInst.sigOK_unique (hx : x.Valid) {σ σ' : x.F.K →+* x.F.K} (hσ : x.SigOK σ)
    (hσ' : x.SigOK σ') : σ = σ' :=
  ringHom_eq_of_pow hx.2.1 fun l hl => by rw [← hσ.2 l hl, ← hσ'.2 l hl]

/-- The facts on the two forms for every `σ` with the listed values. -/
theorem HermInst.forms (hx : x.Valid) {σ : x.F.K →+* x.F.K} (hσ : x.SigOK σ) :
    IsUnit (x.dM x.B) ∧ IsUnit (x.dM x.B') ∧ conjT σ (x.dM x.B) = x.dM x.B ∧
      conjT σ (x.dM x.B') = x.dM x.B' := by
  have hx' := hx
  obtain ⟨-, -, σ0, hσ0, h1, h2, h3, h4⟩ := hx
  obtain rfl := HermInst.sigOK_unique hx' hσ0 hσ
  exact ⟨h1, h2, h3, h4⟩

theorem swapB_valid (hx : x.Valid) : (swapB x).Valid := by
  obtain ⟨h0, h1, σ, hσ, h2, h3, h4, h5⟩ := hx
  exact ⟨h0, h1, σ, hσ, h3, h2, h5, h4⟩

theorem altL_iff (hx : x.Valid) {σ : x.F.K →+* x.F.K} (hσ : x.SigOK σ) (A : FMat) :
    altL x A = true ↔ IsAltF σ (x.dM A) := by
  rw [altL, Bool.and_eq_true, sigIdL_iff hx.2.1 x.sig σ hσ.2, diagZL_iff hx.2.1]
  rfl

theorem decMat_conjL (hF : x.F.Valid) {P : FMat} (hP : IsUnit (x.dM P)) (g : FMat) :
    x.dM (conjL x.F x.r P g) = x.dM P * x.dM g * (x.dM P)⁻¹ := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hP
  unfold conjL HermInst.dM
  rw [decMat_matMul hF, decMat_matMul hF,
    decMat_invMat hF x.r P (B := (decMat x.F.dec x.r x.r P)⁻¹) (Matrix.mul_nonsing_inv _ hdet)]

variable {fN : HermInst → FMat} {fG : HermInst → List FMat}

/-- **Correctness of `isomAlg`**, from the specifications of `form_normal` and `normal_gens`. -/
theorem isomAlg_spec
    (hN : ∀ x : HermInst, x.Valid → ∀ σ, x.SigOK σ →
      IsUnit (x.dM (fN x)) ∧ conjT σ (x.dM (fN x)) * x.dM x.B * x.dM (fN x) =
        nfMat σ (x.dM x.B))
    (hG : ∀ x : HermInst, x.Valid → ∀ σ, x.SigOK σ →
        ∃ gs : List (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
          List.Forall₂
            (fun (A : FMat) (g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) => x.dM A = g) (fG x) gs ∧
          (∀ g ∈ gs, conjT σ (g : Matrix _ _ _) * nfMat σ (x.dM x.B) * (g : Matrix _ _ _) =
            nfMat σ (x.dM x.B)) ∧
          ∀ g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
            conjT σ (g : Matrix _ _ _) * nfMat σ (x.dM x.B) * (g : Matrix _ _ _) =
              nfMat σ (x.dM x.B) → g ∈ Subgroup.closure {v | v ∈ gs})
    (hx : x.Valid) : x.Spec (isomAlg fN fG x) := by
  intro σ hσ
  have hF := hx.2.1
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have h2 := HermInst.two_eq_zero hx
  obtain ⟨_, hB'u, hBs, hB's⟩ := HermInst.forms hx hσ
  obtain ⟨hPu, hPN⟩ := hN x hx σ hσ
  obtain ⟨hP'u, hP'N⟩ := hN (swapB x) (swapB_valid hx) σ hσ
  change IsUnit (x.dM (fN (swapB x))) at hP'u
  change conjT σ (x.dM (fN (swapB x))) * x.dM x.B' * x.dM (fN (swapB x)) =
    nfMat σ (x.dM x.B') at hP'N
  have hPd := (Matrix.isUnit_iff_isUnit_det _).1 hPu
  have hP'd := (Matrix.isUnit_iff_isUnit_det _).1 hP'u
  refine ⟨?_, ?_⟩
  · simp only [isomAlg]
    by_cases hab : (altL x x.B == altL x x.B') = true
    · rw [ite_eq_left hab]
      have hiff : IsAltF σ (x.dM x.B) ↔ IsAltF σ (x.dM x.B') := by
        rw [← altL_iff hx hσ, ← altL_iff hx hσ, beq_iff_eq.1 hab]
      have hNN : nfMat σ (x.dM x.B) = nfMat σ (x.dM x.B') := by
        unfold nfMat
        by_cases h : IsAltF σ (x.dM x.B)
        · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
      change conjT σ (x.dM (matMul x.F x.r (fN x) (invMat x.F x.r (fN (swapB x))))) * x.dM x.B *
        x.dM (matMul x.F x.r (fN x) (invMat x.F x.r (fN (swapB x)))) = x.dM x.B'
      unfold HermInst.dM at *
      rw [decMat_matMul hF, decMat_invMat hF x.r _ (Matrix.mul_nonsing_inv _ hP'd)]
      exact isom_of_normal hP'd hPN (hP'N.trans hNN.symm)
    · rw [ite_eq_right hab]
      rintro ⟨Q, hQ⟩
      refine hab (beq_iff_eq.2 ?_)
      have := isAltF_iff_of_congr h2 hBs hB's hB'u hQ
      rw [← altL_iff hx hσ, ← altL_iff hx hσ] at this
      exact Bool.eq_iff_iff.2 this
  · obtain ⟨gs, hgs, hpres, hgen⟩ := hG x hx σ hσ
    set u : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ := hPu.unit
    have hu : (u : Matrix _ _ _) = x.dM (fN x) := rfl
    have hui : ((u⁻¹ : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) : Matrix _ _ _) = (x.dM (fN x))⁻¹ := by
      rw [Matrix.coe_units_inv, hu]
    refine ⟨gs.map fun g => u * g * u⁻¹, ?_, ?_, ?_⟩
    · simp only [isomAlg]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hgs.imp fun A g hAg => ?_
      rw [decMat_conjL hF hPu, hAg, Units.val_mul, Units.val_mul, hui, hu]
    · intro g hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      rw [Units.val_mul, Units.val_mul, hui, hu]
      exact (conj_isom_iff hPd hPN _).2 (hpres g0 hg0)
    · intro h hh
      have hmem : u⁻¹ * h * u ∈ Subgroup.closure {v | v ∈ gs} := by
        refine hgen _ ((conj_isom_iff hPd hPN _).1 ?_)
        have e : x.dM (fN x) * ((u⁻¹ * h * u : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) :
            Matrix _ _ _) * (x.dM (fN x))⁻¹ = (h : Matrix _ _ _) := by
          rw [← hui, ← hu, ← Units.val_mul, ← Units.val_mul]
          congr 1
          group
        rw [e]
        exact hh
      have hmap := Subgroup.mem_map_of_mem (MulAut.conj u).toMonoidHom hmem
      rw [MonoidHom.map_closure] at hmap
      have e1 : (MulAut.conj u).toMonoidHom (u⁻¹ * h * u) = h := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      have e2 : (MulAut.conj u).toMonoidHom '' {v | v ∈ gs} =
          {v | v ∈ gs.map fun g => u * g * u⁻¹} := by
        ext v
        simp [List.mem_map, MulAut.conj_apply]
      rw [e1, e2] at hmap
      exact hmap

end Spec

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem eqE_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × FElt × FElt => eqE ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encFElt encFElt)) encBool := by
  have hp : ComputableInPolyTime (fun z : (ℕ × List ℕ) × FElt × FElt => z.1.1)
      (encPair (encPair encUnary (encList encUnary)) (encPair encFElt encFElt)) encUnary :=
    (ComputableInPolyTime.fst _ _).fst'
  have hpoly : ComputableInPolyTime (fun z : (ℕ × List ℕ) × FElt × FElt => z.1.2)
      (encPair (encPair encUnary (encList encUnary)) (encPair encFElt encFElt))
      (encList encUnary) := (ComputableInPolyTime.fst _ _).snd'
  unfold eqE
  exact ComputableInPolyTime.beq (red_polyTime hp hpoly (ComputableInPolyTime.snd _ _).fst')
    (red_polyTime hp hpoly (ComputableInPolyTime.snd _ _).snd')

@[fun_prop]
theorem eqE_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {a b : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encFElt) (hb : ComputableInPolyTime b enc encFElt) :
    ComputableInPolyTime (fun c => eqE ⟨p c, poly c⟩ (a c) (b c)) enc encBool :=
  eqE_polyTime.comp (g := fun c => ((p c, poly c), a c, b c)) ((hp.prod hpoly).prod (ha.prod hb))

theorem sigIdL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × FVec => sigIdL ⟨z.1.1, z.1.2⟩ z.2)
    (encPair (encPair encUnary (encList encUnary)) QTMTInst.encFVec) encBool := by
  unfold sigIdL FieldPres.deg
  polytime

theorem diagZL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FMat => diagZL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary QTMTInst.encFMat))
    encBool := by
  unfold diagZL
  polytime

theorem altL_polyTime {X : γ → HermInst} {A : γ → FMat}
    (hX : ComputableInPolyTime X enc HermInst.enc) (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => altL (X c) (A c)) enc encBool := by
  unfold altL HermInst.F
  have hp := hp_polyTime hX
  have hpoly := hpoly_polyTime hX
  exact ComputableInPolyTime.bool_and.comp (g := fun c =>
      (sigIdL ⟨(X c).p, (X c).poly⟩ (X c).sig, diagZL ⟨(X c).p, (X c).poly⟩ (X c).r (A c)))
    ((sigIdL_polyTime.comp (g := fun c => (((X c).p, (X c).poly), (X c).sig))
      ((hp.prod hpoly).prod (hsig_polyTime hX))).prod
    (diagZL_polyTime.comp (g := fun c => (((X c).p, (X c).poly), (X c).r, A c))
      ((hp.prod hpoly).prod ((hr_polyTime hX).prod hA))))

/-- **`isomAlg` runs in polynomial time** when `fN` and `fG` do. -/
theorem isomAlg_polyTime {fN : HermInst → FMat} {fG : HermInst → List FMat}
    (hfN : ComputableInPolyTime fN HermInst.enc QTMTInst.encFMat)
    (hfG : ComputableInPolyTime fG HermInst.enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (isomAlg fN fG) HermInst.enc HermInst.encOut := by
  have hX : ComputableInPolyTime (fun x : HermInst => x) HermInst.enc HermInst.enc :=
    ComputableInPolyTime.id'
  have hp := hp_polyTime hX
  have hpoly := hpoly_polyTime hX
  have hr := hr_polyTime hX
  have hP' := hfN.comp swapB_polyTime
  have hc := ComputableInPolyTime.beq (altL_polyTime hX (hB_polyTime hX))
    (altL_polyTime hX (hB'_polyTime hX))
  have hsome : ComputableInPolyTime
      (fun x : HermInst => some (matMul x.F x.r (fN x) (invMat x.F x.r (fN (swapB x)))))
      HermInst.enc (encOption QTMTInst.encFMat) := by
    unfold HermInst.F
    exact (ComputableInPolyTime.optionSome _).comp
      (matMul_polyTime' hp hpoly hr hfN (invMat_polyTime' hp hpoly hr hP'))
  have h1 : ComputableInPolyTime (fun x : HermInst =>
      if (altL x x.B == altL x x.B') = true then
        some (matMul x.F x.r (fN x) (invMat x.F x.r (fN (swapB x)))) else none)
      HermInst.enc (encOption QTMTInst.encFMat) :=
    ComputableInPolyTime.ite hc hsome (ComputableInPolyTime.const none)
  have hz : ComputableInPolyTime (fun w : HermInst × FMat => w.1)
      (encPair HermInst.enc QTMTInst.encFMat) HermInst.enc := ComputableInPolyTime.fst _ _
  have hA : ComputableInPolyTime (fun w : HermInst × FMat => w.2)
      (encPair HermInst.enc QTMTInst.encFMat) QTMTInst.encFMat := ComputableInPolyTime.snd _ _
  have hconj : ComputableInPolyTime (fun w : HermInst × FMat => conjL w.1.F w.1.r (fN w.1) w.2)
      (encPair HermInst.enc QTMTInst.encFMat) QTMTInst.encFMat := by
    unfold conjL HermInst.F
    have hp' := hp.comp hz
    have hpoly' := hpoly.comp hz
    have hr' := hr.comp hz
    have hN' := hfN.comp hz
    exact matMul_polyTime' hp' hpoly' hr' (matMul_polyTime' hp' hpoly' hr' hN' hA)
      (invMat_polyTime' hp' hpoly' hr' hN')
  exact h1.prod (ComputableInPolyTime.mapWithInput hfG hconj)

end PolyTime

end GroupIso.W8MTC
