import GroupIso.Deg2.W9Forms.SpecC

/-!
# The form equations of one characteristic-two branch: the additive data

The additive data of the `I_0` summands: for a coset `aS` returned by the
form solver, `δ(s) = ℓ(sY - Y)` is additive on `S` and `ℓ(asY - Y') = ℓ(aY - Y') + δ(s)`.

* `blkL_mul`, `coord_lin`: an element of `gInv` acts on the first copy of a square summand by
  `Y ↦ A Y Aᵀ`, multiplicatively;
* `ell_add`: `ℓ(hkY - Y) = ℓ(hY - Y) + ℓ(kY - Y)` when `kY - Y ∈ A` by symplectic invariance;
* `ell_shift`: `ℓ(ahY - Y') = ℓ(hY - Y) - ℓ(Y' - aY)` when `hY - Y ∈ A` and `aY - Y' ∈ A`;
* `deltaJ_decode`, `tJ_decode`: the lists `deltaJ`, `tJ` decode to these values of `ℓ`;
* `dotP_lt`, `length_deltaL`, `wf_deltaL`, `wf_tL`: well-formedness of the additive data.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl

noncomputable section

theorem blkL_mul {R : ReprRedInst} (h k : R.Amb) (s : Option (Fin R.t × Bool)) :
    blkL R (h * k) s = blkL R h s * blkL R k s := by
  rcases s with _ | ⟨i, _ | _⟩
  · simp [blkL]
  · simp [blkL, Pi.mul_apply, Units.val_mul]
  · simp only [blkL, Pi.mul_apply, map_mul, Units.val_mul]

section Sq

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A
local notation "V[" n "] " v => decVec (decFp R.p) n v

/-- **An element acting linearly on the basic module acts on the first copy by `Y ↦ A Y Aᵀ`.** -/
theorem coord_lin {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p)
    (hab : S.a = S.b) (hsrc : S.src₂ = S.src₁) (hcoord : S.coord₂ = S.coord₁) {i : ℕ} {δ : Bool}
    (hs : S.src₁ = some (i, δ)) (hi : i < R.t)
    (hbij : Function.Bijective
      (presCoord S.field S.a S.coord₁ : (Fin (R.d i) → ZMod R.p) → Fin S.a → S.L))
    {h : R.Amb} {A : Matrix (Fin S.a) (Fin S.a) S.L}
    (hA : ∀ v, presCoord S.field S.a S.coord₁ (blkL R h (some (⟨i, hi⟩, δ)) *ᵥ v) =
      A *ᵥ presCoord S.field S.a S.coord₁ v) (u : Fin (S.a * S.b * S.field.deg) → ZMod R.p) :
    sqC hab (Coord R.p S (RhatA S h *ᵥ u)) = A * sqC hab (Coord R.p S u) * Aᵀ := by
  rcases S with ⟨⟨q, poly⟩, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hp hab hsrc hcoord hs
  subst q b coord₂ src₁ src₂
  have hC := CmatA_spec (S := (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind,
    form⟩ : SumPres)) hV rfl hi hbij hA
  have hsq : ∀ Y : Matrix (Fin a) (Fin a) (FieldPres.mk R.p poly).K,
      sqC (S := (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩ :
        SumPres)) rfl Y = Y := fun Y => by ext; simp [sqC]
  rw [hsq, hsq, Coord_RhatA hC hC u]

theorem sqC_sub {S : SumPres} (hp : S.field.p = R.p) (hab : S.a = S.b)
    (u v : Fin (S.a * S.b * S.field.deg) → ZMod R.p) :
    sqC hab (Coord R.p S (u - v)) = sqC hab (Coord R.p S u) - sqC hab (Coord R.p S v) := by
  have := map_sub (AddMonoidHom.mk' (Coord R.p S) (Coord_add hp)) u v
  simp only [AddMonoidHom.mk'_apply] at this
  rw [this]
  ext; simp [sqC]

/-- The data of an `I_0` summand used for `ℓ`. -/
structure I0Data (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)] where
  valid : S.field.Valid
  char : S.field.p = R.p
  ab : S.a = S.b
  srcEq : S.src₂ = S.src₁
  coordEq : S.coord₂ = S.coord₁
  i : ℕ
  δ : Bool
  hs : S.src₁ = some (i, δ)
  ρ : R.grp →* GL (Fin S.a) S.L
  basic : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ
  formInv : ∀ g, ((ρ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L)ᵀ * S.formMat *
      ((ρ g : GL _ _) : Matrix _ _ _) = S.formMat
  formSym : S.formMatᵀ = S.formMat
  formDiag : ∀ x, S.formMat x x = 0

variable {S : SumPres} [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]

theorem I0Data.basic' (D : I0Data (R := R) S) :
    R.BasicOK S.field S.a (some (D.i, D.δ)) S.coord₁ D.ρ := by
  have hB := D.basic
  rwa [D.hs] at hB

/-- The matrix by which `h ∈ gInv` acts on the basic module of an `I_0` summand. -/
def I0Data.A (D : I0Data (R := R) S) (h : R.Amb) : Matrix (Fin S.a) (Fin S.a) S.L :=
  haveI := Classical.propDecidable (h ∈ gInv R)
  if hh : h ∈ gInv R then Classical.choose (exists_linA D.valid D.char D.basic' hh) else 0

theorem I0Data.A_spec (D : I0Data (R := R) S) {h : R.Amb} (hh : h ∈ gInv R) (v) :
    presCoord S.field S.a S.coord₁ (blkL R h (some (⟨D.i, D.basic'.1⟩, D.δ)) *ᵥ v) =
      D.A h *ᵥ presCoord S.field S.a S.coord₁ v := by
  rw [I0Data.A, dite_eq_left hh]
  exact Classical.choose_spec (exists_linA D.valid D.char D.basic' hh) v

theorem I0Data.A_form (D : I0Data (R := R) S) {h : R.Amb} (hh : h ∈ gInv R) :
    (D.A h)ᵀ * S.formMat * D.A h = S.formMat :=
  linA_form D.valid D.char D.basic' D.formInv hh (D.A_spec hh)

theorem I0Data.coord (D : I0Data (R := R) S) {h : R.Amb} (hh : h ∈ gInv R) (u) :
    sqC D.ab (Coord R.p S (RhatA S h *ᵥ u)) = D.A h * sqC D.ab (Coord R.p S u) * (D.A h)ᵀ :=
  coord_lin D.valid D.char D.ab D.srcEq D.coordEq D.hs D.basic'.1 D.basic'.2.1 (D.A_spec hh) u

theorem I0Data.coord_mul (D : I0Data (R := R) S) {h k : R.Amb} (hh : h ∈ gInv R)
    (hk : k ∈ gInv R) (u) :
    sqC D.ab (Coord R.p S (RhatA S (h * k) *ᵥ u)) =
      D.A h * (D.A k * sqC D.ab (Coord R.p S u) * (D.A k)ᵀ) * (D.A h)ᵀ := by
  have hAB : ∀ v, presCoord S.field S.a S.coord₁
      (blkL R (h * k) (some (⟨D.i, D.basic'.1⟩, D.δ)) *ᵥ v) =
      (D.A h * D.A k) *ᵥ presCoord S.field S.a S.coord₁ v := by
    intro v
    rw [blkL_mul, ← mulVec_mulVec, D.A_spec hh, D.A_spec hk, mulVec_mulVec]
  rw [coord_lin D.valid D.char D.ab D.srcEq D.coordEq D.hs D.basic'.1 D.basic'.2.1 hAB u,
    transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Additivity of `δ`**: `ℓ(hkY - Y) = ℓ(hY - Y) + ℓ(kY - Y)` when
`kY - Y ∈ A`. -/
theorem I0Data.ell_add (D : I0Data (R := R) S) {h k : R.Amb} (hh : h ∈ gInv R)
    (hk : k ∈ gInv R) (X : Fin (S.a * S.b * S.field.deg) → ZMod R.p)
    (hkX : sqC D.ab (Coord R.p S (RhatA S k *ᵥ X - X)) ∈ altSub) :
    ellMat S.formMat (sqC D.ab (Coord R.p S (RhatA S (h * k) *ᵥ X - X))) =
      ellMat S.formMat (sqC D.ab (Coord R.p S (RhatA S h *ᵥ X - X))) +
        ellMat S.formMat (sqC D.ab (Coord R.p S (RhatA S k *ᵥ X - X))) := by
  rw [sqC_sub D.char] at hkX ⊢
  rw [sqC_sub D.char, sqC_sub D.char, D.coord_mul hh hk, D.coord hh, D.coord hk]
  rw [D.coord hk] at hkX
  set Y := sqC D.ab (Coord R.p S X)
  have e : D.A h * (D.A k * Y * (D.A k)ᵀ) * (D.A h)ᵀ - Y =
      D.A h * (D.A k * Y * (D.A k)ᵀ - Y) * (D.A h)ᵀ + (D.A h * Y * (D.A h)ᵀ - Y) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e, map_add, ellMat_conj D.formSym D.formDiag (D.A_form hh) hkX, add_comm]

/-- **The shift by the witness**: `ℓ(ahY - Y') = ℓ(hY - Y) - ℓ(Y' - aY)`
when `hY - Y ∈ A` and `aY - Y' ∈ A`. -/
theorem I0Data.ell_shift (D : I0Data (R := R) S) {a h : R.Amb} (ha : a ∈ gInv R)
    (hh : h ∈ gInv R) (X Z : Fin (S.a * S.b * S.field.deg) → ZMod R.p)
    (hhX : sqC D.ab (Coord R.p S (RhatA S h *ᵥ X - X)) ∈ altSub) :
    ellMat S.formMat (sqC D.ab (Coord R.p S (RhatA S (a * h) *ᵥ X - Z))) =
      ellMat S.formMat (sqC D.ab (Coord R.p S (RhatA S h *ᵥ X - X))) -
        ellMat S.formMat (sqC D.ab (Coord R.p S (Z - RhatA S a *ᵥ X))) := by
  rw [sqC_sub D.char] at hhX
  rw [sqC_sub D.char, sqC_sub D.char, sqC_sub D.char, D.coord_mul ha hh, D.coord hh, D.coord ha]
  rw [D.coord hh] at hhX
  set Y := sqC D.ab (Coord R.p S X)
  set Y' := sqC D.ab (Coord R.p S Z)
  have e : D.A a * (D.A h * Y * (D.A h)ᵀ) * (D.A a)ᵀ - Y' =
      D.A a * (D.A h * Y * (D.A h)ᵀ - Y) * (D.A a)ᵀ - (Y' - D.A a * Y * (D.A a)ᵀ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e, map_sub, ellMat_conj D.formSym D.formDiag (D.A_form ha) hhX]

/-! ### The lists of the additive data -/

/-- **The list `deltaJ` decodes to `ℓ(hY - Y)`** (through the matrix of `ℓ`). -/
theorem deltaBlock (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (x : FVec) (off : ℕ) {gk : List FMat} {h : R.Amb} (hg : Deg2.W3Cl.TupRep R gk h) :
    (V[degL S] (rectVecP R.p (degL S) (mS S) (ellL S) (vecAddP R.p (mS S)
      (matVecP R.p (mS S) (ractL R.p S gk) (sliceL x off (mS S)))
      (vecNegP R.p (mS S) (sliceL x off (mS S)))))) =
      (M[degL S, S.a * S.b * S.field.deg] (ellL S)) *ᵥ
        (RhatA S h *ᵥ (V[S.a * S.b * S.field.deg] (sliceL x off (mS S))) -
          (V[S.a * S.b * S.field.deg] (sliceL x off (mS S)))) := by
  have e : (decMat (decFp R.p) (S.a * S.b * S.field.deg) (S.a * S.b * S.field.deg)
      (ractL R.p S gk)) = RhatA S h := ractL_decodeA hV hp h₁ h₂ hg
  rw [rectVecP_decode]
  show (M[degL S, S.a * S.b * S.field.deg] (ellL S)) *ᵥ
    (V[S.a * S.b * S.field.deg] (vecAddP R.p (S.a * S.b * S.field.deg)
      (matVecP R.p (S.a * S.b * S.field.deg) (ractL R.p S gk) (sliceL x off (mS S)))
      (vecNegP R.p (S.a * S.b * S.field.deg) (sliceL x off (mS S))))) = _
  rw [decVec_vecAddP, decVec_vecNegP, decVec_matVecP, e, sub_eq_add_neg]

/-- **The list `tJ` decodes to `ℓ(Y' - aY)`** (through the matrix of `ℓ`). -/
theorem tBlock (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (x z : FVec) (off : ℕ) {gk : List FMat} {h : R.Amb} (hg : Deg2.W3Cl.TupRep R gk h) :
    (V[degL S] (rectVecP R.p (degL S) (mS S) (ellL S) (vecAddP R.p (mS S)
      (sliceL z off (mS S)) (vecNegP R.p (mS S)
        (matVecP R.p (mS S) (ractL R.p S gk) (sliceL x off (mS S))))))) =
      (M[degL S, S.a * S.b * S.field.deg] (ellL S)) *ᵥ
        ((V[S.a * S.b * S.field.deg] (sliceL z off (mS S))) -
          RhatA S h *ᵥ (V[S.a * S.b * S.field.deg] (sliceL x off (mS S)))) := by
  have e : (decMat (decFp R.p) (S.a * S.b * S.field.deg) (S.a * S.b * S.field.deg)
      (ractL R.p S gk)) = RhatA S h := ractL_decodeA hV hp h₁ h₂ hg
  rw [rectVecP_decode]
  show (M[degL S, S.a * S.b * S.field.deg] (ellL S)) *ᵥ
    (V[S.a * S.b * S.field.deg] (vecAddP R.p (S.a * S.b * S.field.deg) (sliceL z off (mS S))
      (vecNegP R.p (S.a * S.b * S.field.deg)
        (matVecP R.p (S.a * S.b * S.field.deg) (ractL R.p S gk) (sliceL x off (mS S)))))) = _
  rw [decVec_vecAddP, decVec_vecNegP, decVec_matVecP, e, sub_eq_add_neg]

end Sq

/-! ### Well-formedness -/

theorem dotP_lt {p : ℕ} (hp : 0 < p) (n : ℕ) (r v : FVec) : dotP p n r v < p := by
  unfold dotP
  induction n with
  | zero => simpa using hp
  | succ n _ =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold dotStep md
    rw [ite_eq_left hp]
    exact Nat.mod_lt _ hp

theorem wf_rectVecP {p : ℕ} (hp : 0 < p) (r c : ℕ) (A : FMat) (v : FVec) :
    WellFormedVec p 1 r (rectVecP p r c A v) := by
  refine ⟨by simp [rectVecP], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    subst ha
    exact dotP_lt hp _ _ _⟩

theorem wf_flatMap {p : ℕ} (L : List ℕ) (f : ℕ → ℕ) (B : ℕ → FVec)
    (hB : ∀ j ∈ L, WellFormedVec p 1 (f j) (B j)) :
    WellFormedVec p 1 (L.map f).sum (L.flatMap B) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun j hj => (hB j hj).1
  · obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
    exact (hB j hj).2 e he

theorem wf_deltaL {p : ℕ} (hp : 0 < p) (summ : List SumPres) (x : FVec) (s : List FMat) :
    WellFormedVec p 1 (mBL summ) (deltaL p summ x s) := by
  rw [mBL, sumN_eq]
  exact wf_flatMap _ _ _ fun j _ => wf_rectVecP hp _ _ _ _

theorem wf_tL {p : ℕ} (hp : 0 < p) (summ : List SumPres) (x z : FVec) (a : List FMat) :
    WellFormedVec p 1 (mBL summ) (tL p summ x z a) := by
  rw [mBL, sumN_eq]
  exact wf_flatMap _ _ _ fun j _ => wf_rectVecP hp _ _ _ _


end

end GroupIso.W9Forms
