import GroupIso.Classical.Alg.Cogen.W20.SqSemi

/-!
# One square component: the injective `T/A` and its socle of natural type

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. The quotient `Q = T/A` of the untwisted square `T = L^n ⊗ L^n` by the
alternating matrices, with `g` acting by `Y ↦ A Y Aᵀ` (`A = rhoM δ g`), carries the target of the
maps `piSF` (`rhoQ`). Its socle `Γ/A` (the classes of the symmetric matrices) is of natural type:
`v ↦ [diag((U v)²)]` is an equivariant map from the natural module of the factor (the twist
`V^{[1]}` is the natural module over `F_2`), onto `Γ/A` (`sym_mem_closure`: the class of every
symmetric matrix lies in the span of the type images of `Q`).

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a δ t₁ t₂).p]

local notation "𝒥" => sqJ I a δ t₁ t₂

variable (hp : I.p = 2) (S : SqData (sqJ I a δ t₁ t₂) a L)

/-- The alternating matrices, as an additive subgroup. -/
abbrev altA (n : ℕ) : AddSubgroup (Matrix (Fin n) (Fin n) L) :=
  (altSub : Submodule L (Matrix (Fin n) (Fin n) L)).toAddSubgroup

/-- `Q = T/A`. -/
abbrev QT (n : ℕ) : Type := Matrix (Fin n) (Fin n) L ⧸ altA (L := L) n

omit hcI in
theorem actT0_mem_alt (x : kD 𝒥) {Z : Matrix (Fin S.n) (Fin S.n) L}
    (hZ : Z ∈ (altSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L))) :
    actT S.ρ δ 0 x Z ∈ (altSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L)) := by
  obtain ⟨W, rfl⟩ := hZ
  refine ⟨actT S.ρ δ 0 x W, ?_⟩
  change actT S.ρ δ 0 x W + (actT S.ρ δ 0 x W)ᵀ = actT S.ρ δ 0 x (W + Wᵀ)
  rw [actT_addY, actT_zero_transpose]

/-- The action of `x` on `Q`. -/
noncomputable def actQ (x : kD 𝒥) : QT (L := L) S.n →+ QT (L := L) S.n :=
  QuotientAddGroup.map _ _ ((actTL S.ρ δ 0 x).toAddMonoidHom) fun _ hZ =>
    actT0_mem_alt S x hZ

omit hcI in
theorem actQ_mk (x : kD 𝒥) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actQ S x (QuotientAddGroup.mk Y) = QuotientAddGroup.mk (actT S.ρ δ 0 x Y) := rfl

/-- **The representation on `Q = T/A`.** -/
noncomputable def rhoQ : Representation ℤ (𝒥).grp (QT (L := L) S.n) where
  toFun g := (actQ S (MonoidAlgebra.of _ _ g)).toIntLinearMap
  map_one' := LinearMap.ext fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H Y =>
      change actQ S _ (QuotientAddGroup.mk Y) = _
      rw [actQ_mk, map_one, actT_one]
      rfl
  map_mul' g h := LinearMap.ext fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H Y =>
      change actQ S _ (QuotientAddGroup.mk Y) =
        actQ S _ (actQ S _ (QuotientAddGroup.mk Y))
      rw [actQ_mk, actQ_mk, actQ_mk, map_mul, actT_mul]

omit hcI in
theorem rhoQ_mk (g : (𝒥).grp) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    rhoQ S g (QuotientAddGroup.mk Y) =
      QuotientAddGroup.mk (actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) Y) := rfl

/-! ### The socle `Γ/A` -/

/-- `diag(w²)`. -/
def diagSq {n : ℕ} (w : Fin n → L) : Matrix (Fin n) (Fin n) L :=
  Matrix.diagonal fun k => w k ^ 2

include hp in
omit [Fact I.p.Prime] [Fintype L] in
theorem two_eq_zero_of : (2 : L) = 0 := by
  have : ((I.p : ℕ) : L) = 0 := CharP.cast_eq_zero L I.p
  rwa [hp, Nat.cast_ofNat] at this

omit [Fintype L] in
theorem sq_add (h2 : (2 : L) = 0) (x y : L) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  rw [add_sq, mul_assoc, h2, zero_mul, add_zero]

omit [Fintype L] in
theorem sq_sum (h2 : (2 : L) = 0) {ι : Type*} (s : Finset ι) (x : ι → L) :
    (∑ i ∈ s, x i) ^ 2 = ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, sq_add h2, ih]

omit [Fintype L] in
theorem diagSq_add (h2 : (2 : L) = 0) {n : ℕ} (w w' : Fin n → L) :
    diagSq (w + w') = diagSq w + diagSq w' := by
  ext i j
  simp only [diagSq, Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]
  split_ifs
  · exact sq_add h2 _ _
  · simp

omit [Fintype L] in
theorem dgT_eq_diagonal {n : ℕ} (P : Matrix (Fin n) (Fin n) L) :
    dgT P = Matrix.diagonal fun k => P k k := by
  ext i j
  simp only [dgT, Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

omit [Fintype L] in
/-- A symmetric matrix is congruent to its diagonal modulo the alternating matrices. -/
theorem sym_sub_dgT_mem {n : ℕ} (P : Matrix (Fin n) (Fin n) L) (hP : Pᵀ = P) :
    P - dgT P ∈ (altSub : Submodule L (Matrix (Fin n) (Fin n) L)) := by
  refine ⟨upT P, ?_⟩
  change upT P + (upT P)ᵀ = P - dgT P
  rw [eq_sub_iff_add_eq]
  exact (sym_eq_up P hP).symm

omit [Fintype L] in
theorem conj_diagSq (h2 : (2 : L) = 0) {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (w : Fin n → L) :
    A * diagSq w * Aᵀ - diagSq (A *ᵥ w) ∈ (altSub : Submodule L (Matrix (Fin n) (Fin n) L)) := by
  have hsym : (A * diagSq w * Aᵀ)ᵀ = A * diagSq w * Aᵀ := by
    simp [Matrix.transpose_mul, diagSq, Matrix.mul_assoc]
  have hdg : dgT (A * diagSq w * Aᵀ) = diagSq (A *ᵥ w) := by
    rw [dgT_eq_diagonal]
    ext i j
    simp only [diagSq, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [sq_sum h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · rfl
  rw [← hdg]
  exact sym_sub_dgT_mem _ hsym

include hp in
/-- The class in `Q` of `diag((U v)²)`. -/
noncomputable def typeQ : (Fin (I.d a) → ZMod I.p) →+ QT (L := L) S.n where
  toFun v := QuotientAddGroup.mk (diagSq (S.U δ *ᵥ fun l => cL (p := I.p) (L := L) (v l)))
  map_zero' := by
    rw [show (fun l => cL (p := I.p) (L := L) ((0 : Fin (I.d a) → ZMod I.p) l)) = 0 by
      funext l; simp, Matrix.mulVec_zero]
    rw [show diagSq (0 : Fin S.n → L) = 0 by ext i j; simp [diagSq]]
    rfl
  map_add' v v' := by
    rw [show (fun l => cL (p := I.p) (L := L) ((v + v') l)) =
        (fun l => cL (p := I.p) (L := L) (v l)) + fun l => cL (p := I.p) (L := L) (v' l) by
      funext l; simp, Matrix.mulVec_add, diagSq_add (two_eq_zero_of hp)]
    rfl

omit hcI in
theorem typeQ_equivariant (g : (𝒥).grp) (v : Fin (I.d a) → ZMod I.p) :
    typeQ hp S (natMat 𝒥 a δ g *ᵥ v) = rhoQ S g (typeQ hp S v) := by
  change QuotientAddGroup.mk _ = rhoQ S g (QuotientAddGroup.mk _)
  rw [rhoQ_mk, actT_of]
  have hU : (S.U δ *ᵥ fun l => cL (p := I.p) (L := L) ((natMat 𝒥 a δ g *ᵥ v) l)) =
      rhoM 𝒥 S.ρ δ g *ᵥ (S.U δ *ᵥ fun l => cL (p := I.p) (L := L) (v l)) := by
    have e1 : (fun l => cL (p := I.p) (L := L) ((natMat 𝒥 a δ g *ᵥ v) l)) =
        (natMat 𝒥 a δ g).map cL *ᵥ fun l => cL (v l) := by
      funext l
      simp [Matrix.mulVec, dotProduct, map_sum]
    rw [e1, Matrix.mulVec_mulVec, S.hint δ, ← Matrix.mulVec_mulVec]
  have hfr : ((rhoM 𝒥 S.ρ δ g).map fun z => z ^ I.p ^ 0) = rhoM 𝒥 S.ρ δ g := by
    ext x y; simp
  rw [hU, hfr]
  refine (QuotientAddGroup.eq.2 ?_).symm
  have := conj_diagSq (two_eq_zero_of hp) (rhoM 𝒥 S.ρ δ g)
    (S.U δ *ᵥ fun l => cL (p := I.p) (L := L) (v l))
  have h2 := (altA (L := L) S.n).neg_mem this
  rw [neg_sub] at h2
  rw [show -(rhoM 𝒥 S.ρ δ g * diagSq (S.U δ *ᵥ fun l => cL (v l)) * (rhoM 𝒥 S.ρ δ g)ᵀ) +
      diagSq (rhoM 𝒥 S.ρ δ g *ᵥ (S.U δ *ᵥ fun l => cL (v l))) =
      diagSq (rhoM 𝒥 S.ρ δ g *ᵥ (S.U δ *ᵥ fun l => cL (v l))) -
        rhoM 𝒥 S.ρ δ g * diagSq (S.U δ *ᵥ fun l => cL (v l)) * (rhoM 𝒥 S.ρ δ g)ᵀ by abel]
  exact h2

theorem exists_sqrt (h2 : (2 : L) = 0) (z : L) : ∃ u : L, u ^ 2 = z := by
  have hinj : Function.Injective fun u : L => u ^ 2 := by
    intro u u' h
    have h1 : (u - u') ^ 2 = 0 := by
      have := sq_add h2 u (-u')
      rw [← sub_eq_add_neg] at this
      rw [this, neg_sq]
      have h' : u ^ 2 = u' ^ 2 := h
      rw [h']
      rw [← two_mul, h2, zero_mul]
    exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h1)
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.1 hinj) z
  exact ⟨u, hu⟩

omit hcI in
/-- **The socle `Γ/A` is spanned by type images**: the class of a symmetric matrix is the image
of a vector of the natural module under `typeQ`. -/
theorem sym_eq_typeQ (P : Matrix (Fin S.n) (Fin S.n) L) (hP : Pᵀ = P) :
    ∃ v, typeQ hp S v = QuotientAddGroup.mk P := by
  choose u hu using fun k => exists_sqrt (two_eq_zero_of hp) (P k k)
  obtain ⟨v, hv⟩ := (S.hU δ).2 u
  refine ⟨v, ?_⟩
  change QuotientAddGroup.mk (diagSq (S.U δ *ᵥ fun l => cL (p := I.p) (L := L) (v l))) = _
  rw [show (S.U δ *ᵥ fun l => cL (p := I.p) (L := L) (v l)) = u from hv]
  refine QuotientAddGroup.eq.2 ?_
  have h := sym_sub_dgT_mem P hP
  have hd : diagSq u = dgT P := by
    rw [dgT_eq_diagonal]
    ext i j
    simp [diagSq, Matrix.diagonal_apply, hu]
  rw [hd]
  have h2 := (altA (L := L) S.n).neg_mem h
  rw [neg_sub] at h2
  rw [show -dgT P + P = P - dgT P by abel]
  exact h

end GroupIso.W20CogenSL
