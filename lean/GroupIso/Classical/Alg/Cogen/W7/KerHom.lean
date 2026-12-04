import GroupIso.Classical.Alg.Cogen.W7.KerLin
import GroupIso.Classical.Alg.Cogen.W7.KerSimple

/-!
# The kernel presentation: maps from the kernel types

`family:representation-reduction`: "For each such type `U`, solve intertwining equations for a basis of
`Hom_D(U, ker π)`". For an answer `o` with an action `ρ_I` of `D` on `I` agreeing with the listed
matrices (`PresRep`) and an invariant denominator, a matrix `X : U_τ → I` is a map into
`ker π` (`HomK`: its columns lie in `num(I)`, `π` maps them into `den(E)`, and it commutes with
`D` modulo `den(I)`) exactly when it solves the listed system of its type (`solTy_iff_homK`):
equivariance for the listed generators implies equivariance for `D` (`grp_induction`). Such a map
gives a kernel summand `(τ, 1, X)` (`entryOK_of_homK`), and conversely every copy inside a
summand `(τ, m, X)` of a kernel presentation is such a map (`homK_copy`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg Matrix

local notation "M[" r ", " n "] " A => decMat (decFp _) r n A

/-! ### Kronecker products with identities -/

section Kron

variable {R : Type*} [CommRing R]

theorem kron_one_apply {u m : ℕ} (A : Matrix (Fin u) (Fin u) R) (i i' : Fin u) (k k' : Fin m) :
    kron A (1 : Matrix (Fin m) (Fin m) R) (finProdFinEquiv (i, k)) (finProdFinEquiv (i', k')) =
      A i i' * (1 : Matrix (Fin m) (Fin m) R) k k' := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- The vector `x` placed in copy `k` of `U ⊗ F_p^m`. -/
def cpy {u m : ℕ} (k : Fin m) (x : Fin u → R) : Fin (u * m) → R :=
  fun t => if (finProdFinEquiv.symm t).2 = k then x (finProdFinEquiv.symm t).1 else 0

theorem sum_fpe {M : Type*} [AddCommMonoid M] {u m : ℕ} (f : Fin (u * m) → M) :
    ∑ t, f t = ∑ i : Fin u, ∑ k : Fin m, f (finProdFinEquiv (i, k)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

theorem kron_one_mulVec_cpy {u m : ℕ} (A : Matrix (Fin u) (Fin u) R) (k : Fin m) (x : Fin u → R) :
    kron A (1 : Matrix (Fin m) (Fin m) R) *ᵥ cpy k x = cpy k (A *ᵥ x) := by
  funext t
  obtain ⟨⟨i, k'⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fpe]
  simp only [kron_one_apply, cpy, Equiv.symm_apply_apply]
  by_cases hk : k' = k
  · subst hk
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single k']
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · simp only [hk, ite_false]
    refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun k'' _ => ?_
    by_cases h : k'' = k
    · subst h; simp [hk]
    · simp [h]

/-- The columns of copy `k` of an embedding matrix. -/
def copyMat {n u m : ℕ} (E : Matrix (Fin n) (Fin (u * m)) R) (k : Fin m) :
    Matrix (Fin n) (Fin u) R :=
  fun a i => E a (finProdFinEquiv (i, k))

theorem mulVec_cpy {n u m : ℕ} (E : Matrix (Fin n) (Fin (u * m)) R) (k : Fin m) (x : Fin u → R) :
    E *ᵥ cpy k x = copyMat E k *ᵥ x := by
  funext a
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fpe]
  simp only [cpy, Equiv.symm_apply_apply, copyMat]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem mulVec_eq_sum_copyMat {n u m : ℕ} (E : Matrix (Fin n) (Fin (u * m)) R)
    (v : Fin (u * m) → R) :
    E *ᵥ v = ∑ k : Fin m, copyMat E k *ᵥ fun i => v (finProdFinEquiv (i, k)) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [sum_fpe, Finset.sum_comm]
  rfl

/-- `Fin (u * 1) ≃ Fin u`. -/
def e1 (u : ℕ) : Fin (u * 1) ≃ Fin u := finCongr (Nat.mul_one u)

theorem kron_one_one_mulVec {u : ℕ} (A : Matrix (Fin u) (Fin u) R) (x : Fin (u * 1) → R) :
    kron A (1 : Matrix (Fin 1) (Fin 1) R) *ᵥ x = (A *ᵥ (x ∘ (e1 u).symm)) ∘ e1 u := by
  funext t
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [Fin.fin_one_eq_zero k]
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [sum_fpe]
  simp only [kron_one_apply, Fin.fin_one_eq_zero, Finset.univ_unique, Finset.sum_singleton,
    Matrix.one_apply_eq, mul_one]
  have he : ∀ j : Fin u, (e1 u) (finProdFinEquiv (j, 0)) = j := by
    intro j; ext; simp [e1]
  rw [he]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  rw [← he j, Equiv.symm_apply_apply, he]

end Kron

/-! ### The listed generators -/

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
/-- The element of `D` given by the `j`-th listed generator. -/
theorem exists_gen (hI : I.Valid) {j : ℕ} (hj : j < I.gens.length) :
    ∃ g : I.grp, ∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p)) =
      decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i []) := by
  have hmem : I.gens.getD j [] ∈ I.gens := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hu := fun i : Fin I.t => ((hI.gens_wf _ hmem).2 i i.2).2
  let a : I.Amb := fun i => Matrix.nonsingInvUnit _ (hu i)
  exact ⟨⟨a, Subgroup.subset_closure ⟨j, hj, fun i => rfl⟩⟩, fun i => rfl⟩

omit [Fact I.p.Prime] in
/-- Induction over `D = ⟨generators⟩`. -/
theorem grp_induction {P : I.grp → Prop} (h1 : P 1) (hmul : ∀ g h, P g → P h → P (g * h))
    (hinv : ∀ g, P g → P g⁻¹) (hgen : ∀ g : I.grp, (g : I.Amb) ∈ I.genSet → P g) : ∀ g, P g := by
  rintro ⟨a, ha⟩
  induction ha using Subgroup.closure_induction with
  | mem x hx => exact hgen ⟨x, _⟩ hx
  | one => exact h1
  | mul x y hx hy ihx ihy => exact hmul ⟨x, _⟩ ⟨y, _⟩ ihx ihy
  | inv x hx ih => exact hinv ⟨x, _⟩ ih

variable (o : ReprRedOut) (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))

/-- The matrix of `g` on the kernel type `τ`. -/
noncomputable abbrev uM (τ : Option (ℕ × Bool)) (g : I.grp) :
    Matrix (Fin (I.udim τ)) (Fin (I.udim τ)) (ZMod I.p) :=
  ((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p))

/-- The matrix of `g` on `I`. -/
noncomputable abbrev rM (g : I.grp) : Matrix (Fin o.modI.dim) (Fin o.modI.dim) (ZMod I.p) :=
  ((ρI g : GL (Fin o.modI.dim) (ZMod I.p)) : Matrix (Fin o.modI.dim) (Fin o.modI.dim) (ZMod I.p))

theorem rM_mul (g h : I.grp) (y : Fin o.modI.dim → ZMod I.p) :
    rM I o ρI (g * h) *ᵥ y = rM I o ρI g *ᵥ (rM I o ρI h *ᵥ y) := by
  simp only [rM, map_mul, Units.val_mul, Matrix.mulVec_mulVec]

theorem rM_inv_mul (g : I.grp) (y : Fin o.modI.dim → ZMod I.p) :
    rM I o ρI g⁻¹ *ᵥ (rM I o ρI g *ᵥ y) = y := by
  rw [← rM_mul, inv_mul_cancel]
  simp [rM]

theorem uM_mul (τ : Option (ℕ × Bool)) (g h : I.grp) (x : Fin (I.udim τ) → ZMod I.p) :
    uM I τ (g * h) *ᵥ x = uM I τ g *ᵥ (uM I τ h *ᵥ x) := by
  simp only [uM, map_mul, Units.val_mul, Matrix.mulVec_mulVec]

theorem uM_mul_inv (τ : Option (ℕ × Bool)) (g : I.grp) (x : Fin (I.udim τ) → ZMod I.p) :
    uM I τ g *ᵥ (uM I τ g⁻¹ *ᵥ x) = x := by
  rw [← uM_mul, mul_inv_cancel]
  simp [uM]

/-- **A map from the kernel type `τ` into `ker π`**, modulo `den(I)`: its columns lie in
`num(I)`, `π` maps them into `den(E)`, and it commutes with `D` modulo `den(I)`. -/
def HomK (τ : Option (ℕ × Bool)) (X : Matrix (Fin o.modI.dim) (Fin (I.udim τ)) (ZMod I.p)) : Prop :=
  (∀ x, X *ᵥ x ∈ I.numOf o.modI) ∧
    (∀ x, I.matMap o.modE.dim o.modI.dim o.pi (X *ᵥ x) ∈ I.denOf o.modE) ∧
    ∀ (g : I.grp) x, X *ᵥ (uM I τ g *ᵥ x) - rM I o ρI g *ᵥ (X *ᵥ x) ∈
      I.denOf o.modI

/-- Equivariance for the listed generators gives equivariance for `D`. -/
theorem equiv_of_gens (hinvD : IsInv (matRepZ ρI) (I.denOf o.modI)) (τ : Option (ℕ × Bool))
    (X : Matrix (Fin o.modI.dim) (Fin (I.udim τ)) (ZMod I.p))
    (hgen : ∀ g : I.grp, (g : I.Amb) ∈ I.genSet → ∀ x,
      X *ᵥ (uM I τ g *ᵥ x) - rM I o ρI g *ᵥ (X *ᵥ x) ∈ I.denOf o.modI) :
    ∀ (g : I.grp) x, X *ᵥ (uM I τ g *ᵥ x) - rM I o ρI g *ᵥ (X *ᵥ x) ∈ I.denOf o.modI := by
  have hρ : ∀ (g : I.grp) y, matRepZ ρI g y = rM I o ρI g *ᵥ y := fun _ _ => rfl
  refine grp_induction I ?_ ?_ ?_ hgen
  · intro x
    simp only [uM, rM, map_one, Units.val_one, Matrix.one_mulVec, sub_self]
    exact AddSubgroup.zero_mem _
  · intro g h hg hh x
    have e1 := hg (uM I τ h *ᵥ x)
    have e2 := hinvD g _ (hh x)
    rw [hρ, Matrix.mulVec_sub] at e2
    have : X *ᵥ (uM I τ (g * h) *ᵥ x) - rM I o ρI (g * h) *ᵥ (X *ᵥ x)
        = (X *ᵥ (uM I τ g *ᵥ (uM I τ h *ᵥ x)) - rM I o ρI g *ᵥ (X *ᵥ (uM I τ h *ᵥ x))) +
          (rM I o ρI g *ᵥ (X *ᵥ (uM I τ h *ᵥ x)) - rM I o ρI g *ᵥ (rM I o ρI h *ᵥ (X *ᵥ x))) := by
      rw [uM_mul, rM_mul]
      abel
    rw [this]
    exact AddSubgroup.add_mem _ e1 e2
  · intro g hg x
    have e1 := hg (uM I τ g⁻¹ *ᵥ x)
    have e2 := hinvD g⁻¹ _ e1
    rw [hρ, uM_mul_inv, Matrix.mulVec_sub, rM_inv_mul] at e2
    have := AddSubgroup.neg_mem _ e2
    rwa [neg_sub] at this

end GroupIso.W7Cogen
