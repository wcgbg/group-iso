import GroupIso.Classical.OddCharBase

/-!
# `family:odd-whole-hom`: two-sided modules, the factor statement and the linear factors

`family:odd-whole-hom`. Split verbatim from `GroupIso/Classical/OddChar.lean` (2026-11-21, before the P6 wave); statements unchanged. `OddChar.lean` re-exports the whole development.
-/

namespace GroupIso.Classical

open Matrix

/-! ## `family:odd-whole-hom` -/


/-- One summand `Hom(X, Y) ≅ Mat(a × b, L)` of a `HomSum`, with `g · A = ρ₁(g) A ρ₂(g)ᵀ`
(`ρ₁ = ρ_Y`, `ρ₂ = ρ_X^{-t}`). -/
noncomputable def sideRep {D : Type*} [Group D] {L : Type} [Field L] {a b : ℕ}
    (ρ₁ : D →* GL (Fin a) L) (ρ₂ : D →* GL (Fin b) L) :
    Representation ℤ D (Matrix (Fin a) (Fin b) L) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun A => (ρ₁ g : Matrix _ _ L) * A * (ρ₂ g : Matrix _ _ L)ᵀ
      map_zero' := by simp
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext A : 1; simp
  map_mul' g h := by ext A : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem sideRep_apply {D : Type*} [Group D] {L : Type} [Field L] {a b : ℕ}
    (ρ₁ : D →* GL (Fin a) L) (ρ₂ : D →* GL (Fin b) L) (g : D) (A : Matrix (Fin a) (Fin b) L) :
    sideRep ρ₁ ρ₂ g A = (ρ₁ g : Matrix _ _ L) * A * (ρ₂ g : Matrix _ _ L)ᵀ := rfl

/-- First cohomology of a direct sum vanishes when it vanishes on every summand. Proved. -/
theorem h1Zero_twoSided_of_forall {D : Type*} [Group D] {s : ℕ} {L : Fin s → Type}
    [∀ j, Field (L j)] {a b : Fin s → ℕ} (ρ₁ : ∀ j, D →* GL (Fin (a j)) (L j))
    (ρ₂ : ∀ j, D →* GL (Fin (b j)) (L j)) (h : ∀ j, H1Zero (sideRep (ρ₁ j) (ρ₂ j))) :
    H1Zero (twoSidedRep ρ₁ ρ₂) := by
  rw [h1Zero_iff]
  intro c hc
  have hj : ∀ j, ∃ bj, ∀ g, c g j = sideRep (ρ₁ j) (ρ₂ j) g bj - bj := fun j =>
    (h1Zero_iff _).1 (h j) (fun g => c g j) fun g h' => by
      have := congrFun (hc g h') j
      simpa using this
  choose bs hbs using hj
  exact ⟨bs, fun g => by funext j; simp [hbs j g]⟩

/-- A summand on which `D` acts trivially has no first cohomology: by `family:trivial-h2`, `D` has
no nonzero homomorphism to a finite `p`-group (`family:odd-whole-hom`). Proved from `family:trivial-h2`
(the hypothesis `htriv`). -/
theorem h1Zero_sideRep_trivial {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)
    {L : Type} [Field L] [Fintype L] [CharP L p] {a b : ℕ}
    (ρ₁ : ClProd Fs →* GL (Fin a) L) (ρ₂ : ClProd Fs →* GL (Fin b) L) (h₁ : ∀ g, ρ₁ g = 1)
    (h₂ : ∀ g, ρ₂ g = 1)
    (htriv : ∀ (W : Type) [AddCommGroup W] (ρ : Representation ℤ (ClProd Fs) W)
      (T : AddSubgroup W), Finite T → (∀ x ∈ T, p • x = 0) → (∀ g, ∀ x ∈ T, ρ g x = x) →
        H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥) : H1Zero (sideRep ρ₁ ρ₂) := by
  refine (htriv _ (sideRep ρ₁ ρ₂) ⊤ inferInstance ?_ ?_).1
  · intro x _
    ext i j
    simp [Matrix.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero]
  · intro g x _
    simp [h₁ g, h₂ g]

/-- First cohomology of one factor vanishes on every tensor product `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}`
of two basic modules (in its tensor basis) and on every basic module `V^{[r]}_d`. -/
def FactorH1 {p : ℕ} [Fact p.Prime] (F : ClFactor p) : Prop :=
  (∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool),
      H1Zero (Cited.clPairRep p F.form r₁ d₁ r₂ d₂)) ∧
    ∀ (r : ℕ) (d : Bool), H1Zero (matRep (Cited.clBasicHom p F.form r d))

/-- The conclusion of `family:finite-gl` (i) over `K`, for every rank `m ≥ 8` and every
`SL_m(K) ≤ G ≤ GL(m, K)`. -/
def FiniteGLH1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p] : Prop :=
  ∀ (m : ℕ), 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
    (∀ c : Component, c.length ≤ 2 →
      H1Zero ((glTensorRep (K := K) (F := K) p m [c]).comp G.subtype)) ∧
    ∀ r : ℕ, H1Zero ((symSqRep (K := K) (F := K) p m r).comp G.subtype) ∧
      H1Zero ((symSqRep (K := K) (F := K) p m r).dual.comp G.subtype)

/-- `FiniteGLH1` is `family:finite-gl` (i). -/
theorem finiteGLH1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p] :
    FiniteGLH1 p K := fun m hm G hG => family_finite_gl m hm G hG

/-- The stable derived classical groups over `K` are perfect. -/
def StablePerfect (K : Type) [Field K] : Prop :=
  ∀ (m : ℕ) (C : ClForm K m), C.Valid → C.Stable →
    ⁅(⊤ : Subgroup C.derived), (⊤ : Subgroup C.derived)⁆ = ⊤

/-- Perfectness of the stable derived groups, from [SteinbergCoveringsII, Thm 1.1]
(`Cited.steinberg81_derived_perfect_centralExt_split`). -/
theorem stablePerfect (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p] :
    StablePerfect K := fun _ C hC hS =>
  (Cited.steinberg81_derived_perfect_centralExt_split (p := p) C hC (Or.inl hS)).1

section LinearFactor

variable {K : Type} [Field K]

/-- Transport of `H^1 = 0` along an equivariant additive isomorphism. -/
theorem h1Zero_of_addEquiv {k k' G W W' : Type*} [CommRing k] [CommRing k'] [Group G]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k' W']
    (ρ : Representation k G W) (ρ' : Representation k' G W') (e : W ≃+ W')
    (he : ∀ g x, e (ρ g x) = ρ' g (e x)) (h : H1Zero ρ') : H1Zero ρ := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  obtain ⟨b, hb⟩ := h (fun g => e (c g)) fun g h' => by
    simp only [hc g h', map_add, he]
  refine ⟨e.symm b, fun g => e.injective ?_⟩
  rw [map_sub, he, e.apply_symm_apply]
  exact hb g

/-- The index equivalence `Fin n × Fin n ≃ Fin (n * (n * 1) + 0)` of a two-factor tensor module. -/
def tensorIdx2 (n : ℕ) : Fin n × Fin n ≃ Fin (n * (n * 1) + 0) :=
  ((Equiv.prodCongr (Equiv.refl (Fin n))
    ((Equiv.prodUnique (Fin n) (Fin 1)).symm.trans finProdFinEquiv)).trans finProdFinEquiv).trans
    ((Equiv.sumEmpty _ (Fin 0)).symm.trans finSumFinEquiv)

/-- Entries of the matrix of a two-factor tensor module. -/
theorem tensorKron2_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (i j k l : Fin n) :
    blockSum (kron A (kron B (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K)
      (tensorIdx2 n (i, j)) (tensorIdx2 n (k, l)) = A i k * B j l := by
  simp [blockSum, kron, tensorIdx2, Matrix.reindex_apply]

/-- The index equivalence `Fin n ≃ Fin (n * 1 + 0)` of a one-factor tensor module. -/
def tensorIdx1 (n : ℕ) : Fin n ≃ Fin (n * 1 + 0) :=
  ((Equiv.prodUnique (Fin n) (Fin 1)).symm.trans finProdFinEquiv).trans
    ((Equiv.sumEmpty _ (Fin 0)).symm.trans finSumFinEquiv)

/-- Entries of the matrix of a one-factor tensor module. -/
theorem tensorKron1_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i k : Fin n) :
    blockSum (kron A (1 : Matrix (Fin 1) (Fin 1) K)) (1 : Matrix (Fin 0) (Fin 0) K)
      (tensorIdx1 n i) (tensorIdx1 n k) = A i k := by
  simp [blockSum, kron, tensorIdx1, Matrix.reindex_apply]

/-- `Mat(n, K) ≅ K^{n ⊗ n}` in the tensor basis of a two-factor tensor module. -/
def tensorVec2 (n : ℕ) : Matrix (Fin n) (Fin n) K ≃+ (Fin (n * (n * 1) + 0) → K) where
  toFun X m := X ((tensorIdx2 n).symm m).1 ((tensorIdx2 n).symm m).2
  invFun v i j := v (tensorIdx2 n (i, j))
  left_inv X := by ext i j; simp
  right_inv v := by ext m; simp
  map_add' X Y := by ext m; simp

/-- The coordinates of `tensorVec2`. -/
theorem tensorVec2_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    tensorVec2 n X (tensorIdx2 n (i, j)) = X i j := by
  show X ((tensorIdx2 n).symm (tensorIdx2 n (i, j))).1 ((tensorIdx2 n).symm (tensorIdx2 n (i, j))).2 = X i j
  simp

/-- `X ↦ A X Bᵀ` is the two-factor tensor matrix in the basis `tensorVec2`. -/
theorem tensorVec2_mul (n : ℕ) (A B X : Matrix (Fin n) (Fin n) K) :
    tensorVec2 n (A * X * Bᵀ) =
      blockSum (kron A (kron B (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ
        tensorVec2 n X := by
  funext m
  obtain ⟨⟨i, j⟩, rfl⟩ := (tensorIdx2 n).surjective m
  have lhs : tensorVec2 n (A * X * Bᵀ) (tensorIdx2 n (i, j)) =
      ∑ l, ∑ k, A i k * X k l * B j l := by
    rw [tensorVec2_apply]
    simp [Matrix.mul_apply, Finset.sum_mul]
  have rhs : (blockSum (kron A (kron B (1 : Matrix (Fin 1) (Fin 1) K)))
      (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ tensorVec2 n X) (tensorIdx2 n (i, j)) =
      ∑ k, ∑ l, A i k * B j l * X k l := by
    rw [Matrix.mulVec, dotProduct, ← (tensorIdx2 n).sum_comp, Fintype.sum_prod_type]
    simp [tensorKron2_apply, tensorVec2_apply]
  rw [lhs, rhs, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `K^n` in the tensor basis of a one-factor tensor module. -/
def tensorVec1 (n : ℕ) : (Fin n → K) ≃+ (Fin (n * 1 + 0) → K) where
  toFun v m := v ((tensorIdx1 n).symm m)
  invFun w i := w (tensorIdx1 n i)
  left_inv v := by ext i; simp
  right_inv w := by ext m; simp
  map_add' v w := by ext m; simp

/-- The coordinates of `tensorVec1`. -/
theorem tensorVec1_apply (n : ℕ) (v : Fin n → K) (i : Fin n) :
    tensorVec1 n v (tensorIdx1 n i) = v i := by
  show v ((tensorIdx1 n).symm (tensorIdx1 n i)) = v i
  simp

/-- `v ↦ A v` is the one-factor tensor matrix in the basis `tensorVec1`. -/
theorem tensorVec1_mulVec (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    tensorVec1 n (A *ᵥ v) =
      blockSum (kron A (1 : Matrix (Fin 1) (Fin 1) K)) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ tensorVec1 n v := by
  funext m
  obtain ⟨i, rfl⟩ := (tensorIdx1 n).surjective m
  rw [Matrix.mulVec, dotProduct, ← (tensorIdx1 n).sum_comp]
  simp only [tensorKron1_apply, tensorVec1_apply]
  rfl

/-- The factor matrices of `glTensorRep` are the matrices of the basic modules. -/
theorem factorMat_glToF (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (g : GL (Fin n) K)
    (f : Factor) :
    factorMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) f =
      ((twistDualHom p n f.twist f.dual g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  have hg : glToF (K := K) (F := K) n g = (g : Matrix (Fin n) (Fin n) K) := by
    simp [glToF]
  have ht : ((twistHom p n f.twist g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).map (· ^ (p ^ f.twist)) := by
    ext i j
    simp [twistHom, iterateFrobenius_def]
  unfold factorMat twistDualHom
  rw [hg]
  cases f.dual
  · simp [ht]
  · simp [ht, dualHom, Matrix.coe_units_inv]

/-- `FactorH1` for `SL_n(K)` from `family:finite-gl` (i) with `G = SL_n(K)`, through the tensor
basis identifications `tensorVec2`, `tensorVec1`. -/
theorem linear_factorH1_aux (p : ℕ) [Fact p.Prime] [Fintype K] [CharP K p] (n : ℕ) (hn : 8 ≤ n)
    (hgl : FiniteGLH1 p K) :
    (∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool),
      H1Zero (Cited.clPairRep p (ClForm.linear : ClForm K n) r₁ d₁ r₂ d₂)) ∧
    ∀ (r : ℕ) (d : Bool), H1Zero (matRep (Cited.clBasicHom p (ClForm.linear : ClForm K n) r d)) := by
  have hG := hgl n hn (slG K n) le_rfl
  constructor
  · intro r₁ d₁ r₂ d₂
    have h := hG.1 [⟨0, d₁, r₁⟩, ⟨0, d₂, r₂⟩] (by simp)
    refine h1Zero_of_addEquiv _ _ (tensorVec2 n) (fun g X => ?_) h
    rw [Cited.clPairRep, Cited.matPairRep_apply, tensorVec2_mul]
    change _ = blockSum (kron (factorMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g.1)
      ⟨0, d₁, r₁⟩) (kron (factorMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g.1)
        ⟨0, d₂, r₂⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ tensorVec2 n X
    rw [factorMat_glToF, factorMat_glToF]
    rfl
  · intro r d
    have h := hG.1 [⟨0, d, r⟩] (by simp)
    refine h1Zero_of_addEquiv _ _ (tensorVec1 n) (fun g v => ?_) h
    rw [matRep_apply, tensorVec1_mulVec]
    change _ = blockSum (kron (factorMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g.1)
      ⟨0, d, r⟩) (1 : Matrix (Fin 1) (Fin 1) K)) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ tensorVec1 n v
    rw [factorMat_glToF]
    rfl

end LinearFactor

/-- **Step of `family:odd-whole-hom`: special linear factors** (`family:odd-whole-hom`: "General-linear
tensor products follow from Lemma family:finite-gl"). From `family:finite-gl` (i) (`hgl`, for
`G = SL_n(K)`): in the tensor basis, `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}` is the tensor module
`glTensorRep` of one component of length two restricted to `SL_n(K)`, and a basic module is one of
length one (`linear_factorH1_aux`). Proved from `hgl`. -/
theorem odd_whole_hom_linear {p : ℕ} [Fact p.Prime] (F : ClFactor p) (hF : F.form = .linear)
    (hS : F.form.Stable) (hgl : FiniteGLH1 p F.K) : FactorH1 F := by
  have h := linear_factorH1_aux p F.n (by have := hS.1; omega) hgl
  unfold FactorH1
  rw [hF]
  exact h

end GroupIso.Classical
