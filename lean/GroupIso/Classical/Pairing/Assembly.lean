import GroupIso.Classical.Pairing.CubicB
import GroupIso.Classical.P6bPrSteps.Irred

/-!
# Pairing submodules and the cubic cohomology (Appendix C.5): part Assembly

Split verbatim from `GroupIso/Classical/Pairing.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

/-! ## Assembly of `tensor:cubic-cohomology`

The three positions of `T` belong to one factor, to a repeated factor and an independent factor,
or to three independent factors. One factor is handled by `tensor:odd-cubic-cohomology` (odd
characteristic) and, in characteristic 2, by `tensor:gl-cohomology` (special linear) and the
symplectic, unitary and orthogonal lemmas; a position whose factor occurs only once splits off by
`family:product-cocycles`. -/

section CubicAssembly

/-- The component `V^{[r₁]} ⊗ V^{[r₂]} ⊗ V^{[r₃]}` (factors possibly dualized, `s = (r, dual)`) of
one natural module, as a `TensorShape` component. -/
def cubeComp (s₁ s₂ s₃ : ℕ × Bool) : Component :=
  [⟨0, s₁.2, s₁.1⟩, ⟨0, s₂.2, s₂.1⟩, ⟨0, s₃.2, s₃.1⟩]

/-- The component `V^{[r]}` (or its dual) of length one. -/
def oneComp (s : ℕ × Bool) : Component := [⟨0, s.2, s.1⟩]

/-- The Kronecker coordinates `(Fin a → K) ⊗ (Fin b → K) ≅ (Fin (a * b) → K)` of
`Prelim/TensorModule` (`kron`). -/
noncomputable def kronEquiv (K : Type) [Field K] (a b : ℕ) :
    (Fin a → K) ⊗[K] (Fin b → K) ≃ₗ[K] (Fin (a * b) → K) :=
  ((Pi.basisFun K (Fin a)).tensorProduct (Pi.basisFun K (Fin b))).equivFun.trans
    (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm)

/-- `kronEquiv` on a pure tensor: the coordinate `k = (i, j)` is `x i * y j`. -/
theorem kronEquiv_tmul {K : Type} [Field K] {a b : ℕ} (x : Fin a → K) (y : Fin b → K)
    (k : Fin (a * b)) :
    kronEquiv K a b (x ⊗ₜ y) k = x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2 := by
  simp [kronEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft, mul_comm]

/-- The Kronecker product of matrices is the matrix of the tensor product of the maps. -/
theorem kronEquiv_map {K : Type} [Field K] {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (t : (Fin a → K) ⊗[K] (Fin b → K)) :
    kronEquiv K a b (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) t) =
      kron A B *ᵥ kronEquiv K a b t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    funext k
    rw [TensorProduct.map_tmul, kronEquiv_tmul]
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, kron, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, kronEquiv_tmul, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  | add s t hs ht => simp only [map_add, hs, ht, Matrix.mulVec_add]

/-- Kronecker coordinates of a tensor product of two modules with matrix coordinates. -/
theorem kron_coords {K : Type} [Field K] {a b : ℕ} {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e₁ : X ≃ₗ[K] (Fin a → K)) (e₂ : Y ≃ₗ[K] (Fin b → K))
    (f : X →ₗ[K] X) (h : Y →ₗ[K] Y) (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (hf : ∀ x, e₁ (f x) = A *ᵥ e₁ x)
    (hh : ∀ y, e₂ (h y) = B *ᵥ e₂ y) (t : X ⊗[K] Y) :
    ((TensorProduct.congr e₁ e₂).trans (kronEquiv K a b)) (TensorProduct.map f h t) =
      kron A B *ᵥ ((TensorProduct.congr e₁ e₂).trans (kronEquiv K a b)) t := by
  have : (TensorProduct.congr e₁ e₂).toLinearMap ∘ₗ TensorProduct.map f h =
      TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) ∘ₗ
        (TensorProduct.congr e₁ e₂).toLinearMap :=
    TensorProduct.ext' fun x y => by simp [hf, hh]
  simp only [LinearEquiv.trans_apply]
  rw [← kronEquiv_map]
  congr 1
  exact LinearMap.congr_fun this t

/-- The coordinates `X ≅ X ⊗ K ≅ (Fin (a * 1) → K)`, which turn `A` into `kron A 1`. -/
noncomputable def kronOneEquiv {K : Type} [Field K] {a : ℕ} {X : Type} [AddCommGroup X]
    [Module K X] (e₁ : X ≃ₗ[K] (Fin a → K)) : X ≃ₗ[K] (Fin (a * 1) → K) :=
  (TensorProduct.rid K X).symm.trans
    ((TensorProduct.congr e₁ (LinearEquiv.funUnique (Fin 1) K K).symm).trans (kronEquiv K a 1))

/-- `kronOneEquiv` intertwines an endomorphism with matrix `A` and `kron A 1`. -/
theorem kronOneEquiv_map {K : Type} [Field K] {a : ℕ} {X : Type} [AddCommGroup X] [Module K X]
    (e₁ : X ≃ₗ[K] (Fin a → K)) (f : X →ₗ[K] X) (A : Matrix (Fin a) (Fin a) K)
    (hf : ∀ x, e₁ (f x) = A *ᵥ e₁ x) (x : X) :
    kronOneEquiv e₁ (f x) = kron A (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ kronOneEquiv e₁ x := by
  have h := kron_coords e₁ (LinearEquiv.funUnique (Fin 1) K K).symm f LinearMap.id A 1 hf
    (fun y => by simp) (x ⊗ₜ 1)
  simpa [kronOneEquiv] using h

/-- `blockSum M 1` with an empty second block is `M`. -/
theorem blockSum_one_zero {K : Type} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    blockSum M (1 : Matrix (Fin 0) (Fin 0) K) = M := by
  ext i j
  have hi : finSumFinEquiv.symm i = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; rfl
  have hj : finSumFinEquiv.symm j = Sum.inl j := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]

/-- The factor matrix of a natural, dual or twisted factor is the matrix of `twistDualHom`. -/
theorem factorMat_glToF_slot {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    (h : GL (Fin n) K) (r : ℕ) (d : Bool) :
    factorMat p (fun _ => n) (fun _ => glToF (F := K) n h) ⟨0, d, r⟩ =
      ((twistDualHom p n r d h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  have hT : (glToF (F := K) n h).map (· ^ (p ^ r)) =
      ((twistHom p n r h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [glToF, twistHom, iterateFrobenius_def]
  cases d with
  | false => simpa [factorMat, twistDualHom] using hT
  | true =>
    simp only [factorMat, ↓reduceIte, twistDualHom, MonoidHom.coe_comp, Function.comp_apply,
      dualHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hT, Matrix.coe_units_inv]

/-- **The Kronecker coordinates of a cubic tensor product**: the Mathlib tensor product
`V^{[r₁]} ⊗ (V^{[r₂]} ⊗ V^{[r₃]})` of basic modules of a group `G → GL(n, K)` is isomorphic, as a
`G`-module, to the coordinate tensor module `glTensorRep p n [cubeComp s₁ s₂ s₃]` (`prelim:representations-groups-algebras`, `family:determinant-transfer`): the tensor product basis of the standard bases, reindexed by
`finProdFinEquiv`, turns `TensorProduct.map` into the Kronecker product (`kron_coords`). -/
theorem cubeRep_glTensor_equiv {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {G : Type} [Group G] (φ : G →* GL (Fin n) K) (s₁ s₂ s₃ : ℕ × Bool) :
    ∃ e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) ≃ₗ[K]
        (Fin (shapeDim (fun _ => n) [cubeComp s₁ s₂ s₃]) → K),
      ∀ g x, e (cubeRep ((matRep (twistDualHom p n s₁.1 s₁.2)).comp φ)
          ((matRep (twistDualHom p n s₂.1 s₂.2)).comp φ)
          ((matRep (twistDualHom p n s₃.1 s₃.2)).comp φ) g x) =
        glTensorRep (K := K) (F := K) p n [cubeComp s₁ s₂ s₃] (φ g) (e x) := by
  let e₃ : (Fin n → K) ≃ₗ[K] (Fin (n * 1) → K) := kronOneEquiv (LinearEquiv.refl K _)
  let e₂₃ : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin (n * (n * 1)) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₃).trans (kronEquiv K n (n * 1))
  let e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) ≃ₗ[K] (Fin (n * (n * (n * 1))) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₂₃).trans (kronEquiv K n (n * (n * 1)))
  refine ⟨e, fun g x => ?_⟩
  set A : ℕ × Bool → Matrix (Fin n) (Fin n) K :=
    fun s => ((twistDualHom p n s.1 s.2 (φ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hA : ∀ s v, matRep (twistDualHom p n s.1 s.2) (φ g) v = A s *ᵥ v := fun _ _ => rfl
  have h₃ : ∀ y, e₃ (matRep (twistDualHom p n s₃.1 s₃.2) (φ g) y) =
      kron (A s₃) (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ e₃ y :=
    kronOneEquiv_map _ _ _ fun y => hA s₃ y
  have h₂₃ : ∀ y, e₂₃ (TensorProduct.map (matRep (twistDualHom p n s₂.1 s₂.2) (φ g))
      (matRep (twistDualHom p n s₃.1 s₃.2) (φ g)) y) =
      kron (A s₂) (kron (A s₃) 1) *ᵥ e₂₃ y :=
    kron_coords _ _ _ _ _ _ (fun y => hA s₂ y) h₃
  have h := kron_coords (LinearEquiv.refl K (Fin n → K)) e₂₃
    (matRep (twistDualHom p n s₁.1 s₁.2) (φ g))
    (TensorProduct.map (matRep (twistDualHom p n s₂.1 s₂.2) (φ g))
      (matRep (twistDualHom p n s₃.1 s₃.2) (φ g))) (A s₁) (kron (A s₂) (kron (A s₃) 1))
    (fun y => hA s₁ y) h₂₃ x
  have hgl : ∀ v : Fin (n * (n * (n * 1))) → K,
      glTensorRep (K := K) (F := K) p n [cubeComp s₁ s₂ s₃] (φ g) v =
        kron (A s₁) (kron (A s₂) (kron (A s₃) 1)) *ᵥ v := by
    intro v
    let Fa := fun s : ℕ × Bool =>
      factorMat p (fun _ => n) (fun _ => glToF (F := K) n (φ g)) ⟨0, s.2, s.1⟩
    show Matrix.toLin' (blockSum (kron (Fa s₁) (kron (Fa s₂) (kron (Fa s₃)
      (1 : Matrix (Fin 1) (Fin 1) K)))) (1 : Matrix (Fin 0) (Fin 0) K)) v = _
    rw [blockSum_one_zero]
    simp only [Fa, factorMat_glToF_slot, Matrix.toLin'_apply, A]
  exact h.trans (hgl (e x)).symm

/-- **The coordinates of a basic module**: `V^{[r]}` (or its dual) of a group `G → GL(n, K)` is
isomorphic, as a `G`-module, to `glTensorRep p n [oneComp s]` (dimension `n * 1 + 0`, matrix
`blockSum (kron (factorMat f) 1) 1`). -/
theorem oneRep_glTensor_equiv {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {G : Type} [Group G] (φ : G →* GL (Fin n) K) (s : ℕ × Bool) :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin (shapeDim (fun _ => n) [oneComp s]) → K),
      ∀ g x, e ((matRep (twistDualHom p n s.1 s.2)).comp φ g x) =
        glTensorRep (K := K) (F := K) p n [oneComp s] (φ g) (e x) := by
  refine ⟨kronOneEquiv (LinearEquiv.refl K (Fin n → K)), fun g x => ?_⟩
  have hgl : ∀ v : Fin (n * 1) → K, glTensorRep (K := K) (F := K) p n [oneComp s] (φ g) v =
      kron ((twistDualHom p n s.1 s.2 (φ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ v := by
    intro v
    show Matrix.toLin' (blockSum (kron (factorMat p (fun _ => n)
      (fun _ => glToF (F := K) n (φ g)) ⟨0, s.2, s.1⟩) (1 : Matrix (Fin 1) (Fin 1) K))
        (1 : Matrix (Fin 0) (Fin 0) K)) v = _
    rw [blockSum_one_zero, factorMat_glToF_slot, Matrix.toLin'_apply]
  exact (kronOneEquiv_map _ _ _ (fun _ => rfl) x).trans
    (hgl (kronOneEquiv (LinearEquiv.refl K (Fin n → K)) x)).symm

/-- **One factor, odd characteristic** (`tensor:cubic-cohomology`, by `tensor:odd-cubic-cohomology` with
`P = J(T)`, `U = T`, for the product with one factor). -/
theorem tensor_cubic_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ s₃ : ℕ × Bool) :
    CubicVanish (oneRep p F s₁) (oneRep p F s₂) (oneRep p F s₃) := by
  obtain ⟨e, he⟩ := cubeRep_glTensor_equiv (p := p) F.derived.subtype s₁ s₂ s₃
  set JT := pairingSub (oneRep p F s₁) (oneRep p F s₂) (oneRep p F s₃)
  let P' : AddSubgroup (Fin (shapeDim (fun _ => n) [cubeComp s₁ s₂ s₃]) → K) :=
    JT.toAddSubgroup.comap e.symm.toLinearMap.toAddMonoidHom
  have hP' : ∀ x, x ∈ JT.toAddSubgroup ↔ e x ∈ P' := fun x => by
    simp [P']
  let ρ₀ : Representation K F.derived (Fin (shapeDim (fun _ => n) [cubeComp s₁ s₂ s₃]) → K) :=
    (glTensorRep (K := K) (F := K) p n [cubeComp s₁ s₂ s₃]).comp F.derived.subtype
  let π : (Fin 1 → F.derived) →* F.derived := Pi.evalMonoidHom (fun _ : Fin 1 => F.derived) 0
  have hπ : Function.Surjective π := fun a => ⟨fun _ => a, rfl⟩
  have hodd : P' ≤ ⊤ → IsInv (ρ₀.comp π) ⊤ → IsInv (ρ₀.comp π) P' →
      H0QuotZero (ρ₀.comp π) ⊤ P' ∧ H1QuotZero (ρ₀.comp π) ⊤ P' :=
    tensor_odd_cubic_cohomology (Fs := fun _ : Fin 1 => ⟨K, n, F⟩) hp (fun _ => ⟨hV, hS⟩) 0
      [cubeComp s₁ s₂ s₃] (fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        exact ⟨⟨1, rfl⟩, le_rfl⟩) P' ⊤
  obtain ⟨h0, h1⟩ := hodd le_top (fun _ _ _ => AddSubgroup.mem_top _) (by
    intro g x hx
    have hx' : e.symm x ∈ JT := by simpa [P'] using hx
    have hg := he (π g) (e.symm x)
    rw [e.apply_symm_apply] at hg
    show e.symm (ρ₀ (π g) x) ∈ JT
    change e.symm (glTensorRep (K := K) (F := K) p n [cubeComp s₁ s₂ s₃]
      (F.derived.subtype (π g)) x) ∈ JT
    rw [← hg, e.symm_apply_apply]
    exact pairingSub_invariant _ _ _ (π g) hx')
  exact ⟨h0QuotZero_of_equiv _ ρ₀ e he (fun _ => by simp) hP' (h0QuotZero_of_comp_surj ρ₀ π h0),
    h1QuotZero_of_equiv _ ρ₀ e he (fun _ => by simp) hP' (h1QuotZero_of_comp_surj ρ₀ π hπ h1)⟩

/-- **One factor, special linear, characteristic 2** (`tensor:cubic-cohomology`): `tensor:gl-cohomology`
gives `H^1(D, T) = 0` and `H^1(D, J(T)) = H^2(D, J(T)) = 0` (`J(T)` is a direct sum of natural
twists), and `T^D = 0`; `family:quotient-cocycles` concludes. -/
theorem tensor_cubic_sl {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} (hn : 64 ≤ n)
    (s₁ s₂ s₃ : ℕ × Bool) :
    CubicVanish (oneRep 2 (ClForm.linear (K := K) (n := n)) s₁)
      (oneRep 2 (ClForm.linear (K := K) (n := n)) s₂)
      (oneRep 2 (ClForm.linear (K := K) (n := n)) s₃) := by
  obtain ⟨e, he⟩ := cubeRep_glTensor_equiv (p := 2) (slG K n).subtype s₁ s₂ s₃
  have hgl := tensor_gl_cohomology (K := K) (by omega) (slG K n) le_rfl
  have hI := tensor_gl_cohomology_invariants (K := K) (by omega) (slG K n) le_rfl
  have hinj := binary_pairingMap_injective (ClForm.linear (K := K) (n := n)) trivial (by omega)
    s₁ s₂ s₃
  have hnat : ∀ s : ℕ × Bool, H1Zero (oneRep 2 (ClForm.linear (K := K) (n := n)) s) ∧
      H2Zero (oneRep 2 (ClForm.linear (K := K) (n := n)) s) := by
    intro s
    obtain ⟨e₁, he₁⟩ := oneRep_glTensor_equiv (p := 2) (slG K n).subtype s
    obtain ⟨h1, h2⟩ := hgl.2 (oneComp s) rfl
    exact ⟨h1QuotZero_of_equiv _ _ e₁ he₁ (fun _ => by simp) (mem_bot_iff_of_equiv e₁) h1,
      h2QuotZero_of_equiv _ _ e₁ he₁ (fun _ => by simp) (mem_bot_iff_of_equiv e₁) h2⟩
  apply cubicVanish_of_cohomology
  · rw [← h0Zero_iff_invariants]
    exact h0QuotZero_of_equiv _ _ e he (fun _ => by simp) (mem_bot_iff_of_equiv e)
      (hI (cubeComp s₁ s₂ s₃) ⟨1, rfl⟩ (by simp [cubeComp]))
  · exact h1QuotZero_of_equiv _ _ e he (fun _ => by simp) (mem_bot_iff_of_equiv e)
      (hgl.1 (cubeComp s₁ s₂ s₃) rfl)
  · exact (pairingSub_cohomology_of_injective _ _ _ hinj).1
      ⟨(hnat s₁).1, (hnat s₂).1, (hnat s₃).1⟩
  · exact (pairingSub_cohomology_of_injective _ _ _ hinj).2
      ⟨(hnat s₁).2, (hnat s₂).2, (hnat s₃).2⟩

/-- **Dual occurrences for a symplectic group** (`tensor:omega-cubic-cohomology`, "use the polar form to identify
dual occurrences", in the orthogonal proof; the symplectic case is the same device): for
`g ∈ Sp(J)`, `(g^{[r]})^{-t} = J^{[r]} g^{[r]} (J^{[r]})^{-1}`, so
`x ↦ (J^{[r]})^{-1} x` is an isomorphism from the dual twisted module onto the twisted module
(apply the entrywise Frobenius ring homomorphism to `gᵗ J g = J`). -/
theorem sp_dual_equiv {K : Type} [Field K] [CharP K 2] {N : ℕ} (J : Matrix (Fin N) (Fin N) K)
    (hJ : (ClForm.symplectic J).Valid) (s : ℕ × Bool) :
    ∃ e : (Fin N → K) ≃ₗ[K] (Fin N → K),
      ∀ g x, e (oneRep 2 (ClForm.symplectic J) s g x) = Cited.spTwistRep J s.1 g (e x) := by
  obtain ⟨r, d⟩ := s
  cases d with
  | false => exact ⟨LinearEquiv.refl K _, fun g x => rfl⟩
  | true =>
    set φ := iterateFrobenius K 2 r
    set Jr := J.map φ
    have hJr : IsUnit Jr.det := by
      rw [show Jr.det = φ J.det from (RingHom.map_det φ J).symm]
      exact hJ.2.2.map φ
    refine ⟨LinearEquiv.ofLinearMap (Matrix.toLin' Jr⁻¹) (Matrix.toLin' Jr) ?_ ?_, fun g x => ?_⟩
    · rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hJr, Matrix.toLin'_one]
    · rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hJr, Matrix.toLin'_one]
    set M : Matrix (Fin N) (Fin N) K := ((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)
    have hM : Mᵀ * J * M = J := by
      have h := g.2
      change (M.map (RingHom.id K))ᵀ * J * M = J at h
      simpa using h
    set Mr := M.map φ
    have hMr : Mrᵀ * Jr * Mr = Jr := by
      have := congrArg (fun A => A.map φ) hM
      simpa [Matrix.map_mul, Matrix.transpose_map, Mr, Jr] using this
    have hMru : IsUnit Mr.det := by
      rw [show Mr.det = φ M.det from (RingHom.map_det φ M).symm]
      exact ((Matrix.isUnit_iff_isUnit_det M).1 (Units.isUnit (g : GL (Fin N) K))).map φ
    -- `Jr⁻¹ (Mr⁻¹)ᵀ = Mr Jr⁻¹`
    have key : Jr⁻¹ * (Mr⁻¹)ᵀ = Mr * Jr⁻¹ := by
      have h1 : (Mr⁻¹)ᵀ * Mrᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hMru, Matrix.transpose_one]
      have h2 : (Mr⁻¹)ᵀ * Jr = Jr * Mr := by
        calc (Mr⁻¹)ᵀ * Jr = (Mr⁻¹)ᵀ * (Mrᵀ * Jr * Mr) := by rw [hMr]
          _ = ((Mr⁻¹)ᵀ * Mrᵀ) * Jr * Mr := by simp only [Matrix.mul_assoc]
          _ = Jr * Mr := by rw [h1, Matrix.one_mul]
      calc Jr⁻¹ * (Mr⁻¹)ᵀ = Jr⁻¹ * ((Mr⁻¹)ᵀ * Jr) * Jr⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJr, Matrix.mul_one]
        _ = Jr⁻¹ * (Jr * Mr) * Jr⁻¹ := by rw [h2]
        _ = Mr * Jr⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJr, Matrix.one_mul]
    have htw : ((twistHom 2 N r (g : GL (Fin N) K) : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) =
        Mr := rfl
    have hdual : (((twistDualHom 2 N r true) (g : GL (Fin N) K) : GL (Fin N) K) :
        Matrix (Fin N) (Fin N) K) = (Mr⁻¹)ᵀ := by
      simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply, dualHom,
        MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Matrix.coe_units_inv, htw]
    show Jr⁻¹ *ᵥ ((((twistDualHom 2 N r true) (g : GL (Fin N) K) : GL (Fin N) K) :
      Matrix (Fin N) (Fin N) K) *ᵥ x) = Mr *ᵥ (Jr⁻¹ *ᵥ x)
    rw [hdual, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key]

/-- **The field of a unitary group** (`family:classical-groups-over-finite-fields`): a finite field of characteristic 2 with a
nontrivial involutive automorphism `σ` has order `2^{2f}`, `f ≥ 1`: `σ` has order two in the Galois
group of `K/F_2`, whose order is `[K : F_2]`. -/
theorem card_of_unitary_valid {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} (σ : K ≃+* K)
    (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid) :
    ∃ f, 1 ≤ f ∧ Fintype.card K = 2 ^ (2 * f) := by
  classical
  obtain ⟨hσ1, hσ2, -, -⟩ := hV
  let _ := ZMod.algebra K 2
  have hcomm : ∀ x : ZMod 2, σ (algebraMap (ZMod 2) K x) = algebraMap (ZMod 2) K x := fun x =>
    congrArg (fun φ : ZMod 2 →+* K => φ x)
      (Subsingleton.elim ((σ : K →+* K).comp (algebraMap (ZMod 2) K)) (algebraMap (ZMod 2) K))
  let σ' : K ≃ₐ[ZMod 2] K := AlgEquiv.ofRingEquiv (f := σ) hcomm
  have h2 : σ' ^ 2 = 1 := by
    ext x
    simp [sq, σ', hσ2]
  have h1 : σ' ≠ 1 := by
    intro h
    apply hσ1
    ext x
    have := congrArg (fun τ : K ≃ₐ[ZMod 2] K => τ x) h
    simpa [σ'] using this
  have hord : orderOf σ' = 2 := orderOf_eq_prime h2 h1
  have hdvd : 2 ∣ Module.finrank (ZMod 2) K := by
    rw [← IsGalois.card_aut_eq_finrank]
    have := orderOf_dvd_natCard σ'
    rwa [hord] at this
  have hpos : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
  obtain ⟨f, hf⟩ := hdvd
  refine ⟨f, by omega, ?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card, hf]

/-- A Witt-index bound passes to smaller bounds: a totally singular subspace contains totally
singular subspaces of every smaller dimension (the span of part of a basis). -/
theorem ClForm.wittGE_mono_le {K : Type} [Field K] {n : ℕ} (F : ClForm K n) {w w' : ℕ}
    (hw : w ≤ w') (hF : F.WittGE w') : F.WittGE w := by
  -- a subspace of dimension `w` inside one of dimension `w' ≥ w`
  have sub : ∀ U : Submodule K (Fin n → K), Module.finrank K U = w' →
      ∃ U' ≤ U, Module.finrank K U' = w := by
    intro U hU
    let b := Module.finBasis K U
    have hle : w ≤ Module.finrank K U := hU ▸ hw
    let v : Fin w → (Fin n → K) := fun i => (b (Fin.castLE hle i) : Fin n → K)
    have hv : LinearIndependent K v :=
      ((b.linearIndependent.comp _ (Fin.castLE_injective hle)).map' U.subtype
        (Submodule.ker_subtype U))
    refine ⟨Submodule.span K (Set.range v), ?_, ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b (Fin.castLE hle i)).2
    · rw [finrank_span_eq_card hv, Fintype.card_fin]
  cases F with
  | linear => trivial
  | symplectic J =>
    obtain ⟨U, hU, hP⟩ := hF
    obtain ⟨U', hle, hU'⟩ := sub U hU
    exact ⟨U', hU', fun u hu v hv => hP u (hle hu) v (hle hv)⟩
  | unitary σ H =>
    obtain ⟨U, hU, hP⟩ := hF
    obtain ⟨U', hle, hU'⟩ := sub U hU
    exact ⟨U', hU', fun u hu v hv => hP u (hle hu) v (hle hv)⟩
  | orthogonal Q =>
    obtain ⟨U, hU, hP⟩ := hF
    obtain ⟨U', hle, hU'⟩ := sub U hU
    exact ⟨U', hU', fun u hu => hP u (hle hu)⟩

/-- **One factor** of `tensor:cubic-cohomology`: for one stable derived
classical group in any characteristic and three basic modules, `(T/J(T))^D = 0` and
`H^1(D, T/J(T)) = 0`. -/
theorem tensor_cubic_one_factor {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ s₃ : ℕ × Bool) :
    CubicVanish (oneRep p F s₁) (oneRep p F s₂) (oneRep p F s₃) := by
  by_cases hp : p = 2
  · subst hp
    cases F with
    | linear => exact tensor_cubic_sl hS.1 s₁ s₂ s₃
    | symplectic J =>
      obtain ⟨m, -, hmn, -⟩ := exists_hyp_basis J hV.1 hV.2.1 hV.2.2
      subst hmn
      obtain ⟨e₁, he₁⟩ := sp_dual_equiv J hV s₁
      obtain ⟨e₂, he₂⟩ := sp_dual_equiv J hV s₂
      obtain ⟨e₃, he₃⟩ := sp_dual_equiv J hV s₃
      exact cubicVanish_of_equiv _ _ _ _ _ _ e₁ e₂ e₃ he₁ he₂ he₃
        (tensor_sp_cubic_cohomology (by have := hS.1; omega) J hV s₁.1 s₂.1 s₃.1)
    | unitary σ H =>
      obtain ⟨f, hf, hK⟩ := card_of_unitary_valid σ H hV
      exact tensor_su_cubic_cohomology hf hK (by have := hS.1; omega) σ H hV ![s₁, s₂, s₃]
    | orthogonal Q =>
      have hJt : (polarMat Q)ᵀ = -polarMat Q := by
        rw [polarMat_transpose]
        ext i j
        simp [CharTwo.neg_eq]
      obtain ⟨m, -, hmn, -⟩ := exists_hyp_basis (polarMat Q) hJt (polarMat_diag Q)
        (isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV))
      subst hmn
      exact tensor_omega_cubic_cohomology (by have := hS.1; omega) Q hV
        (ClForm.wittGE_mono_le _ (by norm_num) hS.2) ![s₁, s₂, s₃]
  · exact tensor_cubic_odd hp F hV hS s₁ s₂ s₃

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] in
/-- A slot representation is a basic module of one factor, pulled back along the evaluation. -/
theorem sRep_slot (i : Fin t) (r : ℕ) (d : Bool) :
    sRep (Fm := Fm) p (i, r, d) =
      (oneRep p (Fm i) (r, d)).comp (Pi.evalMonoidHom (fun j => (Fm j).derived) i) :=
  rfl

/-- **Untwisting fixed vectors**: if a group `D ≤ GL(n, K)` fixes no nonzero column vector and no
nonzero row vector, then no twisted natural module `V^{[r]}` or its dual has a nonzero `D`-fixed
vector (the Frobenius of the finite field is bijective, and `(g^{-t}) v = v` means `vᵗ g = vᵗ`). -/
theorem twistDual_h0Zero_of_fixed {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (D : Subgroup (GL (Fin n) K))
    (hcol : ∀ w : Fin n → K, (∀ g ∈ D, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = w) → w = 0)
    (hrow : ∀ w : Fin n → K, (∀ g ∈ D, w ᵥ* (g : Matrix (Fin n) (Fin n) K) = w) → w = 0)
    (s : ℕ × Bool) : H0Zero ((matRep (twistDualHom p n s.1 s.2)).comp D.subtype) := by
  obtain ⟨r, d⟩ := s
  set φ : K →+* K := iterateFrobenius K p r
  have hφ : Function.Bijective φ := ⟨φ.injective, Finite.surjective_of_injective φ.injective⟩
  intro v _ hv
  have hfix : ∀ g ∈ D, matRep (twistDualHom p n r d) g v = v := fun g hg => by
    have := hv ⟨g, hg⟩
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  rw [AddSubgroup.mem_bot]
  choose w hw using fun i => hφ.2 (v i)
  have hvw : v = φ ∘ w := funext fun i => (hw i).symm
  have htw : ∀ g : GL (Fin n) K,
      ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (g : Matrix (Fin n) (Fin n) K).map φ := fun _ => rfl
  suffices hw0 : w = 0 by rw [hvw, hw0]; funext i; simp
  cases d with
  | false =>
    refine hcol w fun g hg => funext fun i => φ.injective ?_
    rw [RingHom.map_mulVec, ← htw, ← hvw]
    exact (congrFun (hfix g hg) i).trans (hw i).symm
  | true =>
    refine hrow w fun g hg => funext fun i => φ.injective ?_
    rw [RingHom.map_vecMul, ← htw, ← hvw]
    set Mr := ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have hMr : IsUnit Mr.det := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
    have hdual : (((twistDualHom p n r true) g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (Mr⁻¹)ᵀ := by
      simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply, dualHom,
        MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Matrix.coe_units_inv]
    have h1 : (Mr⁻¹)ᵀ *ᵥ v = v := by
      have := hfix g hg
      rwa [matRep_apply, hdual] at this
    have h2 : v = Mrᵀ *ᵥ v := by
      conv_rhs => rw [← h1]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hMr,
        Matrix.transpose_one, Matrix.one_mulVec]
    rw [← Matrix.mulVec_transpose, ← h2]
    exact (hw i).symm

/-- **The special linear group fixes no nonzero vector**: the transvections `1 + E_{ij}` lie in
`SL_n(K)`, `n ≥ 2`. -/
theorem slG_fixed {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (∀ w : Fin n → K, (∀ g ∈ slG K n, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = w) → w = 0) ∧
    (∀ w : Fin n → K, (∀ g ∈ slG K n, w ᵥ* (g : Matrix (Fin n) (Fin n) K) = w) → w = 0) := by
  have hT : ∀ i j : Fin n, i ≠ j → ∃ g ∈ slG K n,
      (g : Matrix (Fin n) (Fin n) K) = Matrix.transvection i j 1 := by
    intro i j hij
    refine ⟨⟨Matrix.transvection i j 1, Matrix.transvection i j (-1), ?_, ?_⟩, ?_, rfl⟩
    · rw [Matrix.transvection_mul_transvection_same _ _ hij]; simp
    · rw [Matrix.transvection_mul_transvection_same _ _ hij]; simp
    · show Matrix.GeneralLinearGroup.det _ = 1
      ext
      simp [Matrix.det_transvection_of_ne _ _ hij]
  have hoth : ∀ j : Fin n, ∃ i, i ≠ j := fun j =>
    if hj : (j : ℕ) = 0 then ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    else ⟨⟨0, by omega⟩, fun h => hj (by simp [Fin.ext_iff] at h; omega)⟩
  constructor
  · intro w hw
    funext j
    obtain ⟨i, hij⟩ := hoth j
    obtain ⟨g, hg, hgT⟩ := hT i j hij
    have := congrFun (hw g hg) i
    rw [hgT, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at this
    simpa [Matrix.mulVec, dotProduct, Matrix.single_apply] using this
  · intro w hw
    funext i
    obtain ⟨j, hji⟩ := hoth i
    obtain ⟨g, hg, hgT⟩ := hT i j (Ne.symm hji)
    have := congrFun (hw g hg) j
    rw [hgT, Matrix.transvection, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply] at this
    simpa [Matrix.vecMul, dotProduct, Matrix.single_apply] using this

/-- The quadratic form of an alternating matrix vanishes: `u ⬝ J u = 0`. -/
theorem alt_dot_self {K : Type} [Field K] {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J)
    (hJd : ∀ i, J i i = 0) (u : Fin n → K) : u ⬝ᵥ J *ᵥ u = 0 := by
  have hJs : ∀ i j, J j i = - J i j := fun i j => by
    have := congrFun (congrFun hJ i) j
    simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have key : ∀ i j : Fin n, u i * (J i j * u j) =
      (if i < j then u i * (J i j * u j) else 0) - (if j < i then u j * (J j i * u i) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hJd]
    · simp [h, not_lt.2 h.le, hJs i j]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then u j * (J j i * u i) else 0), sub_self]

/-- **The symplectic group fixes no nonzero vector**: the symplectic transvections
`x ↦ x + (uᵗ J x) u` lie in `Sp(J)`, and `J` is invertible. -/
theorem spG_fixed {K : Type} [Field K] {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.symplectic J).Valid) :
    (∀ w : Fin n → K, (∀ g ∈ spG J, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = w) → w = 0) ∧
    (∀ w : Fin n → K, (∀ g ∈ spG J, w ᵥ* (g : Matrix (Fin n) (Fin n) K) = w) → w = 0) := by
  obtain ⟨hJ, hJd, hJu⟩ := hV
  -- the transvection of `u`
  have htr : ∀ u : Fin n → K, ∃ g ∈ spG J, (g : Matrix (Fin n) (Fin n) K) =
      1 + Matrix.vecMulVec u (u ᵥ* J) := by
    intro u
    have hua : (u ᵥ* J) ⬝ᵥ u = 0 := by
      rw [← Matrix.dotProduct_mulVec]; exact alt_dot_self J hJ hJd u
    have hJu' : J *ᵥ u = -(u ᵥ* J) := by
      rw [← Matrix.mulVec_transpose J u, hJ, Matrix.neg_mulVec, neg_neg]
    have hsq : Matrix.vecMulVec u (u ᵥ* J) * Matrix.vecMulVec u (u ᵥ* J) = 0 := by
      rw [Matrix.vecMulVec_mul_vecMulVec, hua, zero_smul, Matrix.vecMulVec_zero]
    refine ⟨⟨1 + Matrix.vecMulVec u (u ᵥ* J), 1 - Matrix.vecMulVec u (u ᵥ* J), ?_, ?_⟩, ?_, rfl⟩
    · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hsq]; simp
    · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hsq]; simp
    · show ((1 + Matrix.vecMulVec u (u ᵥ* J)).map (RingHom.id K))ᵀ * J *
        (1 + Matrix.vecMulVec u (u ᵥ* J)) = J
      rw [show (1 + Matrix.vecMulVec u (u ᵥ* J)).map (RingHom.id K) =
          1 + Matrix.vecMulVec u (u ᵥ* J) from Matrix.map_id' _, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_vecMulVec]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.add_mulVec, hJu',
        Matrix.vecMulVec_mulVec, hua, MulOpposite.op_zero, zero_smul, add_zero,
        Matrix.neg_vecMulVec]
      abel
  have hrowJ : ∀ i, (Pi.single i 1 : Fin n → K) ᵥ* J ≠ 0 := fun i h => by
    have hinj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).2 hJu)
    have : (Pi.single i 1 : Fin n → K) = 0 := hinj (by simp only [h, Matrix.zero_vecMul])
    simpa using congrFun this i
  constructor
  · intro w hw
    have hJw : J *ᵥ w = 0 := by
      funext i
      obtain ⟨g, hg, hgt⟩ := htr (Pi.single i 1)
      have h := congrFun (hw g hg) i
      rw [hgt, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec] at h
      simp only [Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Pi.single_eq_same, one_mul, add_eq_left] at h
      rw [← Matrix.dotProduct_mulVec] at h
      simpa [single_dotProduct] using h
    have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).2 hJu)
    exact hinj (by rw [hJw, Matrix.mulVec_zero])
  · intro w hw
    funext i
    obtain ⟨g, hg, hgt⟩ := htr (Pi.single i 1)
    have h := hw g hg
    rw [hgt, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec, add_eq_left,
      smul_eq_zero] at h
    rcases h with h | h
    · simpa [dotProduct_single] using h
    · exact absurd h (hrowJ i)

/-- **The unitary and orthogonal derived groups fix no nonzero vector**, as column or as row
vectors, in the stable range (used at `tensor:cubic-cohomology`, "the first natural module also
has zero fixed space", and at `tensor:cubic-cohomology`, "the natural factor `V_2` has no invariants").

Proof: the natural module of `F.derived` is irreducible (`P6bPrSteps.clForm_irr_cent`: unitary
transvections `x ↦ x + a h(u, x) u` along isotropic `u` lie in `SU_n`, Siegel transformations in
`Ω(Q)`; `GroupIso.Deg2.R2bIndex.su_irreducible`, `omega_irreducible`), and so is the dual module
`g ↦ (g⁻¹)ᵀ` (`P6bPrSteps.irredFam_dual`); an irreducible module of dimension at least `2` has no
nonzero fixed vector, and `w ᵥ* g⁻¹ = w` says that `w` is fixed by the dual action `(g⁻¹)ᵀ` of
`g`. The argument works for all four types, so the type hypothesis `_hF` is not used. -/
theorem unitary_orthogonal_fixed {K : Type} [Field K] [Fintype K] {n : ℕ} (F : ClForm K n)
    (hV : F.Valid) (hS : F.Stable) (_hF : F.IsOrthogonal ∨ ∃ σ H, F = ClForm.unitary σ H) :
    (∀ w : Fin n → K, (∀ g ∈ F.derived, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = w) → w = 0) ∧
    (∀ w : Fin n → K, (∀ g ∈ F.derived, w ᵥ* (g : Matrix (Fin n) (Fin n) K) = w) → w = 0) := by
  have hn : 2 ≤ n := by have := hS.1; omega
  obtain ⟨hI, -⟩ := P6bPrSteps.clForm_irr_cent F hV hn (by norm_num : 4 ≤ 32) hS.2
  refine ⟨fun w hw => hI.fixed_eq_zero hn fun g => hw g g.2, fun w hw => ?_⟩
  refine (P6bPrSteps.irredFam_dual _ hI).fixed_eq_zero hn fun g => ?_
  rw [Matrix.mulVec_transpose]
  exact hw _ (F.derived.inv_mem g.2)

/-- **Natural modules have no fixed vectors** (used at `tensor:cubic-cohomology`, "the first natural
module also has zero fixed space", and at `tensor:cubic-cohomology`, "the natural factor `V_2` has no
invariants"): for a stable derived classical group `D ≤ GL(n, K)`, the
twisted natural module `V^{[r]}` and its dual have no nonzero `D`-fixed vector
(`twistDual_h0Zero_of_fixed`, with `slG_fixed`, `spG_fixed` and `unitary_orthogonal_fixed`). -/
theorem oneRep_h0Zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
    {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s : ℕ × Bool) :
    H0Zero (oneRep p F s) := by
  cases F with
  | linear =>
    obtain ⟨hc, hr⟩ := slG_fixed (K := K) (n := n) (by have := hS.1; omega)
    exact twistDual_h0Zero_of_fixed _ hc hr s
  | symplectic J =>
    obtain ⟨hc, hr⟩ := spG_fixed J hV
    exact twistDual_h0Zero_of_fixed _ hc hr s
  | unitary σ H =>
    obtain ⟨hc, hr⟩ := unitary_orthogonal_fixed _ hV hS (Or.inr ⟨σ, H, rfl⟩)
    exact twistDual_h0Zero_of_fixed _ hc hr s
  | orthogonal Q =>
    obtain ⟨hc, hr⟩ := unitary_orthogonal_fixed _ hV hS (Or.inl trivial)
    exact twistDual_h0Zero_of_fixed _ hc hr s

omit [Fintype K] in
/-- The slot representations depend only on their own coordinate. -/
theorem sRep_apply_eq (s : Slot t) {g g' : KProd K ns Fm} (h : g s.1 = g' s.1) :
    sRep (Fm := Fm) p s g = sRep (Fm := Fm) p s g' := by
  obtain ⟨i, r, d⟩ := s
  rw [sRep_slot]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply]
  rw [show g i = g' i from h]

omit [Fintype K] in
/-- An element supported on another factor acts trivially on a slot. -/
theorem sRep_mulSingle_ne (s : Slot t) {i : Fin t} (h : s.1 ≠ i) (a : (Fm i).derived) :
    sRep (Fm := Fm) p s (Pi.mulSingle i a) = 1 := by
  rw [sRep_apply_eq (Fm := Fm) s (g' := 1) (by simp [h]), map_one]

/-- A slot module has no fixed vectors under its own factor. -/
theorem sRep_h0Zero_single (hF : KProd.InRange Fm 64 32) (s : Slot t) :
    H0Zero ((sRep (Fm := Fm) p s).comp
      (MonoidHom.mulSingle (fun j => (Fm j).derived) s.1)) := by
  obtain ⟨i, r, d⟩ := s
  have h := oneRep_h0Zero (p := p) (Fm i) (hF i).1 ⟨(hF i).2.1, (hF i).2.2⟩ (r, d)
  intro x hx hfix
  exact h x hx fun a => by
    have := hfix a
    simpa [sRep_slot] using this

/-- A slot module has no fixed vectors under the product. -/
theorem sRep_h0Zero (hF : KProd.InRange Fm 64 32) (s : Slot t) : H0Zero (sRep (Fm := Fm) p s) :=
  h0QuotZero_of_comp_surj _ _ (sRep_h0Zero_single hF s)

/-- The product `D` of stable derived classical groups is perfect
(`Cited.steinberg81_derived_perfect_centralExt_split` for each factor). -/
theorem kProd_perfect (q : ℕ) [Fact q.Prime] [CharP K q] (hF : KProd.InRange Fm 64 32) :
    commutator (KProd K ns Fm) = ⊤ :=
  commutator_pi_eq_top fun j =>
    (Cited.steinberg81_derived_perfect_centralExt_split (p := q) (Fm j) (hF j).1
      (Or.inl ⟨(hF j).2.1, (hF j).2.2⟩)).1

/-- `B = (T_a ⊗ T_b)^D` vanishes when the factor of `T_a` is not that of `T_b`. -/
theorem slot_pair_invariants_left (hF : KProd.InRange Fm 64 32) (a b : Slot t) (h : a.1 ≠ b.1) :
    ((sRep (Fm := Fm) p a).tprod (sRep (Fm := Fm) p b)).invariants = ⊥ :=
  tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle (fun j => (Fm j).derived) a.1)
    (sRep_h0Zero_single hF a) fun x => sRep_mulSingle_ne b (Ne.symm h) x

/-- `B = (T_a ⊗ T_b)^D` vanishes when the factor of `T_b` is not that of `T_a`. -/
theorem slot_pair_invariants_right (hF : KProd.InRange Fm 64 32) (a b : Slot t) (h : b.1 ≠ a.1) :
    ((sRep (Fm := Fm) p a).tprod (sRep (Fm := Fm) p b)).invariants = ⊥ :=
  tprod_invariants_eq_bot_right _ _ (MonoidHom.mulSingle (fun j => (Fm j).derived) b.1)
    (fun x => sRep_mulSingle_ne a (Ne.symm h) x) (sRep_h0Zero_single hF b)

omit [Fintype K] in
/-- The inclusion of the zero submodule is the zero map. -/
theorem submodule_bot_subtype {k V : Type} [Field k] [AddCommGroup V] [Module k V] :
    (⊥ : Submodule k V).subtype = 0 := by
  ext ⟨x, hx⟩
  simpa using hx

/-- **The first position on its own factor** (`tensor:cubic-cohomology`). If the factor of `T₁` occurs
in no other position, then `B₂ = B₃ = 0` (the factor of `T₁` fixes no vector of `T₁`), so
`J(T) = T₁ ⊗ B₁` with `B₁ = (T₂ ⊗ T₃)^D`, and `T/J(T) ≅ T₁ ⊗ (W/W^D)`, `W = T₂ ⊗ T₃`.
`(W/W^D)^D = 0` because `D` is perfect (`Cited.steinberg81_derived_perfect_centralExt_split`;
`h0QuotZero_invariants_of_perfect`), `T₁^D = 0` (`oneRep_h0Zero`), and `family:product-cocycles`
(`two_block_cohomology`, along `piSelect : D × D → D`) gives the claim. -/
theorem tensor_cubic_lonely₁ (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t)
    (h₂ : s₁.1 ≠ s₂.1) (h₃ : s₁.1 ≠ s₃.1) :
    CubicVanish (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) := by
  set ρ₁ := sRep (Fm := Fm) p s₁
  set ρ₂ := sRep (Fm := Fm) p s₂
  set ρ₃ := sRep (Fm := Fm) p s₃
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ := slot_pair_invariants_left hF s₁ s₃ h₃
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ := slot_pair_invariants_left hF s₁ s₂ h₂
  set e := TensorProduct.comm K ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))
    (Fin (ns s₁.1) → K)
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₁ ρ₂ ρ₃).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₂, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.rTensor_zero, LinearMap.comp_zero, LinearMap.range_zero, sup_bot_eq]
    rw [← LinearMap.comm_comp_rTensor_comp_comm_eq, LinearMap.range_comp,
      LinearEquiv.range_comp]
  have he : ∀ (x y : KProd K ns Fm) u,
      e (TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect s₁.1 (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect s₁.1 (x, y)) = ρ₁ y :=
      sRep_apply_eq s₁ (piSelect_apply_self _ x y)
    have e₂ : ρ₂ (piSelect s₁.1 (x, y)) = ρ₂ x :=
      sRep_apply_eq s₂ (piSelect_apply_ne (Ne.symm h₂) x y)
    have e₃ : ρ₃ (piSelect s₁.1 (x, y)) = ρ₃ x :=
      sRep_apply_eq s₃ (piSelect_apply_ne (Ne.symm h₃) x y)
    suffices H : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect s₁.1 (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun H u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have hI : ∀ g, pB₁ ρ₂ ρ₃ ≤ (pB₁ ρ₂ ρ₃).comap ((ρ₂.tprod ρ₃) g) := fun g x hx h => by
    show (ρ₂.tprod ρ₃) h ((ρ₂.tprod ρ₃) g x) = (ρ₂.tprod ρ₃) g x
    rw [hx g, hx h]
  have hX : H0QuotZero (ρ₂.tprod ρ₃) ⊤ (pB₁ ρ₂ ρ₃).toAddSubgroup :=
    h0QuotZero_invariants_of_perfect _ (kProd_perfect p hF)
  have h2b := two_block_cohomology (piSelect (H := fun j => (Fm j).derived) s₁.1)
    (piSelect_surjective _) (ρ₂.tprod ρ₃) ρ₁ (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₁ ρ₂ ρ₃) hI hX
    (sRep_h0Zero hF s₁)
  unfold CubicVanish
  rw [hJ]
  exact h2b

/-- **The second position on its own factor** (`tensor:cubic-cohomology`): as `tensor_cubic_lonely₁`,
with `J(T) = κ₂(B₂ ⊗ T₂)`, `B₂ = (T₁ ⊗ T₃)^D`. -/
theorem tensor_cubic_lonely₂ (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t)
    (h₁ : s₂.1 ≠ s₁.1) (h₃ : s₂.1 ≠ s₃.1) :
    CubicVanish (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) := by
  set ρ₁ := sRep (Fm := Fm) p s₁
  set ρ₂ := sRep (Fm := Fm) p s₂
  set ρ₃ := sRep (Fm := Fm) p s₃
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ := slot_pair_invariants_left hF s₂ s₃ h₃
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ := slot_pair_invariants_right hF s₁ s₂ h₁
  set e := (TensorProduct.assoc K (Fin (ns s₁.1) → K) (Fin (ns s₃.1) → K)
    (Fin (ns s₂.1) → K)).trans (LinearEquiv.lTensor (Fin (ns s₁.1) → K)
      (TensorProduct.comm K (Fin (ns s₃.1) → K) (Fin (ns s₂.1) → K)))
  have hκ : (kappa₂ : _ →ₗ[K] (Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K]
      (Fin (ns s₃.1) → K))) = e.toLinearMap :=
    TensorProduct.ext_threefold fun a b c => by simp [kappa₂, e]
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₂ ρ₁ ρ₃).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₁, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, sup_bot_eq, bot_sup_eq]
    rw [LinearMap.range_comp, hκ]
  have he : ∀ (x y : KProd K ns Fm) u,
      e (TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect s₂.1 (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect s₂.1 (x, y)) = ρ₁ x :=
      sRep_apply_eq s₁ (piSelect_apply_ne (Ne.symm h₁) x y)
    have e₂ : ρ₂ (piSelect s₂.1 (x, y)) = ρ₂ y :=
      sRep_apply_eq s₂ (piSelect_apply_self _ x y)
    have e₃ : ρ₃ (piSelect s₂.1 (x, y)) = ρ₃ x :=
      sRep_apply_eq s₃ (piSelect_apply_ne (Ne.symm h₃) x y)
    suffices H : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect s₂.1 (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun H u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have hI : ∀ g, pB₂ ρ₁ ρ₃ ≤ (pB₂ ρ₁ ρ₃).comap ((ρ₁.tprod ρ₃) g) := fun g x hx h => by
    show (ρ₁.tprod ρ₃) h ((ρ₁.tprod ρ₃) g x) = (ρ₁.tprod ρ₃) g x
    rw [hx g, hx h]
  have hX : H0QuotZero (ρ₁.tprod ρ₃) ⊤ (pB₂ ρ₁ ρ₃).toAddSubgroup :=
    h0QuotZero_invariants_of_perfect _ (kProd_perfect p hF)
  have h2b := two_block_cohomology (piSelect (H := fun j => (Fm j).derived) s₂.1)
    (piSelect_surjective _) (ρ₁.tprod ρ₃) ρ₂ (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₂ ρ₁ ρ₃) hI hX
    (sRep_h0Zero hF s₂)
  unfold CubicVanish
  rw [hJ]
  exact h2b

/-- **The third position on its own factor** (`tensor:cubic-cohomology`): as `tensor_cubic_lonely₁`,
with `J(T) = κ₃(B₃ ⊗ T₃)`, `B₃ = (T₁ ⊗ T₂)^D`. -/
theorem tensor_cubic_lonely₃ (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t)
    (h₁ : s₃.1 ≠ s₁.1) (h₂ : s₃.1 ≠ s₂.1) :
    CubicVanish (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) := by
  set ρ₁ := sRep (Fm := Fm) p s₁
  set ρ₂ := sRep (Fm := Fm) p s₂
  set ρ₃ := sRep (Fm := Fm) p s₃
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ := slot_pair_invariants_right hF s₂ s₃ h₂
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ := slot_pair_invariants_right hF s₁ s₃ h₁
  set e := TensorProduct.assoc K (Fin (ns s₁.1) → K) (Fin (ns s₂.1) → K) (Fin (ns s₃.1) → K)
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₃ ρ₁ ρ₂).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₁, hB₂, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, bot_sup_eq]
    rw [LinearMap.range_comp]
    rfl
  have he : ∀ (x y : KProd K ns Fm) u,
      e (TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect s₃.1 (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect s₃.1 (x, y)) = ρ₁ x :=
      sRep_apply_eq s₁ (piSelect_apply_ne (Ne.symm h₁) x y)
    have e₂ : ρ₂ (piSelect s₃.1 (x, y)) = ρ₂ x :=
      sRep_apply_eq s₂ (piSelect_apply_ne (Ne.symm h₂) x y)
    have e₃ : ρ₃ (piSelect s₃.1 (x, y)) = ρ₃ y :=
      sRep_apply_eq s₃ (piSelect_apply_self _ x y)
    suffices H : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect s₃.1 (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun H u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have hI : ∀ g, pB₃ ρ₁ ρ₂ ≤ (pB₃ ρ₁ ρ₂).comap ((ρ₁.tprod ρ₂) g) := fun g x hx h => by
    show (ρ₁.tprod ρ₂) h ((ρ₁.tprod ρ₂) g x) = (ρ₁.tprod ρ₂) g x
    rw [hx g, hx h]
  have hX : H0QuotZero (ρ₁.tprod ρ₂) ⊤ (pB₃ ρ₁ ρ₂).toAddSubgroup :=
    h0QuotZero_invariants_of_perfect _ (kProd_perfect p hF)
  have h2b := two_block_cohomology (piSelect (H := fun j => (Fm j).derived) s₃.1)
    (piSelect_surjective _) (ρ₁.tprod ρ₂) ρ₃ (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₃ ρ₁ ρ₂) hI hX
    (sRep_h0Zero hF s₃)
  unfold CubicVanish
  rw [hJ]
  exact h2b

/-- The vanishing part of `tensor:cubic-cohomology`: `(T/J(T))^D = 0` and `H^1(D, T/J(T)) = 0`.

Assembled as in `tensor:cubic-cohomology`: a position whose factor occurs nowhere else splits off by
`family:product-cocycles` (`tensor_cubic_lonely₁`, `₂`, `₃`); otherwise all three positions
belong to one factor (`tensor_cubic_one_factor`), and the statement for that factor inflates to the
product (`cubicVanish_comp_eval`). -/
theorem tensor_cubic_vanishing (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t) :
    let ρT := cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)
    let J := (pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃)).toAddSubgroup
    H0QuotZero ρT ⊤ J ∧ H1QuotZero ρT ⊤ J := by
  show CubicVanish (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)
  by_cases h1 : s₁.1 ≠ s₂.1 ∧ s₁.1 ≠ s₃.1
  · exact tensor_cubic_lonely₁ hF s₁ s₂ s₃ h1.1 h1.2
  by_cases h2 : s₂.1 ≠ s₁.1 ∧ s₂.1 ≠ s₃.1
  · exact tensor_cubic_lonely₂ hF s₁ s₂ s₃ h2.1 h2.2
  by_cases h3 : s₃.1 ≠ s₁.1 ∧ s₃.1 ≠ s₂.1
  · exact tensor_cubic_lonely₃ hF s₁ s₂ s₃ h3.1 h3.2
  obtain ⟨i, r₁, d₁⟩ := s₁
  obtain ⟨i₂, r₂, d₂⟩ := s₂
  obtain ⟨i₃, r₃, d₃⟩ := s₃
  have e₂ : i₂ = i := by
    by_contra hne
    exact h2 ⟨hne, fun h23 => h1 ⟨Ne.symm hne, fun h13 => hne (h23.trans h13.symm)⟩⟩
  subst e₂
  have e₃ : i₃ = i₂ := by
    by_contra hne
    exact h3 ⟨hne, hne⟩
  subst e₃
  rw [sRep_slot, sRep_slot, sRep_slot]
  exact cubicVanish_comp_eval i₃ _ _ _
    (tensor_cubic_one_factor (Fm i₃) (hF i₃).1 ⟨(hF i₃).2.1, (hF i₃).2.2⟩ (r₁, d₁) (r₂, d₂)
      (r₃, d₃))

/-- **`tensor:cubic-cohomology`**. Under the hypotheses of
`tensor:insertion-support`, `(T/J(T))^D = 0` and `H^1(D, T/J(T)) = 0`. Consequently a cocycle
`c : D → T/J(T)` has a unique `b ∈ T/J(T)` with `c(g) = (g - 1) b`. The consequence is derived from
the vanishing statement. Its computation, by solving these linear equations on generators
(`tensor:cubic-cohomology`), is `tensor_cubic_cohomology_alg` (`F4Alg8/PrimMain.lean`). The
assertions after prime-field descent, with fixed multiplicities and for a central-product image
(`tensor:cubic-cohomology`) are `tensor_cubic_cohomology_sum` and `tensor_cubic_cohomology_fp`
(`F1ClCoh/CubicFull.lean`). -/
theorem tensor_cubic_cohomology (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t) :
    let ρT := cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)
    let J := (pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃)).toAddSubgroup
    H0QuotZero ρT ⊤ J ∧ H1QuotZero ρT ⊤ J ∧
    ∀ c : KProd K ns Fm → _, (∀ g h, c (g * h) - (c g + ρT g (c h)) ∈ J) →
      ∃ b, (∀ g, c g - (ρT g b - b) ∈ J) ∧
        ∀ b', (∀ g, c g - (ρT g b' - b') ∈ J) → b' - b ∈ J := by
  intro ρT J
  obtain ⟨h0, h1⟩ := tensor_cubic_vanishing (p := p) hF s₁ s₂ s₃
  refine ⟨h0, h1, fun c hc => ?_⟩
  obtain ⟨b, -, hb⟩ := h1 c (fun _ => AddSubgroup.mem_top _) hc
  refine ⟨b, hb, fun b' hb' => h0 _ (AddSubgroup.mem_top _) fun g => ?_⟩
  have e : ρT g (b' - b) - (b' - b) = (c g - (ρT g b - b)) - (c g - (ρT g b' - b')) := by
    rw [map_sub]; abel
  rw [e]
  exact J.sub_mem (hb g) (hb' g)

end CubicAssembly

end GroupIso.Classical
