import GroupIso.Classical.GLTensor
import GroupIso.Classical.Pairing.Base
import GroupIso.Classical.CohomTransfer
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor products of basic modules of a general linear group (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`), namespace `GroupIso.W6CubH1`. The Levi subgroup of the parabolic acts
on every block of the cubic module through tensor products of natural modules, duals and twists
of `GL(m, K)`, and `tensor:gl-cohomology` is stated for the coordinate modules
`glTensorRep`:

* Kronecker coordinates (copies of the helpers of `Pairing/Assembly.lean`, which sits above the
  statements that use them): a Mathlib tensor product of three or five basic modules is
  isomorphic to `glTensorRep` of the corresponding component (`cube_glTensor_equiv`,
  `quint_glTensor_equiv`);
* `RepProp`: a property of representations stable under equivariant isomorphisms and products
  (`H0Zero`, `H1Zero`, `H2Zero`), with the distributivity of tensor products over products
  (`prodEquiv_left`, `prodEquiv_right`), so that it is enough to check the blocks.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

/-- The tensor product of two representations on additive groups (`Representation.tprod`; the
`AddCommGroup` structures fix the instance path of the nested tensor products). -/
noncomputable def tp {K L V W : Type} [Field K] [Group L] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ρ : Representation K L V) (σ : Representation K L W) :
    Representation K L (V ⊗[K] W) :=
  ρ.tprod σ

theorem tp_apply {K L V W : Type} [Field K] [Group L] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ρ : Representation K L V) (σ : Representation K L W) (g : L) :
    tp ρ σ g = TensorProduct.map (ρ g) (σ g) := rfl

/-! ## Kronecker coordinates -/

section Kron

variable {K : Type} [Field K]

/-- The Kronecker coordinates `(Fin a → K) ⊗ (Fin b → K) ≅ (Fin (a * b) → K)`. -/
noncomputable def kronE (K : Type) [Field K] (a b : ℕ) :
    (Fin a → K) ⊗[K] (Fin b → K) ≃ₗ[K] (Fin (a * b) → K) :=
  ((Pi.basisFun K (Fin a)).tensorProduct (Pi.basisFun K (Fin b))).equivFun.trans
    (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm)

theorem kronE_tmul {a b : ℕ} (x : Fin a → K) (y : Fin b → K) (k : Fin (a * b)) :
    kronE K a b (x ⊗ₜ y) k = x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2 := by
  simp [kronE, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft, mul_comm]

theorem kronE_map {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (t : (Fin a → K) ⊗[K] (Fin b → K)) :
    kronE K a b (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) t) =
      kron A B *ᵥ kronE K a b t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    funext k
    rw [TensorProduct.map_tmul, kronE_tmul]
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, kron, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, kronE_tmul, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  | add s t hs ht => simp only [map_add, hs, ht, Matrix.mulVec_add]

theorem kronE_coords {a b : ℕ} {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e₁ : X ≃ₗ[K] (Fin a → K)) (e₂ : Y ≃ₗ[K] (Fin b → K))
    (f : X →ₗ[K] X) (h : Y →ₗ[K] Y) (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (hf : ∀ x, e₁ (f x) = A *ᵥ e₁ x)
    (hh : ∀ y, e₂ (h y) = B *ᵥ e₂ y) (t : X ⊗[K] Y) :
    ((TensorProduct.congr e₁ e₂).trans (kronE K a b)) (TensorProduct.map f h t) =
      kron A B *ᵥ ((TensorProduct.congr e₁ e₂).trans (kronE K a b)) t := by
  have : (TensorProduct.congr e₁ e₂).toLinearMap ∘ₗ TensorProduct.map f h =
      TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) ∘ₗ
        (TensorProduct.congr e₁ e₂).toLinearMap :=
    TensorProduct.ext' fun x y => by simp [hf, hh]
  simp only [LinearEquiv.trans_apply]
  rw [← kronE_map]
  congr 1
  exact LinearMap.congr_fun this t

/-- The coordinates `X ≅ X ⊗ K ≅ (Fin (a * 1) → K)`. -/
noncomputable def kronOneE {a : ℕ} {X : Type} [AddCommGroup X] [Module K X]
    (e₁ : X ≃ₗ[K] (Fin a → K)) : X ≃ₗ[K] (Fin (a * 1) → K) :=
  (TensorProduct.rid K X).symm.trans
    ((TensorProduct.congr e₁ (LinearEquiv.funUnique (Fin 1) K K).symm).trans (kronE K a 1))

theorem kronOneE_map {a : ℕ} {X : Type} [AddCommGroup X] [Module K X]
    (e₁ : X ≃ₗ[K] (Fin a → K)) (f : X →ₗ[K] X) (A : Matrix (Fin a) (Fin a) K)
    (hf : ∀ x, e₁ (f x) = A *ᵥ e₁ x) (x : X) :
    kronOneE e₁ (f x) = kron A (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ kronOneE e₁ x := by
  have h := kronE_coords e₁ (LinearEquiv.funUnique (Fin 1) K K).symm f LinearMap.id A 1 hf
    (fun y => by simp) (x ⊗ₜ 1)
  simpa [kronOneE] using h

theorem blockSum_one_zero' {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    blockSum M (1 : Matrix (Fin 0) (Fin 0) K) = M := by
  ext i j
  have hi : finSumFinEquiv.symm i = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; rfl
  have hj : finSumFinEquiv.symm j = Sum.inl j := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]

theorem factorMat_slot {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} (h : GL (Fin n) K) (r : ℕ)
    (d : Bool) :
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

/-- The basic module `V^{[r]}` (or its dual) of a group `G → GL(n, K)`. -/
noncomputable abbrev basic {G : Type} [Group G] (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ}
    (φ : G →* GL (Fin n) K) (s : ℕ × Bool) : Representation K G (Fin n → K) :=
  (matRep (twistDualHom p n s.1 s.2)).comp φ

/-- The component of three basic factors. -/
def comp3 (s₁ s₂ s₃ : ℕ × Bool) : Component :=
  [⟨0, s₁.2, s₁.1⟩, ⟨0, s₂.2, s₂.1⟩, ⟨0, s₃.2, s₃.1⟩]

/-- The component of five basic factors. -/
def comp5 (s₁ s₂ s₃ s₄ s₅ : ℕ × Bool) : Component :=
  [⟨0, s₁.2, s₁.1⟩, ⟨0, s₂.2, s₂.1⟩, ⟨0, s₃.2, s₃.1⟩, ⟨0, s₄.2, s₄.1⟩, ⟨0, s₅.2, s₅.1⟩]

/-- The component of one basic factor. -/
def comp1 (s : ℕ × Bool) : Component := [⟨0, s.2, s.1⟩]

/-- **Kronecker coordinates of one basic module**. -/
theorem one_glTensor_equiv {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} {G : Type} [Group G]
    (φ : G →* GL (Fin n) K) (s : ℕ × Bool) :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin (shapeDim (fun _ => n) [comp1 s]) → K),
      ∀ g x, e (basic p φ s g x) = glTensorRep (K := K) (F := K) p n [comp1 s] (φ g) (e x) := by
  refine ⟨kronOneE (LinearEquiv.refl K (Fin n → K)), fun g x => ?_⟩
  have hgl : ∀ v : Fin (n * 1) → K, glTensorRep (K := K) (F := K) p n [comp1 s] (φ g) v =
      kron ((twistDualHom p n s.1 s.2 (φ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ v := by
    intro v
    show Matrix.toLin' (blockSum (kron (factorMat p (fun _ => n)
      (fun _ => glToF (F := K) n (φ g)) ⟨0, s.2, s.1⟩) (1 : Matrix (Fin 1) (Fin 1) K))
        (1 : Matrix (Fin 0) (Fin 0) K)) v = _
    rw [blockSum_one_zero', factorMat_slot, Matrix.toLin'_apply]
  exact (kronOneE_map _ _ _ (fun _ => rfl) x).trans
    (hgl (kronOneE (LinearEquiv.refl K (Fin n → K)) x)).symm

/-- **Kronecker coordinates of three basic modules**: `T₁ ⊗ (T₂ ⊗ T₃) ≅ glTensorRep [comp3]`. -/
theorem cube_glTensor_equiv {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} {G : Type} [Group G]
    (φ : G →* GL (Fin n) K) (s₁ s₂ s₃ : ℕ × Bool) :
    ∃ e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) ≃ₗ[K]
        (Fin (shapeDim (fun _ => n) [comp3 s₁ s₂ s₃]) → K),
      ∀ g x, e ((tp (basic p φ s₁) (tp (basic p φ s₂) (basic p φ s₃))) g x) =
        glTensorRep (K := K) (F := K) p n [comp3 s₁ s₂ s₃] (φ g) (e x) := by
  let e₃ : (Fin n → K) ≃ₗ[K] (Fin (n * 1) → K) := kronOneE (LinearEquiv.refl K _)
  let e₂₃ : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin (n * (n * 1)) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₃).trans (kronE K n (n * 1))
  let e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) ≃ₗ[K] (Fin (n * (n * (n * 1))) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₂₃).trans (kronE K n (n * (n * 1)))
  refine ⟨e, fun g x => ?_⟩
  set A : ℕ × Bool → Matrix (Fin n) (Fin n) K :=
    fun s => ((twistDualHom p n s.1 s.2 (φ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hA : ∀ s v, basic p φ s g v = A s *ᵥ v := fun _ _ => rfl
  have h₃ : ∀ y, e₃ (basic p φ s₃ g y) = kron (A s₃) (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ e₃ y :=
    kronOneE_map _ _ _ fun y => hA s₃ y
  have h₂₃ : ∀ y, e₂₃ (TensorProduct.map (basic p φ s₂ g) (basic p φ s₃ g) y) =
      kron (A s₂) (kron (A s₃) 1) *ᵥ e₂₃ y :=
    kronE_coords _ _ _ _ _ _ (fun y => hA s₂ y) h₃
  have h := kronE_coords (LinearEquiv.refl K (Fin n → K)) e₂₃ (basic p φ s₁ g)
    (TensorProduct.map (basic p φ s₂ g) (basic p φ s₃ g)) (A s₁) (kron (A s₂) (kron (A s₃) 1))
    (fun y => hA s₁ y) h₂₃ x
  have hgl : ∀ v : Fin (n * (n * (n * 1))) → K,
      glTensorRep (K := K) (F := K) p n [comp3 s₁ s₂ s₃] (φ g) v =
        kron (A s₁) (kron (A s₂) (kron (A s₃) 1)) *ᵥ v := by
    intro v
    let Fa := fun s : ℕ × Bool =>
      factorMat p (fun _ => n) (fun _ => glToF (F := K) n (φ g)) ⟨0, s.2, s.1⟩
    show Matrix.toLin' (blockSum (kron (Fa s₁) (kron (Fa s₂) (kron (Fa s₃)
      (1 : Matrix (Fin 1) (Fin 1) K)))) (1 : Matrix (Fin 0) (Fin 0) K)) v = _
    rw [blockSum_one_zero']
    simp only [Fa, factorMat_slot, Matrix.toLin'_apply, A]
  have : tp (basic p φ s₁) (tp (basic p φ s₂) (basic p φ s₃)) g x = TensorProduct.map
      (basic p φ s₁ g) (TensorProduct.map (basic p φ s₂ g) (basic p φ s₃ g)) x := rfl
  rw [this]
  exact h.trans (hgl (e x)).symm

/-- **Kronecker coordinates of five basic modules**:
`T₁ ⊗ (T₂ ⊗ (T₃ ⊗ (T₄ ⊗ T₅))) ≅ glTensorRep [comp5]`. -/
theorem quint_glTensor_equiv {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} {G : Type} [Group G]
    (φ : G →* GL (Fin n) K) (s₁ s₂ s₃ s₄ s₅ : ℕ × Bool) :
    ∃ e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K]
        (Fin n → K)))) ≃ₗ[K] (Fin (shapeDim (fun _ => n) [comp5 s₁ s₂ s₃ s₄ s₅]) → K),
      ∀ g x, e ((tp (basic p φ s₁) (tp (basic p φ s₂) (tp (basic p φ s₃)
          (tp (basic p φ s₄) (basic p φ s₅))))) g x) =
        glTensorRep (K := K) (F := K) p n [comp5 s₁ s₂ s₃ s₄ s₅] (φ g) (e x) := by
  let e₅ : (Fin n → K) ≃ₗ[K] (Fin (n * 1) → K) := kronOneE (LinearEquiv.refl K _)
  let e₄ : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin (n * (n * 1)) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₅).trans (kronE K n (n * 1))
  let e₃ : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) ≃ₗ[K]
      (Fin (n * (n * (n * 1))) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₄).trans (kronE K n (n * (n * 1)))
  let e₂ : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K]
      (Fin (n * (n * (n * (n * 1)))) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₃).trans (kronE K n (n * (n * (n * 1))))
  let e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K]
      (Fin n → K)))) ≃ₗ[K] (Fin (n * (n * (n * (n * (n * 1))))) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₂).trans (kronE K n (n * (n * (n * (n * 1)))))
  refine ⟨e, fun g x => ?_⟩
  set A : ℕ × Bool → Matrix (Fin n) (Fin n) K :=
    fun s => ((twistDualHom p n s.1 s.2 (φ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hA : ∀ s v, basic p φ s g v = A s *ᵥ v := fun _ _ => rfl
  have h₅ : ∀ y, e₅ (basic p φ s₅ g y) = kron (A s₅) (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ e₅ y :=
    kronOneE_map _ _ _ fun y => hA s₅ y
  have h₄ : ∀ y, e₄ (TensorProduct.map (basic p φ s₄ g) (basic p φ s₅ g) y) =
      kron (A s₄) (kron (A s₅) 1) *ᵥ e₄ y :=
    kronE_coords _ _ _ _ _ _ (fun y => hA s₄ y) h₅
  have h₃ : ∀ y, e₃ (TensorProduct.map (basic p φ s₃ g)
      (TensorProduct.map (basic p φ s₄ g) (basic p φ s₅ g)) y) =
      kron (A s₃) (kron (A s₄) (kron (A s₅) 1)) *ᵥ e₃ y :=
    kronE_coords _ _ _ _ _ _ (fun y => hA s₃ y) h₄
  have h₂ : ∀ y, e₂ (TensorProduct.map (basic p φ s₂ g) (TensorProduct.map (basic p φ s₃ g)
      (TensorProduct.map (basic p φ s₄ g) (basic p φ s₅ g))) y) =
      kron (A s₂) (kron (A s₃) (kron (A s₄) (kron (A s₅) 1))) *ᵥ e₂ y :=
    kronE_coords _ _ _ _ _ _ (fun y => hA s₂ y) h₃
  have h := kronE_coords (LinearEquiv.refl K (Fin n → K)) e₂ (basic p φ s₁ g)
    (TensorProduct.map (basic p φ s₂ g) (TensorProduct.map (basic p φ s₃ g)
      (TensorProduct.map (basic p φ s₄ g) (basic p φ s₅ g)))) (A s₁)
    (kron (A s₂) (kron (A s₃) (kron (A s₄) (kron (A s₅) 1)))) (fun y => hA s₁ y) h₂ x
  have hgl : ∀ v : Fin (n * (n * (n * (n * (n * 1))))) → K,
      glTensorRep (K := K) (F := K) p n [comp5 s₁ s₂ s₃ s₄ s₅] (φ g) v =
        kron (A s₁) (kron (A s₂) (kron (A s₃) (kron (A s₄) (kron (A s₅) 1)))) *ᵥ v := by
    intro v
    let Fa := fun s : ℕ × Bool =>
      factorMat p (fun _ => n) (fun _ => glToF (F := K) n (φ g)) ⟨0, s.2, s.1⟩
    show Matrix.toLin' (blockSum (kron (Fa s₁) (kron (Fa s₂) (kron (Fa s₃) (kron (Fa s₄)
      (kron (Fa s₅) (1 : Matrix (Fin 1) (Fin 1) K)))))) (1 : Matrix (Fin 0) (Fin 0) K)) v = _
    rw [blockSum_one_zero']
    simp only [Fa, factorMat_slot, Matrix.toLin'_apply, A]
  have : tp (basic p φ s₁) (tp (basic p φ s₂) (tp (basic p φ s₃)
      (tp (basic p φ s₄) (basic p φ s₅)))) g x = TensorProduct.map (basic p φ s₁ g)
        (TensorProduct.map (basic p φ s₂ g) (TensorProduct.map (basic p φ s₃ g)
          (TensorProduct.map (basic p φ s₄ g) (basic p φ s₅ g)))) x := rfl
  rw [this]
  exact h.trans (hgl (e x)).symm

end Kron

/-! ## Properties of representations closed under isomorphisms and products -/

section RepProp

variable {K L : Type} [Field K] [Group L]

/-- A property of representations of `L` over `K` that is invariant under equivariant linear
isomorphisms and closed under products. -/
structure RepProp (K L : Type) [Field K] [Group L] where
  /-- The property. -/
  P : ∀ (V : Type) [AddCommGroup V] [Module K V], Representation K L V → Prop
  /-- Invariance under equivariant isomorphisms. -/
  equiv : ∀ (V V' : Type) [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (ρ : Representation K L V) (ρ' : Representation K L V') (e : V ≃ₗ[K] V'),
    (∀ g x, e (ρ g x) = ρ' g (e x)) → P V' ρ' → P V ρ
  /-- Closure under products. -/
  prod : ∀ (V V' : Type) [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (ρ : Representation K L V) (ρ' : Representation K L V'), P V ρ → P V' ρ' → P (V × V') (ρ.prod ρ')

/-- `H^0 = 0` as a `RepProp`. -/
def rpH0 (K L : Type) [Field K] [Group L] : RepProp K L where
  P _ _ _ ρ := H0Zero ρ
  equiv _ _ _ _ _ _ ρ ρ' e he h := h0QuotZero_of_equiv ρ ρ' e he (fun _ => by simp)
    (mem_bot_iff_of_equiv e) h
  prod _ _ _ _ _ _ ρ ρ' h₁ h₂ := by
    intro x _ hx
    have h1 := h₁ x.1 (AddSubgroup.mem_top _) fun g => by
      have := hx g
      rw [AddSubgroup.mem_bot] at this ⊢
      exact congrArg Prod.fst this
    have h2 := h₂ x.2 (AddSubgroup.mem_top _) fun g => by
      have := hx g
      rw [AddSubgroup.mem_bot] at this ⊢
      exact congrArg Prod.snd this
    rw [AddSubgroup.mem_bot] at h1 h2 ⊢
    exact Prod.ext h1 h2

/-- `H^1 = 0` as a `RepProp`. -/
def rpH1 (K L : Type) [Field K] [Group L] : RepProp K L where
  P _ _ _ ρ := H1Zero ρ
  equiv _ _ _ _ _ _ ρ ρ' e he h := h1QuotZero_of_equiv ρ ρ' e he (fun _ => by simp)
    (mem_bot_iff_of_equiv e) h
  prod _ _ _ _ _ _ ρ ρ' h₁ h₂ := h1Zero_prod ρ ρ' _ (fun _ => rfl) h₁ h₂

/-- `H^2 = 0` as a `RepProp`. -/
def rpH2 (K L : Type) [Field K] [Group L] : RepProp K L where
  P _ _ _ ρ := H2Zero ρ
  equiv _ _ _ _ _ _ ρ ρ' e he h := h2QuotZero_of_equiv ρ ρ' e he (fun _ => by simp)
    (mem_bot_iff_of_equiv e) h
  prod _ _ _ _ _ _ ρ ρ' h₁ h₂ := h2Zero_prod ρ ρ' _ (fun _ => rfl) h₁ h₂

variable {A B C D : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

/-- `e` is an equivariant isomorphism onto a product of representations. -/
def IsProdEquiv (ρ : Representation K L A) (α : Representation K L B) (β : Representation K L C)
    (e : A ≃ₗ[K] B × C) : Prop :=
  ∀ g x, e (ρ g x) = (α.prod β) g (e x)

theorem RepProp.of_prodEquiv (H : RepProp K L) {ρ : Representation K L A}
    {α : Representation K L B} {β : Representation K L C} {e : A ≃ₗ[K] B × C}
    (he : IsProdEquiv ρ α β e) (h₁ : H.P B α) (h₂ : H.P C β) : H.P A ρ :=
  H.equiv _ _ ρ _ e he (H.prod _ _ α β h₁ h₂)

/-- Equivariance of `TensorProduct.congr`. -/
theorem congr_equivariant {A' B' : Type} [AddCommGroup A'] [Module K A'] [AddCommGroup B']
    [Module K B'] (ρ : Representation K L A) (σ : Representation K L B)
    (ρ' : Representation K L A') (σ' : Representation K L B') (a : A ≃ₗ[K] A') (b : B ≃ₗ[K] B')
    (ha : ∀ g x, a (ρ g x) = ρ' g (a x)) (hb : ∀ g y, b (σ g y) = σ' g (b y)) (g : L)
    (z : A ⊗[K] B) :
    TensorProduct.congr a b ((tp ρ σ) g z) = (tp ρ' σ') g (TensorProduct.congr a b z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [tp_apply, ha, hb]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Equivariance of the associativity isomorphism. -/
theorem assoc_equivariant (ρ : Representation K L A) (σ : Representation K L B)
    (τ : Representation K L C) (g : L) (z : (A ⊗[K] B) ⊗[K] C) :
    TensorProduct.assoc K A B C ((tp (tp ρ σ) τ) g z) =
      (tp ρ (tp σ τ)) g (TensorProduct.assoc K A B C z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [tp_apply]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Tensor products distribute over products on the left, equivariantly. -/
theorem prodEquiv_left {ρ : Representation K L A} {α : Representation K L B}
    {β : Representation K L C} {e : A ≃ₗ[K] B × C} (he : IsProdEquiv ρ α β e)
    (τ : Representation K L D) :
    IsProdEquiv (tp ρ τ) (tp α τ) (tp β τ)
      ((TensorProduct.congr e (LinearEquiv.refl K D)).trans (TensorProduct.prodLeft K K B C D)) := by
  intro g z
  simp only [LinearEquiv.trans_apply]
  rw [congr_equivariant ρ τ (α.prod β) τ e (LinearEquiv.refl K D) he (fun _ _ => rfl)]
  set w := TensorProduct.congr e (LinearEquiv.refl K D) z
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨x₁, x₂⟩ := x
    simp [tp_apply, Representation.prod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Tensor products distribute over products on the right, equivariantly. -/
theorem prodEquiv_right {ρ : Representation K L A} {α : Representation K L B}
    {β : Representation K L C} {e : A ≃ₗ[K] B × C} (he : IsProdEquiv ρ α β e)
    (τ : Representation K L D) :
    IsProdEquiv (tp τ ρ) (tp τ α) (tp τ β)
      ((TensorProduct.congr (LinearEquiv.refl K D) e).trans
        (TensorProduct.prodRight K K D B C)) := by
  intro g z
  simp only [LinearEquiv.trans_apply]
  rw [congr_equivariant τ ρ τ (α.prod β) (LinearEquiv.refl K D) e (fun _ _ => rfl) he]
  set w := TensorProduct.congr (LinearEquiv.refl K D) e z
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨y₁, y₂⟩ := y
    simp [tp_apply, Representation.prod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Transport of a `RepProp` along the associativity isomorphism. -/
theorem RepProp.assoc (H : RepProp K L) (ρ : Representation K L A) (σ : Representation K L B)
    (τ : Representation K L C) (h : H.P _ (tp ρ (tp σ τ))) :
    H.P _ (tp (tp ρ σ) τ) :=
  H.equiv _ _ _ _ (TensorProduct.assoc K A B C) (assoc_equivariant ρ σ τ) h

end RepProp

end GroupIso.W6CubH1
