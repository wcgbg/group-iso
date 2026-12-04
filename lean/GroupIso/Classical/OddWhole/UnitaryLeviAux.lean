import GroupIso.Classical.OddWhole.UnitaryStd
import GroupIso.Classical.OddWhole.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# `family:odd-whole-hom`, special unitary factors: tools for the Levi

Helpers for `unitary_levi_h1` (`family:odd-whole-hom`), namespace `GroupIso.Classical.P6Unit`:

* `exists_frob_eq`: an automorphism of a finite field of characteristic `p` is `x ↦ x^{p^f}`;
* two-sided representations `X ↦ A(g) X B(g)ᵀ` on rectangular matrices (`tsRep`), block-diagonal
  homomorphisms (`blkDiagHom`), and the splitting of `H^1` along block-diagonal decompositions
  (`h1Zero_tsRep_rows`, `h1Zero_tsRep_cols`, `h1Zero_vec_split`) and along products
  (`h1Zero_of_pi`);
* the leaves from `family:finite-gl` (i): `h1Zero_gl_pair`, `h1Zero_gl_vec`, `h1Zero_gl_triv`
  (for `SL_m(K) ≤ G ≤ GL_m(K)`, `m ≥ 8`).
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

section Frob

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- An automorphism of a finite field of characteristic `p` is a power of the Frobenius. -/
theorem exists_frob_eq (σ : K ≃+* K) : ∃ f : ℕ, ∀ x : K, σ x = iterateFrobenius K p f x := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let σ' : K ≃ₐ[ZMod p] K := AlgEquiv.ofRingEquiv (f := σ) fun x => by
    have := RingHom.ext_zmod ((σ : K →+* K).comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)
    exact congrArg (fun φ : ZMod p →+* K => φ x) this
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).2 σ'
  refine ⟨n.1, fun x => ?_⟩
  have := congrArg (fun τ : K ≃ₐ[ZMod p] K => τ x) hn
  simp only at this
  rw [← show σ' x = σ x from rfl, ← this, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card, iterateFrobenius_def]

end Frob

section TwoSided

variable {K : Type} [Field K] {G : Type*} [Group G]

/-- Projections onto two factors: `H^1` vanishes when it vanishes on both. -/
theorem h1Zero_of_split {W W₁ W₂ : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W₁]
    [Module K W₁] [AddCommGroup W₂] [Module K W₂] (ρ : Representation K G W)
    (ρ₁ : Representation K G W₁) (ρ₂ : Representation K G W₂) (e : W ≃+ W₁ × W₂)
    (he₁ : ∀ g w, (e (ρ g w)).1 = ρ₁ g (e w).1) (he₂ : ∀ g w, (e (ρ g w)).2 = ρ₂ g (e w).2)
    (h₁ : H1Zero ρ₁) (h₂ : H1Zero ρ₂) : H1Zero ρ := by
  rw [h1Zero_iff] at h₁ h₂ ⊢
  intro c hc
  obtain ⟨b₁, hb₁⟩ := h₁ (fun g => (e (c g)).1) fun g h => by
    simp only [hc g h, map_add, Prod.fst_add, he₁]
  obtain ⟨b₂, hb₂⟩ := h₂ (fun g => (e (c g)).2) fun g h => by
    simp only [hc g h, map_add, Prod.snd_add, he₂]
  refine ⟨e.symm (b₁, b₂), fun g => e.injective (Prod.ext ?_ ?_)⟩
  · rw [map_sub, Prod.fst_sub, he₁, AddEquiv.apply_symm_apply]
    exact hb₁ g
  · rw [map_sub, Prod.snd_sub, he₂, AddEquiv.apply_symm_apply]
    exact hb₂ g

/-- A product of copies of one module: `H^1` vanishes when it vanishes on the factor. -/
theorem h1Zero_of_pi {W V J : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (ρ : Representation K G W) (τ : Representation K G V) (e : W ≃+ (J → V))
    (he : ∀ g w j, e (ρ g w) j = τ g (e w j)) (h : H1Zero τ) : H1Zero ρ := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  have hj : ∀ j, ∃ b, ∀ g, e (c g) j = τ g b - b := fun j =>
    h (fun g => e (c g) j) fun g h' => by
      simp only [hc g h', map_add, Pi.add_apply, he]
  choose b hb using hj
  refine ⟨e.symm b, fun g => e.injective (funext fun j => ?_)⟩
  rw [map_sub, Pi.sub_apply, he, AddEquiv.apply_symm_apply]
  exact hb j g

variable {α β α₁ α₂ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]

/-- The two-sided representation `X ↦ A(g) X B(g)ᵀ` on `Mat(α × β, K)`. -/
noncomputable def tsRep (A : G →* GL α K) (B : G →* GL β K) : Representation K G (Matrix α β K) where
  toFun g :=
    { toFun := fun X => ((A g : GL α K) : Matrix α α K) * X * ((B g : GL β K) : Matrix β β K)ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem tsRep_apply (A : G →* GL α K) (B : G →* GL β K) (g : G) (X : Matrix α β K) :
    tsRep A B g X = ((A g : GL α K) : Matrix α α K) * X * ((B g : GL β K) : Matrix β β K)ᵀ := rfl

/-- The representation `v ↦ A(g) v` on `K^α`. -/
noncomputable def vRep (A : G →* GL α K) : Representation K G (α → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := α)).toMonoidHom.comp ((Units.coeHom _).comp A)

@[simp] theorem vRep_apply (A : G →* GL α K) (g : G) (v : α → K) :
    vRep A g v = ((A g : GL α K) : Matrix α α K) *ᵥ v := rfl

/-- The block-diagonal homomorphism `g ↦ diag(A₁(g), A₂(g))`. -/
noncomputable def blkDiagHom (A₁ : G →* GL α₁ K) (A₂ : G →* GL α₂ K) : G →* GL (α₁ ⊕ α₂) K where
  toFun g := ⟨fromBlocks (A₁ g : Matrix α₁ α₁ K) 0 0 (A₂ g : Matrix α₂ α₂ K),
    fromBlocks (A₁ g⁻¹ : Matrix α₁ α₁ K) 0 0 (A₂ g⁻¹ : Matrix α₂ α₂ K),
    by simp [fromBlocks_multiply, fromBlocks_one],
    by simp [fromBlocks_multiply, fromBlocks_one]⟩
  map_one' := by ext1; simp [fromBlocks_one]
  map_mul' g h := by ext1; simp [fromBlocks_multiply]

@[simp] theorem blkDiagHom_val (A₁ : G →* GL α₁ K) (A₂ : G →* GL α₂ K) (g : G) :
    ((blkDiagHom A₁ A₂ g : GL (α₁ ⊕ α₂) K) : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) K) =
      fromBlocks (A₁ g : Matrix α₁ α₁ K) 0 0 (A₂ g : Matrix α₂ α₂ K) := rfl

/-- Splitting the rows along a block-diagonal decomposition. -/
theorem h1Zero_tsRep_rows (A₁ : G →* GL α₁ K) (A₂ : G →* GL α₂ K) (B : G →* GL β K)
    (h₁ : H1Zero (tsRep A₁ B)) (h₂ : H1Zero (tsRep A₂ B)) :
    H1Zero (tsRep (blkDiagHom A₁ A₂) B) := by
  let e : Matrix (α₁ ⊕ α₂) β K ≃+ Matrix α₁ β K × Matrix α₂ β K :=
    { toFun := fun Y => (Y.toRows₁, Y.toRows₂)
      invFun := fun Y => fromRows Y.1 Y.2
      left_inv := fun Y => fromRows_toRows Y
      right_inv := fun Y => by simp
      map_add' := fun Y Z => rfl }
  refine h1Zero_of_split _ _ _ e (fun g Y => ?_) (fun g Y => ?_) h₁ h₂
  · show (tsRep (blkDiagHom A₁ A₂) B g Y).toRows₁ = tsRep A₁ B g Y.toRows₁
    ext i j
    simp [Matrix.toRows₁, Matrix.mul_apply, Fintype.sum_sum_type]
  · show (tsRep (blkDiagHom A₁ A₂) B g Y).toRows₂ = tsRep A₂ B g Y.toRows₂
    ext i j
    simp [Matrix.toRows₂, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Splitting the columns along a block-diagonal decomposition. -/
theorem h1Zero_tsRep_cols (A : G →* GL α K) (B₁ : G →* GL α₁ K) (B₂ : G →* GL α₂ K)
    (h₁ : H1Zero (tsRep A B₁)) (h₂ : H1Zero (tsRep A B₂)) :
    H1Zero (tsRep A (blkDiagHom B₁ B₂)) := by
  let e : Matrix α (α₁ ⊕ α₂) K ≃+ Matrix α α₁ K × Matrix α α₂ K :=
    { toFun := fun Y => (Y.toCols₁, Y.toCols₂)
      invFun := fun Y => fromCols Y.1 Y.2
      left_inv := fun Y => fromCols_toCols Y
      right_inv := fun Y => by simp
      map_add' := fun Y Z => rfl }
  refine h1Zero_of_split _ _ _ e (fun g Y => ?_) (fun g Y => ?_) h₁ h₂
  · show (tsRep A (blkDiagHom B₁ B₂) g Y).toCols₁ = tsRep A B₁ g Y.toCols₁
    ext i j
    simp [Matrix.toCols₁, Matrix.mul_apply, Fintype.sum_sum_type]
  · show (tsRep A (blkDiagHom B₁ B₂) g Y).toCols₂ = tsRep A B₂ g Y.toCols₂
    ext i j
    simp [Matrix.toCols₂, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Splitting a vector representation along a block-diagonal decomposition. -/
theorem h1Zero_vec_split (A₁ : G →* GL α₁ K) (A₂ : G →* GL α₂ K) (h₁ : H1Zero (vRep A₁))
    (h₂ : H1Zero (vRep A₂)) : H1Zero (vRep (blkDiagHom A₁ A₂)) := by
  let e : (α₁ ⊕ α₂ → K) ≃+ (α₁ → K) × (α₂ → K) :=
    { toFun := fun v => (fun i => v (.inl i), fun i => v (.inr i))
      invFun := fun v => Sum.elim v.1 v.2
      left_inv := fun v => by ext i; rcases i with i | i <;> rfl
      right_inv := fun v => rfl
      map_add' := fun v w => rfl }
  refine h1Zero_of_split _ _ _ e (fun g v => ?_) (fun g v => ?_) h₁ h₂
  · show (fun i => (vRep (blkDiagHom A₁ A₂) g v) (.inl i)) = vRep A₁ g (fun i => v (.inl i))
    ext i
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  · show (fun i => (vRep (blkDiagHom A₁ A₂) g v) (.inr i)) = vRep A₂ g (fun i => v (.inr i))
    ext i
    simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- `X ↦ A(g) X` on `Mat(α × β)`: copies of `K^α` (the columns). -/
theorem h1Zero_tsRep_one_right (A : G →* GL α K) (h : H1Zero (vRep A)) :
    H1Zero (tsRep A (1 : G →* GL β K)) := by
  let e : Matrix α β K ≃+ (β → α → K) :=
    { toFun := fun Y j i => Y i j
      invFun := fun v i j => v j i
      left_inv := fun Y => rfl
      right_inv := fun v => rfl
      map_add' := fun Y Z => rfl }
  refine h1Zero_of_pi _ _ e (fun g Y j => ?_) h
  show (fun i => (tsRep A (1 : G →* GL β K) g Y) i j) = vRep A g (fun i => Y i j)
  simp only [tsRep_apply, MonoidHom.one_apply, Units.val_one, Matrix.transpose_one,
    Matrix.mul_one]
  ext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- `X ↦ X B(g)ᵀ` on `Mat(α × β)`: copies of `K^β` (the rows). -/
theorem h1Zero_tsRep_one_left (B : G →* GL β K) (h : H1Zero (vRep B)) :
    H1Zero (tsRep (1 : G →* GL α K) B) := by
  let e : Matrix α β K ≃+ (α → β → K) :=
    { toFun := fun Y => Y
      invFun := fun v => v
      left_inv := fun Y => rfl
      right_inv := fun v => rfl
      map_add' := fun Y Z => rfl }
  refine h1Zero_of_pi _ _ e (fun g Y i => ?_) h
  show (tsRep (1 : G →* GL α K) B g Y) i = vRep B g (Y i)
  simp only [tsRep_apply, MonoidHom.one_apply, Units.val_one, Matrix.one_mul]
  ext j
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

/-- A trivial action on `K^α`, from the trivial action on `K`. -/
theorem h1Zero_vRep_one (h : H1Zero (vRep (1 : G →* GL (Fin 1) K))) :
    H1Zero (vRep (1 : G →* GL α K)) := by
  let e : (α → K) ≃+ (α → Fin 1 → K) :=
    { toFun := fun v i _ => v i
      invFun := fun v i => v i 0
      left_inv := fun v => rfl
      right_inv := fun v => by ext i j; fin_cases j; rfl
      map_add' := fun v w => rfl }
  refine h1Zero_of_pi _ _ e (fun g v i => ?_) h
  show (fun _ => (vRep (1 : G →* GL α K) g v) i) = vRep (1 : G →* GL (Fin 1) K) g (fun _ => v i)
  ext j
  simp

end TwoSided

section GLLeaves

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p] {m : ℕ}

/-- `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}` for `SL_m(K) ≤ G ≤ GL_m(K)`, from `family:finite-gl` (i). -/
theorem h1Zero_gl_pair (hm : 8 ≤ m) (hgl : FiniteGLH1 p K) (G : Subgroup (GL (Fin m) K))
    (hG : slG K m ≤ G) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) :
    H1Zero (tsRep ((twistDualHom p m r₁ d₁).comp G.subtype)
      ((twistDualHom p m r₂ d₂).comp G.subtype)) := by
  have h := (hgl m hm G hG).1 [⟨0, d₁, r₁⟩, ⟨0, d₂, r₂⟩] (by simp)
  refine h1Zero_of_addEquiv _ _ (tensorVec2 m) (fun g X => ?_) h
  rw [tsRep_apply, tensorVec2_mul]
  change _ = blockSum (kron (factorMat p (fun _ => m) (fun _ => glToF (K := K) (F := K) m g.1)
    ⟨0, d₁, r₁⟩) (kron (factorMat p (fun _ => m) (fun _ => glToF (K := K) (F := K) m g.1)
      ⟨0, d₂, r₂⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ
        tensorVec2 m X
  rw [factorMat_glToF, factorMat_glToF]
  rfl

/-- `V^{[r]}_d` for `SL_m(K) ≤ G ≤ GL_m(K)`, from `family:finite-gl` (i). -/
theorem h1Zero_gl_vec (hm : 8 ≤ m) (hgl : FiniteGLH1 p K) (G : Subgroup (GL (Fin m) K))
    (hG : slG K m ≤ G) (r : ℕ) (d : Bool) :
    H1Zero (vRep ((twistDualHom p m r d).comp G.subtype)) := by
  have h := (hgl m hm G hG).1 [⟨0, d, r⟩] (by simp)
  refine h1Zero_of_addEquiv _ _ (tensorVec1 m) (fun g v => ?_) h
  rw [vRep_apply, tensorVec1_mulVec]
  change _ = blockSum (kron (factorMat p (fun _ => m) (fun _ => glToF (K := K) (F := K) m g.1)
    ⟨0, d, r⟩) (1 : Matrix (Fin 1) (Fin 1) K)) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ tensorVec1 m v
  rw [factorMat_glToF]
  rfl

/-- The trivial module for `SL_m(K) ≤ G ≤ GL_m(K)`, from `family:finite-gl` (i) (length zero). -/
theorem h1Zero_gl_triv (hm : 8 ≤ m) (hgl : FiniteGLH1 p K) (G : Subgroup (GL (Fin m) K))
    (hG : slG K m ≤ G) : H1Zero (vRep (1 : G →* GL (Fin 1) K)) := by
  have h := (hgl m hm G hG).1 [] (by simp)
  refine h1Zero_of_addEquiv _ _ (AddEquiv.refl _) (fun g v => ?_) h
  change (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ v =
    blockSum (1 : Matrix (Fin 1) (Fin 1) K) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ v
  rw [blockSum_one]

end GLLeaves

end GroupIso.Classical.P6Unit
