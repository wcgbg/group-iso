import GroupIso.Classical.Pairing.Base
import GroupIso.ThreeTensor.ProblemDefs

/-!
# Coordinates of a cubic tensor module and of its pairing submodule

Used for `cubic:detection` to read the coordinate targets
`T = X₁^* ⊗ X₂^* ⊗ X₃^*` of `GroupIso.W4Cubic.tgtInst` as the Mathlib tensor products of
`tensor:pairing-submodule`. For matrix representations `M_i` of a group `G` on
`F^{d_i}`:

* `cE`: the coordinates `(F^{d₀}) ⊗ ((F^{d₁}) ⊗ (F^{d₂})) ≅ F^{d₀ × d₁ × d₂}` of the product basis,
  and `mE`: the coordinates `F^a ⊗ F^b ≅ Mat_{a × b}(F)`;
* `cE_cubeRep`: the action on the cubic module is `tensorAct (M₀ g) (M₁ g) (M₂ g)`;
* `mem_tprod_invariants`: the invariants of `F^a ⊗ F^b` are the matrices `β` with
  `M(g) β M'(g)ᵀ = β`;
* `map_cE_pairingSub`: the pairing submodule `J(T)` is spanned by the insertions `e_a ⊗ β` of
  invariant matrices `β` in the other two positions.
-/

namespace GroupIso.W5Cubic

open Matrix GroupIso.Classical
open scoped TensorProduct

variable {F : Type} [Field F] {G : Type} [Group G]

/-! ### Matrix representations -/

/-- The representation of `G` on `F^d` given by a matrix homomorphism. -/
noncomputable def mRep {d : ℕ} (M : G →* Matrix (Fin d) (Fin d) F) :
    Representation F G (Fin d → F) :=
  (Matrix.toLinAlgEquiv' (R := F) (n := Fin d)).toRingEquiv.toMonoidHom.comp M

theorem mRep_apply {d : ℕ} (M : G →* Matrix (Fin d) (Fin d) F) (g : G) (v : Fin d → F) :
    mRep M g v = M g *ᵥ v := rfl

/-! ### Coordinates -/

variable {d₀ d₁ d₂ : ℕ}

/-- The coordinates of a cubic tensor product in the product basis. -/
noncomputable def cE :
    (Fin d₀ → F) ⊗[F] ((Fin d₁ → F) ⊗[F] (Fin d₂ → F)) ≃ₗ[F] (Fin d₀ × Fin d₁ × Fin d₂ → F) :=
  ((Pi.basisFun F (Fin d₀)).tensorProduct
    ((Pi.basisFun F (Fin d₁)).tensorProduct (Pi.basisFun F (Fin d₂)))).equivFun

theorem cE_tmul (x : Fin d₀ → F) (y : Fin d₁ → F) (z : Fin d₂ → F) (a : Fin d₀) (b : Fin d₁)
    (c : Fin d₂) : cE (x ⊗ₜ[F] (y ⊗ₜ[F] z)) (a, b, c) = x a * y b * z c := by
  simp only [cE, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, smul_eq_mul]
  ring

/-- The coordinates of a tensor product of two coordinate spaces, as matrices. -/
noncomputable def mE {a b : ℕ} : (Fin a → F) ⊗[F] (Fin b → F) ≃ₗ[F] Matrix (Fin a) (Fin b) F :=
  ((Pi.basisFun F (Fin a)).tensorProduct (Pi.basisFun F (Fin b))).equivFun.trans
    (LinearEquiv.curry F F (Fin a) (Fin b))

theorem mE_apply {a b : ℕ} (t : (Fin a → F) ⊗[F] (Fin b → F)) (i : Fin a) (j : Fin b) :
    mE t i j = ((Pi.basisFun F (Fin a)).tensorProduct (Pi.basisFun F (Fin b))).equivFun t (i, j) :=
  rfl

theorem mE_tmul {a b : ℕ} (x : Fin a → F) (y : Fin b → F) (i : Fin a) (j : Fin b) :
    mE (x ⊗ₜ[F] y) i j = x i * y j := by
  rw [mE_apply]
  simp only [Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, smul_eq_mul]
  ring

/-- **The action on the cubic module in coordinates** is `tensorAct` of the three matrices. -/
theorem cE_cubeRep (M₀ : G →* Matrix (Fin d₀) (Fin d₀) F) (M₁ : G →* Matrix (Fin d₁) (Fin d₁) F)
    (M₂ : G →* Matrix (Fin d₂) (Fin d₂) F) (g : G)
    (t : (Fin d₀ → F) ⊗[F] ((Fin d₁ → F) ⊗[F] (Fin d₂ → F))) (a : Fin d₀) (b : Fin d₁)
    (c : Fin d₂) :
    cE (cubeRep (mRep M₀) (mRep M₁) (mRep M₂) g t) (a, b, c) =
      ThreeTensor.tensorAct (M₀ g) (M₁ g) (M₂ g) (fun a b c => cE t (a, b, c)) a b c := by
  let Φ : (Fin d₀ × Fin d₁ × Fin d₂ → F) →ₗ[F] (Fin d₀ × Fin d₁ × Fin d₂ → F) :=
    { toFun := fun f x => ThreeTensor.tensorAct (M₀ g) (M₁ g) (M₂ g) (fun a b c => f (a, b, c))
        x.1 x.2.1 x.2.2
      map_add' := fun s t => by
        ext x
        simp only [ThreeTensor.tensorAct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r s => by
        ext x
        simp only [ThreeTensor.tensorAct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring }
  suffices h : cE.toLinearMap.comp (cubeRep (mRep M₀) (mRep M₁) (mRep M₂) g) =
      Φ.comp cE.toLinearMap from congrFun (LinearMap.congr_fun h t) (a, b, c)
  refine TensorProduct.ext_threefold' fun x y z => ?_
  funext ⟨a, b, c⟩
  simp only [Φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_coe, cubeRep, Representation.tprod_apply,
    TensorProduct.map_tmul, mRep_apply, cE_tmul, ThreeTensor.tensorAct, Matrix.mulVec,
    dotProduct]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The action on a tensor product of two coordinate spaces, in matrix coordinates. -/
theorem mE_tprod {a b : ℕ} (M : G →* Matrix (Fin a) (Fin a) F) (M' : G →* Matrix (Fin b) (Fin b) F)
    (g : G) (t : (Fin a → F) ⊗[F] (Fin b → F)) :
    mE (((mRep M).tprod (mRep M')) g t) = M g * mE t * (M' g)ᵀ := by
  let L₁ : (Fin a → F) ⊗[F] (Fin b → F) →ₗ[F] Matrix (Fin a) (Fin b) F :=
    mE.toLinearMap.comp (((mRep M).tprod (mRep M')) g)
  let L₂ : (Fin a → F) ⊗[F] (Fin b → F) →ₗ[F] Matrix (Fin a) (Fin b) F :=
    { toFun := fun t => M g * mE t * (M' g)ᵀ
      map_add' := fun s t => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r t => by
        rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  suffices h : L₁ = L₂ from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun x y => ?_
  ext i j
  simp only [L₁, L₂, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Representation.tprod_apply, TensorProduct.map_tmul, mRep_apply, mE_tmul,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The invariant matrices `β`, `M(g) β M'(g)ᵀ = β`. -/
def invSub {a b : ℕ} (M : G →* Matrix (Fin a) (Fin a) F) (M' : G →* Matrix (Fin b) (Fin b) F) :
    Submodule F (Matrix (Fin a) (Fin b) F) where
  carrier := {β | ∀ g, M g * β * (M' g)ᵀ = β}
  add_mem' {β β'} hβ hβ' g := by rw [Matrix.mul_add, Matrix.add_mul, hβ g, hβ' g]
  zero_mem' g := by simp
  smul_mem' c β hβ g := by rw [Matrix.mul_smul, Matrix.smul_mul, hβ g]

/-- **The invariants of a tensor product of two coordinate spaces** are the invariant matrices. -/
theorem mem_tprod_invariants {a b : ℕ} (M : G →* Matrix (Fin a) (Fin a) F)
    (M' : G →* Matrix (Fin b) (Fin b) F) (t : (Fin a → F) ⊗[F] (Fin b → F)) :
    t ∈ ((mRep M).tprod (mRep M')).invariants ↔ mE t ∈ invSub M M' := by
  simp only [Representation.mem_invariants]
  constructor
  · intro h g
    rw [← mE_tprod, h g]
  · intro h g
    apply mE.injective
    rw [mE_tprod, h g]

/-! ### The insertions -/

/-- The insertion `e_{a₀} ⊗ β` at the first position. -/
def ins₀ (a₀ : Fin d₀) : Matrix (Fin d₁) (Fin d₂) F →ₗ[F] (Fin d₀ × Fin d₁ × Fin d₂ → F) where
  toFun β x := if x.1 = a₀ then β x.2.1 x.2.2 else 0
  map_add' β β' := by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r β := by ext x; simp only [Pi.smul_apply]; split_ifs <;> simp

/-- The insertion at the second position. -/
def ins₁ (b₀ : Fin d₁) : Matrix (Fin d₀) (Fin d₂) F →ₗ[F] (Fin d₀ × Fin d₁ × Fin d₂ → F) where
  toFun β x := if x.2.1 = b₀ then β x.1 x.2.2 else 0
  map_add' β β' := by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r β := by ext x; simp only [Pi.smul_apply]; split_ifs <;> simp

/-- The insertion at the third position. -/
def ins₂ (c₀ : Fin d₂) : Matrix (Fin d₀) (Fin d₁) F →ₗ[F] (Fin d₀ × Fin d₁ × Fin d₂ → F) where
  toFun β x := if x.2.2 = c₀ then β x.1 x.2.1 else 0
  map_add' β β' := by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r β := by ext x; simp only [Pi.smul_apply]; split_ifs <;> simp

theorem cE_tmul_left (x : Fin d₀ → F) (η : (Fin d₁ → F) ⊗[F] (Fin d₂ → F)) :
    cE (x ⊗ₜ[F] η) = ∑ a₀, x a₀ • ins₀ a₀ (mE η) := by
  induction η using TensorProduct.inductionOn with
  | tmul y z =>
    ext ⟨a, b, c⟩
    rw [cE_tmul, Finset.sum_apply, Finset.sum_eq_single a]
    · simp [ins₀, mE_tmul, mul_assoc]
    · intro a' _ ha'
      simp [ins₀, Ne.symm ha']
    · simp
  | add η η' h h' =>
    rw [TensorProduct.tmul_add, map_add, h, h', map_add]
    simp only [map_add, smul_add, Finset.sum_add_distrib]

theorem cE_kappa₂ (η : (Fin d₀ → F) ⊗[F] (Fin d₂ → F)) (y : Fin d₁ → F) :
    cE (kappa₂ (η ⊗ₜ[F] y)) = ∑ b₀, y b₀ • ins₁ b₀ (mE η) := by
  induction η using TensorProduct.inductionOn with
  | tmul x z =>
    ext ⟨a, b, c⟩
    simp only [kappa₂, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    rw [cE_tmul, Finset.sum_apply, Finset.sum_eq_single b]
    · simp [ins₁, mE_tmul]; ring
    · intro b' _ hb'
      simp [ins₁, Ne.symm hb']
    · simp
  | add η η' h h' =>
    rw [TensorProduct.add_tmul, map_add, map_add, h, h', map_add]
    simp only [map_add, smul_add, Finset.sum_add_distrib]

theorem cE_kappa₃ (η : (Fin d₀ → F) ⊗[F] (Fin d₁ → F)) (z : Fin d₂ → F) :
    cE (kappa₃ (η ⊗ₜ[F] z)) = ∑ c₀, z c₀ • ins₂ c₀ (mE η) := by
  induction η using TensorProduct.inductionOn with
  | tmul x y =>
    ext ⟨a, b, c⟩
    simp only [kappa₃, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    rw [cE_tmul, Finset.sum_apply, Finset.sum_eq_single c]
    · simp [ins₂, mE_tmul]; ring
    · intro c' _ hc'
      simp [ins₂, Ne.symm hc']
    · simp
  | add η η' h h' =>
    rw [TensorProduct.add_tmul, map_add, map_add, h, h', map_add]
    simp only [map_add, smul_add, Finset.sum_add_distrib]

/-- `x ↦ Σ_a x_a • v_a` lands in a submodule containing every `v_a`. -/
theorem sum_smul_mem {S : Submodule F (Fin d₀ × Fin d₁ × Fin d₂ → F)} {n : ℕ} (x : Fin n → F)
    (v : Fin n → Fin d₀ × Fin d₁ × Fin d₂ → F) (hv : ∀ a, v a ∈ S) : (∑ a, x a • v a) ∈ S :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hv a)

/-- An insertion of an element of `span S` lies in the span of the insertions of `S`. -/
theorem ins_mem_span {X : Type} [AddCommGroup X] [Module F X] (f : X →ₗ[F] (Fin d₀ × Fin d₁ × Fin d₂ → F))
    {S : Set X} {T : Set (Fin d₀ × Fin d₁ × Fin d₂ → F)} (hT : f '' S ⊆ T) {β : X}
    (hβ : β ∈ Submodule.span F S) : f β ∈ Submodule.span F T := by
  have : f β ∈ (Submodule.span F S).map f := Submodule.mem_map_of_mem hβ
  rw [Submodule.map_span] at this
  exact Submodule.span_mono hT this

/-- The span of the insertions of the sets `S_i` of matrices. -/
def insSpan (S₀ : Set (Matrix (Fin d₁) (Fin d₂) F)) (S₁ : Set (Matrix (Fin d₀) (Fin d₂) F))
    (S₂ : Set (Matrix (Fin d₀) (Fin d₁) F)) : Submodule F (Fin d₀ × Fin d₁ × Fin d₂ → F) :=
  Submodule.span F ({w | ∃ a₀, ∃ β ∈ S₀, w = ins₀ a₀ β} ∪
    {w | ∃ b₀, ∃ β ∈ S₁, w = ins₁ b₀ β} ∪ {w | ∃ c₀, ∃ β ∈ S₂, w = ins₂ c₀ β})

section InsSpan

variable {S₀ : Set (Matrix (Fin d₁) (Fin d₂) F)} {S₁ : Set (Matrix (Fin d₀) (Fin d₂) F)}
  {S₂ : Set (Matrix (Fin d₀) (Fin d₁) F)}

theorem ins₀_mem_insSpan (a₀ : Fin d₀) {β : Matrix (Fin d₁) (Fin d₂) F}
    (hβ : β ∈ Submodule.span F S₀) : ins₀ a₀ β ∈ insSpan S₀ S₁ S₂ :=
  ins_mem_span _ (by rintro _ ⟨β, hβ, rfl⟩; exact Or.inl (Or.inl ⟨a₀, β, hβ, rfl⟩)) hβ

theorem ins₁_mem_insSpan (b₀ : Fin d₁) {β : Matrix (Fin d₀) (Fin d₂) F}
    (hβ : β ∈ Submodule.span F S₁) : ins₁ b₀ β ∈ insSpan S₀ S₁ S₂ :=
  ins_mem_span _ (by rintro _ ⟨β, hβ, rfl⟩; exact Or.inl (Or.inr ⟨b₀, β, hβ, rfl⟩)) hβ

theorem ins₂_mem_insSpan (c₀ : Fin d₂) {β : Matrix (Fin d₀) (Fin d₁) F}
    (hβ : β ∈ Submodule.span F S₂) : ins₂ c₀ β ∈ insSpan S₀ S₁ S₂ :=
  ins_mem_span _ (by rintro _ ⟨β, hβ, rfl⟩; exact Or.inr ⟨c₀, β, hβ, rfl⟩) hβ

end InsSpan

/-- **The pairing submodule in coordinates** (`tensor:pairing-submodule`): the image of `J(T)` is spanned
by the insertions of spanning sets `S_i` of the spaces of invariant matrices. -/
theorem map_cE_pairingSub (M₀ : G →* Matrix (Fin d₀) (Fin d₀) F)
    (M₁ : G →* Matrix (Fin d₁) (Fin d₁) F) (M₂ : G →* Matrix (Fin d₂) (Fin d₂) F)
    (S₀ : Set (Matrix (Fin d₁) (Fin d₂) F)) (S₁ : Set (Matrix (Fin d₀) (Fin d₂) F))
    (S₂ : Set (Matrix (Fin d₀) (Fin d₁) F)) (h₀ : Submodule.span F S₀ = invSub M₁ M₂)
    (h₁ : Submodule.span F S₁ = invSub M₀ M₂) (h₂ : Submodule.span F S₂ = invSub M₀ M₁) :
    (pairingSub (mRep M₀) (mRep M₁) (mRep M₂)).map cE.toLinearMap = insSpan S₀ S₁ S₂ := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    have hp₀ : ∀ q, cE (LinearMap.lTensor (Fin d₀ → F) (pB₁ (mRep M₁) (mRep M₂)).subtype q) ∈
        insSpan S₀ S₁ S₂ := by
      intro q
      induction q using TensorProduct.inductionOn with
      | tmul x η =>
        rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, cE_tmul_left]
        refine sum_smul_mem _ _ fun a₀ => ins₀_mem_insSpan a₀ ?_
        rw [h₀]
        exact (mem_tprod_invariants M₁ M₂ _).1 η.2
      | add q q' h h' =>
        rw [LinearMap.map_add, LinearEquiv.map_add]
        exact Submodule.add_mem _ h h'
    have hp₁ : ∀ q, cE (kappa₂ (LinearMap.rTensor (Fin d₁ → F)
        (pB₂ (mRep M₀) (mRep M₂)).subtype q)) ∈ insSpan S₀ S₁ S₂ := by
      intro q
      induction q using TensorProduct.inductionOn with
      | tmul η y =>
        rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, cE_kappa₂]
        refine sum_smul_mem _ _ fun b₀ => ins₁_mem_insSpan b₀ ?_
        rw [h₁]
        exact (mem_tprod_invariants M₀ M₂ _).1 η.2
      | add q q' h h' =>
        rw [LinearMap.map_add, LinearMap.map_add, LinearEquiv.map_add]
        exact Submodule.add_mem _ h h'
    have hp₂ : ∀ q, cE (kappa₃ (LinearMap.rTensor (Fin d₂ → F)
        (pB₃ (mRep M₀) (mRep M₁)).subtype q)) ∈ insSpan S₀ S₁ S₂ := by
      intro q
      induction q using TensorProduct.inductionOn with
      | tmul η z =>
        rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, cE_kappa₃]
        refine sum_smul_mem _ _ fun c₀ => ins₂_mem_insSpan c₀ ?_
        rw [h₂]
        exact (mem_tprod_invariants M₀ M₁ _).1 η.2
      | add q q' h h' =>
        rw [LinearMap.map_add, LinearMap.map_add, LinearEquiv.map_add]
        exact Submodule.add_mem _ h h'
    rintro _ ⟨⟨q₁, q₂, q₃⟩, rfl⟩
    rw [Submodule.mem_comap]
    simp only [pairingMap, LinearMap.coprod_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, map_add]
    exact Submodule.add_mem _ (hp₀ q₁) (Submodule.add_mem _ (hp₁ q₂) (hp₂ q₃))
  · rw [insSpan, Submodule.span_le]
    rintro _ ((⟨a₀, β, hβ, rfl⟩ | ⟨b₀, β, hβ, rfl⟩) | ⟨c₀, β, hβ, rfl⟩)
    · have hη : mE.symm β ∈ ((mRep M₁).tprod (mRep M₂)).invariants := by
        rw [mem_tprod_invariants, LinearEquiv.apply_symm_apply, ← h₀]
        exact Submodule.subset_span hβ
      refine ⟨pairingMap (mRep M₀) (mRep M₁) (mRep M₂)
        (Pi.single a₀ 1 ⊗ₜ[F] ⟨mE.symm β, hη⟩, 0, 0), LinearMap.mem_range_self _ _, ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero,
        LinearEquiv.coe_coe,
        LinearMap.lTensor_tmul, Submodule.subtype_apply]
      rw [cE_tmul_left, LinearEquiv.apply_symm_apply, Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    · have hη : mE.symm β ∈ ((mRep M₀).tprod (mRep M₂)).invariants := by
        rw [mem_tprod_invariants, LinearEquiv.apply_symm_apply, ← h₁]
        exact Submodule.subset_span hβ
      refine ⟨pairingMap (mRep M₀) (mRep M₁) (mRep M₂)
        (0, (⟨mE.symm β, hη⟩ : pB₂ (mRep M₀) (mRep M₂)) ⊗ₜ[F] Pi.single b₀ 1, 0),
        LinearMap.mem_range_self _ _, ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero, zero_add,
        LinearEquiv.coe_coe, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
        Submodule.subtype_apply]
      rw [cE_kappa₂, LinearEquiv.apply_symm_apply, Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · have hη : mE.symm β ∈ ((mRep M₀).tprod (mRep M₁)).invariants := by
        rw [mem_tprod_invariants, LinearEquiv.apply_symm_apply, ← h₂]
        exact Submodule.subset_span hβ
      refine ⟨pairingMap (mRep M₀) (mRep M₁) (mRep M₂)
        (0, 0, (⟨mE.symm β, hη⟩ : pB₃ (mRep M₀) (mRep M₁)) ⊗ₜ[F] Pi.single c₀ 1),
        LinearMap.mem_range_self _ _, ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, zero_add,
        LinearEquiv.coe_coe, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
        Submodule.subtype_apply]
      rw [cE_kappa₃, LinearEquiv.apply_symm_apply, Finset.sum_eq_single c₀]
      · simp
      · intro c _ hc; simp [hc]
      · simp

end GroupIso.W5Cubic
