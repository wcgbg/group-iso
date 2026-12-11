import GroupIso.Classical.Alg.Cogen.W20.Bridge

/-!
# Gluing maps from the duals of enveloping algebras along a central idempotent

A helper for `W17Cogen.envCoverK_fqOut_linear` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`.

"Disjoint composition types separate by the two-sided Chinese remainder argument"
(`family:binary-images`). Let the shape of `M` be split into `Z₁` and `Z₂` (`M = M₁ ⊕ M₂`, blocks
`b₁`, `b₂`), and let `z ∈ A_ρ` act as the identity on `M₁` and as `0` on `M₂` (the two-sided
Chinese remainder idempotent of composition-disjoint blocks). Then `z` is central, and
`A_ρ = A_ρ z ⊕ A_ρ (1 - z) ≅ A₁ × A₂`, so `D(A_ρ) = ι₁ D(A₁) ⊕ ι₂ D(A₂)` with *equivariant*
projections `e₁ w = (c ↦ w(ĉ z))`, `e₂ w = (c ↦ w(ĉ (1 - z)))` (`ĉ` any preimage of `c`). Maps
`D(A_i) → M_i/M_i^D` as in `EnvCovM` therefore glue to maps `D(A_ρ) → M/M^D`
(`envCovM_glue`); unlike `W12Cogen.envCover0_glue` the type images need no special care, since
`e₁` and `e₂` are equivariant.

* `resL_joint_inj`: `A_ρ → A₁ × A₂` is injective.
* `envCovM_glue`: the gluing.
* `envCovM_nil`: the empty shape.
* `act_shape_one`, `exists_idem_of_elem`: the idempotent from an element of `F_p[D]` acting as
  `1` or `0` on each component.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix

variable {I : ReprRedInst} [Fact I.p.Prime]

section Glue

variable {Z₁ Z₂ : TensorShape} (b₁ : Blk I Z₁) (b₂ : Blk I Z₂)
  (hsum : ∀ y, b₁.put (b₁.get y) + b₂.put (b₂.get y) = y)

include hsum in
/-- **`A_ρ → A₁ × A₂` is injective.** -/
theorem resL_joint_inj {a a' : envAlg I} (h1 : b₁.resL a = b₁.resL a')
    (h2 : b₂.resL a = b₂.resL a') : a = a' := by
  have h1' : res I b₁.put b₁.get a.1 = res I b₁.put b₁.get a'.1 := congrArg Subtype.val h1
  have h2' : res I b₂.put b₂.get a.1 = res I b₂.put b₂.get a'.1 := congrArg Subtype.val h2
  refine Subtype.ext <| LinearMap.ext fun y => ?_
  rw [← hsum y, map_add, map_add, (b₁.block a.1 a.2).1, (b₂.block a.1 a.2).1,
    (b₁.block a'.1 a'.2).1, (b₂.block a'.1 a'.2).1, h1', h2']

variable (z : envAlg I) (hz₁ : b₁.resL z = 1) (hz₂ : b₂.resL z = 0)

include hsum hz₁ hz₂ in
/-- The idempotent `z` is central. -/
theorem z_comm (a : envAlg I) : z * a = a * z :=
  resL_joint_inj b₁ b₂ hsum (by rw [b₁.resL_mul, b₁.resL_mul, hz₁, one_mul, mul_one])
    (by rw [b₂.resL_mul, b₂.resL_mul, hz₂, zero_mul, mul_zero])

/-- The restriction to a block is onto, as a linear map. -/
theorem resL_range_top {Z' : TensorShape} (b : Blk I Z') : LinearMap.range b.resL = ⊤ :=
  LinearMap.range_eq_top.2 b.resL_surj

include hsum hz₁ hz₂ in
/-- **The gluing** (`family:binary-images`, `family:representation-reduction`): maps `D(A_i) → M_i/M_i^D` as in
`EnvCovM` for the two blocks give maps `D(A_ρ) → M/M^D` as in `EnvCovM`, when some `z ∈ A_ρ`
acts as the identity on the first block and as `0` on the second. -/
theorem envCovM_glue (h₁ : EnvCovM (subInst I Z₁)) (h₂ : EnvCovM (subInst I Z₂)) :
    EnvCovM I := by
  obtain ⟨s₁, hs₁⟩ := LinearMap.exists_rightInverse_of_surjective b₁.resL (resL_range_top b₁)
  obtain ⟨s₂, hs₂⟩ := LinearMap.exists_rightInverse_of_surjective b₂.resL (resL_range_top b₂)
  have hs₁' : ∀ c, b₁.resL (s₁ c) = c := fun c => LinearMap.congr_fun hs₁ c
  have hs₂' : ∀ c, b₂.resL (s₂ c) = c := fun c => LinearMap.congr_fun hs₂ c
  have hcomm := z_comm b₁ b₂ hsum z hz₁ hz₂
  -- `ĉ z` and `ĉ (1 - z)` do not depend on the preimage `ĉ`
  have key₁ : ∀ a, s₁ (b₁.resL a) * z = a * z := fun a =>
    resL_joint_inj b₁ b₂ hsum (by rw [b₁.resL_mul, b₁.resL_mul, hs₁'])
      (by rw [b₂.resL_mul, b₂.resL_mul, hz₂, mul_zero, mul_zero])
  have key₂ : ∀ a, s₂ (b₂.resL a) * (1 - z) = a * (1 - z) := fun a =>
    resL_joint_inj b₁ b₂ hsum
      (by rw [b₁.resL_mul, b₁.resL_mul, map_sub, b₁.resL_one, hz₁, sub_self, mul_zero, mul_zero])
      (by rw [b₂.resL_mul, b₂.resL_mul, hs₂'])
  -- the equivariant projections
  let e₁ : DualA I →+ DualA (subInst I Z₁) :=
    { toFun := fun w => DualReg.ofDual (w.toDual ∘ₗ LinearMap.mulRight (ZMod I.p) z ∘ₗ s₁)
      map_zero' := DualReg.ext fun _ => rfl
      map_add' := fun _ _ => DualReg.ext fun _ => rfl }
  let e₂ : DualA I →+ DualA (subInst I Z₂) :=
    { toFun := fun w => DualReg.ofDual (w.toDual ∘ₗ LinearMap.mulRight (ZMod I.p) (1 - z) ∘ₗ s₂)
      map_zero' := DualReg.ext fun _ => rfl
      map_add' := fun _ _ => DualReg.ext fun _ => rfl }
  have he₁ : ∀ w c, (e₁ w).toDual c = w.toDual (s₁ c * z) := fun _ _ => rfl
  have he₂ : ∀ w c, (e₂ w).toDual c = w.toDual (s₂ c * (1 - z)) := fun _ _ => rfl
  have hsplit : ∀ w, b₁.dualInc (e₁ w) + b₂.dualInc (e₂ w) = w := by
    intro w
    refine DualReg.ext fun a => ?_
    rw [DualReg.add_apply, Blk.dualInc_apply, Blk.dualInc_apply, he₁, he₂, key₁, key₂, ← map_add,
      ← mul_add, add_sub_cancel, mul_one]
  have heq₁ : ∀ g w, e₁ (σA I g w) = σS I Z₁ g (e₁ w) := by
    intro g w
    refine DualReg.ext fun c => ?_
    rw [σS_toDual, he₁, he₁, σA_apply, DualReg.smul_apply]
    congr 1
    have hc : c * envS I Z₁ g = b₁.resL (s₁ c * envOf I g) := by
      rw [b₁.resL_mul, hs₁', b₁.resL_envOf]
    rw [hc, key₁, mul_assoc, mul_assoc, hcomm]
  have heq₂ : ∀ g w, e₂ (σA I g w) = σS I Z₂ g (e₂ w) := by
    intro g w
    refine DualReg.ext fun c => ?_
    rw [σS_toDual, he₂, he₂, σA_apply, DualReg.smul_apply]
    congr 1
    have hc : c * envS I Z₂ g = b₂.resL (s₂ c * envOf I g) := by
      rw [b₂.resL_mul, hs₂', b₂.resL_envOf]
    have hcomm' : (1 - z) * envOf I g = envOf I g * (1 - z) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hcomm]
    rw [hc, key₂, mul_assoc, mul_assoc, hcomm']
  -- type images
  have htype₁ : ∀ w ∈ typeImgs I (σA I), e₁ w ∈ typeImgs (subInst I Z₁) (σA (subInst I Z₁)) := by
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact ⟨τ, hτ, e₁.comp X, fun g x' => (congrArg e₁ (hX g x')).trans (heq₁ g _), x, rfl⟩
  have htype₂ : ∀ w ∈ typeImgs I (σA I), e₂ w ∈ typeImgs (subInst I Z₂) (σA (subInst I Z₂)) := by
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact ⟨τ, hτ, e₂.comp X, fun g x' => (congrArg e₂ (hX g x')).trans (heq₂ g _), x, rfl⟩
  -- fixed vectors and the blocks
  have hput : ∀ {Z' : TensorShape} (b : Blk I Z') (y : Fin (subInst I Z').D → ZMod I.p),
      y ∈ fixM (subInst I Z') → b.put y ∈ fixM I := by
    intro Z' b y hy g
    rw [b.rep, hy g]
  have hput' : ∀ {Z' : TensorShape} (b : Blk I Z') (y : Fin (subInst I Z').D → ZMod I.p),
      b.put y ∈ fixM I → y ∈ fixM (subInst I Z') := by
    intro Z' b y hy g
    have h2 := congrArg b.get ((b.rep g y).symm.trans (hy g))
    rwa [b.gp, b.gp] at h2
  obtain ⟨t₁, π₁, h₁e, h₁k, h₁t⟩ := h₁
  obtain ⟨t₂, π₂, h₂e, h₂k, h₂t⟩ := h₂
  let π : Fin (t₁ + t₂) → DualA I →+ (Fin I.D → ZMod I.p) :=
    Fin.addCases (fun k => b₁.put.comp ((π₁ k).comp e₁)) (fun k => b₂.put.comp ((π₂ k).comp e₂))
  have hπ₁ : ∀ k w, π (Fin.castAdd t₂ k) w = b₁.put (π₁ k (e₁ w)) := fun k w => by
    simp only [π, Fin.addCases_left]; rfl
  have hπ₂ : ∀ k w, π (Fin.natAdd t₁ k) w = b₂.put (π₂ k (e₂ w)) := fun k w => by
    simp only [π, Fin.addCases_right]; rfl
  refine ⟨t₁ + t₂, π, fun k g w => ?_, fun w hw => ?_, fun k w hw => ?_⟩
  · -- equivariance modulo the fixed vectors
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [hπ₁, hπ₁, heq₁, b₁.rep, ← map_sub]
      exact hput b₁ _ (h₁e k g (e₁ w))
    · rw [hπ₂, hπ₂, heq₂, b₂.rep, ← map_sub]
      exact hput b₂ _ (h₂e k g (e₂ w))
  · -- the common kernel
    have hk₁ : e₁ w ∈ AddSubgroup.closure (typeImgs (subInst I Z₁) (σA (subInst I Z₁))) :=
      h₁k _ fun k => hput' b₁ _ (by rw [← hπ₁]; exact hw _)
    have hk₂ : e₂ w ∈ AddSubgroup.closure (typeImgs (subInst I Z₂) (σA (subInst I Z₂))) :=
      h₂k _ fun k => hput' b₂ _ (by rw [← hπ₂]; exact hw _)
    rw [← hsplit w]
    exact add_mem
      (W10Cogen.closure_typeImgs_map I (σS I Z₁) (σA I) b₁.dualInc b₁.dualInc_equivariant hk₁)
      (W10Cogen.closure_typeImgs_map I (σS I Z₂) (σA I) b₂.dualInc b₂.dualInc_equivariant hk₂)
  · -- type images go to the fixed vectors
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [hπ₁]
      exact hput b₁ _ (h₁t k _ (htype₁ w hw))
    · rw [hπ₂]
      exact hput b₂ _ (h₂t k _ (htype₂ w hw))

end Glue

/-- **The empty shape**: `D(A_ρ) = 0`. -/
theorem envCovM_nil (J : ReprRedInst) [Fact J.p.Prime] (hJ : J.shape = []) : EnvCovM J := by
  have hD : J.D = 0 := by rw [ReprRedInst.D, hJ]; rfl
  have hE : IsEmpty (Fin J.D) := by rw [hD]; exact Fin.isEmpty'
  refine ⟨0, Fin.elim0, fun k => Fin.elim0 k, fun w _ => ?_, fun k => Fin.elim0 k⟩
  have hw : w = 0 := by
    refine DualReg.ext fun a => ?_
    have ha : a = 0 := Subtype.ext <| LinearMap.ext fun y => funext fun i => (hE.false i).elim
    rw [ha, map_zero, DualReg.zero_apply]
  rw [hw]
  exact zero_mem _

/-! ### The idempotent from the group algebra -/

/-- Checking `x = 1` on a shape, component by component. -/
theorem act_shape_one (x : kD I) :
    ∀ Z : TensorShape, (∀ c ∈ Z, actM I (W11Cogen.compRep I c) x = 1) →
      actM I (W10Cogen.shRep I Z) x = 1
  | [], _ => by ext i; exact absurd i.2 (by simp [shapeDim])
  | c :: Z, h => by
    rw [act_cons, h c (by simp), act_shape_one x Z fun c' hc' => h c' (by simp [hc']),
      blockSum_one]
    rfl

/-- **The idempotent of a split of the shape from the group algebra**: if `x ∈ F_p[D]` acts as the
identity on every component with `P` and as `0` on the others, then its image `z ∈ A_ρ` acts as the
identity on the block of the components with `P` and as `0` on the other block. -/
theorem exists_idem_of_elem (P : Component → Bool) (b₁ : Blk I (I.shape.filter P))
    (b₂ : Blk I (I.shape.filter fun c => !P c)) (x : kD I)
    (hx : ∀ c ∈ I.shape, actM I (W11Cogen.compRep I c) x = if P c then 1 else 0) :
    ∃ z : envAlg I, b₁.resL z = 1 ∧ b₂.resL z = 0 := by
  refine ⟨⟨_, toLin'_actM_mem I x⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [Blk.resL_val, res_actM, act_shape_one x _ fun c hc => ?_, Matrix.toLin'_one]
    · rfl
    · obtain ⟨hcI, hcP⟩ := List.mem_filter.1 hc
      rw [hx c hcI]
      simp [hcP]
  · rw [Blk.resL_val, res_actM, act_shape_zero I x _ fun c hc => ?_, map_zero]
    · rfl
    · obtain ⟨hcI, hcP⟩ := List.mem_filter.1 hc
      rw [hx c hcI]
      simp only [Bool.not_eq_true'] at hcP
      simp [hcP]

end GroupIso.W20CogenSL
