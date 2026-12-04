import GroupIso.Classical.Alg.Cogen.W11.SemiPoly
import GroupIso.Classical.Alg.Cogen.W11.SumMain
import GroupIso.Classical.CentralExt

/-!
# Gluing maps from the duals of enveloping algebras along a partition of the shape

A helper for `W11Cogen.twoEnvCover_alg_same` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W12Cogen`.

"Disjoint composition types separate by the two-sided Chinese remainder argument. For blocks
sharing only the trivial type, apply the annihilator-product construction [...] their annihilator
sums are the augmentation ideal [...] Thus their joint algebra is exactly
`𝒜 = F_2 I + ⊕_i J_i`, with zero cross-products and one common scalar character"
(`family:binary-images`); "On a nonorthogonal `I_{0,i}`, first quotient by its entire scalar socle
[...] The resulting maps vanish on `R_0` and hence define a map on `I_triv`, independent of the
chosen representatives" (`family:representation-reduction`).

Let the shape `Z` of `M` be split into `Z₁` and `Z₂` (`M = M₁ ⊕ M₂`), with enveloping algebras
`A ⊆ A₁ × A₂`. The restrictions `r_i : A → A_i` are surjective algebra maps, so
`ι_i : D(A_i) → D(A)`, `f ↦ f ∘ r_i`, are equivariant, and `D(A) = ι₁ D(A₁) + ι₂ D(A₂)` since
`A → A₁ × A₂` is injective. If the augmentation ideal separates the two parts (`AugSep`: for every
`g` some element of `A` acts as `g - 1` on `M₁` and as `0` on `M₂`, the paper's annihilator
condition), then `ι₁ D(A₁) ∩ ι₂ D(A₂)` consists of fixed vectors (the common scalar character).
Hence maps `D(A_i) → E_i` that send fixed vectors into the denominator (`EnvCover0`: the paper's
maps kill the scalar socle) glue to maps `D(A) → E₁ ⊕ E₂` (`envCover0_sumOut`), whatever
representatives are chosen.

* `subInst`: the instance with a sub-shape (same group and generators).
* `EnvCover0`: `EnvCover` whose maps send fixed vectors into the denominator.
* `res`, `resL`, `resL_mul`, `resL_surj`, `resL_envOf`: restriction to a block.
* `dualInc`, `dualInc_equivariant`, `exists_dual_split`: the maps `ι_i` and the decomposition.
* `AugSep`, `fixed_of_mem_range`: the augmentation separation and its consequence.
* `envCover0_sumOut`: the gluing.
-/

namespace GroupIso.W12Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W11Cogen Matrix

variable (I : ReprRedInst)

/-- **The instance with the shape `Z`**: the same field, factors, generators and budget, the shape
`Z`, and no `N`, `P` (they play no role for the enveloping algebra). -/
abbrev subInst (Z : TensorShape) : ReprRedInst := { I with shape := Z, P := [], N := [] }

instance subInst_fact [h : Fact I.p.Prime] (Z : TensorShape) : Fact (subInst I Z).p.Prime := h

variable [Fact I.p.Prime]

/-- **Maps from `D(A_ρ)` that kill the fixed vectors** (`family:representation-reduction`): `EnvCover` such that
in addition every fixed vector of `D(A_ρ)` (the scalar socle of the trivial-type injective) is sent
into the denominator. -/
def EnvCover0 (o : ReprRedOut) : Prop :=
  ∃ (s : ℕ) (π : Fin s → DualA I →+ (Fin o.modI.dim → ZMod I.p)),
    (∀ k w, π k w ∈ I.numOf o.modI) ∧
    (∀ k, ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
        Matrix _ _ (ZMod I.p)) =
          decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ w, π k (σA I g w) - decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ
        π k w ∈ I.denOf o.modI) ∧
    (∀ w, (∀ k, π k w ∈ I.denOf o.modI) → w ∈ AddSubgroup.closure (typeImgs I (σA I))) ∧
    ∀ k w, (∀ g, σA I g w = w) → π k w ∈ I.denOf o.modI

theorem envCover_of_envCover0 {o : ReprRedOut} (h : EnvCover0 I o) : EnvCover I o := by
  obtain ⟨s, π, h1, h2, h3, -⟩ := h
  exact ⟨s, π, h1, h2, h3⟩

/-! ### Restriction to a block -/

section Res

variable {W₁ : Type} [AddCommGroup W₁] [Module (ZMod I.p) W₁]

/-- The restriction `get ∘ a ∘ put` of an endomorphism of `M` to a block. -/
def res (put : W₁ →+ (Fin I.D → ZMod I.p)) (get : (Fin I.D → ZMod I.p) →+ W₁)
    (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) : Module.End (ZMod I.p) W₁ :=
  get.toZModLinearMap I.p ∘ₗ a ∘ₗ put.toZModLinearMap I.p

theorem res_apply (put : W₁ →+ (Fin I.D → ZMod I.p)) (get : (Fin I.D → ZMod I.p) →+ W₁)
    (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) (y : W₁) : res I put get a y = get (a (put y)) :=
  rfl

/-- **Restriction to a block of the enveloping algebra** (`family:binary-images`): if `put`, `get`
embed and project a block `M'` of `M` (the module of the shape `Z'`) compatibly with `D`, then every
`a ∈ A_ρ` preserves the block, and its restriction lies in the enveloping algebra of `M'`. -/
theorem res_block (Z' : TensorShape) (put : (Fin (subInst I Z').D → ZMod I.p) →+ (Fin I.D → ZMod I.p))
    (get : (Fin I.D → ZMod I.p) →+ (Fin (subInst I Z').D → ZMod I.p)) (hgp : ∀ y, get (put y) = y)
    (hput : ∀ (g : I.grp) y, I.repM g (put y) = put ((subInst I Z').repM g y)) :
    ∀ a ∈ envAlg I, (∀ y, a (put y) = put (res I put get a y)) ∧
      res I put get a ∈ envAlg (subInst I Z') := by
  have hsm : ∀ (r : ZMod I.p) (y : Fin (subInst I Z').D → ZMod I.p), put (r • y) = r • put y :=
    fun r y => (put.toZModLinearMap I.p).map_smul r y
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have e : res I put get (repL I g) = repL (subInst I Z') g := by
      refine LinearMap.ext fun y => ?_
      show get (I.repM g (put y)) = (subInst I Z').repM g y
      rw [hput g y]
      exact hgp _
    refine ⟨fun y => ?_, ?_⟩
    · rw [e]
      exact hput g y
    · rw [e]
      exact Algebra.subset_adjoin ⟨g, rfl⟩
  | algebraMap r =>
    have e : res I put get (algebraMap (ZMod I.p) _ r) = algebraMap (ZMod I.p) _ r := by
      refine LinearMap.ext fun y => ?_
      show get (r • put y) = r • y
      rw [← hsm, hgp]
    refine ⟨fun y => ?_, ?_⟩
    · rw [e]
      exact (hsm r y).symm
    · rw [e]
      exact Subalgebra.algebraMap_mem _ r
  | add x x' _ _ hx hx' =>
    have e : res I put get (x + x') = res I put get x + res I put get x' := by
      refine LinearMap.ext fun y => ?_
      show get (x (put y) + x' (put y)) = get (x (put y)) + get (x' (put y))
      rw [map_add]
    refine ⟨fun y => ?_, ?_⟩
    · rw [e, LinearMap.add_apply, LinearMap.add_apply, hx.1, hx'.1, map_add]
    · rw [e]
      exact Subalgebra.add_mem _ hx.2 hx'.2
  | mul x x' _ _ hx hx' =>
    have e : res I put get (x * x') = res I put get x * res I put get x' := by
      refine LinearMap.ext fun y => ?_
      show get (x (x' (put y))) = get (x (put (get (x' (put y)))))
      rw [hx'.1 y, hgp]
    refine ⟨fun y => ?_, ?_⟩
    · rw [e]
      show x (x' (put y)) = put (get (x (put (get (x' (put y))))))
      rw [hx'.1 y, hx.1, hgp]
      rfl
    · rw [e]
      exact Subalgebra.mul_mem _ hx.2 hx'.2

end Res

/-! ### Blocks -/

/-- `σA` of a sub-instance, as a representation of `D`. -/
noncomputable def σS (Z' : TensorShape) : Representation ℤ I.grp (DualA (subInst I Z')) :=
  σA (subInst I Z')

/-- `envOf` of a sub-instance, on `D`. -/
noncomputable def envS (Z' : TensorShape) (g : I.grp) : envAlg (subInst I Z') :=
  envOf (subInst I Z') g

theorem σS_toDual (Z' : TensorShape) (g : I.grp) (f : DualA (subInst I Z'))
    (c : envAlg (subInst I Z')) : (σS I Z' g f).toDual c = f.toDual (c * envS I Z' g) := rfl

/-- **A block of `M`**: the module of the shape `Z'`, embedded and projected compatibly with the
actions of `D`. -/
structure Blk (Z' : TensorShape) where
  put : (Fin (subInst I Z').D → ZMod I.p) →+ (Fin I.D → ZMod I.p)
  get : (Fin I.D → ZMod I.p) →+ (Fin (subInst I Z').D → ZMod I.p)
  gp : ∀ y, get (put y) = y
  rep : ∀ (g : I.grp) y, I.repM g (put y) = put ((subInst I Z').repM g y)

namespace Blk

variable {I} {Z' : TensorShape} (b : Blk I Z')

theorem block (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) (ha : a ∈ envAlg I) :
    (∀ y, a (b.put y) = b.put (res I b.put b.get a y)) ∧ res I b.put b.get a ∈ envAlg (subInst I Z') :=
  res_block I Z' b.put b.get b.gp b.rep a ha

/-- The restriction `r : A_ρ → A_{ρ'}` to the block, as a linear map. -/
noncomputable def resL : envAlg I →ₗ[ZMod I.p] envAlg (subInst I Z') where
  toFun a := ⟨res I b.put b.get a, (b.block a a.2).2⟩
  map_add' a a' := Subtype.ext <| LinearMap.ext fun y => by
    show b.get ((a.1 + a'.1) (b.put y)) = b.get (a.1 (b.put y)) + b.get (a'.1 (b.put y))
    rw [LinearMap.add_apply, map_add]
  map_smul' r a := Subtype.ext <| LinearMap.ext fun y => by
    show b.get ((r • a.1) (b.put y)) = r • b.get (a.1 (b.put y))
    rw [LinearMap.smul_apply]
    exact (b.get.toZModLinearMap I.p).map_smul r _

theorem resL_val (a : envAlg I) :
    ((b.resL a : envAlg (subInst I Z')) : Module.End (ZMod I.p) _) = res I b.put b.get a := rfl

theorem resL_mul (a a' : envAlg I) : b.resL (a * a') = b.resL a * b.resL a' :=
  Subtype.ext <| LinearMap.ext fun y => by
    show b.get (a.1 (a'.1 (b.put y))) = b.get (a.1 (b.put (b.get (a'.1 (b.put y)))))
    rw [(b.block a'.1 a'.2).1 y, b.gp]

theorem resL_envOf (g : I.grp) : b.resL (envOf I g) = envS I Z' g :=
  Subtype.ext <| LinearMap.ext fun y => by
    show b.get (I.repM g (b.put y)) = (subInst I Z').repM g y
    rw [b.rep g y]
    exact b.gp _

theorem resL_one : b.resL 1 = 1 :=
  Subtype.ext <| LinearMap.ext fun y => b.gp y

/-- The restriction is onto the enveloping algebra of the block. -/
theorem resL_surj (c : envAlg (subInst I Z')) : ∃ a, b.resL a = c := by
  obtain ⟨c, hc⟩ := c
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact ⟨envOf I g, b.resL_envOf g⟩
  | algebraMap r =>
    refine ⟨algebraMap (ZMod I.p) _ r, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, b.resL_one]
    rfl
  | add x x' hx hx' ihx ihx' =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨a', ha'⟩ := ihx'
    exact ⟨a + a', by rw [map_add, ha, ha']; rfl⟩
  | mul x x' hx hx' ihx ihx' =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨a', ha'⟩ := ihx'
    exact ⟨a * a', by rw [b.resL_mul, ha, ha']; rfl⟩

/-- **The inclusion `ι : D(A_{ρ'}) → D(A_ρ)`, `f ↦ f ∘ r`**. -/
noncomputable def dualInc : DualA (subInst I Z') →+ DualA I where
  toFun f := DualReg.ofDual (f.toDual ∘ₗ b.resL)
  map_zero' := DualReg.ext fun _ => rfl
  map_add' _ _ := DualReg.ext fun _ => rfl

theorem dualInc_apply (f : DualA (subInst I Z')) (a : envAlg I) :
    (b.dualInc f).toDual a = f.toDual (b.resL a) := rfl

theorem dualInc_equivariant (g : I.grp) (f : DualA (subInst I Z')) :
    b.dualInc (σS I Z' g f) = σA I g (b.dualInc f) :=
  DualReg.ext fun a => by
    rw [σA_apply, DualReg.smul_apply, dualInc_apply, dualInc_apply, b.resL_mul, b.resL_envOf]
    rfl

end Blk

/-- **`D(A_ρ) = ι₁ D(A₁) + ι₂ D(A₂)`**, with additive choices: `A_ρ → A₁ × A₂` is injective, so
every functional on `A_ρ` extends to `A₁ × A₂`. -/
theorem exists_dual_split {Z₁ Z₂ : TensorShape} (b₁ : Blk I Z₁) (b₂ : Blk I Z₂)
    (hsum : ∀ y, b₁.put (b₁.get y) + b₂.put (b₂.get y) = y) :
    ∃ (e₁ : DualA I →+ DualA (subInst I Z₁)) (e₂ : DualA I →+ DualA (subInst I Z₂)),
      ∀ w, b₁.dualInc (e₁ w) + b₂.dualInc (e₂ w) = w := by
  -- the joint restriction `A_ρ → End(M₁) × End(M₂)` is injective
  set V := Module.End (ZMod I.p) (Fin (subInst I Z₁).D → ZMod I.p) ×
    Module.End (ZMod I.p) (Fin (subInst I Z₂).D → ZMod I.p)
  let j' : envAlg I →ₗ[ZMod I.p] V :=
    { toFun := fun a => (res I b₁.put b₁.get a, res I b₂.put b₂.get a)
      map_add' := fun a a' => by
        refine Prod.ext (LinearMap.ext fun y => ?_) (LinearMap.ext fun y => ?_)
        · show b₁.get ((a.1 + a'.1) (b₁.put y)) = b₁.get (a.1 (b₁.put y)) + b₁.get (a'.1 (b₁.put y))
          rw [LinearMap.add_apply, map_add]
        · show b₂.get ((a.1 + a'.1) (b₂.put y)) = b₂.get (a.1 (b₂.put y)) + b₂.get (a'.1 (b₂.put y))
          rw [LinearMap.add_apply, map_add]
      map_smul' := fun r a => by
        refine Prod.ext (LinearMap.ext fun y => ?_) (LinearMap.ext fun y => ?_)
        · show b₁.get ((r • a.1) (b₁.put y)) = r • b₁.get (a.1 (b₁.put y))
          rw [LinearMap.smul_apply]
          exact (b₁.get.toZModLinearMap I.p).map_smul r _
        · show b₂.get ((r • a.1) (b₂.put y)) = r • b₂.get (a.1 (b₂.put y))
          rw [LinearMap.smul_apply]
          exact (b₂.get.toZModLinearMap I.p).map_smul r _ }
  have hj : Function.Injective j' := by
    intro a₁ a₂ h
    have h1 : res I b₁.put b₁.get a₁.1 = res I b₁.put b₁.get a₂.1 := congrArg Prod.fst h
    have h2 : res I b₂.put b₂.get a₁.1 = res I b₂.put b₂.get a₂.1 := congrArg Prod.snd h
    refine Subtype.ext <| LinearMap.ext fun y => ?_
    rw [← hsum y, map_add, map_add, (b₁.block a₁.1 a₁.2).1, (b₂.block a₁.1 a₁.2).1,
      (b₁.block a₂.1 a₂.2).1, (b₂.block a₂.1 a₂.2).1, h1, h2]
  let eq := LinearEquiv.ofInjective j' hj
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range j')
  let proj := Submodule.projectionOnto (LinearMap.range j') C hC
  -- the extension of `w` to `End(M₁) × End(M₂)`
  let F : DualA I →+ (V →+ ZMod I.p) :=
    { toFun := fun w => (w.toDual ∘ₗ eq.symm.toLinearMap ∘ₗ proj).toAddMonoidHom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hF : ∀ w a, F w (j' a) = w.toDual a := by
    intro w a
    change w.toDual (eq.symm (proj (j' a))) = _
    have : proj (j' a) = eq a := by
      have h0 : j' a ∈ LinearMap.range j' := ⟨a, rfl⟩
      rw [show proj (j' a) = ⟨j' a, h0⟩ from
        Submodule.projectionOnto_apply_left hC ⟨j' a, h0⟩]
      rfl
    rw [this, LinearEquiv.symm_apply_apply]
  let u₁ : envAlg (subInst I Z₁) →+ V :=
    (AddMonoidHom.inl _ _).comp (envAlg (subInst I Z₁)).val.toAddMonoidHom
  let u₂ : envAlg (subInst I Z₂) →+ V :=
    (AddMonoidHom.inr _ _).comp (envAlg (subInst I Z₂)).val.toAddMonoidHom
  refine ⟨{ toFun := fun w => DualReg.ofDual
              { toFun := fun x => F w (u₁ x)
                map_add' := fun x x' => by rw [map_add, map_add]
                map_smul' := fun r x => ZMod.map_smul ((F w).comp u₁) r x }
            map_zero' := DualReg.ext fun _ => rfl
            map_add' := fun _ _ => DualReg.ext fun _ => rfl },
    { toFun := fun w => DualReg.ofDual
        { toFun := fun x => F w (u₂ x)
          map_add' := fun x x' => by rw [map_add, map_add]
          map_smul' := fun r x => ZMod.map_smul ((F w).comp u₂) r x }
      map_zero' := DualReg.ext fun _ => rfl
      map_add' := fun _ _ => DualReg.ext fun _ => rfl }, fun w => DualReg.ext fun a => ?_⟩
  change F w (u₁ (b₁.resL a)) + F w (u₂ (b₂.resL a)) = w.toDual a
  rw [← map_add, ← hF w a]
  congr 1
  change ((res I b₁.put b₁.get a, 0) + (0, res I b₂.put b₂.get a) : V) = _
  rw [Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-! ### Separation by the augmentation ideal -/

/-- **The augmentation ideal separates the block `b` from the block `b'`** (`family:binary-images`: "their annihilator sums are the augmentation ideal"): for every `g ∈ D` some
element of `A_ρ` acts as `g - 1` on the first block and as `0` on the second. -/
def SepE {Z₁ Z₂ : TensorShape} (b : Blk I Z₁) (b' : Blk I Z₂) : Prop :=
  ∀ g : I.grp, ∃ a ∈ envAlg I, res I b.put b.get a = repL (subInst I Z₁) g - 1 ∧
    res I b'.put b'.get a = 0

theorem res_sub {Z' : TensorShape} (put : (Fin (subInst I Z').D → ZMod I.p) →+ (Fin I.D → ZMod I.p))
    (get : (Fin I.D → ZMod I.p) →+ (Fin (subInst I Z').D → ZMod I.p))
    (a a' : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) :
    res I put get (a - a') = res I put get a - res I put get a' :=
  LinearMap.ext fun y => by simp [res_apply]

theorem sepE_symm {Z₁ Z₂ : TensorShape} (b : Blk I Z₁) (b' : Blk I Z₂) (h : SepE I b b') :
    SepE I b' b := by
  intro g
  obtain ⟨a, ha, h1, h2⟩ := h g
  have hg : repL I g - 1 ∈ envAlg I :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨g, rfl⟩) (Subalgebra.one_mem _)
  have hr : ∀ {Z' : TensorShape} (c : Blk I Z'),
      res I c.put c.get (repL I g - 1) = repL (subInst I Z') g - 1 := fun c => by
    rw [res_sub]
    have e1 := congrArg Subtype.val (c.resL_envOf g)
    have e2 := congrArg Subtype.val c.resL_one
    rw [c.resL_val] at e1 e2
    rw [show repL I g = ((envOf I g : envAlg I) : Module.End (ZMod I.p) _) from rfl, e1,
      show (1 : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) =
        ((1 : envAlg I) : Module.End (ZMod I.p) _) from rfl, e2]
    rfl
  refine ⟨repL I g - 1 - a, Subalgebra.sub_mem _ hg ha, ?_, ?_⟩
  · rw [res_sub, hr, h2, sub_zero]
  · rw [res_sub, hr, h1, sub_self]

/-- **Common functionals are fixed** (`family:binary-images`: one common scalar character): if
`ι₁ d = ι₂ e`, then `d` is fixed by `D`. -/
theorem fixed_of_dualInc_eq {Z₁ Z₂ : TensorShape} (b₁ : Blk I Z₁) (b₂ : Blk I Z₂)
    (hsep : SepE I b₁ b₂) (d : DualA (subInst I Z₁)) (e : DualA (subInst I Z₂))
    (h : b₁.dualInc d = b₂.dualInc e) (g : I.grp) : σS I Z₁ g d = d := by
  refine DualReg.ext fun c => ?_
  obtain ⟨c', rfl⟩ := b₁.resL_surj c
  obtain ⟨a, ha, h1, h2⟩ := hsep g
  have hr1 : b₁.resL ⟨a, ha⟩ = envS I Z₁ g - 1 := Subtype.ext h1
  have hr2 : b₂.resL ⟨a, ha⟩ = 0 := Subtype.ext h2
  have key : d.toDual (b₁.resL c' * (envS I Z₁ g - 1)) = 0 := by
    rw [← hr1, ← b₁.resL_mul, ← Blk.dualInc_apply, h, Blk.dualInc_apply, b₂.resL_mul, hr2,
      mul_zero, map_zero]
  rw [σS_toDual, ← sub_eq_zero, ← map_sub]
  have e : b₁.resL c' * envS I Z₁ g - b₁.resL c' = b₁.resL c' * (envS I Z₁ g - 1) :=
    Subtype.ext (by simp [mul_sub])
  rw [e]
  exact key

/-- `D` is perfect (each factor is, `Cited.steinberg81_derived_perfect_centralExt_split`). -/
theorem isPerfect_grp (hI : I.Valid) : IsPerfect I.grp := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  have hP : ∀ i, IsPerfect (Fs i).form.derived := fun i =>
    (Cited.steinberg81_derived_perfect_centralExt_split (Fs i).form (hw.1 i).1
      (Or.inl (hw.1 i).2)).1
  have hC : IsPerfect (ClProd Fs) := isPerfect_pi hP
  unfold IsPerfect at hC ⊢
  have hs : (⊤ : Subgroup (ClProd Fs)).map Φ = ⊤ := Subgroup.map_top_of_surjective Φ hw.2.2.1
  rw [← hs, ← Subgroup.map_commutator, hC]

/-- **Functionals fixed by `D` decompose into fixed functionals**: if `w` is fixed and
`w = ι₁ x + ι₂ y`, then `x` is fixed (`D` is perfect, and `g ↦ g x - x` is a homomorphism into the
fixed functionals). -/
theorem fixed_of_fixed {Z₁ Z₂ : TensorShape} (hI : I.Valid) (b₁ : Blk I Z₁) (b₂ : Blk I Z₂)
    (hsep : SepE I b₁ b₂) (w : DualA I) (hw : ∀ g, σA I g w = w) (x : DualA (subInst I Z₁))
    (y : DualA (subInst I Z₂)) (hxy : b₁.dualInc x + b₂.dualInc y = w) (g : I.grp) :
    σS I Z₁ g x = x := by
  have hd : ∀ h : I.grp, ∀ h' : I.grp, σS I Z₁ h'
      (σS I Z₁ h x - x) = σS I Z₁ h x - x := by
    intro h
    refine fixed_of_dualInc_eq I b₁ b₂ hsep _ (-(σS I Z₂ h y - y)) ?_
    rw [map_sub, map_neg, map_sub, Blk.dualInc_equivariant, Blk.dualInc_equivariant]
    have e1 : b₁.dualInc x = w - b₂.dualInc y := eq_sub_of_add_eq hxy
    rw [e1, map_sub, hw]
    abel
  let f : I.grp →* Multiplicative (DualA (subInst I Z₁)) :=
    { toFun := fun h => Multiplicative.ofAdd (σS I Z₁ h x - x)
      map_one' := by simp
      map_mul' := fun h h' => by
        rw [← ofAdd_add]
        congr 1
        rw [map_mul, mul_apply_eq_comp]
        have := hd h' h
        rw [map_sub] at this
        rw [sub_eq_iff_eq_add.1 this]
        abel }
  have := congrArg (fun F => Multiplicative.toAdd (F g)) ((isPerfect_grp I hI).hom_eq_one f)
  simp only [MonoidHom.one_apply] at this
  exact sub_eq_zero.1 this

/-! ### Gluing -/

/-- **Gluing maps from the duals of the enveloping algebras of two blocks** (`family:binary-images`, `family:representation-reduction`). Let `M = M₁ ⊕ M₂` be split into the modules of the shapes `Z₁`, `Z₂`,
separated by the augmentation ideal (`SepE`), and let `o₁`, `o₂` be target answers (`E = I`) with
maps `D(A_i) → E_i` that kill the fixed vectors and have kernels spanned by type images
(`EnvCover0`). Then `D(A_ρ)` maps to `E₁ ⊕ E₂` (`sumOut`) in the same way: write
`w = ι₁ w₁ + ι₂ w₂` and apply the maps to `w₁` and `w₂`; the ambiguity in `w_i` consists of fixed
vectors (`fixed_of_dualInc_eq`), which the maps kill. -/
theorem envCover0_glue (hI : I.Valid) {Z₁ Z₂ : TensorShape} (b₁ : Blk I Z₁) (b₂ : Blk I Z₂)
    (hsum : ∀ y, b₁.put (b₁.get y) + b₂.put (b₂.get y) = y) (hsep : SepE I b₁ b₂)
    (o₁ o₂ : ReprRedOut) (hE₁ : o₁.modE = o₁.modI) (hE₂ : o₂.modE = o₂.modI)
    (h₁ : EnvCover0 (subInst I Z₁) o₁) (h₂ : EnvCover0 (subInst I Z₂) o₂) :
    EnvCover0 I (sumOut o₁ o₂) := by
  have hsep' := sepE_symm I b₁ b₂ hsep
  obtain ⟨e₁, e₂, he⟩ := exists_dual_split I b₁ b₂ hsum
  rcases o₁ with ⟨Q₁, E₁, i₁, p₁, k₁, m₁, t₁⟩
  rcases o₂ with ⟨Q₂, E₂, i₂, p₂, k₂, m₂, t₂⟩
  dsimp only at hE₁ hE₂
  subst hE₁ hE₂
  obtain ⟨s₁, π₁, hn₁, hc₁, hk₁, hf₁⟩ := h₁
  obtain ⟨s₂, π₂, hn₂, hc₂, hk₂, hf₂⟩ := h₂
  set B := vecBi (R := ZMod I.p) E₁.dim E₂.dim with hB
  let π : Fin (s₁ + s₂) → DualA I →+ (Fin (E₁.dim + E₂.dim) → ZMod I.p) := fun k =>
    Fin.addCases (fun k₁ => B.put₁.comp ((π₁ k₁).comp e₁))
      (fun k₂ => B.put₂.comp ((π₂ k₂).comp e₂)) k
  have hπ₁ : ∀ (k₁ : Fin s₁) w, π (Fin.castAdd s₂ k₁) w = B.put₁ (π₁ k₁ (e₁ w)) := by
    intro k₁ w
    simp only [π, Fin.addCases_left, AddMonoidHom.comp_apply]
  have hπ₂ : ∀ (k₂ : Fin s₂) w, π (Fin.natAdd s₁ k₂) w = B.put₂ (π₂ k₂ (e₂ w)) := by
    intro k₂ w
    simp only [π, Fin.addCases_right, AddMonoidHom.comp_apply]
  have hnum : I.numOf (sumOut ⟨E₁, E₁, i₁, p₁, k₁, m₁, t₁⟩ ⟨E₂, E₂, i₂, p₂, k₂, m₂, t₂⟩).modI =
      B.sub (I.numOf E₁) (I.numOf E₂) := numOf_sumQ I E₁ E₂
  have hden : I.denOf (sumOut ⟨E₁, E₁, i₁, p₁, k₁, m₁, t₁⟩ ⟨E₂, E₂, i₂, p₂, k₂, m₂, t₂⟩).modI =
      B.sub (I.denOf E₁) (I.denOf E₂) := denOf_sumQ I E₁ E₂
  -- the components of `w`, and the fixed ambiguity
  have hd₁ : ∀ g w, ∀ g' : I.grp, σS I Z₁ g' (e₁ (σA I g w) - σS I Z₁ g (e₁ w)) =
      e₁ (σA I g w) - σS I Z₁ g (e₁ w) := by
    intro g w
    refine fixed_of_dualInc_eq I b₁ b₂ hsep _ (σS I Z₂ g (e₂ w) - e₂ (σA I g w)) ?_
    have h1 : b₁.dualInc (e₁ (σA I g w)) = σA I g w - b₂.dualInc (e₂ (σA I g w)) :=
      eq_sub_of_add_eq (he _)
    have h2 : b₁.dualInc (e₁ w) = w - b₂.dualInc (e₂ w) := eq_sub_of_add_eq (he _)
    rw [map_sub, map_sub, b₁.dualInc_equivariant, b₂.dualInc_equivariant, h1, h2, map_sub]
    abel
  have hd₂ : ∀ g w, ∀ g' : I.grp, σS I Z₂ g' (e₂ (σA I g w) - σS I Z₂ g (e₂ w)) =
      e₂ (σA I g w) - σS I Z₂ g (e₂ w) := by
    intro g w
    refine fixed_of_dualInc_eq I b₂ b₁ hsep' _ (σS I Z₁ g (e₁ w) - e₁ (σA I g w)) ?_
    have h1 : b₂.dualInc (e₂ (σA I g w)) = σA I g w - b₁.dualInc (e₁ (σA I g w)) :=
      eq_sub_of_add_eq' (he _)
    have h2 : b₂.dualInc (e₂ w) = w - b₁.dualInc (e₁ w) := eq_sub_of_add_eq' (he _)
    rw [map_sub, map_sub, b₁.dualInc_equivariant, b₂.dualInc_equivariant, h1, h2, map_sub]
    abel
  refine ⟨s₁ + s₂, π, fun k w => ?_, fun k j hj g hg w => ?_, fun w hw => ?_, fun k w hw => ?_⟩
  · -- the numerator
    rw [hnum]
    refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · erw [hπ₁]
      exact B.put₁_mem_sub (hn₁ k₁ (e₁ w))
    · erw [hπ₂]
      exact B.put₂_mem_sub (hn₂ k₂ (e₂ w))
  · -- compatibility with the generators
    change π k (σA I g w) - decMat (decFp I.p) (E₁.dim + E₂.dim) (E₁.dim + E₂.dim)
      ((sumQ E₁ E₂).act.getD j []) *ᵥ π k w ∈ _
    rw [hden, decMat_sumQ_act]
    refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · erw [hπ₁, hπ₁]
      change W10Cogen.inlV _ _ _ - blockSum _ _ *ᵥ W10Cogen.inlV _ _ _ ∈ _
      rw [W10Cogen.blockSum_mulVec_inlV, ← map_sub]
      refine B.put₁_mem_sub ?_
      have e : π₁ k₁ (e₁ (σA I g w)) - decMat (decFp I.p) E₁.dim E₁.dim (E₁.act.getD j []) *ᵥ
          π₁ k₁ (e₁ w) = π₁ k₁ (e₁ (σA I g w) - σS I Z₁ g (e₁ w)) +
            (π₁ k₁ (σS I Z₁ g (e₁ w)) - decMat (decFp I.p) E₁.dim E₁.dim (E₁.act.getD j []) *ᵥ
              π₁ k₁ (e₁ w)) := by
        rw [map_sub]; abel
      rw [e]
      exact add_mem (hf₁ k₁ _ (hd₁ g w)) (hc₁ k₁ j hj g hg (e₁ w))
    · erw [hπ₂, hπ₂]
      change W10Cogen.inrV _ _ _ - blockSum _ _ *ᵥ W10Cogen.inrV _ _ _ ∈ _
      rw [W10Cogen.blockSum_mulVec_inrV, ← map_sub]
      refine B.put₂_mem_sub ?_
      have e : π₂ k₂ (e₂ (σA I g w)) - decMat (decFp I.p) E₂.dim E₂.dim (E₂.act.getD j []) *ᵥ
          π₂ k₂ (e₂ w) = π₂ k₂ (e₂ (σA I g w) - σS I Z₂ g (e₂ w)) +
            (π₂ k₂ (σS I Z₂ g (e₂ w)) - decMat (decFp I.p) E₂.dim E₂.dim (E₂.act.getD j []) *ᵥ
              π₂ k₂ (e₂ w)) := by
        rw [map_sub]; abel
      rw [e]
      exact add_mem (hf₂ k₂ _ (hd₂ g w)) (hc₂ k₂ j hj g hg (e₂ w))
  · -- the common kernel
    rw [← he w]
    refine add_mem (W10Cogen.closure_typeImgs_map I (σS I Z₁) (σA I) b₁.dualInc
      b₁.dualInc_equivariant (hk₁ (e₁ w) fun k₁ => ?_))
      (W10Cogen.closure_typeImgs_map I (σS I Z₂) (σA I) b₂.dualInc
      b₂.dualInc_equivariant (hk₂ (e₂ w) fun k₂ => ?_))
    · have := hw (Fin.castAdd s₂ k₁)
      rw [hden] at this
      erw [hπ₁] at this
      exact Eq.subst (motive := fun x => x ∈ I.denOf E₁) (B.get₁_put₁ _)
        (BiData.mem_sub.1 this).1
    · have := hw (Fin.natAdd s₁ k₂)
      rw [hden] at this
      erw [hπ₂] at this
      exact Eq.subst (motive := fun x => x ∈ I.denOf E₂) (B.get₂_put₂ _)
        (BiData.mem_sub.1 this).2
  · -- fixed vectors
    rw [hden]
    refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · erw [hπ₁]
      exact B.put₁_mem_sub (hf₁ k₁ _ fun g => fixed_of_fixed I hI b₁ b₂ hsep w hw _ _ (he w) g)
    · erw [hπ₂]
      exact B.put₂_mem_sub (hf₂ k₂ _ fun g => fixed_of_fixed I hI b₂ b₁ hsep' w hw _ _
        (by rw [add_comm]; exact he w) g)

end GroupIso.W12Cogen
