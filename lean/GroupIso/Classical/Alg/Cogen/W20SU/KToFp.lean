import GroupIso.Classical.BinaryTransport
import GroupIso.Classical.Alg.Defs

/-!
# Injectivity over the defining-field algebra gives injectivity over the prime-field algebra

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:binary-images`: "For a primitive
idempotent `e ∈ 𝒜` associated with a nontrivial simple module, the right ideal `e𝒜` is unchanged
by prime-field restriction. Its `F_2`-dual is identified with the same defining-field injective by
the field-trace pairing"; `family:su-square`, the scalars `K · 1` in the prime-field algebra of
`family:su-square`), namespace `GroupIso.W20CogenSU`.

Let `ρ` be a `K`-linear representation of `G` on `W` whose prime-field enveloping algebra
`Span_{F_p} ρ(G)` contains the scalars `K · 1`. If `N/P` is injective over the defining-field
algebra `Span_K ρ(G)` (`IsAInjectiveK`), it is injective over the prime-field algebra
(`IsAInjective`, `isAInjective_of_K`): a module `U` on which `G` acts through
`Span_{F_p} ρ(G)` becomes a `K`-module through the scalars `c · 1` of that algebra, on which `G`
acts `K`-linearly through `Span_K ρ(G)`; a map from `U₀ ≤ U` that is equivariant modulo `P` is
`K`-linear modulo `P`, so it agrees modulo `P` with a `K`-linear map, which extends.

* `asAlg_ofCoeff`, `envFp_mem_range`: the prime-field algebra as the image of `ℤ[G]`.
* `isAInjective_of_K`.

All proved; no citation.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical

section KToFp

variable {K G W : Type*} [Field K] [Group G] [AddCommGroup W] [Module K W]

/-- `ρ̃(Σ c_g g) = Σ c_g ρ(g)`. -/
theorem asAlg_ofCoeff {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (c : G →₀ k) :
    ρ.asAlgebraHom (MonoidAlgebra.ofCoeff c) = c.sum fun g a => a • ρ g := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]

/-- The prime-field enveloping algebra lies in the image of `ℤ[G]`. -/
theorem envFp_mem_range (ρ : Representation K G W) {a : Module.End K W} (ha : a ∈ envFp ρ) :
    ∃ x : MonoidAlgebra ℤ G, (toIntRep ρ).asAlgebraHom x = a.restrictScalars ℤ := by
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    exact ⟨MonoidAlgebra.of ℤ G g, by rw [Representation.asAlgebraHom_of]; rfl⟩
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, hx, hy]; rfl⟩
  | neg a _ ha =>
    obtain ⟨x, hx⟩ := ha
    exact ⟨-x, by rw [map_neg, hx]; rfl⟩

/-- **Injectivity over the defining-field algebra gives injectivity over the prime-field algebra**
when the prime-field algebra contains the scalars `K · 1` (`family:binary-images`, `family:su-square`). -/
theorem isAInjective_of_K (ρ : Representation K G W) (N P : Submodule K W)
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) (hsc : ∀ c : K, c • (1 : Module.End K W) ∈ envFp ρ)
    (hinj : IsAInjectiveK ρ ρ N P) :
    IsAInjective (toIntRep ρ) (toIntRep ρ) N.toAddSubgroup P.toAddSubgroup := by
  classical
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  set R := (toIntRep ρ).asAlgebraHom with hR
  set S := σ.asAlgebraHom with hS
  have hker : ∀ x, R x = 0 → S x = 0 := by
    intro x hx
    have h1 : R x = x.coeff.sum fun g k => k • toIntRep ρ g := by rw [← asAlg_ofCoeff]
    have h2 : S x = x.coeff.sum fun g k => k • σ g := by rw [← asAlg_ofCoeff]
    rw [h2]
    rw [h1] at hx
    exact hrel _ hx
  have hRof : ∀ g, R (MonoidAlgebra.of ℤ G g) = toIntRep ρ g := fun g =>
    Representation.asAlgebraHom_of _ g
  have hSof : ∀ g, S (MonoidAlgebra.of ℤ G g) = σ g := fun g =>
    Representation.asAlgebraHom_of _ g
  have hcongr : ∀ x y, R x = R y → S x = S y := fun x y h =>
    sub_eq_zero.1 (by rw [← map_sub]; exact hker _ (by rw [map_sub, h, sub_self]))
  choose cf hcf using fun c : K => envFp_mem_range ρ (hsc c)
  have hRc : ∀ c : K, R (cf c) = (c • (1 : Module.End K W)).restrictScalars ℤ := hcf
  -- the scalar action of `K` on `U`
  let θ : K →+* Module.End ℤ U :=
    { toFun := fun c => S (cf c)
      map_one' := by
        rw [← map_one S]
        exact hcongr _ _ (by rw [hRc, map_one]; ext w; simp)
      map_mul' := fun a b => by
        rw [← map_mul S]
        exact hcongr _ _ (by rw [hRc, map_mul, hRc, hRc]; ext w; simp [mul_smul])
      map_zero' := by
        rw [← map_zero S]
        exact hcongr _ _ (by rw [hRc, map_zero]; ext w; simp)
      map_add' := fun a b => by
        rw [← map_add S]
        exact hcongr _ _ (by rw [hRc, map_add, hRc, hRc]; ext w; simp [add_smul]) }
  let _ : Module K U := Module.compHom U θ
  have hsmulU : ∀ (c : K) (u : U), c • u = S (cf c) u := fun _ _ => rfl
  have hcomm : ∀ (g : G) (c : K) (u : U), σ g (S (cf c) u) = S (cf c) (σ g u) := by
    intro g c u
    have h := hcongr (MonoidAlgebra.of ℤ G g * cf c) (cf c * MonoidAlgebra.of ℤ G g) (by
      rw [map_mul, map_mul, hRc, Representation.asAlgebraHom_of]
      ext w
      simp)
    rw [map_mul, map_mul, Representation.asAlgebraHom_of] at h
    exact congrArg (fun F : Module.End ℤ U => F u) h
  let σK : Representation K G U :=
    { toFun := fun g =>
        { toFun := σ g
          map_add' := map_add _
          map_smul' := fun c u => hcomm g c u }
      map_one' := by ext u; simp
      map_mul' := fun g h => by ext u; simp }
  have hσK : ∀ g u, σK g u = σ g u := fun _ _ => rfl
  -- `S x` and `R x` preserve `U₀` and `P`, and `f` is compatible with them on `U₀`
  have hSU₀ : ∀ x : MonoidAlgebra ℤ G, ∀ u ∈ U₀, S x u ∈ U₀ := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g => intro u hu; rw [Representation.asAlgebraHom_of]; exact hU₀ g u hu
    | add x y hx hy => intro u hu; rw [map_add, LinearMap.add_apply]; exact U₀.add_mem (hx u hu) (hy u hu)
    | smul r x hx => intro u hu; rw [map_smul, LinearMap.smul_apply]; exact U₀.zsmul_mem (hx u hu) r
  have hfx : ∀ x : MonoidAlgebra ℤ G, ∀ u ∈ U₀, f (S x u) - R x (f u) ∈ P := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      intro u hu
      rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
      exact hfeq g u hu
    | add x y hx hy =>
      intro u hu
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
      have : f (S x u) + f (S y u) - (R x (f u) + R y (f u)) =
          (f (S x u) - R x (f u)) + (f (S y u) - R y (f u)) := by abel
      rw [this]
      exact P.add_mem (hx u hu) (hy u hu)
    | smul r x hx =>
      intro u hu
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, ← zsmul_sub]
      exact P.toAddSubgroup.zsmul_mem (hx u hu) r
  have hfK : ∀ (c : K), ∀ u ∈ U₀, f (c • u) - c • f u ∈ P := by
    intro c u hu
    have := hfx (cf c) u hu
    rwa [hRc] at this
  -- `U₀` as a `K`-subspace
  let U₀K : Submodule K U :=
    { carrier := U₀
      add_mem' := U₀.add_mem
      zero_mem' := U₀.zero_mem
      smul_mem' := fun c u hu => hSU₀ (cf c) u hu }
  -- a `K`-linear map agreeing with `f` modulo `P` on `U₀`
  obtain ⟨Cc, hCc⟩ := Submodule.exists_isCompl U₀K
  let bU := Module.Basis.ofVectorSpace K U₀K
  let f₀ : U₀K →ₗ[K] W := bU.constr K fun i => f (bU i)
  let F : U →ₗ[K] W := f₀ ∘ₗ U₀K.projectionOnto Cc hCc
  have hf₀ : ∀ x : U₀K, f₀ x - f x ∈ P ∧ f₀ x ∈ N := by
    intro x
    have hx : x ∈ Submodule.span K (Set.range bU) := by rw [bU.span_eq]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [Module.Basis.constr_basis, sub_self]
      exact ⟨P.zero_mem, hfN _ (bU i).2⟩
    | zero => rw [map_zero, Submodule.coe_zero, map_zero, sub_zero]; exact ⟨P.zero_mem, N.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add, Submodule.coe_add, map_add]
      have : f₀ x + f₀ y - (f x + f y) = (f₀ x - f x) + (f₀ y - f y) := by abel
      rw [this]
      exact ⟨P.add_mem hx.1 hy.1, N.add_mem hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [map_smul, Submodule.coe_smul]
      have : a • f₀ x - f (a • (x : U)) = a • (f₀ x - f x) - (f (a • (x : U)) - a • f x) := by
        rw [smul_sub]; abel
      rw [this]
      exact ⟨P.sub_mem (P.smul_mem a hx.1) (hfK a x x.2), N.smul_mem a hx.2⟩
  have hF : ∀ u ∈ U₀, F u - f u ∈ P ∧ F u ∈ N := by
    intro u hu
    have e : F u = f₀ ⟨u, hu⟩ := by
      change f₀ (U₀K.projectionOnto Cc hCc u) = _
      rw [Submodule.projectionOnto_apply_of_mem_left hCc (show u ∈ U₀K from hu)]
    rw [e]
    exact hf₀ ⟨u, hu⟩
  -- the relations over `K`
  have hrelK : ∀ c : G →₀ K, (c.sum fun g k => k • ρ g) = 0 →
      (c.sum fun g k => k • σK g) = 0 := by
    intro c hc
    set x : MonoidAlgebra ℤ G := c.sum fun g k => cf k * MonoidAlgebra.of ℤ G g with hx
    have hRx : R x = 0 := by
      rw [hx, map_finsuppSum]
      ext w
      have hw := congrArg (fun F : Module.End K W => F w) hc
      simp only [LinearMap.zero_apply] at hw
      rw [LinearMap.zero_apply, ← hw]
      simp only [map_mul, hRc, hRof, Finsupp.sum, LinearMap.sum_apply,
        mul_apply_eq_comp, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
        one_apply_eq_self, toIntRep_apply]
    have hSx := hker x hRx
    ext u
    have hu := congrArg (fun F : Module.End ℤ U => F u) hSx
    simp only [LinearMap.zero_apply] at hu ⊢
    rw [← hu, hx, map_finsuppSum]
    simp only [map_mul, hSof, Finsupp.sum, LinearMap.sum_apply,
      mul_apply_eq_comp, LinearMap.smul_apply, hσK, hsmulU]
  obtain ⟨f', hf'N, hf'eq, hf'agree⟩ := hinj U σK hrelK U₀K (fun g u hu => hU₀ g u hu) F
    (fun u hu => (hF u hu).2) (fun g u hu => by
      rw [hσK]
      have : F (σ g u) - ρ g (F u) =
          (F (σ g u) - f (σ g u)) + (f (σ g u) - ρ g (f u)) - ρ g (F u - f u) := by
        rw [map_sub]; abel
      rw [this]
      exact P.sub_mem (P.add_mem (hF _ (hU₀ g u hu)).1 (hfeq g u hu)) (hP g _ (hF u hu).1))
  refine ⟨f'.toAddMonoidHom, fun u => hf'N u, fun g u => hf'eq g u, fun u hu => ?_⟩
  change f' u - f u ∈ P
  have : f' u - f u = (f' u - F u) + (F u - f u) := by abel
  rw [this]
  exact P.add_mem (hf'agree u hu) (hF u hu).1

end KToFp

end GroupIso.W20CogenSU
