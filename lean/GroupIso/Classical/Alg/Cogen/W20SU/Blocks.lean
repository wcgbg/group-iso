import GroupIso.Classical.Alg.Cogen.W20SU.KToFp

/-!
# Injectivity over an enveloping algebra split by a central idempotent

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:binary-images`: composition-disjoint
blocks separate by the two-sided Chinese remainder argument, so the joint algebra is a product of
the block algebras and its injective modules are the sums of the block injectives), namespace
`GroupIso.W20CogenSU`.

Let `A` be the prime-field enveloping algebra of `ρA` (the image of `ℤ[G]`) and `e ∈ ℤ[G]` an
element whose image in `A` is a central idempotent. Let `N/P` be an `A`-module (every relation of
`ρA` holds on `N/P`).

* `isAInjective_of_idem`: if the parts `N₁/P` (where `e` acts as the identity) and `N₂/P` (where
  `e` acts as zero) are injective over `A`, so is `N/P`: a map splits as `e f + (1 - e) f`.
* `isAInjective_of_block`: if `e` acts as the identity on `N/P` and `N/P` is injective over the
  algebra of a representation `ρA₁` whose relations, multiplied by `e`, are relations of `ρA` (the
  block `e · WA`), then `N/P` is injective over `A`: a module `U` over `A` contains the
  `A₁`-module `e U`, and maps are extended from `e U` and composed with `e`.
* `asAlg_apply_mem`, `asAlg_equivariant`: the action of `ℤ[G]` preserves invariant subgroups and
  maps equivariant modulo `P`.

All proved; no citation.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical

section Blocks

variable {G W WA : Type*} [Group G] [AddCommGroup W] [AddCommGroup WA]

/-- The action of `ℤ[G]` preserves invariant subgroups. -/
theorem asAlg_apply_mem {U : Type*} [AddCommGroup U] (σ : Representation ℤ G U)
    {X : AddSubgroup U} (hX : IsInv σ X) (x : MonoidAlgebra ℤ G) {u : U} (hu : u ∈ X) :
    σ.asAlgebraHom x u ∈ X := by
  induction x using MonoidAlgebra.induction_on generalizing u with
  | of g => rw [Representation.asAlgebraHom_of]; exact hX g u hu
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact X.add_mem (hx hu) (hy hu)
  | smul r x hx => rw [map_smul, LinearMap.smul_apply]; exact X.zsmul_mem (hx hu) r

/-- A map equivariant modulo `P` on an invariant `U₀` is equivariant for the action of `ℤ[G]`. -/
theorem asAlg_equivariant {U : Type*} [AddCommGroup U] (σ : Representation ℤ G U)
    (ρ : Representation ℤ G W) {U₀ : AddSubgroup U} {P : AddSubgroup W}
    (f : U →+ W) (hfeq : ∀ g, ∀ u ∈ U₀, f (σ g u) - ρ g (f u) ∈ P) (x : MonoidAlgebra ℤ G)
    {u : U} (hu : u ∈ U₀) : f (σ.asAlgebraHom x u) - ρ.asAlgebraHom x (f u) ∈ P := by
  induction x using MonoidAlgebra.induction_on generalizing u with
  | of g =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    exact hfeq g u hu
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
    have : f (σ.asAlgebraHom x u) + f (σ.asAlgebraHom y u) -
        (ρ.asAlgebraHom x (f u) + ρ.asAlgebraHom y (f u)) =
        (f (σ.asAlgebraHom x u) - ρ.asAlgebraHom x (f u)) +
          (f (σ.asAlgebraHom y u) - ρ.asAlgebraHom y (f u)) := by abel
    rw [this]
    exact P.add_mem (hx hu) (hy hu)
  | smul r x hx =>
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, ← zsmul_sub]
    exact P.zsmul_mem (hx hu) r

/-- The relations of `ρA` hold on every module satisfying them, for elements of `ℤ[G]`. -/
theorem asAlg_rel {U : Type*} [AddCommGroup U] (ρA : Representation ℤ G WA)
    (σ : Representation ℤ G U)
    (hrel : ∀ c : G →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0)
    (x : MonoidAlgebra ℤ G) (hx : ρA.asAlgebraHom x = 0) : σ.asAlgebraHom x = 0 := by
  have h1 : ρA.asAlgebraHom x = x.coeff.sum fun g k => k • ρA g := by rw [← asAlg_ofCoeff]
  have h2 : σ.asAlgebraHom x = x.coeff.sum fun g k => k • σ g := by rw [← asAlg_ofCoeff]
  rw [h2]
  rw [h1] at hx
  exact hrel _ hx

/-- **The direct sum of the two parts of a central idempotent** (`family:binary-images`): if `e`
is a central idempotent of `A`, `N/P` is an `A`-module, and the parts where `e` acts as the
identity and as zero are injective over `A`, then `N/P` is injective over `A`. -/
theorem isAInjective_of_idem (ρA : Representation ℤ G WA) (ρ : Representation ℤ G W)
    (N P : AddSubgroup W) (hN : IsInv ρ N) (hP : IsInv ρ P)
    (hE : ∀ x : MonoidAlgebra ℤ G, ρA.asAlgebraHom x = 0 → ∀ w ∈ N, ρ.asAlgebraHom x w ∈ P)
    (e : MonoidAlgebra ℤ G) (he : ρA.asAlgebraHom (e * e) = ρA.asAlgebraHom e)
    (hec : ∀ g, ρA.asAlgebraHom (e * MonoidAlgebra.of ℤ G g) =
      ρA.asAlgebraHom (MonoidAlgebra.of ℤ G g * e))
    (N₁ N₂ : AddSubgroup W) (hN₁ : ∀ w ∈ N, ρ.asAlgebraHom e w - w ∈ P → w ∈ N₁)
    (hN₂ : ∀ w ∈ N, ρ.asAlgebraHom e w ∈ P → w ∈ N₂) (hN₁N : N₁ ≤ N) (hN₂N : N₂ ≤ N)
    (h₁ : IsAInjective ρA ρ N₁ P) (h₂ : IsAInjective ρA ρ N₂ P) :
    IsAInjective ρA ρ N P := by
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  set Re := ρ.asAlgebraHom e with hRe
  have hee : ∀ w ∈ N, Re (Re w) - Re w ∈ P := by
    intro w hw
    have := hE (e * e - e) (by rw [map_sub, he, sub_self]) w hw
    rwa [map_sub, map_mul, LinearMap.sub_apply, mul_apply_eq_comp] at this
  have hcomm : ∀ g, ∀ w ∈ N, Re (ρ g w) - ρ g (Re w) ∈ P := by
    intro g w hw
    have := hE (e * MonoidAlgebra.of ℤ G g - MonoidAlgebra.of ℤ G g * e)
      (by rw [map_sub, hec, sub_self]) w hw
    rwa [map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, Representation.asAlgebraHom_of] at this
  have hReN : ∀ w ∈ N, Re w ∈ N := fun w hw => asAlg_apply_mem ρ hN e hw
  have hReP : ∀ w ∈ P, Re w ∈ P := fun w hw => asAlg_apply_mem ρ hP e hw
  let f₁ : U →+ W := Re.toAddMonoidHom.comp f
  let f₂ : U →+ W := f - f₁
  have hf₁ : ∀ u, f₁ u = Re (f u) := fun _ => rfl
  have hf₂ : ∀ u, f₂ u = f u - Re (f u) := fun _ => rfl
  obtain ⟨f₁', hf₁'N, hf₁'eq, hf₁'ag⟩ := h₁ U σ hrel U₀ hU₀ f₁
    (fun u hu => hN₁ _ (hReN _ (hfN u hu)) (by rw [hf₁]; exact hee _ (hfN u hu)))
    (fun g u hu => by
      rw [hf₁, hf₁]
      have : Re (f (σ g u)) - ρ g (Re (f u)) =
          Re (f (σ g u) - ρ g (f u)) + (Re (ρ g (f u)) - ρ g (Re (f u))) := by
        rw [map_sub]; abel
      rw [this]
      exact P.add_mem (hReP _ (hfeq g u hu)) (hcomm g _ (hfN u hu)))
  obtain ⟨f₂', hf₂'N, hf₂'eq, hf₂'ag⟩ := h₂ U σ hrel U₀ hU₀ f₂
    (fun u hu => hN₂ _ (N.sub_mem (hfN u hu) (hReN _ (hfN u hu))) (by
      rw [hf₂, map_sub]
      have := hee _ (hfN u hu)
      rw [← neg_sub]
      exact P.neg_mem this))
    (fun g u hu => by
      rw [hf₂, hf₂]
      have : f (σ g u) - Re (f (σ g u)) - ρ g (f u - Re (f u)) =
          (f (σ g u) - ρ g (f u)) - Re (f (σ g u) - ρ g (f u)) -
            (Re (ρ g (f u)) - ρ g (Re (f u))) := by
        rw [map_sub, map_sub]; abel
      rw [this]
      exact P.sub_mem (P.sub_mem (hfeq g u hu) (hReP _ (hfeq g u hu))) (hcomm g _ (hfN u hu)))
  refine ⟨f₁' + f₂', fun u => hN₁N (hf₁'N u) |> fun h => N.add_mem h (hN₂N (hf₂'N u)),
    fun g u => ?_, fun u hu => ?_⟩
  · have : (f₁' + f₂') (σ g u) - ρ g ((f₁' + f₂') u) =
        (f₁' (σ g u) - ρ g (f₁' u)) + (f₂' (σ g u) - ρ g (f₂' u)) := by
      simp only [AddMonoidHom.add_apply, map_add]; abel
    rw [this]
    exact P.add_mem (hf₁'eq g u) (hf₂'eq g u)
  · have : (f₁' + f₂') u - f u = (f₁' u - f₁ u) + (f₂' u - f₂ u) := by
      rw [hf₁, hf₂, AddMonoidHom.add_apply]; abel
    rw [this]
    exact P.add_mem (hf₁'ag u hu) (hf₂'ag u hu)

/-- **Injectivity over a block algebra gives injectivity over the joint algebra** (`family:binary-images`): let `e` be a central idempotent of `A = Span ρA(G)` acting as the identity on the
`A`-module `N/P`, and `ρA₁` a representation whose relations, multiplied by `e`, are relations
of `ρA` (the block `e · WA`). If `N/P` is injective over the algebra of `ρA₁`, it is injective
over `A`. -/
theorem isAInjective_of_block {WA₁ : Type*} [AddCommGroup WA₁] (ρA : Representation ℤ G WA)
    (ρA₁ : Representation ℤ G WA₁) (ρ : Representation ℤ G W) (N P : AddSubgroup W)
    (e : MonoidAlgebra ℤ G) (he : ρA.asAlgebraHom (e * e) = ρA.asAlgebraHom e)
    (hec : ∀ g, ρA.asAlgebraHom (e * MonoidAlgebra.of ℤ G g) =
      ρA.asAlgebraHom (MonoidAlgebra.of ℤ G g * e))
    (hblk : ∀ x, ρA₁.asAlgebraHom x = 0 → ρA.asAlgebraHom (x * e) = 0)
    (hid : ∀ w ∈ N, ρ.asAlgebraHom e w - w ∈ P)
    (h₁ : IsAInjective ρA₁ ρ N P) : IsAInjective ρA ρ N P := by
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  set E := σ.asAlgebraHom e with hEdef
  have hEE : E * E = E := by
    have := asAlg_rel ρA σ hrel (e * e - e) (by rw [map_sub, he, sub_self])
    rwa [map_sub, map_mul, sub_eq_zero] at this
  have hEc : ∀ g, E * σ g = σ g * E := by
    intro g
    have := asAlg_rel ρA σ hrel (e * MonoidAlgebra.of ℤ G g - MonoidAlgebra.of ℤ G g * e)
      (by rw [map_sub, hec, sub_self])
    rwa [map_sub, map_mul, map_mul, Representation.asAlgebraHom_of, sub_eq_zero] at this
  -- the submodule `e U` and its representation
  set U₁ : Submodule ℤ U := LinearMap.range E with hU₁
  have hU₁inv : ∀ g, ∀ v ∈ U₁, σ g v ∈ U₁ := by
    rintro g _ ⟨u, rfl⟩
    exact ⟨σ g u, by
      have := congrArg (fun F : Module.End ℤ U => F u) (hEc g)
      simpa using this⟩
  let σ₁ : Representation ℤ G U₁ :=
    { toFun := fun g => (σ g).restrict (hU₁inv g)
      map_one' := by ext v; simp
      map_mul' := fun g h => by ext v; simp }
  have hσ₁ : ∀ g (v : U₁), ((σ₁ g v : U₁) : U) = σ g v := fun _ _ => rfl
  have hS₁ : ∀ (x : MonoidAlgebra ℤ G) (v : U₁), ((σ₁.asAlgebraHom x v : U₁) : U) =
      σ.asAlgebraHom x v := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g => intro v; rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]; rfl
    | add x y hx hy =>
      intro v
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hx, hy]
    | smul r x hx =>
      intro v
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, hx]
  have hrel₁ : ∀ c : G →₀ ℤ, (c.sum fun g k => k • ρA₁ g) = 0 →
      (c.sum fun g k => k • σ₁ g) = 0 := by
    intro c hc
    have hx : ρA₁.asAlgebraHom (MonoidAlgebra.ofCoeff c) = 0 := by rw [asAlg_ofCoeff]; exact hc
    have h0 := asAlg_rel ρA σ hrel _ (hblk _ hx)
    rw [← asAlg_ofCoeff]
    ext ⟨_, u, rfl⟩
    rw [hS₁, LinearMap.zero_apply, Submodule.coe_zero]
    have := congrArg (fun F : Module.End ℤ U => F u) h0
    simpa [map_mul] using this
  -- the restricted problem on `e U`
  set U₀₁ : AddSubgroup U₁ := U₀.comap U₁.subtype.toAddMonoidHom with hU₀₁
  have hU₀₁inv : IsInv σ₁ U₀₁ := fun g v hv => hU₀ g v hv
  set f₁ : U₁ →+ W := f.comp U₁.subtype.toAddMonoidHom with hf₁
  obtain ⟨f₁', hf₁'N, hf₁'eq, hf₁'ag⟩ := h₁ U₁ σ₁ hrel₁ U₀₁ hU₀₁inv f₁
    (fun v hv => hfN _ hv) (fun g v hv => hfeq g v hv)
  let πE : U →+ U₁ := (LinearMap.rangeRestrict E).toAddMonoidHom
  have hπE : ∀ u, ((πE u : U₁) : U) = E u := fun _ => rfl
  refine ⟨f₁'.comp πE, fun u => hf₁'N _, fun g u => ?_, fun u hu => ?_⟩
  · have e1 : πE (σ g u) = σ₁ g (πE u) := by
      apply Subtype.ext
      rw [hπE, hσ₁, hπE]
      have := congrArg (fun F : Module.End ℤ U => F u) (hEc g)
      simpa using this
    change f₁' (πE (σ g u)) - ρ g (f₁' (πE u)) ∈ P
    rw [e1]
    exact hf₁'eq g _
  · change f₁' (πE u) - f u ∈ P
    have hEu : E u ∈ U₀ := asAlg_apply_mem σ hU₀ e hu
    have h1 : f₁' (πE u) - f₁ (πE u) ∈ P := hf₁'ag _ (by change ((πE u : U₁) : U) ∈ U₀; rw [hπE]; exact hEu)
    have h2 : f (E u) - ρ.asAlgebraHom e (f u) ∈ P := asAlg_equivariant σ ρ f hfeq e hu
    have h3 := hid _ (hfN u hu)
    have e2 : f₁ (πE u) = f (E u) := rfl
    have : f₁' (πE u) - f u = (f₁' (πE u) - f₁ (πE u)) + (f (E u) - ρ.asAlgebraHom e (f u)) +
        (ρ.asAlgebraHom e (f u) - f u) := by rw [e2]; abel
    rw [this]
    exact P.add_mem (P.add_mem h1 h2) h3

/-- **An element of the enveloping algebra over `F_p` is the image of an element of `ℤ[G]`.** -/
theorem exists_elem_of_envAlg {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (ρ : Representation (ZMod p) G M) {a : Module.End (ZMod p) M}
    (ha : a ∈ envAlg ρ) : ∃ x : MonoidAlgebra ℤ G, ∀ m, (toIntRep ρ).asAlgebraHom x m = a m := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    exact ⟨MonoidAlgebra.of ℤ G g, fun m => by rw [Representation.asAlgebraHom_of]; rfl⟩
  | zero => exact ⟨0, fun m => by rw [map_zero]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, fun m => by rw [map_add, LinearMap.add_apply, hx, hy]; rfl⟩
  | smul c a _ ha =>
    obtain ⟨x, hx⟩ := ha
    refine ⟨(c.val : ℤ) • x, fun m => ?_⟩
    rw [map_smul, LinearMap.smul_apply, hx, LinearMap.smul_apply, natCast_zsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- **Injectivity depends only on the enveloping algebra**: if every `ρ(g)` lies in the
prime-field enveloping algebra of `ρ ∘ φ` (for a group homomorphism `φ : G' → G`), injectivity of
`N/P` over the algebra of `ρ` gives injectivity over the algebra of `ρ ∘ φ` (the same algebra). -/
theorem isAInjective_comp {G' : Type*} [Group G'] (φ : G' →* G) (ρ : Representation ℤ G W)
    (N P : AddSubgroup W) (hsp : ∀ g, ρ g ∈ envFp (ρ.comp φ))
    (hinj : IsAInjective ρ ρ N P) : IsAInjective (ρ.comp φ) (ρ.comp φ) N P := by
  classical
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  set R' := Representation.asAlgebraHom (k := ℤ) (ρ.comp φ : Representation ℤ G' W) with hR'
  set S := σ.asAlgebraHom with hS
  have hcongr : ∀ x y, R' x = R' y → S x = S y := fun x y h =>
    sub_eq_zero.1 (by
      rw [← map_sub]
      exact asAlg_rel (ρ.comp φ) σ hrel _ (by rw [map_sub, h, sub_self]))
  have hrng' : ∀ a ∈ envFp (ρ.comp φ), ∃ x : MonoidAlgebra ℤ G', R' x = a := by
    intro a h
    induction h using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨g', rfl⟩ := ha
      exact ⟨MonoidAlgebra.of ℤ G' g', Representation.asAlgebraHom_of _ g'⟩
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
    | neg a _ ha =>
      obtain ⟨x, hx⟩ := ha
      exact ⟨-x, by rw [map_neg, hx]⟩
  have hrng : ∀ g, ∃ x : MonoidAlgebra ℤ G', R' x = ρ g := fun g => hrng' _ (hsp g)
  choose xg hxg using hrng
  have hRof : ∀ g', R' (MonoidAlgebra.of ℤ G' g') = ρ (φ g') := fun g' =>
    Representation.asAlgebraHom_of _ g'
  -- the action of `G` on `U` through the common algebra
  let τ : Representation ℤ G U :=
    { toFun := fun g => S (xg g)
      map_one' := by
        rw [← map_one S]
        exact hcongr _ _ (by rw [hxg, map_one, map_one])
      map_mul' := fun g h => by
        rw [← map_mul S]
        exact hcongr _ _ (by rw [hxg, map_mul, map_mul, hxg, hxg]) }
  have hτ : ∀ g, τ g = S (xg g) := fun _ => rfl
  have hτφ : ∀ g', τ (φ g') = σ g' := by
    intro g'
    rw [hτ, ← Representation.asAlgebraHom_of σ g']
    exact hcongr _ _ (by rw [hxg, hRof])
  have hrelτ : ∀ c : G →₀ ℤ, (c.sum fun g k => k • ρ g) = 0 →
      (c.sum fun g k => k • τ g) = 0 := by
    intro c hc
    have hR'sum : R' (c.sum fun g k => k • xg g) = c.sum fun g k => k • ρ g := by
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun g _ => by rw [map_zsmul, hxg]
    have h0 : S (c.sum fun g k => k • xg g) = 0 :=
      asAlg_rel (ρ.comp φ) σ hrel _ (hR'sum.trans hc)
    rw [map_finsuppSum] at h0
    simpa only [map_zsmul, ← hτ] using h0
  obtain ⟨f', hf'N, hf'eq, hf'ag⟩ := hinj U τ hrelτ U₀
    (fun g u hu => by rw [hτ]; exact asAlg_apply_mem σ hU₀ (xg g) hu) f hfN
    (fun g u hu => by
      have := asAlg_equivariant σ (ρ.comp φ) f hfeq (xg g) hu
      rwa [hxg, ← hτ] at this)
  refine ⟨f', hf'N, fun g' u => ?_, hf'ag⟩
  have := hf'eq (φ g') u
  rwa [hτφ] at this

end Blocks

end GroupIso.W20CogenSU
