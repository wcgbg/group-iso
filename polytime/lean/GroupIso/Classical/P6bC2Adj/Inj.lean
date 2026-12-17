import GroupIso.Classical.OddCharBase
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Algebra.Module.ZMod

/-!
# Injectivity from a perfect pairing with a right ideal

A helper for `chainInjectives_of_jointChainAlgebra` (`family:binary-adjoint`,
with the argument of `family:chain-injectives`).

The paper identifies the injective modules of an enveloping algebra `A` as the duals
`D(eA) = Hom_{F_p}(eA, F_p)` of right ideals `eA` (equation `family:dual-right-evaluation`), through a field-trace pairing `eA × N/P → F_p`. Here this is
`isAInjective_of_pairing`: if a set `E ⊆ Span_{F_p} ρ(D)` of operators, closed under addition and
under right multiplication by `ρ(D)`, pairs with `N/P` through `(a, q) ↦ λ(a q)` nondegenerately
on both sides, then `N/P` is injective over the enveloping algebra (`IsAInjective`). The proof is
the dual-of-a-projective argument: a map from `U₀ ≤ U` to `N/P` gives a functional on `U₀`,
extended to `U`, and every `u ∈ U` then gives the functional `a ↦ ℓ(a u)` on `E`, which the
perfect pairing turns back into an element of `N/P`.
-/

namespace GroupIso.Classical.P6bC2Adj

open GroupIso.Classical

variable {D W : Type*} [Group D] [AddCommGroup W]

/-- An element of the prime-field enveloping algebra is an integer combination of the `ρ(g)`. -/
theorem exists_finsupp_of_mem_envFp {ρ : Representation ℤ D W} {a : Module.End ℤ W}
    (ha : a ∈ envFp ρ) : ∃ c : D →₀ ℤ, a = c.sum fun g k => k • ρ g := by
  obtain ⟨c, rfl⟩ := AddSubgroup.mem_closure_range_iff.1 ha
  exact ⟨c, rfl⟩

/-- The prime-field enveloping algebra is closed under composition. -/
theorem mul_mem_envFp {ρ : Representation ℤ D W} {a b : Module.End ℤ W} (ha : a ∈ envFp ρ)
    (hb : b ∈ envFp ρ) : a * b ∈ envFp ρ := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hb using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      rw [← map_mul]
      exact AddSubgroup.subset_closure ⟨_, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

/-- `1 = ρ(1)` lies in the prime-field enveloping algebra. -/
theorem one_mem_envFp (ρ : Representation ℤ D W) : (1 : Module.End ℤ W) ∈ envFp ρ :=
  AddSubgroup.subset_closure ⟨1, map_one ρ⟩

/-- An invariant subgroup is invariant under the prime-field enveloping algebra. -/
theorem envFp_mem_of_isInv {ρ : Representation ℤ D W} {N : AddSubgroup W} (hN : IsInv ρ N)
    {a : Module.End ℤ W} (ha : a ∈ envFp ρ) {x : W} (hx : x ∈ N) : a x ∈ N := by
  induction ha using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨g, rfl⟩ := hy; exact hN g x hx
  | zero => exact zero_mem _
  | add y z _ _ hy hz => rw [LinearMap.add_apply]; exact add_mem hy hz
  | neg y _ hy => rw [LinearMap.neg_apply]; exact neg_mem hy

section Pairing

/-- The linear-algebra core of `isAInjective_of_pairing`: a pairing `b : W → E^*` that kills `P`,
is injective on `N/P`, and is nondegenerate on `E` against `N`, maps `N` onto `E^*` (finite
dimension), with an additive section with values in `N`. The `F_p`-structures are auxiliary. -/
theorem exists_section_of_pairing_aux {p : ℕ} [Fact p.Prime] {W E : Type*} [AddCommGroup W]
    [Module (ZMod p) W] [AddCommGroup E] [Module (ZMod p) E] [Finite W]
    (N P : AddSubgroup W) (b : W →+ E →+ ZMod p)
    (hP : ∀ x ∈ P, ∀ a, b x a = 0) (h1 : ∀ q ∈ N, (∀ a, b q a = 0) → q ∈ P)
    (h3 : ∀ a, (∀ q ∈ N, b q a = 0) → a = 0) :
    ∃ s : (E →+ ZMod p) →+ W, ∀ φ, s φ ∈ N ∧ ∀ a, b (s φ) a = φ a := by
  let N' : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p N
  let B : W →ₗ[ZMod p] E →ₗ[ZMod p] ZMod p := AddMonoidHom.toZModLinearMap p
    { toFun := fun q => AddMonoidHom.toZModLinearMap p (b q)
      map_zero' := by ext a; simp
      map_add' := fun q q' => by ext a; simp }
  have hB : ∀ q a, B q a = b q a := fun _ _ => rfl
  let P' : Submodule (ZMod p) N' := (AddSubgroup.toZModSubmodule p P).comap N'.subtype
  let B' : N' →ₗ[ZMod p] E →ₗ[ZMod p] ZMod p := B ∘ₗ N'.subtype
  have hPker : P' ≤ LinearMap.ker B' := fun q hq => by
    rw [LinearMap.mem_ker]
    exact LinearMap.ext fun a => hP _ hq a
  let Bb := P'.liftQ B' hPker
  have hBb : ∀ q : N', Bb (P'.mkQ q) = B q := fun _ => rfl
  have hinj : Function.Injective Bb := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨q, rfl⟩ := P'.mkQ_surjective x
    rw [LinearMap.mem_ker, hBb] at hx
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h1 q q.2 fun a => by rw [← hB, hx]; rfl
  have hinj' : Function.Injective Bb.flip := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    rw [Submodule.mem_bot]
    exact h3 a fun q hq => by
      have := LinearMap.congr_fun ha (P'.mkQ ⟨q, hq⟩)
      rwa [LinearMap.flip_apply, hBb, hB] at this
  have : Module.Finite (ZMod p) N' := Module.Finite.of_finite
  have hbij : Function.Bijective Bb :=
    (LinearMap.IsPerfPair.of_injective hinj hinj').bijective_left
  let e := LinearEquiv.ofBijective Bb hbij
  obtain ⟨sec, hsec⟩ := (P'.mkQ).exists_rightInverse_of_surjective P'.range_mkQ
  let s : (E →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] W := N'.subtype ∘ₗ sec ∘ₗ e.symm.toLinearMap
  refine ⟨s.toAddMonoidHom.comp (AddMonoidHom.toZModLinearMapEquiv p).toAddMonoidHom,
    fun φ => ⟨(sec (e.symm _)).2, fun a => ?_⟩⟩
  set φ' : E →ₗ[ZMod p] ZMod p := AddMonoidHom.toZModLinearMapEquiv p φ
  have hφ : φ' a = φ a := rfl
  show b (s φ') a = φ a
  have : B (N'.subtype (sec (e.symm φ'))) = Bb (P'.mkQ (sec (e.symm φ'))) := rfl
  rw [← hφ, ← hB, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, this,
    ← LinearMap.comp_apply P'.mkQ sec, hsec, LinearMap.id_apply]
  exact LinearMap.congr_fun (e.apply_symm_apply φ') a

/-- `exists_section_of_pairing_aux` for additive groups of exponent `p`. -/
theorem exists_section_of_pairing {p : ℕ} [Fact p.Prime] {W E : Type*} [AddCommGroup W]
    [AddCommGroup E] [Finite W] (hW : ∀ w : W, p • w = 0) (hE : ∀ a : E, p • a = 0)
    (N P : AddSubgroup W) (b : W →+ E →+ ZMod p)
    (hP : ∀ x ∈ P, ∀ a, b x a = 0) (h1 : ∀ q ∈ N, (∀ a, b q a = 0) → q ∈ P)
    (h3 : ∀ a, (∀ q ∈ N, b q a = 0) → a = 0) :
    ∃ s : (E →+ ZMod p) →+ W, ∀ φ, s φ ∈ N ∧ ∀ a, b (s φ) a = φ a :=
  @exists_section_of_pairing_aux p _ W E _ (AddCommGroup.zmodModule hW) _
    (AddCommGroup.zmodModule hE) _ N P b hP h1 h3

/-- Extension of a functional from a subgroup; the `F_p`-structure is auxiliary. -/
theorem exists_extend_aux {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    [Module (ZMod p) U] (U₀ : AddSubgroup U) (g : U₀ →+ ZMod p) :
    ∃ ell : U →+ ZMod p, ∀ u : U₀, ell u = g u := by
  let U₀' : Submodule (ZMod p) U := AddSubgroup.toZModSubmodule p U₀
  let g' : U₀' →+ ZMod p :=
    { toFun := fun u => g ⟨u.1, u.2⟩
      map_zero' := map_zero g
      map_add' := fun u v => map_add g ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ }
  obtain ⟨ell, hell⟩ := LinearMap.exists_extend (AddMonoidHom.toZModLinearMap p g')
  exact ⟨ell.toAddMonoidHom, fun u => LinearMap.congr_fun hell ⟨u.1, u.2⟩⟩

/-- Extension of a functional from a subgroup, for an additive group of exponent `p`. -/
theorem exists_extend_add {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    (hU : ∀ u : U, p • u = 0) (U₀ : AddSubgroup U) (g : U₀ →+ ZMod p) :
    ∃ ell : U →+ ZMod p, ∀ u : U₀, ell u = g u :=
  @exists_extend_aux p _ U _ (AddCommGroup.zmodModule hU) U₀ g

variable {U : Type*} [AddCommGroup U]

omit [Group D] in
private theorem finsupp_sum_apply {V : Type*} [AddCommGroup V] (τ : D → Module.End ℤ V)
    (c : D →₀ ℤ) (v : V) : (c.sum fun g k => k • τ g) v = c.sum fun g k => k • τ g v := by
  rw [Finsupp.sum, LinearMap.sum_apply]
  rfl

omit [Group D] in
private theorem sum_sub {V : Type*} [AddCommGroup V] (τ : D → Module.End ℤ V) (c c' : D →₀ ℤ) :
    ((c - c').sum fun g k => k • τ g) = (c.sum fun g k => k • τ g) - c'.sum fun g k => k • τ g :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

omit [Group D] in
private theorem sum_add {V : Type*} [AddCommGroup V] (τ : D → Module.End ℤ V) (c c' : D →₀ ℤ) :
    ((c + c').sum fun g k => k • τ g) = (c.sum fun g k => k • τ g) + c'.sum fun g k => k • τ g :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => add_smul _ _ _

private theorem sum_mapDomain_mul {V : Type*} [AddCommGroup V] (τ : Representation ℤ D V)
    (c : D →₀ ℤ) (g : D) :
    ((c.mapDomain (· * g)).sum fun h k => k • τ h) = (c.sum fun h k => k • τ h) * τ g := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => add_smul _ _ _,
    Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, smul_mul_assoc]

/-- **Injectivity from a perfect pairing** (the dual-right-ideal argument of `family:cogenerators`, `family:chain-injectives`). Let `ρ` be an action on a finite `F_p`-space `W`, `P ≤ N` invariant subgroups, and `E` a
set of elements of the prime-field enveloping algebra, closed under addition and under right
multiplication by `ρ(D)` (a right ideal, such as `e·Span_{F_p} ρ(D)` for an idempotent `e`). If an
`F_p`-functional `λ` gives a pairing `(a, q) ↦ λ(a q)` between `E` and `N/P` that is well defined
(`λ` kills `P` and `E P`) and nondegenerate on both sides, then `N/P` is injective over the
enveloping algebra. Proved. -/
theorem isAInjective_of_pairing {p : ℕ} [hp : Fact p.Prime] [Finite W]
    (ρ : Representation ℤ D W) (hW : ∀ w : W, p • w = 0)
    (N P : AddSubgroup W) (hN : IsInv ρ N)
    (E : AddSubgroup (Module.End ℤ W)) (hE : E ≤ envFp ρ) (hEr : ∀ a ∈ E, ∀ g, a * ρ g ∈ E)
    (lam : W →+ ZMod p) (hlP : ∀ x ∈ P, lam x = 0) (hlaP : ∀ a ∈ E, ∀ x ∈ P, lam (a x) = 0)
    (h1 : ∀ q ∈ N, (∀ a ∈ E, lam (a q) = 0) → q ∈ P)
    (h3 : ∀ a ∈ E, (∀ q ∈ N, lam (a q) = 0) → a = 0) :
    IsAInjective ρ ρ N P := by
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  classical
  -- `U` is an `F_p`-space: the relation `p · ρ(1) = 0` holds on it
  have hU : ∀ u : U, p • u = 0 := by
    have hρp : ((Finsupp.single (1 : D) (p : ℤ)).sum fun g k => k • ρ g) = 0 := by
      rw [Finsupp.sum_single_index (by simp), map_one]
      ext w
      simp [hW]
    have := hrel _ hρp
    rw [Finsupp.sum_single_index (by simp), map_one] at this
    intro u
    have h := LinearMap.congr_fun this u
    simpa using h
  -- the action of `E` on `U`, through any integer combination representing an element
  have hrep : ∀ a : E, ∃ c : D →₀ ℤ, (a : Module.End ℤ W) = c.sum fun g k => k • ρ g :=
    fun a => exists_finsupp_of_mem_envFp (hE a.2)
  choose cE hcE using hrep
  let Sf : (D →₀ ℤ) → Module.End ℤ U := fun c => c.sum fun g k => k • σ g
  let sE : E → Module.End ℤ U := fun a => Sf (cE a)
  have hsE : ∀ (a : E) (c : D →₀ ℤ), (a : Module.End ℤ W) = (c.sum fun g k => k • ρ g) →
      sE a = Sf c := by
    intro a c hc
    have h0 : ((cE a - c).sum fun g k => k • ρ g) = 0 := by
      rw [sum_sub, ← hcE a, ← hc, sub_self]
    have := hrel _ h0
    rw [sum_sub, sub_eq_zero] at this
    exact this
  have hsE_add : ∀ a b : E, sE (a + b) = sE a + sE b := by
    intro a b
    rw [hsE (a + b) (cE a + cE b) (by rw [sum_add, ← hcE, ← hcE]; rfl)]
    exact sum_add _ _ _
  have hsE_mul : ∀ (a : E) (g : D), sE ⟨a * ρ g, hEr a a.2 g⟩ = sE a * σ g := by
    intro a g
    rw [hsE ⟨a * ρ g, hEr a a.2 g⟩ ((cE a).mapDomain (· * g))
      (by rw [sum_mapDomain_mul, ← hcE])]
    exact sum_mapDomain_mul σ _ g
  have hsE_U₀ : ∀ (a : E), ∀ u ∈ U₀, sE a u ∈ U₀ := by
    intro a u hu
    show (Sf (cE a)) u ∈ U₀
    rw [finsupp_sum_apply, Finsupp.sum]
    exact sum_mem fun g _ => AddSubgroup.zsmul_mem _ (hU₀ g u hu) _
  have hsE_f : ∀ (a : E), ∀ u ∈ U₀, f (sE a u) - (a : Module.End ℤ W) (f u) ∈ P := by
    intro a u hu
    show f ((Sf (cE a)) u) - (a : Module.End ℤ W) (f u) ∈ P
    rw [hcE a, finsupp_sum_apply, finsupp_sum_apply, map_finsuppSum, Finsupp.sum, Finsupp.sum,
      ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [map_zsmul, ← zsmul_sub]
    exact AddSubgroup.zsmul_mem _ (hfeq g u hu) _
  have hE' : ∀ a : E, p • a = 0 := fun a => by
    refine Subtype.ext (LinearMap.ext fun w => ?_)
    simp [hW]
  -- the pairing `W → E^*`
  let b : W →+ E →+ ZMod p :=
    { toFun := fun q =>
        { toFun := fun a => lam ((a : Module.End ℤ W) q)
          map_zero' := by simp
          map_add' := fun a b => by simp }
      map_zero' := by ext a; simp
      map_add' := fun q q' => by ext a; simp }
  have hb : ∀ (q : W) (a : E), b q a = lam ((a : Module.End ℤ W) q) := fun _ _ => rfl
  obtain ⟨s, hs⟩ := exists_section_of_pairing hW hE' N P b
    (fun x hx a => by rw [hb]; exact hlaP a a.2 x hx)
    (fun q hq h0 => h1 q hq fun a ha => by rw [← hb q ⟨a, ha⟩]; exact h0 _)
    (fun a ha => Subtype.ext (h3 a a.2 fun q hq => by rw [← hb]; exact ha q hq))
  -- the functional on `U`
  obtain ⟨ell, hell⟩ := exists_extend_add hU U₀ (lam.comp (f.comp U₀.subtype))
  have hellU₀ : ∀ u ∈ U₀, ell u = lam (f u) := fun u hu => hell ⟨u, hu⟩
  have h0 : sE 0 = 0 := by
    have := hsE_add 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  -- `u ↦ (a ↦ ℓ(a u))`
  let ψ : U →+ (E →+ ZMod p) :=
    { toFun := fun u =>
        { toFun := fun a => ell (sE a u)
          map_zero' := by simp [h0]
          map_add' := fun a b => by rw [hsE_add, LinearMap.add_apply, map_add] }
      map_zero' := by ext a; simp
      map_add' := fun u v => by ext a; simp }
  have hψ : ∀ u a, ψ u a = ell (sE a u) := fun _ _ => rfl
  let F' : U →+ W := s.comp ψ
  have hFN : ∀ u, F' u ∈ N := fun u => (hs (ψ u)).1
  have hFpair : ∀ u, ∀ (a : E), lam ((a : Module.End ℤ W) (F' u)) = ell (sE a u) := by
    intro u a
    rw [← hψ, ← (hs (ψ u)).2 a, hb]
    rfl
  refine ⟨F', hFN, fun g u => ?_, fun u hu => ?_⟩
  · -- equivariance modulo `P`
    show F' (σ g u) - ρ g (F' u) ∈ P
    refine h1 _ (sub_mem (hFN _) (hN g _ (hFN u))) fun a ha => ?_
    rw [map_sub, map_sub, hFpair (σ g u) ⟨a, ha⟩]
    have e2 : a (ρ g (F' u)) = (a * ρ g) (F' u) := rfl
    have e3 := hsE_mul ⟨a, ha⟩ g
    simp only at e3
    rw [e2, hFpair u ⟨a * ρ g, hEr a ha g⟩, e3, mul_apply_eq_comp, sub_self]
  · -- agreement on `U₀` modulo `P`
    show F' u - f u ∈ P
    refine h1 _ (sub_mem (hFN _) (hfN u hu)) fun a ha => ?_
    rw [map_sub, map_sub, hFpair u ⟨a, ha⟩, hellU₀ _ (hsE_U₀ ⟨a, ha⟩ u hu), ← map_sub]
    exact hlP _ (hsE_f ⟨a, ha⟩ u hu)

end Pairing

end GroupIso.Classical.P6bC2Adj
