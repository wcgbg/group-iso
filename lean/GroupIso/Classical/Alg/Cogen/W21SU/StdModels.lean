import GroupIso.Classical.Alg.Cogen.W21SU.Std
import GroupIso.Classical.Alg.Cogen.W21SU.AdjSlot
import GroupIso.Classical.Alg.Cogen.W21SU.SocleSlots

/-!
# The injective models of the standard module of a special unitary group

The standard-model form of `W20CogenSU.su_fqOut_injective_models` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace `GroupIso.W21CogenSU`, stated for the standard model `stdRep`
(`Std.lean`) of `V ⊗_{F_2} V`.

* `su_std_isAInjective`: `E/E^G` is injective over the prime-field enveloping algebra of `E`.
  The slot projections (`SlotIdem.lean`: the square slot `0`, the twisted slots `j ≢ 0 (mod f)`,
  the adjoint slot `f`) split the injectivity into the square slot (`sqG_isAInjective`, from
  `family_su_square`), the twisted block (`tw_isAInjective`: semisimple over `F_2`) and the adjoint
  slot (`adj_slot_isAInjective`, from `family_binary_adjoint` for `n` even and
  `Cited.guralnickTiep05_adjoint_absIrred` for `n` odd); `std_isAInjective_of_adj` assembles them.
* `su_std_socle`: every simple subquotient of `E` without type images embeds into `E/E^G`
  (`goodFac_std_su`, `SocleSlots.lean`: the Jordan–Hölder argument along a `K`-filtration of the
  slots whose factors are trivial, images of the natural module, or `K`-simple submodules of
  `E/E^G`).
* `su_std_models`: the conjunction of the two.

All proved; the cited inputs are those of `family_su_square`, `family_binary_adjoint`,
`Cited.steinberg_eqTwist_disjoint`, `Cited.steinberg_twistProduct_absIrred` and
`Cited.guralnickTiep05_adjoint_absIrred`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

/-- **The standard model of `V ⊗_{F_2} V` modulo its fixed vectors is injective, for `SU`**
(`family:combined-characteristic-two-action`, `family:binary-images`, for the same-factor squares and Hermitian adjoints
of one special unitary factor; `family:binary-images`, the twisted products and the relative twist
`f`; `family:general-linear-symplectic-unitary-tensor-squares`, `family:su-square`; `family:adjoint-modules`, `family:binary-adjoint`; `family:binary-images`, the separation of composition-disjoint blocks). Let `K` be a finite field of
characteristic two, `|K| = 2^e`, `SU(σ, H)` a stable special unitary group over `K`, and
`ρ : G → GL_n(K)` a homomorphism onto `SU(σ, H)`. On the standard model
`E = ⊕_{j < e} V ⊗_K V^{[j]}` of `V ⊗_{F_2} V` (`stdRep`), `E/E^G` is injective over the
prime-field enveloping algebra of `E`.

Proof: with `e = 2f`, the slot projections of `SlotIdem.lean` lie in `ℤ[G]`
(`exists_slotIdem_T`, `exists_slotIdem_Tw`, `exists_slotIdem_A`); the square slot is injective
(`sqG_isAInjective`), the twisted slots are semisimple (`tw_isAInjective`), and the adjoint slot
`V ⊗ V^{[f]} ≅ End_K(V)` is injective modulo its fixed vectors (`adj_slot_isAInjective`);
`std_isAInjective_of_adj` glues them. -/
theorem su_std_isAInjective {p : ℕ} [Fact p.Prime] (hp : p = 2) {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (e : ℕ)
    (he : Fintype.card K = p ^ e) {G : Type} [Group G] (ρ : G →* GL (Fin n) K)
    (hρ : ∀ g, ρ g ∈ suG σ H) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    IsAInjective (stdRep p ρ e) (stdRep p ρ e) ⊤ (fixedSub (stdRep p ρ e)) := by
  subst hp
  exact std_isAInjective_of_adj ρ hV hS hρ hρs he (adj_slot_isAInjective ρ hρ hV hS hρs he)

/-- **The non-type simple subquotients of the standard model embed into `E/E^G`, for `SU`**
(`family:combined-characteristic-two-action`, `family:binary-images`: "every simple subquotient [...] occurs in the
socle of an injective model"; `family:gl-square`, `family:general-linear-symplectic-unitary-tensor-squares`, the socles `Λ² V ⊂ T` and
`Γ/A ≅ V^{[1]}` of `family:su-square`; `family:adjoint-modules`, the simple socle of the adjoint chain,
`family:binary-adjoint`; `family:binary-images`, the twisted products and the relative twist `f`).
In the setting of `su_std_isAInjective`, every simple subquotient `X₁/X₀` of `E` that contains no
image of the trivial line and no image of the natural module (`StdNoType`) embeds equivariantly
into `E/E^G`.

Proof (`goodFac_std_su`, the paper's Jordan–Hölder argument). A simple subquotient lies over one
factor of any invariant filtration (`goodFac_trans`). Filter `E` slot by slot (`SocleChain.lean`)
and each slot over `K` (`SocleSlots.lean`): the square slot by `0 ⊂ A ⊂ Γ ⊂ T` (`A = Λ² V`
embeds, `T/Γ` embeds into `A` through `1 + τ`, and `Γ/A ≅ V^{[1]}` is an image of the natural
module through `v ↦ diag(v_a²)`, hence of type); a twisted slot is absolutely irreducible, a simple
submodule; the adjoint slot `End_K(V)` by `0 ⊂ M₀ ∩ K I ⊂ M₀ ⊂ End_K(V)` (trivial outer factors,
of type, and the absolutely irreducible `M₀/(M₀ ∩ K I)` with fixed denominator). A simple
`F_2`-subquotient lying over a `K`-simple factor embeds into it (`W20CogenSU.exists_ofSimple`) and
receives a nonzero map from it (`W20CogenSU.exists_toSimple`). -/
theorem su_std_socle {p : ℕ} [Fact p.Prime] (hp : p = 2) {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (e : ℕ)
    (he : Fintype.card K = p ^ e) {G : Type} [Group G] (ρ : G →* GL (Fin n) K)
    (hρ : ∀ g, ρ g ∈ suG σ H) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    ∀ X₁ X₀ : AddSubgroup (Fin e → Matrix (Fin n) (Fin n) K),
      IsSimpleAdd (stdRep p ρ e) X₁ X₀ → StdNoType ρ (stdRep p ρ e) X₁ X₀ →
        EmbedsAdd (stdRep p ρ e) X₁ X₀ (stdRep p ρ e) ⊤ (fixedSub (stdRep p ρ e)) := by
  subst hp
  exact goodFac_std_su ρ hρ hV hS hρs he

/-- **The standard model of `V ⊗_{F_2} V` modulo its fixed vectors is injective and contains the
non-type simple subquotients, for `SU`** (`family:combined-characteristic-two-action`, `family:binary-images`, for the
same-factor squares and Hermitian adjoints of one special unitary factor). Let `K` be a finite
field of characteristic `p = 2`, `|K| = p^e`, `SU(σ, H)` a stable special unitary group over `K`,
and `ρ : G → GL_n(K)` a homomorphism onto `SU(σ, H)`. On the standard model
`E = ⊕_{j < e} V ⊗_K V^{[j]}` of `V ⊗_{F_2} V` (`stdRep`):

1. `E/E^G` is injective over the prime-field enveloping algebra of `E` (`IsAInjective`);
2. every simple subquotient `X₁/X₀` of `E` that contains no image of the trivial line and no image
   of the natural module (`StdNoType`) embeds equivariantly into `E/E^G`.

Proof: (1) is `su_std_isAInjective`; (2) is `su_std_socle`. -/
theorem su_std_models {p : ℕ} [Fact p.Prime] (hp : p = 2) {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (e : ℕ)
    (he : Fintype.card K = p ^ e) {G : Type} [Group G] (ρ : G →* GL (Fin n) K)
    (hρ : ∀ g, ρ g ∈ suG σ H) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    IsAInjective (stdRep p ρ e) (stdRep p ρ e) ⊤ (fixedSub (stdRep p ρ e)) ∧
      ∀ X₁ X₀ : AddSubgroup (Fin e → Matrix (Fin n) (Fin n) K),
        IsSimpleAdd (stdRep p ρ e) X₁ X₀ → StdNoType ρ (stdRep p ρ e) X₁ X₀ →
          EmbedsAdd (stdRep p ρ e) X₁ X₀ (stdRep p ρ e) ⊤ (fixedSub (stdRep p ρ e)) :=
  ⟨su_std_isAInjective hp σ H hV hS e he ρ hρ hρs, su_std_socle hp σ H hV hS e he ρ hρ hρs⟩

end GroupIso.W21CogenSU
