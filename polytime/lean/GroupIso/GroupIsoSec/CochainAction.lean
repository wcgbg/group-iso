import GroupIso.GroupIsoSec.CohomTransport.Restrict.Cochain

/-!
# The action of compatible pairs on cochains (`group:problem-and-main-results`)

The unnumbered claim of `group:problem-and-main-results`: "The action on cohomology is induced by
`(g f)(q_1, …, q_j) = α_g f(β_g⁻¹ q_1, …, β_g⁻¹ q_j)`. Compatibility makes this action commute
with the cochain differential." It is used for `j ∈ {1, 2}`; it holds in every degree.

The commutation is `CohomAlg2.cobdry_equivariant` (all degrees, for the inhomogeneous coboundary
`cobdry` of `group:cohomology-problem`) and, for the instances of `group:cohomology-problem`,
`CohomAlg2.delta_act` (`GroupIsoSec/CohomTransport/Restrict/Cochain.lean`). This module restates it
in the paper's form, for a compatible pair `(α, β)` with `β` an automorphism and
`α(L_q v) = L_{β q}(α v)`, together with its consequences: the action maps cocycles to cocycles
and coboundaries to coboundaries in every degree, so it induces an action on `H^j`. In degree one
this is also `act1_mem` (`GroupIsoSec/Cohomology.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.GroupIsoSec

open GroupIso.GroupIsoSec.CohomAlg2

variable {G V : Type*} [Group G] [AddCommGroup V]

/-- The action `(T f)(q_1, …, q_j) = α f(β⁻¹ q_1, …, β⁻¹ q_j)` of a pair `(α, β)` on
`j`-cochains (`group:problem-and-main-results`). -/
def cochAct (α : V →+ V) (β : G ≃* G) {j : ℕ} (f : (Fin j → G) → V) : (Fin j → G) → V :=
  fun q => α (f fun t => β.symm (q t))

/-- **The action of compatible pairs commutes with the cochain differential** (`group:problem-and-main-results`), in every degree `j`: for `α(L_q v) = L_{β q}(α v)`, `δ(T f) = T(δ f)`. -/
theorem cochAct_cobdry (L : G → V →+ V) (α : V →+ V) (β : G ≃* G)
    (hαβ : ∀ q v, α (L q v) = L (β q) (α v)) {j : ℕ} (f : (Fin j → G) → V) :
    cobdry L (cochAct α β f) = cochAct α β (cobdry L f) :=
  cobdry_equivariant L α β.symm.toMonoidHom (fun q v => by
    rw [MulEquiv.coe_toMonoidHom, hαβ, MulEquiv.apply_symm_apply]) f

/-- **Compatible pairs act on `H^j`** (`group:problem-and-main-results`): in every degree the action maps
cocycles to cocycles and coboundaries to coboundaries. -/
theorem cochAct_cocycle_coboundary (L : G → V →+ V) (α : V →+ V) (β : G ≃* G)
    (hαβ : ∀ q v, α (L q v) = L (β q) (α v)) {j : ℕ} :
    (∀ f : (Fin j → G) → V, cobdry L f = 0 → cobdry L (cochAct α β f) = 0) ∧
    (∀ u : (Fin j → G) → V, cochAct α β (cobdry L u) = cobdry L (cochAct α β u)) := by
  refine ⟨fun f hf => ?_, fun u => (cochAct_cobdry L α β hαβ u).symm⟩
  rw [cochAct_cobdry L α β hαβ, hf]
  funext q
  simp [cochAct]

end GroupIso.GroupIsoSec
