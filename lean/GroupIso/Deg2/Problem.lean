import GroupIso.Prelim.QTMT
import GroupIso.Deg2.Alg.Main
import GroupIso.Deg2.IntersectDefs
import GroupIso.W4DMisc.InterMain
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The degree-2 quotient tensor module transporter

`transport:problem-and-main-results` (`def:QTMT-deg2`, `thm:deg2`) and `transport:matrix-group-coset-intersection` (`transport:intersection`).

* `def_QTMT_deg2` (**`def:QTMT-deg2`**): instances are `QTMTInst`s over `F_p` of degree at most
  two, `QTMTInst.ValidFp 2`, with specification `QTMTInst.SpecFp`. The promise that the
  translations extend to an affine action is required in `Q = N/P` only (`transport:problem-and-main-results`):
  `QTMTInst.CocycleOK` asks for a lift that is a cocycle modulo `P`, which exists for every
  quotient-valued cocycle.
* `thm_deg2` (**`thm:deg2`**): the complete transporter in time `p^{O(d)} poly(ℓ, log p)`; the
  budget field of `QTMTInst` carries `p^d`. Reduced in `Deg2/Alg/` to named steps.
* `IntersectInst` (in `Deg2/IntersectDefs.lean`), `transport_intersection`
  (**`transport:intersection`**): `uG₁ ∩ vG₂` for matrix groups, over any presented finite field
  `F_q` (the case `F_q = F_p` is `FieldPres.prime p`), with budget `q^{2n}`; proved from
  `thm:deg2` (`GroupIso/W4DMisc/Inter*.lean`); `transport_intersection_core` is the reduction at
  the level of groups.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`def:QTMT-deg2`**: an instance of the degree-2 quotient tensor module
transporter is a `QTMTInst` presented over `F_p`, with a tensor module of degree at most two,
`H`-invariant subspaces `P ≤ N ≤ Z`, translations that extend to an affine action on `Q = N/P`,
and two points of `Q`. The task is `QTMTInst.SpecFp`: the complete transporter
`Trans_{H,α}(x, y)`, as emptiness or a witness and generators of the source stabilizer. -/
def def_QTMT_deg2 (I : QTMTInst) : Prop := I.ValidFp 2

/-- **`thm:deg2`** (proof of `thm:deg2`): the complete transporter of a
degree-2 quotient tensor module transporter instance over `F_p` can be computed in time
`p^{O(d)} poly(ℓ, log p)`.

Reduced (`Deg2/Alg/Main.lean`): algorithm `rewrite:common-algorithm` with two positions, run as a
fuelled machine with continuations; the recursion, the combination of coset answers and the
running time are proved, from the named steps `step_flag` (R1), `step_prepare` (R2),
`step_split` (R3) and `quadratic_terminal` (R4, `transport:quadratic-terminal`), and the cited
`sims71_succinctGens`. -/
theorem thm_deg2 : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ I, def_QTMT_deg2 I → I.SpecFp (alg I) :=
  Alg.thm_deg2_alg

/-- **`transport:intersection`** (proof of `transport:intersection`): for matrix groups
`G₁, G₂ ≤ GL(n, F_q)` given by generators and `u, v ∈ GL(n, F_q)`, the coset intersection
`uG₁ ∩ vG₂`, as emptiness or a witness `w` and generators of `G₁ ∩ G₂`, is computable in time
`q^{O(n)} poly(ℓ, log q)` (in particular `p^{O(d)} poly(ℓ, log p)` over `F_p`, `d = 2n`).

The clause about original encodings (`transport:intersection`) is not modelled: the
displayed matrix groups are themselves the input groups.

Proved (`W4DMisc.intersection_alg`, `GroupIso/W4DMisc/Inter*.lean`) from `thm:deg2`, following
`transport:intersection` over the underlying prime-field spaces: `H = G₁ × G₂` acts on the vectors of
`W ⊕ W` and on `Z = W₁ ⊗ W₂^*` by `X ↦ g₁ X g₂⁻¹`, `x = I`, `y = u⁻¹ v`, and the answer is read
back from the permutations (`N = Z` replaces `Hom_{F_q}(W₂, W₁)`, which changes nothing as
`P = 0`). -/
theorem transport_intersection : ∃ alg : IntersectInst → IntersectInst.Out,
    ComputableInPolyTime alg IntersectInst.enc IntersectInst.encOut ∧
      ∀ I : IntersectInst, I.Valid → I.Spec (alg I) :=
  W4DMisc.intersection_alg

/-- **`transport:intersection`**, the reduction to `thm:deg2` at the level of groups (`transport:intersection`). Let `H = G₁ × G₂` act on matrices by `(g₁, g₂) · X = g₁ X g₂⁻¹`. Then
`(g₁, g₂) · 1 = u⁻¹ v` exactly when `u g₁ = v g₂`; the solutions correspond bijectively to
`uG₁ ∩ vG₂` via `(g₁, g₂) ↦ u g₁`; and the stabilizer of `1` is the diagonal of `G₁ ∩ G₂`. -/
theorem transport_intersection_core {M : Type*} [Group M] (G₁ G₂ : Subgroup M) (u v : M) :
    (∀ g₁ g₂ : M, g₁ * 1 * g₂⁻¹ = u⁻¹ * v ↔ u * g₁ = v * g₂) ∧
    Set.BijOn (fun q : M × M => u * q.1)
      {q | q.1 ∈ G₁ ∧ q.2 ∈ G₂ ∧ q.1 * 1 * q.2⁻¹ = u⁻¹ * v}
      ({w | ∃ g₁ ∈ G₁, w = u * g₁} ∩ {w | ∃ g₂ ∈ G₂, w = v * g₂}) ∧
    {q : M × M | q.1 ∈ G₁ ∧ q.2 ∈ G₂ ∧ q.1 * 1 * q.2⁻¹ = 1} =
      (fun s => (s, s)) '' ((G₁ ⊓ G₂ : Subgroup M) : Set M) := by
  have key : ∀ g₁ g₂ : M, g₁ * 1 * g₂⁻¹ = u⁻¹ * v ↔ u * g₁ = v * g₂ := fun g₁ g₂ => by
    rw [mul_one, mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
  refine ⟨key, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨g₁, g₂⟩ ⟨h₁, h₂, h⟩
    exact ⟨⟨g₁, h₁, rfl⟩, ⟨g₂, h₂, (key g₁ g₂).1 h⟩⟩
  · rintro ⟨a₁, a₂⟩ ⟨-, -, ha⟩ ⟨b₁, b₂⟩ ⟨-, -, hb⟩ hab
    have h1 : a₁ = b₁ := mul_left_cancel hab
    subst h1
    simp only [mul_one] at ha hb
    simp only [Prod.mk.injEq, true_and]
    have : a₁ * a₂⁻¹ = a₁ * b₂⁻¹ := by rw [ha, hb]
    exact inv_injective (mul_left_cancel this)
  · rintro w ⟨⟨g₁, h₁, rfl⟩, ⟨g₂, h₂, hw⟩⟩
    exact ⟨(g₁, g₂), ⟨h₁, h₂, (key g₁ g₂).2 hw⟩, rfl⟩
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, mul_one, mul_inv_eq_one, Set.mem_image, SetLike.mem_coe,
      Subgroup.mem_inf, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, rfl⟩; exact ⟨a, ⟨ha, hb⟩, rfl, rfl⟩
    · rintro ⟨s, ⟨hs₁, hs₂⟩, rfl, rfl⟩; exact ⟨hs₁, hs₂, rfl⟩

end GroupIso.Deg2
