import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.Map
import GroupIso.MatrixGroup.Nonalt.Defs

/-!
# Simple sections and group-order bounds for the degree-2 recursion

`transport:structural-guarantees-recursive-data` (`transport:hereditary`, `transport:joint-core`), with their proofs in
Appendix D, `transport:charge-conversion-dimension-it-removes` and `transport:r4-joint-classical-subgroup`.

* `IsSection S B`: `S` is a quotient of a subgroup of `B`, given by a surjection `B₀ ↠ S`. By the
  first isomorphism theorem these are exactly the groups `B₀/K₀` with `K₀ ⊴ B₀ ≤ B`.
* `SimpleSectionBound B T`: every nonalternating nonabelian simple section of `B` has order at
  most `T` (the condition of `transport:hereditary` and of alternating-dominance).
* `transport_hereditary` (**`transport:hereditary`**, persistence part): the bound passes to
  sections, in particular to subgroups and quotients.
* `transport_joint_core_index` and `transport_joint_core_card` (**`transport:joint-core`**,
  mathematical core): `[J : D × 1] ≤ [A : D] |B|` for `D × 1 ≤ J ≤ A × B`, and the bound
  `|B| ≤ s! · |kernel|` for the auxiliary image.

Internal steps (not formalized as statements, see `conventions.md`):

* the fact that the joint image `B` constructed by R2 satisfies `SimpleSectionBound B T_cl`
  (from `thm:alternating-dominant-actions`), `D × 1 ≤ J` (from `lem:joint-separation`) and
  `[A : D] ≤ p^{O(d)}` (from `lem:multiplicity-bound`), all used in the proof of `thm:deg2`;
* the computation of generators of `D × 1`, its preimage and the coset list of `J/D`.
-/

namespace GroupIso.Deg2

universe u v w

/-- `S` is a section of `B`: there is a subgroup `B₀ ≤ B` and a surjection `B₀ ↠ S`. -/
def IsSection (S : Type v) (B : Type u) [Group S] [Group B] : Prop :=
  ∃ (B₀ : Subgroup B) (f : B₀ →* S), Function.Surjective f

-- `IsNonalternating` (not isomorphic to any alternating group) moved unchanged to
-- `GroupIso.MatrixGroup.Nonalt.Defs`.

/-- Every nonalternating nonabelian simple section of `B` has order at most `T`
(`transport:hereditary`, `evaluation:controlled-catalogue`). -/
def SimpleSectionBound (B : Type u) [Group B] (T : ℕ) : Prop :=
  ∀ (S : Type u) [Group S], IsSection S B → IsSimpleGroup S → ¬IsMulCommutative S →
    IsNonalternating S → Nat.card S ≤ T

theorem IsSection.refl (B : Type u) [Group B] : IsSection B B :=
  ⟨⊤, (Subgroup.topEquiv (G := B)).toMonoidHom, (Subgroup.topEquiv (G := B)).surjective⟩

/-- A section of a section is a section. -/
theorem IsSection.trans {S : Type w} {B' : Type v} {B : Type u} [Group S] [Group B'] [Group B]
    (h₁ : IsSection S B') (h₂ : IsSection B' B) : IsSection S B := by
  obtain ⟨B₀', f', hf'⟩ := h₁
  obtain ⟨B₁, φ, hφ⟩ := h₂
  let C : Subgroup B₁ := B₀'.comap φ
  let e := C.equivMapOfInjective B₁.subtype B₁.subtype_injective
  exact ⟨C.map B₁.subtype, (f'.comp (φ.subgroupComap B₀')).comp e.symm.toMonoidHom,
    hf'.comp ((φ.subgroupComap_surjective B₀' hφ).comp e.symm.surjective)⟩

/-- A subgroup is a section. -/
theorem isSection_subgroup {B : Type u} [Group B] (B₀ : Subgroup B) : IsSection B₀ B :=
  ⟨B₀, MonoidHom.id _, Function.surjective_id⟩

/-- A quotient is a section. -/
theorem isSection_of_surjective {B : Type u} {B' : Type v} [Group B] [Group B'] (f : B →* B')
    (hf : Function.Surjective f) : IsSection B' B :=
  ⟨⊤, f.comp (Subgroup.topEquiv (G := B)).toMonoidHom,
    hf.comp (Subgroup.topEquiv (G := B)).surjective⟩

/-- **`transport:hereditary`** (proof of `transport:hereditary`), persistence. If every
nonalternating nonabelian simple section of `B` has order at most `T`, the same holds for every
section of `B`: after restricting `H` to a subgroup and passing to invariant subquotients, the new
joint image is a quotient of a subgroup of `B`, so it has no new simple sections. -/
theorem transport_hereditary {B B' : Type u} [Group B] [Group B'] {T : ℕ}
    (hB : SimpleSectionBound B T) (h : IsSection B' B) : SimpleSectionBound B' T :=
  fun S _ hS => hB S (hS.trans h)

theorem SimpleSectionBound.subgroup {B : Type u} [Group B] {T : ℕ} (hB : SimpleSectionBound B T)
    (B₀ : Subgroup B) : SimpleSectionBound B₀ T :=
  transport_hereditary hB (isSection_subgroup B₀)

theorem SimpleSectionBound.of_surjective {B B' : Type u} [Group B] [Group B'] {T : ℕ}
    (hB : SimpleSectionBound B T) (f : B →* B') (hf : Function.Surjective f) :
    SimpleSectionBound B' T :=
  transport_hereditary hB (isSection_of_surjective f hf)

section JointCore

variable {A B : Type*} [Group A] [Group B]

/-- **`transport:joint-core`** (proof of `transport:joint-core`), index bound. For
`J ≤ A × B` and `D ≤ A`, `[J : (D × 1) ∩ J] ≤ [A : D] · |B|`. When `D × 1 ≤ J` (as the lemma
shows), the left side is `[J : D × 1]`. Neither that inclusion nor normality of `D` is needed for
the inequality. -/
theorem transport_joint_core_index [Finite A] [Finite B] (J : Subgroup (A × B)) (D : Subgroup A) : ((D.prod ⊥).subgroupOf J).index ≤ D.index * Nat.card B := by
  classical
  let X := (D.prod ⊥).subgroupOf J
  let F : J ⧸ X → (A ⧸ D) × B := Quotient.lift
    (fun j : J => ((QuotientGroup.mk (j : A × B).1 : A ⧸ D), (j : A × B).2)) (by
      intro a b hab
      have h := QuotientGroup.leftRel_apply.1 hab
      simp only [X, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
        Subgroup.mem_prod, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv,
        Subgroup.mem_bot] at h
      refine Prod.ext ?_ ?_
      · exact QuotientGroup.eq.2 h.1
      · simpa [inv_mul_eq_one] using h.2)
  have hF : Function.Injective F := by
    intro a b hab
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    simp only [F, Prod.ext_iff] at hab
    obtain ⟨h1, h2⟩ := hab
    apply QuotientGroup.eq.2
    simp only [X, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      Subgroup.mem_prod, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv,
      Subgroup.mem_bot]
    exact ⟨QuotientGroup.eq.1 h1, by simp [show (a : A × B).2 = (b : A × B).2 from h2]⟩
  have := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod] at this
  exact this

/-- **`transport:joint-core`**, order bound for the auxiliary image (`transport:joint-core`): if
`B` permutes a set `X` of `s` selected summands and the kernel of this permutation action embeds
in a group `P` (the product of the summand-stabilizer images and the scalar image), then
`|B| ≤ s! · |P|`. -/
theorem transport_joint_core_card {X P : Type*} [Fintype X] [DecidableEq X] [Group P] [Finite P]
    [MulAction B X] [Finite B] (ψ : (MulAction.toPermHom B X).ker →* P)
    (hψ : Function.Injective ψ) :
    Nat.card B ≤ (Fintype.card X).factorial * Nat.card P := by
  let φ := MulAction.toPermHom B X
  have h1 : Nat.card φ.ker ≤ Nat.card P := Nat.card_le_card_of_injective ψ hψ
  have h2 : Nat.card φ.range ≤ (Fintype.card X).factorial := by
    rw [← Fintype.card_perm, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_le_card_group _
  rw [← φ.ker.card_mul_index, Subgroup.index_ker, mul_comm]
  exact Nat.mul_le_mul h2 h1

end JointCore

end GroupIso.Deg2
