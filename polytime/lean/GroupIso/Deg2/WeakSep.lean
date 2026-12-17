import GroupIso.Deg2.Basic
import GroupIso.Deg2.Classical

/-!
# Hereditary conditions on simple sections, and the weaker separation hypothesis

`transport:structural-guarantees-recursive-data` (`transport:hereditary`) and `evaluation:weaker-exclusion`.

The recursion of `rewrite:common-algorithm` (`Deg2/Alg/`) carries a condition on the joint image
`B` of the selected auxiliary modules through every call (`Alg.Pre.hered`), and uses it only at
the local step, through `lem:joint-separation`: no simple section of `B` is isomorphic to a
selected classical simple group `C_i/Z(C_i)`. Under alternating-dominance this holds because the
selected groups are nonalternating of order above `T_cl` (`evaluation:weaker-exclusion`). The remark
`evaluation:weaker-exclusion` asks only for the separation itself.

Both conditions are conditions on all simple sections of `B`, so they are hereditary in the sense
of `transport:hereditary`: they pass to sections, to extensions and to direct products. This file
states them in that common form.

* `SecGood P B`: every simple section of `B` has property `P`. `SimpleSectionBound B T` is
  `SecGood (SSBClause T) B` (`secGood_ssbClause_iff`, by definition).
* `NotSelClassical p T S`: `S` is not isomorphic to `F.group/Z(F.group)` for a valid classical
  factor `F` over a field of characteristic `p` in the stable range whose simple central quotient
  is nonalternating of order above `T`. These are the groups that step R2 selects
  (`Alg.Prepared`, `transport:structural-guarantees-recursive-data`, `rewrite:step-evaluate`).
* `HeredGood weak p T S`: the property of simple sections carried by a call of the recursion:
  `SSBClause T S` (alternating-dominance), or, when the run is of the weaker kind
  (`weak = true`), `NotSelClassical p T S`.
* Closure lemmas: `SecGood.of_section`, `of_surjective`, `subgroup`, `of_le`, `of_ker_le`,
  `extension`, `prod`, `mono`, `of_subsingleton`.
* `SecGood.quasisimple_sep`: `lem:joint-separation` for one quasisimple factor, from the
  condition that the simple central quotient is not a simple section of `β(Γ)`.
-/

namespace GroupIso.Deg2

universe u

/-- Every simple section of `B` has the property `P` (a property of groups in the universe of
`B`). -/
def SecGood (P : (S : Type u) → [Group S] → Prop) (B : Type u) [Group B] : Prop :=
  ∀ (S : Type u) [Group S], IsSection S B → IsSimpleGroup S → P S

/-- The clause of alternating-dominance for a simple group: if it is nonabelian and
nonalternating, its order is at most `T` (`transport:hereditary`). -/
def SSBClause (T : ℕ) (S : Type u) [Group S] : Prop :=
  ¬IsMulCommutative S → IsNonalternating S → Nat.card S ≤ T

theorem secGood_ssbClause_iff {B : Type u} [Group B] {T : ℕ} :
    SecGood (SSBClause T) B ↔ SimpleSectionBound B T := Iff.rfl

/-- **Not a selected classical simple group** (`evaluation:weaker-exclusion` with `transport:structural-guarantees-recursive-data`): `S` is not
isomorphic to the simple central quotient `F.group/Z(F.group)` of a valid classical factor `F`
over a field of characteristic `p` in the stable range, with nonalternating central quotient of
order above `T`. -/
def NotSelClassical (p T : ℕ) (S : Type) [Group S] : Prop :=
  ∀ F : ClassicalFactor, F.Valid → F.field.p = p → F.Stable →
    IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) →
      T < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group) →
        IsEmpty (S ≃* (↥F.group ⧸ Subgroup.center ↥F.group))

/-- **The property of simple sections carried by a call** (`transport:hereditary`,
and `evaluation:weaker-exclusion`): alternating-dominance (`SSBClause T`), or, in a
run of the weaker kind, not a selected classical simple group. -/
def HeredGood (weak : Bool) (p T : ℕ) (S : Type) [Group S] : Prop :=
  SSBClause T S ∨ (weak = true ∧ NotSelClassical p T S)

/-- **The weaker separation hypothesis on simple sections** (`evaluation:weaker-exclusion`): alternating-
dominance or not a selected classical simple group. Since the selected simple groups are
nonabelian, nonalternating and of order above `T`, this says exactly that `S` is not one of
them. -/
def WeakGood (p T : ℕ) (S : Type) [Group S] : Prop :=
  SSBClause T S ∨ NotSelClassical p T S

theorem heredGood_false_iff {p T : ℕ} {S : Type} [Group S] :
    HeredGood false p T S ↔ SSBClause T S := by
  simp [HeredGood]

theorem heredGood_true_iff {p T : ℕ} {S : Type} [Group S] :
    HeredGood true p T S ↔ WeakGood p T S := by
  simp [HeredGood, WeakGood]

namespace SecGood

variable {P Q : (S : Type u) → [Group S] → Prop}

/-- The condition passes to sections. -/
theorem of_section {B B' : Type u} [Group B] [Group B'] (h : SecGood P B) (hs : IsSection B' B) :
    SecGood P B' :=
  fun S _ hS => h S (hS.trans hs)

theorem subgroup {B : Type u} [Group B] (h : SecGood P B) (B₀ : Subgroup B) : SecGood P B₀ :=
  h.of_section (isSection_subgroup B₀)

theorem of_surjective {B B' : Type u} [Group B] [Group B'] (h : SecGood P B) (f : B →* B')
    (hf : Function.Surjective f) : SecGood P B' :=
  h.of_section (isSection_of_surjective f hf)

theorem mono {B : Type u} [Group B] (h : SecGood P B)
    (hPQ : ∀ (S : Type u) [Group S], IsSimpleGroup S → P S → Q S) : SecGood Q B :=
  fun S _ hS hs => hPQ S hs (h S hS hs)

/-- A trivial group has no simple sections. -/
theorem of_subsingleton {B : Type u} [Group B] [Subsingleton B] : SecGood P B := by
  intro S _ hS hsimp
  obtain ⟨B₀, f, hf⟩ := hS
  have : Subsingleton S := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    rw [Subsingleton.elim x y]⟩
  exact absurd hsimp.toNontrivial (not_nontrivial_iff_subsingleton.2 this)

/-- Simple sections of a subgroup of a subgroup. -/
theorem of_le {C : Type u} [Group C] {K K' : Subgroup C} (h : SecGood P K) (hle : K' ≤ K) :
    SecGood P K' :=
  (h.subgroup (K'.subgroupOf K)).of_surjective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hle).surjective

/-- Homomorphisms with nested kernels: the second image is a quotient of the first. -/
theorem of_ker_le {G A B : Type u} [Group G] [Group A] [Group B] (α : G →* A) (β : G →* B)
    (hk : α.ker ≤ β.ker) (h : SecGood P α.range) : SecGood P β.range := by
  let φ : α.range →* β.range := (QuotientGroup.quotientKerEquivRange β).toMonoidHom.comp
    ((QuotientGroup.map α.ker β.ker (MonoidHom.id G) hk).comp
      (QuotientGroup.quotientKerEquivRange α).symm.toMonoidHom)
  refine h.of_surjective φ fun y => ?_
  obtain ⟨_, x, rfl⟩ := y
  refine ⟨⟨α x, x, rfl⟩, ?_⟩
  have e1 : (QuotientGroup.quotientKerEquivRange α).symm ⟨α x, x, rfl⟩ = (x : G ⧸ α.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e1]
  rfl

/-- **Simple sections of an extension** (`thm:alternating-dominant-actions`): if `B ⊴ A`, every simple section
of `A` is a simple section of `B` or of `A/B`. -/
theorem extension {A : Type u} [Group A] (B : Subgroup A) [B.Normal] (hB : SecGood P B)
    (hQ : SecGood P (A ⧸ B)) : SecGood P A := by
  intro S _ hsec hs
  obtain ⟨J, π, hπ⟩ := hsec
  have hM : ((B.subgroupOf J).map π).Normal := (Subgroup.Normal.subgroupOf ‹_› J).map π hπ
  rcases hs.eq_bot_or_eq_top_of_normal ((B.subgroupOf J).map π) with hbot | htop
  · let φ : J →* A ⧸ B := (QuotientGroup.mk' B).comp J.subtype
    have hker : φ.ker ≤ π.ker := by
      intro x hx
      have hxB : (x : A) ∈ B := by
        simpa [φ, QuotientGroup.eq_one_iff] using hx
      have : π x ∈ (B.subgroupOf J).map π := ⟨x, hxB, rfl⟩
      rw [hbot] at this
      exact this
    let g : φ.range →* S :=
      (QuotientGroup.lift φ.ker π hker).comp
        (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, rfl⟩ := hπ y
      refine ⟨(QuotientGroup.quotientKerEquivRange φ) (QuotientGroup.mk x), ?_⟩
      simp [g]
    exact hQ S ⟨φ.range, g, hg⟩ hs
  · let J₁ : Subgroup B := J.subgroupOf B
    let ι : J₁ →* J :=
      { toFun := fun x => ⟨(x : B), x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hg : Function.Surjective (π.comp ι) := by
      intro y
      have : y ∈ (B.subgroupOf J).map π := by rw [htop]; trivial
      obtain ⟨x, hxB, rfl⟩ := this
      exact ⟨⟨⟨x, hxB⟩, x.2⟩, rfl⟩
    exact hB S ⟨J₁, π.comp ι, hg⟩ hs

/-- **Simple sections of a direct product** (`thm:alternating-dominant-actions`). -/
theorem prod {A B : Type u} [Group A] [Group B] (hA : SecGood P A) (hB : SecGood P B) :
    SecGood P (A × B) := by
  let f : A × B →* A := MonoidHom.fst A B
  have hf : Function.Surjective f := fun a => ⟨(a, 1), rfl⟩
  have hker : SecGood P f.ker := by
    let g : B →* f.ker :=
      { toFun := fun b => ⟨(1, b), rfl⟩
        map_one' := rfl
        map_mul' := fun _ _ => by ext <;> simp }
    refine hB.of_surjective g ?_
    rintro ⟨⟨a, b⟩, hab⟩
    have : a = 1 := hab
    subst this
    exact ⟨b, rfl⟩
  have hq : SecGood P ((A × B) ⧸ f.ker) :=
    hA.of_surjective (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.surjective
  exact extension f.ker hker hq

end SecGood

/-- Alternating-dominance gives the property carried by every call. -/
theorem SimpleSectionBound.heredGood {B : Type} [Group B] {T : ℕ} (h : SimpleSectionBound B T)
    (weak : Bool) (p : ℕ) : SecGood (HeredGood weak p T) B :=
  SecGood.mono (P := SSBClause T) h fun _ _ _ hS => Or.inl hS

/-- The property carried by a call of the weaker kind is the weaker separation hypothesis. -/
theorem SecGood.heredGood_true {B : Type} [Group B] {p T : ℕ} (h : SecGood (WeakGood p T) B) :
    SecGood (HeredGood true p T) B :=
  h.mono fun _ _ _ hS => heredGood_true_iff.2 hS

theorem SecGood.heredGood_mono {B : Type} [Group B] {weak : Bool} {p T T' : ℕ}
    (h : SecGood (HeredGood weak p T) B) (hT : T ≤ T') : SecGood (HeredGood weak p T') B := by
  refine h.mono fun S _ _ hS => ?_
  rcases hS with hS | ⟨hw, hS⟩
  · exact Or.inl fun hc hn => (hS hc hn).trans hT
  · exact Or.inr ⟨hw, fun F hF hp hst hna hT' => hS F hF hp hst hna (lt_of_le_of_lt hT hT')⟩

end GroupIso.Deg2
