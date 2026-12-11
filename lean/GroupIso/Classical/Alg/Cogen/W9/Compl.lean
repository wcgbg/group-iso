import GroupIso.Classical.Basic

/-!
# Complements in sums of simple submodules

A helper for `W8Cogen.twoTarget_alg` (`family:representation-reduction`), namespace `GroupIso.W9Cogen`.

"The ambient degree-one module is semisimple, so `ker π` is a direct sum of the same simple
types" (`family:representation-reduction`). This file proves the abstract form used there, for a finite abelian
group `W` with a representation `σ` and a family `T` of invariant subgroups that are simple
relative to invariant subgroups (`Y ⊓ Z = ⊥` or `Y ≤ Z` for every invariant `Z`; the images of
equivariant maps from simple modules have this property).

* `exists_compl_of_simple`: every invariant subgroup `S` has an invariant complement `C`
  (`S ⊓ C = ⊥`) with every member of `T` inside `S ⊔ C`.
* `pr S C`: the projection of `S ⊔ C` onto `S` along `C` (`pr_mem`, `sub_pr_mem`, `pr_eq`); it is
  additive on `S ⊔ C` and equivariant (`pr_add`, `pr_rep`), so composing an equivariant map with
  image in `S ⊔ C` with it gives an equivariant map into `S` (`prMap`).
-/

namespace GroupIso.W9Cogen

open GroupIso.Classical

variable {G W : Type*} [Group G] [AddCommGroup W] (σ : Representation ℤ G W)

theorem isInv_sup {S C : AddSubgroup W} (hS : IsInv σ S) (hC : IsInv σ C) : IsInv σ (S ⊔ C) := by
  intro g w hw
  obtain ⟨s, hs, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 hw
  rw [map_add]
  exact AddSubgroup.add_mem_sup (hS g s hs) (hC g c hc)

/-- **Invariant complements in a sum of simple invariant subgroups.** If every member of `T` is
simple relative to invariant subgroups, then every invariant `S` has an invariant `C` with
`S ⊓ C = ⊥` and every member of `T` inside `S ⊔ C`. -/
theorem exists_compl_of_simple [Finite W] (T : Set (AddSubgroup W))
    (hTi : ∀ Y ∈ T, IsInv σ Y) (hT : ∀ Y ∈ T, ∀ Z, IsInv σ Z → Y ⊓ Z = ⊥ ∨ Y ≤ Z)
    (S : AddSubgroup W) (hS : IsInv σ S) :
    ∃ C : AddSubgroup W, IsInv σ C ∧ S ⊓ C = ⊥ ∧ ∀ Y ∈ T, Y ≤ S ⊔ C := by
  have : Finite (AddSubgroup W) :=
    Finite.of_injective (fun H : AddSubgroup W => (H : Set W)) SetLike.coe_injective
  set 𝒞 : Set (AddSubgroup W) := {C | IsInv σ C ∧ S ⊓ C = ⊥} with h𝒞
  have hne : 𝒞.Nonempty := ⟨⊥, fun g w hw => by
    rw [AddSubgroup.mem_bot] at hw ⊢; rw [hw, map_zero], inf_bot_eq _⟩
  obtain ⟨C, ⟨hCi, hSC⟩, hmax⟩ := (Set.toFinite 𝒞).exists_maximal hne
  refine ⟨C, hCi, hSC, fun Y hY => ?_⟩
  rcases hT Y hY (S ⊔ C) (isInv_sup σ hS hCi) with h | h
  · -- `Y` meets `S ⊔ C` trivially: then `C ⊔ Y` is a larger complement
    have hmem : C ⊔ Y ∈ 𝒞 := by
      refine ⟨isInv_sup σ hCi (hTi Y hY), ?_⟩
      rw [eq_bot_iff]
      intro w ⟨hwS, hwCY⟩
      obtain ⟨c, hc, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hwCY
      have hy0 : y = 0 := by
        have : y ∈ Y ⊓ (S ⊔ C) := ⟨hy, by
          have : y = (c + y) - c := by abel
          rw [this]
          exact AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_left hwS)
            (AddSubgroup.mem_sup_right hc)⟩
        rw [h, AddSubgroup.mem_bot] at this
        exact this
      subst hy0
      rw [add_zero] at hwS ⊢
      have : c ∈ S ⊓ C := ⟨hwS, hc⟩
      rwa [hSC] at this
    have hle : C ⊔ Y ≤ C := hmax hmem le_sup_left
    exact le_trans (le_trans le_sup_right hle) le_sup_right
  · exact h

variable (S C : AddSubgroup W)

open _root_.Classical in
/-- The projection of `S ⊔ C` onto `S` along `C` (`0` outside `S ⊔ C`). -/
noncomputable def pr (w : W) : W :=
  if h : w ∈ S ⊔ C then Classical.choose (AddSubgroup.mem_sup.1 h) else 0

variable {S C}

theorem pr_spec {w : W} (h : w ∈ S ⊔ C) : pr S C w ∈ S ∧ w - pr S C w ∈ C := by
  simp only [pr, h, ↓reduceDIte]
  obtain ⟨hs, c, hc, he⟩ := Classical.choose_spec (AddSubgroup.mem_sup.1 h)
  refine ⟨hs, ?_⟩
  have : w - Classical.choose (AddSubgroup.mem_sup.1 h) = c := by
    rw [sub_eq_iff_eq_add, add_comm]; exact he.symm
  rw [this]
  exact hc

theorem pr_mem {w : W} (h : w ∈ S ⊔ C) : pr S C w ∈ S := (pr_spec h).1

theorem sub_pr_mem {w : W} (h : w ∈ S ⊔ C) : w - pr S C w ∈ C := (pr_spec h).2

/-- The projection is determined by `pr w ∈ S` and `w - pr w ∈ C`. -/
theorem pr_eq (hSC : S ⊓ C = ⊥) {w s : W} (h : w ∈ S ⊔ C) (hs : s ∈ S) (hc : w - s ∈ C) :
    pr S C w = s := by
  have h1 : pr S C w - s ∈ S := AddSubgroup.sub_mem _ (pr_mem h) hs
  have h2 : pr S C w - s ∈ C := by
    have : pr S C w - s = (w - s) - (w - pr S C w) := by abel
    rw [this]
    exact AddSubgroup.sub_mem _ hc (sub_pr_mem h)
  have : pr S C w - s ∈ S ⊓ C := ⟨h1, h2⟩
  rw [hSC, AddSubgroup.mem_bot] at this
  exact sub_eq_zero.1 this

theorem pr_add (hSC : S ⊓ C = ⊥) {w w' : W} (h : w ∈ S ⊔ C) (h' : w' ∈ S ⊔ C) :
    pr S C (w + w') = pr S C w + pr S C w' := by
  refine pr_eq hSC (AddSubgroup.add_mem _ h h') (AddSubgroup.add_mem _ (pr_mem h) (pr_mem h')) ?_
  have : w + w' - (pr S C w + pr S C w') = (w - pr S C w) + (w' - pr S C w') := by abel
  rw [this]
  exact AddSubgroup.add_mem _ (sub_pr_mem h) (sub_pr_mem h')

theorem pr_zero (hSC : S ⊓ C = ⊥) : pr S C (0 : W) = 0 :=
  pr_eq hSC (AddSubgroup.zero_mem _) (AddSubgroup.zero_mem _)
    (by rw [sub_zero]; exact AddSubgroup.zero_mem _)

theorem pr_neg (hSC : S ⊓ C = ⊥) {w : W} (h : w ∈ S ⊔ C) : pr S C (-w) = -pr S C w := by
  refine pr_eq hSC (AddSubgroup.neg_mem _ h) (AddSubgroup.neg_mem _ (pr_mem h)) ?_
  have : -w - -pr S C w = -(w - pr S C w) := by abel
  rw [this]
  exact AddSubgroup.neg_mem _ (sub_pr_mem h)

theorem pr_self (hSC : S ⊓ C = ⊥) {s : W} (hs : s ∈ S) : pr S C s = s :=
  pr_eq hSC (AddSubgroup.mem_sup_left hs) hs (by rw [sub_self]; exact AddSubgroup.zero_mem _)

theorem pr_rep (hSC : S ⊓ C = ⊥) (hS : IsInv σ S) (hC : IsInv σ C) (g : G) {w : W}
    (h : w ∈ S ⊔ C) : pr S C (σ g w) = σ g (pr S C w) := by
  refine pr_eq hSC (isInv_sup σ hS hC g w h) (hS g _ (pr_mem h)) ?_
  rw [← map_sub]
  exact hC g _ (sub_pr_mem h)

/-- An additive map with image in `S ⊔ C`, followed by the projection onto `S`. -/
noncomputable def prMap {U : Type*} [AddCommGroup U] (hSC : S ⊓ C = ⊥) (X : U →+ W)
    (hX : ∀ x, X x ∈ S ⊔ C) : U →+ W where
  toFun x := pr S C (X x)
  map_zero' := by rw [map_zero]; exact pr_zero hSC
  map_add' x y := by rw [map_add]; exact pr_add hSC (hX x) (hX y)

theorem prMap_apply {U : Type*} [AddCommGroup U] (hSC : S ⊓ C = ⊥) (X : U →+ W)
    (hX : ∀ x, X x ∈ S ⊔ C) (x : U) : prMap hSC X hX x = pr S C (X x) := rfl

end GroupIso.W9Cogen
