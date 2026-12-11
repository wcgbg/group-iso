import GroupIso.Cited.Algorithmic.Sims71
import GroupIso.Prelim.QTMT

/-!
# Straight-line programs for the outputs of transporter algorithms

`prelim:group-encoding` (the output convention of the algorithmic instances): "All subgroup
generators, witnesses, and kernel elements are returned in the original group encoding, with
straight-line programs in `𝒮` as defined below", with the definition of straight-line programs at
`prelim:permutation-model`.

The transporter algorithms of the formalization return their answers as `TransOut`: a witness
and stabilizer generators listed as permutations of the original group `H = ⟨𝒮⟩ ≤ Sym(m)`. Each
listed element lies in `H`, so constructive membership (`Cited.sims71_membership`, `prelim:permutation-model`, the convention of [KantorLuks90, §3] that all procedures "are constructive – i.e.,
computed via straight-line programs") produces a straight-line program in `𝒮` for it, in
polynomial time. This file adds these programs to any polynomial-time algorithm whose listed
outputs lie in the input group.

* `elemsOf out`: the listed elements of a transporter answer (witness first).
* `TransSLPSpec m gens out slps`: `slps` lists one straight-line program in `gens` for each
  listed element of `out`, in order.
* `slp_of_mem`: for a polynomial-time `alg` whose listed outputs lie in the group
  `grpOf x`, there is a polynomial-time `slp` with `TransSLPSpec`.
* `with_slp`: the same, packaged as a single algorithm returning the answer with its programs.
* `mem_of_transOutSpec`, `mem_of_specOver`: a correct transporter answer, in particular a correct
  answer of a quotient tensor module transporter instance, lists elements of `H`.
-/

namespace GroupIso.F2SLP

open Turing.MultiTapeTM ComputableInPolyTime

/-- The listed elements of a transporter answer: nothing for `none`, the witness followed by the
stabilizer generators for `some (w, gs)`. -/
def elemsOf : TransOut → List (List ℕ)
  | none => []
  | some (w, gs) => w :: gs

/-- **Straight-line programs for a transporter answer** (`prelim:group-encoding`, `prelim:permutation-model`): one
program in the generators `gens` for each listed element of `out`, in order; the program computes
that element (`PermSLP`). -/
def TransSLPSpec (m : ℕ) (gens : List (List ℕ)) (out : TransOut) (slps : List SLP) : Prop :=
  List.Forall₂ (fun l P => PermSLP m gens P [l]) (elemsOf out) slps

theorem elemsOf_polyTime : ComputableInPolyTime elemsOf QTMTInst.encOut encPermLs := by
  have h : elemsOf = fun out => Option.elim out [] fun p => p.1 :: p.2 := by
    funext out; rcases out with _ | ⟨w, gs⟩ <;> rfl
  rw [h]
  polytime

/-- **Straight-line programs for the listed outputs** (`prelim:group-encoding`). Let `alg` be a
polynomial-time algorithm returning transporter answers, and `grpOf x` a permutation group
computed from the input, such that on valid inputs the group is valid and every listed element of
`alg x` is a permutation in the group. Then a straight-line program in the generators of
`grpOf x` for every listed element is computable in polynomial time. -/
theorem slp_of_mem {X : Type} {encX : X ↪ List Bool} {alg : X → TransOut}
    (halg : ComputableInPolyTime alg encX QTMTInst.encOut) {grpOf : X → PermGrp}
    (hgrp : ComputableInPolyTime grpOf encX PermGrp.enc) {Valid : X → Prop}
    (hmem : ∀ x, Valid x → (grpOf x).Valid ∧
      ∀ l ∈ elemsOf (alg x), ∃ σ, PermRep (grpOf x).m l σ ∧ σ ∈ (grpOf x).G) :
    ∃ slp : X → List SLP, ComputableInPolyTime slp encX (encList SLP.enc) ∧
      ∀ x, Valid x → TransSLPSpec (grpOf x).m (grpOf x).gens (alg x) (slp x) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  let body : X → List ℕ → SLP := fun x l => (memb (grpOf x, l)).getD ⟨[], []⟩
  have hbody : ComputableInPolyTime (fun p : X × List ℕ => body p.1 p.2)
      (encPair encX encPermL) SLP.enc := by
    have hm : ComputableInPolyTime (fun p : X × List ℕ => memb (grpOf p.1, p.2))
        (encPair encX encPermL) (encOption SLP.enc) :=
      hmembPT.comp (g := fun p : X × List ℕ => (grpOf p.1, p.2))
        ((hgrp.comp (fst _ _)).prod (snd _ _))
    have hc : ComputableInPolyTime (fun _ : X × List ℕ => (⟨[], []⟩ : SLP))
        (encPair encX encPermL) SLP.enc := const _
    exact optionGetDWithInput hm hc
  refine ⟨fun x => (elemsOf (alg x)).map (body x),
    mapWithInput (elemsOf_polyTime.comp halg) hbody, fun x hx => ?_⟩
  obtain ⟨hv, hl⟩ := hmem x hx
  unfold TransSLPSpec
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun l hlm => ?_
  obtain ⟨σ, hσ, hσG⟩ := hl l hlm
  have h := hmemb (grpOf x) l hv ⟨σ, hσ⟩
  rcases hm : memb (grpOf x, l) with _ | P
  · rw [hm] at h
    exact absurd ((decPerm_eq hσ).symm ▸ hσG) h
  · rw [hm] at h
    simpa only [body, hm, Option.getD_some, PermGrp.MembSpec] using h

/-- **Transporter answers with straight-line programs** (`prelim:group-encoding`): under the
hypotheses of `slp_of_mem`, the algorithm `x ↦ (alg x, programs)` is polynomial-time; its first
component is `alg x`, and its second lists a straight-line program in the generators of
`grpOf x` for each listed element of `alg x`. -/
theorem with_slp {X : Type} {encX : X ↪ List Bool} {alg : X → TransOut}
    (halg : ComputableInPolyTime alg encX QTMTInst.encOut) {grpOf : X → PermGrp}
    (hgrp : ComputableInPolyTime grpOf encX PermGrp.enc) {Valid : X → Prop}
    (hmem : ∀ x, Valid x → (grpOf x).Valid ∧
      ∀ l ∈ elemsOf (alg x), ∃ σ, PermRep (grpOf x).m l σ ∧ σ ∈ (grpOf x).G) :
    ∃ alg' : X → TransOut × List SLP,
      ComputableInPolyTime alg' encX (encPair QTMTInst.encOut (encList SLP.enc)) ∧
        ∀ x, Valid x → (alg' x).1 = alg x ∧
          TransSLPSpec (grpOf x).m (grpOf x).gens (alg x) (alg' x).2 := by
  obtain ⟨slp, hpt, hspec⟩ := slp_of_mem halg hgrp hmem
  exact ⟨fun x => (alg x, slp x), halg.prod hpt, fun x hx => ⟨rfl, hspec x hx⟩⟩

theorem forall₂_exists_of_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => absurd h (List.not_mem_nil)
  | _, _, .cons hab hrest, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_exists_of_mem_left hrest h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- The listed elements of a correct transporter answer lie in the group. -/
theorem mem_of_transOutSpec {m : ℕ} {H : Subgroup (Equiv.Perm (Fin m))}
    {T : Set (Equiv.Perm (Fin m))} {out : TransOut} (h : TransOutSpec H T out) :
    ∀ l ∈ elemsOf out, ∃ σ, PermRep m l σ ∧ σ ∈ H := by
  rcases out with _ | ⟨w, gs⟩
  · intro l hl; simp [elemsOf] at hl
  · obtain ⟨w', hw, hwH, -, gs', hgs, hgsH, -⟩ := h
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨w', hw, hwH⟩
    · obtain ⟨g, hg, hlg⟩ := forall₂_exists_of_mem_left hgs hl
      exact ⟨g, hlg, hgsH g hg⟩

/-- **The listed elements of a correct quotient tensor module transporter answer lie in `H`**:
for a valid instance, `H = ⟨gens⟩` is a valid permutation group and every listed element of a
correct answer is a permutation in `H`. -/
theorem mem_of_specOver {K : Type*} [CommRing K] {dec : FElt → K} {I : QTMTInst} {k : ℕ}
    (hV : I.ValidOver dec k) {out : TransOut} (hS : I.SpecOver dec out) :
    (⟨I.m, I.gens⟩ : PermGrp).Valid ∧
      ∀ l ∈ elemsOf out, ∃ σ, PermRep (⟨I.m, I.gens⟩ : PermGrp).m l σ ∧
        σ ∈ (⟨I.m, I.gens⟩ : PermGrp).G := by
  obtain ⟨ρ, hρ⟩ := hV.rep
  obtain ⟨ch, hch⟩ := hV.cocycle ρ hρ
  exact ⟨hV.perms, mem_of_transOutSpec (hS ρ hρ ch hch)⟩

end GroupIso.F2SLP
