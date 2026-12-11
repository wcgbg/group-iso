import GroupIso.GroupIsoSec.Layer.TablePolyTime
import GroupIso.Repr.IsoCoset
import GroupIso.Cited.Algorithmic.Sims71

/-!
# Succinct isomorphism cosets

`group:main` ("Succinct generators on this domain keep transport inputs of polynomial
size") and `struct:permutation-operations` (vi) (`prelim:permutation-model`): an isomorphism coset
`Iso(G, H) = ψ Aut(G)` is reduced to a witness and at most `⌊log₂ |Aut(G)|⌋ ≤ n²` generators of
`Aut(G)`, with `n = |G|`. Then every coset passed between the layers of `group:main` has encoded
length polynomial in `n`, whatever the lifting step produced.

## Main definitions

* `isMapL n l`: `l` lists a map into `Fin n` (length `n`, entries below `n`).
* `shrinkCos succ n out`: keep the witness, and the generators selected by a succinct-generator
  routine `succ` (`Cited.sims71_succinctGens`), at most `n²` of them; drop malformed lists.

## Main results

* `shrinkCos_spec`: shrinking preserves `IsoCosetSpec`.
* `shrinkCos_size`: the result has encoded length at most `15 (n + 1)⁴`.
* `shrinkCos_polyTime`: shrinking runs in polynomial time when `succ` does.
-/

namespace GroupIso.Layer

open CayleyTable Turing.MultiTapeTM

/-- `l` lists a map into `Fin n`: length `n`, entries below `n`. -/
def isMapL (n : ℕ) (l : List ℕ) : Bool := l.length == n && l.all fun x => decide (x < n)

/-- The well-formed lists among the generators with the first `n²` selected indices. -/
def selGens (n : ℕ) (sel : List ℕ) (gens : List (List ℕ)) : List (List ℕ) :=
  ((sel.take (n * n)).map fun i => gens.getD i []).filter (isMapL n)

/-- Keep the witness and a succinct subset of at most `n²` generators; drop malformed lists. -/
def shrinkCos (succ : PermGrp → List ℕ) (n : ℕ) (out : IsoCosetOut) : IsoCosetOut :=
  out.elim none fun p => if isMapL n p.1 then some (p.1, selGens n (succ ⟨n, p.2⟩) p.2) else none

/-! ### Size -/

theorem length_encL_of_isMapL {n : ℕ} {l : List ℕ} (h : isMapL n l = true) :
    (encL l).length ≤ n * (2 * n + 1) := by
  simp only [isMapL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  refine (length_encList_le encUnary l (b := n) fun a ha => ?_).trans (by rw [h.1])
  simp only [encUnary_apply, List.length_replicate]
  exact (h.2 a ha).le

theorem shrinkCos_size (succ : PermGrp → List ℕ) (n : ℕ) (out : IsoCosetOut) :
    (encIsoCosetOut (shrinkCos succ n out)).length ≤ 15 * (n + 1) ^ 4 := by
  cases out with
  | none => simp [shrinkCos]
  | some p =>
    simp only [shrinkCos, Option.elim_some]
    split
    · next hw =>
      set gs := selGens n (succ ⟨n, p.2⟩) p.2
      have hlen : gs.length ≤ n * n :=
        (List.length_filter_le _ _).trans (by simp)
      have hgs : (encList encL gs).length ≤ gs.length * (2 * (n * (2 * n + 1)) + 1) :=
        length_encList_le encL gs fun g hg => length_encL_of_isMapL (List.mem_filter.1 hg).2
      have hw := length_encL_of_isMapL hw
      simp only [encOption_some, List.length_cons, length_encPair]
      have h1 : gs.length * (2 * (n * (2 * n + 1)) + 1) ≤ n * n * (2 * (n * (2 * n + 1)) + 1) :=
        Nat.mul_le_mul_right _ hlen
      change 2 * (encL p.1).length + 1 + (encList encL gs).length + 1 ≤ 15 * (n + 1) ^ 4
      nlinarith
    · simp

/-! ### Correctness -/

theorem isMapL_of_represents {n m : ℕ} {l : List ℕ} {f : Fin n → Fin m} (h : Represents l f)
    (hnm : m ≤ n) : isMapL n l = true := by
  simp only [isMapL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h.2 ⟨i, h.1 ▸ hi⟩
  rw [List.getD_eq_getElem _ _ hi] at this
  rw [this]
  exact lt_of_lt_of_le (f _).2 hnm

theorem log_card_le (n : ℕ) (K : Subgroup (Equiv.Perm (Fin n))) :
    Nat.log 2 (Nat.card K) ≤ n * n := by
  have h1 : Nat.card K ≤ Nat.card (Equiv.Perm (Fin n)) := Subgroup.card_le_card_group K
  have h2 : Nat.card (Equiv.Perm (Fin n)) ≤ 2 ^ (n * n) := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin, pow_mul]
    refine (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left ?_ n)
    exact (Nat.lt_two_pow_self).le
  calc Nat.log 2 (Nat.card K) ≤ Nat.log 2 (2 ^ (n * n)) := Nat.log_mono_right (h1.trans h2)
    _ = n * n := Nat.log_pow (by norm_num) _

/-- **Shrinking preserves the coset.** The succinct generators of `Aut(G)`, viewed in
`Sym(G)`, generate the same group, and `MulAut G → Sym(G)` is injective. -/
theorem shrinkCos_spec {succ : PermGrp → List ℕ}
    (hsucc : ∀ I : PermGrp, I.Valid → I.SuccinctSpec (succ I))
    {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S) {out : IsoCosetOut}
    (h : IsoCosetSpec hT hS out) : IsoCosetSpec hT hS (shrinkCos succ T.length out) := by
  let _ := hT.group
  let _ := hS.group
  cases out with
  | none => exact h
  | some p =>
    obtain ⟨w, gens⟩ := p
    obtain ⟨⟨ψ, hψ⟩, auts, hgens, hclos⟩ := h
    have hnm : S.length = T.length := by
      have := Fintype.card_congr ψ.toEquiv
      rw [show Fintype.card (TableGroup T) = T.length from Fintype.card_fin _,
        show Fintype.card (TableGroup S) = S.length from Fintype.card_fin _] at this
      exact this.symm
    have hw : isMapL T.length w = true := isMapL_of_represents hψ hnm.le
    simp only [shrinkCos, Option.elim_some, hw, ite_true, selGens]
    -- the instance of the succinct-generator routine
    set I : PermGrp := ⟨T.length, gens⟩
    let toP : TableAut hT →* Equiv.Perm (Fin T.length) := MulAut.toPerm (TableGroup T)
    have htoP : Function.Injective toP := fun a b hab => MulEquiv.ext fun x =>
      congrArg (fun σ : Equiv.Perm (Fin T.length) => σ x) hab
    have hrep : ∀ (l : List ℕ) (σ : TableAut hT), Represents (n := T.length) (m := T.length) l σ →
        PermRep T.length l (toP σ) := fun l σ h => h
    have hlen := List.Forall₂.length_eq hgens
    have hget : ∀ (i : ℕ) (h₁ : i < gens.length) (h₂ : i < auts.length),
        Represents (n := T.length) (m := T.length) gens[i] auts[i] := by
      intro i h₁ h₂
      have := (List.forall₂_iff_get.1 hgens).2 i h₁ h₂
      simpa using this
    have hvalid : I.Valid := by
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      exact ⟨_, hrep _ _ (hget i hi (hlen ▸ hi))⟩
    obtain ⟨hidx, hcard, hgen⟩ := hsucc I hvalid
    have htake : (succ I).take (T.length * T.length) = succ I :=
      List.take_of_length_le (hcard.trans (log_card_le _ _))
    -- the selected lists and automorphisms
    set sel := (succ I).map fun i => gens.getD i []
    have hsel : ∀ l ∈ sel, ∃ σ ∈ auts, Represents (n := T.length) (m := T.length) l σ := by
      intro l hl
      rw [List.mem_map] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      have hi' := hidx i hi
      refine ⟨auts[i]'(hlen ▸ hi'), List.getElem_mem _, ?_⟩
      rw [List.getD_eq_getElem _ _ hi']
      exact hget i hi' (hlen ▸ hi')
    have hfilt : sel.filter (isMapL T.length) = sel :=
      List.filter_eq_self.2 fun l hl => by
        obtain ⟨σ, -, hσ⟩ := hsel l hl
        exact isMapL_of_represents hσ le_rfl
    rw [htake, hfilt]
    refine ⟨⟨ψ, hψ⟩, ?_⟩
    choose f hfmem hf using hsel
    let auts' : List (TableAut hT) := sel.attach.map fun l => f l.1 l.2
    refine ⟨auts', ?_, ?_⟩
    · rw [List.forall₂_map_right_iff]
      have : sel = sel.attach.map Subtype.val := by simp
      conv => lhs; rw [this]
      rw [List.forall₂_map_left_iff]
      exact List.forall₂_same.2 fun l _ => hf l.1 l.2
    · -- generation, through the injective `toP`
      apply Subgroup.map_injective htoP
      rw [MonoidHom.map_closure]
      have e1 : toP '' {σ | σ ∈ auts'} =
          {g | ∃ i ∈ succ I, decPerm I.m (I.gens.getD i []) = g} := by
        ext g
        simp only [Set.mem_image, Set.mem_ofPred_eq, auts', List.mem_map, List.mem_attach,
          true_and, Subtype.exists]
        constructor
        · rintro ⟨σ, ⟨l, hl, rfl⟩, rfl⟩
          have hl' := hl
          rw [List.mem_map] at hl'
          obtain ⟨i, hi, hli⟩ := hl'
          refine ⟨i, hi, ?_⟩
          show decPerm T.length (gens.getD i []) = _
          rw [hli]
          exact decPerm_eq (hrep _ _ (hf l hl))
        · rintro ⟨i, hi, rfl⟩
          have hl : gens.getD i [] ∈ sel := List.mem_map.2 ⟨i, hi, rfl⟩
          refine ⟨f _ hl, ⟨_, hl, rfl⟩, ?_⟩
          exact (decPerm_eq (hrep _ _ (hf _ hl))).symm
      have e2 : toP '' {σ | σ ∈ auts} = {g | ∃ l ∈ gens, PermRep T.length l g} := by
        ext g
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨σ, hσ, rfl⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
          exact ⟨gens[i]'(hlen ▸ hi), List.getElem_mem _, hrep _ _ (hget _ (hlen ▸ hi) hi)⟩
        · rintro ⟨l, hl, hg⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
          refine ⟨auts[i]'(hlen ▸ hi), List.getElem_mem _, ?_⟩
          exact (hrep _ _ (hget _ hi (hlen ▸ hi))).unique hg
      rw [e1, hgen, PermGrp.G, genGroup, ← e2, ← MonoidHom.map_closure, hclos]

/-! ### Polynomial time -/

theorem isMapL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => isMapL x.1 x.2)
    (encPair encUnary encL) encBool := by
  unfold isMapL; polytime

@[fun_prop] theorem isMapL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {l : γ → List ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hl : ComputableInPolyTime l enc encL) :
    ComputableInPolyTime (fun x => isMapL (n x) (l x)) enc encBool :=
  isMapL_polyTime.comp (g := fun x => (n x, l x)) (hn.prod hl)

theorem permGrp_mk_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ) => (⟨x.1, x.2⟩ : PermGrp)) (encPair encUnary encPermLs)
    PermGrp.enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem shrinkCos_polyTime {succ : PermGrp → List ℕ}
    (hsucc : ComputableInPolyTime succ PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (fun x : ℕ × IsoCosetOut => shrinkCos succ x.1 x.2)
      (encPair encUnary encIsoCosetOut) encIsoCosetOut := by
  have hs : ComputableInPolyTime (fun x : ℕ × List (List ℕ) => succ ⟨x.1, x.2⟩)
      (encPair encUnary encPermLs) (encList encUnary) :=
    hsucc.comp permGrp_mk_polyTime
  have h1 : ComputableInPolyTime
      (fun q : (ℕ × IsoCosetOut) × (List ℕ × List (List ℕ)) => succ ⟨q.1.1, q.2.2⟩)
      (encPair (encPair encUnary encIsoCosetOut) (encPair encL encPermLs)) (encList encUnary) :=
    hs.comp (g := fun q : (ℕ × IsoCosetOut) × (List ℕ × List (List ℕ)) => (q.1.1, q.2.2))
      (by polytime)
  have hsel : ComputableInPolyTime (fun x : ℕ × List ℕ × List (List ℕ) =>
      selGens x.1 x.2.1 x.2.2) (encPair encUnary (encPair encL encPermLs)) encPermLs := by
    unfold selGens; polytime
  have h2 : ComputableInPolyTime
      (fun q : (ℕ × IsoCosetOut) × (List ℕ × List (List ℕ)) =>
        selGens q.1.1 (succ ⟨q.1.1, q.2.2⟩) q.2.2)
      (encPair (encPair encUnary encIsoCosetOut) (encPair encL encPermLs)) encPermLs :=
    hsel.comp (g := fun q : (ℕ × IsoCosetOut) × (List ℕ × List (List ℕ)) =>
      (q.1.1, succ ⟨q.1.1, q.2.2⟩, q.2.2)) (by polytime)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × IsoCosetOut) × (List ℕ × List (List ℕ)) =>
        if isMapL q.1.1 q.2.1 then some (q.2.1, selGens q.1.1 (succ ⟨q.1.1, q.2.2⟩) q.2.2)
        else none)
      (encPair (encPair encUnary encIsoCosetOut) (encPair encL encPermLs)) encIsoCosetOut := by
    polytime
  exact ComputableInPolyTime.optionElimWithInput (value := fun x : ℕ × IsoCosetOut => x.2)
    (fallback := fun _ => none) (by polytime) (by polytime) hbody

end GroupIso.Layer
