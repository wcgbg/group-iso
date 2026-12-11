import GroupIso.GroupIsoSec.CohomTransport.Restrict.Main

/-!
# Succinct generating sets after a recursive call

`group:cost`: "After each return reduce to a succinct generating set. This gives a uniform
polynomial bound on the explicit matrices and permutations passed to each call." The generators
returned by a call are normalized (`pnorm`), reduced to a generating subset of at most
`⌊log₂ |G|⌋ ≤ m²` elements with `Cited.sims71_succinctGens`, and cut at `m²` elements, which
changes nothing on valid outputs and bounds the size on all inputs (`succGens`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg

/-- The generators kept after a call: a succinct generating subset of the normalized returned
generators, at most `m²` of them. -/
def succGens (succ : PermGrp → List ℕ) (m : ℕ) (gs : List (List ℕ)) : List (List ℕ) :=
  ((succ ⟨m, gs.map (pnorm m)⟩).map fun k => (gs.map (pnorm m)).getD k []).take (m * m)

/-- A subgroup of `Sym(m)` has at most `2^(m²)` elements. -/
theorem log_card_le {m : ℕ} (G : Subgroup (Equiv.Perm (Fin m))) :
    Nat.log 2 (Nat.card G) ≤ m * m := by
  have h1 : Nat.card G ≤ m ^ m := by
    calc Nat.card G ≤ Nat.card (Equiv.Perm (Fin m)) := Subgroup.card_le_card_group G
      _ = Nat.factorial m := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ m ^ m := Nat.factorial_le_pow m
  have h2 : m ^ m ≤ 2 ^ (m * m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le m
  calc Nat.log 2 (Nat.card G) ≤ Nat.log 2 (2 ^ (m * m)) := Nat.log_mono_right (h1.trans h2)
    _ = m * m := Nat.log_pow (by norm_num) _

variable {succ : PermGrp → List ℕ}

theorem permsOK_map_pnorm {m : ℕ} {gs : List (List ℕ)} {gs' : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) gs gs') :
    List.Forall₂ (PermRep m) (gs.map (pnorm m)) gs' := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (permRep_pnorm hab) ih

/-- **Succinct generators.** For a correct succinct-generating-set algorithm, `succGens` lists
permutations generating the same group as the returned generators. -/
theorem succGens_spec (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G)) {m : ℕ}
    {gs : List (List ℕ)} {gs' : List (Equiv.Perm (Fin m))} (h : List.Forall₂ (PermRep m) gs gs') :
    PermsOK m (succGens succ m gs) ∧
      genGroup m (succGens succ m gs) = Subgroup.closure {g | g ∈ gs'} := by
  set gsN := gs.map (pnorm m)
  have hN := permsOK_map_pnorm h
  have hvalid : PermGrp.Valid ⟨m, gsN⟩ := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := exists_mem_of_forall₂' hN hl
    exact ⟨σ, hσ⟩
  obtain ⟨hidx, hlen, hcl⟩ := hsucc ⟨m, gsN⟩ hvalid
  have hlen' : (succ ⟨m, gsN⟩).length ≤ m * m := hlen.trans (log_card_le _)
  have htake : succGens succ m gs = (succ ⟨m, gsN⟩).map fun k => gsN.getD k [] := by
    rw [succGens, List.take_of_length_le (by simpa using hlen')]
  have hrep : ∀ k ∈ succ ⟨m, gsN⟩, PermRep m (gsN.getD k []) (decPerm m (gsN.getD k [])) := by
    intro k hk
    have hk' : k < gsN.length := hidx k hk
    rw [List.getD_eq_getElem _ _ hk']
    obtain ⟨σ, hσ⟩ := hvalid _ (List.getElem_mem hk')
    rw [decPerm_eq hσ]; exact hσ
  refine ⟨?_, ?_⟩
  · intro l hl
    rw [htake] at hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact ⟨_, hrep k hk⟩
  · have hG : (⟨m, gsN⟩ : PermGrp).G = Subgroup.closure {g | g ∈ gs'} := by
      show genGroup m gsN = _
      rw [genGroup_eq_closure_decPerm hvalid]
      congr 1
      ext σ
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨τ, hτ, hlτ⟩ := exists_mem_of_forall₂' hN hl
        rw [decPerm_eq hlτ]; exact hτ
      · intro hσ
        obtain ⟨l, hl, hlσ⟩ := forall₂_exists_left hN.flip hσ
        exact ⟨l, hl, decPerm_eq hlσ⟩
    rw [← hG, ← hcl, htake]
    show Subgroup.closure _ = _
    congr 1
    ext σ
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨l, ⟨k, hk, rfl⟩, hσ⟩
      exact ⟨k, hk, decPerm_eq hσ⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, hrep k hk⟩

theorem succGens_polyTime (hsuccPT : ComputableInPolyTime succ PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => succGens succ x.1 x.2)
      (encPair encUnary encPermLs) encPermLs := by
  have hG : ComputableInPolyTime (fun x : ℕ × List (List ℕ) =>
      (⟨x.1, x.2.map (pnorm x.1)⟩ : PermGrp)) (encPair encUnary encPermLs) PermGrp.enc := by
    have h1 : ComputableInPolyTime (fun x : ℕ × List (List ℕ) => (x.1, x.2.map (pnorm x.1)))
        (encPair encUnary encPermLs) (encPair encUnary encPermLs) := by polytime
    have h2 : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
        PermGrp.enc :=
      of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
    exact h2.comp h1
  have hsx : ComputableInPolyTime (fun x : ℕ × List (List ℕ) => succ ⟨x.1, x.2.map (pnorm x.1)⟩)
      (encPair encUnary encPermLs) (encList encUnary) := hsuccPT.comp hG
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × ℕ => (q.1.2.map (pnorm q.1.1)).getD q.2 [])
      (encPair (encPair encUnary encPermLs) encUnary) encPermL :=
    listGetDWithInput (by polytime) (snd _ _) []
  have hmap := mapWithInput (f := fun (x : ℕ × List (List ℕ)) (k : ℕ) =>
    (x.2.map (pnorm x.1)).getD k []) hsx hbody
  unfold succGens
  polytime

theorem length_succGens_le (m : ℕ) (gs : List (List ℕ)) :
    (encPermLs (succGens succ m gs)).length ≤ m * m * (2 * (m * (2 * m + 1)) + 1) := by
  refine (length_encList_le _ _ (b := m * (2 * m + 1)) fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ (by simp [succGens]))
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hl)
  by_cases hk : k < (gs.map (pnorm m)).length
  · rw [List.getD_eq_getElem _ _ hk]
    refine (length_encList_le _ _ (b := m) fun x hx => ?_).trans (by simp [pnorm])
    simp only [List.getElem_map, pnorm, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simpa using (Nat.mod_lt _ (by omega)).le
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    simp

end GroupIso.GroupIsoSec.CohomAlg2
