import GroupIso.Deg2.W4Cl.Bfs

/-!
# The orbit search, closed by its own length

Not a section of the paper: a variant of the correctness statements of the breadth-first search
over right cosets (`Deg2/W4Cl/Bfs.lean`). There the search is shown complete from a bound `N` on
the number of right cosets of `D` meeting the ambient group; here from the length of its output:
if the search with `N` steps lists at most `N` representatives, every representative was
processed, so the search is closed (`orbit_closed_len`) and the filter is correct
(`filt_spec_len`). Step G5 uses this as a test, so that its plan is correct without an a priori
bound on the orbit.
-/

namespace GroupIso.W6Deep

open GroupIso.W4Cl

variable {α : Type} [Inhabited α] {mul : α → α → α} {inv : α → α} {inD : α → Bool}
  {G : Type*} [Group G] {Rep : α → G → Prop} {D : Subgroup G}
  (hR : RepOK mul inv inD Rep D)
include hR

/-- **The orbit is complete when it is short**: if the search with `N` steps lists at most `N`
representatives, every image of a representative under a generator has its right coset
represented. -/
theorem orbit_closed_len {a : α} {a' : G} (ha : Rep a a') {S : List α} {S' : List G}
    (hS : List.Forall₂ Rep S S') {N : ℕ} (hlen : (orbit mul inv inD N a S).length ≤ N) :
    ∀ i < (orbit mul inv inD N a S).length, ∀ r < S.length,
      ∃ t ∈ orbit mul inv inD N a S,
        same mul inv inD (img mul S (orbit mul inv inD N a S) (i, r)) t = true := by
  obtain ⟨L', hL', -, -, -⟩ := orbInv_orbit hR ha hS N
  intro i hi r hr
  obtain ⟨t, ht, hs⟩ := exists_same_foldl (mul := mul) (inv := inv) (inD := inD) (L0 := [a])
    (by omega) hr hi
  have hx : Rep (img mul S (orbit mul inv inD N a S) (i, r)) _ :=
    hR.mul _ _ _ _ (forall₂_getD hL' hi) (forall₂_getD hS hr)
  refine ⟨t, ht, hs.elim id fun he => ?_⟩
  rw [show t = img mul S (orbit mul inv inD N a S) (i, r) from he]
  refine (same_iff hR hx hx).2 ?_
  rw [mul_inv_cancel]
  exact D.one_mem

/-- **The answer of the filter when the search is short**: if the search with `N` steps lists at
most `N` representatives, `filt` computes `a ⟨S⟩ ∩ D` (as `W4Cl.filt_spec`). -/
theorem filt_spec_len [Finite G] {a : α} {a' : G} (ha : Rep a a') {S : List α}
    {S' : List G} (hS : List.Forall₂ Rep S S') {N : ℕ}
    (hN : (orbit mul inv inD N a S).length ≤ N) :
    FiltSpec Rep D a' S' (filt mul inv inD N a S) := by
  set L := orbit mul inv inD N a S with hLdef
  obtain ⟨L', hL', hmem, hP, hhd⟩ := orbInv_orbit hR ha hS N
  rw [← hLdef] at hL'
  have hclo := orbit_closed_len hR ha hS hN
  rw [← hLdef] at hclo
  have hlen : L.length = L'.length := hL'.length_eq
  set C := Subgroup.closure {g | g ∈ S'}
  -- the representative of the image of a representative under a generator
  have hrep : ∀ k < L.length, ∀ r < S.length,
      repIdx mul inv inD L (img mul S L (k, r)) < L.length ∧
        L'.getD k 1 * S'.getD r 1 *
          (L'.getD (repIdx mul inv inD L (img mul S L (k, r))) 1)⁻¹ ∈ D := by
    intro k hk r hr
    obtain ⟨t, ht, hs⟩ := hclo k hk r hr
    have hlt : repIdx mul inv inD L (img mul S L (k, r)) < L.length :=
      List.findIdx_lt_length.2 ⟨t, ht, hs⟩
    refine ⟨hlt, ?_⟩
    have hsame : same mul inv inD (img mul S L (k, r))
        (L.getD (repIdx mul inv inD L (img mul S L (k, r))) default) = true := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.findIdx_getElem (w := hlt)
    have hx : Rep (img mul S L (k, r)) (L'.getD k 1 * S'.getD r 1) := by
      rw [List.getD_eq_getElem _ _ (hlen ▸ hk), List.getD_eq_getElem _ _ (hS.length_eq ▸ hr)]
      exact hR.mul _ _ _ _ (forall₂_getD hL' hk) (forall₂_getD hS hr)
    have ht' := forall₂_getD hL' hlt
    rw [← List.getD_eq_getElem _ 1] at ht'
    exact (same_iff hR hx ht').1 hsame
  -- the right cosets of the representatives are permuted by the generators
  have hQ : ∀ u ∈ Submonoid.closure {g | g ∈ S'}, ∀ i < L.length, ∃ k < L.length,
      L'.getD i 1 * u * (L'.getD k 1)⁻¹ ∈ D := by
    intro u hu
    induction hu using Submonoid.closure_induction_right with
    | one => exact fun i hi => ⟨i, hi, by rw [mul_one, mul_inv_cancel]; exact D.one_mem⟩
    | mul_right u _ s hs ih =>
      intro i hi
      obtain ⟨k, hk, hD⟩ := ih i hi
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hs
      have hr' : r < S.length := hS.length_eq ▸ hr
      obtain ⟨hlt, hD'⟩ := hrep k hk r hr'
      refine ⟨_, hlt, ?_⟩
      rw [List.getD_eq_getElem _ 1 hr] at hD'
      have := D.mul_mem hD hD'
      simpa only [mul_assoc, inv_mul_cancel_left] using this
  have hmemG : ∀ k < L.length, a'⁻¹ * L'.getD k 1 ∈ C := fun k hk => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hk)]
    exact hmem _ (List.getElem_mem _)
  have hL0 : 0 < L.length := by
    rw [hlen]
    rcases L' with _ | ⟨x, xs⟩
    · simp at hhd
    · simp
  have ha0 : L'.getD 0 1 = a' := by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hL0)]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hlen ▸ hL0)] at hhd
    exact Option.some.inj hhd
  have hinD : ∀ k < L.length, (inD (L.getD k default) = true ↔ L'.getD k 1 ∈ D) := by
    intro k hk
    rw [List.getD_eq_getElem _ 1 (hlen ▸ hk)]
    exact hR.memD _ _ (forall₂_getD hL' hk)
  have hdist : ∀ i < L.length, ∀ j < L.length, L'.getD i 1 * (L'.getD j 1)⁻¹ ∈ D → i = j := by
    intro i hi j hj h
    rw [List.getD_eq_getElem _ _ (hlen ▸ hi), List.getD_eq_getElem _ _ (hlen ▸ hj)] at h
    exact not_mem_of_pairwise hP _ _ h
  unfold filt filtOf
  rw [← hLdef]
  split_ifs with hj
  · set j := L.findIdx inD
    set w' := L'.getD j 1
    have hw'D : w' ∈ D := (hinD j hj).1 (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.findIdx_getElem (w := hj))
    -- the Schreier generators in the group
    let sg : ℕ × ℕ → G := fun ir => w'⁻¹ * (L'.getD ir.1 1 * S'.getD ir.2 1) *
      (L'.getD (repIdx mul inv inD L (img mul S L ir)) 1)⁻¹ * w'
    have hsgRep : ∀ ir ∈ pairsN L.length S.length,
        Rep (schreierG mul inv inD S L (L.getD j default) ir) (sg ir) := by
      rintro ⟨i, r⟩ hir
      obtain ⟨h1, h2⟩ := mem_pairsN hir
      obtain ⟨hlt, -⟩ := hrep i h1 r h2
      have hw := forall₂_getD hL' hj
      have hi := forall₂_getD hL' h1
      have hk := forall₂_getD hL' hlt
      have hs := forall₂_getD hS h2
      rw [← List.getD_eq_getElem _ 1] at hw hi hk hs
      exact hR.mul _ _ _ _ (hR.mul _ _ _ _ (hR.mul _ _ _ _ (hR.inv _ _ hw) (hR.mul _ _ _ _ hi hs))
        (hR.inv _ _ hk)) hw
    have hsgD : ∀ ir ∈ pairsN L.length S.length, sg ir ∈ C ⊓ D := by
      rintro ⟨i, r⟩ hir
      obtain ⟨h1, h2⟩ := mem_pairsN hir
      obtain ⟨hlt, hD⟩ := hrep i h1 r h2
      refine ⟨?_, ?_⟩
      · have e : sg (i, r) = (a'⁻¹ * w')⁻¹ * (a'⁻¹ * L'.getD i 1) * S'.getD r 1 *
            (a'⁻¹ * L'.getD (repIdx mul inv inD L (img mul S L (i, r))) 1)⁻¹ * (a'⁻¹ * w') := by
          simp only [sg, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        rw [e]
        have hs : S'.getD r 1 ∈ C := by
          rw [List.getD_eq_getElem _ _ (hS.length_eq ▸ h2)]
          exact Subgroup.subset_closure (List.getElem_mem _)
        exact C.mul_mem (C.mul_mem (C.mul_mem (C.mul_mem (C.inv_mem (hmemG j hj))
          (hmemG _ h1)) hs) (C.inv_mem (hmemG _ hlt))) (hmemG j hj)
      · have := D.mul_mem (D.mul_mem (D.inv_mem hw'D) hD) hw'D
        exact (by simpa only [sg, mul_assoc] using this : sg (i, r) ∈ D)
    refine ⟨w', ?_, hw'D, hmemG j hj, (pairsN L.length S.length).map sg, ?_, ?_⟩
    · have := forall₂_getD hL' hj
      rwa [← List.getD_eq_getElem _ 1] at this
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact hsgRep
    · apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ hg
        obtain ⟨ir, hir, rfl⟩ := List.mem_map.1 hg
        exact hsgD ir hir
      · rintro u ⟨huC, huD⟩
        set T := Subgroup.closure {g | g ∈ (pairsN L.length S.length).map sg}
        have hT : ∀ ir ∈ pairsN L.length S.length, sg ir ∈ T := fun ir hir =>
          Subgroup.subset_closure (List.mem_map_of_mem hir)
        -- the Schreier argument
        have hP' : ∀ v ∈ Submonoid.closure {g | g ∈ S'}, ∀ i < L.length, ∃ k < L.length,
            L'.getD i 1 * v * (L'.getD k 1)⁻¹ ∈ D ∧
              w'⁻¹ * (L'.getD i 1 * v * (L'.getD k 1)⁻¹) * w' ∈ T := by
          intro v hv
          induction hv using Submonoid.closure_induction_right with
          | one => exact fun i hi => ⟨i, hi, by rw [mul_one, mul_inv_cancel]; exact D.one_mem,
              by rw [mul_one, mul_inv_cancel, mul_one, inv_mul_cancel]; exact T.one_mem⟩
          | mul_right v _ s hs ih =>
            intro i hi
            obtain ⟨k, hk, hD, hTk⟩ := ih i hi
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hs
            have hr' : r < S.length := hS.length_eq ▸ hr
            obtain ⟨hlt, hD'⟩ := hrep k hk r hr'
            have hsg := hT (k, r) (mem_pairsN_of hk hr')
            refine ⟨_, hlt, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ 1 hr] at hD'
              have := D.mul_mem hD hD'
              simpa only [mul_assoc, inv_mul_cancel_left] using this
            · have := T.mul_mem hTk hsg
              simp only [sg] at this
              rw [List.getD_eq_getElem _ 1 hr] at this
              simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using this
        obtain ⟨k, hk, hD, hTk⟩ := hP' u (mem_submonoid_closure_of_mem_closure huC) j hj
        have hkD : L'.getD k 1 ∈ D := by
          have := D.inv_mem (D.mul_mem (D.inv_mem (D.mul_mem hw'D huD)) hD)
          have e : L'.getD k 1 = ((w' * u)⁻¹ * (L'.getD j 1 * u * (L'.getD k 1)⁻¹))⁻¹ := by
            simp only [w']; group
          rw [e]; exact this
        have hkj : k = j := hdist k hk j hj (D.mul_mem hkD (D.inv_mem hw'D))
        subst hkj
        have e : u = w'⁻¹ * (L'.getD j 1 * u * (L'.getD j 1)⁻¹) * w' := by
          simp only [w']; group
        rw [e]; exact hTk
  · intro u hu hD
    obtain ⟨k, hk, hkD⟩ := hQ u (mem_submonoid_closure_of_mem_closure hu) 0 hL0
    rw [ha0] at hkD
    have hk' : L'.getD k 1 ∈ D := by
      have := D.inv_mem (D.mul_mem (D.inv_mem hD) hkD)
      have e : L'.getD k 1 = ((a' * u)⁻¹ * (a' * u * (L'.getD k 1)⁻¹))⁻¹ := by group
      rw [e]; exact this
    have hkm : L.getD k default ∈ L := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    exact hj (List.findIdx_lt_length.2 ⟨L.getD k default, hkm, (hinD k hk).2 hk'⟩)

end GroupIso.W6Deep
