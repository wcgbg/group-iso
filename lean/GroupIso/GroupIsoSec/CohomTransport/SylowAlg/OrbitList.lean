import GroupIso.GroupIsoSec.CohomTransport.SylowAlg.Orbit

/-!
# The orbit search: list mechanics

The breadth-first search `orbitL` only appends, and once the element to be processed lies beyond
the end of the list, nothing is appended any more. Hence the result is closed: the image of
every element with index `< |Q|` under every generator is in the list (`oImg_mem_orbitL`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2

variable (par : OPar)

theorem orbStep_prefix (L : List (List Bool × List ℕ)) (ir : ℕ × ℕ) : L <+: orbStep par L ir := by
  unfold orbStep
  split_ifs
  · exact List.prefix_refl L
  · exact List.prefix_append L _
  · exact List.prefix_refl L

theorem orbStep_of_le {L : List (List Bool × List ℕ)} {ir : ℕ × ℕ} (h : L.length ≤ ir.1) :
    orbStep par L ir = L := by
  unfold orbStep
  rw [ite_eq_right_iff.2 fun h' => absurd h' (by omega)]

theorem oImg_mem_orbStep {L : List (List Bool × List ℕ)} {ir : ℕ × ℕ} (h : ir.1 < L.length) :
    oImg par L ir ∈ (orbStep par L ir).map (·.1) := by
  unfold orbStep
  rw [ite_eq_left_iff.2 fun h' => absurd h h']
  split_ifs with h'
  · obtain ⟨e, he, he'⟩ := List.any_eq_true.1 h'
    exact List.mem_map.2 ⟨e, he, beq_iff_eq.1 he'⟩
  · simp

theorem entE_prefix {L L' : List (List Bool × List ℕ)} (h : L <+: L') {i : ℕ} (hi : i < L.length) :
    entE L i = entE L' i := by
  obtain ⟨t, rfl⟩ := h
  exact (List.getD_append _ _ _ _ hi).symm

theorem oImg_prefix {L L' : List (List Bool × List ℕ)} (h : L <+: L') {ir : ℕ × ℕ}
    (hi : ir.1 < L.length) : oImg par L ir = oImg par L' ir := by
  unfold oImg
  rw [entE_prefix h hi]

theorem length_pairsL (N R : ℕ) : (pairsL N R).length = N * R := by simp [pairsL]

theorem getElem_pairsL {N R k : ℕ} (hk : k < (pairsL N R).length) :
    (pairsL N R)[k] = (k / R, k % R) := by
  simp [pairsL]

theorem mem_pairsL {N R : ℕ} {ir : ℕ × ℕ} (h : ir ∈ pairsL N R) : ir.1 < N ∧ ir.2 < R := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range] at hk
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk
  exact ⟨(Nat.div_lt_iff_lt_mul hR).2 hk, Nat.mod_lt _ hR⟩

theorem mem_pairsL_of {N R i r : ℕ} (hi : i < N) (hr : r < R) : (i, r) ∈ pairsL N R := by
  refine List.mem_map.2 ⟨i * R + r, List.mem_range.2 ?_, ?_⟩
  · calc i * R + r < i * R + R := by omega
      _ = (i + 1) * R := by ring
      _ ≤ N * R := Nat.mul_le_mul_right _ hi
  · have hR : 0 < R := by omega
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- The search after `k` steps. -/
def foldF (L0 : List (List Bool × List ℕ)) (N R k : ℕ) : List (List Bool × List ℕ) :=
  ((pairsL N R).take k).foldl (orbStep par) L0

variable {par} {L0 : List (List Bool × List ℕ)} {N R : ℕ}

theorem foldF_succ {k : ℕ} (hk : k < N * R) :
    foldF par L0 N R (k + 1) = orbStep par (foldF par L0 N R k) (k / R, k % R) := by
  have hk' : k < (pairsL N R).length := by rw [length_pairsL]; exact hk
  unfold foldF
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk', getElem_pairsL hk']
  rfl

theorem foldF_prefix {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ N * R) :
    foldF par L0 N R k <+: foldF par L0 N R k' := by
  induction k', hk using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' hkk ih =>
    rw [foldF_succ (by omega)]
    exact (ih (by omega)).trans (orbStep_prefix par _ _)

theorem foldF_stop {k : ℕ} (hlen : (foldF par L0 N R k).length ≤ k / R) {k' : ℕ} (hk : k ≤ k')
    (hk' : k' ≤ N * R) : foldF par L0 N R k' = foldF par L0 N R k := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ k' hkk ih =>
    rw [foldF_succ (by omega), ih (by omega)]
    exact orbStep_of_le par (hlen.trans (Nat.div_le_div_right hkk))

theorem foldF_full : foldF par L0 N R (N * R) = (pairsL N R).foldl (orbStep par) L0 := by
  unfold foldF
  rw [List.take_of_length_le (by rw [length_pairsL])]

/-- **The search is closed**: the image of every element of index `< N` under every generator
is in the list. -/
theorem oImg_mem_foldl {i r : ℕ} (hi : i < N) (hr : r < R)
    (hiL : i < ((pairsL N R).foldl (orbStep par) L0).length) :
    oImg par ((pairsL N R).foldl (orbStep par) L0) (i, r) ∈
      ((pairsL N R).foldl (orbStep par) L0).map (·.1) := by
  rw [← foldF_full] at hiL ⊢
  have hR : 0 < R := by omega
  have hk : i * R + r < N * R := by
    calc i * R + r < i * R + R := by omega
      _ = (i + 1) * R := by ring
      _ ≤ N * R := Nat.mul_le_mul_right _ hi
  have hdiv : (i * R + r) / R = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (i * R + r) % R = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  by_cases hlt : i < (foldF par L0 N R (i * R + r)).length
  · have h1 := oImg_mem_orbStep par (L := foldF par L0 N R (i * R + r)) (ir := (i, r)) hlt
    have e : foldF par L0 N R (i * R + r + 1) = orbStep par (foldF par L0 N R (i * R + r)) (i, r) := by
      rw [foldF_succ hk, hdiv, hmod]
    rw [← e] at h1
    have hpre := foldF_prefix (par := par) (L0 := L0) (Nat.le_succ (i * R + r)) hk
    have hpre' := foldF_prefix (par := par) (L0 := L0) (show i * R + r + 1 ≤ N * R by omega)
      le_rfl
    rw [← oImg_prefix par (hpre.trans hpre') hlt]
    exact List.IsPrefix.subset (List.IsPrefix.map _ hpre') h1
  · exfalso
    rw [foldF_stop (by rw [hdiv]; omega) (Nat.le_of_lt hk) le_rfl] at hiL
    exact hlt hiL

/-- The first element stays. -/
theorem foldl_prefix (ps : List (ℕ × ℕ)) (L : List (List Bool × List ℕ)) :
    L <+: ps.foldl (orbStep par) L := by
  induction ps generalizing L with
  | nil => exact List.prefix_refl L
  | cons ir ps ih => exact (orbStep_prefix par L ir).trans (ih _)

/-- An invariant of the search. -/
theorem foldl_inv (Inv : List (List Bool × List ℕ) → Prop) (ps : List (ℕ × ℕ))
    (hstep : ∀ L, ∀ ir ∈ ps, Inv L → Inv (orbStep par L ir)) (L : List (List Bool × List ℕ))
    (hL : Inv L) : Inv (ps.foldl (orbStep par) L) := by
  induction ps generalizing L with
  | nil => exact hL
  | cons ir ps ih =>
    exact ih (fun L' ir' hir' => hstep L' ir' (List.mem_cons_of_mem _ hir')) _
      (hstep L ir List.mem_cons_self hL)

/-- The index of a listed subset that is in the orbit. -/
theorem idxOf_spec {L : List (List Bool × List ℕ)} {Y : List Bool} (h : Y ∈ L.map (·.1)) :
    idxOf L Y < L.length ∧ (entE L (idxOf L Y)).1 = Y := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hmem : j ∈ (List.range L.length).filter fun j' => (entE L j').1 == L[j].1 := by
    simp only [List.mem_filter, List.mem_range, beq_iff_eq, entE]
    exact ⟨hj, by rw [List.getD_eq_getElem _ _ hj]⟩
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hxm : x ∈ (List.range L.length).filter fun j' => (entE L j').1 == L[j].1 := by
    rw [hx]; exact List.mem_cons_self ..
  simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hxm
  unfold idxOf
  rw [hx, List.headD_cons]
  exact hxm

end GroupIso.GroupIsoSec.CohomAlg3
