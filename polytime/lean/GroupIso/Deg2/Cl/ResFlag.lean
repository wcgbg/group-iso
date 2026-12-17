import GroupIso.Deg2.Cl.ResSLP

/-!
# Step C5: the flag of the residual instance

`family:embedding-projection-construction`: choosing bases of the multiplicity spaces gives an invariant flag of
`ker π` whose quotients are the copies `U_λ ⊗ e_k`, of dimension `dim U_λ ≤ d`. In the copy-major
coordinates the terms of the flag are the prefixes ending at the copies (`boundsL`):

* `tiles_boundsL`: the prefix ends increase strictly from `0` to the dimension, with steps
  `dim U_λ`;
* `mem_boundsL`: every prefix end is the end of a copy, `boff e + k dim U_e` with `k ≤ m_e`;
* `spanVecs_units`: the listed unit vectors below `b` span the prefix subspace `Z_b`.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.MTC

/-! ### Chains of prefix ends -/

/-- `l` is a strictly increasing chain from `a` (exclusive) to `b` (inclusive) with steps at most
`d`; the empty chain when `a = b`. -/
def Tiles (d : ℕ) : ℕ → List ℕ → ℕ → Prop
  | a, [], b => a = b
  | a, x :: l, b => a < x ∧ x ≤ a + d ∧ Tiles d x l b

theorem Tiles.append {d : ℕ} : ∀ {a b c : ℕ} {l l' : List ℕ}, Tiles d a l b → Tiles d b l' c →
    Tiles d a (l ++ l') c
  | _, _, _, [], _, h, h' => by rw [h]; exact h'
  | _, _, _, _ :: _, _, ⟨h1, h2, h3⟩, h' => ⟨h1, h2, Tiles.append h3 h'⟩

theorem Tiles.copies {d u : ℕ} (hu : 0 < u) (hud : u ≤ d) (a : ℕ) :
    ∀ m, Tiles d a ((List.range m).map fun k => a + (k + 1) * u) (a + m * u)
  | 0 => by simp [Tiles]
  | m + 1 => by
    rw [List.range_succ, List.map_append]
    refine Tiles.append (Tiles.copies hu hud a m) ?_
    refine ⟨?_, ?_, rfl⟩
    · nlinarith
    · nlinarith

theorem Tiles.mem_le {d : ℕ} : ∀ {a b : ℕ} {l : List ℕ}, Tiles d a l b → ∀ x ∈ l, x ≤ b
  | _, _, [], _, _, hx => absurd hx (List.not_mem_nil)
  | _, _, y :: l, ⟨h1, _, h3⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · cases l with
      | nil => exact le_of_eq h3
      | cons z l => exact (h3.1.le).trans (Tiles.mem_le h3 z List.mem_cons_self)
    · exact Tiles.mem_le h3 x hx

theorem Tiles.le {d : ℕ} {a b : ℕ} {l : List ℕ} (h : Tiles d a l b) : a ≤ b := by
  induction l generalizing a with
  | nil => exact le_of_eq h
  | cons x l ih => exact h.1.le.trans (ih h.2.2)

/-- Consecutive terms of a chain. -/
theorem Tiles.getElem {d a b : ℕ} {l : List ℕ} (h : Tiles d a l b) (j : ℕ) (hj : j < l.length) :
    (if j = 0 then a else l.getD (j - 1) 0) < l[j] ∧
      l[j] ≤ (if j = 0 then a else l.getD (j - 1) 0) + d ∧ l[j] ≤ b := by
  induction l generalizing a j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons x l ih =>
    have h' := h
    obtain ⟨h1, h2, h3⟩ := h
    cases j with
    | zero => exact ⟨h1, h2, Tiles.mem_le h' x List.mem_cons_self⟩
    | succ j =>
      have ih' := ih h3 j (by simpa using hj)
      simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases j with
      | zero => simpa using ih'
      | succ j =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih'
        simpa using ih'

/-- The last term of a nonempty chain is its end. -/
theorem Tiles.getLast {d : ℕ} : ∀ {a b : ℕ} {l : List ℕ}, Tiles d a l b → (h : l ≠ []) →
    l.getLast h = b
  | _, _, [], _, h => absurd rfl h
  | _, _, [x], ⟨_, _, h3⟩, _ => h3
  | _, _, x :: y :: l, ⟨_, _, h3⟩, _ => by
    rw [List.getLast_cons (List.cons_ne_nil y l)]
    exact Tiles.getLast h3 (List.cons_ne_nil y l)

/-! ### The prefix ends of the residual instance -/

variable (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat))

theorem kU_le (u : Option (ℕ × Bool)) : kU dims u ≤ MTC.Alg.sumL dims + 1 := by
  rw [MTC.Alg.sumL_eq]
  cases u with
  | none => simp [kU]
  | some v =>
    simp only [kU]
    by_cases h : v.1 < dims.length
    · rw [List.getD_eq_getElem _ _ h]
      exact (List.le_sum_of_mem (List.getElem_mem h)).trans (Nat.le_succ _)
    · rw [List.getD_eq_default _ _ (by omega)]; omega

theorem kOff_succ (e : ℕ) : kOff dims ker (e + 1) = kOff dims ker e + kN dims (ker.getD e ks0) := by
  rw [kOff_eq, kOff_eq, boff, boff, Finset.sum_range_succ, nn_nK]

theorem tiles_bBlock (e : ℕ) :
    Tiles (MTC.Alg.sumL dims + 1) (kOff dims ker e) (bBlock dims ker e) (kOff dims ker (e + 1)) := by
  rw [kOff_succ]
  unfold bBlock
  split_ifs with hu
  · have := Tiles.copies (d := MTC.Alg.sumL dims + 1) hu (kU_le dims _) (kOff dims ker e)
      (kMu ker e)
    simpa [kN, kMu, kTy, Nat.mul_comm] using this
  · simp only [Tiles]
    have : kU dims (kTy ker e) = 0 := by omega
    show kOff dims ker e = kOff dims ker e + kMu ker e * kU dims (kTy ker e)
    rw [this, mul_zero, add_zero]

theorem tiles_boundsL :
    Tiles (MTC.Alg.sumL dims + 1) 0 (boundsL dims ker) (kDim dims ker) := by
  have h : ∀ K, Tiles (MTC.Alg.sumL dims + 1) 0 ((List.range K).flatMap (bBlock dims ker))
      (kOff dims ker K) := by
    intro K
    induction K with
    | zero => simp [Tiles, kOff, MTC.Alg.sumL_eq]
    | succ K ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact ih.append (tiles_bBlock dims ker K)
  have := h ker.length
  rw [kOff, List.take_length, ← kDim] at this
  exact this

/-- Every prefix end is the end of a copy. -/
theorem mem_boundsL {b : ℕ} (hb : b ∈ boundsL dims ker) :
    ∃ (e : Fin ker.length) (k : ℕ), k ≤ muK ker e ∧
      b = boff (nK dims ker) e + k * udK dims ker e := by
  simp only [boundsL, List.mem_flatMap, List.mem_range] at hb
  obtain ⟨e, he, hb⟩ := hb
  unfold bBlock at hb
  split_ifs at hb with hu
  · simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    exact ⟨⟨e, he⟩, k + 1, hk, by rw [kOff_eq]⟩
  · simp at hb

/-! ### Unit vectors and prefixes -/

section Units

variable {K : Type*} [Field K] (dec : FElt → K) (h0 : dec [0] = 0) (h1 : dec [1] = 1)
include h0 h1

theorem decVec_unitV (D r : ℕ) (hr : r < D) :
    decVec dec D (unitV D r) = Pi.single ⟨r, hr⟩ 1 := by
  funext i
  simp only [decVec, unitV]
  rw [getD_map_range _ _ i.2]
  by_cases h : (i : ℕ) = r
  · have : i = ⟨r, hr⟩ := Fin.ext h
    subst this
    simp [h1]
  · rw [Pi.single_eq_of_ne (fun h' => h (by rw [h'])), ite_eq_right h, h0]

/-- The unit vectors below `b ≤ D` span the prefix subspace `Z_b`. -/
theorem spanVecs_units (D b : ℕ) (hb : b ≤ D) :
    spanVecs dec D ((List.range b).map (unitV D)) = Zsub K D b := by
  apply le_antisymm
  · rw [spanVecs, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    rw [List.mem_range] at hr
    rw [decVec_unitV dec h0 h1 D r (by omega)]
    intro k hk
    rw [Pi.single_eq_of_ne (fun h' => by rw [h'] at hk; simp at hk; omega)]
  · intro z hz
    have hz' : z = ∑ r : Fin D, if (r : ℕ) < b then z r • Pi.single r (1 : K) else 0 := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · by_cases h : (i : ℕ) < b
        · simp [h]
        · simp only [h, ↓reduceIte, Pi.zero_apply]
          exact hz i (Nat.le_of_not_lt h)
      · intro j _ hj
        split_ifs <;> simp [Pi.single_eq_of_ne' hj]
      · simp
    rw [hz']
    refine Submodule.sum_mem _ fun r _ => ?_
    split_ifs with h
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨unitV D r, ?_, ?_⟩)
      · exact List.mem_map.2 ⟨r, List.mem_range.2 h, rfl⟩
      · rw [decVec_unitV dec h0 h1 D r r.2]
    · exact Submodule.zero_mem _

end Units

end GroupIso.Deg2.Cl
