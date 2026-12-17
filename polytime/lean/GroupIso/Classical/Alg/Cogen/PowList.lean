import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lists repeated `s` times

`(List.range s).flatMap fun _ => L`, the list `L` repeated `s` times, is the list of summands of
the power of a presented model (`powModel`). Entry `j + |L| k` is entry `j` of `L`, and the sums
of a function over its initial segments are computed blockwise.
-/

namespace GroupIso.Classical.W3Cogen

variable {α : Type*}

/-- `L` repeated `s` times. -/
abbrev rep (s : ℕ) (L : List α) : List α := (List.range s).flatMap fun _ => L

theorem rep_succ (s : ℕ) (L : List α) : rep (s + 1) L = rep s L ++ L := by
  simp [rep, List.range_succ]

theorem length_rep (s : ℕ) (L : List α) : (rep s L).length = s * L.length := by
  induction s with
  | zero => simp [rep]
  | succ s ih => rw [rep_succ, List.length_append, ih, Nat.succ_mul]

theorem getElem_rep (s : ℕ) (L : List α) (k j : ℕ) (hk : k < s) (hj : j < L.length)
    (h : j + L.length * k < (rep s L).length) : (rep s L)[j + L.length * k] = L[j] := by
  induction s with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ s ih =>
    simp only [rep_succ] at h ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · have h' : j + L.length * k < (rep s L).length := by
        rw [length_rep]
        calc j + L.length * k < L.length + L.length * k := Nat.add_lt_add_right hj _
          _ = L.length * (k + 1) := by ring
          _ ≤ L.length * s := Nat.mul_le_mul_left _ hk
          _ = s * L.length := Nat.mul_comm _ _
      rw [List.getElem_append_left h']
      exact ih hk h'
    · rw [List.getElem_append_right (by rw [length_rep, Nat.mul_comm]; exact Nat.le_add_left _ _)]
      congr 1
      rw [length_rep, Nat.mul_comm]
      simp

theorem getElem_rep' (s : ℕ) (L : List α) (j : ℕ) (h : j < (rep s L).length) :
    (rep s L)[j] = L[j % L.length]'(Nat.mod_lt _ (by
      rw [length_rep] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)) := by
  have hpos : 0 < L.length := Nat.pos_of_ne_zero fun h0 => by
    rw [length_rep, h0, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h
  have hk : j / L.length < s := by
    rw [length_rep] at h
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
  have e : j = j % L.length + L.length * (j / L.length) := (Nat.mod_add_div j L.length).symm
  have := getElem_rep s L (j / L.length) (j % L.length) hk (Nat.mod_lt _ hpos) (e ▸ h)
  rw [← this]
  congr 1

theorem mem_rep {s : ℕ} {L : List α} {x : α} (h : x ∈ rep s L) : x ∈ L := by
  obtain ⟨_, -, hx⟩ := List.mem_flatMap.1 h
  exact hx

theorem sum_map_rep {M : Type*} [AddCommMonoid M] (f : α → M) (s : ℕ) (L : List α) :
    ((rep s L).map f).sum = s • (L.map f).sum := by
  induction s with
  | zero => simp [rep]
  | succ s ih => rw [rep_succ, List.map_append, List.sum_append, ih, succ_nsmul]

theorem sum_take_rep {M : Type*} [AddCommMonoid M] (f : α → M) (s : ℕ) (L : List α) (k j : ℕ)
    (hk : k < s) (hj : j ≤ L.length) :
    (((rep s L).take (j + L.length * k)).map f).sum =
      k • (L.map f).sum + ((L.take j).map f).sum := by
  induction s with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ s ih =>
    rw [rep_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [List.take_append_of_le_length (by
        rw [length_rep]
        calc j + L.length * k ≤ L.length + L.length * k := Nat.add_le_add_right hj _
          _ = L.length * (k + 1) := by ring
          _ ≤ L.length * s := Nat.mul_le_mul_left _ hk
          _ = s * L.length := Nat.mul_comm _ _)]
      exact ih hk
    · have : j + L.length * k = (rep k L).length + j := by rw [length_rep]; ring
      rw [this, List.take_length_add_append, List.map_append, List.sum_append, sum_map_rep]

end GroupIso.Classical.W3Cogen
