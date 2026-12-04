import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Few detecting maps suffice (wave F1, key `ClMod`)

Helper for the auxiliary-dimension bounds of `family:chain-injectives` ("with polynomial auxiliary dimension") and `family:binary-images`. In an
elementary abelian `p`-group, if every vector of `N \ P` is detected by some subgroup `K_x ≥ P`
avoiding it, then already `k` of the `K_x` cut `N` down to `P`, where `p^k |P| ≤ |N|`, i.e.
`k ≤ dim_{F_p}(N/P)`: each new `K_x` lowers the dimension. In the paper's cogenerator argument
(`family:cogenerator`, `family:cogenerators`, `family:chain-injectives`) this is the reason a sum of at most
`dim(N/P)` copies of the injective models suffices.

All proved, without axioms beyond Lean's core.
-/

namespace GroupIso.F1ClMod

variable {W : Type*} [AddCommGroup W] [Finite W] {p : ℕ} [hp : Fact p.Prime]

/-- A proper subgroup `M' < M` of an elementary abelian `p`-group has index at least `p`. -/
theorem p_mul_card_le (hW : ∀ x : W, p • x = 0) {M M' : AddSubgroup W} (hle : M' ≤ M)
    (hne : ¬M ≤ M') : p * Nat.card M' ≤ Nat.card M := by
  classical
  obtain ⟨y, hyM, hyM'⟩ := Set.not_subset.1 hne
  set S := M'.addSubgroupOf M
  have hcard : Nat.card M = Nat.card (M ⧸ S) * Nat.card S :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
  have hS : Nat.card S = Nat.card M' :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv
  set q : M ⧸ S := QuotientAddGroup.mk (⟨y, hyM⟩ : M)
  have hq : q ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    exact hyM' h
  have hpq : p • q = 0 := by
    change ((p • (⟨y, hyM⟩ : M) : M) : M ⧸ S) = 0
    have : p • (⟨y, hyM⟩ : M) = 0 := Subtype.ext (by simpa using hW y)
    rw [this]; rfl
  have hord : addOrderOf q = p := by
    rcases hp.out.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hpq) with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h) hq
    · exact h
  have hdvd : p ∣ Nat.card (M ⧸ S) := hord ▸ addOrderOf_dvd_natCard q
  have hpos : 0 < Nat.card (M ⧸ S) := Nat.card_pos
  have hle' : p ≤ Nat.card (M ⧸ S) := Nat.le_of_dvd hpos hdvd
  rw [hcard, hS]
  exact Nat.mul_le_mul_right _ hle'

/-- **Few detecting subgroups suffice.** If every `x ∈ N \ P` is avoided by a subgroup `K x ≥ P`,
then a set `T ⊆ N \ P` with `p^{|T|} |P| ≤ |N|` (so `|T| ≤ dim_{F_p}(N/P)`) already satisfies
`N ∩ ⋂_{x ∈ T} K x ≤ P`. -/
theorem exists_small_detecting (hW : ∀ x : W, p • x = 0) (N P : AddSubgroup W) (hPN : P ≤ N)
    (K : W → AddSubgroup W) (hK : ∀ x ∈ N, x ∉ P → P ≤ K x ∧ x ∉ K x) :
    ∃ T : Finset W, (∀ x ∈ T, x ∈ N ∧ x ∉ P) ∧ p ^ T.card * Nat.card P ≤ Nat.card N ∧
      ∀ y ∈ N, (∀ x ∈ T, y ∈ K x) → y ∈ P := by
  classical
  suffices h : ∀ (c : ℕ) (M : AddSubgroup W), Nat.card M = c → P ≤ M → M ≤ N →
      ∃ T : Finset W, (∀ x ∈ T, x ∈ N ∧ x ∉ P) ∧ p ^ T.card * Nat.card P ≤ Nat.card M ∧
        ∀ y ∈ M, (∀ x ∈ T, y ∈ K x) → y ∈ P from h _ N rfl hPN le_rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro M hMc hPM hMN
    by_cases hMP : M ≤ P
    · refine ⟨∅, by simp, ?_, fun y hy _ => hMP hy⟩
      rw [Finset.card_empty, pow_zero, one_mul, le_antisymm hMP hPM]
    · obtain ⟨x, hxM, hxP⟩ := Set.not_subset.1 hMP
      obtain ⟨hPK, hxK⟩ := hK x (hMN hxM) hxP
      set M' := M ⊓ K x
      have hM'M : M' ≤ M := inf_le_left
      have hne : ¬M ≤ M' := fun h => hxK (h hxM).2
      have hlt := p_mul_card_le hW hM'M hne
      have hpos : 0 < Nat.card M' := Nat.card_pos
      have hp2 := hp.out.two_le
      have h2 : 2 * Nat.card M' ≤ p * Nat.card M' := Nat.mul_le_mul_right _ hp2
      have hcM' : Nat.card M' < c := by omega
      obtain ⟨T, hT, hTc, hTP⟩ := ih _ hcM' M' rfl (le_inf hPM hPK) (hM'M.trans hMN)
      refine ⟨insert x T, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨hMN hxM, hxP⟩
        · exact hT z hz
      · calc p ^ (insert x T).card * Nat.card P ≤ p ^ (T.card + 1) * Nat.card P :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos (Finset.card_insert_le _ _))
          _ = p * (p ^ T.card * Nat.card P) := by ring
          _ ≤ p * Nat.card M' := Nat.mul_le_mul_left _ hTc
          _ ≤ Nat.card M := hlt
      · intro y hy hyT
        exact hTP y ⟨hy, hyT x (Finset.mem_insert_self _ _)⟩
          fun z hz => hyT z (Finset.mem_insert_of_mem hz)

end GroupIso.F1ClMod
