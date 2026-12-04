import GroupIso.Deg2.W10Shifts.ShAlg
import GroupIso.Deg2.W10Shifts.USpecE
import GroupIso.Deg2.W6Cl.ShiftSpec

/-!
# The scalar-shift tuples in characteristic two: decoding

Decoding lemmas for the list algorithm of `W10Shifts/ShAlg.lean`, over a prime `P`:

* `trkC`, `trkPut`: the tracked copy of a summand (the second copy for `I_0`, the first otherwise)
  and the element with a given tracked copy and zero elsewhere;
* `unflat_padRow`: a vector placed on the tracked copy of a summand (`padRow`) decodes to `trkPut`
  on that summand and to `0` elsewhere;
* `Coord_sliceL_trk`: the tracked copy read from the flattened coordinates;
* `decMat_xMat'`: the square matrix read by `xMat` is the copy read by `Coord`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl GroupIso.W9Forms Deg2.Alg2.FpA

noncomputable section

/-- **The tracked copy** of an element of a summand: the second copy for `I_0`, the first copy
otherwise. -/
def trkC (S : SumPres) (X : S.Amb) : S.Mat := if S.kind = 5 then X.2 else X.1

/-- The element of a summand with tracked copy `Y` and zero elsewhere. -/
def trkPut (S : SumPres) (Y : S.Mat) : S.Amb := if S.kind = 5 then (0, Y) else (Y, 0)

theorem cOff_eq (S : SumPres) : cOff S = if S.kind = 5 then mS S else 0 := by
  unfold cOff; split_ifs <;> simp_all

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

/-! ### Slices of placed rows -/

omit hR in
theorem decVec_sliceL_padRow_same {n o m : ℕ} (h : o + m ≤ n) (u : FVec) :
    (V[m] (sliceL (padRow n o m u) o m)) = V[m] u := by
  funext k
  simp only [decVec]
  rw [sliceL_getD _ _ _ _ k.2]
  simp only [padRow]
  rw [getD_map_range _ _ (by omega)]
  have h1 : (o ≤ o + k && o + k < o + m) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [ite_eq_left h1, Nat.add_sub_cancel_left]

theorem decVec_sliceL_padRow_disj {n o m o' m' : ℕ} (h : o' + m' ≤ o ∨ o + m ≤ o') (u : FVec) :
    (V[m'] (sliceL (padRow n o m u) o' m')) = 0 := by
  funext k
  simp only [decVec, Pi.zero_apply]
  rw [sliceL_getD _ _ _ _ k.2]
  simp only [padRow]
  by_cases hk : o' + k < n
  · rw [getD_map_range _ _ hk]
    have h1 : (o ≤ o' + k && o' + k < o + m) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt]
      have := k.2; omega
    rw [ite_eq_right (by simp [h1])]
    simp [decFp]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [decFp]

/-! ### The tracked copy in the flattened model -/

variable (M : ModelPres)

theorem tOff_eq (j : Fin M.s) :
    tOff M.summands j = M.off j + cOff (M.S j) := by
  have e1 : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2
  simp only [tOff, e1, offM_eq]

omit hR in
/-- **The tracked copy read from the flattened coordinates.** -/
theorem Coord_sliceL_trk (v : FVec) (j : Fin M.s) :
    Coord R.p (M.S j) (V[(M.S j).a * (M.S j).b * (M.S j).field.deg]
        (sliceL v (tOff M.summands j) ((M.S j).a * (M.S j).b * (M.S j).field.deg))) =
      trkC (M.S j) (M.unflat (V[M.dim] v) j) := by
  rw [tOff_eq, cOff_eq]
  unfold trkC
  split_ifs with h
  · rw [unflat_snd (R := R) M v j]; rfl
  · rw [unflat_fst (R := R) M v j, Nat.add_zero]

/-- **A row placed on the tracked copy of a summand**: at that summand. -/
theorem unflat_padRow_self (hp : ∀ j, (M.S j).field.p = R.p) (j : Fin M.s) (u : FVec) :
    M.unflat (V[M.dim] (padRow (mdimS M.summands) (tOff M.summands j) (mS (M.S j)) u)) j =
      trkPut (M.S j) (Coord R.p (M.S j) (V[(M.S j).a * (M.S j).b * (M.S j).field.deg] u)) := by
  have hmd : mdimS M.summands = M.dim := mdimS_eq M
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  have hle := off_add_size_le M j
  have hmS : mS (M.S j) = (M.S j).a * (M.S j).b * (M.S j).field.deg := rfl
  rw [hmd, tOff_eq, hmS]
  unfold trkPut
  refine Prod.ext ?_ ?_
  · rw [unflat_fst (R := R) M _ j]
    split_ifs with h5
    · rw [cOff_eq, ite_eq_left h5, decVec_sliceL_padRow_disj (Or.inl (by rw [hmS]))]
      exact Coord_zero (hp _)
    · rw [cOff_eq, ite_eq_right h5, Nat.add_zero,
        decVec_sliceL_padRow_same (by rw [hsz] at hle; omega)]
  · rw [unflat_snd (R := R) M _ j]
    split_ifs with h5
    · rw [cOff_eq, ite_eq_left h5, hmS, decVec_sliceL_padRow_same (by rw [hsz] at hle; omega)]
    · rw [cOff_eq, ite_eq_right h5, Nat.add_zero, decVec_sliceL_padRow_disj (Or.inr le_rfl)]
      exact Coord_zero (hp _)

/-- **A row placed on the tracked copy of a summand**: elsewhere. -/
theorem unflat_padRow_ne (hp : ∀ j, (M.S j).field.p = R.p) (j : Fin M.s) (u : FVec) {j' : Fin M.s}
    (hj : j' ≠ j) :
    M.unflat (V[M.dim] (padRow (mdimS M.summands) (tOff M.summands j) (mS (M.S j)) u)) j' = 0 := by
  have hmd : mdimS M.summands = M.dim := mdimS_eq M
  have hsz : ∀ j : Fin M.s, (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) :=
    fun _ => rfl
  have hmS : mS (M.S j) = (M.S j).a * (M.S j).b * (M.S j).field.deg := rfl
  have hcs : cOff (M.S j) ≤ (M.S j).a * (M.S j).b * (M.S j).field.deg := by
    rw [cOff_eq]; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  rw [hmd, tOff_eq, hmS]
  have hdisj : ∀ o' m', o' + m' ≤ M.off j' + 2 * ((M.S j').a * (M.S j').b * (M.S j').field.deg) →
      M.off j' ≤ o' → (o' + m' ≤ M.off j + cOff (M.S j) ∨
        M.off j + cOff (M.S j) + (M.S j).a * (M.S j).b * (M.S j).field.deg ≤ o') := by
    intro o' m' h1 h2
    rcases lt_or_gt_of_ne (fun h => hj (Fin.ext h)) with h | h
    · have := off_disjoint M j'.2 h
      simp only [Fin.eta] at this
      rw [hsz] at this
      left; omega
    · have := off_disjoint M j.2 h
      simp only [Fin.eta] at this
      rw [hsz] at this
      right; omega
  refine Prod.ext ?_ ?_
  · rw [unflat_fst (R := R) M _ j', decVec_sliceL_padRow_disj (hdisj _ _ (by omega) le_rfl),
      Coord_zero (hp _)]; rfl
  · rw [unflat_snd (R := R) M _ j', decVec_sliceL_padRow_disj (hdisj _ _ (by omega) (by omega)),
      Coord_zero (hp _)]; rfl

end

end GroupIso.W10Shifts
