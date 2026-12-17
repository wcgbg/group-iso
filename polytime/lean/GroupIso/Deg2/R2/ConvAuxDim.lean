import GroupIso.Deg2.Alg.State

/-!
# The dimension of the auxiliary modules, by parent classes

`quadratic:presentation-invariants`, `transport:charge-conversion-dimension-it-removes` (the dimension budget). The total dimension `auxDim` of the
distinct auxiliary modules of a call (`Deg2/Alg/State.lean`) sums, over the parents `ν`, the
largest selected part with parent `ν`. This file gives the elementary estimates used for the
dimension budget of the conversion (`subst_dimBudget`, `Deg2/R2/ConvSubstMain.lean`):

* `classSup s par d`: for a finite set `s` of modules with parents `par` and dimensions `d`, the
  sum over the parent classes of the largest dimension in the class; `auxDim_eq_classSup`:
  `auxDim` is `classSup` of the auxiliary modules;
* `classSup_congr`, `classSup_comp`: it depends only on the values on `s`, and an injective
  renaming of the parents does not change it;
* `classSup_union_le`, `classSup_le_sum`: it is subadditive in `s`, and at most the sum of the
  dimensions.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg

/-- The sum, over the classes of `par` on `s`, of the largest value of `d` in the class. -/
def classSup (s : Finset ℕ) (par d : ℕ → ℕ) : ℕ :=
  ∑ ν ∈ s.image par, (s.filter fun i => par i = ν).sup d

theorem classSup_congr {s : Finset ℕ} {par par' d d' : ℕ → ℕ} (hp : ∀ i ∈ s, par i = par' i)
    (hd : ∀ i ∈ s, d i = d' i) : classSup s par d = classSup s par' d' := by
  unfold classSup
  rw [Finset.image_congr (fun i hi => hp i hi)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.filter_congr (fun i hi => by rw [hp i hi])]
  exact Finset.sup_congr rfl fun i hi => hd i (Finset.mem_filter.1 hi).1

/-- An injective renaming of the parents does not change `classSup`. -/
theorem classSup_comp {s : Finset ℕ} {par d : ℕ → ℕ} {σ : ℕ → ℕ}
    (hσ : ∀ i ∈ s, ∀ j ∈ s, σ (par i) = σ (par j) → par i = par j) :
    classSup s (fun i => σ (par i)) d = classSup s par d := by
  unfold classSup
  have e : s.image (fun i => σ (par i)) = (s.image par).image σ := by
    rw [Finset.image_image]; rfl
  rw [e, Finset.sum_image]
  · refine Finset.sum_congr rfl fun ν hν => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hν
    rw [Finset.filter_congr (fun i hi => ⟨hσ i hi j hj, fun h => by rw [h]⟩)]
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact hσ i hi j hj hxy

/-- Adding values outside the parents of `s` does not change the sum. -/
theorem classSup_eq_sum_of_subset {s : Finset ℕ} {par d : ℕ → ℕ} {t : Finset ℕ}
    (h : s.image par ⊆ t) :
    classSup s par d = ∑ ν ∈ t, (s.filter fun i => par i = ν).sup d := by
  unfold classSup
  refine Finset.sum_subset h fun ν _ hν => ?_
  have e : (s.filter fun i => par i = ν) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i hi h => hν (Finset.mem_image.2 ⟨i, hi, h⟩)
  rw [e, Finset.sup_empty]
  rfl

/-- `classSup` is subadditive. -/
theorem classSup_union_le (s t : Finset ℕ) (par d : ℕ → ℕ) :
    classSup (s ∪ t) par d ≤ classSup s par d + classSup t par d := by
  rw [classSup_eq_sum_of_subset (s := s) (t := (s ∪ t).image par)
      (Finset.image_subset_image Finset.subset_union_left),
    classSup_eq_sum_of_subset (s := t) (t := (s ∪ t).image par)
      (Finset.image_subset_image Finset.subset_union_right), ← Finset.sum_add_distrib]
  unfold classSup
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [Finset.filter_union, Finset.sup_union]
  exact sup_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- `classSup` is at most the sum of the values. -/
theorem classSup_le_sum (s : Finset ℕ) (par d : ℕ → ℕ) : classSup s par d ≤ ∑ i ∈ s, d i := by
  unfold classSup
  rw [← Finset.sum_fiberwise_of_maps_to (g := par) (t := s.image par)
    (fun i hi => Finset.mem_image_of_mem par hi)]
  refine Finset.sum_le_sum fun ν _ => ?_
  exact Finset.sup_le fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

/-- `auxDim` is `classSup` of the auxiliary modules. -/
theorem auxDim_eq_classSup (f : CallSt) :
    auxDim f = classSup ((Finset.range (nmod f)).filter fun i => kindOf f i = 1) (parentOf f)
      f.1.d := by
  rw [classSup_eq_sum_of_subset (t := (Finset.range (nmod f)).image (parentOf f))
    (Finset.image_subset_image (Finset.filter_subset _ _))]
  unfold auxDim
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.filter_filter]

end GroupIso.Deg2.W3Convert
