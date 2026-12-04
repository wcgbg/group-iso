import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Math
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Bridge

/-!
# The patterns with at least two pairs: the slices of the calls of Step G7

The setting of `W18Paired.Math` on the comparison `g = W9Deep.tCall C f` of a call `f` on which
Step G7 runs (`W12G7.G7Hyp`), for a paired argument pair `(j, l)` (`B_i ≠ 0`, `{i, j, l} =
{0, 1, 2}`, `j = W9Deep.othJ i`, `l = W9Deep.othL i`), with slices along `i`
(`tensor:pairing-coordinate-formulas`(i), (ii), `tensor:pairing-coordinate-formulas`; `J(Z)`, `tensor:pairing-map-its-parameters`):

* `jZ C g i'`: the span of the listed insertions `κ_{i'}(e_a ⊗ η)`, `η ∈ B_{i'}`;
  `jSl C g i i'`: their slices along `i`;
* `jZ_inv`, `jSl_act`: they are preserved by the action (`tensor:pairing-map-its-parameters`);
* `inJ2_of_jSpan`: `J(Z)` lies in the pairing submodule of `W18Paired.Math`, with main part the
  insertions at `i` (slices in `B_i`) and the other pairs `jSl C g i l` and `jSl C g i j`;
* `jSpan_of_inJ`: conversely, a vector whose slices are invariant pairings lies in `J(Z)`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL insV jPart jBasis bSp lcC1)
open GroupIso.W10Deep (jSpan L_insV_mem0 L_insV_mem1 L_insV_mem2 bSp_inv)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (IrrOn pairSp commSub)
open GroupIso.W17Bal (Ten act slcN unslcN slcN_L D_eq slcN_add slcN_smul InJ slcN_insV vmat_mem
  unslcN_single unslcN_slcN unslcL)

/-- **The span of the insertions** `κ_{i'}(e_a ⊗ η)`, `η` in the listed basis of `B_{i'}`. -/
noncomputable def jZ (C : ℕ) (g : CallSt) (i' : ℕ) :
    Submodule (ZMod g.1.field.p) (Fin g.1.D → ZMod g.1.field.p) :=
  spanVecs (decFp g.1.field.p) g.1.D (jPart C g.1 i')

/-- **The slices along `i` of the insertions at `i'`.** -/
def jSl (C : ℕ) (g : CallSt) [Fact g.1.field.p.Prime] (i i' : ℕ) :
    Set (Ten (ZMod g.1.field.p) (g.1.d i) (g.1.d (othJ i)) (g.1.d (othL i))) :=
  {T | ∃ t ∈ jZ C g i', T = slcN g.1.d i t}

theorem slcN_zero {K : Type*} [Field K] {d : ℕ → ℕ} {i n : ℕ} :
    slcN (K := K) d i (0 : Fin n → K) = 0 := by
  have := slcN_smul (K := K) (d := d) (i := i) 0 (0 : Fin n → K)
  rwa [zero_smul, zero_smul] at this

theorem other_cases {i i' : ℕ} (hi : i < 3) (hi' : i' < 3) (hne : i' ≠ i) :
    i' = othJ i ∨ i' = othL i := by
  interval_cases i <;> interval_cases i' <;> simp_all [othJ, othL]

variable {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) (hC : lcC1 ≤ C) [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
include hg hC hρ hirr

/-- **The insertions at `i'` are preserved by the action** (as `W10Deep.jSpan_inv`). -/
theorem jZ_inv {i' : ℕ} (hi' : i' < 3) (h : g.1.H) {t : Fin g.1.D → ZMod g.1.field.p}
    (ht : t ∈ jZ C g i') : g.1.L ρ h *ᵥ t ∈ jZ C g i' := by
  have hle : (jZ C g i').map (Matrix.toLin' (g.1.L ρ h)) ≤ jZ C g i' := by
    rw [Submodule.map_le_iff_le_comap, jZ, spanVecs, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply]
    obtain ⟨η, hη, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    interval_cases i'
    · exact L_insV_mem0 hg.shape ρ h (List.mem_range.1 ha) η (bSp C g.1 1 2)
        (bSp_inv hg hC hρ hirr (j := 1) (l := 2) (by norm_num) (by norm_num) h
          (Submodule.subset_span ⟨η, hη, rfl⟩))
    · exact L_insV_mem1 hg.shape ρ h (List.mem_range.1 ha) η (bSp C g.1 0 2)
        (bSp_inv hg hC hρ hirr (j := 0) (l := 2) (by norm_num) (by norm_num) h
          (Submodule.subset_span ⟨η, hη, rfl⟩))
    · exact L_insV_mem2 hg.shape ρ h (List.mem_range.1 ha) η (bSp C g.1 0 1)
        (bSp_inv hg hC hρ hirr (j := 0) (l := 1) (by norm_num) (by norm_num) h
          (Submodule.subset_span ⟨η, hη, rfl⟩))
  exact hle ⟨t, ht, rfl⟩

/-- **The slices of the insertions at `i'` are preserved by the action.** -/
theorem jSl_act {i i' : ℕ} (hi : i < 3) (hi' : i' < 3) (h : g.1.H)
    {T : Ten (ZMod g.1.field.p) (g.1.d i) (g.1.d (othJ i)) (g.1.d (othL i))}
    (hT : T ∈ jSl C g i i') : act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i i' := by
  obtain ⟨t, ht, rfl⟩ := hT
  exact ⟨_, jZ_inv hg hC hρ hirr hi' h ht, (slcN_L hg.shape hi ρ h t).symm⟩

/-- **`J(Z)` lies in the pairing submodule with the other pairs**: its slices along `i` are an
element with invariant pairings as slices (the insertions at `i`) plus slices of insertions at
`j` and `l`. -/
theorem inJ2_of_jSpan {i : ℕ} (hi : i < 3) {t : Fin g.1.D → ZMod g.1.field.p}
    (ht : t ∈ jSpan C g) :
    InJ2 (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (slcN g.1.d i t) := by
  have hD : g.1.D = g.1.d 0 * g.1.d 1 * g.1.d 2 := D_eq hg.shape
  refine Submodule.span_induction (p := fun t _ => InJ2 (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ)
    (jSl C g i (othL i)) (jSl C g i (othJ i)) (slcN g.1.d i t)) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨v, hv, rfl⟩
    have hpart : ∃ i' < 3, v ∈ jPart C g.1 i' := by
      simp only [jBasis, List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · exact ⟨0, by norm_num, hv⟩
      · exact ⟨1, by norm_num, hv⟩
      · exact ⟨2, by norm_num, hv⟩
    obtain ⟨i', hi', hv'⟩ := hpart
    have hvZ : decVec (decFp g.1.field.p) g.1.D v ∈ jZ C g i' :=
      Submodule.subset_span ⟨v, hv', rfl⟩
    by_cases hii : i' = i
    · subst hii
      refine ⟨_, 0, fun k => ?_, (othSub _ _).zero_mem, (add_zero _).symm⟩
      obtain ⟨η, hη, hv''⟩ := List.mem_flatMap.1 hv'
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv''
      rw [slcN_insV hD hi η k]
      split_ifs
      · exact vmat_mem hg hC hρ hirr hη
      · exact Submodule.zero_mem _
    · rcases other_cases hi hi' hii with e | e
      · subst e
        exact ⟨0, _, fun k => Submodule.zero_mem _, oth_of_j ⟨_, hvZ, rfl⟩, (zero_add _).symm⟩
      · subst e
        exact ⟨0, _, fun k => Submodule.zero_mem _, oth_of_l ⟨_, hvZ, rfl⟩, (zero_add _).symm⟩
  · exact ⟨0, 0, fun k => Submodule.zero_mem _, (othSub _ _).zero_mem, by
      rw [slcN_zero, add_zero]⟩
  · rintro x y - - ⟨a₁, a₂, ha₁, ha₂, ea⟩ ⟨b₁, b₂, hb₁, hb₂, eb⟩
    refine ⟨a₁ + b₁, a₂ + b₂, fun k => Submodule.add_mem _ (ha₁ k) (hb₁ k),
      (othSub _ _).add_mem ha₂ hb₂, ?_⟩
    rw [slcN_add, ea, eb]; abel
  · rintro c x - ⟨a₁, a₂, ha₁, ha₂, ea⟩
    refine ⟨c • a₁, c • a₂, fun k => Submodule.smul_mem _ c (ha₁ k),
      (othSub _ _).smul_mem c ha₂, ?_⟩
    rw [slcN_smul, ea, smul_add]

/-- **A vector whose slices along `i` are invariant pairings lies in `J(Z)`** (`tensor:pairing-map-its-parameters`). -/
theorem jSpan_of_inJ {i : ℕ} (hi : i < 3) (t : Fin g.1.D → ZMod g.1.field.p)
    (hT : InJ (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ) (slcN g.1.d i t)) : t ∈ jSpan C g := by
  have hD : g.1.D = g.1.d 0 * g.1.d 1 * g.1.d 2 := D_eq hg.shape
  rw [← unslcN_slcN hi hD t]
  have hsum : slcN g.1.d i t = ∑ k, Pi.single k (slcN g.1.d i t k) :=
    (Finset.univ_sum_single _).symm
  rw [hsum, show unslcN g.1.d i g.1.D (∑ k, Pi.single k (slcN g.1.d i t k)) =
    unslcL g.1.d i g.1.D (∑ k, Pi.single k (slcN g.1.d i t k)) from rfl, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have key : ∀ η' ∈ spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
      (bSp C g.1 (othJ i) (othL i)), unslcL g.1.d i g.1.D (Pi.single k (vmat η')) ∈ jSpan C g := by
    intro η' hη'
    refine Submodule.span_induction (fun w hw => ?_) ?_ (fun x y _ _ hx hy => ?_)
      (fun c x _ hx => ?_) hη'
    · obtain ⟨η, hη, rfl⟩ := hw
      show unslcN _ _ _ _ ∈ _
      rw [unslcN_single hD hi η k]
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      simp only [jBasis, List.mem_append]
      have hm : insV g.1 i k η ∈ jPart C g.1 i :=
        List.mem_flatMap.2 ⟨η, hη, List.mem_map.2 ⟨k, List.mem_range.2 k.2, rfl⟩⟩
      interval_cases i
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hm
    · rw [map_zero, Pi.single_zero, map_zero]; exact Submodule.zero_mem _
    · rw [map_add, Pi.single_add, map_add]; exact Submodule.add_mem _ hx hy
    · rw [map_smul, Pi.single_smul, map_smul]; exact Submodule.smul_mem _ _ hx
  have hk := hT k
  have e : vmat (vmat.symm (slcN g.1.d i t k)) = slcN g.1.d i t k :=
    LinearEquiv.apply_symm_apply _ _
  rw [← e]
  refine key _ ((GroupIso.W16Jz.span_bB hg hC hρ hirr i _).2 ?_)
  rw [e]; exact hk

end GroupIso.W18Paired
