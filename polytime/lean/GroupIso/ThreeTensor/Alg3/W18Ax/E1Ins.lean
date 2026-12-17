import GroupIso.ThreeTensor.Alg3.W18Ax.E1Conc

/-!
# The layer `E1` in characteristic two: the insertion case

`ins_caseE`: for `Sp_{2m}(K)` (`m ≥ 3`, `2 = 0`), an invariant subspace `Y ≤ Zp` none of whose
vectors has a value at three letters of distinct classes lies in the image of `insE`: one short root
element shows `y(a, a, b) = 0`, another that `y(a, a', b) = μ(b)` does not depend on `a`, and a third
that `y(a, a, a') = μ(a)`; so `y = insE μ` (`zp_zero_of`).
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

section Ins

variable (h2 : (2 : K) = 0) (hm : 3 ≤ m) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
  (hYZ : Y ≤ Zp) (h0 : ∀ y ∈ Y, ∀ a b c, DistC a b c → y (a, b, c) = 0)
include h2 hm hY hYZ h0

omit h2 hYZ in
theorem insE_valsB {y : I3 (Lt m) → K} (hy : y ∈ Y) {a d : Lt m} (had : a.1 ≠ d.1) :
    y (a, a, d) = 0 := by
  obtain ⟨k, hk1, hk2⟩ := exists_third_cls hm a.1 d.1
  have hca : ((k, false) : Lt m).1 ≠ a.1 := hk1
  have hcd : ((k, false) : Lt m).1 ≠ d.1 := hk2
  have := h0 _ (Y.sub_mem (hY _ (isSp_xS hca) y hy) hy) (k, false) a d ⟨hca, hcd, had⟩
  rw [Pi.sub_apply, kr_xS_eval_B hca hcd had] at this
  simpa using this

omit hm hYZ in
theorem insE_valsRel {y : I3 (Lt m) → K} (hy : y ∈ Y) {a c b : Lt m} (hac : a.1 ≠ c.1)
    (hab : a.1 ≠ b.1) (hcb : c.1 ≠ b.1) : y (a, pt a, b) = y (c, pt c, b) := by
  have e := h0 _ (Y.sub_mem (hY _ (isSp_xS (Ne.symm hac)) y hy) hy) c (pt a) b
    ⟨Ne.symm hac, hcb, hab⟩
  rw [Pi.sub_apply, kr_xS_eval_a (Ne.symm hac) hcb hab, sg_two h2, sg_two h2,
    h0 y hy a (pt c) b ⟨hac, hab, hcb⟩] at e
  linear_combination e

omit hYZ in
theorem insE_valsMu {y : I3 (Lt m) → K} (hy : y ∈ Y) {a b : Lt m} (k : Fin m) (hk : k ≠ b.1)
    (hab : a.1 ≠ b.1) : y (a, pt a, b) = y ((k, false), (k, true), b) := by
  by_cases hak : a.1 = k
  · obtain ⟨d, hd1, hd2⟩ := exists_third_cls hm k b.1
    rw [insE_valsRel h2 hY h0 hy (c := (d, false)) (by rw [hak]; exact Ne.symm hd1) hab
      hd2]
    exact (insE_valsRel h2 hY h0 hy (a := (k, false)) (c := (d, false)) (Ne.symm hd1) hk
      hd2).symm
  · exact insE_valsRel h2 hY h0 hy (c := (k, false)) hak hab hk

theorem insE_valsC {y : I3 (Lt m) → K} (hy : y ∈ Y) {a b : Lt m} (hab : a.1 ≠ b.1) :
    y (b, a, pt a) = 0 := by
  have hp := mem_Tp.1 (hYZ hy).1
  have hc := (mem_ker_cyc.1 (hYZ hy).2) a (pt a) b
  have e2 : y (pt a, b, a) = y (a, pt a, b) := by
    rw [hp (pt a) a b]
    obtain ⟨d, hd1, hd2⟩ := exists_third_cls hm a.1 b.1
    have := insE_valsRel h2 hY h0 hy (a := pt a) (c := (d, false)) (Ne.symm hd1) hab hd2
    rw [pt_pt] at this
    rw [this, insE_valsRel h2 hY h0 hy (a := a) (c := (d, false)) (Ne.symm hd1) hab hd2]
  rw [e2] at hc
  linear_combination hc - y (a, pt a, b) * h2

theorem insE_valsE {y : I3 (Lt m) → K} (hy : y ∈ Y) (a : Lt m) (k : Fin m) (hk : k ≠ a.1) :
    y (a, a, pt a) = y ((k, false), (k, true), a) := by
  have hca : ((k, false) : Lt m).1 ≠ a.1 := hk
  set y' := kr (xS (k, false) a) (xS (k, false) a) (xS (k, false) a) *ᵥ y - y
  have hy' : y' ∈ Y := Y.sub_mem (hY _ (isSp_xS hca) y hy) hy
  have e := insE_valsC h2 hm hY hYZ h0 hy' (a := a) (b := (k, false)) (Ne.symm hca)
  simp only [y', Pi.sub_apply, kr_xS_eval_D hca, sg_two h2, one_mul] at e
  have hp := mem_Tp.1 (hYZ hy).1
  rw [insE_valsB hm hY h0 hy (a := a) (d := pt (k, false)) (Ne.symm hca),
    hp (k, false) (pt (k, false)) a] at e
  rw [pt_false] at e
  linear_combination e

/-- **The insertion case.** -/
theorem ins_caseE : Y ≤ LinearMap.range insE := by
  intro y hy
  choose kb hkb using fun b : Lt m => exists_other_cls (by omega : 2 ≤ m) b.1
  set μ : Lt m → K := fun b => y ((kb b, false), (kb b, true), b)
  refine ⟨μ, ?_⟩
  have hjm : ∀ a, (Jm : Matrix (Lt m) (Lt m) K) a (pt a) = 1 := fun a => by
    simp [Jm_apply, sg_two h2]
  have hdiff : insE μ - y = 0 := by
    refine zp_zero_of h2 (Submodule.sub_mem _ (insE_mem μ) (hYZ hy)) (fun a b c hD => ?_)
      (fun a d had => ?_) (fun a d had => ?_) (fun a => ?_)
    · rw [Pi.sub_apply, h0 y hy a b c hD, insE_apply, Jm_ne hD.1, Jm_ne hD.2.1]; ring
    · rw [Pi.sub_apply, insE_valsB hm hY h0 hy had, insE_apply, Jm_diag, Jm_ne had]; ring
    · rw [Pi.sub_apply, insE_valsMu h2 hm hY h0 hy (kb d) (hkb d) had, insE_apply, hjm,
        Jm_ne had]
      simp [μ]
    · rw [Pi.sub_apply, insE_valsE h2 hm hY hYZ h0 hy a (kb a) (hkb a), insE_apply, Jm_diag, hjm]
      simp [μ]
  exact sub_eq_zero.1 hdiff

end Ins

end GroupIso.W18Ax
