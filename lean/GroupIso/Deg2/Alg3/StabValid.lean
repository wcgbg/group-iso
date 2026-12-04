import GroupIso.Deg2.Alg3.StabMask
import GroupIso.Deg2.Alg.Size

/-!
# The set stabilizer of step R3(b): the setwise transporter instances

`rewrite:step-evaluate` with `group:small-subset`. The instances `ssI r f B` of the
setwise transporter from the first `⌊b_i/2⌋` labels of `I_i` to the label indices `B`:

* `exists_actOK`: the action `φ` of `H` on the label indices takes the computed values on the
  generators (`SmallSubsetInst.ActOK`);
* `two_pow_le_capOf`: `2^{b_j} ≤ capOf f` (from `b_j ≤ κ d + 1` and `p^{rκd} ≤ budget`);
* `ssI_valid`: the instances are valid for every duplicate-free `B ⊆ I_i` of size `⌊b_i/2⌋`.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.SmallSubsetAlg

/-- The setwise transporter instance of `ssIn`. -/
def ssI (r : ℕ) (f : CallSt) (B : List ℕ) : SmallSubsetInst :=
  SmallSubsetInst.equivTuple.symm (ssIn r f B)

variable {R : RootPar} {f : CallSt} (hf : Pre f R) {r : ℕ} (hr : 0 < r)
include hf

theorem cpOf_eq : cpOf f = R.p := pOf_eq hf

include hr

omit hf in
theorem mem_lblOf (l : ℕ × ℕ) : l ∈ lblOf r f ↔ l ∈ lblSet f (selPos r f) := by
  rw [lblOf_eq f hr, mem_lbl]

omit hf in
theorem lblOf_nodup : (lblOf r f).Nodup := by rw [lblOf_eq f hr]; exact lbl_nodup f _

omit hf in
theorem length_lblOf : (lblOf r f).length = bAt f (selPos r f) := by
  rw [lblOf_eq f hr, length_lbl]

/-- **The action on label indices takes the computed values on the generators**
(`transport:factors-selected-summands-call`, `rewrite:step-evaluate`). -/
theorem exists_actOK {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ φ : f.1.H →* Equiv.Perm (Fin (lblOf r f).length),
      (∀ h (t : Fin (lblOf r f).length),
        (lblOf r f)[(φ h t : ℕ)] = lact R.p ρ h (lblOf r f)[(t : ℕ)]) ∧
      ∀ B, (ssI r f B).ActOK φ := by
  obtain ⟨φ, hφ⟩ := exists_act hf hρ (mem_lblOf hr) (lblOf_nodup hr)
  refine ⟨φ, hφ, fun B s hs σ hσ => ?_⟩
  have hs' : s < f.1.reps.length := by rw [hf.valid.reps_len]; exact hs
  have hget : (ssI r f B).lamGens.getD s [] = genPerm R.p (nOf f) (dimsOf f) (f.1.reps.getD s [])
      f.2.2.1 ((lblOf r f).map Prod.fst) ((lblOf r f).map Prod.snd) := by
    show (lamOf r f).getD s [] = _
    unfold lamOf
    rw [List.getD_eq_getElem _ _ (by simpa [repsOf] using hs'), List.getElem_map, cpOf_eq hf,
      List.getD_eq_getElem _ _ hs']
    rfl
  refine ⟨by rw [hget, length_genPerm]; rfl, fun t => ?_⟩
  rw [hget, genPerm_spec hf hρ (mem_lblOf hr) (lblOf_nodup hr) hs hσ t.2]
  have := hφ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hs) hσ⟩ t
  exact (congrArg (fun l => List.idxOf l (lblOf r f)) this).symm.trans
    (List.Nodup.idxOf_getElem (lblOf_nodup hr) _ _)

omit hr in
theorem bAt_le (j : ℕ) : bAt f j ≤ R.kap * R.d + 1 := by
  classical
  have := sum_used_le hf j
  unfold bAt
  split_ifs <;> omega

omit hr in
/-- `2^{b_j} ≤ capOf f`: `b_j ≤ κ d + 1` and `2^{κ d} ≤ p^{r κ d} ≤ budget`. -/
theorem two_pow_le_capOf (hB : R.Bounds) (hr1 : 1 ≤ R.r) (j : ℕ) : 2 ^ bAt f j ≤ capOf f := by
  have h1 : 2 ^ bAt f j ≤ 2 ^ (R.kap * R.d + 1) := Nat.pow_le_pow_right (by norm_num) (bAt_le hf j)
  have h2 : 2 ^ (R.kap * R.d) ≤ R.p ^ (R.kap * R.d) := Nat.pow_le_pow_left hB.two_le_p _
  have h3 : R.p ^ (R.kap * R.d) ≤ R.p ^ (R.r * R.kap * R.d) := by
    refine Nat.pow_le_pow_right (by have := hB.two_le_p; omega) ?_
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hr1
  have h4 := hB.pd_fb
  have h5 : budOf f = R.fb := hf.budget
  unfold capOf
  rw [pow_succ] at h1
  omega

/-- **The setwise transporter instances are valid** (`group:small-subset`) for every
duplicate-free `B` of label indices of size `⌊b_i/2⌋`. -/
theorem ssI_valid {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) (hB : R.Bounds) (hr1 : 1 ≤ R.r) {B : List ℕ} (hBnd : B.Nodup)
    (hBsub : ∀ x ∈ B, x < (lblOf r f).length) (hBlen : B.length = (lblOf r f).length / 2) :
    (ssI r f B).Valid := by
  obtain ⟨φ, -, hφ⟩ := exists_actOK hf hr hρ
  have hcap := two_pow_le_capOf hf hB hr1 (selPos r f)
  rw [← length_lblOf hr] at hcap
  refine ⟨hf.valid.perms, ?_, ⟨φ, hφ B⟩, ⟨List.nodup_range, hBnd⟩, fun x hx => ?_, ?_, ?_⟩
  · show (lamOf r f).length = f.1.gens.length
    unfold lamOf; rw [List.length_map]; exact hf.valid.reps_len
  · rcases List.mem_append.1 hx with hx | hx
    · have := List.mem_range.1 hx
      show x < (lblOf r f).length
      have : (lblOf r f).length / 2 ≤ (lblOf r f).length := Nat.div_le_self _ _
      change x < (lblOf r f).length / 2 at *
      omega
    · exact hBsub x hx
  · show (List.range ((lblOf r f).length / 2)).length = B.length
    rw [List.length_range, hBlen]
  · show 2 ^ (List.range ((lblOf r f).length / 2)).length ≤ capOf f
    rw [List.length_range]
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans hcap

end GroupIso.Deg2.Alg3.Stab
