import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Main

/-!
# The balanced one-pair pattern: the dispatch

The algorithm of the balanced one-pair pattern of `tensor:affine-reduction`
from an algorithm `algO` for the inputs whose source and target both lie outside the explicitly
tested domain (`W17Bal.bal_outside`):

* `inOmA`, `extA`: the test of the domain and the output of `W17Bal.extI` for the unpaired
  argument (the unique `i` with `B_i ≠ 0`);
* `balWith C algO`: the output of the explicitly tested domain when the source lies in it
  (`W17Bal.extI_ok`), emptiness when only the target lies in it (`W17Bal.emptyExt_ok`), and
  `algO` otherwise;
* `balWith_ok`: `balWith C algO` meets `W16Pair.ExtOK` when `algO` does on the inputs outside the
  domain.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (lcC1 tCall)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Pair (ExtOut ExtOK pairB balB onePairB unbalB)

/-- **The test of the domain** for the unpaired argument. -/
noncomputable def inOmA (C : ℕ) (I : QTMTInst) (t : FVec) : Bool :=
  if pairB C I 0 then inOm C I 0 t else if pairB C I 1 then inOm C I 1 t else inOm C I 2 t

/-- **The output of the explicitly tested domain** for the unpaired argument. -/
noncomputable def extA (C : ℕ) (g : CallSt) : ExtOut :=
  if pairB C g.1 0 then extI C 0 g else if pairB C g.1 1 then extI C 1 g else extI C 2 g

/-- **The balanced one-pair pattern from `algO`** (`tensor:affine-reduction`). -/
noncomputable def balWith (C : ℕ) (algO : CallSt → ExtOut) (g : CallSt) : ExtOut :=
  if inOmA C g.1 g.1.x then extA C g else if inOmA C g.1 g.1.y then emptyExt else algO g

/-- In the balanced one-pair pattern, the unpaired argument `i` is the unique one with `B_i ≠ 0`,
and the dispatch selects it. -/
theorem balB_unique {C : ℕ} {g : CallSt} (hb : balB C g.1 = true) :
    ∃ i < 3, pairB C g.1 i = true ∧ (∀ i' < 3, i' ≠ i → pairB C g.1 i' = false) ∧
      (∀ t, inOmA C g.1 t = inOm C g.1 i t) ∧ extA C g = extI C i g := by
  have h1 : onePairB C g.1 = true := by
    unfold balB at hb; simp only [Bool.and_eq_true] at hb; exact hb.1
  unfold onePairB at h1
  have key : (pairB C g.1 0 = true ∧ pairB C g.1 1 = false ∧ pairB C g.1 2 = false) ∨
      (pairB C g.1 0 = false ∧ pairB C g.1 1 = true ∧ pairB C g.1 2 = false) ∨
      (pairB C g.1 0 = false ∧ pairB C g.1 1 = false ∧ pairB C g.1 2 = true) := by
    revert h1
    cases pairB C g.1 0 <;> cases pairB C g.1 1 <;> cases pairB C g.1 2 <;> decide
  rcases key with ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩
  · exact ⟨0, by norm_num, h0, fun i' hi' hne => by interval_cases i' <;> simp_all,
      fun t => by simp [inOmA, h0], by simp [extA, h0]⟩
  · exact ⟨1, by norm_num, h1', fun i' hi' hne => by interval_cases i' <;> simp_all,
      fun t => by simp [inOmA, h0, h1'], by simp [extA, h0, h1']⟩
  · exact ⟨2, by norm_num, h2, fun i' hi' hne => by interval_cases i' <;> simp_all,
      fun t => by simp [inOmA, h0, h1'], by simp [extA, h0, h1']⟩

/-- **The balanced one-pair pattern is correct** when `algO` is correct on the inputs whose source
and target lie outside the explicitly tested domain. -/
theorem balWith_ok {C : ℕ} (hC : lcC1 ≤ C) {algO : CallSt → ExtOut} {R : TRoot} {f : CallSt}
    (hf : G7Hyp R C f) (hb : balB C (tCall C f).1 = true)
    (hO : inOmA C (tCall C f).1 (tCall C f).1.x = false →
      inOmA C (tCall C f).1 (tCall C f).1.y = false → ExtOK R C f (algO (tCall C f))) :
    ExtOK R C f (balWith C algO (tCall C f)) := by
  obtain ⟨i, hi, hpi, hpo, hin, hext⟩ := balB_unique hb
  unfold balWith
  by_cases hx : inOmA C (tCall C f).1 (tCall C f).1.x = true
  · rw [ite_eq_left hx, hext]
    exact extI_ok hC hf hi hpi hpo (by rw [← hin]; exact hx)
  · rw [ite_eq_right hx]
    by_cases hy : inOmA C (tCall C f).1 (tCall C f).1.y = true
    · rw [ite_eq_left hy]
      exact emptyExt_ok hC hf hi hpi hpo (by rw [← hin]; simpa using hx) (by rw [← hin]; exact hy)
    · rw [ite_eq_right hy]
      exact hO (by simpa using hx) (by simpa using hy)

end GroupIso.W17Bal
