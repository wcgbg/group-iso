import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GAlg
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupExit

/-!
# The mixed general-linear pattern: the emptiness exit of the projected tuple tests

The first exit of the tuple tests in the mixed general-linear pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`: "For the self-dual and mixed general-linear patterns, use the projected
operators constructed above ... test every tuple of at most three marks for each tensor. The
existence of a tuple without a sufficiently large field quotient is invariant under the group
action and pairing translations. If precisely one tensor has such a tuple, return emptiness"),
with the marks `(x, φ)` of `tensor:mixed-general-linear-pattern` (`TTI2/Deep/W21PGL/GMath.lean`), on the comparison
`W9Deep.tCall C f` of a call `f` on which Step G7 runs. This is `TTI2/Deep/W18Paired/TupExit.lean`
for these marks.

* `FailMG`: some orientation `i` with `B_i ≠ 0` has a failing triple of admissible marks of its
  shape (`W21PGL.TFailG`); `failMG_act`, `failMG_add`: it is invariant (`W21PGL.tFailG_act`,
  `W21PGL.tFailG_addJ`);
* `tupMG_iff`: the listed test `W21PGL.tupMG` decides `FailMG`;
* `tupMGEmpty_ok`: if the tests of the source and the target differ, emptiness meets
  `W16Pair.ExtOK`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Pair (ExtOut ExtOK pairB)
open GroupIso.W17Bal (Ten slcN slcN_L D_eq slcN_add Setting emptyExt emptyExt_of_post needT)
open GroupIso.W18Paired (jSl nZ jSl_act jSpan_split sum3_split inJ_of_jZ Oth othSub oth_of_jZ
  empty_inv setup_all)

section Call

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact g.1.field.p.Prime]

/-- **Some orientation with `B_i ≠ 0` has a failing triple of admissible marks.** -/
def FailMG (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p))
    (C : ℕ) (t : Fin g.1.D → ZMod g.1.field.p) : Prop :=
  ∃ i < 3, pairB C g.1 i = true ∧ TFailG (oG C g.1 i) (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
    (jSl C g i (othJ i)) (nZ C g i) (needT C g.1 i) (slcN g.1.d i t)

variable {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hg : TInv R g) (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
  (hirr : ∀ k < 3, IrredArg g k)
  (hS : ∀ i < 3, pairB C g.1 i = true → Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C g i))
include hg hC hρ hirr hS

/-- **A failing triple is invariant under the action.** -/
theorem failMG_act (h : g.1.H) (u : Fin g.1.D → ZMod g.1.field.p) :
    FailMG ρ C (g.1.L ρ h *ᵥ u) ↔ FailMG ρ C u := by
  refine exists_congr fun i => and_congr_right fun hi => and_congr_right fun hp => ?_
  have hJl : ∀ h, ∀ T ∈ jSl C g i (othL i),
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othL i) :=
    fun h T hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othL_lt' i) h hT
  have hJj : ∀ h, ∀ T ∈ jSl C g i (othJ i),
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othJ i) :=
    fun h T hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othJ_lt' i) h hT
  rw [slcN_L hg.shape hi ρ h u]
  exact tFailG_act hJl hJj (hS i hi hp) h _

/-- **A failing triple is invariant under `J(Z)`.** -/
theorem failMG_add (u j : Fin g.1.D → ZMod g.1.field.p) (hj : j ∈ jSpan C g) :
    FailMG ρ C (u + j) ↔ FailMG ρ C u := by
  obtain ⟨J, hJ, rfl⟩ := jSpan_split hj
  refine exists_congr fun i => and_congr_right fun hi => and_congr_right fun hp => ?_
  have e : slcN g.1.d i (u + (J 0 + J 1 + J 2)) =
      slcN g.1.d i u + (slcN g.1.d i (J i) + slcN g.1.d i (J (othJ i) + J (othL i))) := by
    rw [sum3_split hi J, slcN_add, slcN_add]
  have h₁ := inJ_of_jZ hg hC hρ hirr hi (hJ i hi)
  have h₂ : Oth (jSl C g i (othL i)) (jSl C g i (othJ i))
      (slcN g.1.d i (J (othJ i) + J (othL i))) := by
    rw [slcN_add]
    have hj' := GroupIso.W16Jz.othJ_lt' i
    have hl := GroupIso.W16Jz.othL_lt' i
    exact (othSub _ _).add_mem
      (oth_of_jZ hi hj' (by interval_cases i <;> simp [othJ]) (hJ _ hj'))
      (oth_of_jZ hi hl (by interval_cases i <;> simp [othL]) (hJ _ hl))
  rw [e]
  exact tFailG_addJ (hS i hi hp) ⟨_, _, h₁, h₂, rfl⟩

/-- **The listed test decides `FailMG`.** -/
theorem tupMG_iff (t : FVec) :
    tupMG C g.1 t = true ↔ FailMG ρ C (decVec (decFp g.1.field.p) g.1.D t) := by
  have key : ∀ i < 3, ((pairB C g.1 i && tupPG C g.1 i (oG C g.1 i) t) = true ↔
      (pairB C g.1 i = true ∧ TFailG (oG C g.1 i) (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
        (jSl C g i (othJ i)) (nZ C g i) (needT C g.1 i)
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)))) := by
    intro i hi
    rw [Bool.and_eq_true]
    exact and_congr_right fun hp => tupPG_iff hg hi hC hρ hirr (hS i hi hp) t
  rw [tupMG, Bool.or_eq_true, Bool.or_eq_true, key 0 (by norm_num), key 1 (by norm_num),
    key 2 (by norm_num)]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
  · rintro ⟨i, hi, h⟩
    interval_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end Call

/-- **Exactly one tensor has a failing triple**: emptiness (`tensor:affine-reduction`). -/
theorem tupMGEmpty_ok {R : TRoot} {C : ℕ} {f : CallSt} (hC : lcC1 ≤ C) (hf : G7Hyp R C f)
    (hne : tupMG C (tCall C f).1 (tCall C f).1.x ≠ tupMG C (tCall C f).1 (tCall C f).1.y) :
    ExtOK R C f emptyExt := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup_all hC hf
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  refine emptyExt_of_post (empty_inv hg hρ (FailMG ρ C) (failMG_act hg hC hρ hirr hS)
    (failMG_add hg hC hρ hirr hS) (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h) ?_)
  rw [← tupMG_iff hg hC hρ hirr hS, ← tupMG_iff hg hC hρ hirr hS]
  revert hne
  cases tupMG C (tCall C f).1 (tCall C f).1.x <;>
    cases tupMG C (tCall C f).1 (tCall C f).1.y <;> simp

end GroupIso.W21PGL
