import GroupIso.MTC.Leaves.W8.FormInst
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# Instances of the isometry problem: projections in polynomial time

The fields of a `HermInst` (`FormInst.lean`) are computable in polynomial time from its encoding,
and the instance with the two forms exchanged (`swapB`) is computable in polynomial time.
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM

/-- The instance with the two forms exchanged. -/
def swapB (x : HermInst) : HermInst := ⟨x.p, x.poly, x.r, x.sig, x.B', x.B⟩

theorem HermInst.equivTuple_polyTime :
    ComputableInPolyTime HermInst.equivTuple HermInst.enc HermInst.encTuple :=
  ComputableInPolyTime.of_eq fun _ => by rw [HermInst.enc, encOfEquiv_apply]

theorem HermInst.equivTuple_symm_polyTime :
    ComputableInPolyTime HermInst.equivTuple.symm HermInst.encTuple HermInst.enc :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [HermInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

section Proj

variable {γ : Type} {enc : γ ↪ List Bool} {X : γ → HermInst}
  (hX : ComputableInPolyTime X enc HermInst.enc)
include hX

theorem hp_polyTime : ComputableInPolyTime (fun c => (X c).p) enc encUnary :=
  (ComputableInPolyTime.fst _ _).comp (HermInst.equivTuple_polyTime.comp hX)

theorem hpoly_polyTime : ComputableInPolyTime (fun c => (X c).poly) enc (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (HermInst.equivTuple_polyTime.comp hX))

theorem hr_polyTime : ComputableInPolyTime (fun c => (X c).r) enc encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (HermInst.equivTuple_polyTime.comp hX)))

theorem hsig_polyTime : ComputableInPolyTime (fun c => (X c).sig) enc QTMTInst.encFVec :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (HermInst.equivTuple_polyTime.comp hX))))

theorem hB_polyTime : ComputableInPolyTime (fun c => (X c).B) enc QTMTInst.encFMat :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (HermInst.equivTuple_polyTime.comp hX)))))

theorem hB'_polyTime : ComputableInPolyTime (fun c => (X c).B') enc QTMTInst.encFMat :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (HermInst.equivTuple_polyTime.comp hX)))))

end Proj

theorem swapB_polyTime : ComputableInPolyTime swapB HermInst.enc HermInst.enc := by
  have hX : ComputableInPolyTime (fun x : HermInst => x) HermInst.enc HermInst.enc :=
    ComputableInPolyTime.id'
  have e : swapB = fun x => HermInst.equivTuple.symm
      ((fun x : HermInst => x.p) x, (fun x : HermInst => x.poly) x, (fun x : HermInst => x.r) x,
        (fun x : HermInst => x.sig) x, (fun x : HermInst => x.B') x,
        (fun x : HermInst => x.B) x) := rfl
  rw [e]
  exact HermInst.equivTuple_symm_polyTime.comp ((hp_polyTime hX).prod ((hpoly_polyTime hX).prod
    ((hr_polyTime hX).prod ((hsig_polyTime hX).prod ((hB'_polyTime hX).prod (hB_polyTime hX))))))

end GroupIso.W8MTC
