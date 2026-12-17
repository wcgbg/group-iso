import GroupIso.MTC.Leaves.W7.SQGlue
import GroupIso.MTC.Leaves.W7.SQTauPolyTime

/-!
# The semisimple step from its orbits: polynomial time

`glueAlg_polyTime`: `glueAlg fA pA` (`SQGlue.lean`, `lem:semisimple-quotient`) runs in polynomial
time when `fA` and `pA` do.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves Turing.MultiTapeTM

/-! ### Projections of instances -/

theorem equivTuple_polyTime :
    ComputableInPolyTime StarQInst.equivTuple StarQInst.enc StarQInst.encTuple :=
  ComputableInPolyTime.of_eq fun _ => by rw [StarQInst.enc, encOfEquiv_apply]

section Proj

variable {γ : Type} {enc : γ ↪ List Bool} {X : γ → StarQInst}
  (hX : ComputableInPolyTime X enc StarQInst.enc)
include hX

theorem p_polyTime : ComputableInPolyTime (fun c => (X c).p) enc encUnary :=
  (ComputableInPolyTime.fst _ _).comp (equivTuple_polyTime.comp hX)

theorem sizes_polyTime : ComputableInPolyTime (fun c => (X c).sizes) enc (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (equivTuple_polyTime.comp hX))

theorem fields_polyTime :
    ComputableInPolyTime (fun c => (X c).fields) enc (encList (encList encUnary)) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (equivTuple_polyTime.comp hX)))

theorem gens_polyTime :
    ComputableInPolyTime (fun c => (X c).gens) enc (encList (encList QTMTInst.encFMat)) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (equivTuple_polyTime.comp hX))))

theorem stars_polyTime :
    ComputableInPolyTime (fun c => (X c).stars) enc (encList (encList QTMTInst.encFMat)) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (equivTuple_polyTime.comp hX)))))

theorem h_polyTime :
    ComputableInPolyTime (fun c => (X c).h) enc (encList QTMTInst.encFMat) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (equivTuple_polyTime.comp hX)))))

theorem piL_polyTime {j : γ → ℕ} (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => piL (X c) (j c)) enc encUnary :=
  piT_polyTime' (p_polyTime hX) (sizes_polyTime hX) (fields_polyTime hX) (gens_polyTime hX)
    (stars_polyTime hX) hj

end Proj

/-! ### The glue -/

section Glue

variable {fA : StarQInst × ℕ → StarQOut} {pA : StarQInst × ℕ × ℕ → StarQOut}
  (hfA : ComputableInPolyTime fA (encPair StarQInst.enc encUnary) StarQInst.encOut)
  (hpA : ComputableInPolyTime pA (encPair StarQInst.enc (encPair encUnary encUnary))
    StarQInst.encOut)

include hfA hpA in
theorem orbRes_polyTime : ComputableInPolyTime (fun z : StarQInst × ℕ => orbRes fA pA z.1 z.2)
    (encPair StarQInst.enc encUnary) StarQInst.encOut := by
  have hx : ComputableInPolyTime (fun z : StarQInst × ℕ => z.1) (encPair StarQInst.enc encUnary)
      StarQInst.enc := ComputableInPolyTime.fst _ _
  have hj : ComputableInPolyTime (fun z : StarQInst × ℕ => z.2) (encPair StarQInst.enc encUnary)
      encUnary := ComputableInPolyTime.snd _ _
  have hpi := piL_polyTime hx hj
  unfold orbRes
  refine ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hpi hj) hfA ?_
  refine ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hj hpi)
    (hpA.comp (g := fun z : StarQInst × ℕ => (z.1, z.2, piL z.1 z.2)) (hx.prod (hj.prod hpi)))
    (ComputableInPolyTime.const _)

include hfA hpA in
theorem resL_polyTime : ComputableInPolyTime (resL fA pA) StarQInst.enc
    (encList StarQInst.encOut) := by
  unfold resL
  exact ComputableInPolyTime.mapWithInput (f := orbRes fA pA)
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list _).comp (sizes_polyTime ComputableInPolyTime.id')))
    (orbRes_polyTime hfA hpA)

theorem solL_polyTime : ComputableInPolyTime (fun z : StarQInst × List StarQOut => solL z.1 z.2)
    (encPair StarQInst.enc (encList StarQInst.encOut)) (encList QTMTInst.encFMat) := by
  have hx : ComputableInPolyTime (fun z : StarQInst × List StarQOut => z.1)
      (encPair StarQInst.enc (encList StarQInst.encOut)) StarQInst.enc :=
    ComputableInPolyTime.fst _ _
  have hs := sizes_polyTime hx
  unfold solL
  refine ComputableInPolyTime.mapWithInput
    (f := fun (z : StarQInst × List StarQOut) k =>
      (((z.2.getD (min k (piL z.1 k)) (none, [])).1.getD []).getD k []))
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp hs)) ?_
  have hx' : ComputableInPolyTime (fun w : (StarQInst × List StarQOut) × ℕ => w.1.1)
      (encPair (encPair StarQInst.enc (encList StarQInst.encOut)) encUnary) StarQInst.enc :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun w : (StarQInst × List StarQOut) × ℕ => w.2)
      (encPair (encPair StarQInst.enc (encList StarQInst.encOut)) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hpi := piL_polyTime hx' hk
  have hidx := ComputableInPolyTime.unary_min.comp (hk.prod hpi)
  have hres : ComputableInPolyTime (fun w : (StarQInst × List StarQOut) × ℕ => w.1.2)
      (encPair (encPair StarQInst.enc (encList StarQInst.encOut)) encUnary)
      (encList StarQInst.encOut) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hr := ComputableInPolyTime.listGetDWithInput hres hidx (none, [])
  have h1 := (ComputableInPolyTime.fst _ _).comp hr
  have h2 := (ComputableInPolyTime.optionGetD _).comp (h1.prod (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.listGetDWithInput h2 hk []

include hfA hpA in
/-- **The semisimple step from its orbits runs in polynomial time.** -/
theorem glueAlg_polyTime : ComputableInPolyTime (glueAlg fA pA) StarQInst.enc
    StarQInst.encOut := by
  have hres := resL_polyTime hfA hpA
  have hsol := solL_polyTime.comp (g := fun x => (x, resL fA pA x))
    (ComputableInPolyTime.id'.prod hres)
  unfold glueAlg
  refine ComputableInPolyTime.prod ?_ ?_
  · refine ComputableInPolyTime.ite_decide ?_ (ComputableInPolyTime.optionSome _ |>.comp hsol)
      (ComputableInPolyTime.const _)
    simp only [Bool.decide_eq_true]
    exact ComputableInPolyTime.allWithInput hres (by polytime)
  · exact ComputableInPolyTime.flatMapWithInput hres (by polytime)

end Glue

end GroupIso.W7MTC
