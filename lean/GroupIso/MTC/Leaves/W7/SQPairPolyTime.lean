import GroupIso.MTC.Leaves.W7.SQPairAlg
import GroupIso.MTC.Leaves.W7.SQGluePolyTime

/-!
# The semisimple step on an exchanged pair: polynomial time

`pairAlg_polyTime`: `pairAlg ronU` (`SQPairAlg.lean`, `lem:semisimple-quotient`) runs in polynomial
time when `ronU` does.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves GroupIso.FqLA Turing.MultiTapeTM

attribute [local fun_prop] expandMat_polyTime

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem unitsL_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ => unitsL z.1 z.2)
    (encPair encUnary encUnary) (encList encFMat) := by
  unfold unitsL unitM
  polytime

@[fun_prop]
theorem unitsL_polyTime' {a d : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun c => unitsL (a c) (d c)) enc (encList encFMat) :=
  unitsL_polyTime.comp (g := fun c => (a c, d c)) (ha.prod hd)

theorem basisL_polyTime : ComputableInPolyTime (fun z : ℕ × List ℕ × ℕ => basisL z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair (encList encUnary) encUnary)) (encList encFMat) := by
  unfold basisL
  refine ComputableInPolyTime.mapWithInput
    (f := fun (z : ℕ × List ℕ × ℕ) U => expandMat ⟨z.1, z.2.1⟩ z.2.2 z.2.2 U) (by fun_prop) ?_
  exact expandMat_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem basisL_polyTime' {p a : γ → ℕ} {poly : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun c => basisL (p c) (poly c) (a c)) enc (encList encFMat) :=
  basisL_polyTime.comp (g := fun c => (p c, poly c, a c)) (hp.prod (hpoly.prod ha))

theorem gL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ × ℕ) × FMat => gL z.1.1 z.1.2.1 z.1.2.2 z.2)
    (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat) encFMat := by
  unfold gL
  fun_prop

@[fun_prop]
theorem gL_polyTime' {p a : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun c => gL (p c) (poly c) (a c) (A c)) enc encFMat :=
  gL_polyTime.comp (g := fun c => ((p c, poly c, a c), A c)) ((hp.prod (hpoly.prod ha)).prod hA)

theorem giL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ × ℕ) × FMat => giL z.1.1 z.1.2.1 z.1.2.2 z.2)
    (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat) encFMat := by
  unfold giL
  have hp1 : ComputableInPolyTime (fun z : (ℕ × List ℕ × ℕ) × FMat => z.1.1)
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat) encUnary := by
    fun_prop
  have hp2 : ComputableInPolyTime (fun z : (ℕ × List ℕ × ℕ) × FMat => z.1.2.1)
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat)
      (encList encUnary) := by fun_prop
  have hp3 : ComputableInPolyTime (fun z : (ℕ × List ℕ × ℕ) × FMat => z.1.2.2)
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat) encUnary := by
    fun_prop
  have hA : ComputableInPolyTime (fun z : (ℕ × List ℕ × ℕ) × FMat => z.2)
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat) encFMat := by
    fun_prop
  have hd : ComputableInPolyTime (fun z : (ℕ × List ℕ × ℕ) × FMat => z.1.2.1.length - 1)
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat) encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun z : (ℕ × List ℕ × ℕ) × FMat => z.1.2.2 * (z.1.2.1.length - 1))
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat) encUnary := by
    fun_prop
  have hB := basisL_polyTime' hp1 hp2 hp3
  have hmap : ComputableInPolyTime (fun z : (ℕ × List ℕ × ℕ) × FMat =>
      (basisL z.1.1 z.1.2.1 z.1.2.2).map (mulF z.1.1 (z.1.2.2 * (z.1.2.1.length - 1)) z.2))
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat)
      (encList encFMat) :=
    ComputableInPolyTime.mapWithInput (f := fun (z : (ℕ × List ℕ × ℕ) × FMat) B =>
      mulF z.1.1 (z.1.2.2 * (z.1.2.1.length - 1)) z.2 B) hB (by fun_prop)
  have hE := spanEqs_polyTime' hm hmap (idF_polyTime' hm)
  have hS := eqSolve_polyTime' hp1 ((ComputableInPolyTime.length_list _).comp hB) hE
  have hc := coeffs_polyTime' ((ComputableInPolyTime.optionGetD _).comp
    (hS.prod (ComputableInPolyTime.const [])))
  exact lcMat_polyTime' hp1 hd hp3 hp3 hc (unitsL_polyTime' hp3 hd)

@[fun_prop]
theorem giL_polyTime' {p a : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun c => giL (p c) (poly c) (a c) (A c)) enc encFMat :=
  giL_polyTime.comp (g := fun c => ((p c, poly c, a c), A c)) ((hp.prod (hpoly.prod ha)).prod hA)

theorem padL_polyTime : ComputableInPolyTime (fun z : (List ℕ × ℕ) × FMat => padL z.1.1 z.1.2 z.2)
    (encPair (encPair (encList encUnary) encUnary) encFMat) (encList encFMat) := by
  unfold padL
  polytime

@[fun_prop]
theorem padL_polyTime' {sizes : γ → List ℕ} {j : γ → ℕ} {M : γ → FMat}
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hj : ComputableInPolyTime j enc encUnary) (hM : ComputableInPolyTime M enc encFMat) :
    ComputableInPolyTime (fun c => padL (sizes c) (j c) (M c)) enc (encList encFMat) :=
  padL_polyTime.comp (g := fun c => ((sizes c, j c), M c)) ((hs.prod hj).prod hM)

theorem wL_polyTime : ComputableInPolyTime (fun z : (List ℕ × List FMat) × ℕ => wL z.1.1 z.1.2 z.2)
    (encPair (encPair (encList encUnary) (encList encFMat)) encUnary) (encList encFMat) := by
  unfold wL
  fun_prop

theorem genL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ × List (List ℕ) × List (List FMat) × List (List FMat)) ×
        (ℕ × ℕ) × FMat × FMat =>
      genL z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
    (encPair encD (encPair (encPair encUnary encUnary) (encPair encFMat encFMat)))
    (encList encFMat) := by
  unfold genL
  fun_prop

end PolyTime

/-- The instance `algI` as a tuple. -/
theorem algI_polyTime : ComputableInPolyTime (fun z : ℕ × List ℕ × ℕ => algI z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair (encList encUnary) encUnary)) AlgInst.enc := by
  have hs : ComputableInPolyTime AlgInst.equivTuple.symm
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) encUnary))) AlgInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by rw [AlgInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact hs.comp (g := fun z : ℕ × List ℕ × ℕ =>
    (z.1, z.2.2 * (z.2.1.length - 1), basisL z.1 z.2.1 z.2.2, z.1)) (by fun_prop)

/-- **The semisimple step on an exchanged pair runs in polynomial time.** -/
theorem pairAlg_polyTime {ronU : AlgInst → List FMat}
    (hronP : ComputableInPolyTime ronU AlgInst.enc AlgInst.encMats) :
    ComputableInPolyTime (pairAlg ronU) (encPair StarQInst.enc (encPair encUnary encUnary))
      StarQInst.encOut := by
  have hx : ComputableInPolyTime (fun z : StarQInst × ℕ × ℕ => z.1)
      (encPair StarQInst.enc (encPair encUnary encUnary)) StarQInst.enc :=
    ComputableInPolyTime.fst _ _
  have hj : ComputableInPolyTime (fun z : StarQInst × ℕ × ℕ => z.2.1)
      (encPair StarQInst.enc (encPair encUnary encUnary)) encUnary := by fun_prop
  have hj' : ComputableInPolyTime (fun z : StarQInst × ℕ × ℕ => z.2.2)
      (encPair StarQInst.enc (encPair encUnary encUnary)) encUnary := by fun_prop
  have hp := p_polyTime hx
  have hs := sizes_polyTime hx
  have hf := fields_polyTime hx
  have hg := gens_polyTime hx
  have hst := stars_polyTime hx
  have hh := h_polyTime hx
  have hpoly : ComputableInPolyTime (fun z : StarQInst × ℕ × ℕ => z.1.fields.getD z.2.1 [])
      (encPair StarQInst.enc (encPair encUnary encUnary)) (encList encUnary) := by fun_prop
  have ha : ComputableInPolyTime (fun z : StarQInst × ℕ × ℕ => z.1.sizes.getD z.2.1 0)
      (encPair StarQInst.enc (encPair encUnary encUnary)) encUnary := by fun_prop
  have hI := algI_polyTime.comp (g := fun z : StarQInst × ℕ × ℕ =>
    (z.1.p, z.1.fields.getD z.2.1 [], z.1.sizes.getD z.2.1 0)) (hp.prod (hpoly.prod ha))
  have hR := hronP.comp hI
  have hw := wL_polyTime.comp (g := fun z : StarQInst × ℕ × ℕ => ((z.1.sizes, z.1.h), z.2.1))
    ((hs.prod hh).prod hj)
  refine ComputableInPolyTime.prod ((ComputableInPolyTime.optionSome _).comp hw) ?_
  refine ComputableInPolyTime.mapWithInput hR ?_
  have hz : ComputableInPolyTime (fun w : (StarQInst × ℕ × ℕ) × FMat => w.1)
      (encPair (encPair StarQInst.enc (encPair encUnary encUnary)) encFMat)
      (encPair StarQInst.enc (encPair encUnary encUnary)) := ComputableInPolyTime.fst _ _
  have hA : ComputableInPolyTime (fun w : (StarQInst × ℕ × ℕ) × FMat => w.2)
      (encPair (encPair StarQInst.enc (encPair encUnary encUnary)) encFMat) encFMat :=
    ComputableInPolyTime.snd _ _
  have hG := gL_polyTime' (hp.comp hz) (hpoly.comp hz) (ha.comp hz) hA
  have hGi := giL_polyTime' (hp.comp hz) (hpoly.comp hz) (ha.comp hz) hA
  exact genL_polyTime.comp (g := fun w : (StarQInst × ℕ × ℕ) × FMat =>
    ((w.1.1.p, w.1.1.sizes, w.1.1.fields, w.1.1.gens, w.1.1.stars), (w.1.2.1, w.1.2.2),
      gL w.1.1.p (w.1.1.fields.getD w.1.2.1 []) (w.1.1.sizes.getD w.1.2.1 0) w.2,
      giL w.1.1.p (w.1.1.fields.getD w.1.2.1 []) (w.1.1.sizes.getD w.1.2.1 0) w.2))
    (((hp.comp hz).prod ((hs.comp hz).prod ((hf.comp hz).prod ((hg.comp hz).prod
      (hst.comp hz))))).prod (((hj.comp hz).prod (hj'.comp hz)).prod (hG.prod hGi)))

end GroupIso.W7MTC
