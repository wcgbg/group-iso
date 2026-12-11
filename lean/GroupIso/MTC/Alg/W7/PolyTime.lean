import GroupIso.MTC.Alg.W7.Defs
import GroupIso.MTC.Alg.W5.QuadPolyTime
import GroupIso.MTC.Alg.W6.FramePolyTime

/-!
# One radical layer of the lifting: polynomial time

The list routines of `Defs.lean` are polynomial-time (`polytime`), hence so is `layerAlg` for
polynomial-time algorithms `flA`, `atA`, `sg` (`layerAlg_polyTime`). The number `q^{2n}` of
numbered vectors and the number `q` of field elements enter in unary through the budget.
-/

namespace GroupIso.W7MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.W5MTC GroupIso.FqLA ComputableInPolyTime

section Gen

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}

theorem addML_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FMat × FMat => addML ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold addML
  polytime

@[fun_prop]
theorem addML_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Af : α → FMat}
    (hAf : ComputableInPolyTime Af encIn encFMat) {Bf : α → FMat}
    (hBf : ComputableInPolyTime Bf encIn encFMat) :
    ComputableInPolyTime (fun a => addML ⟨p a, poly a⟩ (nf a) (Af a) (Bf a)) encIn encFMat :=
  addML_polyTime.comp (g := fun a => ((p a, poly a), nf a, Af a, Bf a)) ((hp.prod hpoly).prod (hnf.prod (hAf.prod hBf)))

theorem scaleML_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FElt × FMat => scaleML ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFElt encFMat))) encFMat := by
  unfold scaleML
  polytime

@[fun_prop]
theorem scaleML_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {tf : α → FElt}
    (htf : ComputableInPolyTime tf encIn encFElt) {Af : α → FMat}
    (hAf : ComputableInPolyTime Af encIn encFMat) :
    ComputableInPolyTime (fun a => scaleML ⟨p a, poly a⟩ (nf a) (tf a) (Af a)) encIn encFMat :=
  scaleML_polyTime.comp (g := fun a => ((p a, poly a), nf a, tf a, Af a)) ((hp.prod hpoly).prod (hnf.prod (htf.prod hAf)))

theorem pairToVec_polyTime : ComputableInPolyTime
    (fun z : ℕ × FPair => pairToVec z.1 z.2)
    (encPair encUnary encFPair) encFVec := by
  unfold pairToVec
  polytime

@[fun_prop]
theorem pairToVec_polyTime' {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Pf : α → FPair}
    (hPf : ComputableInPolyTime Pf encIn encFPair) :
    ComputableInPolyTime (fun a => pairToVec (nf a) (Pf a)) encIn encFVec :=
  pairToVec_polyTime.comp (g := fun a => (nf a, Pf a)) (hnf.prod hPf)

theorem blkL_polyTime : ComputableInPolyTime
    (fun z : ℕ × FPair => blkL z.1 z.2)
    (encPair encUnary encFPair) encFMat := by
  unfold blkL
  polytime

@[fun_prop]
theorem blkL_polyTime' {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Pf : α → FPair}
    (hPf : ComputableInPolyTime Pf encIn encFPair) :
    ComputableInPolyTime (fun a => blkL (nf a) (Pf a)) encIn encFMat :=
  blkL_polyTime.comp (g := fun a => (nf a, Pf a)) (hnf.prod hPf)

theorem unblkL_polyTime : ComputableInPolyTime
    (fun z : ℕ × FMat => unblkL z.1 z.2)
    (encPair encUnary encFMat) encFPair := by
  unfold unblkL
  polytime

@[fun_prop]
theorem unblkL_polyTime' {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Mf : α → FMat}
    (hMf : ComputableInPolyTime Mf encIn encFMat) :
    ComputableInPolyTime (fun a => unblkL (nf a) (Mf a)) encIn encFPair :=
  unblkL_polyTime.comp (g := fun a => (nf a, Mf a)) (hnf.prod hMf)

theorem starPairL_polyTime : ComputableInPolyTime
    (fun z : ℕ × FPair => starPairL z.1 z.2)
    (encPair encUnary encFPair) encFPair := by
  unfold starPairL
  polytime

@[fun_prop]
theorem starPairL_polyTime' {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Pf : α → FPair}
    (hPf : ComputableInPolyTime Pf encIn encFPair) :
    ComputableInPolyTime (fun a => starPairL (nf a) (Pf a)) encIn encFPair :=
  starPairL_polyTime.comp (g := fun a => (nf a, Pf a)) (hnf.prod hPf)

@[fun_prop]
theorem vecToPair_polyTime'' {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {vf : α → FVec}
    (hvf : ComputableInPolyTime vf encIn encFVec) :
    ComputableInPolyTime (fun a => vecToPair (nf a) (vf a)) encIn encFPair :=
  GroupIso.W6MTC.vecToPair_polyTime.comp (g := fun a => (nf a, vf a)) (hnf.prod hvf)

theorem addP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair × FPair => addP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFPair encFPair))) encFPair := by
  unfold addP
  polytime

@[fun_prop]
theorem addP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {af : α → FPair}
    (haf : ComputableInPolyTime af encIn encFPair) {bf : α → FPair}
    (hbf : ComputableInPolyTime bf encIn encFPair) :
    ComputableInPolyTime (fun a => addP ⟨p a, poly a⟩ (nf a) (af a) (bf a)) encIn encFPair :=
  addP_polyTime.comp (g := fun a => ((p a, poly a), nf a, af a, bf a)) ((hp.prod hpoly).prod (hnf.prod (haf.prod hbf)))

theorem mulP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair × FPair => mulP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFPair encFPair))) encFPair := by
  unfold mulP
  polytime

@[fun_prop]
theorem mulP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {af : α → FPair}
    (haf : ComputableInPolyTime af encIn encFPair) {bf : α → FPair}
    (hbf : ComputableInPolyTime bf encIn encFPair) :
    ComputableInPolyTime (fun a => mulP ⟨p a, poly a⟩ (nf a) (af a) (bf a)) encIn encFPair :=
  mulP_polyTime.comp (g := fun a => ((p a, poly a), nf a, af a, bf a)) ((hp.prod hpoly).prod (hnf.prod (haf.prod hbf)))

theorem invP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair => invP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFPair)) encFPair := by
  unfold invP
  polytime

@[fun_prop]
theorem invP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {af : α → FPair}
    (haf : ComputableInPolyTime af encIn encFPair) :
    ComputableInPolyTime (fun a => invP ⟨p a, poly a⟩ (nf a) (af a)) encIn encFPair :=
  invP_polyTime.comp (g := fun a => ((p a, poly a), nf a, af a)) ((hp.prod hpoly).prod (hnf.prod haf))

theorem oneP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ => oneP ⟨z.1.1, z.1.2⟩ z.2)
    (encPair FqLA.encField encUnary) encFPair := by
  unfold oneP
  polytime

@[fun_prop]
theorem oneP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) :
    ComputableInPolyTime (fun a => oneP ⟨p a, poly a⟩ (nf a)) encIn encFPair :=
  oneP_polyTime.comp (g := fun a => ((p a, poly a), nf a)) ((hp.prod hpoly).prod hnf)

theorem scaleP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FElt × FPair => scaleP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFElt encFPair))) encFPair := by
  unfold scaleP
  polytime

@[fun_prop]
theorem scaleP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {tf : α → FElt}
    (htf : ComputableInPolyTime tf encIn encFElt) {af : α → FPair}
    (haf : ComputableInPolyTime af encIn encFPair) :
    ComputableInPolyTime (fun a => scaleP ⟨p a, poly a⟩ (nf a) (tf a) (af a)) encIn encFPair :=
  scaleP_polyTime.comp (g := fun a => ((p a, poly a), nf a, tf a, af a)) ((hp.prod hpoly).prod (hnf.prod (htf.prod haf)))

theorem twL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair × FPair => twL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFPair encFPair))) encFPair := by
  unfold twL
  polytime

@[fun_prop]
theorem twL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {gf : α → FPair}
    (hgf : ComputableInPolyTime gf encIn encFPair) {zf : α → FPair}
    (hzf : ComputableInPolyTime zf encIn encFPair) :
    ComputableInPolyTime (fun a => twL ⟨p a, poly a⟩ (nf a) (gf a) (zf a)) encIn encFPair :=
  twL_polyTime.comp (g := fun a => ((p a, poly a), nf a, gf a, zf a)) ((hp.prod hpoly).prod (hnf.prod (hgf.prod hzf)))

theorem cRawL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair => cRawL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFPair)) encFPair := by
  unfold cRawL
  polytime

@[fun_prop]
theorem cRawL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {gf : α → FPair}
    (hgf : ComputableInPolyTime gf encIn encFPair) :
    ComputableInPolyTime (fun a => cRawL ⟨p a, poly a⟩ (nf a) (gf a)) encIn encFPair :=
  cRawL_polyTime.comp (g := fun a => ((p a, poly a), nf a, gf a)) ((hp.prod hpoly).prod (hnf.prod hgf))

theorem kerL_polyTime : ComputableInPolyTime
    (fun z : FlagOut => kerL z)
    (encFlagOut) (encList encFPair) := by
  unfold kerL
  polytime

@[fun_prop]
theorem kerL_polyTime' {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) :
    ComputableInPolyTime (fun a => kerL (fof a)) encIn (encList encFPair) :=
  kerL_polyTime.comp hfof

theorem b2L_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut => b2L ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFlagOut)) (encList encFVec) := by
  unfold b2L
  polytime

@[fun_prop]
theorem b2L_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) :
    ComputableInPolyTime (fun a => b2L ⟨p a, poly a⟩ (nf a) (fof a)) encIn (encList encFVec) :=
  b2L_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a)) ((hp.prod hpoly).prod (hnf.prod hfof))

theorem b1L_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut => b1L ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFlagOut)) (encList encFVec) := by
  unfold b1L
  polytime

@[fun_prop]
theorem b1L_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) :
    ComputableInPolyTime (fun a => b1L ⟨p a, poly a⟩ (nf a) (fof a)) encIn (encList encFVec) :=
  b1L_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a)) ((hp.prod hpoly).prod (hnf.prod hfof))

theorem DQ_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut => DQ ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFlagOut)) encUnary := by
  unfold DQ
  polytime

@[fun_prop]
theorem DQ_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) :
    ComputableInPolyTime (fun a => DQ ⟨p a, poly a⟩ (nf a) (fof a)) encIn encUnary :=
  DQ_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a)) ((hp.prod hpoly).prod (hnf.prod hfof))

theorem lamQL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × FVec => lamQL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut encFVec))) encFVec := by
  unfold lamQL
  polytime

@[fun_prop]
theorem lamQL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {yf : α → FVec}
    (hyf : ComputableInPolyTime yf encIn encFVec) :
    ComputableInPolyTime (fun a => lamQL ⟨p a, poly a⟩ (nf a) (fof a) (yf a)) encIn encFVec :=
  lamQL_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, yf a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod hyf)))

theorem LmL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × FPair => LmL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut encFPair))) encFMat := by
  unfold LmL
  polytime

@[fun_prop]
theorem LmL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {gf : α → FPair}
    (hgf : ComputableInPolyTime gf encIn encFPair) :
    ComputableInPolyTime (fun a => LmL ⟨p a, poly a⟩ (nf a) (fof a) (gf a)) encIn encFMat :=
  LmL_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, gf a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod hgf)))

theorem cvL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × FPair => cvL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut encFPair))) encFVec := by
  unfold cvL
  polytime

@[fun_prop]
theorem cvL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {gf : α → FPair}
    (hgf : ComputableInPolyTime gf encIn encFPair) :
    ComputableInPolyTime (fun a => cvL ⟨p a, poly a⟩ (nf a) (fof a) (gf a)) encIn encFVec :=
  cvL_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, gf a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod hgf)))

theorem deltaL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair × FPair => deltaL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFPair encFPair))) encFPair := by
  unfold deltaL
  polytime

@[fun_prop]
theorem deltaL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {hf : α → FPair}
    (hhf : ComputableInPolyTime hf encIn encFPair) {wf : α → FPair}
    (hwf : ComputableInPolyTime wf encIn encFPair) :
    ComputableInPolyTime (fun a => deltaL ⟨p a, poly a⟩ (nf a) (hf a) (wf a)) encIn encFPair :=
  deltaL_polyTime.comp (g := fun a => ((p a, poly a), nf a, hf a, wf a)) ((hp.prod hpoly).prod (hnf.prod (hhf.prod hwf)))

theorem numP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ => numP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encUnary)) encUnary := by
  unfold numP
  unfold FieldPres.deg
  polytime

@[fun_prop]
theorem numP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {bf : α → ℕ}
    (hbf : ComputableInPolyTime bf encIn encUnary) :
    ComputableInPolyTime (fun a => numP ⟨p a, poly a⟩ (nf a) (bf a)) encIn encUnary :=
  numP_polyTime.comp (g := fun a => ((p a, poly a), nf a, bf a)) ((hp.prod hpoly).prod (hnf.prod hbf))

theorem permP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × FPair => permP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encUnary encFPair))) (encList encUnary) := by
  unfold permP
  polytime

@[fun_prop]
theorem permP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Mf : α → ℕ}
    (hMf : ComputableInPolyTime Mf encIn encUnary) {gf : α → FPair}
    (hgf : ComputableInPolyTime gf encIn encFPair) :
    ComputableInPolyTime (fun a => permP ⟨p a, poly a⟩ (nf a) (Mf a) (gf a)) encIn (encList encUnary) :=
  permP_polyTime.comp (g := fun a => ((p a, poly a), nf a, Mf a, gf a)) ((hp.prod hpoly).prod (hnf.prod (hMf.prod hgf)))

theorem ofPermL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × (List ℕ) => ofPermL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encUnary (encList encUnary)))) encFPair := by
  unfold ofPermL
  polytime

@[fun_prop]
theorem ofPermL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Mf : α → ℕ}
    (hMf : ComputableInPolyTime Mf encIn encUnary) {wpf : α → (List ℕ)}
    (hwpf : ComputableInPolyTime wpf encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => ofPermL ⟨p a, poly a⟩ (nf a) (Mf a) (wpf a)) encIn encFPair :=
  ofPermL_polyTime.comp (g := fun a => ((p a, poly a), nf a, Mf a, wpf a)) ((hp.prod hpoly).prod (hnf.prod (hMf.prod hwpf)))

theorem corrCols_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut => corrCols ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFlagOut)) (encList encFVec) := by
  unfold corrCols
  polytime

@[fun_prop]
theorem corrCols_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) :
    ComputableInPolyTime (fun a => corrCols ⟨p a, poly a⟩ (nf a) (fof a)) encIn (encList encFVec) :=
  corrCols_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a)) ((hp.prod hpoly).prod (hnf.prod hfof))

theorem corrMat_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut => corrMat ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFlagOut)) encFMat := by
  unfold corrMat
  polytime

@[fun_prop]
theorem corrMat_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) :
    ComputableInPolyTime (fun a => corrMat ⟨p a, poly a⟩ (nf a) (fof a)) encIn encFMat :=
  corrMat_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a)) ((hp.prod hpoly).prod (hnf.prod hfof))

theorem yOfL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × FPair => yOfL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut encFPair))) encFPair := by
  unfold yOfL
  polytime

@[fun_prop]
theorem yOfL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {ef : α → FPair}
    (hef : ComputableInPolyTime ef encIn encFPair) :
    ComputableInPolyTime (fun a => yOfL ⟨p a, poly a⟩ (nf a) (fof a) (ef a)) encIn encFPair :=
  yOfL_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, ef a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod hef)))

theorem corrL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × FPair × FPair => corrL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut (encPair encFPair encFPair)))) encFPair := by
  unfold corrL
  polytime

@[fun_prop]
theorem corrL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {ef : α → FPair}
    (hef : ComputableInPolyTime ef encIn encFPair) {gf : α → FPair}
    (hgf : ComputableInPolyTime gf encIn encFPair) :
    ComputableInPolyTime (fun a => corrL ⟨p a, poly a⟩ (nf a) (fof a) (ef a) (gf a)) encIn encFPair :=
  corrL_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, ef a, gf a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod (hef.prod hgf))))

theorem fieldElts_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ => fieldElts ⟨z.1.1, z.1.2⟩ z.2)
    (encPair FqLA.encField encUnary) (encList encFElt) := by
  unfold fieldElts
  unfold FieldPres.deg
  polytime

@[fun_prop]
theorem fieldElts_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {bf : α → ℕ}
    (hbf : ComputableInPolyTime bf encIn encUnary) :
    ComputableInPolyTime (fun a => fieldElts ⟨p a, poly a⟩ (bf a)) encIn (encList encFElt) :=
  fieldElts_polyTime.comp (g := fun a => ((p a, poly a), bf a)) ((hp.prod hpoly).prod hbf)

theorem kerGensL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × ℕ => kerGensL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut encUnary))) (encList encFPair) := by
  unfold kerGensL
  polytime

@[fun_prop]
theorem kerGensL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {bf : α → ℕ}
    (hbf : ComputableInPolyTime bf encIn encUnary) :
    ComputableInPolyTime (fun a => kerGensL ⟨p a, poly a⟩ (nf a) (fof a) (bf a)) encIn (encList encFPair) :=
  kerGensL_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, bf a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod hbf)))

theorem gensT_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × ℕ × ℕ × (List (List ℕ)) => gensT ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut (encPair encUnary (encPair encUnary (encList (encList encUnary))))))) (encList encFPair) := by
  unfold gensT
  polytime

@[fun_prop]
theorem gensT_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {Mf : α → ℕ}
    (hMf : ComputableInPolyTime Mf encIn encUnary) {bf : α → ℕ}
    (hbf : ComputableInPolyTime bf encIn encUnary) {gpsf : α → (List (List ℕ))}
    (hgpsf : ComputableInPolyTime gpsf encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun a => gensT ⟨p a, poly a⟩ (nf a) (fof a) (Mf a) (bf a) (gpsf a)) encIn (encList encFPair) :=
  gensT_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, Mf a, bf a, gpsf a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod (hMf.prod (hbf.prod hgpsf)))))

theorem witL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FlagOut × ℕ × FPair × FPair × (List ℕ) => witL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encFlagOut (encPair encUnary (encPair encFPair (encPair encFPair (encList encUnary))))))) encFPair := by
  unfold witL
  polytime

@[fun_prop]
theorem witL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {fof : α → FlagOut}
    (hfof : ComputableInPolyTime fof encIn encFlagOut) {Mf : α → ℕ}
    (hMf : ComputableInPolyTime Mf encIn encUnary) {hf : α → FPair}
    (hhf : ComputableInPolyTime hf encIn encFPair) {wf : α → FPair}
    (hwf : ComputableInPolyTime wf encIn encFPair) {wpf : α → (List ℕ)}
    (hwpf : ComputableInPolyTime wpf encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => witL ⟨p a, poly a⟩ (nf a) (fof a) (Mf a) (hf a) (wf a) (wpf a)) encIn encFPair :=
  witL_polyTime.comp (g := fun a => ((p a, poly a), nf a, fof a, Mf a, hf a, wf a, wpf a)) ((hp.prod hpoly).prod (hnf.prod (hfof.prod (hMf.prod (hhf.prod (hwf.prod hwpf))))))


end Gen

end GroupIso.W7MTC
