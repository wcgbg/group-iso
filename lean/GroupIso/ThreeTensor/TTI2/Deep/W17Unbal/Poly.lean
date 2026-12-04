import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Defs
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Poly
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime
import GroupIso.ThreeTensor.TTI2.PolyTime

/-!
# The unbalanced one-pair pattern: polynomial time

Not a section of the paper: the algorithm `unbalWith algH can fr C` of the unbalanced one-pair
pattern (`TTI2/Deep/W17Unbal/Defs.lean`) is computed in polynomial time when `algH`, the algorithm
`can` of the canonical subspace and the algorithm `fr` of `transport:frames` are
(`unbalWith_polyTime`). The marks are at most `budget` vectors, the rank tests and the canonical
pair are rank, kernel and list computations over `F_p`, and the positions `i, j, l` take three
values, on which the computation is dispatched (`dispatch3`).

The lists are first written with the position `i` and the pairing basis `ηs` as inputs
(`crkG`, `hiBG`, `penMsG`, `wBG`, `eLG`, `e0BG`, equal by definition to `crk`, `hiB`, `penMs`,
`wB`, `eL`, `e0B` at `i = uIdx C I`, `ηs = bB C I i`).
-/

namespace GroupIso.W17Unbal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt tuple_polyTime)
open GroupIso.Deg2.Alg2.FpA (unitV)
open GroupIso.GroupIsoSec.ModAlg (velt velt_polyTime allVecs allVecs_polyTime' foldl_mod_le)
open GroupIso.ThreeTensor.TTI2 (natAt natAt_polyTime)
open GroupIso.W9Deep (othJ othL bSp lcC1 qdk_polyTime bSp_polyTime qp_polyTime qbudget_polyTime
  qdims_polyTime qx_polyTime)
open GroupIso.W16Jz (bB)
open GroupIso.W16Pair (pairB unbalAt)
open GroupIso.W14G7P (AltOut encAlt)
open GroupIso.W15Alt (emptyOut)
open GroupIso.W12T (padM xPerp mvR coreOf subTr encCanIn padM_polyTime mvR_polyTime
  xPerp_polyTime coreOf_polyTime subTr_polyTime)

/-! ### Positions -/

theorem qd_polyTime : ComputableInPolyTime (fun z : QTMTInst × ℕ => z.1.d z.2)
    (encPair QTMTInst.enc encUnary) encUnary := by
  have h := natAt_polyTime.comp (g := fun z : QTMTInst × ℕ => (z.1.dims, z.2))
    ((qdims_polyTime.comp (fst _ _)).prod (snd _ _))
  exact h

/-- **Dispatch on three positions**: a computation depending on a position `u x < 3` is
polynomial-time if it is for each fixed position. -/
theorem dispatch3 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {F : ℕ → α → β}
    {u : α → ℕ} (hu : ComputableInPolyTime u encA encUnary) (hu3 : ∀ x, u x < 3)
    (hF : ∀ k < 3, ComputableInPolyTime (F k) encA encB) :
    ComputableInPolyTime (fun x => F (u x) x) encA encB := by
  have e : (fun x => F (u x) x) = fun x =>
      if (u x == 0) = true then F 0 x else if (u x == 1) = true then F 1 x else F 2 x := by
    funext x
    have := hu3 x
    rcases (by omega : u x = 0 ∨ u x = 1 ∨ u x = 2) with h | h | h <;> simp [h]
  rw [e]
  have h0 : ComputableInPolyTime (fun x => u x == 0) encA encBool := by polytime
  have h1 : ComputableInPolyTime (fun x => u x == 1) encA encBool := by polytime
  exact ite' h0 (hF 0 (by norm_num)) (ite' h1 (hF 1 (by norm_num)) (hF 2 (by norm_num)))

theorem pairB_polyTime' {C : ℕ} (hC : lcC1 ≤ C) (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => pairB C I i) QTMTInst.enc encBool := by
  have hb := bSp_polyTime hC (othJ i) (othL i)
  unfold pairB
  polytime

theorem unbalAt_polyTime' {C : ℕ} (hC : lcC1 ≤ C) (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => unbalAt C I i) QTMTInst.enc encBool := by
  have hb := pairB_polyTime' hC i
  have hi := qdk_polyTime i
  have hj := qdk_polyTime (othJ i)
  have hl := qdk_polyTime (othL i)
  unfold unbalAt
  polytime

theorem uIdx_lt (C : ℕ) (I : QTMTInst) : uIdx C I < 3 := by
  unfold uIdx; split_ifs <;> omega

theorem uIdx_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (uIdx C) QTMTInst.enc encUnary := by
  have h0 := unbalAt_polyTime' hC 0
  have h1 := unbalAt_polyTime' hC 1
  unfold uIdx
  exact ite' h0 (const _) (ite' h1 (const _) (const _))

theorem bB_polyTime {C : ℕ} (hC : lcC1 ≤ C) (k : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => bB C I k) QTMTInst.enc (encList QTMTInst.encFVec) :=
  bSp_polyTime hC (othJ k) (othL k)

/-! ### Entries -/

/-- `zIdx` in a form suited to the certificates. -/
def zIdx' (d1 d2 i s r c : ℕ) : ℕ :=
  if (i == 0) = true then c + d2 * s + d1 * d2 * r
  else if (i == 1) = true then c + d2 * r + d1 * d2 * s else r + d2 * c + d1 * d2 * s

theorem zIdx_eq {i : ℕ} (hi : i < 3) (d1 d2 s r c : ℕ) : zIdx d1 d2 i s r c = zIdx' d1 d2 i s r c := by
  interval_cases i <;> simp [zIdx, zIdx', pv, othJ]

/-- `conEnt` with `zIdx'`. -/
def conEnt' (p dj d1 d2 i : ℕ) (v T : FVec) (r c : ℕ) : ℕ :=
  (List.range dj).foldl (fun acc s => (acc + velt v s * velt T (zIdx' d1 d2 i s r c)) % max p 1) 0

theorem conEnt_eq {i : ℕ} (hi : i < 3) (p dj d1 d2 : ℕ) (v T : FVec) (r c : ℕ) :
    conEnt p dj d1 d2 i v T r c = conEnt' p dj d1 d2 i v T r c := by
  unfold conEnt conEnt'
  simp only [zIdx_eq hi]

theorem zIdx'_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => zIdx' x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary encUnary))))) encUnary := by
  unfold zIdx'
  polytime

theorem conEnt'_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × FVec × FVec × ℕ × ℕ) × ℕ =>
      conEnt' x.1.1 x.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1
        x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec (encPair encUnary encUnary)))))))
      encUnary) encUnary := by
  unfold conEnt'
  have hz := zIdx'_polyTime
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × ℕ × ℕ × ℕ × FVec × FVec × ℕ × ℕ) × ℕ => x.1)
    (list := fun x => List.range x.2) (init := fun _ => 0)
    (step := fun q acc s => (acc + velt q.2.2.2.2.1 s * velt q.2.2.2.2.2.1
      (zIdx' q.2.1 q.2.2.1 q.2.2.2.1 s q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2)) % max q.1 1)
    (by polytime) (by polytime) (by polytime) ?_
    (B := fun x => x.1.1 + 1) ?_ ?_
  · have hz' : ComputableInPolyTime (fun p : ((ℕ × ℕ × ℕ × ℕ × FVec × FVec × ℕ × ℕ) × ℕ) × ℕ =>
        zIdx' p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.2 p.1.1.2.2.2.2.2.2.1 p.1.1.2.2.2.2.2.2.2)
        (encPair (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
          (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec (encPair encUnary encUnary)))))))
          encUnary) encUnary) encUnary :=
      hz.comp (g := fun p : ((ℕ × ℕ × ℕ × ℕ × FVec × FVec × ℕ × ℕ) × ℕ) × ℕ =>
        (p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2.1, p.2, p.1.1.2.2.2.2.2.2.1, p.1.1.2.2.2.2.2.2.2))
        (by polytime)
    clear hz
    polytime
  · refine PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => ?_
    have : x.1.1 ≤ (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec (encPair encUnary encUnary)))))))
        encUnary x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    have := foldl_mod_le (max x.1.1 1) (by omega)
      (fun acc s => acc + velt x.1.2.2.2.2.1 s * velt x.1.2.2.2.2.2.1
        (zIdx' x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 s x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2))
      ((List.range x.2).take i) 0 (by omega)
    have h2 : max x.1.1 1 ≤ x.1.1 + 1 := by omega
    exact this.trans h2

theorem qEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FVec × FVec × ℕ) × ℕ => qEnt x.1.1 x.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
      (encPair QTMTInst.encFVec encUnary)))) encUnary) encUnary := by
  unfold qEnt
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × ℕ × FVec × FVec × ℕ) × ℕ => x.1) (list := fun x => List.range x.2)
    (init := fun _ => 0)
    (step := fun q acc s => (acc + velt q.2.2.1 s * velt q.2.2.2.1 (q.2.2.2.2 + q.2.1 * s)) %
      max q.1 1)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (B := fun x => x.1.1 + 1) ?_ ?_
  · refine PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => ?_
    have : x.1.1 ≤ (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
        (encPair QTMTInst.encFVec encUnary)))) encUnary x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    have := foldl_mod_le (max x.1.1 1) (by omega)
      (fun acc s => acc + velt x.1.2.2.1 s * velt x.1.2.2.2.1 (x.1.2.2.2.2 + x.1.2.1 * s))
      ((List.range x.2).take i) 0 (by omega)
    have h2 : max x.1.1 1 ≤ x.1.1 + 1 := by omega
    exact this.trans h2

theorem conEnt'_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p dj d1 d2 i r c : γ → ℕ}
    {v T : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hdj : ComputableInPolyTime dj enc encUnary)
    (hd1 : ComputableInPolyTime d1 enc encUnary) (hd2 : ComputableInPolyTime d2 enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hv : ComputableInPolyTime v enc QTMTInst.encFVec)
    (hT : ComputableInPolyTime T enc QTMTInst.encFVec) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => conEnt' (p x) (dj x) (d1 x) (d2 x) (i x) (v x) (T x) (r x) (c x))
      enc encUnary :=
  conEnt'_polyTime.comp (g := fun x => ((p x, d1 x, d2 x, i x, v x, T x, r x, c x), dj x))
    ((hp.prod (hd1.prod (hd2.prod (hi.prod (hv.prod (hT.prod (hr.prod hc))))))).prod hdj)

theorem qEnt_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p dj dl c : γ → ℕ} {v η : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hdj : ComputableInPolyTime dj enc encUnary)
    (hdl : ComputableInPolyTime dl enc encUnary) (hv : ComputableInPolyTime v enc QTMTInst.encFVec)
    (hη : ComputableInPolyTime η enc QTMTInst.encFVec) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => qEnt (p x) (dj x) (dl x) (v x) (η x) (c x)) enc encUnary :=
  qEnt_polyTime.comp (g := fun x => ((p x, dl x, v x, η x, c x), dj x))
    ((hp.prod (hdl.prod (hv.prod (hη.prod hc)))).prod hdj)

/-! ### The matrices of the pencil at a fixed position -/

section Fixed

variable (k : ℕ) (hk : k < 3)
include hk

theorem conM_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => conM z.1 k z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) QTMTInst.encFMat := by
  have e : (fun z : QTMTInst × FVec × FVec => conM z.1 k z.2.1 z.2.2) = fun z =>
      (List.range (z.1.d k)).map fun r => (List.range (z.1.d (othL k))).map fun c =>
        [conEnt' z.1.field.p (z.1.d (othJ k)) (z.1.d 1) (z.1.d 2) k z.2.1 z.2.2 r c] := by
    funext z
    simp only [conM, conEnt_eq hk]
  rw [e]
  let E := encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.1) E QTMTInst.enc := fst _ _
  have hr : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => List.range (z.1.d k)) E
      (encList encUnary) := by
    have := (qdk_polyTime k).comp hI
    polytime
  refine mapWithInput (f := fun (z : QTMTInst × FVec × FVec) (r : ℕ) =>
    (List.range (z.1.d (othL k))).map fun c =>
      [conEnt' z.1.field.p (z.1.d (othJ k)) (z.1.d 1) (z.1.d 2) k z.2.1 z.2.2 r c]) hr ?_
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × FVec × FVec) × ℕ => q.1.1)
      (encPair E encUnary) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hr2 : ComputableInPolyTime (fun q : (QTMTInst × FVec × FVec) × ℕ =>
      List.range (q.1.1.d (othL k))) (encPair E encUnary) (encList encUnary) := by
    have := (qdk_polyTime (othL k)).comp hI2
    polytime
  refine mapWithInput (f := fun (q : (QTMTInst × FVec × FVec) × ℕ) (c : ℕ) =>
    [conEnt' q.1.1.field.p (q.1.1.d (othJ k)) (q.1.1.d 1) (q.1.1.d 2) k q.1.2.1 q.1.2.2 q.2 c])
    hr2 ?_
  have hI3 : ComputableInPolyTime (fun w : ((QTMTInst × FVec × FVec) × ℕ) × ℕ => w.1.1.1)
      (encPair (encPair E encUnary) encUnary) QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have h := conEnt'_polyTime' (enc := encPair (encPair E encUnary) encUnary)
    (p := fun w => w.1.1.1.field.p) (dj := fun w => w.1.1.1.d (othJ k))
    (d1 := fun w => w.1.1.1.d 1) (d2 := fun w => w.1.1.1.d 2) (i := fun _ => k)
    (v := fun w => w.1.1.2.1) (T := fun w => w.1.1.2.2) (r := fun w => w.1.2) (c := fun w => w.2)
    (qp_polyTime.comp hI3) ((qdk_polyTime _).comp hI3) ((qdk_polyTime _).comp hI3)
    ((qdk_polyTime _).comp hI3) (const _) (by polytime) (by polytime) (by polytime) (by polytime)
  polytime

omit hk in
theorem qM_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × FVec => qM z.1 k z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec)) QTMTInst.encFMat := by
  unfold qM
  let E := encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec)
  refine mapWithInput (f := fun (z : QTMTInst × List FVec × FVec) (η : FVec) =>
    (List.range (z.1.d (othL k))).map fun c =>
      [qEnt z.1.field.p (z.1.d (othJ k)) (z.1.d (othL k)) z.2.2 η c]) (by polytime) ?_
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × List FVec × FVec) × FVec => q.1.1)
      (encPair E QTMTInst.encFVec) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hr2 : ComputableInPolyTime (fun q : (QTMTInst × List FVec × FVec) × FVec =>
      List.range (q.1.1.d (othL k))) (encPair E QTMTInst.encFVec) (encList encUnary) := by
    have := (qdk_polyTime (othL k)).comp hI2
    polytime
  refine mapWithInput (f := fun (q : (QTMTInst × List FVec × FVec) × FVec) (c : ℕ) =>
    [qEnt q.1.1.field.p (q.1.1.d (othJ k)) (q.1.1.d (othL k)) q.1.2.2 q.2 c]) hr2 ?_
  have hI3 : ComputableInPolyTime (fun w : ((QTMTInst × List FVec × FVec) × FVec) × ℕ => w.1.1.1)
      (encPair (encPair E QTMTInst.encFVec) encUnary) QTMTInst.enc :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have h := qEnt_polyTime' (enc := encPair (encPair E QTMTInst.encFVec) encUnary)
    (p := fun w => w.1.1.1.field.p) (dj := fun w => w.1.1.1.d (othJ k))
    (dl := fun w => w.1.1.1.d (othL k)) (v := fun w => w.1.1.2.2) (η := fun w => w.1.2)
    (c := fun w => w.2)
    (qp_polyTime.comp hI3) ((qdk_polyTime _).comp hI3) ((qdk_polyTime _).comp hI3)
    (by polytime) (by polytime) (by polytime)
  polytime

theorem penM_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × FVec × FVec => penM z.1 k z.2.1 z.2.2.1 z.2.2.2)
    (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec)
      (encPair QTMTInst.encFVec QTMTInst.encFVec))) QTMTInst.encFMat := by
  let E := encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec)
    (encPair QTMTInst.encFVec QTMTInst.encFVec))
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FVec × FVec × FVec => z.1) E
    QTMTInst.enc := fst _ _
  have hη : ComputableInPolyTime (fun z : QTMTInst × List FVec × FVec × FVec => z.2.1) E
    (encList QTMTInst.encFVec) := (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun z : QTMTInst × List FVec × FVec × FVec => z.2.2.1) E
    QTMTInst.encFVec := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hT : ComputableInPolyTime (fun z : QTMTInst × List FVec × FVec × FVec => z.2.2.2) E
    QTMTInst.encFVec := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hc := (conM_polyTime k hk).comp (g := fun z : QTMTInst × List FVec × FVec × FVec =>
    (z.1, z.2.2.1, z.2.2.2)) (hI.prod (hv.prod hT))
  have hq := (qM_polyTime k).comp (g := fun z : QTMTInst × List FVec × FVec × FVec =>
    (z.1, z.2.1, z.2.2.1)) (hI.prod (hη.prod hv))
  unfold penM
  clear hI hη hv hT
  polytime

end Fixed

/-! ### The lists at a fixed position -/

/-- `crk` at the position `k`. -/
noncomputable def crkK (C k : ℕ) (I : QTMTInst) (T v : FVec) : ℕ :=
  FpLA.rank I.field.p (I.d k + (bB C I k).length) (I.d (othL k)) (penM I k (bB C I k) v T) -
    FpLA.rank I.field.p (bB C I k).length (I.d (othL k)) (qM I k (bB C I k) v)

/-- `hiB` at the position `k`. -/
noncomputable def hiBK (C k : ℕ) (I : QTMTInst) (T : FVec) : Bool :=
  (allVecs I.field.p (I.d (othJ k)) I.budget).any fun v => decide (I.d (othJ k) ≤ 64 * crkK C k I T v)

theorem hiB_eqK (C : ℕ) (I : QTMTInst) (T : FVec) : hiB C I T = hiBK C (uIdx C I) I T := rfl

/-- `penMs` at the position `k`. -/
noncomputable def penMsK (C k : ℕ) (I : QTMTInst) (T : FVec) : List FMat :=
  (List.range (I.d (othJ k))).map fun s => penM I k (bB C I k) (unitV (I.d (othJ k)) s) T

/-- `wB` at the position `k`. -/
noncomputable def wBK (can : ℕ × ℕ × ℕ × List FMat → List FVec) (C k : ℕ) (I : QTMTInst)
    (T : FVec) : List FVec :=
  (can (I.field.p, I.d (othL k) + (I.d k + (bB C I k).length), I.budget,
    (penMsK C k I T).map (padM (I.d (othL k) + (I.d k + (bB C I k).length))
      (I.d k + (bB C I k).length) (I.d (othL k))))).map (List.take (I.d (othL k)))

/-- `eL` at the position `k`. -/
noncomputable def eLK (C k : ℕ) (I : QTMTInst) (T : FVec) (W : List FVec) : List FVec :=
  (penMsK C k I T).flatMap fun M => W.map (mvR I.field.p (I.d k + (bB C I k).length) (I.d (othL k)) M)

/-- `e0B` at the position `k`. -/
noncomputable def e0BK (C k : ℕ) (I : QTMTInst) (T : FVec) (W : List FVec) : List FVec :=
  xPerp I.field.p (I.d k)
    ((xPerp I.field.p (I.d k + (bB C I k).length) (eLK C k I T W)).map (List.take (I.d k)))

/-- `lowAlg` at the position `k`. -/
noncomputable def lowAlgK (can : ℕ × ℕ × ℕ × List FMat → List FVec) (fr : FramesInst → TransOut)
    (C k : ℕ) (g : CallSt) : AltOut :=
  if (xPerp g.1.field.p (g.1.d (othL k)) (wBK can C k g.1 g.1.x)).isEmpty then
    (if (e0BK C k g.1 g.1.x (wBK can C k g.1 g.1.x)).isEmpty then emptyOut else
      (none, coreOf g.1.m (subTr fr g.1 k (e0BK C k g.1 g.1.x (wBK can C k g.1 g.1.x))
        (e0BK C k g.1 g.1.y (wBK can C k g.1 g.1.y)))))
  else
    (none, coreOf g.1.m (subTr fr g.1 (othL k)
      (xPerp g.1.field.p (g.1.d (othL k)) (wBK can C k g.1 g.1.x))
      (xPerp g.1.field.p (g.1.d (othL k)) (wBK can C k g.1 g.1.y))))

theorem lowAlg_eq (can : ℕ × ℕ × ℕ × List FMat → List FVec) (fr : FramesInst → TransOut)
    (C : ℕ) (g : CallSt) : lowAlg can fr C g = lowAlgK can fr C (uIdx C g.1) g := rfl

section FixedLists

variable {C : ℕ} (hC : lcC1 ≤ C) (k : ℕ) (hk : k < 3)
include hC hk

theorem crkK_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => crkK C k z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encUnary := by
  let E := encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.1) E QTMTInst.enc := fst _ _
  have hT : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.2.1) E QTMTInst.encFVec :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.2.2) E QTMTInst.encFVec :=
    (snd _ _).comp (snd _ _)
  have hp := qp_polyTime.comp hI
  have hdk := (qdk_polyTime k).comp hI
  have hdl := (qdk_polyTime (othL k)).comp hI
  have hη := (bB_polyTime hC k).comp hI
  have hpen := (penM_polyTime k hk).comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1, bB C z.1 k, z.2.2, z.2.1)) (hI.prod (hη.prod (hv.prod hT)))
  have hq := (qM_polyTime k).comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1, bB C z.1 k, z.2.2)) (hI.prod (hη.prod hv))
  have hlen : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => (bB C z.1 k).length) E
      encUnary := by clear hpen hq; polytime
  have hr1 := FpLA.rank_polyTime.comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1.field.p, z.1.d k + (bB C z.1 k).length, z.1.d (othL k), penM z.1 k (bB C z.1 k) z.2.2 z.2.1))
    (hp.prod ((unary_add' hdk hlen).prod (hdl.prod hpen)))
  have hr2 := FpLA.rank_polyTime.comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1.field.p, (bB C z.1 k).length, z.1.d (othL k), qM z.1 k (bB C z.1 k) z.2.2))
    (hp.prod (hlen.prod (hdl.prod hq)))
  unfold crkK
  exact unary_sub' hr1 hr2

theorem hiBK_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => hiBK C k z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) encBool := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1)
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.enc := fst _ _
  have hl := allVecs_polyTime' (qp_polyTime.comp hI) ((qdk_polyTime (othJ k)).comp hI)
    (qbudget_polyTime.comp hI)
  unfold hiBK
  refine anyWithInput hl ?_
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × FVec) × FVec => q.1.1)
      (encPair (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFVec) QTMTInst.enc :=
    (fst _ _).comp (fst _ _)
  have hc := (crkK_polyTime hC k hk).comp (g := fun q : (QTMTInst × FVec) × FVec =>
    (q.1.1, q.1.2, q.2)) (hI2.prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  have hj := (qdk_polyTime (othJ k)).comp hI2
  polytime

theorem penMsK_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => penMsK C k z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFMat) := by
  let E := encPair QTMTInst.enc QTMTInst.encFVec
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1) E QTMTInst.enc := fst _ _
  have hr : ComputableInPolyTime (fun z : QTMTInst × FVec => List.range (z.1.d (othJ k))) E
      (encList encUnary) := by
    have := (qdk_polyTime (othJ k)).comp hI
    polytime
  unfold penMsK
  refine mapWithInput (f := fun (z : QTMTInst × FVec) (s : ℕ) =>
    penM z.1 k (bB C z.1 k) (unitV (z.1.d (othJ k)) s) z.2) hr ?_
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × FVec) × ℕ => q.1.1) (encPair E encUnary)
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hη := (bB_polyTime hC k).comp hI2
  have hu := GroupIso.Deg2.Alg2.FpA.unitV_polyTime.comp
    (g := fun q : (QTMTInst × FVec) × ℕ => (q.1.1.d (othJ k), q.2))
    ((((qdk_polyTime (othJ k)).comp hI2)).prod (snd _ _))
  exact (penM_polyTime k hk).comp (g := fun q : (QTMTInst × FVec) × ℕ =>
    (q.1.1, bB C q.1.1 k, unitV (q.1.1.d (othJ k)) q.2, q.1.2))
    (hI2.prod (hη.prod (hu.prod ((snd _ _).comp (fst _ _)))))

omit hk in
theorem nRK_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.d k + (bB C I k).length)
    QTMTInst.enc encUnary := by
  have hd := qdk_polyTime k
  have hη := bB_polyTime hC k
  polytime

theorem wBK_polyTime {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ComputableInPolyTime can encCanIn (encList encFVec)) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => wBK can C k z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFVec) := by
  let E := encPair QTMTInst.enc QTMTInst.encFVec
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1) E QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hb := qbudget_polyTime.comp hI
  have hdl := (qdk_polyTime (othL k)).comp hI
  have hnR := (nRK_polyTime hC k).comp hI
  have hn := unary_add' hdl hnR
  have hM := penMsK_polyTime hC k hk
  have hP : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (penMsK C k z.1 z.2).map (padM (z.1.d (othL k) + (z.1.d k + (bB C z.1 k).length))
        (z.1.d k + (bB C z.1 k).length) (z.1.d (othL k)))) E (encList QTMTInst.encFMat) := by
    refine mapWithInput (f := fun (z : QTMTInst × FVec) (M : FMat) =>
      padM (z.1.d (othL k) + (z.1.d k + (bB C z.1 k).length)) (z.1.d k + (bB C z.1 k).length)
        (z.1.d (othL k)) M) hM ?_
    exact padM_polyTime.comp (g := fun q : (QTMTInst × FVec) × FMat =>
      (q.1.1.d (othL k) + (q.1.1.d k + (bB C q.1.1 k).length), q.1.1.d k + (bB C q.1.1 k).length,
        q.1.1.d (othL k), q.2))
      ((hn.comp (fst _ _)).prod ((hnR.comp (fst _ _)).prod ((hdl.comp (fst _ _)).prod (snd _ _))))
  have hc := hcan.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, z.1.d (othL k) + (z.1.d k + (bB C z.1 k).length), z.1.budget,
      (penMsK C k z.1 z.2).map (padM (z.1.d (othL k) + (z.1.d k + (bB C z.1 k).length))
        (z.1.d k + (bB C z.1 k).length) (z.1.d (othL k))))) (hp.prod (hn.prod (hb.prod hP)))
  unfold wBK
  refine mapWithInput (f := fun (z : QTMTInst × FVec) (v : FVec) => v.take (z.1.d (othL k))) hc ?_
  exact (show ComputableInPolyTime (fun q : List FElt × ℕ => q.1.take q.2)
    (encPair QTMTInst.encFVec encUnary) QTMTInst.encFVec by polytime).comp
    (g := fun q : (QTMTInst × FVec) × FVec => (q.2, q.1.1.d (othL k)))
    ((snd _ _).prod (hdl.comp (fst _ _)))

theorem eLK_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × List FVec => eLK C k z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encList QTMTInst.encFVec)))
    (encList QTMTInst.encFVec) := by
  let E := encPair QTMTInst.enc (encPair QTMTInst.encFVec (encList QTMTInst.encFVec))
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × List FVec => z.1) E QTMTInst.enc :=
    fst _ _
  have hM := (penMsK_polyTime hC k hk).comp (g := fun z : QTMTInst × FVec × List FVec =>
    (z.1, z.2.1)) (hI.prod ((fst _ _).comp (snd _ _)))
  unfold eLK
  refine flatMapWithInput hM ?_
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × FVec × List FVec) × FMat => q.1.1)
      (encPair E QTMTInst.encFMat) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hW : ComputableInPolyTime (fun q : (QTMTInst × FVec × List FVec) × FMat => q.1.2.2)
      (encPair E QTMTInst.encFMat) (encList QTMTInst.encFVec) :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  refine mapWithInput (f := fun (q : (QTMTInst × FVec × List FVec) × FMat) (w : FVec) =>
    mvR q.1.1.field.p (q.1.1.d k + (bB C q.1.1 k).length) (q.1.1.d (othL k)) q.2 w) hW ?_
  have hI3 : ComputableInPolyTime (fun w : ((QTMTInst × FVec × List FVec) × FMat) × FVec => w.1.1.1)
      (encPair (encPair E QTMTInst.encFMat) QTMTInst.encFVec) QTMTInst.enc :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  exact mvR_polyTime.comp (g := fun w : ((QTMTInst × FVec × List FVec) × FMat) × FVec =>
    (w.1.1.1.field.p, w.1.1.1.d k + (bB C w.1.1.1 k).length, w.1.1.1.d (othL k), w.1.2, w.2))
    ((qp_polyTime.comp hI3).prod (((nRK_polyTime hC k).comp hI3).prod
      (((qdk_polyTime (othL k)).comp hI3).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))))

theorem e0BK_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × List FVec => e0BK C k z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec (encList QTMTInst.encFVec)))
    (encList QTMTInst.encFVec) := by
  let E := encPair QTMTInst.enc (encPair QTMTInst.encFVec (encList QTMTInst.encFVec))
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × List FVec => z.1) E QTMTInst.enc :=
    fst _ _
  have hp := qp_polyTime.comp hI
  have hdk := (qdk_polyTime k).comp hI
  have hnR := (nRK_polyTime hC k).comp hI
  have hE := eLK_polyTime hC k hk
  have hX := xPerp_polyTime.comp (g := fun z : QTMTInst × FVec × List FVec =>
    (z.1.field.p, z.1.d k + (bB C z.1 k).length, eLK C k z.1 z.2.1 z.2.2)) (hp.prod (hnR.prod hE))
  have hT : ComputableInPolyTime (fun z : QTMTInst × FVec × List FVec =>
      (xPerp z.1.field.p (z.1.d k + (bB C z.1 k).length) (eLK C k z.1 z.2.1 z.2.2)).map
        (List.take (z.1.d k))) E (encList QTMTInst.encFVec) := by
    refine mapWithInput (f := fun (z : QTMTInst × FVec × List FVec) (v : FVec) => v.take (z.1.d k))
      hX ?_
    exact (show ComputableInPolyTime (fun q : List FElt × ℕ => q.1.take q.2)
      (encPair QTMTInst.encFVec encUnary) QTMTInst.encFVec by polytime).comp
      (g := fun q : (QTMTInst × FVec × List FVec) × FVec => (q.2, q.1.1.d k))
      ((snd _ _).prod (hdk.comp (fst _ _)))
  unfold e0BK
  exact xPerp_polyTime.comp (g := fun z : QTMTInst × FVec × List FVec =>
    (z.1.field.p, z.1.d k, (xPerp z.1.field.p (z.1.d k + (bB C z.1 k).length)
      (eLK C k z.1 z.2.1 z.2.2)).map (List.take (z.1.d k)))) (hp.prod (hdk.prod hT))

theorem lowAlgK_polyTime {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ComputableInPolyTime can encCanIn (encList encFVec))
    {fr : FramesInst → TransOut} (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (lowAlgK can fr C k) encCallSt encAlt := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have hdk := (qdk_polyTime k).comp hI
  have hdl := (qdk_polyTime (othL k)).comp hI
  have hx := qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp hI
  have hWx := (wBK_polyTime hC k hk hcan).comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hWy := (wBK_polyTime hC k hk hcan).comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hPx := xPerp_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d (othL k), wBK can C k f.1 f.1.x)) (hp.prod (hdl.prod hWx))
  have hPy := xPerp_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d (othL k), wBK can C k f.1 f.1.y)) (hp.prod (hdl.prod hWy))
  have hEx := (e0BK_polyTime hC k hk).comp (g := fun f : CallSt =>
    (f.1, f.1.x, wBK can C k f.1 f.1.x)) (hI.prod (hx.prod hWx))
  have hEy := (e0BK_polyTime hC k hk).comp (g := fun f : CallSt =>
    (f.1, f.1.y, wBK can C k f.1 f.1.y)) (hI.prod (hy.prod hWy))
  have hS1 := (subTr_polyTime hfr k).comp (g := fun f : CallSt =>
    (f.1, e0BK C k f.1 f.1.x (wBK can C k f.1 f.1.x), e0BK C k f.1 f.1.y (wBK can C k f.1 f.1.y)))
    (hI.prod (hEx.prod hEy))
  have hS2 := (subTr_polyTime hfr (othL k)).comp (g := fun f : CallSt =>
    (f.1, xPerp f.1.field.p (f.1.d (othL k)) (wBK can C k f.1 f.1.x),
      xPerp f.1.field.p (f.1.d (othL k)) (wBK can C k f.1 f.1.y))) (hI.prod (hPx.prod hPy))
  have hc1 := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 k
    (e0BK C k f.1 f.1.x (wBK can C k f.1 f.1.x)) (e0BK C k f.1 f.1.y (wBK can C k f.1 f.1.y))))
    (hm.prod hS1)
  have hc2 := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 (othL k)
    (xPerp f.1.field.p (f.1.d (othL k)) (wBK can C k f.1 f.1.x))
    (xPerp f.1.field.p (f.1.d (othL k)) (wBK can C k f.1 f.1.y)))) (hm.prod hS2)
  have hb1 := (show ComputableInPolyTime (fun l : List FVec => l.isEmpty)
    (encList QTMTInst.encFVec) encBool by polytime).comp hPx
  have hb2 := (show ComputableInPolyTime (fun l : List FVec => l.isEmpty)
    (encList QTMTInst.encFVec) encBool by polytime).comp hEx
  have ho1 : ComputableInPolyTime (fun f : CallSt => ((none, coreOf f.1.m (subTr fr f.1 k
      (e0BK C k f.1 f.1.x (wBK can C k f.1 f.1.x)) (e0BK C k f.1 f.1.y
        (wBK can C k f.1 f.1.y)))) : AltOut)) encCallSt encAlt := (const _).prod hc1
  have ho2 : ComputableInPolyTime (fun f : CallSt => ((none, coreOf f.1.m (subTr fr f.1 (othL k)
      (xPerp f.1.field.p (f.1.d (othL k)) (wBK can C k f.1 f.1.x))
      (xPerp f.1.field.p (f.1.d (othL k)) (wBK can C k f.1 f.1.y)))) : AltOut)) encCallSt encAlt :=
    (const _).prod hc2
  unfold lowAlgK
  exact ite' hb1 (ite' hb2 (const _) ho1) ho2

end FixedLists

/-! ### The algorithm -/

/-- **The algorithm of the unbalanced one-pair pattern is computed in polynomial time** when the
algorithm of the high-rank marked family, the algorithm of the canonical subspace and the
algorithm of `transport:frames` are. -/
theorem unbalWith_polyTime {C : ℕ} (hC : lcC1 ≤ C) {algH : CallSt → AltOut}
    (hH : ComputableInPolyTime algH encCallSt encAlt) {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ComputableInPolyTime can encCanIn (encList encFVec))
    {fr : FramesInst → TransOut} (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (unbalWith algH can fr C) encCallSt encAlt := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hu := (uIdx_polyTime hC).comp hI
  have hx := qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp hI
  have hbx : ComputableInPolyTime (fun f : CallSt => hiB C f.1 f.1.x) encCallSt encBool := by
    simp only [hiB_eqK]
    exact dispatch3 (F := fun k (f : CallSt) => hiBK C k f.1 f.1.x) hu (fun f => uIdx_lt C f.1)
      fun k hk => (hiBK_polyTime hC k hk).comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hby : ComputableInPolyTime (fun f : CallSt => hiB C f.1 f.1.y) encCallSt encBool := by
    simp only [hiB_eqK]
    exact dispatch3 (F := fun k (f : CallSt) => hiBK C k f.1 f.1.y) hu (fun f => uIdx_lt C f.1)
      fun k hk => (hiBK_polyTime hC k hk).comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hlow : ComputableInPolyTime (lowAlg can fr C) encCallSt encAlt := by
    have e : lowAlg can fr C = fun f => lowAlgK can fr C (uIdx C f.1) f :=
      funext fun f => lowAlg_eq can fr C f
    rw [e]
    exact dispatch3 (F := fun k (f : CallSt) => lowAlgK can fr C k f) hu (fun f => uIdx_lt C f.1)
      fun k hk => lowAlgK_polyTime hC k hk hcan hfr
  have hand : ComputableInPolyTime (fun f : CallSt => hiB C f.1 f.1.x && hiB C f.1 f.1.y)
      encCallSt encBool := by clear hlow; polytime
  have hor : ComputableInPolyTime (fun f : CallSt => hiB C f.1 f.1.x || hiB C f.1 f.1.y)
      encCallSt encBool := by clear hlow hand; polytime
  unfold unbalWith
  exact ite' hand hH (ite' hor (const _) hlow)

end GroupIso.W17Unbal
