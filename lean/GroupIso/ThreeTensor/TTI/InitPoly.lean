import GroupIso.ThreeTensor.TTI.InitCall
import GroupIso.Deg2.Alg.PolyTime
import GroupIso.Deg2.Alg.Main
import GroupIso.GroupIsoSec.ModuleTransport.SocleAlg

/-!
# The initial call: polynomial time

Not a section of the paper: the list functions of the initial call (`rootCall`) and of the
recovery of the answer (`recover`) are polynomial-time. The vectors of `F_p^{n f}` are enumerated
by `allVecs` (at most `budget` of them), and every other step is linear algebra on lists.
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_polyTime' mulVecF mulVecF_polyTime')
open GroupIso.Deg2.Alg (CallSt encCallSt)

/-- The encoding of a field presentation. -/
abbrev encFld : ℕ × List ℕ ↪ List Bool := encPair encUnary (encList encUnary)

section Helpers

variable {γ : Type} {enc : γ ↪ List Bool}

theorem blockPerm_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat => blockPerm ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat))) (encList encUnary) := by
  have hl : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat =>
      allVecs x.1.1 (x.2.1 * (x.1.2.length - 1)) x.2.2.1)
      (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
      (encList QTMTInst.encFVec) :=
    allVecs_polyTime' (by polytime) (by polytime) (by polytime)
  have hE : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat =>
      FqLA.expandMat ⟨x.1.1, x.1.2⟩ x.2.1 x.2.1 x.2.2.2)
      (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat))) QTMTInst.encFMat :=
    FqLA.expandMat_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have hbody : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FVec =>
      @List.idxOf _ instBEqOfDecidableEq
        (mulVecF q.1.1.1 (q.1.2.1 * (q.1.1.2.length - 1))
          (FqLA.expandMat ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.1 q.1.2.2.2) q.2)
        (allVecs q.1.1.1 (q.1.2.1 * (q.1.1.2.length - 1)) q.1.2.2.1))
      (encPair (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
        QTMTInst.encFVec) encUnary := by
    have h : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FVec =>
        (allVecs q.1.1.1 (q.1.2.1 * (q.1.1.2.length - 1)) q.1.2.2.1,
          mulVecF q.1.1.1 (q.1.2.1 * (q.1.1.2.length - 1))
            (FqLA.expandMat ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.1 q.1.2.2.2) q.2))
        (encPair (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
          QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec) := by
      have h1 := ComputableInPolyTime.fst
        (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat))) QTMTInst.encFVec
      have h2 := ComputableInPolyTime.snd
        (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat))) QTMTInst.encFVec
      have hl1 := hl.comp (g := fun q : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FVec => q.1) h1
      have hE1 := hE.comp (g := fun q : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FVec => q.1) h1
      have hm1 : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FVec =>
          mulVecF q.1.1.1 (q.1.2.1 * (q.1.1.2.length - 1))
            (FqLA.expandMat ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.1 q.1.2.2.2) q.2)
          (encPair (encPair encFld (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
            QTMTInst.encFVec) QTMTInst.encFVec :=
        mulVecF_polyTime' (by clear hl hE hl1 hE1; polytime) (by clear hl hE hl1 hE1; polytime)
          hE1 h2
      exact hl1.prod hm1
    exact (ComputableInPolyTime.idxOf QTMTInst.encFVec).comp h
  unfold blockPerm
  exact mapWithInput (f := fun (x : (ℕ × List ℕ) × ℕ × ℕ × FMat) (w : FVec) =>
    @List.idxOf _ instBEqOfDecidableEq
      (mulVecF x.1.1 (x.2.1 * (x.1.2.length - 1))
        (FqLA.expandMat ⟨x.1.1, x.1.2⟩ x.2.1 x.2.1 x.2.2.2) w)
      (allVecs x.1.1 (x.2.1 * (x.1.2.length - 1)) x.2.2.1)) hl hbody

@[fun_prop]
theorem blockPerm_polyTime' {p n b : γ → ℕ} {poly : γ → List ℕ} {G : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hG : ComputableInPolyTime G enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => blockPerm ⟨p x, poly x⟩ (n x) (b x) (G x)) enc
      (encList encUnary) :=
  blockPerm_polyTime.comp (g := fun x => ((p x, poly x), n x, b x, G x))
    ((hp.prod hpoly).prod (hn.prod (hb.prod hG)))

@[fun_prop]
theorem nVecs_polyTime' {p n b : γ → ℕ} {poly : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => nVecs ⟨p x, poly x⟩ (n x) (b x)) enc encUnary := by
  have h : ComputableInPolyTime (fun x => allVecs (p x) (n x * ((poly x).length - 1)) (b x)) enc
      (encList QTMTInst.encFVec) := allVecs_polyTime' hp (by polytime) hb
  unfold nVecs
  exact (ComputableInPolyTime.length_list _).comp h

theorem transposeL_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => transposeL x.1 x.2)
    (encPair encUnary QTMTInst.encFMat) QTMTInst.encFMat :=
  FqLA.cols_polyTime (n := fun x : ℕ × FMat => x.1) (m := fun x => x.1) (A := fun x => x.2)
    (by polytime) (by polytime) (by polytime)

@[fun_prop]
theorem transposeL_polyTime' {k : γ → ℕ} {A : γ → FMat} (hk : ComputableInPolyTime k enc encUnary)
    (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => transposeL (k x) (A x)) enc QTMTInst.encFMat :=
  transposeL_polyTime.comp (g := fun x => (k x, A x)) (hk.prod hA)

@[fun_prop]
theorem repM_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {G : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hG : ComputableInPolyTime G enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => repM ⟨p x, poly x⟩ (n x) (G x)) enc QTMTInst.encFMat := by
  have hE : ComputableInPolyTime (fun x => FqLA.expandMat ⟨p x, poly x⟩ (n x) (n x)
      (transposeL (n x) (G x))) enc QTMTInst.encFMat :=
    FqLA.expandMat_polyTime hp hpoly hn hn (transposeL_polyTime' hn hG)
  unfold repM
  exact transposeL_polyTime' (by simp only [FieldPres.deg]; polytime) hE

end Helpers

section Helpers2

variable {γ : Type} {enc : γ ↪ List Bool}

theorem foldl_mod_le'' (m : ℕ) (hm : 0 < m) (g : ℕ → ℕ → ℕ) (l : List ℕ) (init : ℕ)
    (hinit : init ≤ m) : l.foldl (fun acc j => g acc j % m) init ≤ m := by
  induction l generalizing init with
  | nil => exact hinit
  | cons j l ih => exact ih _ (Nat.mod_lt _ hm).le

theorem trVal_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FElt => trVal ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encFld (encPair encUnary (encList encUnary))) encUnary := by
  unfold trVal
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × List ℕ) × ℕ × FElt => x)
    (list := fun x => List.range (FieldPres.deg ⟨x.1.1, x.1.2⟩)) (init := fun _ => 0)
    (step := fun q acc t => (acc + (FqLA.red ⟨q.1.1, q.1.2⟩
      (List.replicate (t + q.2.1) 0 ++ q.2.2)).getD t 0) % max q.1.1 1)
    (by polytime) (by simp only [FieldPres.deg]; polytime) (by polytime) ?_
    (B := fun x => x.1.1 + 1) ?_ ?_
  · have hr : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × ℕ × FElt) × ℕ) × ℕ =>
        FqLA.red ⟨q.1.1.1.1, q.1.1.1.2⟩ (List.replicate (q.2 + q.1.1.2.1) 0 ++ q.1.1.2.2))
        (encPair (encPair (encPair encFld (encPair encUnary (encList encUnary))) encUnary)
          encUnary) (encList encUnary) :=
      FqLA.red_polyTime (by polytime) (by polytime) (by polytime)
    polytime
  · refine PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => ?_
    have : x.1.1 ≤ (encPair encFld (encPair encUnary (encList encUnary)) x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    have := foldl_mod_le'' (max x.1.1 1) (by omega)
      (fun acc t => acc + (FqLA.red ⟨x.1.1, x.1.2⟩
        (List.replicate (t + x.2.1) 0 ++ x.2.2)).getD t 0)
      ((List.range (FieldPres.deg ⟨x.1.1, x.1.2⟩)).take i) 0 (by omega)
    have h2 : max x.1.1 1 ≤ x.1.1 + 1 := by omega
    exact this.trans h2

@[fun_prop]
theorem trVal_polyTime' {p s : γ → ℕ} {poly : γ → List ℕ} {e : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hs : ComputableInPolyTime s enc encUnary)
    (he : ComputableInPolyTime e enc (encList encUnary)) :
    ComputableInPolyTime (fun x => trVal ⟨p x, poly x⟩ (s x) (e x)) enc encUnary :=
  trVal_polyTime.comp (g := fun x => ((p x, poly x), s x, e x)) ((hp.prod hpoly).prod (hs.prod he))

/-- The entry `(i, j, k)` of an array, with default `[]`. -/
theorem arrEntry_polyTime : ComputableInPolyTime
    (fun x : List (List FVec) × ℕ × ℕ × ℕ => ((x.1.getD x.2.1 []).getD x.2.2.1 []).getD x.2.2.2 [])
    (encPair (encList (encList QTMTInst.encFVec)) (encPair encUnary (encPair encUnary encUnary)))
    (encList encUnary) :=
  listGetDWithInput (listGetDWithInput (listGetDWithInput (by polytime) (by polytime) [])
    (by polytime) []) (by polytime) []

@[fun_prop]
theorem arrEntry_polyTime' {T : γ → List (List FVec)} {i j k : γ → ℕ}
    (hT : ComputableInPolyTime T enc (encList (encList QTMTInst.encFVec)))
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => (((T x).getD (i x) []).getD (j x) []).getD (k x) []) enc
      (encList encUnary) :=
  arrEntry_polyTime.comp (g := fun x => (T x, i x, j x, k x)) (hT.prod (hi.prod (hj.prod hk)))

/-- The parameters of the coordinate list. -/
abbrev XQ : Type := ((ℕ × List ℕ) × ℕ × ℕ × ℕ) × List (List FVec)

/-- Their encoding. -/
abbrev eX : XQ ↪ List Bool :=
  encPair (encPair encFld (encPair encUnary (encPair encUnary encUnary)))
    (encList (encList QTMTInst.encFVec))

theorem xList_polyTime : ComputableInPolyTime
    (fun x : XQ => xList ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) eX
      QTMTInst.encFVec := by
  -- the parameters, as functions of `(x, i)`
  have hf : ComputableInPolyTime (fun q : XQ × ℕ => q.1.1.1.2.length - 1) (encPair eX encUnary)
      encUnary := by polytime
  have hd2 : ComputableInPolyTime (fun q : XQ × ℕ => q.1.1.2.2.1 * (q.1.1.1.2.length - 1) *
      (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) (encPair eX encUnary) encUnary := by polytime
  have hd3 : ComputableInPolyTime (fun q : XQ × ℕ => q.1.1.2.2.2 * (q.1.1.1.2.length - 1))
      (encPair eX encUnary) encUnary := by polytime
  have hi : ComputableInPolyTime (fun q : XQ × ℕ => q.2) (encPair eX encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have ha : ComputableInPolyTime (fun q : XQ × ℕ => q.2 /
      (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))))
      (encPair eX encUnary) encUnary := by clear hf hd3; polytime
  have hr : ComputableInPolyTime (fun q : XQ × ℕ => q.2 %
      (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))))
      (encPair eX encUnary) encUnary := by clear hf hd3 ha; polytime
  have hb : ComputableInPolyTime (fun q : XQ × ℕ => q.2 %
      (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) /
        (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) (encPair eX encUnary) encUnary := by
    clear hf ha; polytime
  have hc : ComputableInPolyTime (fun q : XQ × ℕ => q.2 %
      (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) %
        (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) (encPair eX encUnary) encUnary := by
    clear hf ha hb; polytime
  have hs : ComputableInPolyTime (fun q : XQ × ℕ =>
      q.2 / (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) %
          (q.1.1.1.2.length - 1) +
        q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) /
          (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) % (q.1.1.1.2.length - 1) +
        q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) %
          (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) % (q.1.1.1.2.length - 1))
      (encPair eX encUnary) encUnary :=
    unary_add' (unary_add' (unary_mod' ha hf) (unary_mod' hb hf)) (unary_mod' hc hf)
  have he := arrEntry_polyTime' (T := fun q : XQ × ℕ => q.1.2)
    (i := fun q => q.2 / (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) *
      (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) / (q.1.1.1.2.length - 1))
    (j := fun q => q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) *
      (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) / (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) /
        (q.1.1.1.2.length - 1))
    (k := fun q => q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) *
      (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) % (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) /
        (q.1.1.1.2.length - 1))
    (by polytime) (unary_div' ha hf) (unary_div' hb hf) (unary_div' hc hf)
  have htr := trVal_polyTime' (p := fun q : XQ × ℕ => q.1.1.1.1) (poly := fun q => q.1.1.1.2)
    (by polytime) (by polytime) hs he
  have hbody : ComputableInPolyTime (fun q : XQ × ℕ =>
      [trVal ⟨q.1.1.1.1, q.1.1.1.2⟩
        (q.2 / (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) %
            (q.1.1.1.2.length - 1) +
          q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) /
            (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) % (q.1.1.1.2.length - 1) +
          q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) * (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) %
            (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) % (q.1.1.1.2.length - 1))
        (((q.1.2.getD (q.2 / (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) *
            (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) / (q.1.1.1.2.length - 1)) []).getD
          (q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) *
            (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) / (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) /
              (q.1.1.1.2.length - 1)) []).getD
          (q.2 % (q.1.1.2.2.1 * (q.1.1.1.2.length - 1) *
            (q.1.1.2.2.2 * (q.1.1.1.2.length - 1))) % (q.1.1.2.2.2 * (q.1.1.1.2.length - 1)) /
              (q.1.1.1.2.length - 1)) [])])
      (encPair eX encUnary) (encList encUnary) :=
    ComputableInPolyTime.cons' htr (ComputableInPolyTime.const _)
  have hl : ComputableInPolyTime (fun x : XQ => List.range (x.1.2.1 * (x.1.1.2.length - 1) *
      (x.1.2.2.1 * (x.1.1.2.length - 1) * (x.1.2.2.2 * (x.1.1.2.length - 1) * 1)) + 0)) eX
      (encList encUnary) := by clear hf hd2 hd3 hi ha hr hb hc hs he htr hbody; polytime
  exact mapWithInput hl hbody

end Helpers2

section Helpers3

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The parameters `(field, n₁, n₂, n₃, budget)` of an instance. -/
abbrev PQ : Type := (ℕ × List ℕ) × ℕ × ℕ × ℕ × ℕ

/-- Their encoding. -/
abbrev ePQ : PQ ↪ List Bool :=
  encPair encFld (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

@[fun_prop]
theorem map_add_polyTime' {l : γ → List ℕ} {c : γ → ℕ}
    (hl : ComputableInPolyTime l enc (encList encUnary))
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => (l x).map fun z => z + c x) enc (encList encUnary) :=
  mapWithInput (f := fun x z => z + c x) hl
    (unary_add' (ComputableInPolyTime.snd _ _) (hc.comp (ComputableInPolyTime.fst _ _)))

theorem triPerm_polyTime : ComputableInPolyTime
    (fun x : PQ × MatTriple =>
      triPerm ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair ePQ TI3CosetInst.encTriple) (encList encUnary) := by
  unfold triPerm
  have b1 : ComputableInPolyTime (fun x : PQ × MatTriple =>
      blockPerm ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.2.2 x.2.1) (encPair ePQ TI3CosetInst.encTriple)
      (encList encUnary) := by polytime
  have b2 : ComputableInPolyTime (fun x : PQ × MatTriple =>
      blockPerm ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 x.1.2.2.2.2 x.2.2.1)
      (encPair ePQ TI3CosetInst.encTriple) (encList encUnary) := by polytime
  have b3 : ComputableInPolyTime (fun x : PQ × MatTriple =>
      blockPerm ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.2.1 x.1.2.2.2.2 x.2.2.2)
      (encPair ePQ TI3CosetInst.encTriple) (encList encUnary) := by polytime
  have v1 : ComputableInPolyTime (fun x : PQ × MatTriple =>
      nVecs ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.2.2) (encPair ePQ TI3CosetInst.encTriple)
      encUnary := by polytime
  have v2 : ComputableInPolyTime (fun x : PQ × MatTriple =>
      nVecs ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 x.1.2.2.2.2) (encPair ePQ TI3CosetInst.encTriple)
      encUnary := by polytime
  exact ComputableInPolyTime.listAppend' b1 (map_add_polyTime'
    (ComputableInPolyTime.listAppend' b2 (map_add_polyTime' b3 v2)) v1)

theorem unitVecs_polyTime : ComputableInPolyTime unitVecs encUnary
    (encList QTMTInst.encFVec) := by
  unfold unitVecs; polytime

theorem zeroVec_polyTime : ComputableInPolyTime zeroVec encUnary QTMTInst.encFVec := by
  unfold zeroVec; polytime

end Helpers3

section Root

/-- The encoding of the tuple form of `TI3CosetInst`. -/
noncomputable abbrev encTupC : TI3CosetInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
      (encPair (encList (encList QTMTInst.encFVec))
        (encPair (encList TI3CosetInst.encTriple) encUnary))))))

/-- The tuple form of the initial call. -/
def rootTuple (t : TI3CosetInst.Tuple) : QTMTInst.Tuple :=
  ((t.1.1, [0, 1]), mTri ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2,
    t.2.2.2.2.2.2.1.map (triPerm ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2),
    dimsOf ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1,
    t.2.2.2.2.2.2.1.map (fun g => [repM ⟨t.1.1, t.1.2⟩ t.2.1 g.1,
      repM ⟨t.1.1, t.1.2⟩ t.2.2.1 g.2.1, repM ⟨t.1.1, t.1.2⟩ t.2.2.2.1 g.2.2]),
    [[(0, false, 0), (1, false, 0), (2, false, 0)]], [],
    unitVecs (t.2.1 * (t.1.2.length - 1) * (t.2.2.1 * (t.1.2.length - 1) *
      (t.2.2.2.1 * (t.1.2.length - 1) * 1)) + 0),
    t.2.2.2.2.2.2.1.map (fun _ => zeroVec (t.2.1 * (t.1.2.length - 1) *
      (t.2.2.1 * (t.1.2.length - 1) * (t.2.2.2.1 * (t.1.2.length - 1) * 1)) + 0)),
    xList ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1,
    xList ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)

theorem rootQ_eq (I : TI3CosetInst) :
    rootQ I = QTMTInst.equivTuple.symm (rootTuple (TI3CosetInst.equivTuple I)) := by
  rcases I with ⟨⟨p, poly⟩, n₁, n₂, n₃, T, T', gens, budget⟩
  rfl

theorem rootTuple_polyTime : ComputableInPolyTime rootTuple encTupC GroupIso.Deg2.Alg.encQT := by
  have hq : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      ((t.1.1, t.1.2), t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2.2)) encTupC ePQ := by polytime
  have hp : ComputableInPolyTime (fun t : TI3CosetInst.Tuple => t.1.1) encTupC encUnary := by
    clear hq; polytime
  have hpoly : ComputableInPolyTime (fun t : TI3CosetInst.Tuple => t.1.2) encTupC
      (encList encUnary) := by clear hq hp; polytime
  have hb : ComputableInPolyTime (fun t : TI3CosetInst.Tuple => t.2.2.2.2.2.2.2) encTupC
      encUnary := by clear hq hp hpoly; polytime
  have hm : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      mTri ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2) encTupC encUnary :=
    unary_add' (nVecs_polyTime' hp hpoly (by clear hq hp hpoly hb; polytime) hb)
      (unary_add' (nVecs_polyTime' hp hpoly (by clear hq hp hpoly hb; polytime) hb)
        (nVecs_polyTime' hp hpoly (by clear hq hp hpoly hb; polytime) hb))
  have hf : ComputableInPolyTime (fun x : TI3CosetInst.Tuple × MatTriple =>
      triPerm ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.2.2.2 x.2)
      (encPair encTupC TI3CosetInst.encTriple) (encList encUnary) :=
    triPerm_polyTime.comp (g := fun x : TI3CosetInst.Tuple × MatTriple =>
      (((x.1.1.1, x.1.1.2), x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.2.2.2), x.2))
      (by clear hq hm hp hpoly hb; polytime)
  have hg : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      t.2.2.2.2.2.2.1.map (triPerm ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2))
      encTupC (encList (encList encUnary)) :=
    mapWithInput (encA := TI3CosetInst.encTriple) (encB := encList encUnary) (encIn := encTupC)
      (list := fun t : TI3CosetInst.Tuple => t.2.2.2.2.2.2.1)
      (f := fun t g => triPerm ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2 g)
      (by clear hq hm hp hpoly hb hf; polytime) hf
  have hr : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      t.2.2.2.2.2.2.1.map (fun g => [repM ⟨t.1.1, t.1.2⟩ t.2.1 g.1,
        repM ⟨t.1.1, t.1.2⟩ t.2.2.1 g.2.1, repM ⟨t.1.1, t.1.2⟩ t.2.2.2.1 g.2.2]))
      encTupC (encList (encList QTMTInst.encFMat)) :=
    mapWithInput (encA := TI3CosetInst.encTriple) (encB := encList QTMTInst.encFMat)
      (encIn := encTupC) (list := fun t : TI3CosetInst.Tuple => t.2.2.2.2.2.2.1)
      (f := fun t g => [repM ⟨t.1.1, t.1.2⟩ t.2.1 g.1,
        repM ⟨t.1.1, t.1.2⟩ t.2.2.1 g.2.1, repM ⟨t.1.1, t.1.2⟩ t.2.2.2.1 g.2.2])
      (by clear hq hm hg hf hp hpoly hb; polytime) (by clear hq hm hg hf hp hpoly hb; polytime)
  have hx : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      xList ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1) encTupC QTMTInst.encFVec :=
    xList_polyTime.comp (g := fun t : TI3CosetInst.Tuple =>
      (((t.1.1, t.1.2), t.2.1, t.2.2.1, t.2.2.2.1), t.2.2.2.2.1))
      (by clear hq hm hg hr hf hp hpoly hb; polytime)
  have hy : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      xList ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.1) encTupC QTMTInst.encFVec :=
    xList_polyTime.comp (g := fun t : TI3CosetInst.Tuple =>
      (((t.1.1, t.1.2), t.2.1, t.2.2.1, t.2.2.2.1), t.2.2.2.2.2.1))
      (by clear hq hm hg hr hx hf hp hpoly hb; polytime)
  have hD : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      t.2.1 * (t.1.2.length - 1) * (t.2.2.1 * (t.1.2.length - 1) *
        (t.2.2.2.1 * (t.1.2.length - 1) * 1)) + 0) encTupC encUnary := by
    clear hq hm hg hr hx hy hf hp hpoly hb; polytime
  have hN := unitVecs_polyTime.comp hD
  have hc : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      t.2.2.2.2.2.2.1.map (fun _ => zeroVec (t.2.1 * (t.1.2.length - 1) *
        (t.2.2.1 * (t.1.2.length - 1) * (t.2.2.2.1 * (t.1.2.length - 1) * 1)) + 0)))
      encTupC (encList QTMTInst.encFVec) :=
    mapWithInput (encA := TI3CosetInst.encTriple) (encB := QTMTInst.encFVec) (encIn := encTupC)
      (list := fun t : TI3CosetInst.Tuple => t.2.2.2.2.2.2.1)
      (f := fun t _ => zeroVec (t.2.1 * (t.1.2.length - 1) *
        (t.2.2.1 * (t.1.2.length - 1) * (t.2.2.2.1 * (t.1.2.length - 1) * 1)) + 0))
      (by clear hq hm hg hr hx hy hD hN hf hp hpoly hb; polytime)
      (zeroVec_polyTime.comp (hD.comp (ComputableInPolyTime.fst _ _)))
  have hdims : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      dimsOf ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1) encTupC (encList encUnary) := by
    unfold dimsOf
    simp only [FieldPres.deg]
    clear hq hm hg hr hx hy hD hN hc hf hp hpoly hb
    polytime
  unfold rootTuple
  clear hq hp hpoly hb hf
  polytime

theorem rootQ_polyTime : ComputableInPolyTime rootQ TI3CosetInst.enc QTMTInst.enc := by
  have h1 : ComputableInPolyTime TI3CosetInst.equivTuple TI3CosetInst.enc encTupC :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h3 : ComputableInPolyTime QTMTInst.equivTuple.symm GroupIso.Deg2.Alg.encQT QTMTInst.enc :=
    GroupIso.Deg2.Alg.qtmtOfTuple_polyTime'
  have e : rootQ = QTMTInst.equivTuple.symm ∘ rootTuple ∘ TI3CosetInst.equivTuple :=
    funext rootQ_eq
  rw [e]
  exact h3.comp (rootTuple_polyTime.comp h1)

theorem rootCall_polyTime' : ComputableInPolyTime rootCall TI3CosetInst.enc encCallSt := by
  have h := rootQ_polyTime
  unfold rootCall
  polytime

end Root

section Recover

/-- The column `c` read off a permutation list (as in `recMat`). -/
def recCol (F : FieldPres) (n budget off : ℕ) (l : List ℕ) (c : ℕ) : FVec :=
  FqLA.collapse F n ((allVecs F.p (n * F.deg) budget).getD
    (l.getD (off + unitIdx F n budget c) 0 - off) [])

theorem recMat_eq (F : FieldPres) (n budget off : ℕ) (l : List ℕ) :
    recMat F n budget off l = transposeL n ((List.range n).map (recCol F n budget off l)) := by
  unfold recMat transposeL
  refine List.map_congr_left fun r _ => List.map_congr_left fun c hc => ?_
  rw [FqLA.getD_map_range _ _ _ (List.mem_range.1 hc)]
  rfl

/-- The parameters `(field, n, budget, off, l)` of a column. -/
abbrev CQ : Type := (ℕ × List ℕ) × ℕ × ℕ × ℕ × List ℕ

/-- Their encoding. -/
abbrev eCQ : CQ ↪ List Bool :=
  encPair encFld (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary))))

theorem unitQ_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => unitQ x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) QTMTInst.encFVec := by
  unfold unitQ; polytime

theorem recCol_polyTime : ComputableInPolyTime
    (fun x : CQ × ℕ => recCol ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair eCQ encUnary) QTMTInst.encFVec := by
  have hp : ComputableInPolyTime (fun x : CQ × ℕ => x.1.1.1) (encPair eCQ encUnary) encUnary := by
    polytime
  have hpoly : ComputableInPolyTime (fun x : CQ × ℕ => x.1.1.2) (encPair eCQ encUnary)
      (encList encUnary) := by polytime
  have hn : ComputableInPolyTime (fun x : CQ × ℕ => x.1.2.1) (encPair eCQ encUnary) encUnary := by
    polytime
  have hb : ComputableInPolyTime (fun x : CQ × ℕ => x.1.2.2.1) (encPair eCQ encUnary) encUnary := by
    polytime
  have hoff : ComputableInPolyTime (fun x : CQ × ℕ => x.1.2.2.2.1) (encPair eCQ encUnary)
      encUnary := by polytime
  have hl : ComputableInPolyTime (fun x : CQ × ℕ => x.1.2.2.2.2) (encPair eCQ encUnary)
      (encList encUnary) := by polytime
  have hc : ComputableInPolyTime (fun x : CQ × ℕ => x.2) (encPair eCQ encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hV : ComputableInPolyTime (fun x : CQ × ℕ =>
      allVecs x.1.1.1 (x.1.2.1 * (x.1.1.2.length - 1)) x.1.2.2.1) (encPair eCQ encUnary)
      (encList QTMTInst.encFVec) :=
    allVecs_polyTime' hp (unary_mul' hn (FqLA.deg_polyTime hpoly)) hb
  have hu : ComputableInPolyTime (fun x : CQ × ℕ => unitQ (x.1.1.2.length - 1) x.1.2.1 x.2)
      (encPair eCQ encUnary) QTMTInst.encFVec :=
    unitQ_polyTime.comp (g := fun x : CQ × ℕ => (x.1.1.2.length - 1, x.1.2.1, x.2))
      ((FqLA.deg_polyTime hpoly).prod (hn.prod hc))
  have hev : ComputableInPolyTime (fun x : CQ × ℕ =>
      FqLA.expandVec ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 (unitQ (x.1.1.2.length - 1) x.1.2.1 x.2))
      (encPair eCQ encUnary) QTMTInst.encFVec :=
    FqLA.expandVec_polyTime hp hpoly hn hu
  have hidx : ComputableInPolyTime (fun x : CQ × ℕ =>
      unitIdx ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.2) (encPair eCQ encUnary) encUnary :=
    (ComputableInPolyTime.idxOf QTMTInst.encFVec).comp (hV.prod hev)
  have hpos : ComputableInPolyTime (fun x : CQ × ℕ =>
      x.1.2.2.2.2.getD (x.1.2.2.2.1 + unitIdx ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.2) 0 -
        x.1.2.2.2.1) (encPair eCQ encUnary) encUnary :=
    unary_sub' (listGetDWithInput hl (unary_add' hoff hidx) 0) hoff
  have hvec := listGetDWithInput hV hpos []
  exact FqLA.collapse_polyTime hp hpoly hn hvec

theorem recMat_polyTime : ComputableInPolyTime
    (fun x : CQ => recMat ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) eCQ
      QTMTInst.encFMat := by
  have hcols : ComputableInPolyTime (fun x : CQ =>
      (List.range x.2.1).map (recCol ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) eCQ
      (encList QTMTInst.encFVec) :=
    mapWithInput (encA := encUnary) (encB := QTMTInst.encFVec) (encIn := eCQ)
      (list := fun x : CQ => List.range x.2.1)
      (f := fun x c => recCol ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 c)
      (by polytime) recCol_polyTime
  simp only [recMat_eq]
  exact transposeL_polyTime' (by polytime) hcols

@[fun_prop]
theorem recMat_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p n b off : γ → ℕ}
    {poly : γ → List ℕ} {l : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun x => recMat ⟨p x, poly x⟩ (n x) (b x) (off x) (l x)) enc
      QTMTInst.encFMat :=
  recMat_polyTime.comp (g := fun x => ((p x, poly x), n x, b x, off x, l x))
    ((hp.prod hpoly).prod (hn.prod (hb.prod (hoff.prod hl))))

theorem recTriple_polyTime : ComputableInPolyTime
    (fun x : PQ × List ℕ =>
      recTriple ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair ePQ (encList encUnary)) TI3CosetInst.encTriple := by
  unfold recTriple
  polytime

end Recover

section RecoverAll

/-- The parameters of an instance. -/
def pqOf (I : TI3CosetInst) : PQ := ((I.field.p, I.field.poly), I.n₁, I.n₂, I.n₃, I.budget)

theorem pqOf_polyTime : ComputableInPolyTime pqOf TI3CosetInst.enc ePQ := by
  have h1 : ComputableInPolyTime TI3CosetInst.equivTuple TI3CosetInst.enc encTupC :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun t : TI3CosetInst.Tuple =>
      ((t.1.1, t.1.2), t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2.2)) encTupC ePQ := by polytime
  have e : pqOf = (fun t : TI3CosetInst.Tuple =>
      ((t.1.1, t.1.2), t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2.2)) ∘ TI3CosetInst.equivTuple :=
    funext fun I => by rcases I with ⟨⟨p, poly⟩, n₁, n₂, n₃, T, T', gens, budget⟩; rfl
  rw [e]
  exact h2.comp h1

/-- The recovered answer, from the parameters. -/
def recBody (q : PQ) (a : List ℕ × List (List ℕ)) : MatTriple × List MatTriple :=
  (recTriple ⟨q.1.1, q.1.2⟩ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 a.1,
    a.2.map (recTriple ⟨q.1.1, q.1.2⟩ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))

theorem recover_eq (x : TI3CosetInst × TransOut) :
    recover x = x.2.elim none fun a => some (recBody (pqOf x.1) a) := by
  rcases x with ⟨⟨⟨p, poly⟩, n₁, n₂, n₃, T, T', gens, budget⟩, _ | a⟩ <;> rfl

@[fun_prop]
theorem recTriple_polyTime' {γ : Type} {enc : γ ↪ List Bool} {q : γ → PQ} {l : γ → List ℕ}
    (hq : ComputableInPolyTime q enc ePQ) (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun x => recTriple ⟨(q x).1.1, (q x).1.2⟩ (q x).2.1 (q x).2.2.1
      (q x).2.2.2.1 (q x).2.2.2.2 (l x)) enc TI3CosetInst.encTriple :=
  recTriple_polyTime.comp (g := fun x => (q x, l x)) (hq.prod hl)

theorem recBody_polyTime : ComputableInPolyTime (fun x : PQ × (List ℕ × List (List ℕ)) =>
    recBody x.1 x.2) (encPair ePQ (encPair encPermL encPermLs))
    (encPair TI3CosetInst.encTriple (encList TI3CosetInst.encTriple)) := by
  have h1 : ComputableInPolyTime (fun x : PQ × (List ℕ × List (List ℕ)) =>
      recTriple ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1)
      (encPair ePQ (encPair encPermL encPermLs)) TI3CosetInst.encTriple :=
    recTriple_polyTime' (ComputableInPolyTime.fst _ _) (by polytime)
  have h2 : ComputableInPolyTime (fun x : PQ × (List ℕ × List (List ℕ)) =>
      x.2.2.map (recTriple ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2))
      (encPair ePQ (encPair encPermL encPermLs)) (encList TI3CosetInst.encTriple) :=
    mapWithInput (encA := encPermL) (encB := TI3CosetInst.encTriple)
      (encIn := encPair ePQ (encPair encPermL encPermLs))
      (list := fun x : PQ × (List ℕ × List (List ℕ)) => x.2.2)
      (f := fun x l => recTriple ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 l)
      (by clear h1; polytime)
      (recTriple_polyTime' (q := fun z : (PQ × (List ℕ × List (List ℕ))) × List ℕ => z.1.1)
        (by clear h1; polytime) (ComputableInPolyTime.snd _ _))
  unfold recBody
  exact h1.prod h2

theorem recoverPT : ComputableInPolyTime recover (encPair TI3CosetInst.enc QTMTInst.encOut)
    TI3CosetInst.encOut := by
  have hz : ComputableInPolyTime (fun x : TI3CosetInst × TransOut => (x.2, pqOf x.1))
      (encPair TI3CosetInst.enc QTMTInst.encOut) (encPair QTMTInst.encOut ePQ) :=
    (ComputableInPolyTime.snd _ _).prod (pqOf_polyTime.comp (ComputableInPolyTime.fst _ _))
  have hb : ComputableInPolyTime (fun y : (TransOut × PQ) × (List ℕ × List (List ℕ)) =>
      some (recBody y.1.2 y.2)) (encPair (encPair QTMTInst.encOut ePQ) (encPair encPermL encPermLs))
      TI3CosetInst.encOut :=
    (ComputableInPolyTime.optionSome
      (encPair TI3CosetInst.encTriple (encList TI3CosetInst.encTriple))).comp
      (recBody_polyTime.comp (g := fun y : (TransOut × PQ) × (List ℕ × List (List ℕ)) =>
        (y.1.2, y.2)) (by polytime))
  have hm : ComputableInPolyTime (fun z : TransOut × PQ =>
      z.1.elim none fun a => some (recBody z.2 a)) (encPair QTMTInst.encOut ePQ)
      TI3CosetInst.encOut :=
    ComputableInPolyTime.optionElimWithInput (encB := encPair encPermL encPermLs)
      (value := fun z : TransOut × PQ => z.1) (fallback := fun _ => none)
      (body := fun z a => some (recBody z.2 a)) (by clear hz hb; polytime)
      (by clear hz hb; polytime) hb
  rw [show recover = (fun z : TransOut × PQ => z.1.elim none fun a => some (recBody z.2 a)) ∘
    (fun x : TI3CosetInst × TransOut => (x.2, pqOf x.1)) from funext recover_eq]
  exact hm.comp hz

end RecoverAll

/-- **The initial call and the recovery are polynomial-time** (`rootCall`, `recover` of
`TTI/InitCall.lean`). The vectors of each `F_p^{n_i f}` are enumerated by `allVecs` with at most
`budget` entries; the generators are the image lists `triPerm`; the action matrices are `repM`;
the coordinates of `T̂`, `T̂'` are traces `trVal`; `recover` maps `recTriple` over the answer. -/
theorem initial_call_polyTime :
    ComputableInPolyTime rootCall TI3CosetInst.enc encCallSt ∧
      ComputableInPolyTime recover (encPair TI3CosetInst.enc QTMTInst.encOut)
        TI3CosetInst.encOut :=
  ⟨rootCall_polyTime', recoverPT⟩

theorem rootCall_polyTime : ComputableInPolyTime rootCall TI3CosetInst.enc encCallSt :=
  initial_call_polyTime.1

theorem recover_polyTime : ComputableInPolyTime recover
    (encPair TI3CosetInst.enc QTMTInst.encOut) TI3CosetInst.encOut :=
  initial_call_polyTime.2

end GroupIso.ThreeTensor.TTI
