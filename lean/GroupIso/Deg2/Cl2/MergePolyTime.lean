import GroupIso.Deg2.Cl2.MergeAlg
import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime
import GroupIso.Deg2.Cl.Access
import GroupIso.Deg2.Cl2.MergeDataPolyTime

/-!
# The merge of the classical solver in polynomial time

The polynomial-time certificate of `W3Cl.mgAlg` (`Cl2/MergeAlg.lean`): the index bookkeeping is
filtering and counting over the argument spaces, the factor matrices and their inverses are
computed by `idMatP` and `matInvP`, the change of coordinates by `tensorMatP` and `matVecP`
(`GroupIsoSec/CohomTransport/Restrict/ArithPolyTime.lean`).
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem ksOf_polyTime' {md : γ → MergeData} (hmd : ComputableInPolyTime md enc encMD) :
    ComputableInPolyTime (fun a => ksOf (md a)) enc (encList encUnary) := by
  unfold ksOf
  polytime

@[fun_prop]
theorem remB_polyTime' {md : γ → MergeData} {a : γ → ℕ} (hmd : ComputableInPolyTime md enc encMD)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => remB (md x) (a x)) enc encBool := by
  unfold remB
  exact contains (ksOf_polyTime' hmd) ha

@[fun_prop]
theorem keepOf_polyTime' {md : γ → MergeData} {n : γ → ℕ}
    (hmd : ComputableInPolyTime md enc encMD) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => keepOf (md x) (n x)) enc (encList encUnary) := by
  unfold keepOf
  exact filterWith (test := fun q : MergeData × ℕ => !remB q.1 q.2)
    (by polytime) hmd (by polytime)

@[fun_prop]
theorem posOf_polyTime' {md : γ → MergeData} {a : γ → ℕ}
    (hmd : ComputableInPolyTime md enc encMD) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => posOf (md x) (a x)) enc encUnary := by
  unfold posOf
  polytime

@[fun_prop]
theorem entOf_polyTime' {md : γ → MergeData} {k : γ → ℕ}
    (hmd : ComputableInPolyTime md enc encMD) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => entOf (md x) (k x)) enc
      (encPair encUnary (encPair encUnary QTMTInst.encFMat)) := by
  unfold entOf
  have h : ComputableInPolyTime (fun x => (md x).filter fun e => e.1 == k x) enc encMD :=
    filterWith (test := fun q : ℕ × (ℕ × ℕ × FMat) => q.2.1 == q.1) (by polytime) hk hmd
  polytime

end Compositional

theorem relabT_polyTime : ComputableInPolyTime (fun q : MergeData × (ℕ × Bool × ℕ) => relabT q.1 q.2)
    (encPair encMD (encPair encUnary (encPair encBool encUnary)))
    (encPair encUnary (encPair encBool encUnary)) := by
  unfold relabT
  polytime

theorem asOf_polyTime : ComputableInPolyTime (fun q : ℕ × List ℕ × MergeData => asOf q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair (encList encUnary) encMD)) (encList QTMTInst.encFMat) := by
  unfold asOf
  polytime

theorem aisOf_polyTime : ComputableInPolyTime
    (fun q : ℕ × List ℕ × MergeData => aisOf q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair (encList encUnary) encMD)) (encList QTMTInst.encFMat) := by
  unfold aisOf
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem relabT_polyTime' {md : γ → MergeData} {f : γ → ℕ × Bool × ℕ}
    (hmd : ComputableInPolyTime md enc encMD)
    (hf : ComputableInPolyTime f enc (encPair encUnary (encPair encBool encUnary))) :
    ComputableInPolyTime (fun x => relabT (md x) (f x)) enc
      (encPair encUnary (encPair encBool encUnary)) :=
  relabT_polyTime.comp (g := fun x => (md x, f x)) (hmd.prod hf)

@[fun_prop]
theorem chgMat_polyTime' {p D : γ → ℕ} {dims : γ → List ℕ} {md : γ → MergeData}
    {sh : γ → List (List (ℕ × Bool × ℕ))} (hp : ComputableInPolyTime p enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (hmd : ComputableInPolyTime md enc encMD) (hsh : ComputableInPolyTime sh enc encShapeT) :
    ComputableInPolyTime (fun x => chgMat (p x) (D x) (dims x) (md x) (sh x)) enc
      QTMTInst.encFMat := by
  unfold chgMat
  exact tensorMatP_polyTime' hp hD hdims
    (asOf_polyTime.comp (g := fun x => (p x, dims x, md x)) (hp.prod (hdims.prod hmd)))
    (aisOf_polyTime.comp (g := fun x => (p x, dims x, md x)) (hp.prod (hdims.prod hmd))) hsh

theorem keepL_polyTime' {α : Type} {encA : α ↪ List Bool} {md : γ → MergeData} {n : γ → ℕ}
    {l : γ → List α} {dflt : α} (hmd : ComputableInPolyTime md enc encMD)
    (hn : ComputableInPolyTime n enc encUnary) (hl : ComputableInPolyTime l enc (encList encA)) :
    ComputableInPolyTime (fun x => keepL (md x) (n x) (l x) dflt) enc (encList encA) := by
  unfold keepL
  have hk := keepOf_polyTime' hmd hn
  exact mapWith (f := fun q : List α × ℕ => q.1.getD q.2 dflt) (by polytime) hl hk

end Compositional

theorem mergeQT_polyTime : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData =>
    mergeQT z.1 z.2) (encPair MTC.Alg.encQTup encMD) MTC.Alg.encQTup := by
  unfold mergeQT
  have hk : ∀ {α : Type} {encA : α ↪ List Bool} {l : QTMTInst.Tuple × MergeData → List α}
      (dflt : α), ComputableInPolyTime l (encPair MTC.Alg.encQTup encMD) (encList encA) →
      ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData =>
        keepL z.2 z.1.2.2.2.1.length (l z) dflt) (encPair MTC.Alg.encQTup encMD) (encList encA) :=
    fun dflt hl => keepL_polyTime' (snd _ _) (by polytime) hl
  have hreps : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData =>
      z.1.2.2.2.2.1.map (fun r => keepL z.2 z.1.2.2.2.1.length r []))
      (encPair MTC.Alg.encQTup encMD) (encList (encList QTMTInst.encFMat)) :=
    mapWith (f := fun q : (MergeData × ℕ) × List FMat => keepL q.1.1 q.1.2 q.2 [])
      (keepL_polyTime' (enc := encPair (encPair encMD encUnary) (encList QTMTInst.encFMat))
        (encA := QTMTInst.encFMat) (by polytime) (by polytime) (by polytime))
      (par := fun z : QTMTInst.Tuple × MergeData => (z.2, z.1.2.2.2.1.length))
      (by polytime) (by polytime)
  have hsh : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData =>
      z.1.2.2.2.2.2.1.map (List.map (relabT z.2)))
      (encPair MTC.Alg.encQTup encMD) encShapeT :=
    mapWith (f := fun q : MergeData × List (ℕ × Bool × ℕ) => q.2.map (relabT q.1))
      (mapWith (f := fun q : MergeData × (ℕ × Bool × ℕ) => relabT q.1 q.2) relabT_polyTime
        (fst _ _) (snd _ _))
      (snd _ _) (by polytime)
  have hR : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData =>
      chgMat z.1.1.1 z.1.2.2.2.2.2.2.2.2.2.1.length z.1.2.2.2.1 z.2 z.1.2.2.2.2.2.1)
      (encPair MTC.Alg.encQTup encMD) QTMTInst.encFMat :=
    chgMat_polyTime' (by polytime) (by polytime) (by polytime) (snd _ _) (by polytime)
  have hv : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData =>
      (z.1.1.1, z.1.2.2.2.2.2.2.2.2.2.1.length,
        chgMat z.1.1.1 z.1.2.2.2.2.2.2.2.2.2.1.length z.1.2.2.2.1 z.2 z.1.2.2.2.2.2.1))
      (encPair MTC.Alg.encQTup encMD) (encPair encUnary (encPair encUnary QTMTInst.encFMat)) :=
    (by polytime : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData => z.1.1.1) _
      encUnary).prod ((by polytime : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData =>
        z.1.2.2.2.2.2.2.2.2.2.1.length) _ encUnary).prod hR)
  have hmv : ∀ {l : QTMTInst.Tuple × MergeData → List FVec},
      ComputableInPolyTime l (encPair MTC.Alg.encQTup encMD) (encList QTMTInst.encFVec) →
      ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData => (l z).map (matVecP z.1.1.1
        z.1.2.2.2.2.2.2.2.2.2.1.length
        (chgMat z.1.1.1 z.1.2.2.2.2.2.2.2.2.2.1.length z.1.2.2.2.1 z.2 z.1.2.2.2.2.2.1)))
        (encPair MTC.Alg.encQTup encMD) (encList QTMTInst.encFVec) :=
    fun hl => mapWith (f := fun q : (ℕ × ℕ × FMat) × FVec => matVecP q.1.1 q.1.2.1 q.1.2.2 q.2)
      (matVecP_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)) hv hl
  have hx : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData => matVecP z.1.1.1
      z.1.2.2.2.2.2.2.2.2.2.1.length
      (chgMat z.1.1.1 z.1.2.2.2.2.2.2.2.2.2.1.length z.1.2.2.2.1 z.2 z.1.2.2.2.2.2.1)
      z.1.2.2.2.2.2.2.2.2.2.1) (encPair MTC.Alg.encQTup encMD) QTMTInst.encFVec :=
    matVecP_polyTime' (by polytime) (by polytime) hR (by polytime)
  have hy : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData => matVecP z.1.1.1
      z.1.2.2.2.2.2.2.2.2.2.1.length
      (chgMat z.1.1.1 z.1.2.2.2.2.2.2.2.2.2.1.length z.1.2.2.2.1 z.2 z.1.2.2.2.2.2.1)
      z.1.2.2.2.2.2.2.2.2.2.2.1) (encPair MTC.Alg.encQTup encMD) QTMTInst.encFVec :=
    matVecP_polyTime' (by polytime) (by polytime) hR (by polytime)
  refine (by polytime : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData => z.1.1) _
    (encPair encUnary (encList encUnary))).prod ((by polytime : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × MergeData => z.1.2.1) _ encUnary).prod
    ((by polytime : ComputableInPolyTime (fun z : QTMTInst.Tuple × MergeData => z.1.2.2.1) _
      (encList (encList encUnary))).prod ((hk 0 (by polytime)).prod (hreps.prod (hsh.prod
      ((hmv (by polytime)).prod ((hmv (by polytime)).prod ((hmv (by polytime)).prod
      (hx.prod (hy.prod (by polytime)))))))))))

theorem qtmt_symm_polyTime : ComputableInPolyTime QTMTInst.equivTuple.symm MTC.Alg.encQTup
    QTMTInst.enc :=
  of_eq fun t => by rw [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

/-- **`mgAlg` runs in polynomial time.** -/
theorem mgAlg_polyTime : ComputableInPolyTime mgAlg (encPair ClassicalQTMTInst.enc encMD)
    ClassicalQTMTInst.enc := by
  have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc Cl2.encCQTup :=
    of_eq fun _ => rfl
  have hI : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData => z.1)
      (encPair ClassicalQTMTInst.enc encMD) ClassicalQTMTInst.enc := fst _ _
  have hmd : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData => z.2)
      (encPair ClassicalQTMTInst.enc encMD) encMD := snd _ _
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData => z.1.qtmt)
      (encPair ClassicalQTMTInst.enc encMD) QTMTInst.enc := (fst _ _).comp (h1.comp hI)
  have hcp : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData => z.1.cp)
      (encPair ClassicalQTMTInst.enc encMD) CentralProductPres.enc :=
    (fst _ _).comp ((snd _ _).comp (h1.comp hI))
  have hfo : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData => z.1.factorOf)
      (encPair ClassicalQTMTInst.enc encMD) (encList (encPair encUnary encBool)) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (h1.comp hI)))
  have hco : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData => z.1.coords)
      (encPair ClassicalQTMTInst.enc encMD) (encList (encPair encUnary QTMTInst.encFMat)) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (h1.comp hI)))
  have hn : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData => z.1.qtmt.dims.length)
      (encPair ClassicalQTMTInst.enc encMD) encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List ℕ => l.length) (encList encUnary)
      encUnary).comp (Cl.q_dims.comp hq)
  have hQ : ComputableInPolyTime (fun z : ClassicalQTMTInst × MergeData =>
      QTMTInst.equivTuple.symm (mergeQT (QTMTInst.equivTuple z.1.qtmt) z.2))
      (encPair ClassicalQTMTInst.enc encMD) QTMTInst.enc :=
    qtmt_symm_polyTime.comp (mergeQT_polyTime.comp
      (g := fun z : ClassicalQTMTInst × MergeData => (QTMTInst.equivTuple z.1.qtmt, z.2))
      ((Cl.q_tup.comp hq).prod hmd))
  have hall := hQ.prod (hcp.prod ((keepL_polyTime' (dflt := ((0, false) : ℕ × Bool)) hmd hn hfo).prod
    (keepL_polyTime' (dflt := ((0, []) : ℕ × FMat)) hmd hn hco)))
  refine hall.of_enc_eq fun z => ?_
  change ClassicalQTMTInst.enc ⟨mgQ z, _, _, _⟩ = _
  rw [mgQ_eq]
  rfl

end GroupIso.Deg2.W3Cl
