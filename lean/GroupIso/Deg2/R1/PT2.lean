import GroupIso.Deg2.R1.PT1
import GroupIso.Deg2.Alg2.FibPolyTime

/-!
# Step R1: polynomial time of the adapted coordinates and of the search

The call in adapted coordinates `bcCall` (`bcCall_pt`), the grade labels `kaps` (`kaps_pt`), the
terms of the induced flag `wOf` and the searches `midθ`, `jumpθ` run in polynomial time.
-/

namespace GroupIso.Deg2.R1.PT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.ModAlg
  GroupIso.Deg2.Alg3.CPT Turing.MultiTapeTM ComputableInPolyTime

/-! ### The adapted coordinates -/

/-- The basis matrices. -/
def bsOf (ad : List (FMat × FMat × List ℕ)) : List FMat := ad.map fun a => a.1

/-- The inverse basis matrices. -/
def bisOf (ad : List (FMat × FMat × List ℕ)) : List FMat := ad.map fun a => a.2.1

theorem bsOf_pt : ComputableInPolyTime bsOf (encList encAd) (encList QTMTInst.encFMat) := by
  unfold bsOf
  exact mapWith (f := fun q : List (FMat × FMat × List ℕ) × (FMat × FMat × List ℕ) => q.2.1)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) ComputableInPolyTime.id'
    ComputableInPolyTime.id'

theorem bisOf_pt : ComputableInPolyTime bisOf (encList encAd) (encList QTMTInst.encFMat) := by
  unfold bisOf
  exact mapWith (f := fun q : List (FMat × FMat × List ℕ) × (FMat × FMat × List ℕ) => q.2.2.1)
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))) ComputableInPolyTime.id' ComputableInPolyTime.id'

@[fun_prop]
theorem bsOf_pt' {γ : Type} {enc : γ ↪ List Bool} {ad : γ → List (FMat × FMat × List ℕ)}
    (ha : ComputableInPolyTime ad enc (encList encAd)) :
    ComputableInPolyTime (fun x => bsOf (ad x)) enc (encList QTMTInst.encFMat) := bsOf_pt.comp ha

@[fun_prop]
theorem bisOf_pt' {γ : Type} {enc : γ ↪ List Bool} {ad : γ → List (FMat × FMat × List ℕ)}
    (ha : ComputableInPolyTime ad enc (encList encAd)) :
    ComputableInPolyTime (fun x => bisOf (ad x)) enc (encList QTMTInst.encFMat) := bisOf_pt.comp ha

/-- The basis matrix of the module `i`. -/
def adB (ad : List (FMat × FMat × List ℕ)) (i : ℕ) : FMat := (bsOf ad).getD i []

/-- The inverse basis matrix of the module `i`. -/
def adBi (ad : List (FMat × FMat × List ℕ)) (i : ℕ) : FMat := (bisOf ad).getD i []

theorem adB_eq (ad : List (FMat × FMat × List ℕ)) (i : ℕ) : adB ad i = (ad.getD i ([], [], [])).1 := by
  unfold adB bsOf
  by_cases h : i < ad.length
  · rw [getD_map_lt _ _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]

theorem adBi_eq (ad : List (FMat × FMat × List ℕ)) (i : ℕ) :
    adBi ad i = (ad.getD i ([], [], [])).2.1 := by
  unfold adBi bisOf
  by_cases h : i < ad.length
  · rw [getD_map_lt _ _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]

theorem adB_pt : ComputableInPolyTime (fun q : List (FMat × FMat × List ℕ) × ℕ => adB q.1 q.2)
    (encPair (encList encAd) encUnary) QTMTInst.encFMat := by
  unfold adB; polytime

theorem adBi_pt : ComputableInPolyTime (fun q : List (FMat × FMat × List ℕ) × ℕ => adBi q.1 q.2)
    (encPair (encList encAd) encUnary) QTMTInst.encFMat := by
  unfold adBi; polytime

@[fun_prop]
theorem adB_pt' {γ : Type} {enc : γ ↪ List Bool} {ad : γ → List (FMat × FMat × List ℕ)} {i : γ → ℕ}
    (ha : ComputableInPolyTime ad enc (encList encAd)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => adB (ad x) (i x)) enc QTMTInst.encFMat :=
  adB_pt.comp (g := fun x => (ad x, i x)) (ha.prod hi)

@[fun_prop]
theorem adBi_pt' {γ : Type} {enc : γ ↪ List Bool} {ad : γ → List (FMat × FMat × List ℕ)} {i : γ → ℕ}
    (ha : ComputableInPolyTime ad enc (encList encAd)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => adBi (ad x) (i x)) enc QTMTInst.encFMat :=
  adBi_pt.comp (g := fun x => (ad x, i x)) (ha.prod hi)

/-- The entry `(r, i)` of the base-changed generator matrices. -/
def bcEntry (p : ℕ) (dims : List ℕ) (ad : List (FMat × FMat × List ℕ)) (r : List FMat) (i : ℕ) : FMat :=
  FpA.matMulP p (dims.getD i 0) (adBi ad i) (FpA.matMulP p (dims.getD i 0) (r.getD i []) (adB ad i))

theorem bcEntry_pt : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ × List (FMat × FMat × List ℕ)) × List FMat) × ℕ =>
      bcEntry q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
    (encPair (encPair (encPair encUnary (encPair (encList encUnary) (encList encAd)))
      (encList QTMTInst.encFMat)) encUnary) QTMTInst.encFMat := by
  unfold bcEntry; polytime

/-- A row of base-changed generator matrices. -/
def bcRow (p : ℕ) (dims : List ℕ) (ad : List (FMat × FMat × List ℕ)) (r : List FMat) : List FMat :=
  (List.range dims.length).map (bcEntry p dims ad r)

theorem bcRow_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List (FMat × FMat × List ℕ)) × List FMat => bcRow q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encList encAd)))
      (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := by
  unfold bcRow
  exact mapWith (f := fun q : ((ℕ × List ℕ × List (FMat × FMat × List ℕ)) × List FMat) × ℕ =>
    bcEntry q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) bcEntry_pt ComputableInPolyTime.id' (by polytime)

theorem bcReps_eq (p : ℕ) (dims : List ℕ) (ad : List (FMat × FMat × List ℕ)) (reps : List (List FMat)) :
    bcReps p dims ad reps = reps.map (bcRow p dims ad) := by
  unfold bcReps bcRow bcEntry
  simp only [adB_eq, adBi_eq]

theorem bcReps_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List (FMat × FMat × List ℕ)) × List (List FMat) =>
      bcReps q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encList encAd)))
      (encList (encList QTMTInst.encFMat))) (encList (encList QTMTInst.encFMat)) := by
  simp only [bcReps_eq]
  exact mapWith (f := fun q : (ℕ × List ℕ × List (FMat × FMat × List ℕ)) × List FMat =>
    bcRow q.1.1 q.1.2.1 q.1.2.2 q.2) bcRow_pt (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem bcReps_pt' {p : γ → ℕ} {dims : γ → List ℕ} {ad : γ → List (FMat × FMat × List ℕ)}
    {reps : γ → List (List FMat)} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (ha : ComputableInPolyTime ad enc (encList encAd))
    (hr : ComputableInPolyTime reps enc (encList (encList QTMTInst.encFMat))) :
    ComputableInPolyTime (fun x => bcReps (p x) (dims x) (ad x) (reps x)) enc
      (encList (encList QTMTInst.encFMat)) :=
  bcReps_pt.comp (g := fun x => ((p x, dims x, ad x), reps x)) ((hp.prod (hd.prod ha)).prod hr)

end Compositional

/-- The matrix-vector products by a fixed matrix. -/
def mvs (p D : ℕ) (A : FMat) (vs : List FVec) : List FVec := vs.map (FpA.matVecP p D A)

theorem mvs_pt : ComputableInPolyTime (fun q : (ℕ × ℕ × FMat) × List FVec => mvs q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encUnary (encPair encUnary QTMTInst.encFMat)) (encList QTMTInst.encFVec))
    (encList QTMTInst.encFVec) := by
  unfold mvs
  exact mapWith (f := fun q : (ℕ × ℕ × FMat) × FVec => FpA.matVecP q.1.1 q.1.2.1 q.1.2.2 q.2)
    (by polytime) (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

@[fun_prop]
theorem mvs_pt' {γ : Type} {enc : γ ↪ List Bool} {p D : γ → ℕ} {A : γ → FMat} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hA : ComputableInPolyTime A enc QTMTInst.encFMat)
    (hvs : ComputableInPolyTime vs enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun x => mvs (p x) (D x) (A x) (vs x)) enc (encList QTMTInst.encFVec) :=
  mvs_pt.comp (g := fun x => ((p x, D x, A x), vs x)) ((hp.prod (hD.prod hA)).prod hvs)

/-- The inverse adapted matrix on the tuple form. -/
def tInvT (t : QTMTInst.Tuple) (ad : List (FMat × FMat × List ℕ)) : FMat :=
  FpA.tensorMatP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.1 (bisOf ad) (bsOf ad) t.2.2.2.2.2.1

/-- The adapted matrix on the tuple form. -/
def tT (t : QTMTInst.Tuple) (ad : List (FMat × FMat × List ℕ)) : FMat :=
  FpA.tensorMatP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.1 (bsOf ad) (bisOf ad) t.2.2.2.2.2.1

theorem tInvT_pt : ComputableInPolyTime (fun q : QTMTInst.Tuple × List (FMat × FMat × List ℕ) =>
    tInvT q.1 q.2) (encPair encQT (encList encAd)) QTMTInst.encFMat := by
  unfold tInvT; polytime

theorem tT_pt : ComputableInPolyTime (fun q : QTMTInst.Tuple × List (FMat × FMat × List ℕ) =>
    tT q.1 q.2) (encPair encQT (encList encAd)) QTMTInst.encFMat := by
  unfold tT; polytime

/-- The call in adapted coordinates on the tuple form. -/
def bcTup (t : QTMTInst.Tuple) (ad : List (FMat × FMat × List ℕ)) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, bcReps t.1.1 t.2.2.2.1 ad t.2.2.2.2.1, t.2.2.2.2.2.1,
    mvs t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (tInvT t ad) t.2.2.2.2.2.2.1,
    mvs t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (tInvT t ad) t.2.2.2.2.2.2.2.1,
    mvs t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (tInvT t ad) t.2.2.2.2.2.2.2.2.1,
    FpA.matVecP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (tInvT t ad) t.2.2.2.2.2.2.2.2.2.1,
    FpA.matVecP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (tInvT t ad) t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem bcCall_eq (f : CallSt) (ad : List (FMat × FMat × List ℕ)) :
    bcCall f ad = (QTMTInst.equivTuple.symm (bcTup (QTMTInst.equivTuple f.1) ad), f.2) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  refine Prod.ext ?_ rfl
  apply QTMTInst.equivTuple.injective
  rw [Equiv.apply_symm_apply]
  rfl

@[fun_prop]
theorem tInvT_pt' {γ : Type} {enc : γ ↪ List Bool} {t : γ → QTMTInst.Tuple}
    {ad : γ → List (FMat × FMat × List ℕ)} (ht : ComputableInPolyTime t enc encQT)
    (ha : ComputableInPolyTime ad enc (encList encAd)) :
    ComputableInPolyTime (fun x => tInvT (t x) (ad x)) enc QTMTInst.encFMat :=
  tInvT_pt.comp (g := fun x => (t x, ad x)) (ht.prod ha)

@[fun_prop]
theorem tT_pt' {γ : Type} {enc : γ ↪ List Bool} {t : γ → QTMTInst.Tuple}
    {ad : γ → List (FMat × FMat × List ℕ)} (ht : ComputableInPolyTime t enc encQT)
    (ha : ComputableInPolyTime ad enc (encList encAd)) :
    ComputableInPolyTime (fun x => tT (t x) (ad x)) enc QTMTInst.encFMat :=
  tT_pt.comp (g := fun x => (t x, ad x)) (ht.prod ha)

/-- The tuple of the call in adapted coordinates. -/
def bcTupC (q : CallSt × List (FMat × FMat × List ℕ)) : QTMTInst.Tuple :=
  bcTup (QTMTInst.equivTuple q.1.1) q.2

theorem bcTupC_pt : ComputableInPolyTime bcTupC (encPair encCallSt (encList encAd)) encQT := by
  have h := tupleC_polyTime
  have h' : ComputableInPolyTime (fun q : CallSt × List (FMat × FMat × List ℕ) =>
      QTMTInst.equivTuple q.1.1) (encPair encCallSt (encList encAd)) encQT :=
    h.comp (ComputableInPolyTime.fst _ _)
  clear h
  unfold bcTupC bcTup
  polytime

theorem bcCall_eq' (q : CallSt × List (FMat × FMat × List ℕ)) :
    bcCall q.1 q.2 = (QTMTInst.equivTuple.symm (bcTupC q), q.1.2) := bcCall_eq q.1 q.2

/-- **The call in adapted coordinates runs in polynomial time.** -/
theorem bcCall_pt : ComputableInPolyTime (fun q : CallSt × List (FMat × FMat × List ℕ) =>
    bcCall q.1 q.2) (encPair encCallSt (encList encAd)) encCallSt := by
  have e : (fun q : CallSt × List (FMat × FMat × List ℕ) => bcCall q.1 q.2) =
      fun q => (QTMTInst.equivTuple.symm (bcTupC q), q.1.2) := funext bcCall_eq'
  rw [e]
  exact (qtmtOfTuple_polyTime.comp bcTupC_pt).prod
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

theorem levsOf_pt : ComputableInPolyTime levsOf (encList encAd) (encList (encList encUnary)) := by
  unfold levsOf; polytime

/-! ### Grade labels -/

abbrev encFT : ℕ × Bool × ℕ ↪ List Bool := encPair encUnary (encPair encBool encUnary)

abbrev encDL : List ℕ × List (List ℕ) ↪ List Bool := encPair (encList encUnary) (encList (encList encUnary))

theorem levAt_pt : ComputableInPolyTime (fun q : List (List ℕ) × ℕ × ℕ => levAt q.1 q.2.1 q.2.2)
    (encPair (encList (encList encUnary)) (encPair encUnary encUnary)) encUnary :=
  listGetDWithInput (listGetDWithInput (fst _ _) ((fst _ _).comp (snd _ _)) [])
    ((snd _ _).comp (snd _ _)) 0

/-- The reversed level `d - 1 - l`. -/
def revL (d l : ℕ) : ℕ := d - 1 - l

theorem revL_pt : ComputableInPolyTime (fun q : ℕ × ℕ => revL q.1 q.2) (encPair encUnary encUnary)
    encUnary := by
  unfold revL; polytime

@[fun_prop]
theorem revL_pt' {γ : Type} {enc : γ ↪ List Bool} {d l : γ → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => revL (d x) (l x)) enc encUnary :=
  revL_pt.comp (g := fun x => (d x, l x)) (hd.prod hl)

@[fun_prop]
theorem levAt_pt' {γ : Type} {enc : γ ↪ List Bool} {lv : γ → List (List ℕ)} {μ a : γ → ℕ}
    (hlv : ComputableInPolyTime lv enc (encList (encList encUnary)))
    (hμ : ComputableInPolyTime μ enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => levAt (lv x) (μ x) (a x)) enc encUnary :=
  levAt_pt.comp (g := fun x => (lv x, μ x, a x)) (hlv.prod (hμ.prod ha))

theorem lvF_eq (dims : List ℕ) (lv : List (List ℕ)) (f : ℕ × Bool × ℕ) (a : ℕ) :
    lvF dims lv f a = bif f.2.1 then revL (dims.getD f.1 0) (levAt lv f.1 a) else levAt lv f.1 a := by
  unfold lvF
  cases f.2.1 <;> rfl

theorem lvF_pt : ComputableInPolyTime (fun q : (List ℕ × List (List ℕ)) × (ℕ × Bool × ℕ) × ℕ =>
    lvF q.1.1 q.1.2 q.2.1 q.2.2) (encPair encDL (encPair encFT encUnary)) encUnary := by
  simp only [lvF_eq]
  polytime

theorem kapD_pt : ComputableInPolyTime (fun q : (List ℕ × List (List ℕ)) × (ℕ × Bool × ℕ) =>
    kapD q.1.1 q.1.2 q.2) (encPair encDL encFT) LPT.encFD := by
  unfold kapD
  have h : ComputableInPolyTime (fun q : ((List ℕ × List (List ℕ)) × (ℕ × Bool × ℕ)) × ℕ =>
      lvF q.1.1.1 q.1.1.2 q.1.2 q.2) (encPair (encPair encDL encFT) encUnary) encUnary :=
    lvF_pt.comp (g := fun q : ((List ℕ × List (List ℕ)) × (ℕ × Bool × ℕ)) × ℕ =>
      (q.1.1, q.1.2, q.2)) (by polytime)
  have hm : ComputableInPolyTime (fun q : (List ℕ × List (List ℕ)) × (ℕ × Bool × ℕ) =>
      (List.range (q.1.1.getD q.2.1 0)).map (lvF q.1.1 q.1.2 q.2)) (encPair encDL encFT)
      (encList encUnary) :=
    mapWith (f := fun q : ((List ℕ × List (List ℕ)) × (ℕ × Bool × ℕ)) × ℕ =>
      lvF q.1.1.1 q.1.1.2 q.1.2 q.2) h ComputableInPolyTime.id' (by polytime)
  clear h
  polytime

/-- The label fold of a summand, on its parameters `((cap, dims, lv), c, k)`. -/
theorem kapLoc_pt : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ × List (List ℕ)) × List (ℕ × Bool × ℕ)) × ℕ =>
      kapLoc q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
    (encPair (encPair (encPair encUnary encDL) (encList encFT)) encUnary) encUnary := by
  have hd : ComputableInPolyTime (fun q : ((ℕ × List ℕ × List (List ℕ)) × List (ℕ × Bool × ℕ)) × ℕ =>
      q.1.2.map (kapD q.1.1.2.1 q.1.1.2.2))
      (encPair (encPair (encPair encUnary encDL) (encList encFT)) encUnary) (encList LPT.encFD) :=
    mapWith (f := fun q : (((ℕ × List ℕ × List (List ℕ)) × List (ℕ × Bool × ℕ)) × ℕ) ×
      (ℕ × Bool × ℕ) => kapD q.1.1.1.2.1 q.1.1.1.2.2 q.2)
      (kapD_pt.comp (g := fun q : (((ℕ × List ℕ × List (List ℕ)) × List (ℕ × Bool × ℕ)) × ℕ) ×
        (ℕ × Bool × ℕ) => ((q.1.1.1.2.1, q.1.1.1.2.2), q.2)) (by polytime))
      ComputableInPolyTime.id' (by polytime)
  have hf := LPT.srcFold_pt
  have hg : ComputableInPolyTime (fun q : ((ℕ × List ℕ × List (List ℕ)) × List (ℕ × Bool × ℕ)) × ℕ =>
      ((q.1.1.1, q.2), q.1.2.map (kapD q.1.1.2.1 q.1.1.2.2)))
      (encPair (encPair (encPair encUnary encDL) (encList encFT)) encUnary)
      (encPair (encPair encUnary encUnary) (encList LPT.encFD)) := by
    clear hf; polytime
  have h2 := hf.comp hg
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ × ℕ => st.2.1)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
  exact hsnd.comp h2

theorem kapLoc_le (cap : ℕ) (dims : List ℕ) (lv : List (List ℕ)) (c : List (ℕ × Bool × ℕ)) (k : ℕ) :
    kapLoc cap dims lv c k ≤ cap := LPT.srcFold_le cap _ _ (Nat.zero_le _)

/-- The parameters `((D, dims, lv), s)` of the label walk, and its step. -/
def kapQ (par : (ℕ × List ℕ × List (List ℕ)) × ℕ) (st : ℕ × ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ :=
  kapStep par.1.1 par.1.2.1 par.1.2.2 par.2 st c

abbrev encKP : (ℕ × List ℕ × List (List ℕ)) × ℕ ↪ List Bool :=
  encPair (encPair encUnary encDL) encUnary

theorem kapQ_pt : ComputableInPolyTime
    (fun q : ((((ℕ × List ℕ × List (List ℕ)) × ℕ) × (ℕ × ℕ)) × List (ℕ × Bool × ℕ)) =>
      kapQ q.1.1 q.1.2 q.2)
    (encPair (encPair encKP (encPair encUnary encUnary)) (encList encFT))
    (encPair encUnary encUnary) := by
  have h := kapLoc_pt
  have hk : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ × List (List ℕ)) × ℕ) × (ℕ × ℕ)) × List (ℕ × Bool × ℕ)) =>
        kapLoc (q.1.1.1.1 + 1) q.1.1.1.2.1 q.1.1.1.2.2 q.2 (q.1.1.2 - q.1.2.1))
      (encPair (encPair encKP (encPair encUnary encUnary)) (encList encFT)) encUnary :=
    h.comp (g := fun q : ((((ℕ × List ℕ × List (List ℕ)) × ℕ) × (ℕ × ℕ)) × List (ℕ × Bool × ℕ)) =>
      (((q.1.1.1.1 + 1, q.1.1.1.2.1, q.1.1.1.2.2), q.2), q.1.1.2 - q.1.2.1)) (by clear h; polytime)
  clear h
  unfold kapQ kapStep
  polytime

/-- The walk computing a grade label. -/
theorem kapWalk_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List (List ℕ)) × ℕ × List (List (ℕ × Bool × ℕ)) =>
      (q.2.2.foldl (kapStep q.1.1 q.1.2.1 q.1.2.2 q.2.1) (0, 0)).2)
    (encPair (encPair encUnary encDL) (encPair encUnary (encList (encList encFT)))) encUnary := by
  let E := encPair (encPair encUnary encDL) (encPair encUnary (encList (encList encFT)))
  have hpar : ComputableInPolyTime (fun q : (ℕ × List ℕ × List (List ℕ)) × ℕ ×
      List (List (ℕ × Bool × ℕ)) => (q.1, q.2.1)) E encKP := by polytime
  have hlist : ComputableInPolyTime (fun q : (ℕ × List ℕ × List (List ℕ)) × ℕ ×
      List (List (ℕ × Bool × ℕ)) => q.2.2) E (encList (encList encFT)) := by polytime
  have hinit : ComputableInPolyTime (fun _ : (ℕ × List ℕ × List (List ℕ)) × ℕ ×
      List (List (ℕ × Bool × ℕ)) => ((0, 0) : ℕ × ℕ)) E (encPair encUnary encUnary) := by polytime
  have hsize : PolyBounded (fun q : (ℕ × List ℕ × List (List ℕ)) × ℕ × List (List (ℕ × Bool × ℕ)) =>
      (E q).length) (fun q => 3 * ((q.2.2.length + 2) * (q.1.1 + 2)) + 2) := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ × List (List ℕ)) × ℕ ×
        List (List (ℕ × Bool × ℕ)) => 3 * ((q.2.2.length + 2) * (q.1.1 + 2)) + 2) E encUnary := by
      polytime
    exact h1.polyBounded
  have h := foldlWith_spec (encA := encList encFT) (encL := encList (encList encFT))
    (encB := encPair encUnary encUnary) (encP := encKP) (step := kapQ)
    hpar hlist hinit kapQ_pt
    (fun q consumed st => st.1 ≤ consumed.length * (q.1.1 + 1) ∧
      st.2 ≤ (consumed.length + 1) * (q.1.1 + 1))
    (fun _ => by simp) ?_ hsize ?_
  · have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ => st.2) (encPair encUnary encUnary) encUnary :=
      by polytime
    exact hsnd.comp h.1
  · intro q consumed st c _ hst
    obtain ⟨h1, h2⟩ := hst
    have e1 := FpA.capDim_le q.1.1 q.1.2.1 c
    have e2 := kapLoc_le (q.1.1 + 1) q.1.2.1 q.1.2.2 c (q.2.1 - st.1)
    simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
    simp only [kapQ, kapStep]
    split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith
  · intro q consumed st hpre hst
    obtain ⟨h1, h2⟩ := hst
    have hlen : consumed.length ≤ q.2.2.length := by
      have := hpre.length_le; simpa using this
    have hm : (consumed.length + 1) * (q.1.1 + 1) ≤ (q.2.2.length + 2) * (q.1.1 + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hm2 : consumed.length * (q.1.1 + 1) ≤ (consumed.length + 1) * (q.1.1 + 1) :=
      Nat.mul_le_mul (by omega) le_rfl
    rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]
    omega

/-- The label walk, on `(((D, dims, lv), shape), s)`. -/
def kapW (q : ((ℕ × List ℕ × List (List ℕ)) × List (List (ℕ × Bool × ℕ))) × ℕ) : ℕ :=
  (q.1.2.foldl (kapStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2) (0, 0)).2

/-- The parameters of the label walk on the tuple form. -/
def kapPar (t : QTMTInst.Tuple) (lv : List (List ℕ)) :
    (ℕ × List ℕ × List (List ℕ)) × List (List (ℕ × Bool × ℕ)) :=
  ((t.2.2.2.2.2.2.2.2.2.1.length, t.2.2.2.1, lv), t.2.2.2.2.2.1)

/-- The grade labels on the tuple form. -/
def kapsT (t : QTMTInst.Tuple) (lv : List (List ℕ)) : List ℕ :=
  (List.range t.2.2.2.2.2.2.2.2.2.1.length).map fun s => kapW (kapPar t lv, s)

theorem kaps_eq (g : CallSt) (lv : List (List ℕ)) : kaps g lv = kapsT (QTMTInst.equivTuple g.1) lv := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  rfl

theorem kapW_pt : ComputableInPolyTime kapW
    (encPair (encPair (encPair encUnary encDL) (encList (encList encFT))) encUnary) encUnary := by
  have hw := kapWalk_pt
  exact hw.comp (g := fun q : ((ℕ × List ℕ × List (List ℕ)) × List (List (ℕ × Bool × ℕ))) × ℕ =>
      (q.1.1, q.2, q.1.2)) (by clear hw; polytime)

theorem kapPar_pt : ComputableInPolyTime (fun q : QTMTInst.Tuple × List (List ℕ) => kapPar q.1 q.2)
    (encPair encQT (encList (encList encUnary)))
    (encPair (encPair encUnary encDL) (encList (encList encFT))) := by
  unfold kapPar; polytime

theorem kapsT_pt : ComputableInPolyTime (fun q : QTMTInst.Tuple × List (List ℕ) => kapsT q.1 q.2)
    (encPair encQT (encList (encList encUnary))) (encList encUnary) := by
  unfold kapsT
  have hl : ComputableInPolyTime (fun q : QTMTInst.Tuple × List (List ℕ) =>
      List.range q.1.2.2.2.2.2.2.2.2.2.1.length) (encPair encQT (encList (encList encUnary)))
      (encList encUnary) := by
    polytime
  exact mapWith kapW_pt kapPar_pt hl

/-- **The grade labels run in polynomial time.** -/
theorem kaps_pt : ComputableInPolyTime (fun q : CallSt × List (List ℕ) => kaps q.1 q.2)
    (encPair encCallSt (encList (encList encUnary))) (encList encUnary) := by
  have e : (fun q : CallSt × List (List ℕ) => kaps q.1 q.2) =
      fun q => kapsT (QTMTInst.equivTuple q.1.1) q.2 := funext fun q => kaps_eq q.1 q.2
  rw [e]
  exact kapsT_pt.comp (g := fun q : CallSt × List (List ℕ) => (QTMTInst.equivTuple q.1.1, q.2))
    ((tupleC_polyTime.comp (fst _ _)).prod (snd _ _))

/-! ### The search -/

/-- The search data `(p, D, P, N)` of a call. -/
abbrev SD := ℕ × ℕ × List FVec × List FVec

abbrev encSD : SD ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))

/-- The search data of a call. -/
def sdOf (g : CallSt) : SD := (g.1.field.p, g.1.x.length, g.1.P, g.1.N)

theorem sdOf_pt : ComputableInPolyTime sdOf encCallSt encSD := by
  have e : sdOf = fun g : CallSt => ((QTMTInst.equivTuple g.1).1.1,
      (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.2.2.1.length, (QTMTInst.equivTuple g.1).2.2.2.2.2.2.1,
      (QTMTInst.equivTuple g.1).2.2.2.2.2.2.2.1) := by
    funext g
    obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
    rfl
  rw [e]
  have h := tupleC_polyTime
  polytime

/-- The coordinates with label at least `θ`. -/
theorem outOf_pt : ComputableInPolyTime (fun q : List ℕ × ℕ => outOf q.1 q.2)
    (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold outOf
  exact filterWith (test := fun q : (List ℕ × ℕ) × ℕ => decide (q.1.2 ≤ q.1.1.getD q.2 0))
    (by polytime) ComputableInPolyTime.id' (by polytime)

@[fun_prop]
theorem outOf_pt' {γ : Type} {enc : γ ↪ List Bool} {ks : γ → List ℕ} {θ : γ → ℕ}
    (hk : ComputableInPolyTime ks enc (encList encUnary)) (hθ : ComputableInPolyTime θ enc encUnary) :
    ComputableInPolyTime (fun x => outOf (ks x) (θ x)) enc (encList encUnary) :=
  outOf_pt.comp (g := fun x => (ks x, θ x)) (hk.prod hθ)

/-- `wOf` on the search data. -/
def wS (sd : SD) (ks : List ℕ) (θ : ℕ) : List FVec :=
  FpLA.spanBasis sd.1 sd.2.1 (kerCombos sd.1 sd.2.1 (outOf ks θ) sd.2.2.2 ++ sd.2.2.1)

/-- `dim P` on the search data. -/
def dPS (sd : SD) : ℕ := (FpLA.spanBasis sd.1 sd.2.1 sd.2.2.1).length

/-- `dim N` on the search data. -/
def dNS (sd : SD) : ℕ := (FpLA.spanBasis sd.1 sd.2.1 sd.2.2.2).length

theorem wS_pt : ComputableInPolyTime (fun q : (SD × List ℕ) × ℕ => wS q.1.1 q.1.2 q.2)
    (encPair (encPair encSD (encList encUnary)) encUnary) (encList QTMTInst.encFVec) := by
  unfold wS; polytime

@[fun_prop]
theorem wS_pt' {γ : Type} {enc : γ ↪ List Bool} {sd : γ → SD} {ks : γ → List ℕ} {θ : γ → ℕ}
    (hs : ComputableInPolyTime sd enc encSD) (hk : ComputableInPolyTime ks enc (encList encUnary))
    (hθ : ComputableInPolyTime θ enc encUnary) :
    ComputableInPolyTime (fun x => wS (sd x) (ks x) (θ x)) enc (encList QTMTInst.encFVec) :=
  wS_pt.comp (g := fun x => ((sd x, ks x), θ x)) ((hs.prod hk).prod hθ)

theorem dPS_pt : ComputableInPolyTime dPS encSD encUnary := by unfold dPS; polytime

theorem dNS_pt : ComputableInPolyTime dNS encSD encUnary := by unfold dNS; polytime

@[fun_prop]
theorem dPS_pt' {γ : Type} {enc : γ ↪ List Bool} {sd : γ → SD} (hs : ComputableInPolyTime sd enc encSD) :
    ComputableInPolyTime (fun x => dPS (sd x)) enc encUnary := dPS_pt.comp hs

@[fun_prop]
theorem dNS_pt' {γ : Type} {enc : γ ↪ List Bool} {sd : γ → SD} (hs : ComputableInPolyTime sd enc encSD) :
    ComputableInPolyTime (fun x => dNS (sd x)) enc encUnary := dNS_pt.comp hs

/-- The test of `midθ`. -/
def midT (q : (SD × List ℕ) × ℕ) : Bool :=
  decide (dPS q.1.1 < (wS q.1.1 q.1.2 q.2).length) && decide ((wS q.1.1 q.1.2 q.2).length < dNS q.1.1)

/-- The test of `jumpθ`. -/
def jumpT (q : (SD × List ℕ) × ℕ) : Bool :=
  decide ((wS q.1.1 q.1.2 q.2).length ≤ dPS q.1.1) && decide (dNS q.1.1 ≤ (wS q.1.1 q.1.2 (q.2 + 1)).length)

theorem midT_pt : ComputableInPolyTime midT (encPair (encPair encSD (encList encUnary)) encUnary)
    encBool := by
  unfold midT; polytime

theorem jumpT_pt : ComputableInPolyTime jumpT (encPair (encPair encSD (encList encUnary)) encUnary)
    encBool := by
  unfold jumpT; polytime

theorem find?_eq_head?_filter {α : Type} (l : List α) (P : α → Bool) :
    l.find? P = (l.filter P).head? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.filter_cons]
    cases h : P a
    · simp
    · rfl

/-- `midθ` on the search data. -/
def midS (q : SD × List ℕ) : Option ℕ :=
  ((List.range (q.2.length + 1)).reverse.filter fun θ => midT (q, θ)).head?

/-- `jumpθ` on the search data. -/
def jumpS (q : SD × List ℕ) : Option ℕ :=
  ((List.range q.2.length).filter fun θ => jumpT (q, θ)).head?

theorem midθ_eq (g : CallSt) (ks : List ℕ) : midθ g ks = midS (sdOf g, ks) := by
  unfold midθ midS
  rw [find?_eq_head?_filter]
  rfl

theorem jumpθ_eq (g : CallSt) (ks : List ℕ) : jumpθ g ks = jumpS (sdOf g, ks) := by
  unfold jumpθ jumpS
  rw [find?_eq_head?_filter]
  rfl

theorem midS_pt : ComputableInPolyTime midS (encPair encSD (encList encUnary)) (encOption encUnary) := by
  unfold midS
  have h : ComputableInPolyTime (fun q : SD × List ℕ =>
      (List.range (q.2.length + 1)).reverse.filter fun θ => midT (q, θ))
      (encPair encSD (encList encUnary)) (encList encUnary) :=
    filterWith midT_pt ComputableInPolyTime.id' (by polytime)
  exact (ComputableInPolyTime.head? encUnary).comp h

theorem jumpS_pt : ComputableInPolyTime jumpS (encPair encSD (encList encUnary)) (encOption encUnary) := by
  unfold jumpS
  have h : ComputableInPolyTime (fun q : SD × List ℕ =>
      (List.range q.2.length).filter fun θ => jumpT (q, θ))
      (encPair encSD (encList encUnary)) (encList encUnary) :=
    filterWith jumpT_pt ComputableInPolyTime.id' (by polytime)
  exact (ComputableInPolyTime.head? encUnary).comp h

end GroupIso.Deg2.R1.PT
