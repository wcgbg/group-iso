import GroupIso.Deg2.R1.Defs
import GroupIso.Deg2.Alg3.LblPT
import GroupIso.Deg2.Alg3.ChildPT1
import GroupIso.MatrixGroup.Alg.PolyTime
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# Step R1: polynomial time of the adapted data

The adapted data `adData f` of `Deg2/R1/Defs.lean` (composition flags of `thm:group-1`(1) and
adapted bases) is computed in polynomial time (`adData_pt`). The adapted basis is a fold whose
state grows by at most one flag term per step (`adBasis_pt`).
-/

namespace GroupIso.Deg2.R1.PT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.ModAlg
  Turing.MultiTapeTM ComputableInPolyTime

/-- The encoding of the adapted data of a module. -/
abbrev encAd : FMat × FMat × List ℕ ↪ List Bool :=
  encPair QTMTInst.encFMat (encPair QTMTInst.encFMat (encList encUnary))

/-- The encoding of the parameters `(p, d, F)` of the adapted basis. -/
abbrev encPF : ℕ × ℕ × List (List FVec) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList (encList QTMTInst.encFVec)))

/-- The encoding of the state of the adapted basis. -/
abbrev encSt : List FVec × List ℕ ↪ List Bool :=
  encPair (encList QTMTInst.encFVec) (encList encUnary)

theorem adStep_pt : ComputableInPolyTime
    (fun q : ((ℕ × ℕ × List (List FVec)) × (List FVec × List ℕ)) × ℕ =>
      adStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
    (encPair (encPair encPF encSt) encUnary) encSt := by
  unfold adStep
  polytime

theorem length_getD_le {α : Type} (e : α ↪ List Bool) (l : List (List α)) (j : ℕ) :
    (encList e (l.getD j [])).length ≤ (encList (encList e) l).length := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj, length_encList (encList e) l]
    have := List.le_sum_of_mem (List.mem_map.2 ⟨l[j], List.getElem_mem hj, rfl⟩ :
      2 * (encList e l[j]).length + 1 ∈ l.map fun a => 2 * (encList e a).length + 1)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem selB_fold_sublist (p d : ℕ) (L : List FVec) :
    ∀ (l pre B : List FVec), B.Sublist pre →
      (l.foldl (MatrixGroup.Alg.selStep p d L) B).Sublist (pre ++ l) := by
  intro l
  induction l with
  | nil => intro pre B h; simpa using h
  | cons x l ih =>
    intro pre B h
    rw [List.foldl_cons, show pre ++ x :: l = (pre ++ [x]) ++ l by simp]
    exact ih _ _ (MatrixGroup.Alg.selStep_sublist p d L B x pre h)

theorem selB_sublist (p d : ℕ) (L Ω : List FVec) : (MatrixGroup.Alg.selB p d L Ω).Sublist Ω := by
  have := selB_fold_sublist p d L Ω [] [] List.Sublist.slnil
  simpa [MatrixGroup.Alg.selB] using this

theorem length_encList_append {α : Type} (e : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList e (l₁ ++ l₂)).length = (encList e l₁).length + (encList e l₂).length := by
  rw [length_encList, length_encList, length_encList, List.map_append, List.sum_append]

theorem adBasis_pt : ComputableInPolyTime (fun q : ℕ × ℕ × List (List FVec) =>
    adBasis q.1 q.2.1 q.2.2) encPF encSt := by
  unfold adBasis
  have hstep := adStep_pt
  have hgrowth : PolyBounded (fun q : ℕ × ℕ × List (List FVec) => (encPF q).length)
      (fun q => 3 * (encPF q).length * ((encPF q).length + 3)) :=
    ((PolyBounded.const 3).mul PolyBounded.self).mul (PolyBounded.self.add (PolyBounded.const 3))
  refine foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encSt)
    (encP := encPF) (par := fun q => q) (step := fun q st j => adStep q.1 q.2.1 q.2.2 st j)
    ComputableInPolyTime.id' (by polytime) (by polytime) hstep hgrowth ?_
  intro q st j hj
  rw [List.mem_range] at hj
  set S := MatrixGroup.Alg.selB q.1 q.2.1 st.1 (q.2.2.getD j [])
  have hsub : S.Sublist (q.2.2.getD j []) := selB_sublist _ _ _ _
  have h1 := MatrixGroup.Alg.length_encList_sublist QTMTInst.encFVec hsub
  have h2 := length_getD_le QTMTInst.encFVec q.2.2 j
  have h3 : (encList (encList QTMTInst.encFVec) q.2.2).length ≤ (encPF q).length := by
    simp only [encPF, length_encPair]; omega
  have hlenF : q.2.2.length ≤ (encPF q).length := by
    have := SizedListEncoding.length_le (encA := encList QTMTInst.encFVec)
      (encL := encList (encList QTMTInst.encFVec)) q.2.2
    omega
  have hS : S.length ≤ (encList QTMTInst.encFVec S).length :=
    SizedListEncoding.length_le (encA := QTMTInst.encFVec) (encL := encList QTMTInst.encFVec) S
  have h4 : (encList encUnary (S.map fun _ => j)).length = S.length * (2 * j + 1) := by
    rw [length_encList]
    simp [encUnary_apply]
  show (encSt (st.1 ++ S, st.2 ++ S.map fun _ => j)).length ≤ (encSt st).length +
    3 * (encPF q).length * ((encPF q).length + 3)
  generalize (encPF q).length = n at h3 hlenF ⊢
  simp only [encSt, length_encPair, length_encList_append]
  rw [h4]
  have h5 : S.length * (2 * j + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem adBasis_pt' {p d : γ → ℕ} {F : γ → List (List FVec)}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hF : ComputableInPolyTime F enc (encList (encList QTMTInst.encFVec))) :
    ComputableInPolyTime (fun x => adBasis (p x) (d x) (F x)) enc encSt :=
  adBasis_pt.comp (g := fun x => (p x, d x, F x)) (hp.prod (hd.prod hF))

@[fun_prop]
theorem flagL_pt' {p d b : γ → ℕ} {gens : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => MatrixGroup.Alg.flagL (p x) (d x) (b x) (gens x)) enc
      (encList (encList QTMTInst.encFVec)) :=
  MatrixGroup.Alg.flagL_polyTime.comp (g := fun x => (p x, d x, b x, gens x))
    (hp.prod (hd.prod (hb.prod hg)))

end Compositional

/-- The adapted data of an active module. -/
def adAct (p d b : ℕ) (gens : List FMat) : FMat × FMat × List ℕ :=
  (colsMatR d (adBasis p d (MatrixGroup.Alg.flagL p d b gens)).1,
    FpA.matInvP p d (colsMatR d (adBasis p d (MatrixGroup.Alg.flagL p d b gens)).1),
    (adBasis p d (MatrixGroup.Alg.flagL p d b gens)).2)

/-- The adapted data of an auxiliary module. -/
def adAux (p d : ℕ) : FMat × FMat × List ℕ := (FpA.idMatP p d, FpA.idMatP p d, List.replicate d 0)

theorem adAct_pt : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × List FMat => adAct q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList QTMTInst.encFMat)))) encAd := by
  unfold adAct; polytime

theorem adAux_pt : ComputableInPolyTime (fun q : ℕ × ℕ => adAux q.1 q.2) (encPair encUnary encUnary)
    encAd := by
  unfold adAux; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem adAct_pt' {p d b : γ → ℕ} {gens : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => adAct (p x) (d x) (b x) (gens x)) enc encAd :=
  adAct_pt.comp (g := fun x => (p x, d x, b x, gens x)) (hp.prod (hd.prod (hb.prod hg)))

@[fun_prop]
theorem adAux_pt' {p d : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => adAux (p x) (d x)) enc encAd :=
  adAux_pt.comp (g := fun x => (p x, d x)) (hp.prod hd)

end Compositional

/-- The module `i` is active. -/
def isAct (kinds : List ℕ) (i : ℕ) : Bool := kinds.getD i 0 == 0

/-- The generator matrices of the module `i`. -/
def gensI (reps : List (List FMat)) (i : ℕ) : List FMat := reps.map fun r => r.getD i []

theorem isAct_pt : ComputableInPolyTime (fun q : List ℕ × ℕ => isAct q.1 q.2)
    (encPair (encList encUnary) encUnary) encBool := by
  unfold isAct; polytime

theorem gensI_pt : ComputableInPolyTime (fun q : List (List FMat) × ℕ => gensI q.1 q.2)
    (encPair (encList (encList QTMTInst.encFMat)) encUnary) (encList QTMTInst.encFMat) := by
  unfold gensI; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem isAct_pt' {k : γ → List ℕ} {i : γ → ℕ} (hk : ComputableInPolyTime k enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => isAct (k x) (i x)) enc encBool :=
  isAct_pt.comp (g := fun x => (k x, i x)) (hk.prod hi)

@[fun_prop]
theorem gensI_pt' {k : γ → List (List FMat)} {i : γ → ℕ}
    (hk : ComputableInPolyTime k enc (encList (encList QTMTInst.encFMat)))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => gensI (k x) (i x)) enc (encList QTMTInst.encFMat) :=
  gensI_pt.comp (g := fun x => (k x, i x)) (hk.prod hi)

end Compositional

/-- The adapted data of the module `i`, on the tuple form of the instance and the kinds. -/
def adOfT (t : QTMTInst.Tuple) (kinds : List ℕ) (i : ℕ) : FMat × FMat × List ℕ :=
  bif isAct kinds i then
    adAct t.1.1 (t.2.2.2.1.getD i 0) t.2.2.2.2.2.2.2.2.2.2.2 (gensI t.2.2.2.2.1 i)
  else adAux t.1.1 (t.2.2.2.1.getD i 0)

theorem adOf_eq (f : CallSt) (i : ℕ) : adOf f i = adOfT (QTMTInst.equivTuple f.1) f.2.1 i := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  unfold adOf adOfT adAct adAux flagOf gensOf isAct gensI
  by_cases h : bk.1.getD i 0 = 0
  · simp only [h, beq_self_eq_true, Bool.cond_true, ite_true]
    rfl
  · simp only [h, ite_false]
    rw [show (bk.1.getD i 0 == 0) = false from by simpa using h, Bool.cond_false]
    rfl

theorem adOfT_pt : ComputableInPolyTime (fun q : (QTMTInst.Tuple × List ℕ) × ℕ => adOfT q.1.1 q.1.2 q.2)
    (encPair (encPair encQT (encList encUnary)) encUnary) encAd := by
  unfold adOfT
  polytime

@[fun_prop]
theorem adOfT_pt' {γ : Type} {enc : γ ↪ List Bool} {t : γ → QTMTInst.Tuple} {k : γ → List ℕ}
    {i : γ → ℕ} (ht : ComputableInPolyTime t enc encQT)
    (hk : ComputableInPolyTime k enc (encList encUnary)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => adOfT (t x) (k x) (i x)) enc encAd :=
  adOfT_pt.comp (g := fun x => ((t x, k x), i x)) ((ht.prod hk).prod hi)

/-- **The adapted data run in polynomial time.** -/
theorem kinds_pt : ComputableInPolyTime (fun f : CallSt => f.2.1) encCallSt (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)

theorem adData_pt : ComputableInPolyTime adData encCallSt (encList encAd) := by
  have ht := tupleC_polyTime
  have hk := kinds_pt
  have e : adData = fun f : CallSt => (List.range (QTMTInst.equivTuple f.1).2.2.2.1.length).map
      fun i => adOfT (QTMTInst.equivTuple f.1) f.2.1 i := by
    funext f
    unfold adData
    refine List.map_congr_left fun i _ => adOf_eq f i
  rw [e]
  have hf : ComputableInPolyTime (fun q : CallSt × ℕ => adOfT (QTMTInst.equivTuple q.1.1) q.1.2.1 q.2)
      (encPair encCallSt encUnary) encAd := by
    have ht' : ComputableInPolyTime (fun q : CallSt × ℕ => QTMTInst.equivTuple q.1.1)
        (encPair encCallSt encUnary) encQT := ht.comp (ComputableInPolyTime.fst _ _)
    have hk' : ComputableInPolyTime (fun q : CallSt × ℕ => q.1.2.1)
        (encPair encCallSt encUnary) (encList encUnary) := hk.comp (ComputableInPolyTime.fst _ _)
    clear ht hk e
    polytime
  have hl : ComputableInPolyTime (fun f : CallSt => List.range (QTMTInst.equivTuple f.1).2.2.2.1.length)
      encCallSt (encList encUnary) := by
    clear hf hk e; polytime
  exact mapWith hf ComputableInPolyTime.id' hl

end GroupIso.Deg2.R1.PT
