import GroupIso.MatrixGroup.Alg.HomogDefs
import GroupIso.MatrixGroup.Alg.PolyTime

/-!
# Homogeneous coordinates: polynomial time

`app:matrix-homogeneous` (`app:matrix-components`): certificates for the construction of
`HomogDefs.lean`. The only loop with a growing state is
the greedy choice of maps (`selH`); each step adds one listed map and its columns, whose sizes
are bounded by the size of the list of maps, so the fold rule
`ComputableInPolyTime.foldlWith_of_bounded_growth` applies.
-/

namespace GroupIso.MatrixGroup.Alg

open Turing.MultiTapeTM GroupIso.GroupIsoSec.ModAlg ComputableInPolyTime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem colsToMat_polyTime' {a : γ → ℕ} {cols : γ → List FVec}
    (ha : ComputableInPolyTime a enc encUnary) (hc : ComputableInPolyTime cols enc (encList encFVec)) :
    ComputableInPolyTime (fun x => colsToMat (a x) (cols x)) enc encFMat :=
  colsToMat_polyTime.comp (g := fun x => (a x, cols x)) (ha.prod hc)

end Compositional

/-- The parameters `(p, d, b)`. -/
abbrev encPdb : ℕ × ℕ × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encFVec))

theorem matOnCol_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × List FVec) × FMat) × ℕ =>
      (FpLA.solve x.1.1.1 x.1.1.2.1 x.1.1.2.2.length (colsMatR x.1.1.2.1 x.1.1.2.2)
        (mulVecF x.1.1.1 x.1.1.2.1 x.1.2 (x.1.1.2.2.getD x.2 []))).getD [])
    (encPair (encPair encPdb encFMat) encUnary) encFVec := by
  have h : ComputableInPolyTime (fun x : ((ℕ × ℕ × List FVec) × FMat) × ℕ =>
      x.1.1.2.2.getD x.2 []) (encPair (encPair encPdb encFMat) encUnary) encFVec :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []
  polytime

theorem matOn_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × FMat => matOn x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPdb encFMat) encFMat := by
  unfold matOn
  have hmap := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encFVec)
    (par := fun x : (ℕ × ℕ × List FVec) × FMat => x)
    (list := fun x => List.range x.1.2.2.length) matOnCol_polyTime ComputableInPolyTime.id'
    (by polytime)
  exact colsToMat_polyTime' (by polytime) hmap

theorem homRho_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × List FMat => homRho x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPdb (encList encFMat)) (encList encFMat) := by
  unfold homRho
  exact ComputableInPolyTime.mapWith (encA := encFMat) (encB := encFMat)
    (par := fun x : (ℕ × ℕ × List FVec) × List FMat => x.1) (list := fun x => x.2)
    matOn_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

theorem interRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat × FMat) × ℕ × ℕ =>
      interRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFMat))))
      (encPair encUnary encUnary)) encFVec := by
  unfold interRow
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem interRow_polyTime' {p m n k l : γ → ℕ} {A B : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => interRow (p x) (m x) (n x) (A x) (B x) (k x) (l x)) enc encFVec :=
  interRow_polyTime.comp (g := fun x => ((p x, m x, n x, A x, B x), k x, l x))
    ((hp.prod (hm.prod (hn.prod (hA.prod hB)))).prod (hk.prod hl))

end Compositional

/-- The parameters `(p, m, n)` and the pairs. -/
abbrev encIR : (ℕ × ℕ × ℕ) × List (FMat × FMat) ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary)) (encList (encPair encFMat encFMat))

theorem interRows_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List (FMat × FMat) => interRows x.1.1 x.1.2.1 x.1.2.2 x.2)
    encIR (encList encFVec) := by
  unfold interRows
  polytime

theorem interBasis_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List (FMat × FMat) => interBasis x.1.1 x.1.2.1 x.1.2.2 x.2)
    encIR (encList encFVec) := by
  have hrows := interRows_polyTime
  have hk := FpLA.kernel_polyTime
  unfold interBasis
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List (FMat × FMat) =>
      (x.1.1, (interRows x.1.1 x.1.2.1 x.1.2.2 x.2).length, x.1.2.1 * x.1.2.2,
        interRows x.1.1 x.1.2.1 x.1.2.2 x.2)) encIR FpLA.encMatIn := by
    polytime
  exact hk.comp (g := fun x : (ℕ × ℕ × ℕ) × List (FMat × FMat) =>
      (x.1.1, (interRows x.1.1 x.1.2.1 x.1.2.2 x.2).length, x.1.2.1 * x.1.2.2,
        interRows x.1.1 x.1.2.1 x.1.2.2 x.2)) h1

theorem vecToMatR_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × FVec => vecToMatR x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) encFVec) encFMat := by
  unfold vecToMatR
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem homRho_polyTime' {p d : γ → ℕ} {b : γ → List FVec} {Sg : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc (encList encFVec))
    (hS : ComputableInPolyTime Sg enc (encList encFMat)) :
    ComputableInPolyTime (fun x => homRho (p x) (d x) (b x) (Sg x)) enc (encList encFMat) :=
  homRho_polyTime.comp (g := fun x => ((p x, d x, b x), Sg x)) ((hp.prod (hd.prod hb)).prod hS)

@[fun_prop]
theorem interBasis_polyTime' {p m n : γ → ℕ} {pairs : γ → List (FMat × FMat)}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hpairs : ComputableInPolyTime pairs enc (encList (encPair encFMat encFMat))) :
    ComputableInPolyTime (fun x => interBasis (p x) (m x) (n x) (pairs x)) enc (encList encFVec) :=
  interBasis_polyTime.comp (g := fun x => ((p x, m x, n x), pairs x)) ((hp.prod (hm.prod hn)).prod hpairs)

@[fun_prop]
theorem vecToMatR_polyTime' {m n : γ → ℕ} {v : γ → FVec}
    (hm : ComputableInPolyTime m enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => vecToMatR (m x) (n x) (v x)) enc encFMat :=
  vecToMatR_polyTime.comp (g := fun x => ((m x, n x), v x)) ((hm.prod hn).prod hv)

end Compositional

theorem homK_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × List FMat => homK x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPdb (encList encFMat)) (encList encFMat) := by
  unfold homK
  polytime

theorem homH_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × List FMat => homH x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPdb (encList encFMat)) (encList encFMat) := by
  unfold homH
  polytime

/-! ### The greedy choice of maps -/

theorem length_encList_append {α : Type} (e : α ↪ List Bool) (l l' : List α) :
    (encList e (l ++ l')).length = (encList e l).length + (encList e l').length := by
  simp [length_encList]

theorem length_encList_singleton {α : Type} (e : α ↪ List Bool) (a : α) :
    (encList e [a]).length = 2 * (e a).length + 1 := by
  simp

theorem headD_le_length_enc (l : List ℕ) : l.headD 0 ≤ (encList encUnary l).length := by
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.headD_cons, length_encList, List.map_cons, List.sum_cons, encUnary_apply,
      List.length_replicate]
    omega

theorem length_enc_getD_le {α : Type} (e : α ↪ List Bool) (l : List α) (i : ℕ) (x : α)
    (hx : (e x).length = 0) : (e (l.getD i x)).length ≤ (encList e l).length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp [hx]
  | some y => exact length_enc_le_of_mem e (List.mem_of_getElem? h)

theorem velt_le_enc (v : FVec) (k : ℕ) : velt v k ≤ (encFVec v).length :=
  (headD_le_length_enc _).trans (length_enc_getD_le _ v k [] (by simp))

theorem length_enc_colOfR (d : ℕ) (F : FMat) (k : ℕ) :
    (encFVec (colOfR d F k)).length ≤ d * (2 * (2 * (encFMat F).length + 1) + 1) := by
  unfold colOfR
  refine (length_encList_le _ _ (b := 2 * (encFMat F).length + 1) fun e he => ?_).trans
    (by simp)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  have h1 := velt_le_enc (F.getD i []) k
  have h2 : (encFVec (F.getD i [])).length ≤ (encFMat F).length :=
    length_enc_getD_le encFVec F i [] (by simp)
  have h3 : (encFElt [velt (F.getD i []) k]).length = 2 * velt (F.getD i []) k + 1 := by
    simp [encFElt]
  rw [h3]
  omega

theorem colOfR_polyTime : ComputableInPolyTime
    (fun x : (ℕ × FMat) × ℕ => colOfR x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encFMat) encUnary) encFVec := by
  unfold colOfR
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem colOfR_polyTime' {d k : γ → ℕ} {F : γ → FMat}
    (hd : ComputableInPolyTime d enc encUnary) (hF : ComputableInPolyTime F enc encFMat)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => colOfR (d x) (F x) (k x)) enc encFVec :=
  colOfR_polyTime.comp (g := fun x => ((d x, F x), k x)) ((hd.prod hF).prod hk)

end Compositional

theorem selHStep_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × ℕ) × (List FMat × List FVec)) × FMat =>
      selHStep x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
    (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair (encList encFMat) (encList encFVec))) encFMat)
    (encPair (encList encFMat) (encList encFVec)) := by
  unfold selHStep
  have htest : ComputableInPolyTime
      (fun x : ((ℕ × ℕ × ℕ) × (List FMat × List FVec)) × FMat =>
        (List.range x.1.1.2.2).all fun k => FpLA.memSpan x.1.1.1 x.1.1.2.1 x.1.2.2 (colOfR x.1.1.2.1 x.2 k))
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encFMat) (encList encFVec))) encFMat) encBool :=
    ComputableInPolyTime.allWith (encA := encUnary)
      (test := fun q : (((ℕ × ℕ × ℕ) × (List FMat × List FVec)) × FMat) × ℕ =>
        FpLA.memSpan q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.2 (colOfR q.1.1.1.2.1 q.1.2 q.2))
      (by polytime) ComputableInPolyTime.id' (by polytime)
  exact ComputableInPolyTime.ite' htest (by polytime) (by polytime)

theorem selH_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List FMat => selH x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat))
    (encList encFMat) := by
  unfold selH
  have h := foldlWith_of_bounded_growth (encA := encFMat) (encL := encList encFMat)
    (encB := encPair (encList encFMat) (encList encFVec))
    (encP := encPair encUnary (encPair encUnary encUnary))
    (par := fun x : (ℕ × ℕ × ℕ) × List FMat => x.1) (list := fun x => x.2)
    (init := fun _ => ((([] : List FMat), ([] : List FVec))))
    (step := fun q st F => selHStep q.1 q.2.1 q.2.2 st F)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) (by polytime) selHStep_polyTime
    (growth := fun x => 4 * (encList encFMat x.2).length + 2 +
      x.1.2.2 * (2 * (x.1.2.1 * (2 * (2 * (encList encFMat x.2).length + 1) + 1)) + 1)) ?_ ?_
  · exact (ComputableInPolyTime.fst _ _).comp h
  · have hE : PolyBounded (fun x : (ℕ × ℕ × ℕ) × List FMat =>
        (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat) x).length)
        (fun x => (encList encFMat x.2).length) :=
      (ComputableInPolyTime.snd _ _).polyBounded_length
    have hd : PolyBounded (fun x : (ℕ × ℕ × ℕ) × List FMat =>
        (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat) x).length)
        (fun x => x.1.2.1) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hn : PolyBounded (fun x : (ℕ × ℕ × ℕ) × List FMat =>
        (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat) x).length)
        (fun x => x.1.2.2) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    exact (((PolyBounded.const 4).mul hE).add (PolyBounded.const 2)).add (hn.mul
      (((PolyBounded.const 2).mul (hd.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hE).add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1)))
  · intro x st F hF
    have hFE := length_enc_le_of_mem encFMat hF
    unfold selHStep
    split_ifs
    · omega
    · have hcols : (encList encFVec ((List.range x.1.2.2).map (colOfR x.1.2.1 F))).length ≤
          x.1.2.2 * (2 * (x.1.2.1 * (2 * (2 * (encList encFMat x.2).length + 1) + 1)) + 1) := by
        refine (length_encList_le _ _ (b := x.1.2.1 * (2 * (2 * (encList encFMat x.2).length + 1)
          + 1)) fun c hc => ?_).trans (by simp)
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
        refine (length_enc_colOfR _ F k).trans ?_
        gcongr
      rw [length_encPair, length_encPair, length_encList_append, length_encList_append,
        length_encList_singleton]
      omega

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem homK_polyTime' {p d : γ → ℕ} {b : γ → List FVec} {Sg : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc (encList encFVec))
    (hS : ComputableInPolyTime Sg enc (encList encFMat)) :
    ComputableInPolyTime (fun x => homK (p x) (d x) (b x) (Sg x)) enc (encList encFMat) :=
  homK_polyTime.comp (g := fun x => ((p x, d x, b x), Sg x)) ((hp.prod (hd.prod hb)).prod hS)

@[fun_prop]
theorem homH_polyTime' {p d : γ → ℕ} {b : γ → List FVec} {Sg : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc (encList encFVec))
    (hS : ComputableInPolyTime Sg enc (encList encFMat)) :
    ComputableInPolyTime (fun x => homH (p x) (d x) (b x) (Sg x)) enc (encList encFMat) :=
  homH_polyTime.comp (g := fun x => ((p x, d x, b x), Sg x)) ((hp.prod (hd.prod hb)).prod hS)

@[fun_prop]
theorem selH_polyTime' {p d n : γ → ℕ} {Fs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hF : ComputableInPolyTime Fs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => selH (p x) (d x) (n x) (Fs x)) enc (encList encFMat) :=
  selH_polyTime.comp (g := fun x => ((p x, d x, n x), Fs x)) ((hp.prod (hd.prod hn)).prod hF)

end Compositional

theorem homogOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × List FMat => homogOf x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPdb (encList encFMat)) encHomogOut := by
  unfold homogOf
  polytime

/-- **Polynomial time of the construction of `app:matrix-homogeneous`.** -/
theorem homogAlg_polyTime : ComputableInPolyTime homogAlg HomogInst.enc encHomogOut := by
  have htup : ComputableInPolyTime HomogInst.equivTuple HomogInst.enc
      (encPair MatGrpInst.enc (encList QTMTInst.encFMat)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hbase : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h1 : ComputableInPolyTime (fun J : HomogInst => MatGrpInst.equivTuple J.base) HomogInst.enc
      MatGrpInst.encTuple :=
    hbase.comp ((ComputableInPolyTime.fst _ _).comp htup)
  have hS : ComputableInPolyTime (fun J : HomogInst => J.S) HomogInst.enc (encList encFMat) :=
    (ComputableInPolyTime.snd _ _).comp htup
  have hp : ComputableInPolyTime (fun J : HomogInst => J.base.p) HomogInst.enc encUnary :=
    (ComputableInPolyTime.fst _ _).comp h1
  have hd : ComputableInPolyTime (fun J : HomogInst => J.base.d) HomogInst.enc encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp h1)
  have hb : ComputableInPolyTime (fun J : HomogInst => J.base.budget) HomogInst.enc encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp h1))
  have hX : ComputableInPolyTime (fun J : HomogInst => homX J.base.p J.base.d J.base.budget J.S)
      HomogInst.enc (encList encFVec) := by
    unfold homX
    exact nextSub_polyTime' hp hd hb hS (ComputableInPolyTime.const [])
  exact homogOf_polyTime.comp (g := fun J : HomogInst =>
    ((J.base.p, J.base.d, homX J.base.p J.base.d J.base.budget J.S), J.S))
    ((hp.prod (hd.prod hX)).prod hS)

end GroupIso.MatrixGroup.Alg
