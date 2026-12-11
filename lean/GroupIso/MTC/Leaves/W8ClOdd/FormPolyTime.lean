import GroupIso.MTC.Leaves.W8ClOdd.FormAlg
import GroupIso.MTC.Alg.DigitsPolyTime
import GroupIso.MTC.Leaves.CoordsPolyTime
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# Isometries of `ε`-Hermitian forms by enumeration: polynomial time

`formL_polyTime`: the algorithm `formL` (`FormAlg.lean`, `linear:represented-algebra-outputs`) runs in polynomial
time on every input. The enumeration has `N` vectors, `N` being part of the input in unary; the
state of the column search is a list of indices below `N` that grows by one index per step
(`foldlWith_of_bounded_growth`).
-/

namespace GroupIso.W8ClOdd

open Turing.MultiTapeTM GroupIso.MTC.Alg GroupIso.FqLA GroupIso.MTC.Leaves GroupIso.W7MTC

attribute [local fun_prop] memSpan_polyTime'

section Routines

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem nzE_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {e : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (he : ComputableInPolyTime e enc encFElt) :
    ComputableInPolyTime (fun c => nzE ⟨p c, poly c⟩ (e c)) enc encBool := by
  unfold nzE
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.beq (red_polyTime hp hpoly he)
      (red_polyTime hp hpoly (ComputableInPolyTime.const [])))

theorem sgV_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FVec × FVec => sgV ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encFVec encFVec)))
    encFVec := by
  unfold sgV FieldPres.deg
  polytime

@[fun_prop]
theorem sgV_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {sig v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hs : ComputableInPolyTime sig enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun c => sgV ⟨p c, poly c⟩ (n c) (sig c) (v c)) enc encFVec :=
  sgV_polyTime.comp (g := fun c => ((p c, poly c), n c, sig c, v c))
    ((hp.prod hpoly).prod (hn.prod (hs.prod hv)))

theorem sfL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FVec × FMat × FVec × FVec =>
      sfL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair encFVec (encPair encFMat (encPair encFVec encFVec)))))
    encFElt := by
  unfold sfL
  polytime

@[fun_prop]
theorem sfL_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {sig u v : γ → FVec} {B : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hs : ComputableInPolyTime sig enc encFVec)
    (hB : ComputableInPolyTime B enc encFMat) (hu : ComputableInPolyTime u enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun c => sfL ⟨p c, poly c⟩ (n c) (sig c) (B c) (u c) (v c)) enc
      encFElt :=
  sfL_polyTime.comp (g := fun c => ((p c, poly c), n c, sig c, B c, u c, v c))
    ((hp.prod hpoly).prod (hn.prod (hs.prod (hB.prod (hu.prod hv)))))

theorem eqE_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × FElt × FElt => eqE ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encFElt encFElt)) encBool := by
  unfold eqE
  polytime

@[fun_prop]
theorem eqE_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {a b : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encFElt) (hb : ComputableInPolyTime b enc encFElt) :
    ComputableInPolyTime (fun c => eqE ⟨p c, poly c⟩ (a c) (b c)) enc encBool :=
  eqE_polyTime.comp (g := fun c => ((p c, poly c), a c, b c)) ((hp.prod hpoly).prod (ha.prod hb))

theorem okL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FVec × FMat × FMat × List FVec × FVec =>
      okL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair encFVec (encPair encFMat (encPair encFMat
        (encPair (encList encFVec) encFVec)))))) encBool := by
  unfold okL
  polytime

@[fun_prop]
theorem okL_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {sig v : γ → FVec} {B G : γ → FMat}
    {cols : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hs : ComputableInPolyTime sig enc encFVec)
    (hB : ComputableInPolyTime B enc encFMat) (hG : ComputableInPolyTime G enc encFMat)
    (hc : ComputableInPolyTime cols enc (encList encFVec))
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun c => okL ⟨p c, poly c⟩ (n c) (sig c) (B c) (G c) (cols c) (v c)) enc
      encBool :=
  okL_polyTime.comp (g := fun c => ((p c, poly c), n c, sig c, B c, G c, cols c, v c))
    ((hp.prod hpoly).prod (hn.prod (hs.prod (hB.prod (hG.prod (hc.prod hv))))))

theorem colsOf_polyTime : ComputableInPolyTime
    (fun z : List FVec × List FVec × List ℕ => colsOf z.1 z.2.1 z.2.2)
    (encPair (encList encFVec) (encPair (encList encFVec) (encList encUnary)))
    (encList encFVec) := by
  unfold colsOf
  polytime

@[fun_prop]
theorem colsOf_polyTime' {vs pre : γ → List FVec} {idx : γ → List ℕ}
    (hvs : ComputableInPolyTime vs enc (encList encFVec))
    (hpre : ComputableInPolyTime pre enc (encList encFVec))
    (hidx : ComputableInPolyTime idx enc (encList encUnary)) :
    ComputableInPolyTime (fun c => colsOf (vs c) (pre c) (idx c)) enc (encList encFVec) :=
  colsOf_polyTime.comp (g := fun c => (vs c, pre c, idx c)) (hvs.prod (hpre.prod hidx))

/-- The encoding of the parameters of the search. -/
abbrev encSPar : SPar ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encFVec (encPair encFMat
    (encPair encFMat (encPair (encList encFVec) (encList encFVec))))))

theorem stepL_polyTime : ComputableInPolyTime (fun z : (SPar × Option (List ℕ)) × ℕ =>
    stepL z.1.1 z.1.2 z.2) (encPair (encPair encSPar (encOption (encList encUnary))) encUnary)
    (encOption (encList encUnary)) := by
  unfold stepL
  polytime

theorem length_stepL_le (q : SPar) (st : Option (List ℕ)) (a : ℕ) :
    (encOption (encList encUnary) (stepL q st a)).length ≤
      (encOption (encList encUnary) st).length + (2 * q.2.2.2.2.2.1.length + 1) := by
  cases st with
  | none => simp [stepL]
  | some idx =>
    simp only [stepL, Option.elim_some]
    cases h : (List.range q.2.2.2.2.2.1.length).find? _ with
    | none => simp
    | some i =>
      have hi : i < q.2.2.2.2.2.1.length := List.mem_range.1 (List.mem_of_find?_eq_some h)
      simp only [Option.map_some, encOption_some, List.length_cons, length_encList,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, encUnary_apply, List.length_replicate]
      omega

theorem chosenL_polyTime : ComputableInPolyTime chosenL encSPar (encOption (encList encUnary)) := by
  unfold chosenL
  have hpar : ComputableInPolyTime (fun q : SPar => q) encSPar encSPar := ComputableInPolyTime.id'
  have hlist : ComputableInPolyTime (fun q : SPar => List.range (q.2.1 - q.2.2.2.2.2.2.length))
      encSPar (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun _ : SPar => (some [] : Option (List ℕ))) encSPar
      (encOption (encList encUnary)) := ComputableInPolyTime.const _
  have hgrowth : PolyBounded (fun q : SPar => (encSPar q).length)
      (fun q => 2 * q.2.2.2.2.2.1.length + 1) := by
    have h : ComputableInPolyTime (fun q : SPar => q.2.2.2.2.2.1.length) encSPar encUnary := by
      polytime
    exact ((PolyBounded.const 2).mul h.polyBounded).add (PolyBounded.const 1)
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary)
    (encB := encOption (encList encUnary)) (encP := encSPar) hpar hlist hinit stepL_polyTime
    hgrowth fun q st a _ => length_stepL_le q st a

theorem searchL_polyTime : ComputableInPolyTime searchL encSPar (encOption (encList encFVec)) := by
  unfold searchL
  have hc := chosenL_polyTime
  polytime

@[fun_prop]
theorem searchL_polyTime' {q : γ → SPar} (hq : ComputableInPolyTime q enc encSPar) :
    ComputableInPolyTime (fun c => searchL (q c)) enc (encOption (encList encFVec)) :=
  searchL_polyTime.comp hq

end Routines

section Main

theorem vecsL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ => vecsL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary encUnary))
    (encList encFVec) := by
  unfold vecsL
  polytime

theorem matOfCols_polyTime : ComputableInPolyTime (fun z : ℕ × List FVec => matOfCols z.1 z.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold matOfCols
  polytime

theorem unitsL_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ => unitsL z.1 z.2)
    (encPair encUnary encUnary) (encList encFVec) := by
  unfold unitsL
  polytime

/-- The encoding of the inputs `((p, poly), n, N, sig, B, G)` of `formL`. -/
abbrev encFIn : ((ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat) ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair encUnary (encPair encFVec (encPair encFMat encFMat))))

@[fun_prop]
theorem matOfCols_polyTime' {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {cols : γ → List FVec}
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime cols enc (encList encFVec)) :
    ComputableInPolyTime (fun c => matOfCols (n c) (cols c)) enc encFMat :=
  matOfCols_polyTime.comp (g := fun c => (n c, cols c)) (hn.prod hc)

@[fun_prop]
theorem unitsL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {n k : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun c => unitsL (n c) (k c)) enc (encList encFVec) :=
  unitsL_polyTime.comp (g := fun c => (n c, k c)) (hn.prod hk)

@[fun_prop]
theorem vecsL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p n N : γ → ℕ} {poly : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hN : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun c => vecsL ⟨p c, poly c⟩ (n c) (N c)) enc (encList encFVec) :=
  vecsL_polyTime.comp (g := fun c => ((p c, poly c), n c, N c)) ((hp.prod hpoly).prod (hn.prod hN))

theorem isoL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat =>
      isoL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    encFIn (encOption encFMat) := by
  have hq : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat =>
      (((z.1.1, z.1.2), z.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2,
        vecsL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1, []) : SPar)) encFIn encSPar := by
    polytime
  have h := searchL_polyTime.comp hq
  change ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat =>
    (searchL (((z.1.1, z.1.2), z.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2,
        vecsL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1, []) : SPar)).map (matOfCols z.2.1)) _ _
  polytime

theorem candL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FVec × FMat × List FVec × ℕ × FVec =>
      candL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encFVec
      (encPair encFMat (encPair (encList encFVec) (encPair encUnary encFVec))))))
    (encOption encFMat) := by
  unfold candL
  polytime

theorem gensL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat =>
      gensL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1)
    encFIn (encList encFMat) := by
  have hc := candL_polyTime
  unfold gensL
  let E := encFIn
  have hz : ComputableInPolyTime (fun w : ((ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat) × ℕ => w.1)
      (encPair E encUnary) E := ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun w : ((ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat) × ℕ => w.2)
      (encPair E encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hvs : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat =>
      vecsL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1) E (encList encFVec) := by polytime
  have hinner : ComputableInPolyTime
      (fun w : ((ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat) × ℕ =>
        (vecsL ⟨w.1.1.1, w.1.1.2⟩ w.1.2.1 w.1.2.2.1).map
          (candL ⟨w.1.1.1, w.1.1.2⟩ w.1.2.1 w.1.2.2.2.1 w.1.2.2.2.2.1
            (vecsL ⟨w.1.1.1, w.1.1.2⟩ w.1.2.1 w.1.2.2.1) w.2))
      (encPair E encUnary) (encList (encOption encFMat)) := by
    refine ComputableInPolyTime.mapWithInput (hvs.comp hz) ?_
    exact hc.comp (g := fun u : (((ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat) × ℕ) × FVec =>
      ((u.1.1.1.1, u.1.1.1.2), u.1.1.2.1, u.1.1.2.2.2.1, u.1.1.2.2.2.2.1,
        vecsL ⟨u.1.1.1.1, u.1.1.1.2⟩ u.1.1.2.1 u.1.1.2.2.1, u.1.2, u.2)) (by polytime)
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat) (k : ℕ) =>
      (vecsL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1).map
        (candL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.2.1 z.2.2.2.2.1 (vecsL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1) k))
    (hlist := (by polytime : ComputableInPolyTime
      (fun z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat => List.range z.2.1) E
      (encList encUnary))) hinner
  have hfilt := (ComputableInPolyTime.filter (encA := encOption encFMat)
    (test := Option.isSome) (by polytime)).comp hflat
  have hget : ComputableInPolyTime (fun o : Option FMat => o.getD []) (encOption encFMat)
      encFMat := by polytime
  exact (ComputableInPolyTime.map hget).comp hfilt

/-- **`formL` runs in polynomial time.** -/
theorem formL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × FVec × FMat × FMat =>
      formL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    encFIn (encPair (encOption encFMat) (encList encFMat)) :=
  isoL_polyTime.prod gensL_polyTime

end Main

end GroupIso.W8ClOdd
