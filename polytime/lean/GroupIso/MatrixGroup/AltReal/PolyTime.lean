import GroupIso.MatrixGroup.AltReal.Defs
import GroupIso.MatrixGroup.Alg.PolyTime
import GroupIso.MatrixGroup.LC.CoordsPolyTime

/-!
# `app:matrix-alternating-realization`: polynomial time

`app:matrix-alternating-dominant`. Certificates for the algorithm of `GroupIso.MatrixGroup.AltReal.Defs`, in
time polynomial in the encoded instance, whose unary budget is at least `p^n`. The orbits are
sublists of `allVecs` (`Alg.orbit_polyTime'`), the pair orbit of letters is a sublist of the
list of all pairs, the stars are sublists of the orbit, and the list of distinct stars adds at
most one entry per step.
-/

namespace GroupIso.W4AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup
open QTMTInst (encFVec encFMat)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem zsub_polyTime' {p x y : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun c => zsub (p c) (x c) (y c)) enc encUnary := by
  unfold zsub
  polytime

@[fun_prop]
theorem ind_polyTime' {b : γ → Bool} (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun c => ind (b c)) enc encUnary := by
  unfold ind
  polytime

@[fun_prop]
theorem vadd_polyTime' {p n : γ → ℕ} {v w : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc encFVec)
    (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun c => vadd (p c) (n c) (v c) (w c)) enc encFVec := by
  unfold vadd
  polytime

@[fun_prop]
theorem vecEq_polyTime' {p n : γ → ℕ} {v w : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc encFVec)
    (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun c => vecEq (p c) (n c) (v c) (w c)) enc encBool := by
  unfold vecEq
  polytime

@[fun_prop]
theorem dmat_polyTime' {p n : γ → ℕ} {g : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hg : ComputableInPolyTime g enc encFMat) :
    ComputableInPolyTime (fun c => dmat (p c) (n c) (g c)) enc encFMat := by
  unfold dmat
  polytime

@[fun_prop]
theorem orbG_polyTime' {p n bud : γ → ℕ} {gS : γ → List FMat} {v w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime bud enc encUnary) (hg : ComputableInPolyTime gS enc (encList encFMat))
    (hv : ComputableInPolyTime v enc encFVec) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun c => orbG (p c) (n c) (bud c) (gS c) (v c) (w c)) enc
      (encList encFVec) := by
  unfold orbG
  polytime

@[fun_prop]
theorem starC_polyTime' {p n : γ → ℕ} {O G : γ → List FVec} {x y : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime O enc (encList encFVec))
    (hG : ComputableInPolyTime G enc (encList encFVec))
    (hx : ComputableInPolyTime x enc encFVec) (hy : ComputableInPolyTime y enc encFVec) :
    ComputableInPolyTime (fun c => starC (p c) (n c) (O c) (G c) (x c) (y c)) enc
      (encList encFVec) := by
  unfold starC
  polytime

theorem dedupL_polyTime' {α : Type} [DecidableEq α] {encA : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l enc (encList encA))
    (hdec : ComputableInPolyTime (fun q : α × List α => decide (q.1 ∈ q.2))
      (encPair encA (encList encA)) encBool) :
    ComputableInPolyTime (fun c => dedupL (l c)) enc (encList encA) := by
  unfold dedupL
  have hstep : ComputableInPolyTime (fun q : (γ × List α) × α => dedupStep q.1.2 q.2)
      (encPair (encPair enc (encList encA)) encA) (encList encA) := by
    unfold dedupStep
    exact ite (hdec.comp ((snd _ _).prod (fst _ _).snd')) (fst _ _).snd'
      (listAppend' (fst _ _).snd' (cons' (snd _ _) (const [])))
  exact foldlWithInput_of_bounded_growth (encIn := enc) (encA := encA) (encB := encList encA)
    (list := l) (init := fun _ => []) (step := fun _ acc X => dedupStep acc X) (const _)
    ⟨hl, hstep, inferInstance, inferInstance⟩
    (growth := fun c => 2 * (encList encA (l c)).length + 1)
    ⟨((PolyBounded.const 2).mul hl.polyBounded_length).add (.const 1), fun c acc X hX => by
      have := SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) _ X hX
      unfold dedupStep
      split
      · omega
      · simp only [encList_append, encList_cons, encList_nil, List.append_nil,
          List.length_append, length_frame]
        omega⟩

@[fun_prop]
theorem starsOf_polyTime' {p n : γ → ℕ} {O G : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime O enc (encList encFVec))
    (hG : ComputableInPolyTime G enc (encList encFVec)) :
    ComputableInPolyTime (fun c => starsOf (p c) (n c) (O c) (G c)) enc
      (encList (encList encFVec)) := by
  unfold starsOf
  exact dedupL_polyTime' (by polytime) (by polytime)

@[fun_prop]
theorem imgC_polyTime' {p n : γ → ℕ} {O X : γ → List FVec} {g : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime O enc (encList encFVec)) (hg : ComputableInPolyTime g enc encFMat)
    (hX : ComputableInPolyTime X enc (encList encFVec)) :
    ComputableInPolyTime (fun c => imgC (p c) (n c) (O c) (g c) (X c)) enc (encList encFVec) := by
  unfold imgC
  polytime

@[fun_prop]
theorem actSt_polyTime' {p n : γ → ℕ} {O : γ → List FVec} {st : γ → List (List FVec)}
    {g : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime O enc (encList encFVec))
    (hst : ComputableInPolyTime st enc (encList (encList encFVec)))
    (hg : ComputableInPolyTime g enc encFMat) :
    ComputableInPolyTime (fun c => actSt (p c) (n c) (O c) (st c) (g c)) enc
      (encList encUnary) := by
  unfold actSt
  have hbody : ComputableInPolyTime (fun q : γ × ℕ =>
      @List.idxOf _ instBEqOfDecidableEq (imgC (p q.1) (n q.1) (O q.1) (g q.1) ((st q.1).getD q.2 []))
        (st q.1)) (encPair enc encUnary) encUnary :=
    (ComputableInPolyTime.idxOf (encList encFVec)).comp
      (g := fun q : γ × ℕ => (st q.1, imgC (p q.1) (n q.1) (O q.1) (g q.1) ((st q.1).getD q.2 [])))
      (by polytime)
  exact mapWithInput (f := fun c i =>
    @List.idxOf _ instBEqOfDecidableEq (imgC (p c) (n c) (O c) (g c) ((st c).getD i [])) (st c))
    (by polytime) hbody

@[fun_prop]
theorem eqRow_polyTime' {p n a k i : γ → ℕ} {g : γ → FMat} {σ : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hg : ComputableInPolyTime g enc encFMat)
    (hσ : ComputableInPolyTime σ enc (encList encUnary)) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => eqRow (p c) (n c) (a c) (g c) (σ c) (k c) (i c)) enc
      encFVec := by
  unfold eqRow
  polytime

@[fun_prop]
theorem lastRow_polyTime' {n a i : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => lastRow (n c) (a c) (i c)) enc encFVec := by
  unfold lastRow
  polytime

@[fun_prop]
theorem sumRow_polyTime' {n a i : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => sumRow (n c) (a c) (i c)) enc encFVec := by
  unfold sumRow
  polytime

@[fun_prop]
theorem phiRows_polyTime' {p n a : γ → ℕ} {gS : γ → List FMat} {σs : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hg : ComputableInPolyTime gS enc (encList encFMat))
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun c => phiRows (p c) (n c) (a c) (gS c) (σs c)) enc
      (encList encFVec) := by
  unfold phiRows
  polytime

theorem kernel_polyTime'' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => FpLA.kernel (p x) (n x) (m x) (A x)) enc (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

theorem rank_polyTime'' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => FpLA.rank (p x) (n x) (m x) (A x)) enc encUnary :=
  FpLA.rank_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

@[fun_prop]
theorem phiBasis_polyTime' {p n a : γ → ℕ} {gS : γ → List FMat} {σs : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hg : ComputableInPolyTime gS enc (encList encFMat))
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun c => phiBasis (p c) (n c) (a c) (gS c) (σs c)) enc
      (encList encFVec) := by
  unfold phiBasis
  have hr := phiRows_polyTime' hp hn ha hg hσ
  exact kernel_polyTime'' hp (by polytime) (by polytime) hr

@[fun_prop]
theorem epsMat_polyTime' {n a : γ → ℕ} {N : γ → List FVec}
    (hn : ComputableInPolyTime n enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hN : ComputableInPolyTime N enc (encList encFVec)) :
    ComputableInPolyTime (fun c => epsMat (n c) (a c) (N c)) enc encFMat := by
  unfold epsMat
  polytime

@[fun_prop]
theorem kEnt_polyTime' {p a m i c' : γ → ℕ} {E : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hE : ComputableInPolyTime E enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c' enc encUnary) :
    ComputableInPolyTime (fun c => kEnt (p c) (a c) (m c) (E c) (i c) (c' c)) enc encUnary := by
  unfold kEnt
  polytime

@[fun_prop]
theorem kCol_polyTime' {p n a m c' : γ → ℕ} {E : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hc : ComputableInPolyTime c' enc encUnary) :
    ComputableInPolyTime (fun c => kCol (p c) (n c) (a c) (m c) (E c) (c' c)) enc encFVec := by
  unfold kCol
  polytime

@[fun_prop]
theorem kMat_polyTime' {p n a m : γ → ℕ} {E : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) :
    ComputableInPolyTime (fun c => kMat (p c) (n c) (a c) (m c) (E c)) enc encFMat := by
  unfold kMat
  polytime

@[fun_prop]
theorem constPat_polyTime' {p a m : γ → ℕ} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun c => constPat (p c) (a c) (m c) (v c)) enc encBool := by
  unfold constPat
  polytime

@[fun_prop]
theorem indV_polyTime' {m L r : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => indV (m c) (L c) (r c)) enc encFVec := by
  unfold indV
  polytime

@[fun_prop]
theorem constZero_polyTime' {p n a m : γ → ℕ} {K : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hK : ComputableInPolyTime K enc encFMat) :
    ComputableInPolyTime (fun c => constZero (p c) (n c) (a c) (m c) (K c)) enc encBool := by
  unfold constZero
  polytime

@[fun_prop]
theorem rootMat_polyTime' {p n m u v : γ → ℕ} {E : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hE : ComputableInPolyTime E enc encFMat)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun c => rootMat (p c) (n c) (m c) (E c) (u c) (v c)) enc encFMat := by
  unfold rootMat
  polytime

@[fun_prop]
theorem rhsVec_polyTime' {p n a m k r : γ → ℕ} {E μ : γ → FMat} {ψ : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hψ : ComputableInPolyTime ψ enc (encList encUnary))
    (hμ : ComputableInPolyTime μ enc encFMat) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => rhsVec (p c) (n c) (a c) (m c) (E c) (ψ c) (μ c) (k c) (r c))
      enc encFVec := by
  unfold rhsVec
  polytime

@[fun_prop]
theorem chkEq_polyTime' {p n a m : γ → ℕ} {E h μ : γ → FMat} {ψ : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hh : ComputableInPolyTime h enc encFMat)
    (hψ : ComputableInPolyTime ψ enc (encList encUnary)) (hμ : ComputableInPolyTime μ enc encFMat) :
    ComputableInPolyTime (fun c => chkEq (p c) (n c) (a c) (m c) (E c) (h c) (ψ c) (μ c))
      enc encBool := by
  unfold chkEq
  polytime

@[fun_prop]
theorem isPerm_polyTime' {a : γ → ℕ} {ψ : γ → List ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hψ : ComputableInPolyTime ψ enc (encList encUnary)) :
    ComputableInPolyTime (fun c => isPerm (a c) (ψ c)) enc encBool := by
  unfold isPerm
  polytime

@[fun_prop]
theorem allPairs_polyTime' {a : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun c => allPairs (a c)) enc (encList (encPair encUnary encUnary)) := by
  unfold allPairs
  polytime

@[fun_prop]
theorem pMem_polyTime' {P : γ → List (ℕ × ℕ)} {ij : γ → ℕ × ℕ}
    (hP : ComputableInPolyTime P enc (encList (encPair encUnary encUnary)))
    (hij : ComputableInPolyTime ij enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun c => pMem (P c) (ij c)) enc encBool := by
  unfold pMem
  have h3 := (ComputableInPolyTime.fst _ _).comp hij
  have h4 := (ComputableInPolyTime.snd _ _).comp hij
  simp only [Function.comp_def] at h3 h4
  polytime

@[fun_prop]
theorem pImg_polyTime' {σs τs : γ → List (List ℕ)} {q : γ → ℕ} {xy ij : γ → ℕ × ℕ}
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hτ : ComputableInPolyTime τs enc (encList (encList encUnary)))
    (hq : ComputableInPolyTime q enc encUnary)
    (hxy : ComputableInPolyTime xy enc (encPair encUnary encUnary))
    (hij : ComputableInPolyTime ij enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun c => pImg (σs c) (τs c) (q c) (xy c) (ij c)) enc encBool := by
  unfold pImg
  have h1 := (ComputableInPolyTime.fst _ _).comp hxy
  have h2 := (ComputableInPolyTime.snd _ _).comp hxy
  have h3 := (ComputableInPolyTime.fst _ _).comp hij
  have h4 := (ComputableInPolyTime.snd _ _).comp hij
  simp only [Function.comp_def] at h1 h2 h3 h4
  have h5 : ComputableInPolyTime (fun c => (σs c).getD (q c) []) enc (encList encUnary) := by
    polytime
  have h6 : ComputableInPolyTime (fun c => (τs c).getD (q c) []) enc (encList encUnary) := by
    polytime
  have h7 : ComputableInPolyTime (fun c => ((σs c).getD (q c) []).getD (xy c).1 0) enc encUnary := by
    polytime
  have h8 : ComputableInPolyTime (fun c => ((τs c).getD (q c) []).getD (xy c).2 0) enc encUnary := by
    polytime
  polytime

@[fun_prop]
theorem pHit_polyTime' {σs τs : γ → List (List ℕ)} {P : γ → List (ℕ × ℕ)} {ij : γ → ℕ × ℕ}
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hτ : ComputableInPolyTime τs enc (encList (encList encUnary)))
    (hP : ComputableInPolyTime P enc (encList (encPair encUnary encUnary)))
    (hij : ComputableInPolyTime ij enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun c => pHit (σs c) (τs c) (P c) (ij c)) enc encBool := by
  unfold pHit
  polytime

end Compositional

/-- The parameters `(a, σs, τs)` of the pair orbit. -/
abbrev encPO : ℕ × List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair encUnary (encPair (encList (encList encUnary)) (encList (encList encUnary)))

theorem pairStep_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) =>
      pairStep x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPO (encList (encPair encUnary encUnary))) (encList (encPair encUnary encUnary)) := by
  unfold pairStep
  polytime

theorem pairOrb_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ) × List (List ℕ)) × ℕ => pairOrb x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPO encUnary) (encList (encPair encUnary encUnary)) := by
  unfold pairOrb
  have hall : ComputableInPolyTime (fun x : (ℕ × List (List ℕ) × List (List ℕ)) × ℕ =>
      allPairs x.1.1) (encPair encPO encUnary) (encList (encPair encUnary encUnary)) := by
    polytime
  refine (ComputableInPolyTime.foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × List (List ℕ) × List (List ℕ)) × ℕ => x.1)
    (list := fun x => List.range (x.1.1 * x.1.1))
    (init := fun x => (allPairs x.1.1).filter fun ij => ij.1 == 0 && ij.2 == x.2)
    (step := fun q P _ => pairStep q.1 q.2.1 q.2.2 P)
    (by polytime) (by polytime) (by polytime)
    (pairStep_polyTime.comp (g := fun q : ((ℕ × List (List ℕ) × List (List ℕ)) ×
      List (ℕ × ℕ)) × ℕ => q.1) (ComputableInPolyTime.fst _ _))
    (fun x _ P => P.Sublist (allPairs x.1.1))
    (fun x => List.filter_sublist) (fun x _ _ _ _ _ => List.filter_sublist)
    (size := fun x => (encList (encPair encUnary encUnary) (allPairs x.1.1)).length)
    hall.polyBounded_length ?_).1
  intro x _ P _ hP
  exact Alg.length_encList_sublist _ hP

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem pairOrb_polyTime' {a k : γ → ℕ} {σs τs : γ → List (List ℕ)}
    (ha : ComputableInPolyTime a enc encUnary)
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hτ : ComputableInPolyTime τs enc (encList (encList encUnary)))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun c => pairOrb (a c) (σs c) (τs c) (k c)) enc
      (encList (encPair encUnary encUnary)) :=
  pairOrb_polyTime.comp (g := fun c => ((a c, σs c, τs c), k c)) ((ha.prod (hσ.prod hτ)).prod hk)

@[fun_prop]
theorem psiOf_polyTime' {a : γ → ℕ} {P : γ → List (ℕ × ℕ)}
    (ha : ComputableInPolyTime a enc encUnary)
    (hP : ComputableInPolyTime P enc (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun c => psiOf (a c) (P c)) enc (encList encUnary) := by
  unfold psiOf
  polytime

@[fun_prop]
theorem muOf_polyTime' {p n a m : γ → ℕ} {E h : γ → FMat} {ψ : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hh : ComputableInPolyTime h enc encFMat)
    (hψ : ComputableInPolyTime ψ enc (encList encUnary)) :
    ComputableInPolyTime (fun c => muOf (p c) (n c) (a c) (m c) (E c) (h c) (ψ c)) enc encFMat := by
  unfold muOf
  polytime

@[fun_prop]
theorem tryPi_polyTime' {p n a m k : γ → ℕ} {E h : γ → FMat} {σs τs : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hh : ComputableInPolyTime h enc encFMat)
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hτ : ComputableInPolyTime τs enc (encList (encList encUnary)))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun c => tryPi (p c) (n c) (a c) (m c) (E c) (h c) (σs c) (τs c) (k c))
      enc (encPair encBool (encPair (encList encUnary) encFMat)) := by
  unfold tryPi
  polytime

@[fun_prop]
theorem tauOf_polyTime' {p n : γ → ℕ} {O : γ → List FVec} {st : γ → List (List FVec)}
    {gS : γ → List FMat} {h : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime O enc (encList encFVec))
    (hst : ComputableInPolyTime st enc (encList (encList encFVec)))
    (hg : ComputableInPolyTime gS enc (encList encFMat)) (hh : ComputableInPolyTime h enc encFMat) :
    ComputableInPolyTime (fun c => tauOf (p c) (n c) (O c) (st c) (gS c) (h c)) enc
      (encList (encList encUnary)) := by
  unfold tauOf
  polytime

@[fun_prop]
theorem piMu_polyTime' {p n a m : γ → ℕ} {E h : γ → FMat} {σs τs : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hh : ComputableInPolyTime h enc encFMat)
    (hσ : ComputableInPolyTime σs enc (encList (encList encUnary)))
    (hτ : ComputableInPolyTime τs enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun c => piMu (p c) (n c) (a c) (m c) (E c) (h c) (σs c) (τs c))
      enc (encPair encBool (encPair (encList encUnary) encFMat)) := by
  unfold piMu
  polytime

end Compositional

end GroupIso.W4AltDom
