import GroupIso.Deg2.Alg3.LblPT1

/-!
# The label projection of a call: polynomial time of the capped folds

Certificates for the folds of the plan of a label projection (`Deg2/Alg3/Lbl.lean`, `transport:selected-coordinates-splitting-parameter`): the capped products `newDimC`, `oldDimC`, the source fold `srcCF` and the capped sum
`newDC` store numbers below the cap, or quotients of numbers already stored
(`foldlWith_of_bounded_growth`); the walk `srcF` keeps every stored number below
`(n + 1) (cap + 1)` after `n` summands (`foldlWith_spec`).
-/

namespace GroupIso.Deg2.Alg3.LPT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 Turing.MultiTapeTM
open ComputableInPolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The parameters `((x, i, S), cap, c)` of the per-summand folds. -/
abbrev encPC : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ ↪ List Bool :=
  encPair encPar (encPair encUnary encUnary)

/-- The factor data of the summand `c`. -/
theorem facDs_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    (List.range (lenT q.1.1 q.2.2)).map (facD q.1.1 q.1.2.1 q.1.2.2 q.2.2)) encPC
    (encList encFD) := by
  polytime

/-- A capped product step. -/
def capMulStep (cap a : ℕ) (y : ℕ) : ℕ := min (a * y) cap

theorem capMulStep_pt : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => capMulStep q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold capMulStep; polytime

theorem capProd_pt : ComputableInPolyTime (fun q : ℕ × List ℕ => q.2.foldl (capMulStep q.1) 1)
    (encPair encUnary (encList encUnary)) encUnary := by
  have hgrowth : PolyBounded (fun q : ℕ × List ℕ => (encPair encUnary (encList encUnary) q).length)
      (fun q => q.1 + 1) := by
    have h1 : ComputableInPolyTime (fun q : ℕ × List ℕ => q.1 + 1)
        (encPair encUnary (encList encUnary)) encUnary := by polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encUnary) (par := fun q => q.1) (list := fun q => q.2) (init := fun _ => 1)
    (step := capMulStep) (by polytime) (by polytime) (by polytime) capMulStep_pt hgrowth
    fun q a y _ => by
      simp only [capMulStep, encUnary_apply, List.length_replicate]
      omega

theorem newDimC_eq (x : LblData) (i : ℕ) (S : List (ℕ × ℕ)) (cap c : ℕ) :
    newDimC x i S cap c =
      (((List.range (lenT x c)).map (facD x i S c)).map fun y => y.1).foldl (capMulStep cap) 1 := by
  unfold newDimC capMulStep; simp only [List.foldl_map]

theorem oldDimC_eq (x : LblData) (i : ℕ) (S : List (ℕ × ℕ)) (cap c : ℕ) :
    oldDimC x i S cap c =
      (((List.range (lenT x c)).map (facD x i S c)).map fun y => y.2.2).foldl (capMulStep cap) 1 := by
  unfold oldDimC capMulStep; simp only [List.foldl_map]

theorem newDimC_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    newDimC q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) encPC encUnary := by
  have h := facDs_pt
  simp only [newDimC_eq]
  exact capProd_pt.comp (g := fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    (q.2.1, ((List.range (lenT q.1.1 q.2.2)).map (facD q.1.1 q.1.2.1 q.1.2.2 q.2.2)).map
      fun y => y.1)) (show ComputableInPolyTime _ encPC _ by polytime)

theorem oldDimC_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    oldDimC q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) encPC encUnary := by
  have h := facDs_pt
  simp only [oldDimC_eq]
  exact capProd_pt.comp (g := fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    (q.2.1, ((List.range (lenT q.1.1 q.2.2)).map (facD q.1.1 q.1.2.1 q.1.2.2 q.2.2)).map
      fun y => y.2.2)) (show ComputableInPolyTime _ encPC _ by polytime)

@[fun_prop]
theorem newDimC_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {cap c : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hcap : ComputableInPolyTime cap enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => newDimC (x a) (i a) (S a) (cap a) (c a)) enc encUnary :=
  newDimC_pt.comp (g := fun a => ((x a, i a, S a), cap a, c a)) ((hx.prod (hi.prod hS)).prod (hcap.prod hc))

@[fun_prop]
theorem oldDimC_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {cap c : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hcap : ComputableInPolyTime cap enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => oldDimC (x a) (i a) (S a) (cap a) (c a)) enc encUnary :=
  oldDimC_pt.comp (g := fun a => ((x a, i a, S a), cap a, c a)) ((hx.prod (hi.prod hS)).prod (hcap.prod hc))

/-! ### The source fold -/

/-- The entry `k` of a list of numbers. -/
def selAt (sl : List ℕ) (k : ℕ) : ℕ := sl.getD k 0

@[fun_prop]
theorem selAt_pt' {sl : γ → List ℕ} {k : γ → ℕ} (hsl : ComputableInPolyTime sl enc (encList encUnary))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => selAt (sl a) (k a)) enc encUnary :=
  listGetDWithInput hsl hk 0

theorem srcStep_pt : ComputableInPolyTime
    (fun q : (ℕ × ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) => srcStep q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encFD)
    (encPair encUnary (encPair encUnary encUnary)) := by
  have e : (fun q : (ℕ × ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) => srcStep q.1.1 q.1.2 q.2) =
      fun q => (q.1.2.1 / q.2.1, min (q.1.2.2.1 + selAt q.2.2.1 (q.1.2.1 % q.2.1) * q.1.2.2.2) q.1.1,
        min (q.1.2.2.2 * q.2.2.2) q.1.1) := rfl
  rw [e]; polytime

/-- The source fold, on its list of factor data. -/
theorem srcFold_pt : ComputableInPolyTime
    (fun q : (ℕ × ℕ) × List (ℕ × List ℕ × ℕ) => (q.2.reverse.foldl (srcStep q.1.1) (q.1.2, 0, 1)))
    (encPair (encPair encUnary encUnary) (encList encFD))
    (encPair encUnary (encPair encUnary encUnary)) := by
  let E := encPair (encPair encUnary encUnary) (encList encFD)
  have hgrowth : PolyBounded (fun q : (ℕ × ℕ) × List (ℕ × List ℕ × ℕ) => (E q).length)
      (fun q => 3 * q.1.1 + 3) := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × List (ℕ × List ℕ × ℕ) => 3 * q.1.1 + 3) E
        encUnary := by polytime
    exact h1.polyBounded
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) => srcStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encFD)
      (encPair encUnary (encPair encUnary encUnary)) := srcStep_pt
  have hpar : ComputableInPolyTime (fun q : (ℕ × ℕ) × List (ℕ × List ℕ × ℕ) => q.1.1) E encUnary :=
    by polytime
  have hlist : ComputableInPolyTime (fun q : (ℕ × ℕ) × List (ℕ × List ℕ × ℕ) => q.2.reverse) E
      (encList encFD) := by polytime
  have hinit : ComputableInPolyTime (fun q : (ℕ × ℕ) × List (ℕ × List ℕ × ℕ) => (q.1.2, 0, 1)) E
      (encPair encUnary (encPair encUnary encUnary)) := by polytime
  have hg : ∀ (q : (ℕ × ℕ) × List (ℕ × List ℕ × ℕ)) (st : ℕ × ℕ × ℕ) (y : ℕ × List ℕ × ℕ),
      y ∈ q.2.reverse → (encPair encUnary (encPair encUnary encUnary) (srcStep q.1.1 st y)).length ≤
        (encPair encUnary (encPair encUnary encUnary) st).length + (3 * q.1.1 + 3) := by
    intro q st y _
    have h1 : st.1 / y.1 ≤ st.1 := Nat.div_le_self _ _
    have h2 := min_le_right (st.2.1 + y.2.1.getD (st.1 % y.1) 0 * st.2.2) q.1.1
    have h3 := min_le_right (st.2.2 * y.2.2) q.1.1
    rw [length_encPair, length_encPair, length_encPair, length_encPair]
    simp only [srcStep, encUnary_apply, List.length_replicate]
    omega
  exact foldlWith_of_bounded_growth (encA := encFD) (encL := encList encFD)
    (encB := encPair encUnary (encPair encUnary encUnary)) (encP := encUnary)
    hpar hlist hinit hstep hgrowth hg

theorem srcCF_pt : ComputableInPolyTime
    (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ × ℕ =>
      srcCF q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encPar (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  have h := facDs_pt
  have hf := srcFold_pt
  have hg : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ × ℕ =>
      ((q.2.1, q.2.2.2), (List.range (lenT q.1.1 q.2.2.1)).map (facD q.1.1 q.1.2.1 q.1.2.2 q.2.2.1)))
      (encPair encPar (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encPair encUnary encUnary) (encList encFD)) := by
    clear hf; polytime
  have h2 := hf.comp hg
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ × ℕ => st.2.1)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
  exact hsnd.comp h2

@[fun_prop]
theorem srcCF_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {cap c k : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hcap : ComputableInPolyTime cap enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => srcCF (x a) (i a) (S a) (cap a) (c a) (k a)) enc encUnary :=
  srcCF_pt.comp (g := fun a => ((x a, i a, S a), cap a, c a, k a))
    ((hx.prod (hi.prod hS)).prod (hcap.prod (hc.prod hk)))

/-! ### The walk over the summands -/

theorem capFold_le (cap : ℕ) (g : ℕ × List ℕ × ℕ → ℕ) (l : List (ℕ × List ℕ × ℕ)) :
    ∀ a, a ≤ cap + 1 → l.foldl (fun a y => min (a * g y) cap) a ≤ cap + 1 := by
  induction l with
  | nil => intro a h; exact h
  | cons y l ih =>
    intro a _
    exact ih _ (by dsimp only; have := min_le_right (a * g y) cap; omega)

theorem newDimC_le (x : LblData) (i : ℕ) (S : List (ℕ × ℕ)) (cap c : ℕ) :
    newDimC x i S cap c ≤ cap + 1 := capFold_le cap (fun y => y.1) _ 1 (by omega)

theorem oldDimC_le (x : LblData) (i : ℕ) (S : List (ℕ × ℕ)) (cap c : ℕ) :
    oldDimC x i S cap c ≤ cap + 1 := capFold_le cap (fun y => y.2.2) _ 1 (by omega)

theorem srcFold_le (cap : ℕ) : ∀ (l : List (ℕ × List ℕ × ℕ)) (st : ℕ × ℕ × ℕ), st.2.1 ≤ cap →
    (l.foldl (srcStep cap) st).2.1 ≤ cap := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons y l ih => intro st _; exact ih _ (min_le_right _ _)

theorem srcCF_le (x : LblData) (i : ℕ) (S : List (ℕ × ℕ)) (cap c k : ℕ) :
    srcCF x i S cap c k ≤ cap := srcFold_le cap _ _ (Nat.zero_le _)

/-- The parameters `((x, i, S), cap, k)` of the walk, and its step. -/
def walkQ (par : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ) (st : ℕ × ℕ × ℕ) (c : ℕ) : ℕ × ℕ × ℕ :=
  srcSStep par.1.1 par.1.2.1 par.1.2.2 par.2.1 par.2.2 st c

theorem walkQ_pt : ComputableInPolyTime
    (fun q : (((LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => walkQ q.1.1 q.1.2 q.2)
    (encPair (encPair encPC (encPair encUnary (encPair encUnary encUnary))) encUnary)
    (encPair encUnary (encPair encUnary encUnary)) := by
  unfold walkQ srcSStep; polytime

theorem srcF_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    srcF q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) encPC encUnary := by
  have hpar : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ => q) encPC encPC :=
    ComputableInPolyTime.id'
  have hlist : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
      List.range q.1.1.1.length) encPC (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun _ : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ => ((0, 0, 0) :
      ℕ × ℕ × ℕ)) encPC (encPair encUnary (encPair encUnary encUnary)) := by polytime
  have hsize : PolyBounded (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ => (encPC q).length)
      (fun q => 5 * ((q.1.1.1.length + 1) * (q.2.1 + 1)) + 2) := by
    have h1 : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
        5 * ((q.1.1.1.length + 1) * (q.2.1 + 1)) + 2) encPC encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encUnary (encPair encUnary encUnary)) (encP := encPC) (step := walkQ)
    hpar hlist hinit walkQ_pt
    (fun q consumed st => st.1 ≤ consumed.length * (q.2.1 + 1) ∧
      st.2.1 ≤ consumed.length * (q.2.1 + 1) ∧ st.2.2 ≤ consumed.length * (q.2.1 + 1))
    (fun _ => by simp) ?_ hsize ?_
  · have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ × ℕ => st.2.2)
        (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
    exact hsnd.comp h.1
  · intro q consumed st c _ hst
    obtain ⟨h1, h2, h3⟩ := hst
    have e1 := oldDimC_le q.1.1 q.1.2.1 q.1.2.2 q.2.1 c
    have e2 := newDimC_le q.1.1 q.1.2.1 q.1.2.2 q.2.1 c
    have e3 := srcCF_le q.1.1 q.1.2.1 q.1.2.2 q.2.1 c (q.2.2 - st.2.1)
    simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
    simp only [walkQ, srcSStep]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · intro q consumed st hpre hst
    obtain ⟨h1, h2, h3⟩ := hst
    have hlen : consumed.length ≤ q.1.1.1.length := by
      have := hpre.length_le; simpa using this
    have hm : consumed.length * (q.2.1 + 1) ≤ (q.1.1.1.length + 1) * (q.2.1 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]
    omega

@[fun_prop]
theorem srcF_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {cap k : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hcap : ComputableInPolyTime cap enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => srcF (x a) (i a) (S a) (cap a) (k a)) enc encUnary :=
  srcF_pt.comp (g := fun a => ((x a, i a, S a), cap a, k a)) ((hx.prod (hi.prod hS)).prod (hcap.prod hk))

/-- The step of the capped sum `newDC`. -/
def dcStep (par : (LblData × ℕ × List (ℕ × ℕ)) × ℕ) (a c : ℕ) : ℕ :=
  min (a + newDimC par.1.1 par.1.2.1 par.1.2.2 par.2 c) par.2

theorem newDC_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ =>
    newDC q.1.1 q.1.2.1 q.1.2.2 q.2) (encPair encPar encUnary) encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : (((LblData × ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => dcStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encPar encUnary) encUnary) encUnary) encUnary := by
    unfold dcStep; polytime
  have hgrowth : PolyBounded (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ =>
      (encPair encPar encUnary q).length) (fun q => q.2) := by
    have h1 : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ => q.2)
        (encPair encPar encUnary) encUnary := by polytime
    exact h1.polyBounded
  have hpar : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ => q)
      (encPair encPar encUnary) (encPair encPar encUnary) := ComputableInPolyTime.id'
  have hlist : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ =>
      keptL q.1.1 q.1.2.1 q.1.2.2) (encPair encPar encUnary) (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun _ : (LblData × ℕ × List (ℕ × ℕ)) × ℕ => (0 : ℕ))
      (encPair encPar encUnary) encUnary := by polytime
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encPair encPar encUnary) (step := dcStep) hpar hlist hinit hstep hgrowth
    fun q a c _ => by
      simp only [dcStep, encUnary_apply, List.length_replicate]
      have := min_le_right (a + newDimC q.1.1 q.1.2.1 q.1.2.2 q.2 c) q.2
      omega

@[fun_prop]
theorem newDC_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {cap : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hcap : ComputableInPolyTime cap enc encUnary) :
    ComputableInPolyTime (fun a => newDC (x a) (i a) (S a) (cap a)) enc encUnary :=
  newDC_pt.comp (g := fun a => ((x a, i a, S a), cap a)) ((hx.prod (hi.prod hS)).prod hcap)

theorem srcList_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ =>
    srcList q.1.1 q.1.2.1 q.1.2.2 q.2) (encPair encPar encUnary) (encList encUnary) := by
  unfold srcList; polytime

@[fun_prop]
theorem srcList_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {cap : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hcap : ComputableInPolyTime cap enc encUnary) :
    ComputableInPolyTime (fun a => srcList (x a) (i a) (S a) (cap a)) enc (encList encUnary) :=
  srcList_pt.comp (g := fun a => ((x a, i a, S a), cap a)) ((hx.prod (hi.prod hS)).prod hcap)

end GroupIso.Deg2.Alg3.LPT
