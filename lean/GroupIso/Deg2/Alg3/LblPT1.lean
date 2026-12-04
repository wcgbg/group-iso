import GroupIso.Deg2.Alg3.LblCall
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# The label projection of a call: polynomial time of the plan

Polynomial-time certificates for the computable plan of a label projection
(`Deg2/Alg3/Lbl.lean`, `transport:selected-coordinates-splitting-parameter`, `rewrite:step-evaluate`). Each helper has a certificate on the
tuple of its arguments and a composed `@[fun_prop]` form. The capped folds `newDimC`, `oldDimC`,
`srcCF` and `newDC` use `foldlWith_of_bounded_growth` (every step stores numbers below the cap, or
quotients of numbers already stored); the walk `srcF` uses `foldlWith_spec` with the invariant
that after `n` summands every stored number is at most `(n + 1) · cap`.
-/

namespace GroupIso.Deg2.Alg3.LPT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Encodings -/

/-- Factors in tuple form. -/
abbrev encFacT : ℕ × Bool × ℕ ↪ List Bool := encPair encUnary (encPair encBool encUnary)

/-- The list data of a call. -/
abbrev encLD : LblData ↪ List Bool :=
  encPair (encList (encList encFacT)) (encPair (encList (encList encUnary))
    (encPair (encList encUnary) (encPair (encList encUnary) (encList (encList encUnary)))))

/-- Lists of labels. -/
abbrev encLbls : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)

/-- Keys of modules. -/
abbrev encKey : ℕ × Bool ↪ List Bool := encPair encUnary encBool

/-- Factor data of the source walk. -/
abbrev encFD : ℕ × List ℕ × ℕ ↪ List Bool := encPair encUnary (encPair (encList encUnary) encUnary)

/-- The parameters `(x, i, S)` of a label projection. -/
abbrev encPar : LblData × ℕ × List (ℕ × ℕ) ↪ List Bool := encPair encLD (encPair encUnary encLbls)

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Accessors -/

theorem memL_pt : ComputableInPolyTime (fun q : List (ℕ × ℕ) × (ℕ × ℕ) => memL q.1 q.2)
    (encPair encLbls (encPair encUnary encUnary)) encBool := by
  unfold memL; polytime

@[fun_prop]
theorem memL_pt' {S : γ → List (ℕ × ℕ)} {l : γ → ℕ × ℕ}
    (hS : ComputableInPolyTime S enc encLbls)
    (hl : ComputableInPolyTime l enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun a => memL (S a) (l a)) enc encBool :=
  memL_pt.comp (g := fun a => (S a, l a)) (hS.prod hl)

theorem facT_pt : ComputableInPolyTime (fun q : LblData × ℕ × ℕ => facT q.1 q.2.1 q.2.2)
    (encPair encLD (encPair encUnary encUnary)) encFacT := by
  unfold facT; fun_prop

@[fun_prop]
theorem facT_pt' {x : γ → LblData} {c t : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hc : ComputableInPolyTime c enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => facT (x a) (c a) (t a)) enc encFacT :=
  facT_pt.comp (g := fun a => (x a, c a, t a)) (hx.prod (hc.prod ht))

theorem lenT_pt : ComputableInPolyTime (fun q : LblData × ℕ => lenT q.1 q.2)
    (encPair encLD encUnary) encUnary := by
  unfold lenT; fun_prop

@[fun_prop]
theorem lenT_pt' {x : γ → LblData} {c : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => lenT (x a) (c a)) enc encUnary :=
  lenT_pt.comp (g := fun a => (x a, c a)) (hx.prod hc)

theorem posT_pt : ComputableInPolyTime (fun q : LblData × ℕ × ℕ => posT q.1 q.2.1 q.2.2)
    (encPair encLD (encPair encUnary encUnary)) encUnary := by
  unfold posT; fun_prop

@[fun_prop]
theorem posT_pt' {x : γ → LblData} {c t : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hc : ComputableInPolyTime c enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => posT (x a) (c a) (t a)) enc encUnary :=
  posT_pt.comp (g := fun a => (x a, c a, t a)) (hx.prod (hc.prod ht))

theorem dimT_pt : ComputableInPolyTime (fun q : LblData × ℕ => dimT q.1 q.2)
    (encPair encLD encUnary) encUnary := by
  unfold dimT; polytime

@[fun_prop]
theorem dimT_pt' {x : γ → LblData} {μ : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hμ : ComputableInPolyTime μ enc encUnary) :
    ComputableInPolyTime (fun a => dimT (x a) (μ a)) enc encUnary :=
  dimT_pt.comp (g := fun a => (x a, μ a)) (hx.prod hμ)

theorem kindT_pt : ComputableInPolyTime (fun q : LblData × ℕ => kindT q.1 q.2)
    (encPair encLD encUnary) encUnary := by
  unfold kindT; polytime

@[fun_prop]
theorem kindT_pt' {x : γ → LblData} {μ : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hμ : ComputableInPolyTime μ enc encUnary) :
    ComputableInPolyTime (fun a => kindT (x a) (μ a)) enc encUnary :=
  kindT_pt.comp (g := fun a => (x a, μ a)) (hx.prod hμ)

theorem blocksT_pt : ComputableInPolyTime (fun q : LblData × ℕ => blocksT q.1 q.2)
    (encPair encLD encUnary) (encList encUnary) := by
  unfold blocksT; polytime

@[fun_prop]
theorem blocksT_pt' {x : γ → LblData} {μ : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hμ : ComputableInPolyTime μ enc encUnary) :
    ComputableInPolyTime (fun a => blocksT (x a) (μ a)) enc (encList encUnary) :=
  blocksT_pt.comp (g := fun a => (x a, μ a)) (hx.prod hμ)

theorem nmodT_pt : ComputableInPolyTime nmodT encLD encUnary := by
  unfold nmodT; polytime

@[fun_prop]
theorem nmodT_pt' {x : γ → LblData} (hx : ComputableInPolyTime x enc encLD) :
    ComputableInPolyTime (fun a => nmodT (x a)) enc encUnary :=
  nmodT_pt.comp hx

/-! ### The plan -/

theorem isRestr_pt : ComputableInPolyTime
    (fun q : LblData × ℕ × ℕ × ℕ => isRestr q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encLD (encPair encUnary (encPair encUnary encUnary))) encBool := by
  unfold isRestr; polytime

@[fun_prop]
theorem isRestr_pt' {x : γ → LblData} {i c t : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => isRestr (x a) (i a) (c a) (t a)) enc encBool :=
  isRestr_pt.comp (g := fun a => (x a, i a, c a, t a)) (hx.prod (hi.prod (hc.prod ht)))

theorem auxAt_pt : ComputableInPolyTime (fun q : LblData × ℕ × ℕ => auxAt q.1 q.2.1 q.2.2)
    (encPair encLD (encPair encUnary encUnary)) (encOption encUnary) := by
  unfold auxAt; polytime

@[fun_prop]
theorem auxAt_pt' {x : γ → LblData} {i c : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => auxAt (x a) (i a) (c a)) enc (encOption encUnary) :=
  auxAt_pt.comp (g := fun a => (x a, i a, c a)) (hx.prod (hi.prod hc))

theorem selBl_pt : ComputableInPolyTime
    (fun q : LblData × List (ℕ × ℕ) × ℕ => selBl q.1 q.2.1 q.2.2)
    (encPair encLD (encPair encLbls encUnary)) (encList encUnary) := by
  unfold selBl; polytime

@[fun_prop]
theorem selBl_pt' {x : γ → LblData} {S : γ → List (ℕ × ℕ)} {μ : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hS : ComputableInPolyTime S enc encLbls)
    (hμ : ComputableInPolyTime μ enc encUnary) :
    ComputableInPolyTime (fun a => selBl (x a) (S a) (μ a)) enc (encList encUnary) :=
  selBl_pt.comp (g := fun a => (x a, S a, μ a)) (hx.prod (hS.prod hμ))

theorem all_eq_range {α : Type*} (l : List α) (d : α) (p : α → Bool) :
    l.all p = (List.range l.length).all fun t => p (l.getD t d) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h t ht
    rw [List.mem_range] at ht
    exact h _ (getD_mem_of_lt ht d)
  · intro h a ha
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
    have := h t (List.mem_range.2 ht)
    rwa [List.getD_eq_getElem _ _ ht] at this

theorem keepC_eq (x : LblData) (i : ℕ) (S : List (ℕ × ℕ)) (c : ℕ) :
    keepC x i S c = ((List.range (lenT x c)).all (fun t => decide (0 < dimT x (facT x c t).1)) &&
      (auxAt x i c).elim (memL S (nmodT x, 0)) fun μ => !(selBl x S μ).isEmpty) := by
  rw [keepC, all_eq_range _ (0, false, 0)]
  rfl

theorem keepC_pt : ComputableInPolyTime
    (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ => keepC q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair encPar encUnary) encBool := by
  simp only [keepC_eq]; polytime

@[fun_prop]
theorem keepC_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {c : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => keepC (x a) (i a) (S a) (c a)) enc encBool :=
  keepC_pt.comp (g := fun a => ((x a, i a, S a), c a)) ((hx.prod (hi.prod hS)).prod hc)

theorem keptL_pt : ComputableInPolyTime (fun q : LblData × ℕ × List (ℕ × ℕ) =>
    keptL q.1 q.2.1 q.2.2) encPar (encList encUnary) := by
  unfold keptL; polytime

@[fun_prop]
theorem keptL_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) :
    ComputableInPolyTime (fun a => keptL (x a) (i a) (S a)) enc (encList encUnary) :=
  keptL_pt.comp (g := fun a => (x a, i a, S a)) (hx.prod (hi.prod hS))

theorem usedK_pt : ComputableInPolyTime
    (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × Bool => usedK q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
    (encPair encPar encKey) encBool := by
  unfold usedK; polytime

@[fun_prop]
theorem usedK_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {μ : γ → ℕ}
    {r : γ → Bool} (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hμ : ComputableInPolyTime μ enc encUnary)
    (hr : ComputableInPolyTime r enc encBool) :
    ComputableInPolyTime (fun a => usedK (x a) (i a) (S a) (μ a) (r a)) enc encBool :=
  usedK_pt.comp (g := fun a => ((x a, i a, S a), μ a, r a)) ((hx.prod (hi.prod hS)).prod (hμ.prod hr))

theorem mods_pt : ComputableInPolyTime (fun q : LblData × ℕ × List (ℕ × ℕ) =>
    mods q.1 q.2.1 q.2.2) encPar (encList encKey) := by
  unfold mods; polytime

@[fun_prop]
theorem mods_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) :
    ComputableInPolyTime (fun a => mods (x a) (i a) (S a)) enc (encList encKey) :=
  mods_pt.comp (g := fun a => (x a, i a, S a)) (hx.prod (hi.prod hS))

/-- The entry `j` of a list of keys is `key`. -/
def keyEq (l : List (ℕ × Bool)) (j : ℕ) (key : ℕ × Bool) : Bool := l.getD j (0, false) == key

theorem keyEq_pt : ComputableInPolyTime (fun q : List (ℕ × Bool) × ℕ × (ℕ × Bool) =>
    keyEq q.1 q.2.1 q.2.2) (encPair (encList encKey) (encPair encUnary encKey)) encBool := by
  have h1 : ComputableInPolyTime (fun q : List (ℕ × Bool) × ℕ × (ℕ × Bool) =>
      q.1.getD q.2.1 (0, false)) (encPair (encList encKey) (encPair encUnary encKey)) encKey :=
    listGetDWithInput (fst _ _) ((fst _ _).comp (snd _ _)) (0, false)
  have h2 : ComputableInPolyTime (fun p : (ℕ × Bool) × (ℕ × Bool) =>
      (p.1.1 == p.2.1 && p.1.2 == p.2.2)) (encPair encKey encKey) encBool := by polytime
  exact h2.comp (g := fun q : List (ℕ × Bool) × ℕ × (ℕ × Bool) => (q.1.getD q.2.1 (0, false), q.2.2))
    (h1.prod ((snd _ _).comp (snd _ _)))

@[fun_prop]
theorem keyEq_pt' {l : γ → List (ℕ × Bool)} {j : γ → ℕ} {key : γ → ℕ × Bool}
    (hl : ComputableInPolyTime l enc (encList encKey)) (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime key enc encKey) :
    ComputableInPolyTime (fun a => keyEq (l a) (j a) (key a)) enc encBool :=
  keyEq_pt.comp (g := fun a => (l a, j a, key a)) (hl.prod (hj.prod hk))

theorem newIdx_eq (x : LblData) (i : ℕ) (S : List (ℕ × ℕ)) (key : ℕ × Bool) :
    newIdx x i S key = ((List.range (mods x i S).length).filter fun j =>
      keyEq (mods x i S) j key).headD 0 := rfl

theorem newIdx_pt : ComputableInPolyTime
    (fun q : (LblData × ℕ × List (ℕ × ℕ)) × (ℕ × Bool) => newIdx q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair encPar encKey) encUnary := by
  simp only [newIdx_eq]; polytime

@[fun_prop]
theorem newIdx_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {key : γ → ℕ × Bool}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hk : ComputableInPolyTime key enc encKey) :
    ComputableInPolyTime (fun a => newIdx (x a) (i a) (S a) (key a)) enc encUnary :=
  newIdx_pt.comp (g := fun a => ((x a, i a, S a), key a)) ((hx.prod (hi.prod hS)).prod hk)

theorem blkStart_pt : ComputableInPolyTime (fun q : LblData × ℕ × ℕ => blkStart q.1 q.2.1 q.2.2)
    (encPair encLD (encPair encUnary encUnary)) encUnary := by
  have h : ComputableInPolyTime (fun q : LblData × ℕ × ℕ =>
      ((blocksT q.1 q.2.1).take q.2.2).flatMap fun s => List.replicate s 0)
      (encPair encLD (encPair encUnary encUnary)) (encList encUnary) := by polytime
  exact (length_list encUnary).comp h

@[fun_prop]
theorem blkStart_pt' {x : γ → LblData} {μ α : γ → ℕ} (hx : ComputableInPolyTime x enc encLD)
    (hμ : ComputableInPolyTime μ enc encUnary) (hα : ComputableInPolyTime α enc encUnary) :
    ComputableInPolyTime (fun a => blkStart (x a) (μ a) (α a)) enc encUnary :=
  blkStart_pt.comp (g := fun a => (x a, μ a, α a)) (hx.prod (hμ.prod hα))

theorem selCo_pt : ComputableInPolyTime
    (fun q : LblData × List (ℕ × ℕ) × (ℕ × Bool) => selCo q.1 q.2.1 q.2.2)
    (encPair encLD (encPair encLbls encKey)) (encList encUnary) := by
  unfold selCo; polytime

@[fun_prop]
theorem selCo_pt' {x : γ → LblData} {S : γ → List (ℕ × ℕ)} {key : γ → ℕ × Bool}
    (hx : ComputableInPolyTime x enc encLD) (hS : ComputableInPolyTime S enc encLbls)
    (hk : ComputableInPolyTime key enc encKey) :
    ComputableInPolyTime (fun a => selCo (x a) (S a) (key a)) enc (encList encUnary) :=
  selCo_pt.comp (g := fun a => (x a, S a, key a)) (hx.prod (hS.prod hk))

theorem newDims_pt : ComputableInPolyTime (fun q : LblData × ℕ × List (ℕ × ℕ) =>
    newDims q.1 q.2.1 q.2.2) encPar (encList encUnary) := by
  unfold newDims; polytime

@[fun_prop]
theorem newDims_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) :
    ComputableInPolyTime (fun a => newDims (x a) (i a) (S a)) enc (encList encUnary) :=
  newDims_pt.comp (g := fun a => (x a, i a, S a)) (hx.prod (hi.prod hS))

theorem newBlocks_pt : ComputableInPolyTime (fun q : LblData × ℕ × List (ℕ × ℕ) =>
    newBlocks q.1 q.2.1 q.2.2) encPar (encList (encList encUnary)) := by
  unfold newBlocks; polytime

@[fun_prop]
theorem newBlocks_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) :
    ComputableInPolyTime (fun a => newBlocks (x a) (i a) (S a)) enc (encList (encList encUnary)) :=
  newBlocks_pt.comp (g := fun a => (x a, i a, S a)) (hx.prod (hi.prod hS))

theorem newShapeT_pt : ComputableInPolyTime (fun q : LblData × ℕ × List (ℕ × ℕ) =>
    newShapeT q.1 q.2.1 q.2.2) encPar (encList (encList encFacT)) := by
  unfold newShapeT; polytime

@[fun_prop]
theorem newShapeT_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) :
    ComputableInPolyTime (fun a => newShapeT (x a) (i a) (S a)) enc (encList (encList encFacT)) :=
  newShapeT_pt.comp (g := fun a => (x a, i a, S a)) (hx.prod (hi.prod hS))

theorem newPos_pt : ComputableInPolyTime (fun q : LblData × ℕ × List (ℕ × ℕ) =>
    newPos q.1 q.2.1 q.2.2) encPar (encList (encList encUnary)) := by
  unfold newPos; polytime

@[fun_prop]
theorem newPos_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) :
    ComputableInPolyTime (fun a => newPos (x a) (i a) (S a)) enc (encList (encList encUnary)) :=
  newPos_pt.comp (g := fun a => (x a, i a, S a)) (hx.prod (hi.prod hS))

theorem compressM_pt : ComputableInPolyTime (fun q : FMat × List ℕ => compressM q.1 q.2)
    (encPair QTMTInst.encFMat (encList encUnary)) QTMTInst.encFMat := by
  have e : (fun q : FMat × List ℕ => compressM q.1 q.2) =
      fun q => q.2.map fun a => q.2.map fun b => FpA.ent q.1 a b := rfl
  rw [e]; polytime

@[fun_prop]
theorem compressM_pt' {A : γ → FMat} {sl : γ → List ℕ}
    (hA : ComputableInPolyTime A enc QTMTInst.encFMat) (hsl : ComputableInPolyTime sl enc (encList encUnary)) :
    ComputableInPolyTime (fun a => compressM (A a) (sl a)) enc QTMTInst.encFMat :=
  compressM_pt.comp (g := fun a => (A a, sl a)) (hA.prod hsl)

theorem newReps_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × List (List FMat) =>
    newReps q.1.1 q.1.2.1 q.1.2.2 q.2) (encPair encPar (encList (encList QTMTInst.encFMat)))
    (encList (encList QTMTInst.encFMat)) := by
  unfold newReps; polytime

@[fun_prop]
theorem newReps_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {reps : γ → List (List FMat)}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls)
    (hr : ComputableInPolyTime reps enc (encList (encList QTMTInst.encFMat))) :
    ComputableInPolyTime (fun a => newReps (x a) (i a) (S a) (reps a)) enc
      (encList (encList QTMTInst.encFMat)) :=
  newReps_pt.comp (g := fun a => ((x a, i a, S a), reps a)) ((hx.prod (hi.prod hS)).prod hr)

theorem facD_pt : ComputableInPolyTime (fun q : (LblData × ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    facD q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) (encPair encPar (encPair encUnary encUnary)) encFD := by
  unfold facD; polytime

@[fun_prop]
theorem facD_pt' {x : γ → LblData} {i : γ → ℕ} {S : γ → List (ℕ × ℕ)} {c t : γ → ℕ}
    (hx : ComputableInPolyTime x enc encLD) (hi : ComputableInPolyTime i enc encUnary)
    (hS : ComputableInPolyTime S enc encLbls) (hc : ComputableInPolyTime c enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => facD (x a) (i a) (S a) (c a) (t a)) enc encFD :=
  facD_pt.comp (g := fun a => ((x a, i a, S a), c a, t a)) ((hx.prod (hi.prod hS)).prod (hc.prod ht))

end GroupIso.Deg2.Alg3.LPT
