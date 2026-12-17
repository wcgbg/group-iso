import GroupIso.Deg2.R1.PT2
import GroupIso.Deg2.Alg3.LblPT

/-!
# Step R1: polynomial time of the grade data

The data of the single grade (`rewrite:step-flag`) — the summand containing a coordinate, the
digits of the coordinate, the modules of the grade, their dimensions and generator matrices, the
shape and the source coordinates — run in polynomial time. They are computed from the grade data
`(D, dims, lv, shape, θ)` (`gdOf`).
-/

namespace GroupIso.Deg2.R1.PT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.ModAlg
  GroupIso.Deg2.Alg3.CPT Turing.MultiTapeTM ComputableInPolyTime

/-! ### The summand of the grade -/

abbrev encCP : ℕ × List ℕ × ℕ ↪ List Bool := encPair encUnary (encPair (encList encUnary) encUnary)

abbrev encS4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

/-- The step of the summand walk, on the parameters `(D, dims, θ)`. -/
def caQ (par : ℕ × List ℕ × ℕ) (st : ℕ × ℕ × ℕ × ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  compAtStep par.1 par.2.1 par.2.2 st c

theorem caQ_pt : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × List (ℕ × Bool × ℕ) => caQ q.1.1 q.1.2 q.2)
    (encPair (encPair encCP encS4) (encList encFT)) encS4 := by
  unfold caQ compAtStep; polytime

/-- The summand walk. -/
def caW (q : (ℕ × List ℕ × ℕ) × List (List (ℕ × Bool × ℕ))) : ℕ × ℕ × ℕ × ℕ :=
  q.2.foldl (caQ q.1) (0, 0, 0, 0)

theorem caW_pt : ComputableInPolyTime caW (encPair encCP (encList (encList encFT))) encS4 := by
  let E := encPair encCP (encList (encList encFT))
  have hsize : PolyBounded (fun q : (ℕ × List ℕ × ℕ) × List (List (ℕ × Bool × ℕ)) => (E q).length)
      (fun q => 32 * ((q.2.length + 2) * (q.1.1 + 2)) + 16) := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ × ℕ) × List (List (ℕ × Bool × ℕ)) =>
        32 * ((q.2.length + 2) * (q.1.1 + 2)) + 16) E encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_spec (encA := encList encFT) (encL := encList (encList encFT))
    (encB := encS4) (encP := encCP) (step := caQ)
    (par := fun q : (ℕ × List ℕ × ℕ) × List (List (ℕ × Bool × ℕ)) => q.1)
    (list := fun q => q.2) (init := fun _ => ((0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ))
    (fst _ _) (snd _ _) (by polytime) caQ_pt
    (fun q consumed st => st.1 ≤ consumed.length ∧ st.2.1 ≤ consumed.length * (q.1.1 + 1) ∧
      st.2.2.1 ≤ st.1 ∧ st.2.2.2 ≤ st.2.1)
    (fun _ => by simp) ?_ hsize ?_
  · exact h.1
  · intro q consumed st c _ hst
    obtain ⟨h1, h2, h3, h4⟩ := hst
    have e1 := FpA.capDim_le q.1.1 q.1.2.1 c
    simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
    simp only [caQ, compAtStep]
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro q consumed st hpre hst
    obtain ⟨h1, h2, h3, h4⟩ := hst
    have hlen : consumed.length ≤ q.2.length := by
      have := hpre.length_le; simpa using this
    have hm : consumed.length * (q.1.1 + 1) ≤ (q.2.length + 2) * (q.1.1 + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hm2 : q.2.length ≤ (q.2.length + 2) * (q.1.1 + 2) := by nlinarith
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega

/-! ### The digits of the coordinate -/

/-- One step of the digits fold. -/
def digStep (dims : List ℕ) (st : ℕ × List ℕ) (f : ℕ × Bool × ℕ) : ℕ × List ℕ :=
  (st.1 / dims.getD f.1 0, st.1 % dims.getD f.1 0 :: st.2)

theorem digStep_pt : ComputableInPolyTime
    (fun q : (List ℕ × (ℕ × List ℕ)) × (ℕ × Bool × ℕ) => digStep q.1.1 q.1.2 q.2)
    (encPair (encPair (encList encUnary) (encPair encUnary (encList encUnary))) encFT)
    (encPair encUnary (encList encUnary)) := by
  unfold digStep; polytime

/-- The digits fold, on `(dims, summand, start)`. -/
def digW (q : List ℕ × List (ℕ × Bool × ℕ) × ℕ) : List ℕ :=
  (q.2.1.reverse.foldl (digStep q.1) (q.2.2, [])).2

theorem length_encList_unary_le (l : List ℕ) (s : ℕ) (h : ∀ a ∈ l, a ≤ s) :
    (encList encUnary l).length ≤ l.length * (2 * s + 1) := by
  rw [length_encList]
  have h' : ∀ y ∈ l.map fun a => 2 * (encUnary a).length + 1, y ≤ 2 * s + 1 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    simp only [encUnary_apply, List.length_replicate]
    have := h a ha; omega
  have := List.sum_le_length_nsmul _ _ h'
  simpa using this

theorem digW_pt : ComputableInPolyTime digW
    (encPair (encList encUnary) (encPair (encList encFT) encUnary)) (encList encUnary) := by
  let E := encPair (encList encUnary) (encPair (encList encFT) encUnary)
  have hsize : PolyBounded (fun q : List ℕ × List (ℕ × Bool × ℕ) × ℕ => (E q).length)
      (fun q => 8 * ((q.2.1.length + 2) * (q.2.2 + 2))) := by
    have h1 : ComputableInPolyTime (fun q : List ℕ × List (ℕ × Bool × ℕ) × ℕ =>
        8 * ((q.2.1.length + 2) * (q.2.2 + 2))) E encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_spec (encA := encFT) (encL := encList encFT)
    (encB := encPair encUnary (encList encUnary)) (encP := encList encUnary) (step := digStep)
    (par := fun q : List ℕ × List (ℕ × Bool × ℕ) × ℕ => q.1)
    (list := fun q => q.2.1.reverse) (init := fun q => (q.2.2, ([] : List ℕ)))
    (fst _ _) (by polytime) (by polytime) digStep_pt
    (fun q consumed st => st.1 ≤ q.2.2 ∧ (∀ a ∈ st.2, a ≤ q.2.2) ∧ st.2.length = consumed.length)
    (fun _ => by simp) ?_ hsize ?_
  · have hsnd : ComputableInPolyTime (fun st : ℕ × List ℕ => st.2)
        (encPair encUnary (encList encUnary)) (encList encUnary) := by polytime
    exact hsnd.comp h.1
  · intro q consumed st c _ hst
    obtain ⟨h1, h2, h3⟩ := hst
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.div_le_self _ _).trans h1
    · intro a ha
      simp only [digStep, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (Nat.mod_le _ _).trans h1
      · exact h2 a ha
    · simp [digStep, h3]
  · intro q consumed st hpre hst
    obtain ⟨h1, h2, h3⟩ := hst
    have hlen : consumed.length ≤ q.2.1.length := by
      have := hpre.length_le; simpa using this
    have hl := length_encList_unary_le st.2 q.2.2 h2
    have hm : st.2.length * (2 * q.2.2 + 1) ≤ 2 * ((q.2.1.length + 2) * (q.2.2 + 2)) := by
      rw [h3]; nlinarith
    have hm2 : q.2.2 ≤ (q.2.1.length + 2) * (q.2.2 + 2) := by nlinarith
    have hm3 : 4 ≤ (q.2.1.length + 2) * (q.2.2 + 2) := by nlinarith
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega

/-! ### The grade data -/

/-- The grade data `(D, dims, lv, shape, θ)`. -/
abbrev GD := ℕ × List ℕ × List (List ℕ) × List (List (ℕ × Bool × ℕ)) × ℕ

abbrev encGD : GD ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encPair (encList (encList encFT)) encUnary)))

/-- The grade data of a call. -/
def gdOf (g : CallSt) (lv : List (List ℕ)) (θ : ℕ) : GD :=
  (g.1.x.length, g.1.dims, lv, FpA.shapeT g.1.shape, θ)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The summand containing `θ` and its offset. -/
def compAtX (x : GD) : ℕ × ℕ := (caW ((x.1, x.2.1, x.2.2.2.2), x.2.2.2.1)).2.2

theorem compAtX_pt : ComputableInPolyTime compAtX encGD (encPair encUnary encUnary) := by
  have h := caW_pt
  unfold compAtX
  polytime

@[fun_prop]
theorem compAtX_pt' {x : γ → GD} (hx : ComputableInPolyTime x enc encGD) :
    ComputableInPolyTime (fun a => compAtX (x a)) enc (encPair encUnary encUnary) :=
  compAtX_pt.comp hx

/-- The summand of the grade. -/
def gCompX (x : GD) : List (ℕ × Bool × ℕ) := x.2.2.2.1.getD (compAtX x).1 []

theorem gCompX_pt : ComputableInPolyTime gCompX encGD (encList encFT) := by
  unfold gCompX; polytime

@[fun_prop]
theorem gCompX_pt' {x : γ → GD} (hx : ComputableInPolyTime x enc encGD) :
    ComputableInPolyTime (fun a => gCompX (x a)) enc (encList encFT) :=
  gCompX_pt.comp hx

/-- The digits of the coordinate. -/
def gDigitsX (x : GD) : List ℕ := digW (x.2.1, gCompX x, x.2.2.2.2 - (compAtX x).2)

theorem gDigitsX_pt : ComputableInPolyTime gDigitsX encGD (encList encUnary) := by
  have h := digW_pt
  unfold gDigitsX
  polytime

@[fun_prop]
theorem gDigitsX_pt' {x : γ → GD} (hx : ComputableInPolyTime x enc encGD) :
    ComputableInPolyTime (fun a => gDigitsX (x a)) enc (encList encUnary) :=
  gDigitsX_pt.comp hx

/-- The factor `t` of the grade. -/
def facAtX (x : GD) (t : ℕ) : ℕ × Bool × ℕ := (gCompX x).getD t (0, false, 0)

theorem facAtX_pt : ComputableInPolyTime (fun q : GD × ℕ => facAtX q.1 q.2) (encPair encGD encUnary)
    encFT := by
  unfold facAtX
  exact listGetDWithInput (gCompX_pt.comp (fst _ _)) (snd _ _) _

@[fun_prop]
theorem facAtX_pt' {x : γ → GD} {t : γ → ℕ} (hx : ComputableInPolyTime x enc encGD)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => facAtX (x a) (t a)) enc encFT :=
  facAtX_pt.comp (g := fun a => (x a, t a)) (hx.prod ht)

/-- The key of the factor `t`. -/
def gKeyX (x : GD) (t : ℕ) : ℕ × ℕ :=
  ((facAtX x t).1, bif (facAtX x t).2.1 then revL (x.2.1.getD (facAtX x t).1 0) ((gDigitsX x).getD t 0)
    else (gDigitsX x).getD t 0)

theorem gKeyX_pt : ComputableInPolyTime (fun q : GD × ℕ => gKeyX q.1 q.2) (encPair encGD encUnary)
    (encPair encUnary encUnary) := by
  unfold gKeyX; polytime

@[fun_prop]
theorem gKeyX_pt' {x : γ → GD} {t : γ → ℕ} (hx : ComputableInPolyTime x enc encGD)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => gKeyX (x a) (t a)) enc (encPair encUnary encUnary) :=
  gKeyX_pt.comp (g := fun a => (x a, t a)) (hx.prod ht)

/-- Equality of keys. -/
def keyEqN (a b : ℕ × ℕ) : Bool := a.1 == b.1 && a.2 == b.2

theorem keyEqN_pt : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => keyEqN q.1 q.2)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encBool := by
  unfold keyEqN; polytime

@[fun_prop]
theorem keyEqN_pt' {a b : γ → ℕ × ℕ} (ha : ComputableInPolyTime a enc (encPair encUnary encUnary))
    (hb : ComputableInPolyTime b enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun z => keyEqN (a z) (b z)) enc encBool :=
  keyEqN_pt.comp (g := fun z => (a z, b z)) (ha.prod hb)

theorem beq_eq_keyEqN (a b : ℕ × ℕ) : (a == b) = keyEqN a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  unfold keyEqN
  simp [Prod.ext_iff]

/-- The factor `t` has a new key. -/
def newKeyX (x : GD) (t : ℕ) : Bool := !((List.range t).any fun t' => keyEqN (gKeyX x t') (gKeyX x t))

theorem newKeyX_pt : ComputableInPolyTime (fun q : GD × ℕ => newKeyX q.1 q.2) (encPair encGD encUnary)
    encBool := by
  unfold newKeyX; polytime

/-- The modules of the grade. -/
def gModsX (x : GD) : List (ℕ × ℕ) :=
  ((List.range (gCompX x).length).filter fun t => newKeyX x t).map (gKeyX x)

theorem gModsX_pt : ComputableInPolyTime gModsX encGD (encList (encPair encUnary encUnary)) := by
  unfold gModsX
  have h1 : ComputableInPolyTime (fun x : GD => (List.range (gCompX x).length).filter fun t =>
      newKeyX x t) encGD (encList encUnary) :=
    filterWith (test := fun q : GD × ℕ => newKeyX q.1 q.2) newKeyX_pt ComputableInPolyTime.id'
      (by polytime)
  exact mapWith (f := fun q : GD × ℕ => gKeyX q.1 q.2) gKeyX_pt ComputableInPolyTime.id' h1

@[fun_prop]
theorem gModsX_pt' {x : γ → GD} (hx : ComputableInPolyTime x enc encGD) :
    ComputableInPolyTime (fun a => gModsX (x a)) enc (encList (encPair encUnary encUnary)) :=
  gModsX_pt.comp hx

/-- The index of a key among the modules of the grade. -/
def gIdxX (x : GD) (key : ℕ × ℕ) : ℕ :=
  ((List.range (gModsX x).length).filter fun j => keyEqN ((gModsX x).getD j (0, 0)) key).headD 0

theorem gIdxX_pt : ComputableInPolyTime (fun q : GD × (ℕ × ℕ) => gIdxX q.1 q.2)
    (encPair encGD (encPair encUnary encUnary)) encUnary := by
  unfold gIdxX; polytime

@[fun_prop]
theorem gIdxX_pt' {x : γ → GD} {key : γ → ℕ × ℕ} (hx : ComputableInPolyTime x enc encGD)
    (hk : ComputableInPolyTime key enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun a => gIdxX (x a) (key a)) enc encUnary :=
  gIdxX_pt.comp (g := fun a => (x a, key a)) (hx.prod hk)

/-- The coordinates of the module `μ` of level `ℓ`. -/
def selLvX (x : GD) (key : ℕ × ℕ) : List ℕ :=
  (List.range (x.2.1.getD key.1 0)).filter fun a => levAt x.2.2.1 key.1 a == key.2

theorem selLvX_pt : ComputableInPolyTime (fun q : GD × (ℕ × ℕ) => selLvX q.1 q.2)
    (encPair encGD (encPair encUnary encUnary)) (encList encUnary) := by
  unfold selLvX
  exact filterWith (test := fun q : (GD × (ℕ × ℕ)) × ℕ => levAt q.1.1.2.2.1 q.1.2.1 q.2 == q.1.2.2)
    (by polytime) ComputableInPolyTime.id' (by polytime)

@[fun_prop]
theorem selLvX_pt' {x : γ → GD} {key : γ → ℕ × ℕ} (hx : ComputableInPolyTime x enc encGD)
    (hk : ComputableInPolyTime key enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun a => selLvX (x a) (key a)) enc (encList encUnary) :=
  selLvX_pt.comp (g := fun a => (x a, key a)) (hx.prod hk)

/-- The dimensions of the modules of the grade. -/
def gDimsX (x : GD) : List ℕ := (gModsX x).map fun key => (selLvX x key).length

theorem gDimsX_pt : ComputableInPolyTime gDimsX encGD (encList encUnary) := by
  unfold gDimsX
  exact mapWith (f := fun q : GD × (ℕ × ℕ) => (selLvX q.1 q.2).length) (by polytime)
    ComputableInPolyTime.id' gModsX_pt

/-- The generator matrices of a row on the modules of the grade. -/
def gRowX (x : GD) (row : List FMat) : List FMat :=
  (gModsX x).map fun key => compressM (row.getD key.1 []) (selLvX x key)

theorem gRowX_pt : ComputableInPolyTime (fun q : GD × List FMat => gRowX q.1 q.2)
    (encPair encGD (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := by
  unfold gRowX
  exact mapWith (f := fun q : (GD × List FMat) × (ℕ × ℕ) =>
      compressM (q.1.2.getD q.2.1 []) (selLvX q.1.1 q.2)) (by polytime)
    ComputableInPolyTime.id' (gModsX_pt.comp (fst _ _))

/-- The generator matrices of the modules of the grade. -/
def gRepsX (x : GD) (reps : List (List FMat)) : List (List FMat) := reps.map (gRowX x)

theorem gRepsX_pt : ComputableInPolyTime (fun q : GD × List (List FMat) => gRepsX q.1 q.2)
    (encPair encGD (encList (encList QTMTInst.encFMat))) (encList (encList QTMTInst.encFMat)) := by
  unfold gRepsX
  exact mapWith (f := fun q : GD × List FMat => gRowX q.1 q.2) gRowX_pt (fst _ _) (snd _ _)

/-- The shape of the grade. -/
def gShapeTX (x : GD) : List (List (ℕ × Bool × ℕ)) :=
  [(List.range (gCompX x).length).map fun t =>
    (gIdxX x (gKeyX x t), (facAtX x t).2.1, (facAtX x t).2.2)]

theorem gShapeTX_pt : ComputableInPolyTime gShapeTX encGD (encList (encList encFT)) := by
  unfold gShapeTX
  have hf : ComputableInPolyTime (fun q : GD × ℕ => (gIdxX q.1 (gKeyX q.1 q.2), (facAtX q.1 q.2).2.1,
      (facAtX q.1 q.2).2.2)) (encPair encGD encUnary) (encPair encUnary (encPair encBool encUnary)) := by
    polytime
  have hl : ComputableInPolyTime (fun x : GD => List.range (gCompX x).length) encGD
      (encList encUnary) := by
    polytime
  have h : ComputableInPolyTime (fun x : GD => (List.range (gCompX x).length).map fun t =>
      (gIdxX x (gKeyX x t), (facAtX x t).2.1, (facAtX x t).2.2)) encGD
      (encList (encPair encUnary (encPair encBool encUnary))) :=
    mapWith (f := fun q : GD × ℕ => (gIdxX q.1 (gKeyX q.1 q.2), (facAtX q.1 q.2).2.1,
      (facAtX q.1 q.2).2.2)) hf ComputableInPolyTime.id' hl
  clear hf hl
  polytime

/-- The data of the factor `t` for the source fold. -/
def gFacDX (x : GD) (t : ℕ) : ℕ × List ℕ × ℕ :=
  ((selLvX x (gKeyX x t)).length, selLvX x (gKeyX x t), x.2.1.getD (facAtX x t).1 0)

/-- The factor data of the grade. -/
def facDsX (x : GD) : List (ℕ × List ℕ × ℕ) := (List.range (gCompX x).length).map (gFacDX x)

theorem facDsX_pt : ComputableInPolyTime facDsX encGD (encList LPT.encFD) := by
  unfold facDsX
  have hf : ComputableInPolyTime (fun q : GD × ℕ => gFacDX q.1 q.2) (encPair encGD encUnary)
      (encPair encUnary (encPair (encList encUnary) encUnary)) := by
    unfold gFacDX; polytime
  have hl : ComputableInPolyTime (fun x : GD => List.range (gCompX x).length) encGD
      (encList encUnary) := by
    polytime
  exact mapWith (f := fun q : GD × ℕ => gFacDX q.1 q.2) hf ComputableInPolyTime.id' hl

@[fun_prop]
theorem facDsX_pt' {x : γ → GD} (hx : ComputableInPolyTime x enc encGD) :
    ComputableInPolyTime (fun a => facDsX (x a)) enc (encList LPT.encFD) :=
  facDsX_pt.comp hx

/-- The dimension of the grade, capped. -/
def gDimCX (x : GD) (cap : ℕ) : ℕ := ((facDsX x).map fun y => y.1).foldl (LPT.capMulStep cap) 1

theorem gDimCX_pt : ComputableInPolyTime (fun q : GD × ℕ => gDimCX q.1 q.2) (encPair encGD encUnary)
    encUnary := by
  unfold gDimCX
  have h2 : ComputableInPolyTime (fun q : GD × ℕ => (q.2, (facDsX q.1).map fun y => y.1))
      (encPair encGD encUnary) (encPair encUnary (encList encUnary)) := by
    polytime
  exact LPT.capProd_pt.comp (g := fun q : GD × ℕ => (q.2, (facDsX q.1).map fun y => y.1)) h2

/-- The source of the coordinate `k` of the grade. -/
def gSrcK (q : (ℕ × ℕ × List (ℕ × List ℕ × ℕ)) × ℕ) : ℕ :=
  q.1.1 + (q.1.2.2.reverse.foldl (srcStep q.1.2.1) (q.2, 0, 1)).2.1

theorem gSrcK_pt : ComputableInPolyTime gSrcK
    (encPair (encPair encUnary (encPair encUnary (encList LPT.encFD))) encUnary) encUnary := by
  have h := LPT.srcFold_pt
  have h2 : ComputableInPolyTime (fun q : (ℕ × ℕ × List (ℕ × List ℕ × ℕ)) × ℕ =>
      q.1.2.2.reverse.foldl (srcStep q.1.2.1) (q.2, 0, 1))
      (encPair (encPair encUnary (encPair encUnary (encList LPT.encFD))) encUnary)
      (encPair encUnary (encPair encUnary encUnary)) :=
    h.comp (g := fun q : (ℕ × ℕ × List (ℕ × List ℕ × ℕ)) × ℕ => ((q.1.2.1, q.2), q.1.2.2))
      (by clear h; polytime)
  clear h
  unfold gSrcK
  polytime

/-- The source coordinates of the grade. -/
def gSrcX (x : GD) : List ℕ :=
  (List.range (gDimCX x (x.1 + 1))).map fun k => gSrcK (((compAtX x).2, x.1 + 1, facDsX x), k)

theorem gSrcX_pt : ComputableInPolyTime gSrcX encGD (encList encUnary) := by
  unfold gSrcX
  have h := gDimCX_pt
  exact mapWith gSrcK_pt (by polytime) (by polytime)

end Compositional

end GroupIso.Deg2.R1.PT
