import GroupIso.Classical.Alg.Shifts
import GroupIso.Classical.Alg.DetPolyTime
import GroupIso.MTC.Alg.DigitsPolyTime

/-!
# Simultaneous scalar ambiguities: polynomial time

`shiftAlg` (`Shifts.lean`) runs in time polynomial in the encoded instance (`ShiftInst.enc`, all
numbers in unary, with the unary budget `≥ |K|`). Each step is a composition of certified
routines (one kernel computation over `F_q` per surviving prefix and field element). The state
of the outer loop is bounded on every input by the cuts in `shiftStep` and `isectL`: at most
`n²` entries, each a prefix of at most `s` field elements and at most `n²` matrices of size
`n × n`, all entries in normal form (`ShiftSize`). The fold rule is `foldlWith_spec`.
-/

namespace GroupIso.Classical.Alg

open Turing.MultiTapeTM GroupIso.FqLA GroupIso.MTC.Alg ComputableInPolyTime

attribute [local fun_prop] GroupIso.FqLA.kernel_polyTime'

/-! ### The routines -/

theorem unitMatL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × ℕ => unitMatL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary encUnary))) encFMat := by
  unfold unitMatL
  polytime

theorem shiftCore_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FMat × FMat × FElt =>
      shiftCore ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encFMat (encPair encFMat
      (encPair encFMat encFElt))))) encFMat := by
  unfold shiftCore
  polytime

theorem colsToMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FMat => colsToMat x.1 x.2)
    (encPair encUnary (encList encFMat)) encFMat := by
  unfold colsToMat
  polytime

theorem combL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat × FVec => combL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair (encList encFMat) encFVec))) encFMat := by
  unfold combL
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem unitMatL_polyTime' {n a b : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => unitMatL ⟨p x, poly x⟩ (n x) (a x) (b x)) encIn encFMat :=
  unitMatL_polyTime.comp (g := fun x => ((p x, poly x), n x, a x, b x))
    ((hp.prod hpoly).prod (hn.prod (ha.prod hb)))

@[fun_prop]
theorem shiftCore_polyTime' {n : α → ℕ} {XA BX X : α → FMat} {c : α → FElt}
    (hn : ComputableInPolyTime n encIn encUnary) (hXA : ComputableInPolyTime XA encIn encFMat)
    (hBX : ComputableInPolyTime BX encIn encFMat) (hX : ComputableInPolyTime X encIn encFMat)
    (hc : ComputableInPolyTime c encIn encFElt) :
    ComputableInPolyTime (fun x => shiftCore ⟨p x, poly x⟩ (n x) (XA x) (BX x) (X x) (c x))
      encIn encFMat :=
  shiftCore_polyTime.comp (g := fun x => ((p x, poly x), n x, XA x, BX x, X x, c x))
    ((hp.prod hpoly).prod (hn.prod (hXA.prod (hBX.prod (hX.prod hc)))))

@[fun_prop]
theorem combL_polyTime' {n : α → ℕ} {V : α → List FMat} {y : α → FVec}
    (hn : ComputableInPolyTime n encIn encUnary) (hV : ComputableInPolyTime V encIn (encList encFMat))
    (hy : ComputableInPolyTime y encIn encFVec) :
    ComputableInPolyTime (fun x => combL ⟨p x, poly x⟩ (n x) (V x) (y x)) encIn encFMat :=
  combL_polyTime.comp (g := fun x => ((p x, poly x), n x, V x, y x))
    ((hp.prod hpoly).prod (hn.prod (hV.prod hy)))

end Compositional

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem colsToMat_polyTime' {n : α → ℕ} {Ls : α → List FMat}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hLs : ComputableInPolyTime Ls encIn (encList encFMat)) :
    ComputableInPolyTime (fun x => colsToMat (n x) (Ls x)) encIn encFMat :=
  colsToMat_polyTime.comp (g := fun x => (n x, Ls x)) (hn.prod hLs)

end Compositional

theorem shiftL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FMat × FElt × FMat =>
      shiftL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encFMat (encPair encFMat
      (encPair encFElt encFMat))))) encFMat := by
  unfold shiftL
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem shiftL_polyTime' {n : α → ℕ} {A B X : α → FMat} {c : α → FElt}
    (hn : ComputableInPolyTime n encIn encUnary) (hA : ComputableInPolyTime A encIn encFMat)
    (hB : ComputableInPolyTime B encIn encFMat) (hc : ComputableInPolyTime c encIn encFElt)
    (hX : ComputableInPolyTime X encIn encFMat) :
    ComputableInPolyTime (fun x => shiftL ⟨p x, poly x⟩ (n x) (A x) (B x) (c x) (X x))
      encIn encFMat :=
  shiftL_polyTime.comp (g := fun x => ((p x, poly x), n x, A x, B x, c x, X x))
    ((hp.prod hpoly).prod (hn.prod (hA.prod (hB.prod (hc.prod hX)))))

end Compositional

theorem isectL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FMat × FElt × List FMat =>
      isectL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encFMat (encPair encFMat
      (encPair encFElt (encList encFMat)))))) (encList encFMat) := by
  unfold isectL
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem isectL_polyTime' {n : α → ℕ} {A B : α → FMat} {c : α → FElt} {V : α → List FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hA : ComputableInPolyTime A encIn encFMat)
    (hB : ComputableInPolyTime B encIn encFMat) (hc : ComputableInPolyTime c encIn encFElt)
    (hV : ComputableInPolyTime V encIn (encList encFMat)) :
    ComputableInPolyTime (fun x => isectL ⟨p x, poly x⟩ (n x) (A x) (B x) (c x) (V x))
      encIn (encList encFMat) :=
  isectL_polyTime.comp (g := fun x => ((p x, poly x), n x, A x, B x, c x, V x))
    ((hp.prod hpoly).prod (hn.prod (hA.prod (hB.prod (hc.prod hV)))))

end Compositional

/-- The encoding of the state of the algorithm. -/
abbrev encShiftSt : List (FVec × List FMat) ↪ List Bool :=
  encList (encPair encFVec (encList encFMat))

/-- `shiftStep` with its parameters `(field, n, A, B, elems)` as one argument. -/
def shiftStepP (par : (ℕ × List ℕ) × ℕ × List FMat × List FMat × List FElt)
    (st : List (FVec × List FMat)) (j : ℕ) : List (FVec × List FMat) :=
  shiftStep ⟨par.1.1, par.1.2⟩ par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 st j

theorem shiftStepP_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × ℕ × List FMat × List FMat × List FElt) ×
      List (FVec × List FMat)) × ℕ => shiftStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encField (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFMat) (encList encFElt))))) encShiftSt) encUnary) encShiftSt := by
  unfold shiftStepP shiftStep extendL
  polytime

theorem fieldElems_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ => fieldElems ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encUnary) (encList encFElt) := by
  unfold fieldElems FieldPres.deg
  polytime

theorem shiftInit_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ => shiftInit ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encUnary) encShiftSt := by
  unfold shiftInit stdBasisL
  polytime

/-! ### The size of the state -/

theorem dotE_eq_rd (F : FieldPres) (r : ℕ) (x y : FVec) : ∃ e, dotE F r x y = rd F e := by
  rw [dotE]
  induction (List.range r) using List.reverseRecOn with
  | nil => exact ⟨_, rfl⟩
  | append_singleton l c _ => rw [List.foldl_append]; exact ⟨_, rfl⟩

/-- The structural shape of a state: at most `n²` entries, prefixes of length at most `k`, at most
`n²` matrices of size at most `n × n` per entry, all field elements in normal form. -/
def ShiftSize (F : FieldPres) (n k : ℕ) (st : List (FVec × List FMat)) : Prop :=
  st.length ≤ n * n ∧ ∀ e ∈ st, e.1.length ≤ k ∧ (∀ c ∈ e.1, ∃ c', c = rd F c') ∧
    e.2.length ≤ n * n ∧ ∀ X ∈ e.2, X.length ≤ n ∧ ∀ r ∈ X, r.length ≤ n ∧ ∀ y ∈ r, ∃ y', y = rd F y'

/-- The encoded size bound of a state of shape `ShiftSize F n k`. -/
abbrev shiftBound (F : FieldPres) (n k : ℕ) : ℕ :=
  n * n * (2 * (2 * (k * (2 * eltBound F + 1)) + 1 +
    n * n * (2 * (n * (2 * (n * (2 * eltBound F + 1)) + 1)) + 1)) + 1)

theorem length_encShiftSt_le (F : FieldPres) {n k : ℕ} {st : List (FVec × List FMat)}
    (h : ShiftSize F n k st) : (encShiftSt st).length ≤ shiftBound F n k := by
  obtain ⟨hlen, he⟩ := h
  have helt : ∀ e ∈ st, (encPair encFVec (encList encFMat) e).length ≤
      2 * (k * (2 * eltBound F + 1)) + 1 +
        n * n * (2 * (n * (2 * (n * (2 * eltBound F + 1)) + 1)) + 1) := by
    intro e he'
    obtain ⟨h1, h2, h3, h4⟩ := he e he'
    rw [length_encPair]
    have hpre : (encFVec e.1).length ≤ k * (2 * eltBound F + 1) := by
      refine (length_encList_le encFElt e.1 (b := eltBound F) fun c hc => ?_).trans
        (Nat.mul_le_mul_right _ h1)
      obtain ⟨c', rfl⟩ := h2 c hc
      exact length_encFElt_rd F c'
    have hbas : (encList encFMat e.2).length ≤
        n * n * (2 * (n * (2 * (n * (2 * eltBound F + 1)) + 1)) + 1) := by
      refine (length_encList_le encFMat e.2 (b := n * (2 * (n * (2 * eltBound F + 1)) + 1))
        fun X hX => ?_).trans (Nat.mul_le_mul_right _ h3)
      exact length_encFMat_le' F n X (h4 X hX).1 fun r hr => (h4 X hX).2 r hr
    omega
  exact (length_encList_le _ st helt).trans (Nat.mul_le_mul_right _ hlen)

theorem shiftSize_mono {F : FieldPres} {n k k' : ℕ} {st : List (FVec × List FMat)}
    (h : ShiftSize F n k st) (hk : k ≤ k') : ShiftSize F n k' st :=
  ⟨h.1, fun e he => ⟨(h.2 e he).1.trans hk, (h.2 e he).2⟩⟩

theorem shiftSize_init (F : FieldPres) (n : ℕ) : ShiftSize F n 0 (shiftInit F n) := by
  refine ⟨?_, fun e he => ?_⟩
  · unfold shiftInit
    rw [List.filter_cons, List.filter_nil]
    split
    · simp only [List.length_singleton]
      by_contra h
      have : n * n = 0 := by omega
      simp_all [stdBasisL]
    · simp
  · rw [shiftInit, List.mem_filter, List.mem_singleton] at he
    obtain ⟨rfl, -⟩ := he
    refine ⟨le_rfl, by simp, by simp [stdBasisL], fun X hX => ?_⟩
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hX
    refine ⟨by simp [unitMatL], fun r hr => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun y hy => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨_, rfl⟩

theorem shiftSize_step (F : FieldPres) {n k : ℕ} {A B : List FMat} {budget : ℕ}
    {st : List (FVec × List FMat)} (h : ShiftSize F n k st) (j : ℕ) :
    ShiftSize F n (k + 1) (shiftStep F n A B (fieldElems F budget) st j) := by
  refine ⟨List.length_take_le _ _, fun e' he' => ?_⟩
  obtain ⟨e, he, he''⟩ := List.mem_flatMap.1 (List.mem_of_mem_take he')
  obtain ⟨c, hc, rfl, -⟩ := mem_extendL.1 he''
  obtain ⟨h1, h2, -, -⟩ := h.2 e he
  refine ⟨by simp; omega, fun c' hc' => ?_, List.length_take_le _ _, fun X hX => ?_⟩
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact h2 c' hc'
    · rw [List.mem_singleton.1 hc']
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, rfl⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hX)
    refine ⟨by simp [combL], fun r hr => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun z hz => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    exact dotE_eq_rd F _ _ _

/-! ### The algorithm -/

/-- `2 E + 1`. -/
def bndA (E : ℕ) : ℕ := 2 * E + 1
/-- The size bound of an `n × n` matrix in normal form. -/
def bndM (n E : ℕ) : ℕ := n * (2 * (n * bndA E) + 1)
/-- The size bound of an entry of the state. -/
def bndE (n k E : ℕ) : ℕ := 2 * (k * bndA E) + 1 + n * n * (2 * bndM n E + 1)

theorem bndA_polyTime : ComputableInPolyTime bndA encUnary encUnary := by
  unfold bndA; polytime

@[fun_prop]
theorem bndA_polyTime' {α : Type} {encIn : α ↪ List Bool} {E : α → ℕ}
    (hE : ComputableInPolyTime E encIn encUnary) :
    ComputableInPolyTime (fun x => bndA (E x)) encIn encUnary :=
  bndA_polyTime.comp hE

theorem bndM_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ => bndM z.1 z.2)
    (encPair encUnary encUnary) encUnary := by
  unfold bndM
  polytime

@[fun_prop]
theorem bndM_polyTime' {α : Type} {encIn : α ↪ List Bool} {n E : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hE : ComputableInPolyTime E encIn encUnary) :
    ComputableInPolyTime (fun x => bndM (n x) (E x)) encIn encUnary :=
  bndM_polyTime.comp (g := fun x => (n x, E x)) (hn.prod hE)

theorem bndE_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ => bndE z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold bndE
  polytime

theorem shiftBound_eq (F : FieldPres) (n k : ℕ) :
    shiftBound F n k = n * n * (2 * bndE n k (eltBound F) + 1) := rfl

theorem shiftBound_polyTime : ComputableInPolyTime
    (fun t : ShiftInst.Tuple => shiftBound ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1.length)
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat) encUnary))))
    encUnary := by
  simp only [shiftBound_eq]
  have hE : ComputableInPolyTime (fun t : ShiftInst.Tuple =>
      bndE t.2.1 t.2.2.1.length (eltBound ⟨t.1.1, t.1.2⟩))
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat) encUnary))))
      encUnary :=
    bndE_polyTime.comp (g := fun t : ShiftInst.Tuple =>
      (t.2.1, t.2.2.1.length, eltBound ⟨t.1.1, t.1.2⟩)) (by unfold eltBound; polytime)
  polytime

theorem shiftFold_polyTime : ComputableInPolyTime
    (fun t : ShiftInst.Tuple => (List.range t.2.2.1.length).foldl
      (shiftStepP ((t.1.1, t.1.2), t.2.1, t.2.2.1, t.2.2.2.1,
        fieldElems ⟨t.1.1, t.1.2⟩ t.2.2.2.2))
      (shiftInit ⟨t.1.1, t.1.2⟩ t.2.1))
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat) encUnary))))
    encShiftSt := by
  let enc := encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat) encUnary)))
  have hpar : ComputableInPolyTime (fun t : ShiftInst.Tuple =>
      ((t.1.1, t.1.2), t.2.1, t.2.2.1, t.2.2.2.1, fieldElems ⟨t.1.1, t.1.2⟩ t.2.2.2.2)) enc
      (encPair encField (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFMat) (encList encFElt))))) := by
    have h := fieldElems_polyTime.comp (g := fun t : ShiftInst.Tuple => ((t.1.1, t.1.2), t.2.2.2.2))
      (encIn := enc) (by polytime)
    polytime
  have hlist : ComputableInPolyTime (fun t : ShiftInst.Tuple => List.range t.2.2.1.length) enc
      (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun t : ShiftInst.Tuple => shiftInit ⟨t.1.1, t.1.2⟩ t.2.1)
      enc encShiftSt :=
    shiftInit_polyTime.comp (g := fun t : ShiftInst.Tuple => ((t.1.1, t.1.2), t.2.1))
      (by polytime)
  have hsize : PolyBounded (fun t : ShiftInst.Tuple => (enc t).length)
      (fun t => shiftBound ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1.length) :=
    shiftBound_polyTime.polyBounded
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encShiftSt)
    hpar hlist hinit shiftStepP_polyTime
    (fun t consumed st => ShiftSize ⟨t.1.1, t.1.2⟩ t.2.1 consumed.length st)
    (fun t => shiftSize_init _ _) (fun t consumed st j _ h => ?_) hsize
    (fun t consumed st hpre h => ?_)).1
  · rw [List.length_append, List.length_singleton]
    exact shiftSize_step _ h j
  · have hk : consumed.length ≤ t.2.2.1.length := by
      simpa using hpre.length_le
    exact (length_encShiftSt_le _ (shiftSize_mono h hk))

/-- **`shiftAlg` runs in polynomial time.** -/
theorem shiftAlg_polyTime : ComputableInPolyTime shiftAlg ShiftInst.enc ShiftInst.encOut := by
  have ht : ComputableInPolyTime ShiftInst.equivTuple ShiftInst.enc
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat) encUnary)))) :=
    ComputableInPolyTime.of_eq fun _ => by rw [ShiftInst.enc, encOfEquiv_apply]
  have hfst : ComputableInPolyTime (fun st : List (FVec × List FMat) => st.map Prod.fst)
      encShiftSt (encList encFVec) := by
    polytime
  exact (hfst.comp shiftFold_polyTime).comp ht

end GroupIso.Classical.Alg
