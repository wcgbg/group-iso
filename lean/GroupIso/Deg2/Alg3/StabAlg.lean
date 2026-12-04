import GroupIso.Deg2.Alg3.StabDefs

/-!
# The set stabilizer of step R3(b): the algorithm and its polynomial time

`rewrite:step-evaluate` (step R3(b) of `rewrite:common-algorithm`). The algorithm `stabAlg` reads a
call state `f` and returns `(i, A, gA, reps)`:

* `i = selPos r f`: a position with maximal `b_i = |I_i|`;
* `A`: the first `⌊b_i/2⌋` labels of `I_i` (`lblOf r f`);
* `gA`: a succinct generating set of the stabilizer `H_A`, the generators of the setwise
  transporter of `A` onto itself (`group:small-subset`, as the black box `ssT` on tuples);
* `reps`: for each bit mask `M < 2^{b_i}` with `⌊b_i/2⌋` bits (`masksOf`), the witness of the
  setwise transporter of `A` onto the subset `M`, when it is nonempty.

The permutations of `I_i` induced by the generators of `H` are `lamOf r f`. The masks run below
`capOf f = 2 · budget + 2`, which is at least `2^{b_i}` on valid calls.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA Turing.MultiTapeTM
open GroupIso.GroupIsoSec.SmallSubsetAlg

/-! ### Field accesses -/

/-- The number of factor modules. -/
def nOf (f : CallSt) : ℕ := f.1.dims.length

/-- The module indices of the factors of each summand. -/
def idxsOf (f : CallSt) : List (List ℕ) := f.1.shape.map (List.map Factor.idx)

/-- The numbers of blocks of the factor modules. -/
def blensOf (f : CallSt) : List ℕ := f.2.2.1.map List.length

/-- The dimensions of the factor modules. -/
def dimsOf (f : CallSt) : List ℕ := f.1.dims

/-- The matrices of the generators. -/
def repsOf (f : CallSt) : List (List FMat) := f.1.reps

/-- The budget. -/
def budOf (f : CallSt) : ℕ := f.1.budget

/-! ### The algorithm -/

/-- The label lists `I_0, …, I_{r-1}`. -/
def lblsOf (r : ℕ) (f : CallSt) : List (List (ℕ × ℕ)) :=
  (List.range r).map fun j => lblL (nOf f) f.2.1 (blensOf f) (idxsOf f) f.2.2.2.2.1 j

/-- The chosen position `i`, with maximal `b_i`. -/
def selPos (r : ℕ) (f : CallSt) : ℕ := argmaxL ((lblsOf r f).map List.length)

/-- The labels `I_i` of the chosen position. -/
def lblOf (r : ℕ) (f : CallSt) : List (ℕ × ℕ) := (lblsOf r f).getD (selPos r f) []

/-- The permutations of `I_i` induced by the generators of `H`, as lists of label indices. -/
def lamOf (r : ℕ) (f : CallSt) : List (List ℕ) :=
  (repsOf f).map fun Ms => genPerm (cpOf f) (nOf f) (dimsOf f) Ms f.2.2.1
    ((lblOf r f).map Prod.fst) ((lblOf r f).map Prod.snd)

/-- The bound on the bit masks. -/
def capOf (f : CallSt) : ℕ := 2 * budOf f + 2

/-- The setwise transporter instance from the first `⌊b_i/2⌋` labels to the label indices `B`. -/
def ssIn (r : ℕ) (f : CallSt) (B : List ℕ) : Tup :=
  (cmOf f, cgensOf f, (lblOf r f).length, lamOf r f, List.range ((lblOf r f).length / 2), B,
    capOf f)

/-- The bit masks `M < 2^{b_i}` with `⌊b_i/2⌋` bits below `capOf f`. -/
def masksOf (r : ℕ) (f : CallSt) : List ℕ :=
  (List.range (capOf f)).filter fun M =>
    popc (lblOf r f).length M == (lblOf r f).length / 2 && popc M M == popc (lblOf r f).length M

/-- The generators of an answer (empty for `none`). -/
def gensOut (o : TransOut) : List (List ℕ) := (o.map Prod.snd).getD []

/-- The witness of an answer, as a list (empty for `none`). -/
def witOut (o : TransOut) : List (List ℕ) := (o.map fun w => [w.1]).getD []

/-- **The algorithm of `sel_stab`**, for the setwise transporter `ssT` and the succinct
generating sets `sg`. -/
def stabAlg (ssT : Tup → TransOut) (sg : ℕ × List (List ℕ) → List ℕ) (r : ℕ) (f : CallSt) :
    StabData :=
  (selPos r f, (lblOf r f).take ((lblOf r f).length / 2),
    compress sg (cmOf f) (gensOut (ssT (ssIn r f (List.range ((lblOf r f).length / 2))))),
    (masksOf r f).flatMap fun M => witOut (ssT (ssIn r f (bitsBelow (lblOf r f).length M))))

/-! ### Polynomial time -/

section PolyTime

theorem idxsOf_eq (f : CallSt) :
    idxsOf f = (QTMTInst.equivTuple f.1).2.2.2.2.2.1.map (List.map Prod.fst) := by
  simp [idxsOf, QTMTInst.equivTuple, Function.comp_def]

@[fun_prop]
theorem nOf_polyTime : ComputableInPolyTime nOf encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.1.length)
    encCallSt encUnary by polytime)

@[fun_prop]
theorem idxsOf_polyTime : ComputableInPolyTime idxsOf encCallSt (encList (encList encUnary)) := by
  have h := tupleC_polyTime
  have e : idxsOf = fun f => (QTMTInst.equivTuple f.1).2.2.2.2.2.1.map (List.map Prod.fst) :=
    funext idxsOf_eq
  rw [e]
  polytime

@[fun_prop]
theorem blensOf_polyTime : ComputableInPolyTime blensOf encCallSt (encList encUnary) := by
  unfold blensOf; polytime

@[fun_prop]
theorem dimsOf_polyTime : ComputableInPolyTime dimsOf encCallSt (encList encUnary) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.1)
    encCallSt _ by polytime)

@[fun_prop]
theorem repsOf_polyTime : ComputableInPolyTime repsOf encCallSt (encList (encList encFMat)) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.1)
    encCallSt _ by polytime)

@[fun_prop]
theorem budOf_polyTime : ComputableInPolyTime budOf encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.2.2) encCallSt _ by polytime)

theorem lblsOf_polyTime (r : ℕ) : ComputableInPolyTime (lblsOf r) encCallSt
    (encList (encList (encPair encUnary encUnary))) := by
  unfold lblsOf; polytime

theorem selPos_polyTime (r : ℕ) : ComputableInPolyTime (selPos r) encCallSt encUnary := by
  have := lblsOf_polyTime r
  unfold selPos; polytime

theorem lblOf_polyTime (r : ℕ) : ComputableInPolyTime (lblOf r) encCallSt
    (encList (encPair encUnary encUnary)) := by
  have := lblsOf_polyTime r
  have := selPos_polyTime r
  unfold lblOf; polytime

theorem lamOf_polyTime (r : ℕ) : ComputableInPolyTime (lamOf r) encCallSt encPermLs := by
  have := lblOf_polyTime r
  unfold lamOf; polytime

theorem capOf_polyTime : ComputableInPolyTime capOf encCallSt encUnary := by
  unfold capOf; polytime

theorem ssIn_polyTime (r : ℕ) : ComputableInPolyTime (fun x : CallSt × List ℕ => ssIn r x.1 x.2)
    (encPair encCallSt (encList encUnary)) encTup := by
  have := lblOf_polyTime r
  have := lamOf_polyTime r
  have := capOf_polyTime
  unfold ssIn; polytime

theorem masksOf_polyTime (r : ℕ) : ComputableInPolyTime (masksOf r) encCallSt (encList encUnary) := by
  have := lblOf_polyTime r
  have := capOf_polyTime
  unfold masksOf; polytime

variable {ssT : Tup → TransOut} {sg : ℕ × List (List ℕ) → List ℕ}

theorem gensOut_polyTime : ComputableInPolyTime gensOut QTMTInst.encOut encPermLs := by
  unfold gensOut; polytime

theorem witOut_polyTime : ComputableInPolyTime witOut QTMTInst.encOut encPermLs := by
  unfold witOut; polytime

theorem stabGens_polyTime (hss : ComputableInPolyTime ssT encTup QTMTInst.encOut)
    (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) (r : ℕ) :
    ComputableInPolyTime (fun f : CallSt => compress sg (cmOf f)
      (gensOut (ssT (ssIn r f (List.range ((lblOf r f).length / 2))))))
      encCallSt encPermLs := by
  have hl := lblOf_polyTime r
  have h1 : ComputableInPolyTime (fun f : CallSt => (f, List.range ((lblOf r f).length / 2)))
      encCallSt (encPair encCallSt (encList encUnary)) := by clear hss hsg; polytime
  have h2 : ComputableInPolyTime (fun f : CallSt => ssT (ssIn r f (List.range ((lblOf r f).length / 2))))
      encCallSt QTMTInst.encOut := hss.comp ((ssIn_polyTime r).comp h1)
  exact (compress_polyTime hsg).comp (g := fun f => (cmOf f, _))
    (cmOf_polyTime.prod (gensOut_polyTime.comp h2))

theorem stabReps_polyTime (hss : ComputableInPolyTime ssT encTup QTMTInst.encOut) (r : ℕ) :
    ComputableInPolyTime (fun f : CallSt => (masksOf r f).flatMap fun M =>
      witOut (ssT (ssIn r f (bitsBelow (lblOf r f).length M)))) encCallSt encPermLs := by
  have hl := lblOf_polyTime r
  have hm := masksOf_polyTime r
  have h1 : ComputableInPolyTime (fun x : CallSt × ℕ => (x.1, bitsBelow (lblOf r x.1).length x.2))
      (encPair encCallSt encUnary) (encPair encCallSt (encList encUnary)) := by clear hss; polytime
  have h2 : ComputableInPolyTime (fun x : CallSt × ℕ =>
      witOut (ssT (ssIn r x.1 (bitsBelow (lblOf r x.1).length x.2))))
      (encPair encCallSt encUnary) encPermLs :=
    witOut_polyTime.comp (hss.comp ((ssIn_polyTime r).comp h1))
  exact ComputableInPolyTime.flatMapWithInput hm h2

theorem stabAlg_polyTime (hss : ComputableInPolyTime ssT encTup QTMTInst.encOut)
    (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) (r : ℕ) :
    ComputableInPolyTime (stabAlg ssT sg r) encCallSt encStab := by
  have h1 := stabGens_polyTime hss hsg r
  have h2 := stabReps_polyTime hss r
  have h3 := selPos_polyTime r
  have h4 := lblOf_polyTime r
  clear hss hsg
  unfold stabAlg
  polytime

end PolyTime

end GroupIso.Deg2.Alg3.Stab
