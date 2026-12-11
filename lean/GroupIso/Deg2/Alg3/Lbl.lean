import GroupIso.Deg2.Alg3.Compress
import GroupIso.Deg2.Alg2.Labels

/-!
# Selected coordinates of a call: the plan of a label projection

`transport:selected-coordinates-splitting-parameter` (the index sets `I_j`, the coordinate blocks `Z_A` and the projection `pr_A`)
and `rewrite:step-evaluate` (step R3(c) of `rewrite:common-algorithm`: in a child, the selection in the divided
position `i` is restricted to a set `S ⊆ I_i`, the coordinate blocks on the other side are
deleted, and a side excluding `⊥_i` also excludes every summand with an active factor or no factor
in position `i`).

All functions here are computable and read the call through its list data `LblData`: the shape in
tuple form, the positions, the dimensions, the kinds and the blocks.

* `keepC`: the summand is kept: it has positive dimension, and its label set in position `i`
  meets `S`.
* `mods`: the factor modules of the child: an old module `μ` in full (`(μ, false)`), when it occurs
  in a kept summand outside position `i` or as an active factor, and the selected part of `μ`
  (`(μ, true)`), when it occurs in position `i` of a kept summand as an auxiliary factor.
* `selCo key`: the coordinates of the old module selected by the new module `key`.
* `newShape`, `newDims`, `newReps`, `newBook`: the tensor structure and bookkeeping of the child.
* `srcF k`: the old coordinate of the new coordinate `k` (`srcS` of `Deg2/Alg3/Compress.lean`),
  computed by walks with capped products, as in `FpTensor.lean`.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- The list data of a call used by the label computations: the shape in tuple form, the
positions, the dimensions, the kinds and the blocks. -/
abbrev LblData : Type :=
  List (List (ℕ × Bool × ℕ)) × List (List ℕ) × List ℕ × List ℕ × List (List ℕ)

/-- The list data of a call. -/
def lblData (f : CallSt) : LblData :=
  (FpA.shapeT f.1.shape, f.2.2.2.2.1, f.1.dims, f.2.1, f.2.2.1)

section Plan

variable (x : LblData) (i : ℕ) (S : List (ℕ × ℕ))

/-- Membership of a label in a list of labels. -/
def memL (S : List (ℕ × ℕ)) (l : ℕ × ℕ) : Bool := S.any fun y => y.1 == l.1 && y.2 == l.2

/-- The factor `t` of the summand `c`, in tuple form. -/
def facT (c t : ℕ) : ℕ × Bool × ℕ := (x.1.getD c []).getD t (0, false, 0)

/-- The number of factors of the summand `c`. -/
def lenT (c : ℕ) : ℕ := (x.1.getD c []).length

/-- The position of the factor `t` of the summand `c`. -/
def posT (c t : ℕ) : ℕ := (x.2.1.getD c []).getD t 0

/-- The dimension of the module `μ`. -/
def dimT (μ : ℕ) : ℕ := x.2.2.1.getD μ 0

/-- The kind of the module `μ`. -/
def kindT (μ : ℕ) : ℕ := x.2.2.2.1.getD μ 0

/-- The blocks of the module `μ`. -/
def blocksT (μ : ℕ) : List ℕ := x.2.2.2.2.getD μ []

/-- The number of modules. -/
def nmodT : ℕ := x.2.2.1.length

/-- The factor `t` of the summand `c` is an auxiliary factor in position `i`, restricted in the
child. -/
def isRestr (c t : ℕ) : Bool := posT x c t == i && kindT x (facT x c t).1 == 1

/-- The auxiliary module in position `i` of the summand `c`, if any. -/
def auxAt (c : ℕ) : Option ℕ :=
  ((List.range (lenT x c)).find? fun t => isRestr x i c t).map fun t => (facT x c t).1

/-- The blocks `α` of the module `μ` with `(μ, α) ∈ S`. -/
def selBl (μ : ℕ) : List ℕ := (List.range (blocksT x μ).length).filter fun α => memL S (μ, α)

/-- **The summand `c` is kept**: it has positive dimension, and its label set in position `i`
meets `S` (a selected block of its auxiliary factor in position `i`, or `⊥_i`). -/
def keepC (c : ℕ) : Bool :=
  (x.1.getD c []).all (fun y => decide (0 < dimT x y.1)) &&
    (auxAt x i c).elim (memL S (nmodT x, 0)) fun μ => !(selBl x S μ).isEmpty

/-- The kept summands. -/
def keptL : List ℕ := (List.range x.1.length).filter (keepC x i S)

/-- The module `μ` occurs in a kept summand, restricted (`r = true`) or in full. -/
def usedK (μ : ℕ) (r : Bool) : Bool :=
  (keptL x i S).any fun c => (List.range (lenT x c)).any fun t =>
    (facT x c t).1 == μ && isRestr x i c t == r

/-- **The modules of the child**, as keys `(μ, r)`: the old module `μ` in full (`r = false`) or
restricted to its selected blocks (`r = true`). -/
def mods : List (ℕ × Bool) :=
  (List.range (nmodT x)).flatMap fun μ =>
    (if usedK x i S μ false then [(μ, false)] else []) ++
      (if usedK x i S μ true then [(μ, true)] else [])

/-- The index of a key in `mods`. -/
def newIdx (key : ℕ × Bool) : ℕ :=
  ((List.range (mods x i S).length).filter fun j =>
    (mods x i S).getD j (0, false) == key).headD 0

/-- The first coordinate of the block `α` of the module `μ` (the sum of the earlier blocks). -/
def blkStart (μ α : ℕ) : ℕ := (((blocksT x μ).take α).flatMap fun s => List.replicate s 0).length

/-- The old coordinates selected by the key `(μ, r)`: the coordinates of the selected blocks, or
all coordinates. -/
def selCo (key : ℕ × Bool) : List ℕ :=
  if key.2 then (selBl x S key.1).flatMap fun α =>
      (List.range ((blocksT x key.1).getD α 0)).map (· + blkStart x key.1 α)
  else List.range (dimT x key.1)

/-- The dimensions of the modules of the child. -/
def newDims : List ℕ := (mods x i S).map fun key => (selCo x S key).length

/-- The blocks of the modules of the child. -/
def newBlocks : List (List ℕ) := (mods x i S).map fun key =>
  if key.2 then (selBl x S key.1).map fun α => (blocksT x key.1).getD α 0 else blocksT x key.1

/-- The shape of the child, in tuple form: the kept summands with the factors relabelled. -/
def newShapeT : List (List (ℕ × Bool × ℕ)) :=
  (keptL x i S).map fun c => (List.range (lenT x c)).map fun t =>
    (newIdx x i S ((facT x c t).1, isRestr x i c t), (facT x c t).2.1, (facT x c t).2.2)

/-- The positions of the child. -/
def newPos : List (List ℕ) := (keptL x i S).map fun c => x.2.1.getD c []

/-- The compression of a listed matrix to the listed coordinates. -/
def compressM (A : FMat) (sl : List ℕ) : FMat := sl.map fun a => sl.map fun b => (A.getD a []).getD b []

/-- The generator matrices of the child: compressions of the old ones. -/
def newReps (reps : List (List FMat)) : List (List FMat) :=
  reps.map fun row => (mods x i S).map fun key => compressM (row.getD key.1 []) (selCo x S key)

/-! #### Source coordinates -/

/-- The data of the factor `t` of the summand `c` for the source walk: the new dimension, the
selected coordinates and the old dimension. -/
def facD (c t : ℕ) : ℕ × List ℕ × ℕ :=
  let key := ((facT x c t).1, isRestr x i c t)
  ((selCo x S key).length, selCo x S key, dimT x (facT x c t).1)

/-- The source of the coordinate `k` of the kept summand `c`, in the old summand. -/
def srcCF (cap c k : ℕ) : ℕ :=
  (((List.range (lenT x c)).map (facD x i S c)).reverse.foldl (srcStep cap) (k, 0, 1)).2.1

/-- The new dimension of the summand `c`, capped. -/
def newDimC (cap c : ℕ) : ℕ :=
  ((List.range (lenT x c)).map (facD x i S c)).foldl (fun a y => min (a * y.1) cap) 1

/-- The old dimension of the summand `c`, capped. -/
def oldDimC (cap c : ℕ) : ℕ :=
  ((List.range (lenT x c)).map (facD x i S c)).foldl (fun a y => min (a * y.2.2) cap) 1

/-- One step of `srcF`: the old summand `c` occupies the old block from `st.1` and, if kept, the
new block from `st.2.1`. -/
def srcSStep (cap k : ℕ) (st : ℕ × ℕ × ℕ) (c : ℕ) : ℕ × ℕ × ℕ :=
  if keepC x i S c then
    (st.1 + oldDimC x i S cap c, st.2.1 + newDimC x i S cap c,
      if st.2.1 ≤ k ∧ k < st.2.1 + newDimC x i S cap c then
        st.1 + srcCF x i S cap c (k - st.2.1) else st.2.2)
  else (st.1 + oldDimC x i S cap c, st.2.1, st.2.2)

/-- **The old coordinate of the new coordinate `k`.** -/
def srcF (cap k : ℕ) : ℕ := ((List.range x.1.length).foldl (srcSStep x i S cap k) (0, 0, 0)).2.2

/-- The dimension of the child, capped. -/
def newDC (cap : ℕ) : ℕ := (keptL x i S).foldl (fun a c => min (a + newDimC x i S cap c) cap) 0

/-- **The source coordinates** of the child, with products capped at `cap`. -/
def srcList (cap : ℕ) : List ℕ := (List.range (newDC x i S cap)).map (srcF x i S cap)

end Plan

end GroupIso.Deg2.Alg3
