import GroupIso.Deg2.R4b.W5Split
import GroupIso.Deg2.R4b.KerPolyTime

/-!
# Step L2: the splitting of the factor modules in polynomial time

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`). Not a numbered environment.

Computable forms of the source map and of the expanded tensor module of
`Deg2/R4b/W5Split.lean`, on the flat data `(dims, kinds, labels of the pieces, dimensions of the
labels)` and on summands in tuple form, built from maps, ranges and `dimSum` only, with their
polynomial-time certificates. The sizes of summands are computed for at most two factors
(`cdT`), so that the numbers stay polynomial on every input.

* `offsL`, `pieceL`: `offs` and `pieceOf` (`offsL_eq`, `pieceL_eq`);
* `szF`, `pcT`, `expCT`, `expST`: the pieces and the expanded tensor module (`expST_eq`);
* `srcCT`, `srcSF`: the source map (`srcCT_eq`, `srcSF_eq`, for summands with at most two
  factors).
-/

namespace GroupIso.W5R4

open GroupIso.Deg2.R4b Turing.MultiTapeTM ComputableInPolyTime

/-! ### Blocks -/

/-- `offs` by a map and `dimSum`. -/
def offsL (l : List ℕ) (t : ℕ) : ℕ := dimSum ((List.range t).map fun i => l.getD i 0)

/-- `pieceOf` by a map and `dimSum`: the number of blocks ending at or before `x`. -/
def pieceL (l : List ℕ) (x : ℕ) : ℕ :=
  dimSum ((List.range l.length).map fun t => if offsL l (t + 1) ≤ x then 1 else 0)

theorem take_succ_sum (l : List ℕ) (t : ℕ) :
    (l.take (t + 1)).sum = (l.take t).sum + l.getD t 0 := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    cases t with
    | zero => simp
    | succ t => simp only [List.take_succ_cons, List.sum_cons, ih, List.getD_cons_succ]; ring

theorem offsL_eq (l : List ℕ) (t : ℕ) : offsL l t = offs l t := by
  unfold offsL offs
  rw [dimSum_eq]
  induction t with
  | zero => simp
  | succ t ih => rw [List.range_succ, List.map_append, List.sum_append, ih, take_succ_sum]; simp

theorem pieceL_eq (l : List ℕ) (x : ℕ) : pieceL l x = pieceOf l x := by
  unfold pieceL
  rw [dimSum_eq]
  simp only [offsL_eq]
  induction l generalizing x with
  | nil => simp [pieceOf]
  | cons s l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have e : ∀ t, offs (s :: l) (t + 1 + 1) = s + offs l (t + 1) := fun t => offs_cons_succ s l _
    have e1 : offs (s :: l) (0 + 1) = s := by simp [offs]
    simp only [Function.comp_def, Nat.succ_eq_add_one, e, e1]
    unfold pieceOf
    by_cases h : x < s
    · rw [ite_eq_left h, ite_eq_right (by omega), Nat.zero_add]
      have : ∀ t ∈ List.range l.length, (if s + offs l (t + 1) ≤ x then 1 else 0) = 0 :=
        fun t _ => ite_eq_right (by omega)
      rw [List.map_congr_left this]
      simp
    · rw [ite_eq_right h, ite_eq_left (by omega), ← ih (x - s)]
      have : ∀ t ∈ List.range l.length, (if s + offs l (t + 1) ≤ x then 1 else 0) =
          if offs l (t + 1) ≤ x - s then 1 else 0 := fun t _ => by
        by_cases h2 : offs l (t + 1) ≤ x - s
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
      rw [List.map_congr_left this]
      omega

/-! ### Pieces, summands and the source map on flat data -/

/-- The flat data: the dimensions and kinds of the factor modules, the labels of the pieces of each
module, and the dimensions of the labels. -/
abbrev Par : Type := List ℕ × List ℕ × List (List ℕ) × List ℕ

/-- A factor as a triple `(idx, dual, twist)`. -/
abbrev Tri : Type := ℕ × Bool × ℕ

/-- The triple of a factor. -/
def toTri (f : Factor) : Tri := (f.idx, f.dual, f.twist)

/-- The dimensions of the listed labels. -/
def mapLd (ld l : List ℕ) : List ℕ := l.map fun a => ld.getD a 0

/-- The sizes of the pieces of the module `i`. -/
def szF (par : Par) (i : ℕ) : List ℕ :=
  if 0 < par.2.1.getD i 0 then List.replicate (par.1.getD i 0) 1
  else mapLd par.2.2.2 (par.2.2.1.getD i [])

/-- The label of the piece `t` of the module `i`. -/
def labAt (bl : List (List ℕ)) (i t : ℕ) : ℕ := (bl.getD i []).getD t 0

/-- The summand of the piece `t` of the factor `f`. -/
def pcT (par : Par) (f : Tri) (t : ℕ) : List Tri :=
  if 0 < par.2.1.getD f.1 0 then [] else [(labAt par.2.2.1 f.1 t, f.2.1, 0)]

/-- The expansion of a summand with one factor. -/
def exp1 (par : Par) (f : Tri) : List (List Tri) :=
  (List.range (szF par f.1).length).map (pcT par f)

/-- The summands of the expansion of `f ⊗ g` for the piece `t` of `f`. -/
def exp2r (par : Par) (f g : Tri) (t : ℕ) : List (List Tri) :=
  (List.range (szF par g.1).length).map fun s => pcT par f t ++ pcT par g s

/-- The expansion of a summand with two factors. -/
def exp2 (par : Par) (f g : Tri) : List (List Tri) :=
  (List.range (szF par f.1).length).flatMap (exp2r par f g)

/-- The expansion of a summand (with at most two factors; others are dropped). -/
def expCT (par : Par) (c : List Tri) : List (List Tri) :=
  if c.length ≤ 0 then [[]]
  else if c.length ≤ 1 then exp1 par (c.getD 0 (0, false, 0))
  else if c.length ≤ 2 then exp2 par (c.getD 0 (0, false, 0)) (c.getD 1 (0, false, 0))
  else []

/-- The expanded tensor module. -/
def expST (par : Par) (sh : List (List Tri)) : List (List Tri) := sh.flatMap (expCT par)

/-- The module of the factor `j` of a summand. -/
def facIdx (c : List Tri) (j : ℕ) : ℕ := (c.getD j (0, false, 0)).1

/-- The dimension of the factor `j` of a summand. -/
def dimAt (dims : List ℕ) (c : List Tri) (j : ℕ) : ℕ := dims.getD (facIdx c j) 0

/-- The dimension of a summand with at most two factors (`0` otherwise). -/
def cdT (dims : List ℕ) (c : List Tri) : ℕ :=
  if c.length ≤ 0 then 1
  else if c.length ≤ 1 then dimAt dims c 0
  else if c.length ≤ 2 then dimAt dims c 0 * dimAt dims c 1
  else 0

/-- The dimensions of the summands. -/
def cdL (dims : List ℕ) (sh : List (List Tri)) : List ℕ := sh.map (cdT dims)

/-- The arguments `(sizes of the pieces of U, sizes of the pieces of W, dim W, k)` of `src2`. -/
abbrev S2 : Type := (List ℕ × List ℕ) × ℕ × ℕ

/-- `src2`, step 1: the piece `t` of `U`. -/
def s2t (q : S2) : ℕ := pieceL q.1.1 (q.2.2 / q.2.1)

/-- `src2`, step 2: the coordinate inside the block of `t`. -/
def s2k1 (q : S2) : ℕ := q.2.2 - offsL q.1.1 (s2t q) * q.2.1

/-- `src2`, step 3: the size of the piece `t`. -/
def s2st (q : S2) : ℕ := q.1.1.getD (s2t q) 0

/-- `src2`, step 4: the piece `s` of `W`. -/
def s2s (q : S2) : ℕ := pieceL q.1.2 (s2k1 q / s2st q)

/-- `src2`, step 5: the size of the piece `s`. -/
def s2r (q : S2) : ℕ := q.1.2.getD (s2s q) 0

/-- `src2`, step 6: the coordinate inside the summand of `(t, s)`. -/
def s2k2 (q : S2) : ℕ := s2k1 q - s2st q * offsL q.1.2 (s2s q)

/-- The source of the coordinate `k` of the expansion of a summand `U ⊗ W` with pieces of sizes
`szf`, `szg` and `dim W = b`, as in `srcC`. -/
def src2 (q : S2) : ℕ :=
  (offsL q.1.1 (s2t q) + s2k2 q / s2r q) * q.2.1 + offsL q.1.2 (s2s q) + s2k2 q % s2r q

/-- The source map of a summand with two factors (the identity otherwise), as `srcC`. -/
def srcCT (par : Par) (c : List Tri) (k : ℕ) : ℕ :=
  if 1 < c.length then
    (if c.length ≤ 2 then
      src2 ((szF par (facIdx c 0), szF par (facIdx c 1)), dimAt par.1 c 1, k)
    else k)
  else k

/-- The source map of the expanded tensor module, as `srcS`. -/
def srcSF (par : Par) (sh : List (List Tri)) (k : ℕ) : ℕ :=
  offsL (cdL par.1 sh) (pieceL (cdL par.1 sh) k) +
    srcCT par (sh.getD (pieceL (cdL par.1 sh) k) []) (k - offsL (cdL par.1 sh) (pieceL (cdL par.1 sh) k))

end GroupIso.W5R4
