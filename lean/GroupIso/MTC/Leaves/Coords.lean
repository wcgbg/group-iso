import GroupIso.Algo.FqLinAlg.Spec

/-!
# Linear combinations and linear systems in coordinates

List-level helpers for the algorithms of `struct:corner-isomorphism` and
`lem:semisimple-quotient`, which compute in the coordinates of the quotient map of
`struct:algebra`:

* `dotN p cs xs`: `Σ_i cs[i] xs[i]` modulo `p`, a fold.
* `lcElt`, `lcMat`: `F_p`-linear combinations of field elements and matrices, over `F_p` or over a
  presented field `F_p[X]/(g)` (coefficientwise); `dec_lcElt`, `decMat_lcMat` and their `F_p`
  versions read them back.
* `idF`, `mulF`: the identity matrix and matrix products over `F_p`.
* `eqSolve`: solve a list of linear equations over `F_p`, each given by a row and a right-hand
  side (`FpLA.solve` on the stacked rows); `eqSolve_some`, `eqSolve_isSome`.
-/

namespace GroupIso.MTC.Leaves

open Matrix GroupIso.FqLA

/-! ### Sums modulo `p` -/

/-- `Σ_i cs[i] xs[i]` modulo `p` (modulo `max p 1`, so that the fold is bounded), over the indices
of `cs`. -/
def dotN (p : ℕ) (cs xs : List ℕ) : ℕ :=
  (List.range cs.length).foldl (fun acc i => (acc + cs.getD i 0 * xs.getD i 0) % max p 1) 0

theorem foldl_mod_cast' (q : ℕ) (t : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    ((l.foldl (fun acc j => (acc + t j) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) + (l.map fun j => (t j : ZMod q)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, ZMod.natCast_mod, Nat.cast_add]
    ring

theorem sum_range_eq_sum_fin' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem dotN_cast {p : ℕ} [Fact p.Prime] (cs xs : List ℕ) :
    ((dotN p cs xs : ℕ) : ZMod p) =
      ∑ i : Fin cs.length, ((cs.getD i 0 : ℕ) : ZMod p) * ((xs.getD i 0 : ℕ) : ZMod p) := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  unfold dotN
  rw [hp, foldl_mod_cast', Nat.cast_zero, zero_add, sum_range_eq_sum_fin']
  simp only [Nat.cast_mul]

/-! ### Linear combinations -/

/-- The `F_p`-linear combination `Σ_i cs[i] es[i]` of field elements with `d` coefficients each,
coefficientwise modulo `p`. -/
def lcElt (p d : ℕ) (cs : List ℕ) (es : List FElt) : FElt :=
  (List.range d).map fun k => dotN p cs (es.map fun e => e.getD k 0)

/-- The `F_p`-linear combination `Σ_i cs[i] Ms[i]` of `a × b` matrices, entrywise. -/
def lcMat (p d a b : ℕ) (cs : List ℕ) (Ms : List FMat) : FMat :=
  (List.range a).map fun r => (List.range b).map fun c =>
    lcElt p d cs (Ms.map fun M => (M.getD r []).getD c [])

/-- The identity matrix. -/
def idF (a : ℕ) : FMat :=
  (List.range a).map fun r => (List.range a).map fun c => if r = c then [1] else [0]

/-- The `n × n` matrix product over `F_p`. -/
def mulF (p n : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c =>
    [dotN p ((List.range n).map fun k => FpLA.entry p A r k)
      ((List.range n).map fun k => FpLA.entry p B k c)]

theorem getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) (d : β) {i : ℕ}
    (hi : i < l.length) : (l.map f).getD i d = f l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem getD_map_eq {α β : Type*} (l : List α) (f : α → β) (a : α) (d : β) (hd : f a = d)
    (i : ℕ) : (l.map f).getD i d = f (l.getD i a) := by
  by_cases hi : i < l.length
  · rw [getD_map_of_lt _ _ _ hi, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (not_lt.1 hi), hd]

theorem getD_map_getD_nil (es : List FElt) (i k : ℕ) :
    (es.map fun e => e.getD k 0).getD i 0 = (es.getD i []).getD k 0 :=
  getD_map_eq es _ [] 0 rfl i

theorem getD_map_getD_getD (Ms : List FMat) (i r c : ℕ) :
    (Ms.map fun M => (M.getD r []).getD c []).getD i [] = ((Ms.getD i []).getD r []).getD c [] :=
  getD_map_eq Ms _ [] [] rfl i

theorem getD_range_map {α : Type*} (N : ℕ) (g : ℕ → α) (d : α) {i : ℕ} (hi : i < N) :
    ((List.range N).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem getD_append_map_left {α β : Type*} (A B : List α) (f g : α → β) (d : β) {i : ℕ}
    (hi : i < A.length) : (A.map f ++ B.map g).getD i d = f A[i] := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hi),
    List.getElem_map]

theorem getD_append_map_right {α β : Type*} (A B : List α) (f g : α → β) (d : β) {i : ℕ}
    (hi : i < B.length) : (A.map f ++ B.map g).getD (A.length + i) d = g B[i] := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp),
    List.getElem_map]
  simp

section Field

variable {G : FieldPres} (hG : G.Valid)

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly G)

theorem smul_K (c : ZMod G.p) (y : G.K) : c • y = (c : G.K) * y := Algebra.smul_def c y

include hG in
/-- **`lcElt` computes the linear combination**, for entries with at most `d` coefficients. -/
theorem dec_lcElt {d : ℕ} (cs : List ℕ) (es : List FElt) (hes : ∀ e ∈ es, e.length ≤ d) :
    G.dec (lcElt G.p d cs es) =
      ∑ i : Fin cs.length, ((cs.getD i 0 : ℕ) : ZMod G.p) • G.dec (es.getD i []) := by
  have := Fact.mk hG.prime
  have hlen : ∀ i, (es.getD i []).length ≤ d := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : es[i]? with
    | none => exact Nat.zero_le _
    | some e => exact hes e (List.mem_of_getElem? h)
  rw [dec_eq_sum_range _ (by simp [lcElt] : (lcElt G.p d cs es).length ≤ d)]
  simp_rw [dec_eq_sum_range _ (hlen _), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [lcElt, getD_range_map _ _ _ (Finset.mem_range.1 hk), ← natCast_K, dotN_cast, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_map_getD_nil, smul_K, map_mul, natCast_K, natCast_K]
  ring

include hG in
/-- **`lcMat` computes the linear combination**, for entries with at most `d` coefficients. -/
theorem decMat_lcMat {d a b : ℕ} (cs : List ℕ) (Ms : List FMat)
    (hMs : ∀ M ∈ Ms, ∀ row ∈ M, ∀ e ∈ row, e.length ≤ d) :
    decMat G.dec a b (lcMat G.p d a b cs Ms) =
      ∑ i : Fin cs.length, ((cs.getD i 0 : ℕ) : ZMod G.p) • decMat G.dec a b (Ms.getD i []) := by
  ext r c
  simp only [decMat, lcMat, Matrix.sum_apply, Matrix.smul_apply]
  rw [getD_range_map _ _ _ r.isLt, getD_range_map _ _ _ c.isLt, dec_lcElt hG]
  · simp only [getD_map_getD_getD]
  · intro e he
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 he
    rw [List.getD_eq_getElem?_getD]
    cases h : (M.getD r [])[(c : ℕ)]? with
    | none => exact Nat.zero_le _
    | some e =>
      refine hMs M hM _ ?_ e (List.mem_of_getElem? h)
      rw [List.getD_eq_getElem?_getD] at h ⊢
      cases h' : M[(r : ℕ)]? with
      | none => rw [h'] at h; simp at h
      | some row => exact List.mem_of_getElem? h'

include hG in
/-- **Equality of linear combinations, coordinatewise.** `Σ_b c_b x_b = z` in `F_q` exactly when
the coordinates `k < f` agree. -/
theorem coordEq_iff {L : ℕ} (es : Fin L → FElt) (z : FElt) (c : Fin L → ℕ) :
    (∀ k : Fin G.deg, ∑ b : Fin L, (((red G (es b)).getD k 0 : ℕ) : ZMod G.p) * (c b : ZMod G.p) =
      (((red G z).getD k 0 : ℕ) : ZMod G.p)) ↔
      ∑ b : Fin L, c b • G.dec (es b) = G.dec z := by
  rw [← (coord hG).injective.eq_iff, funext_iff]
  refine forall_congr' fun k => ?_
  rw [map_sum, Finset.sum_apply, coord_dec hG]
  refine Iff.of_eq (congrArg (· = _) (Finset.sum_congr rfl fun b _ => ?_))
  rw [map_nsmul, Pi.smul_apply, coord_dec hG, nsmul_eq_mul, mul_comm]

theorem dec_one_list : G.dec [1] = 1 := by
  rw [dec_cons, dec_nil, mul_zero, add_zero, Nat.cast_one]

theorem dec_zero_list : G.dec [0] = 0 := by
  rw [dec_cons, dec_nil, mul_zero, add_zero, Nat.cast_zero]

theorem decMat_idF (a : ℕ) : decMat G.dec a a (idF a) = 1 := by
  ext r c
  simp only [decMat, idF, getD_range_map _ _ _ r.isLt, getD_range_map _ _ _ c.isLt,
    Matrix.one_apply, Fin.val_inj]
  split_ifs
  · exact dec_one_list
  · exact dec_zero_list

end Field

section Fp

variable {p : ℕ} [Fact p.Prime]

/-- **`lcElt` over `F_p`** (one coefficient). -/
theorem decFp_lcElt {d : ℕ} (hd : 1 ≤ d) (cs : List ℕ) (es : List FElt) :
    decFp p (lcElt p d cs es) =
      ∑ i : Fin cs.length, ((cs.getD i 0 : ℕ) : ZMod p) * decFp p (es.getD i []) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [decFp, lcElt, List.range_succ_eq_map, List.map_cons, List.headD_cons]
  rw [dotN_cast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_map_getD_nil]
  cases es.getD i [] <;> rfl

theorem decMat_lcMat_fp {d a b : ℕ} (hd : 1 ≤ d) (cs : List ℕ) (Ms : List FMat) :
    decMat (decFp p) a b (lcMat p d a b cs Ms) =
      ∑ i : Fin cs.length, ((cs.getD i 0 : ℕ) : ZMod p) • decMat (decFp p) a b (Ms.getD i []) := by
  ext r c
  simp only [decMat, lcMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [getD_range_map _ _ _ r.isLt, getD_range_map _ _ _ c.isLt, decFp_lcElt hd]
  simp only [getD_map_getD_getD]

theorem decMat_idF_fp (a : ℕ) : decMat (decFp p) a a (idF a) = 1 := by
  ext r c
  simp only [decMat, idF, getD_range_map _ _ _ r.isLt, getD_range_map _ _ _ c.isLt,
    Matrix.one_apply, Fin.val_inj]
  split_ifs <;> simp [decFp]

theorem entry_cast (A : FMat) (r k : ℕ) :
    ((FpLA.entry p A r k : ℕ) : ZMod p) = decFp p ((A.getD r []).getD k []) := by
  simp [FpLA.entry, decFp, ZMod.natCast_mod]

theorem dotN_range_cast (n : ℕ) (f g : ℕ → ℕ) :
    ((dotN p ((List.range n).map f) ((List.range n).map g) : ℕ) : ZMod p) =
      ∑ k : Fin n, ((f k : ℕ) : ZMod p) * ((g k : ℕ) : ZMod p) := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  unfold dotN
  rw [List.length_map, List.length_range, hp, foldl_mod_cast', Nat.cast_zero, zero_add,
    sum_range_eq_sum_fin']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getD_range_map _ _ _ k.isLt, getD_range_map _ _ _ k.isLt, Nat.cast_mul]

/-- **`mulF` computes the product.** -/
theorem decMat_mulF (n : ℕ) (A B : FMat) :
    decMat (decFp p) n n (mulF p n A B) = decMat (decFp p) n n A * decMat (decFp p) n n B := by
  ext r c
  rw [Matrix.mul_apply]
  show decFp p (((mulF p n A B).getD r []).getD c []) =
    ∑ k : Fin n, decFp p ((A.getD r []).getD k []) * decFp p ((B.getD k []).getD c [])
  rw [mulF, getD_range_map _ _ _ r.isLt, getD_range_map _ _ _ c.isLt, decFp, List.headD_cons,
    dotN_range_cast]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [entry_cast, entry_cast]

/-! ### Linear systems given by equations -/

/-- Solve the linear equations `Σ_b row[b] y_b = rhs` over `F_p`, for `(row, rhs) ∈ E`, in `L`
unknowns. -/
def eqSolve (p L : ℕ) (E : List (FVec × FElt)) : Option FVec :=
  FpLA.solve p E.length L (E.map Prod.fst) (E.map Prod.snd)

theorem eqs_iff (L : ℕ) (E : List (FVec × FElt)) (y : Fin L → ZMod p) :
    decMat (decFp p) E.length L (E.map Prod.fst) *ᵥ y = decVec (decFp p) E.length (E.map Prod.snd) ↔
      ∀ eq ∈ E, ∑ b : Fin L, decFp p (eq.1.getD b []) * y b = decFp p eq.2 := by
  have key : ∀ i : Fin E.length,
      (decMat (decFp p) E.length L (E.map Prod.fst) *ᵥ y) i =
        ∑ b : Fin L, decFp p (E[(i : ℕ)].1.getD b []) * y b ∧
      decVec (decFp p) E.length (E.map Prod.snd) i = decFp p E[(i : ℕ)].2 := fun i => by
    constructor <;> simp only [Matrix.mulVec, dotProduct, decMat, decVec, getD_map_of_lt _ _ _ i.isLt]
  rw [funext_iff]
  constructor
  · intro h eq heq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heq
    have := h ⟨i, hi⟩
    rwa [(key ⟨i, hi⟩).1, (key ⟨i, hi⟩).2] at this
  · intro h i
    rw [(key i).1, (key i).2]
    exact h _ (List.getElem_mem i.isLt)

/-- A returned solution solves every equation, and is well formed. -/
theorem eqSolve_some {L : ℕ} {E : List (FVec × FElt)} {y : FVec} (h : eqSolve p L E = some y) :
    (∀ eq ∈ E, ∑ b : Fin L, decFp p (eq.1.getD b []) * decVec (decFp p) L y b = decFp p eq.2) ∧
      WellFormedVec p 1 L y := by
  obtain ⟨h1, h2⟩ := FpLA.solve_some h
  exact ⟨(eqs_iff L E _).1 h1, h2⟩

/-- A solvable system is solved. -/
theorem eqSolve_isSome {L : ℕ} {E : List (FVec × FElt)} (y : Fin L → ZMod p)
    (hy : ∀ eq ∈ E, ∑ b : Fin L, decFp p (eq.1.getD b []) * y b = decFp p eq.2) :
    ∃ z, eqSolve p L E = some z := by
  cases h : eqSolve p L E with
  | some z => exact ⟨z, rfl⟩
  | none => exact absurd ⟨y, (eqs_iff L E y).2 hy⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 h)

end Fp

end GroupIso.MTC.Leaves
