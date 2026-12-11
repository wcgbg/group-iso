import GroupIso.GroupIsoSec.ModuleTransport.Basic

/-!
# Finding the socle: the algorithm

`group:finding-the-socle`, `group:matching-socle-its-quotient`, in the proof of `group:module-transport`. For a module given by
matrices `gens` on the generators of `Q`:

* list all vectors of `F_p^a` (at most `budget` of them, `allVecs`);
* for each `v`, compute a basis of the cyclic submodule `L_v` by closing `span{v}` under the
  generator matrices, `a` times (`cyc`);
* keep the vectors `v` such that every nonzero `w ∈ L_v` has `v ∈ L_w` (`simpleVecs`): these are
  `0` and the vectors whose cyclic submodule is simple, and they span the socle;
* echelon insertion of these vectors followed by the unit vectors gives a basis whose first
  `s = dim U` vectors span the socle (`socOne`); the action on the quotient is read off by solving
  `P x = A P e_{s+j}`.

Every intermediate list is cleaned (`cleanVecs`), so that each fold state has a size bound
whatever the input; on valid inputs the cleaning is the identity. The correctness proofs are in
`SocleCorrect.lean`.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM

/-! ### Definitions -/

/-- The value of the `i`-th entry of a vector over `F_p` (its first coefficient). -/
def velt (v : FVec) (i : ℕ) : ℕ := (v.getD i []).headD 0

/-- The `i`-th entry of `A v`, modulo `max p 1`: a fold over the columns. -/
def dotRow (p : ℕ) (A : FMat) (i : ℕ) (v : FVec) (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => (acc + FpLA.entry p A i j * velt v j) % max p 1) 0

/-- `A v` over `F_p`, for an `n × n` matrix `A`. -/
def mulVecF (p n : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range n).map fun i => [dotRow p A i v n]

/-- Reshape a vector to length `n` with entries `[x % (p + 1)]`; the identity on well-formed
vectors over `F_p`. -/
def cleanVec (p n : ℕ) (v : FVec) : FVec := FpLA.toFVec (FpLA.vecN (p + 1) n v)

/-- At most `k` cleaned vectors. -/
def cleanVecs (p n k : ℕ) (vs : List FVec) : List FVec := (vs.take k).map (cleanVec p n)

/-- One round of vector enumeration: extend every vector by one more coordinate. -/
def extendVecs (p budget : ℕ) (acc : List FVec) : List FVec :=
  (acc.flatMap fun v => (List.range p).map fun c => [c] :: v).take budget

/-- All vectors of length `a` with entries below `p`, when there are at most `budget` of them. -/
def allVecs (p a budget : ℕ) : List FVec :=
  (List.range a).foldl (fun acc _ => extendVecs p budget acc) [[]]

/-- One closure step: a basis of `span B + Σ_A A (span B)`. -/
def cycStep (p a : ℕ) (gens : List FMat) (B : List FVec) : List FVec :=
  cleanVecs p a a (FpLA.spanBasis p a (B ++ gens.flatMap fun A => B.map (mulVecF p a A)))

/-- A basis of the cyclic submodule `L_v`: `a` closure steps from `span{v}`. -/
def cyc (p a : ℕ) (gens : List FMat) (v : FVec) : List FVec :=
  (List.range a).foldl (fun B _ => cycStep p a gens B) (cleanVecs p a a (FpLA.spanBasis p a [v]))

/-- Whether `v ≠ 0` generates a simple submodule, or `v = 0`: every nonzero `w ∈ L_v` has
`v ∈ L_w`. The list `cs` holds the pairs `(w, L_w)`. -/
def isSimpleVec (p a : ℕ) (cs : List (FVec × List FVec)) (c : FVec × List FVec) : Bool :=
  cs.all fun d => !(FpLA.memSpan p a c.2 d.1) || FpLA.memSpan p a [] d.1 || FpLA.memSpan p a d.2 c.1

/-- The vectors of the pairs passing the test. -/
def simpleOf (p a : ℕ) (cs : List (FVec × List FVec)) : List FVec :=
  (cs.filter (isSimpleVec p a cs)).map Prod.fst

/-- The vectors spanning the socle (`group:finding-the-socle`). -/
def simpleVecs (p a budget : ℕ) (gens : List FMat) : List FVec :=
  simpleOf p a ((allVecs p a budget).map fun v => (v, cyc p a gens v))

/-- The unit vectors of `F_p^a`. -/
def units (a : ℕ) : List FVec :=
  (List.range a).map fun j => (List.range a).map fun i => if i = j then [1] else [0]

/-- The matrix with the given columns. -/
def colsToMat (a : ℕ) (cols : List FVec) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j => [velt (cols.getD j []) i]

/-- The coordinates `P⁻¹ A cols[s + j]`, where `P = [cols]`. -/
def quotCol (p a s : ℕ) (P : FMat) (cols : List FVec) (A : FMat) (j : ℕ) : FVec :=
  (FpLA.solve p a a P (mulVecF p a A (cols.getD (s + j) []))).getD []

/-- The matrix whose entry `(i, j)` is coordinate `s + i` of `xs[j]`. -/
def lowerOf (k s : ℕ) (xs : List FVec) : FMat :=
  (List.range k).map fun i => (List.range k).map fun j => [velt (xs.getD j []) (s + i)]

/-- The action of `A` on the quotient by the span of the first `s` columns of `P = [cols]`: the
entry `(i, j)` is coordinate `s + i` of `P⁻¹ A cols[s + j]`. -/
def quotMat (p a s : ℕ) (P : FMat) (cols : List FVec) (A : FMat) : FMat :=
  lowerOf (a - s) s ((List.range (a - s)).map (quotCol p a s P cols A))

/-- The basis adapted to the span of `S`: echelon insertion of `S`, then of the unit vectors. -/
def adaptedCols (p a : ℕ) (S : List FVec) : List FVec :=
  cleanVecs p a a (FpLA.spanBasis p a (S ++ units a))

/-- The socle data from vectors `S` spanning the socle. -/
def socOf (p a : ℕ) (S : List FVec) (gens : List FMat) : SocleOut :=
  ⟨colsToMat a (adaptedCols p a S), (FpLA.spanBasis p a S).length,
    gens.map (quotMat p a (FpLA.spanBasis p a S).length (colsToMat a (adaptedCols p a S))
      (adaptedCols p a S))⟩

/-- **The socle data of one module** (`group:finding-the-socle`, `group:matching-socle-its-quotient`). -/
def socOne (p a budget : ℕ) (gens : List FMat) : SocleOut :=
  socOf p a (simpleVecs p a budget gens) gens

/-- **The socle data of both modules of an instance.** -/
def soc (I : ModuleCompatInst) : SocleOut × SocleOut :=
  (socOne I.base.p I.a I.budget I.θ, socOne I.base.p I.a I.budget I.θ')

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem velt_polyTime : ComputableInPolyTime (fun x : FVec × ℕ => velt x.1 x.2)
    (encPair encFVec encUnary) encUnary := by
  unfold velt
  fun_prop

@[fun_prop]
theorem velt_polyTime' {v : γ → FVec} {i : γ → ℕ} (hv : ComputableInPolyTime v enc encFVec)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => velt (v x) (i x)) enc encUnary :=
  velt_polyTime.comp (g := fun x => (v x, i x)) (hv.prod hi)

theorem foldl_mod_le (m : ℕ) (hm : 0 < m) (g : ℕ → ℕ → ℕ) (l : List ℕ) (init : ℕ)
    (hinit : init ≤ m) : l.foldl (fun acc j => g acc j % m) init ≤ m := by
  induction l generalizing init with
  | nil => exact hinit
  | cons j l ih => exact ih _ (Nat.mod_lt _ hm).le

theorem dotRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × FMat × ℕ × FVec) × ℕ => dotRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encFMat (encPair encUnary encFVec))) encUnary)
    encUnary := by
  unfold dotRow
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × FMat × ℕ × FVec) × ℕ => x.1) (list := fun x => List.range x.2)
    (init := fun _ => 0)
    (step := fun q acc j => (acc + FpLA.entry q.1 q.2.1 q.2.2.1 j * velt q.2.2.2 j) % max q.1 1)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (B := fun x => x.1.1 + 1) ?_ ?_
  · refine PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => ?_
    have : x.1.1 ≤ (encPair (encPair encUnary (encPair encFMat (encPair encUnary encFVec)))
        encUnary x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    have := foldl_mod_le (max x.1.1 1) (by omega)
      (fun acc j => acc + FpLA.entry x.1.1 x.1.2.1 x.1.2.2.1 j * velt x.1.2.2.2 j)
      ((List.range x.2).take i) 0 (by omega)
    have h2 : max x.1.1 1 ≤ x.1.1 + 1 := by omega
    exact this.trans h2

@[fun_prop]
theorem dotRow_polyTime' {p i n : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hv : ComputableInPolyTime v enc encFVec)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => dotRow (p x) (A x) (i x) (v x) (n x)) enc encUnary :=
  dotRow_polyTime.comp (g := fun x => ((p x, A x, i x, v x), n x))
    ((hp.prod (hA.prod (hi.prod hv))).prod hn)

theorem mulVecF_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FVec => mulVecF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFVec))) encFVec := by
  unfold mulVecF
  polytime

@[fun_prop]
theorem mulVecF_polyTime' {p n : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => mulVecF (p x) (n x) (A x) (v x)) enc encFVec :=
  mulVecF_polyTime.comp (g := fun x => (p x, n x, A x, v x)) (hp.prod (hn.prod (hA.prod hv)))

theorem cleanVecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec => cleanVecs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec)))) (encList encFVec) := by
  unfold cleanVecs cleanVec
  polytime

@[fun_prop]
theorem cleanVecs_polyTime' {p n k : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => cleanVecs (p x) (n x) (k x) (vs x)) enc (encList encFVec) :=
  cleanVecs_polyTime.comp (g := fun x => (p x, n x, k x, vs x)) (hp.prod (hn.prod (hk.prod hvs)))

/-- The encoded size of a cleaned vector. -/
theorem length_cleanVec_le (p n : ℕ) (v : FVec) :
    (encFVec (cleanVec p n v)).length ≤ n * (2 * (2 * p + 3) + 1) := by
  unfold cleanVec FpLA.toFVec FpLA.vecN encFVec
  refine (length_encList_le _ _ (b := 2 * p + 3) fun e he => ?_).trans (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  simp only [encFElt, encList_cons, encList_nil, List.length_append, length_frame, encUnary_apply,
    List.length_replicate, List.length_nil]
  have := Nat.mod_lt ((v.getD i []).headD 0) (by omega : 0 < p + 1)
  omega

/-- The encoded size of cleaned vectors. -/
theorem length_cleanVecs_le (p n k : ℕ) (vs : List FVec) :
    (encList encFVec (cleanVecs p n k vs)).length ≤ k * (2 * (n * (2 * (2 * p + 3) + 1)) + 1) := by
  refine (length_encList_le _ _ (b := n * (2 * (2 * p + 3) + 1)) fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ (by simp [cleanVecs]))
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  exact length_cleanVec_le p n w

theorem extendVecs_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × List FVec => extendVecs x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) (encList encFVec)) (encList encFVec) := by
  unfold extendVecs
  polytime

/-- The states of the enumeration: at most `max budget 1` vectors of length at most `a`, with
entries `[c]`, `c < p`. -/
theorem allVecs_state (p budget : ℕ) (l : List ℕ) :
    let acc := l.foldl (fun acc _ => extendVecs p budget acc) [[]]
    acc.length ≤ max budget 1 ∧ ∀ v ∈ acc, v.length = l.length ∧ ∀ e ∈ v, ∃ c < p, e = [c] := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨-, ih2⟩ := ih
    refine ⟨?_, fun v hv => ?_⟩
    · unfold extendVecs
      rw [List.length_take]; omega
    · unfold extendVecs at hv
      obtain ⟨w, hw, hv⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hv)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      obtain ⟨h1, h2⟩ := ih2 w hw
      refine ⟨by simp [h1], fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨c, List.mem_range.1 hc, rfl⟩
      · exact h2 e he

theorem allVecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ => allVecs x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList encFVec) := by
  unfold allVecs
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : ℕ × ℕ × ℕ => (x.1, x.2.2)) (list := fun x => List.range x.2.1)
    (init := fun _ => [[]]) (step := fun q acc _ => extendVecs q.1 q.2 acc)
    (by polytime) (by polytime) (by polytime)
    (extendVecs_polyTime.comp (g := fun q : ((ℕ × ℕ) × List FVec) × ℕ => q.1)
      (ComputableInPolyTime.fst _ _))
    (B := fun x => (max x.2.2 1) * (2 * (x.2.1 * (2 * (2 * x.1 + 1) + 1)) + 1)) ?_ ?_
  · let N := fun x : ℕ × ℕ × ℕ => (encPair encUnary (encPair encUnary encUnary) x).length
    have hp : ∀ x, x.1 ≤ N x := fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have ha : ∀ x, x.2.1 ≤ N x := fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hb : ∀ x, max x.2.2 1 ≤ N x + 1 := fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have P1 : PolyBounded N fun x => max x.2.2 1 :=
      PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) hb
    have P2 : PolyBounded N fun x => x.2.1 := PolyBounded.mono PolyBounded.self ha
    have P3 : PolyBounded N fun x => x.1 := PolyBounded.mono PolyBounded.self hp
    exact P1.mul (((PolyBounded.const 2).mul (P2.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul P3).add (PolyBounded.const 1))).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1))
  · intro x i hi
    obtain ⟨h1, h2⟩ := allVecs_state x.1 x.2.2 ((List.range x.2.1).take i)
    refine (length_encList_le _ _ (b := x.2.1 * (2 * (2 * x.1 + 1) + 1)) fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ h1)
    obtain ⟨hvl, hve⟩ := h2 v hv
    have hvl' : v.length ≤ x.2.1 := by rw [hvl]; simp
    refine (length_encList_le _ _ (b := 2 * x.1 + 1) fun e he => ?_).trans
      (Nat.mul_le_mul_right _ hvl')
    obtain ⟨c, hc, rfl⟩ := hve e he
    simp only [encFElt, encList_cons, encList_nil, List.length_append, length_frame,
      encUnary_apply, List.length_replicate, List.length_nil]
    omega

@[fun_prop]
theorem allVecs_polyTime' {p a b : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => allVecs (p x) (a x) (b x)) enc (encList encFVec) :=
  allVecs_polyTime.comp (g := fun x => (p x, a x, b x)) (hp.prod (ha.prod hb))

theorem cycStep_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × List FVec => cycStep x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFMat))) (encList encFVec))
    (encList encFVec) := by
  have := FpLA.spanBasis_polyTime
  unfold cycStep
  polytime

theorem cyc_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × FVec => cyc x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFMat))) encFVec)
    (encList encFVec) := by
  have := FpLA.spanBasis_polyTime
  unfold cyc
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × ℕ × List FMat) × FVec => x.1) (list := fun x => List.range x.1.2.1)
    (init := fun x => cleanVecs x.1.1 x.1.2.1 x.1.2.1 (FpLA.spanBasis x.1.1 x.1.2.1 [x.2]))
    (step := fun q B _ => cycStep q.1 q.2.1 q.2.2 B)
    (by polytime) (by polytime) (by polytime)
    (cycStep_polyTime.comp (g := fun q : ((ℕ × ℕ × List FMat) × List FVec) × ℕ => q.1)
      (ComputableInPolyTime.fst _ _))
    (B := fun x => x.1.2.1 * (2 * (x.1.2.1 * (2 * (2 * x.1.1 + 3) + 1)) + 1)) ?_ ?_
  · let N := fun x : (ℕ × ℕ × List FMat) × FVec =>
      (encPair (encPair encUnary (encPair encUnary (encList encFMat))) encFVec x).length
    have hp : ∀ x, x.1.1 ≤ N x := fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have ha : ∀ x, x.1.2.1 ≤ N x := fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have P2 : PolyBounded N fun x => x.1.2.1 := PolyBounded.mono PolyBounded.self ha
    have P3 : PolyBounded N fun x => x.1.1 := PolyBounded.mono PolyBounded.self hp
    exact P2.mul (((PolyBounded.const 2).mul (P2.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul P3).add (PolyBounded.const 3))).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1))
  · intro x i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact length_cleanVecs_le _ _ _ _
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append]
      exact length_cleanVecs_le _ _ _ _

@[fun_prop]
theorem cyc_polyTime' {p a : γ → ℕ} {gens : γ → List FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat)) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => cyc (p x) (a x) (gens x) (v x)) enc (encList encFVec) :=
  cyc_polyTime.comp (g := fun x => ((p x, a x, gens x), v x)) ((hp.prod (ha.prod hg)).prod hv)

theorem isSimpleVec_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List (FVec × List FVec)) × (FVec × List FVec) =>
      isSimpleVec x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList (encPair encFVec (encList encFVec)))))
      (encPair encFVec (encList encFVec))) encBool := by
  have := FpLA.memSpan_polyTime
  unfold isSimpleVec
  polytime

theorem simpleOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List (FVec × List FVec) => simpleOf x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList (encPair encFVec (encList encFVec)))))
    (encList encFVec) := by
  unfold simpleOf
  have h := ComputableInPolyTime.filterWith (encP := encPair encUnary (encPair encUnary
      (encList (encPair encFVec (encList encFVec))))) (encA := encPair encFVec (encList encFVec))
    (test := fun q : (ℕ × ℕ × List (FVec × List FVec)) × (FVec × List FVec) =>
      isSimpleVec q.1.1 q.1.2.1 q.1.2.2 q.2)
    (par := fun x : ℕ × ℕ × List (FVec × List FVec) => x) (list := fun x => x.2.2)
    isSimpleVec_polyTime ComputableInPolyTime.id' (by polytime)
  have h2 : ComputableInPolyTime (fun l : List (FVec × List FVec) => l.map Prod.fst)
      (encList (encPair encFVec (encList encFVec))) (encList encFVec) := by
    polytime
  exact h2.comp h

theorem simpleVecs_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List FMat => simpleVecs x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat)) (encList encFVec) := by
  have h := simpleOf_polyTime
  have h2 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FMat =>
      (x.1.1, x.1.2.1, (allVecs x.1.1 x.1.2.1 x.1.2.2).map fun v => (v, cyc x.1.1 x.1.2.1 x.2 v)))
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat))
      (encPair encUnary (encPair encUnary (encList (encPair encFVec (encList encFVec))))) := by
    polytime
  exact h.comp h2

theorem units_polyTime : ComputableInPolyTime units encUnary (encList encFVec) := by
  unfold units
  polytime

theorem colsToMat_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => colsToMat x.1 x.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colsToMat
  polytime

@[fun_prop]
theorem spanBasis_polyTime' {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => FpLA.spanBasis (p x) (n x) (vs x)) enc (encList encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun x => (p x, n x, vs x)) (hp.prod (hn.prod hvs))

theorem quotCol_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat × List FVec × FMat) × ℕ =>
      quotCol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair (encList encFVec) encFMat))))) encUnary) encFVec := by
  unfold quotCol
  have hg : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × FMat × List FVec × FMat) × ℕ =>
      ((x.1.1, x.1.2.1, x.1.2.1, x.1.2.2.2.1),
        mulVecF x.1.1 x.1.2.1 x.1.2.2.2.2.2 (x.1.2.2.2.2.1.getD (x.1.2.2.1 + x.2) [])))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
        (encPair (encList encFVec) encFMat))))) encUnary) (encPair FpLA.encMatIn encFVec) := by
    polytime
  have h := FpLA.solve_polyTime.comp hg
  have h2 : ComputableInPolyTime (fun o : Option FVec => o.getD []) (encOption encFVec)
      encFVec := by
    polytime
  exact h2.comp h

theorem lowerOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => lowerOf x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) encFMat := by
  unfold lowerOf
  polytime

/-- The encoding of the parameters of `quotMat`. -/
abbrev encQP : ℕ × ℕ × ℕ × FMat × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat (encList encFVec))))

theorem quotMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat × List FVec) × FMat =>
      quotMat x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encQP encFMat) encFMat := by
  unfold quotMat
  have hpar : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × FMat × List FVec) × FMat =>
      (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2, x.2)) (encPair encQP encFMat)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
        (encPair (encList encFVec) encFMat))))) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × FMat × List FVec) × FMat =>
      List.range (x.1.2.1 - x.1.2.2.1)) (encPair encQP encFMat) (encList encUnary) := by
    polytime
  have hcols := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encFVec)
    (f := fun q : (ℕ × ℕ × ℕ × FMat × List FVec × FMat) × ℕ =>
      quotCol q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2 q.2)
    quotCol_polyTime hpar hlist
  have hk : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × FMat × List FVec) × FMat =>
      x.1.2.1 - x.1.2.2.1) (encPair encQP encFMat) encUnary := by
    polytime
  have hs : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × FMat × List FVec) × FMat =>
      x.1.2.2.1) (encPair encQP encFMat) encUnary := by
    polytime
  exact lowerOf_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × FMat × List FVec) × FMat =>
    (x.1.2.1 - x.1.2.2.1, x.1.2.2.1, (List.range (x.1.2.1 - x.1.2.2.1)).map (fun j =>
      quotCol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2 j))) (hk.prod (hs.prod hcols))

theorem adaptedCols_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => adaptedCols x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encFVec) := by
  have := units_polyTime
  unfold adaptedCols
  polytime

/-- The encoding of the input of `socOf`. -/
abbrev encSO : (ℕ × ℕ × List FVec) × List FMat ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encList encFVec))) (encList encFMat)

theorem socOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × List FMat => socOf x.1.1 x.1.2.1 x.1.2.2 x.2)
    encSO SocleOut.enc := by
  have hA : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × List FMat =>
      adaptedCols x.1.1 x.1.2.1 x.1.2.2) encSO (encList encFVec) :=
    adaptedCols_polyTime.comp (g := fun x : (ℕ × ℕ × List FVec) × List FMat => x.1)
      (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × List FMat => x.1.2.1) encSO
      encUnary := by
    polytime
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × List FMat => x.1.1) encSO
      encUnary := by
    polytime
  have hP : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × List FMat =>
      colsToMat x.1.2.1 (adaptedCols x.1.1 x.1.2.1 x.1.2.2)) encSO encFMat :=
    colsToMat_polyTime.comp (g := fun x : (ℕ × ℕ × List FVec) × List FMat =>
      (x.1.2.1, adaptedCols x.1.1 x.1.2.1 x.1.2.2)) (ha.prod hA)
  have hs : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × List FMat =>
      (FpLA.spanBasis x.1.1 x.1.2.1 x.1.2.2).length) encSO encUnary := by
    polytime
  have hpar : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × List FMat =>
      (x.1.1, x.1.2.1, (FpLA.spanBasis x.1.1 x.1.2.1 x.1.2.2).length,
        colsToMat x.1.2.1 (adaptedCols x.1.1 x.1.2.1 x.1.2.2), adaptedCols x.1.1 x.1.2.1 x.1.2.2))
      encSO encQP :=
    hp.prod (ha.prod (hs.prod (hP.prod hA)))
  have hlist : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × List FMat => x.2) encSO
      (encList encFMat) := ComputableInPolyTime.snd _ _
  have hmap := ComputableInPolyTime.mapWith (encA := encFMat) (encB := encFMat)
    (f := fun q : (ℕ × ℕ × ℕ × FMat × List FVec) × FMat =>
      quotMat q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2) quotMat_polyTime hpar hlist
  exact so_equivTuple_symm_polyTime.comp (g := fun x : (ℕ × ℕ × List FVec) × List FMat =>
    (colsToMat x.1.2.1 (adaptedCols x.1.1 x.1.2.1 x.1.2.2),
      (FpLA.spanBasis x.1.1 x.1.2.1 x.1.2.2).length,
      x.2.map fun A => quotMat x.1.1 x.1.2.1 (FpLA.spanBasis x.1.1 x.1.2.1 x.1.2.2).length
        (colsToMat x.1.2.1 (adaptedCols x.1.1 x.1.2.1 x.1.2.2)) (adaptedCols x.1.1 x.1.2.1 x.1.2.2)
        A)) (hP.prod (hs.prod hmap))

theorem socOne_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List FMat => socOne x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat)) SocleOut.enc := by
  have := simpleVecs_polyTime
  have h : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FMat =>
      ((x.1.1, x.1.2.1, simpleVecs x.1.1 x.1.2.1 x.1.2.2 x.2), x.2))
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat)) encSO := by
    polytime
  exact socOf_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ) × List FMat =>
      ((x.1.1, x.1.2.1, simpleVecs x.1.1 x.1.2.1 x.1.2.2 x.2), x.2)) h

theorem soc_polyTime : ComputableInPolyTime soc ModuleCompatInst.enc SocleOut.encPair' := by
  have h := socOne_polyTime
  have hb : ComputableInPolyTime (fun I : ModuleCompatInst => I.budget) ModuleCompatInst.enc
      encUnary := by
    have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.2.2) encMCT
        encUnary := by
      polytime
    exact h.comp mc_equivTuple_polyTime
  have hpa := mc_p_polyTime.prod (mc_a_polyTime.prod hb)
  exact (h.comp (g := fun I : ModuleCompatInst => ((I.base.p, I.a, I.budget), I.θ))
    (hpa.prod mc_θ_polyTime)).prod
    (h.comp (g := fun I : ModuleCompatInst => ((I.base.p, I.a, I.budget), I.θ'))
      (hpa.prod mc_θ'_polyTime))

end PolyTime

end GroupIso.GroupIsoSec.ModAlg
