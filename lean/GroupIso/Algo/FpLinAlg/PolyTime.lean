import GroupIso.Algo.FpLinAlg.Defs

/-!
# Linear algebra over `F_p`: polynomial-time certificates

The algorithms of `Defs.lean` run in time polynomial in the encoded input, with the modulus `p`,
the dimensions and the entries in unary.

## Method

* `subMul`, `inv` and `pivotIdx` are rewritten (`subMul_eq`, `inv_eq`, `pivotIdx_eq`) into
  a `map` over a range and searches with `filter`/`headD`, which the `polytime` tactic certifies.
  The coordinate `fmac` of `subMul` is certified separately.
* `reduce` is a fold over the basis with the vector as state. A step does not lengthen the
  vector, and its entries become entries below `p` (or stay as they were when `p = 0`), so every
  state has encoded size at most `max |v| (len v · (2p + 1))` (`reduce_size`), and the fold rule
  `ComputableInPolyTime.foldlWith` applies.
* `elim` is a fold over the input vectors whose state grows by one vector per step, of size
  bounded in terms of the inserted vector (`elimStep_size`), and
  `ComputableInPolyTime.foldlWith_of_bounded_growth` applies.
* Every certificate of a routine of several arguments comes with a composed `@[fun_prop]` form, so
  that `polytime` and `fun_prop` certify the five operations from their definitions.
-/

namespace GroupIso

open Turing.MultiTapeTM

/-- Unary encoding of field elements, vectors and matrices (the same as `QTMTInst.encElt`,
`QTMTInst.encFVec` and `QTMTInst.encFMat`). -/
abbrev encFElt : FElt ↪ List Bool := encList encUnary
abbrev encFVec : FVec ↪ List Bool := encList encFElt
abbrev encFMat : FMat ↪ List Bool := encList encFVec

namespace FpLA

/-- Encoding of `(p, n, m, A)`. -/
abbrev encMatIn : ℕ × ℕ × ℕ × FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encFMat))

/-- Encoding of `(p, n, vs, w)`. -/
abbrev encSpanIn : ℕ × ℕ × List FVec × FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encFVec) encFVec))

/-! ### Encodings of the internal data -/

/-- Unary encoding of a vector of naturals. -/
abbrev encVec : List ℕ ↪ List Bool := encList encUnary
/-- Encoding of an echelon basis. -/
abbrev encBasis : Basis ↪ List Bool := encList (encPair encUnary encVec)
/-- Encoding of the state of echelon insertion: the basis and the rejected vectors. -/
abbrev encState : Basis × List (List ℕ) ↪ List Bool := encPair encBasis (encList encVec)

/-! ### Polynomial-time friendly forms of the primitives -/

/-- One coordinate of `subMul`: `a - c • b` modulo `p`. -/
def fmac (p c a b : ℕ) : ℕ := (a + (p - c % p) * b) % p

/-- A right fold that keeps the first element satisfying `P` finds the head of the filter. -/
theorem foldr_ite_eq_headD_filter {α : Type*} (P : α → Bool) (l : List α) (d : α) :
    l.foldr (fun b acc => if P b then b else acc) d = (l.filter P).headD d := by
  induction l with
  | nil => rfl
  | cons b l ih => by_cases h : P b <;> simp [h, ih]

/-- `subMul` as a `map` over a range. -/
theorem subMul_eq (p c : ℕ) (u v : List ℕ) :
    subMul p c u v = (List.range (min u.length v.length)).map
      fun i => fmac p c (u.getD i 0) (v.getD i 0) := by
  apply List.ext_getElem
  · simp [subMul]
  · intro i h₁ _
    simp only [subMul, List.length_zipWith] at h₁
    simp [subMul, fmac, List.getElem?_eq_getElem (lt_min_iff.mp h₁).1,
      List.getElem?_eq_getElem (lt_min_iff.mp h₁).2]

/-- `inv` as a search: the last `b < p` with `a * b ≡ 1`, or `0`. -/
theorem inv_eq (p a : ℕ) :
    inv p a = ((List.range p).reverse.filter fun b => a * b % p == 1).headD 0 := by
  rw [inv, List.foldl_eq_foldr_reverse, ← foldr_ite_eq_headD_filter]
  congr 1
  funext b acc
  by_cases h : a * b % p = 1 <;> simp [h]

/-- `pivotIdx` as a search: the first `i < k` with `v[i] ≠ 0`, or `k`. -/
theorem pivotIdx_eq (k : ℕ) (v : List ℕ) :
    pivotIdx k v = ((List.range k).filter fun i => 0 < v.getD i 0).headD k := by
  rw [pivotIdx, List.foldl_reverse, ← foldr_ite_eq_headD_filter]
  congr 1
  funext i acc
  by_cases h : v.getD i 0 = 0 <;> simp [Nat.pos_iff_ne_zero]

/-! ### Certificates of the primitives -/

section Primitives

variable {γ : Type} {enc : γ ↪ List Bool}

theorem fmac_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ => fmac x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold fmac
  polytime

@[fun_prop]
theorem fmac_polyTime' {p c a b : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => fmac (p x) (c x) (a x) (b x)) enc encUnary :=
  fmac_polyTime.comp (g := fun x => (p x, c x, a x, b x)) (hp.prod (hc.prod (ha.prod hb)))

theorem subMul_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ × List ℕ => subMul x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encVec encVec))) encVec := by
  simp only [subMul_eq]
  polytime

@[fun_prop]
theorem subMul_polyTime' {p c : γ → ℕ} {u v : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hu : ComputableInPolyTime u enc encVec) (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun x => subMul (p x) (c x) (u x) (v x)) enc encVec :=
  subMul_polyTime.comp (g := fun x => (p x, c x, u x, v x)) (hp.prod (hc.prod (hu.prod hv)))

theorem scale_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ => scale x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encVec)) encVec := by
  unfold scale
  polytime

@[fun_prop]
theorem scale_polyTime' {p c : γ → ℕ} {v : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun x => scale (p x) (c x) (v x)) enc encVec :=
  scale_polyTime.comp (g := fun x => (p x, c x, v x)) (hp.prod (hc.prod hv))

theorem inv_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => inv x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  simp only [inv_eq]
  polytime

@[fun_prop]
theorem inv_polyTime' {p a : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => inv (p x) (a x)) enc encUnary :=
  inv_polyTime.comp (g := fun x => (p x, a x)) (hp.prod ha)

theorem pivotIdx_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => pivotIdx x.1 x.2)
    (encPair encUnary encVec) encUnary := by
  simp only [pivotIdx_eq]
  polytime

@[fun_prop]
theorem pivotIdx_polyTime' {k : γ → ℕ} {v : γ → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun x => pivotIdx (k x) (v x)) enc encUnary :=
  pivotIdx_polyTime.comp (g := fun x => (k x, v x)) (hk.prod hv)

end Primitives

/-! ### Size bounds -/

/-- A vector with entries at most `M` has encoded length at most `len · (2M + 1)`. -/
theorem length_encVec_le (l : List ℕ) (M : ℕ) (h : ∀ a ∈ l, a ≤ M) :
    (encVec l).length ≤ l.length * (2 * M + 1) :=
  length_encList_le encUnary l fun a ha => by simpa using h a ha

/-- A field element is at most the length of its unary encoding inside a pair. -/
theorem le_length_encPair_unary {β : Type} (enc : β ↪ List Bool) (x : ℕ × β) :
    x.1 ≤ (encPair encUnary enc x).length := by
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

theorem length_subMul_le (p c : ℕ) (u v : List ℕ) : (subMul p c u v).length ≤ u.length := by
  simp [subMul]

theorem length_encVec_zipWith_fst (u v : List ℕ) :
    (encVec (List.zipWith (fun a _ => a) u v)).length ≤ (encVec u).length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      have := ih v
      simp only [encVec, List.zipWith_cons_cons, encList_cons, List.length_append] at this ⊢
      omega

/-- `subMul` keeps a prefix of `u` when `p = 0` and has entries below `p` otherwise. -/
theorem length_encVec_subMul_le (p c : ℕ) (u v : List ℕ) :
    (encVec (subMul p c u v)).length ≤ max (encVec u).length (u.length * (2 * p + 1)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : subMul 0 c u v = List.zipWith (fun a _ => a) u v := by simp [subMul]
    rw [this]
    exact (length_encVec_zipWith_fst u v).trans (le_max_left _ _)
  · refine le_max_of_le_right ((length_encVec_le _ p ?_).trans
      (Nat.mul_le_mul_right _ (length_subMul_le p c u v)))
    intro a ha
    rw [subMul_eq, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact (Nat.mod_lt _ hp).le

/-- The reduction is no longer than its input, and its encoded size is bounded by that of the
input or by entries below `p`, whatever the basis. -/
theorem reduce_size (p : ℕ) (B : Basis) (v : List ℕ) :
    (reduce p B v).length ≤ v.length ∧
      (encVec (reduce p B v)).length ≤ max (encVec v).length (v.length * (2 * p + 1)) := by
  induction B generalizing v with
  | nil => simp [reduce]
  | cons b B ih =>
    have h₁ := length_subMul_le p (v.getD b.1 0) v b.2
    have h₂ := length_encVec_subMul_le p (v.getD b.1 0) v b.2
    obtain ⟨ih₁, ih₂⟩ := ih (subMul p (v.getD b.1 0) v b.2)
    refine ⟨ih₁.trans h₁, ih₂.trans (max_le h₂ ?_)⟩
    exact (Nat.mul_le_mul_right _ h₁).trans (le_max_right _ _)

theorem inv_mul_mod_le (p a b : ℕ) : inv p a * b % p ≤ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [inv]
  · exact (Nat.mod_lt _ hp).le

theorem length_encVec_scale_inv_le (p a : ℕ) (w : List ℕ) :
    (encVec (scale p (inv p a) w)).length ≤ w.length * (2 * p + 1) := by
  simpa [scale] using length_encVec_le (scale p (inv p a) w) p fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact inv_mul_mod_le p a y

/-- One insertion step adds an amount of storage bounded in terms of the inserted vector,
whatever the state. -/
theorem elimStep_size (p k : ℕ) (st : Basis × List (List ℕ)) (v : List ℕ) :
    (encState (elimStep p k st v)).length ≤ (encState st).length +
      (4 * (2 * k + 1 + v.length * (2 * p + 1)) +
        2 * max (encVec v).length (v.length * (2 * p + 1)) + 2) := by
  obtain ⟨hlen, henc⟩ := reduce_size p st.1 v
  have hscale := length_encVec_scale_inv_le p
    ((reduce p st.1 v).getD (pivotIdx k (reduce p st.1 v)) 0) (reduce p st.1 v)
  have hmul := Nat.mul_le_mul_right (2 * p + 1) hlen
  have hdrop := SizedListEncoding.length_drop_le (encA := encUnary) (encL := encVec)
    (reduce p st.1 v) k
  unfold elimStep
  dsimp only
  split_ifs with hj
  · simp only [encState, encBasis, encVec, length_encPair, encList_append, encList_cons,
      encList_nil, List.length_append, length_frame, encUnary_apply, List.length_replicate,
      List.length_nil] at *
    omega
  · simp only [encState, encBasis, encVec, length_encPair, encList_append, encList_cons,
      encList_nil, List.length_append, length_frame, List.length_nil] at *
    omega

/-! ### Reduction against a basis -/

section Elimination

variable {γ : Type} {enc : γ ↪ List Bool}

theorem reduce_polyTime : ComputableInPolyTime
    (fun x : ℕ × Basis × List ℕ => reduce x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encBasis encVec)) encVec := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × List ℕ) =>
        subMul q.1.1 (q.1.2.getD q.2.1 0) q.1.2 q.2.2)
      (encPair (encPair encUnary encVec) (encPair encUnary encVec)) encVec := by
    polytime
  refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encVec) (encL := encBasis)
    (par := fun x : ℕ × Basis × List ℕ => x.1) (list := fun x => x.2.1)
    (init := fun x => x.2.2) (step := fun p w b => subMul p (w.getD b.1 0) w b.2)
    (by polytime) (by polytime) (by polytime) hstep
    (B := fun x => max (encVec x.2.2).length (x.2.2.length * (2 * x.1 + 1))) ?_ ?_
  · refine PolyBounded.of_forall_le 3 2 fun x => ?_
    have h₁ := le_length_encPair_unary (encPair encBasis encVec) x
    have h₂ := (length_le_encPair_right encBasis encVec x.2).trans
      (length_le_encPair_right encUnary (encPair encBasis encVec) x)
    have h₃ := (SizedListEncoding.length_le (encA := encUnary) (encL := encVec) x.2.2).trans h₂
    set N := (encPair encUnary (encPair encBasis encVec) x).length
    have h₄ : x.2.2.length * (2 * x.1 + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul h₃ (by omega)
    refine (max_le_max h₂ h₄).trans (max_le ?_ ?_) <;> nlinarith
  · intro x i _
    exact (reduce_size x.1 (x.2.1.take i) x.2.2).2

@[fun_prop]
theorem reduce_polyTime' {p : γ → ℕ} {B : γ → Basis} {v : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hB : ComputableInPolyTime B enc encBasis)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun x => reduce (p x) (B x) (v x)) enc encVec :=
  reduce_polyTime.comp (g := fun x => (p x, B x, v x)) (hp.prod (hB.prod hv))

/-! ### Echelon insertion -/

theorem elimStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × ℕ) × (Basis × List (List ℕ))) × List ℕ =>
      elimStep q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encPair (encPair (encPair encUnary encUnary) encState) encVec) encState := by
  unfold elimStep
  polytime

theorem elim_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List (List ℕ) => elim x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encVec))) encState := by
  let E := encPair encUnary (encPair encUnary (encList encVec))
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encVec)
    (encL := encList encVec) (encP := encPair encUnary encUnary)
    (par := fun x : ℕ × ℕ × List (List ℕ) => (x.1, x.2.1)) (list := fun x => x.2.2)
    (init := fun _ => ([], [])) (step := fun pk st v => elimStep pk.1 pk.2 st v)
    (by polytime) (by polytime) (by polytime) elimStep_polyTime
    (growth := fun x => 16 * ((E x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 16 2 fun _ => le_rfl) ?_
  intro x st v hv
  refine (elimStep_size x.1 x.2.1 st v).trans (Nat.add_le_add_left ?_ _)
  set N := (E x).length
  have hp : x.1 ≤ N := le_length_encPair_unary (encPair encUnary (encList encVec)) x
  have hk : x.2.1 ≤ N := (le_length_encPair_unary (encList encVec) x.2).trans
    (length_le_encPair_right encUnary (encPair encUnary (encList encVec)) x)
  have hvs : (encList encVec x.2.2).length ≤ N := (length_le_encPair_right encUnary
    (encList encVec) x.2).trans (length_le_encPair_right encUnary _ x)
  have hev : (encVec v).length ≤ N :=
    (SizedListEncoding.length_elem_le (encA := encVec) (encL := encList encVec) _ v hv).trans hvs
  have hlv : v.length ≤ N :=
    (SizedListEncoding.length_le (encA := encUnary) (encL := encVec) v).trans hev
  have hm : v.length * (2 * x.1 + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul hlv (by omega)
  have hmax := max_le_max hev hm
  have : max N (N * (2 * N + 1)) ≤ N * (2 * N + 1) + N := max_le (by omega) (by omega)
  nlinarith

@[fun_prop]
theorem elim_polyTime' {p k : γ → ℕ} {vs : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encVec)) :
    ComputableInPolyTime (fun x => elim (p x) (k x) (vs x)) enc encState :=
  elim_polyTime.comp (g := fun x => (p x, k x, vs x)) (hp.prod (hk.prod hvs))

/-! ### Conversions -/

theorem entry_polyTime : ComputableInPolyTime
    (fun x : ℕ × FMat × ℕ × ℕ => entry x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encFMat (encPair encUnary encUnary))) encUnary := by
  unfold entry
  fun_prop

@[fun_prop]
theorem entry_polyTime' {p i j : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => entry (p x) (A x) (i x) (j x)) enc encUnary :=
  entry_polyTime.comp (g := fun x => (p x, A x, i x, j x)) (hp.prod (hA.prod (hi.prod hj)))

theorem vecN_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec => vecN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encVec := by
  unfold vecN
  fun_prop

@[fun_prop]
theorem vecN_polyTime' {p n : γ → ℕ} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => vecN (p x) (n x) (v x)) enc encVec :=
  vecN_polyTime.comp (g := fun x => (p x, n x, v x)) (hp.prod (hn.prod hv))

theorem toFVec_polyTime : ComputableInPolyTime toFVec encVec encFVec := by
  unfold toFVec
  polytime

@[fun_prop]
theorem toFVec_polyTime' {v : γ → List ℕ} (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun x => toFVec (v x)) enc encFVec :=
  toFVec_polyTime.comp hv

theorem augCol_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × ℕ => augCol x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encUnary))))
    encVec := by
  unfold augCol
  polytime

@[fun_prop]
theorem augCol_polyTime' {p n m j : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => augCol (p x) (n x) (m x) (A x) (j x)) enc encVec :=
  augCol_polyTime.comp (g := fun x => (p x, n x, m x, A x, j x))
    (hp.prod (hn.prod (hm.prod (hA.prod hj))))

theorem elimCols_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => elimCols x.1 x.2.1 x.2.2.1 x.2.2.2)
    encMatIn encState := by
  unfold elimCols
  polytime

@[fun_prop]
theorem elimCols_polyTime' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => elimCols (p x) (n x) (m x) (A x)) enc encState :=
  elimCols_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

end Elimination

/-! ### The operations -/

theorem rank_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => rank x.1 x.2.1 x.2.2.1 x.2.2.2) encMatIn encUnary := by
  unfold rank
  polytime

theorem kernel_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => kernel x.1 x.2.1 x.2.2.1 x.2.2.2) encMatIn (encList encFVec) := by
  unfold kernel
  polytime

theorem solve_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat) × FVec => solve x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encMatIn encFVec) (encOption encFVec) := by
  unfold solve
  fun_prop

theorem memSpan_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × FVec => memSpan x.1 x.2.1 x.2.2.1 x.2.2.2) encSpanIn encBool := by
  unfold memSpan
  polytime

theorem spanBasis_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => spanBasis x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encFVec) := by
  unfold spanBasis
  polytime

end FpLA

end GroupIso
