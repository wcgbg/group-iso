import GroupIso.GroupIsoSec.Layer.Table
import GroupIso.Repr.CayleyPolyTime

/-!
# Subgroup computations on a Cayley table: polynomial time

The computations of `Layer/Table.lean` run in time polynomial in the encoded table (`group:characteristic-selection`: "All closure and commutator calculations use polynomially many table operations").

The loops are `n`-fold iterations whose states are filters of `List.range n`, or table entries,
so every state is bounded by a polynomial in the encoded table (`length_encList_filter_range`,
`mulD_le`).
-/

namespace GroupIso.Layer

open Turing.MultiTapeTM CayleyTable

/-- Lists of naturals, in unary. -/
abbrev encL : List ℕ ↪ List Bool := encList encUnary

/-! ### Size bounds -/

theorem length_le_encTable (T : CayleyTable) : T.length ≤ (encTable T).length := by
  rw [length_encList]
  induction T with
  | nil => simp
  | cons a T ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem length_encList_filter_range (n : ℕ) (p : ℕ → Bool) :
    (encL ((List.range n).filter p)).length ≤ n * (2 * n + 1) := by
  refine (length_encList_sublist _ List.filter_sublist).trans ?_
  refine (length_encList_le encUnary _ (b := n) fun a ha => ?_).trans ?_
  · simp only [List.mem_range] at ha; simp only [encUnary_apply, List.length_replicate]; omega
  · simp

theorem length_encList_filter_range_le {T : CayleyTable} (p : ℕ → Bool) :
    (encL ((List.range T.length).filter p)).length ≤
      (encTable T).length * (2 * (encTable T).length + 1) := by
  have := length_le_encTable T
  exact (length_encList_filter_range _ p).trans (Nat.mul_le_mul this (by omega))

/-- Table entries are bounded by the encoded table. -/
theorem mulD_le (T : CayleyTable) (a b : ℕ) : T.mulD a b ≤ (encTable T).length := by
  unfold mulD
  rcases Nat.lt_or_ge a T.length with ha | ha
  · rw [List.getD_eq_getElem _ _ ha]
    rcases Nat.lt_or_ge b T[a].length with hb | hb
    · rw [List.getD_eq_getElem _ _ hb]
      have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encL) T[a] _
        (List.getElem_mem hb)
      have h2 := SizedListEncoding.length_elem_le (encA := encL) (encL := encTable) T _
        (List.getElem_mem ha)
      simp only [encUnary_apply, List.length_replicate] at h1
      omega
    · rw [List.getD_eq_default _ _ hb]; exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ ha, List.getD_nil]; exact Nat.zero_le _

theorem idElt_le (T : CayleyTable) : idElt T ≤ (encTable T).length := by
  unfold idElt
  have := length_le_encTable T
  cases h : (List.range T.length).filter fun e =>
      (List.range T.length).all fun a => T.mulD e a == a && T.mulD a e == a with
  | nil => simp
  | cons x t =>
    have hx : x ∈ List.range T.length := (List.mem_filter.1 (h ▸ List.mem_cons_self)).1
    simp only [List.headD_cons]
    rw [List.mem_range] at hx
    omega

section Certificates

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Elements -/

theorem idElt_polyTime : ComputableInPolyTime idElt encTable encUnary := by
  unfold idElt; polytime

@[fun_prop] theorem idElt_polyTime' {T : γ → CayleyTable}
    (hT : ComputableInPolyTime T enc encTable) :
    ComputableInPolyTime (fun x => idElt (T x)) enc encUnary := idElt_polyTime.comp hT

theorem invElt_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => invElt x.1 x.2)
    (encPair encTable encUnary) encUnary := by
  unfold invElt; polytime

@[fun_prop] theorem invElt_polyTime' {T : γ → CayleyTable} {a : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => invElt (T x) (a x)) enc encUnary :=
  invElt_polyTime.comp (g := fun x => (T x, a x)) (hT.prod ha)

theorem powL_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ => powL x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encUnary encUnary)) encUnary := by
  unfold powL
  refine ComputableInPolyTime.iterateWith (par := fun x : CayleyTable × ℕ × ℕ => (x.1, x.2.1))
    (count := fun x => x.2.2) (step := fun p y => p.1.mulD y p.2) (init := fun x => idElt x.1)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (bound := fun x => (encTable x.1).length) ?_ ?_
  · refine PolyBounded.of_forall_le 1 1 fun x => ?_
    have := length_le_encPair_left encTable (encPair encUnary encUnary) x
    simp only [pow_one, one_mul]; omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    rcases i with _ | i
    · exact idElt_le x.1
    · rw [Function.iterate_succ_apply']; exact mulD_le _ _ _

@[fun_prop] theorem powL_polyTime' {T : γ → CayleyTable} {a k : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (ha : ComputableInPolyTime a enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => powL (T x) (a x) (k x)) enc encUnary :=
  powL_polyTime.comp (g := fun x => (T x, a x, k x)) (hT.prod (ha.prod hk))

theorem minFacL_polyTime : ComputableInPolyTime minFacL encUnary encUnary := by
  unfold minFacL; polytime

@[fun_prop] theorem minFacL_polyTime' {m : γ → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => minFacL (m x)) enc encUnary := minFacL_polyTime.comp hm

/-! ### Closure -/

theorem closeStep_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => closeStep x.1 x.2) (encPair encTable encL) encL := by
  unfold closeStep; polytime

theorem closeInit_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => closeInit x.1 x.2) (encPair encTable encL) encL := by
  unfold closeInit; polytime

/-- A polynomial bound in the encoded table, for the states of the loops. -/
theorem polyBounded_table {δ : Type} {encD : δ ↪ List Bool} :
    PolyBounded (fun x : CayleyTable × δ => (encPair encTable encD x).length)
      (fun x => (encTable x.1).length * (2 * (encTable x.1).length + 1)) := by
  refine PolyBounded.of_forall_le 3 2 fun x => ?_
  have := length_le_encPair_left encTable encD x
  set N := (encPair encTable encD x).length
  calc (encTable x.1).length * (2 * (encTable x.1).length + 1) ≤ N * (2 * N + 1) :=
        Nat.mul_le_mul this (by omega)
    _ ≤ 3 * (N + 1) ^ 2 := by nlinarith

theorem genClosure_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => genClosure x.1 x.2) (encPair encTable encL) encL := by
  unfold genClosure
  refine ComputableInPolyTime.iterateWith (par := fun x : CayleyTable × List ℕ => x.1)
    (count := fun x => x.1.length) (step := closeStep) (init := fun x => closeInit x.1 x.2)
    (by polytime) (by polytime) closeInit_polyTime closeStep_polyTime
    (bound := fun x => (encTable x.1).length * (2 * (encTable x.1).length + 1))
    polyBounded_table ?_
  intro x i _
  rcases i with _ | i
  · exact length_encList_filter_range_le _
  · rw [Function.iterate_succ_apply']; exact length_encList_filter_range_le _

@[fun_prop] theorem genClosure_polyTime' {T : γ → CayleyTable} {S : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hS : ComputableInPolyTime S enc encL) :
    ComputableInPolyTime (fun x => genClosure (T x) (S x)) enc encL :=
  genClosure_polyTime.comp (g := fun x => (T x, S x)) (hT.prod hS)

theorem conjSet_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => conjSet x.1 x.2) (encPair encTable encL) encL := by
  unfold conjSet; polytime

@[fun_prop] theorem conjSet_polyTime' {T : γ → CayleyTable} {S : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hS : ComputableInPolyTime S enc encL) :
    ComputableInPolyTime (fun x => conjSet (T x) (S x)) enc encL :=
  conjSet_polyTime.comp (g := fun x => (T x, S x)) (hT.prod hS)

theorem normClosure_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => normClosure x.1 x.2) (encPair encTable encL) encL := by
  unfold normClosure; polytime

@[fun_prop] theorem normClosure_polyTime' {T : γ → CayleyTable} {S : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hS : ComputableInPolyTime S enc encL) :
    ComputableInPolyTime (fun x => normClosure (T x) (S x)) enc encL :=
  normClosure_polyTime.comp (g := fun x => (T x, S x)) (hT.prod hS)

theorem commSet_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => commSet x.1 x.2) (encPair encTable encL) encL := by
  unfold commSet commElt; polytime

@[fun_prop] theorem commSet_polyTime' {T : γ → CayleyTable} {S : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hS : ComputableInPolyTime S enc encL) :
    ComputableInPolyTime (fun x => commSet (T x) (S x)) enc encL :=
  commSet_polyTime.comp (g := fun x => (T x, S x)) (hT.prod hS)

theorem commSub_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => commSub x.1 x.2) (encPair encTable encL) encL := by
  unfold commSub; polytime

/-! ### The radical and `E(G)` -/

theorem dserL_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ × ℕ => dserL x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encL encUnary)) encL := by
  unfold dserL
  refine ComputableInPolyTime.iterateWith (par := fun x : CayleyTable × List ℕ × ℕ => x.1)
    (count := fun x => x.2.2) (step := commSub) (init := fun x => x.2.1)
    (by polytime) (by polytime) (by polytime) commSub_polyTime
    (bound := fun x => (encPair encTable (encPair encL encUnary) x).length +
      (encTable x.1).length * (2 * (encTable x.1).length + 1)) ?_ ?_
  · exact (PolyBounded.of_forall_le 1 1 fun x => by simp).add polyBounded_table
  · intro x i _
    rcases i with _ | i
    · have := (length_le_encPair_left encL encUnary x.2).trans
        (length_le_encPair_right encTable (encPair encL encUnary) x)
      simp only [Function.iterate_zero, id]; omega
    · rw [Function.iterate_succ_apply', commSub, genClosure]
      rcases x.1.length with _ | n
      · exact (length_encList_filter_range_le _).trans (Nat.le_add_left _ _)
      · rw [Function.iterate_succ_apply']
        exact (length_encList_filter_range_le _).trans (Nat.le_add_left _ _)

@[fun_prop] theorem dserL_polyTime' {T : γ → CayleyTable} {K : γ → List ℕ} {i : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hK : ComputableInPolyTime K enc encL)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => dserL (T x) (K x) (i x)) enc encL :=
  dserL_polyTime.comp (g := fun x => (T x, K x, i x)) (hT.prod (hK.prod hi))

theorem isSolvL_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => isSolvL x.1 x.2) (encPair encTable encL) encBool := by
  unfold isSolvL; polytime

@[fun_prop] theorem isSolvL_polyTime' {T : γ → CayleyTable} {K : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hK : ComputableInPolyTime K enc encL) :
    ComputableInPolyTime (fun x => isSolvL (T x) (K x)) enc encBool :=
  isSolvL_polyTime.comp (g := fun x => (T x, K x)) (hT.prod hK)

theorem sradL_polyTime : ComputableInPolyTime sradL encTable encL := by
  unfold sradL; polytime

@[fun_prop] theorem sradL_polyTime' {T : γ → CayleyTable}
    (hT : ComputableInPolyTime T enc encTable) :
    ComputableInPolyTime (fun x => sradL (T x)) enc encL := sradL_polyTime.comp hT

theorem lastIdxL_polyTime : ComputableInPolyTime lastIdxL encTable encUnary := by
  unfold lastIdxL; polytime

theorem lastDerL_polyTime : ComputableInPolyTime lastDerL encTable encL := by
  have := lastIdxL_polyTime
  unfold lastDerL; polytime

theorem eacharL_polyTime : ComputableInPolyTime eacharL encTable encL := by
  have := lastDerL_polyTime
  unfold eacharL; polytime

@[fun_prop] theorem eacharL_polyTime' {T : γ → CayleyTable}
    (hT : ComputableInPolyTime T enc encTable) :
    ComputableInPolyTime (fun x => eacharL (T x)) enc encL := eacharL_polyTime.comp hT

end Certificates

end GroupIso.Layer
