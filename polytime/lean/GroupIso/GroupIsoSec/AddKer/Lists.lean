import GroupIso.GroupIsoSec.AddKer.Alg
import GroupIso.GroupIsoSec.SmallSubset.Perm
import GroupIso.Algo.FqLinAlg.Spec

/-!
# `struct:additive-kernel`: the list-level facts

Correctness of the list-level pieces of the algorithm (`Alg.lean`):

* `permRep_mulN`, `permRep_invN`, `permRep_powN`, `permRep_prodN`, `permRep_commN`,
  `permRep_wordN`: the products, inverses, powers, commutators and words of listed
  permutations list the corresponding permutations.
* `selVecs_linearIndependent`, `selVecs_span`: the selected vectors form a basis of the span of
  all vectors (Gaussian elimination, `prelim:homomorphism-kernels`).
* `coefK_spec`: `coefK` solves `v = Σ_i c_i B_i` when `v` lies in the span of the `B_i`.
-/

namespace GroupIso.GroupIsoSec.AddKer

open Equiv Matrix GroupIso.GroupIsoSec.SmallSubsetAlg

/-! ### Lists -/

theorem getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) (d : β) {i : ℕ}
    (hi : i < l.length) : (l.map f).getD i d = f l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem getD_map_eq {α β : Type*} (l : List α) (f : α → β) (a : α) (d : β) (hd : f a = d)
    (i : ℕ) : (l.map f).getD i d = f (l.getD i a) := by
  by_cases hi : i < l.length
  · rw [getD_map_of_lt _ _ _ hi, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (not_lt.1 hi), hd]

/-! ### Listed permutations -/

section Perm

variable {n : ℕ}

theorem permRep_mulN {p q : List ℕ} {σ τ : Perm (Fin n)} (hp : PermRep n p σ)
    (hq : PermRep n q τ) : PermRep n (mulN n p q) (σ * τ) := by
  have h := permRep_mulL hp hq
  rw [mulN, normL_eq h]
  exact h

theorem permRep_invN {p : List ℕ} {σ : Perm (Fin n)} (hp : PermRep n p σ) :
    PermRep n (invN n p) σ⁻¹ := by
  have h := permRep_invL hp
  rw [invN, normL_eq h]
  exact h

theorem permRep_powN {l : List ℕ} {σ : Perm (Fin n)} (hl : PermRep n l σ) (k : ℕ) :
    PermRep n (powN n l k) (σ ^ k) := by
  induction k with
  | zero => exact permRep_range
  | succ k ih =>
    rw [powN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact permRep_mulN ih hl

theorem permRep_foldl_mulN {ls : List (List ℕ)} {hs : List (Perm (Fin n))}
    (h : List.Forall₂ (PermRep n) ls hs) {init : List ℕ} {σ : Perm (Fin n)}
    (hinit : PermRep n init σ) :
    PermRep n (ls.foldl (fun acc q => mulN n acc q) init) (σ * hs.prod) := by
  induction h generalizing init σ with
  | nil => simpa using hinit
  | cons hq _ ih =>
    rw [List.foldl_cons, List.prod_cons, ← mul_assoc]
    exact ih (permRep_mulN hinit hq)

theorem permRep_prodN {ls : List (List ℕ)} {hs : List (Perm (Fin n))}
    (h : List.Forall₂ (PermRep n) ls hs) : PermRep n (prodN n ls) hs.prod := by
  have := permRep_foldl_mulN h (permRep_range (n := n))
  rwa [one_mul] at this

theorem permRep_commN {p q : List ℕ} {σ τ : Perm (Fin n)} (hp : PermRep n p σ)
    (hq : PermRep n q τ) : PermRep n (commN n p q) (σ * τ * (τ * σ)⁻¹) :=
  permRep_mulN (permRep_mulN hp hq) (permRep_invN (permRep_mulN hq hp))

theorem permRep_wordN {hs : List (List ℕ)} {f : ℕ → Perm (Fin n)}
    (h : ∀ i < hs.length, PermRep n (hs.getD i []) (f i)) (cs : List ℕ) :
    PermRep n (wordN n hs cs)
      ((List.range hs.length).map fun i => f i ^ cs.getD i 0).prod := by
  refine permRep_prodN ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun i hi => ?_
  exact permRep_powN (h i (List.mem_range.1 hi)) _

end Perm

/-! ### The selected basis -/

section Select

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

/-- The selected vectors. -/
def selVecs (p n : ℕ) (vs : List FVec) : List FVec := (selIdx p n vs).map fun k => vs.getD k []

omit [Fact p.Prime] in
theorem selIdx_cons (n : ℕ) (v : FVec) (vs : List FVec) :
    selIdx p n (v :: vs) =
      (if FpLA.memSpan p n vs v then [] else [0]) ++ (selIdx p n vs).map (· + 1) := by
  unfold selIdx
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, Function.comp_def,
    List.getD_cons_succ]
  cases FpLA.memSpan p n vs v <;> simp

omit [Fact p.Prime] in
theorem selVecs_cons (n : ℕ) (v : FVec) (vs : List FVec) :
    selVecs p n (v :: vs) =
      (if FpLA.memSpan p n vs v then [] else [v]) ++ selVecs p n vs := by
  rw [selVecs, selIdx_cons, List.map_append, List.map_map]
  split_ifs <;> simp [selVecs, Function.comp_def]

omit [Fact p.Prime] in
theorem mem_selIdx {n : ℕ} {vs : List FVec} {k : ℕ} (hk : k ∈ selIdx p n vs) : k < vs.length := by
  simp only [selIdx, List.mem_filter, List.mem_range] at hk
  exact hk.1

theorem selVecs_span (n : ℕ) (vs : List FVec) :
    spanVecs (decFp p) n (selVecs p n vs) = spanVecs (decFp p) n vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [selVecs_cons]
    split_ifs with h
    · rw [List.nil_append, ih, FqLA.spanVecs_cons, sup_eq_right.mpr
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ((FpLA.memSpan_iff n vs v).mp h))]
    · rw [List.singleton_append, FqLA.spanVecs_cons, FqLA.spanVecs_cons, ih]

theorem selVecs_linearIndependent (n : ℕ) (vs : List FVec) :
    LinearIndependent (ZMod p) fun i : Fin (selVecs p n vs).length =>
      V[n] (selVecs p n vs)[i] := by
  induction vs with
  | nil =>
    have : IsEmpty (Fin (selVecs p n ([] : List FVec)).length) := by
      rw [show selVecs p n ([] : List FVec) = [] from rfl]; exact Fin.isEmpty'
    exact linearIndependent_empty_type
  | cons v vs ih =>
    have key : ∀ L : List FVec, L = selVecs p n (v :: vs) →
        LinearIndependent (ZMod p) fun i : Fin L.length => V[n] L[i] := by
      intro L hL
      rw [selVecs_cons] at hL
      split_ifs at hL with h
      · subst hL; simpa using ih
      · subst hL
        rw [List.singleton_append, FqLA.linearIndependent_cons_iff (decVec (decFp p) n),
          FqLA.span_range_eq_spanVecs, selVecs_span, ← FpLA.memSpan_iff]
        exact ⟨ih, by simpa using h⟩
    exact key _ rfl

end Select

/-! ### Coefficients -/

section Coef

variable {p : ℕ} [Fact p.Prime]

theorem decMat_colMat_mulVec (n : ℕ) (B : List FVec) (x : Fin B.length → ZMod p) :
    decMat (decFp p) n B.length (colMat n B) *ᵥ x =
      ∑ i : Fin B.length, x i • decVec (decFp p) n B[i] := by
  funext r
  rw [Finset.sum_apply]
  show ∑ i : Fin B.length, decFp p (((colMat n B).getD r []).getD i []) * x i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [colMat, getD_map_of_lt _ _ _ (by simp), List.getElem_range,
    getD_map_of_lt _ _ _ i.isLt, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- **`coefK` solves `v = Σ_i c_i B_i`** when `v` is in the span of the `B_i`. -/
theorem coefK_spec (n : ℕ) (B : List FVec) (v : FVec)
    (hv : decVec (decFp p) n v ∈ spanVecs (decFp p) n B) :
    ∑ i : Fin B.length, (((coefK p n B v).getD i 0 : ℕ) : ZMod p) •
      decVec (decFp p) n B[i] = decVec (decFp p) n v := by
  rw [← FqLA.span_range_eq_spanVecs, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨y, hy⟩ := hv
  have hsolve : ∃ x, FpLA.solve p n B.length (colMat n B) v = some x := by
    cases h : FpLA.solve p n B.length (colMat n B) v with
    | some x => exact ⟨x, rfl⟩
    | none =>
      exact absurd ⟨y, by rw [decMat_colMat_mulVec, hy]⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 h)
  obtain ⟨x, hx⟩ := hsolve
  obtain ⟨h1, -⟩ := FpLA.solve_some hx
  rw [decMat_colMat_mulVec] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefK, hx, Option.getD_some, getD_map_eq x _ [] 0 rfl]
  rfl

end Coef

end GroupIso.GroupIsoSec.AddKer
