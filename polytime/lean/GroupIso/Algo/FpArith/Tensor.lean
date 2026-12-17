import GroupIso.Algo.FpArith.Arith
import GroupIso.Prelim.TensorMatrixValues
import Mathlib.FieldTheory.Finite.Basic

/-!
# The matrix of a tensor module, from the factor matrices

`def:tensor-module` and `prelim:representations-groups-algebras`: the action of an element on a tensor
module `Z_B` is the block-diagonal sum, over the components, of the Kronecker products of the
factor matrices; a dual factor `V^*` uses the inverse transpose. This file computes that matrix
(`tensorMatP`) from listed factor matrices and their inverses. Frobenius twists are
trivial over the prime field, including in the decoding theorem.

The entries are computed one by one, without forming the intermediate Kronecker products:

* `compEntry`: the entry `(i, j)` of a component, by peeling the digits of `i` and `j` from the
  last factor to the first (`kron A B` has entry `A[i / b][j / b] · B[i % b][j % b]`);
* `capDim`: the dimension of a component, capped at `D + 1`, so that no product of dimensions
  exceeds the size of the input on invalid instances;
* `shapeEntry`: the entry `(i, j)` of the block-diagonal sum, by a walk over the components.

Shapes are in tuple form: a factor is `(idx, dual, twist)`. Twists are ignored.

`decMat_tensorMatP` identifies the result with `shapeMat` (`Prelim/TensorModule.lean`), when the
listed dimension `D` is the dimension of the tensor module.
-/

namespace GroupIso.FpArith

open GroupIso.GroupIsoSec.CohomAlg Matrix

/-! ### Definitions -/

/-- The entry `(a, b)` of the matrix of the factor `f = (idx, dual, twist)`: from `as[idx]`, or
from the transpose of `ais[idx]` for a dual factor; `0` outside the range. -/
def facEntry (p : ℕ) (dims : List ℕ) (as ais : List FMat) (f : ℕ × Bool × ℕ) (a b : ℕ) : ℕ :=
  if a < dims.getD f.1 0 ∧ b < dims.getD f.1 0 then
    (if f.2.1 then md p (elt (ais.getD f.1 []) b a) else md p (elt (as.getD f.1 []) a b))
  else 0

/-- One step of `compEntry`: the factor `f` takes the last digits of `i` and `j`. -/
def compStep (p : ℕ) (dims : List ℕ) (as ais : List FMat) (st : ℕ × ℕ × ℕ)
    (f : ℕ × Bool × ℕ) : ℕ × ℕ × ℕ :=
  (st.1 / dims.getD f.1 0, st.2.1 / dims.getD f.1 0,
    md p (st.2.2 * facEntry p dims as ais f (st.1 % dims.getD f.1 0) (st.2.1 % dims.getD f.1 0)))

/-- The entry `(i, j)` of the Kronecker product of the factor matrices of a component. -/
def compEntry (p : ℕ) (dims : List ℕ) (as ais : List FMat) (c : List (ℕ × Bool × ℕ))
    (i j : ℕ) : ℕ :=
  (c.reverse.foldl (compStep p dims as ais) (i, j, md p 1)).2.2

/-- The dimension of a component, capped at `D + 1`. -/
def capDim (D : ℕ) (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ :=
  c.foldl (fun acc f => min (acc * dims.getD f.1 0) (D + 1)) 1

/-- One step of `shapeEntry`: the component `c` occupies the block from the offset `st.1`. -/
def shapeStep (p D : ℕ) (dims : List ℕ) (as ais : List FMat) (i j : ℕ) (st : ℕ × ℕ)
    (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ :=
  (st.1 + capDim D dims c,
    if st.1 ≤ i ∧ i < st.1 + capDim D dims c ∧ st.1 ≤ j ∧ j < st.1 + capDim D dims c then
      compEntry p dims as ais c (i - st.1) (j - st.1) else st.2)

/-- The entry `(i, j)` of the matrix of the tensor module. -/
def shapeEntry (p D : ℕ) (dims : List ℕ) (as ais : List FMat)
    (shape : List (List (ℕ × Bool × ℕ))) (i j : ℕ) : ℕ :=
  (shape.foldl (shapeStep p D dims as ais i j) (0, 0)).2

/-- The `D × D` matrix of the tensor module with the given shape, factor matrices `as` and their
inverses `ais`. -/
def tensorMatP (p D : ℕ) (dims : List ℕ) (as ais : List FMat)
    (shape : List (List (ℕ × Bool × ℕ))) : FMat :=
  (List.range D).map fun i => (List.range D).map fun j => [shapeEntry p D dims as ais shape i j]

/-- A factor in tuple form. -/
def toT (f : Factor) : ℕ × Bool × ℕ := (f.idx, f.dual, f.twist)

/-- A shape in tuple form. -/
def shapeT (Z : TensorShape) : List (List (ℕ × Bool × ℕ)) := Z.map (List.map toT)

/-! ### Correctness -/

section Spec

variable {p : ℕ} [hp : Fact p.Prime] {dims : List ℕ} {as ais : List FMat}
  {M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}

/-- The matrices `as` and `ais` decode to `M k` and its inverse. -/
def FacOK (p : ℕ) (dims : List ℕ) (as ais : List FMat)
    (M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)) : Prop :=
  ∀ k, decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (as.getD k []) = M k ∧
    decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (ais.getD k []) = (M k)⁻¹

theorem mv_factorMat_nondual (d : ℕ → ℕ) (N : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (i l l' : ℕ) : mv (factorMat p d N ⟨i, false, 0⟩) l l' = mv (N i) l l' := by
  simp only [factorMat, pow_zero, pow_one]
  rfl

omit hp in
theorem facEntry_toT (f : Factor) (a b : ℕ) :
    facEntry p dims as ais (toT f) a b =
      if a < dims.getD f.idx 0 ∧ b < dims.getD f.idx 0 then
        (if f.dual then md p (elt (ais.getD f.idx []) b a) else md p (elt (as.getD f.idx []) a b))
      else 0 := rfl

/-- Over `F_p` the Frobenius twist is trivial: the factor matrix does not depend on the twist. -/
theorem factorMat_twist (d : ℕ → ℕ) (N : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (i : ℕ) (b : Bool) (t : ℕ) : factorMat p d N ⟨i, b, t⟩ = factorMat p d N ⟨i, b, 0⟩ := by
  have e : (N i).map (· ^ (p ^ t)) = (N i).map (· ^ (p ^ 0)) := by
    ext a c
    simp only [Matrix.map_apply, pow_zero, pow_one, ZMod.pow_card_pow]
  simp only [factorMat, e]

theorem facEntry_cast (hM : FacOK p dims as ais M) (f : Factor) (a b : ℕ) :
    ((facEntry p dims as ais (toT f) a b : ℕ) : ZMod p) =
      mv (factorMat p (fun k => dims.getD k 0) M f) a b := by
  rw [facEntry_toT]
  obtain ⟨idx, dual, twist⟩ := f
  rw [factorMat_twist]
  by_cases hab : a < dims.getD idx 0 ∧ b < dims.getD idx 0
  · rw [ite_eq_left hab]
    cases dual
    · rw [mv_factorMat_nondual, ← (hM idx).1]
      simp only [Bool.false_eq_true, ite_false, cast_md]
      rw [show mv (decMat (decFp p) (dims.getD idx 0) (dims.getD idx 0) (as.getD idx [])) a b =
          decMat (decFp p) (dims.getD idx 0) (dims.getD idx 0) (as.getD idx [])
            ⟨a, hab.1⟩ ⟨b, hab.2⟩ from by unfold mv; exact dite_eq_left hab]
      rfl
    · rw [mv_factorMat_dual, ← (hM idx).2]
      simp only [ite_true, cast_md]
      rw [show mv (decMat (decFp p) (dims.getD idx 0) (dims.getD idx 0) (ais.getD idx [])) b a =
          decMat (decFp p) (dims.getD idx 0) (dims.getD idx 0) (ais.getD idx [])
            ⟨b, hab.2⟩ ⟨a, hab.1⟩ from by unfold mv; exact dite_eq_left ⟨hab.2, hab.1⟩]
      rfl
  · rw [ite_eq_right hab, Nat.cast_zero]
    rcases not_and_or.1 hab with h | h
    · exact (mv_of_le_left _ _ (Nat.le_of_not_lt h)).symm
    · exact (mv_of_le_right _ _ (Nat.le_of_not_lt h)).symm

/-- The run of `compStep` over a component: the quotients of `i`, `j` by the dimension, and the
entry at the remainders. -/
theorem compFold_spec (hM : FacOK p dims as ais M) (c : Component) (i j acc : ℕ) :
    let st := (c.map toT).reverse.foldl (compStep p dims as ais) (i, j, acc)
    st.1 = i / compDim (fun k => dims.getD k 0) c ∧
      st.2.1 = j / compDim (fun k => dims.getD k 0) c ∧
      ((st.2.2 : ℕ) : ZMod p) = acc * mv (compMat p (fun k => dims.getD k 0) M c)
        (i % compDim (fun k => dims.getD k 0) c) (j % compDim (fun k => dims.getD k 0) c) := by
  induction c generalizing i j acc with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.foldl_nil, compDim, List.prod_nil,
      Nat.div_one, Nat.mod_one, true_and]
    show (acc : ZMod p) = acc * mv (1 : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 0
    rw [mv_one_one]; simp
  | cons f c ih =>
    obtain ⟨h1, h2, h3⟩ := ih i j acc
    simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at h1 h2 h3 ⊢
    set st := (c.map toT).reverse.foldl (compStep p dims as ais) (i, j, acc)
    set b := compDim (fun k => dims.getD k 0) c
    set df := dims.getD f.idx 0
    have hdim : compDim (fun k => dims.getD k 0) (f :: c) = b * df := by
      rw [compDim_cons, Nat.mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · show st.1 / df = _
      rw [h1, hdim, Nat.div_div_eq_div_mul]
    · show st.2.1 / df = _
      rw [h2, hdim, Nat.div_div_eq_div_mul]
    · show ((md p (st.2.2 * facEntry p dims as ais (toT f) (st.1 % df) (st.2.1 % df)) : ℕ) :
        ZMod p) = _
      rw [cast_md, Nat.cast_mul, h3, facEntry_cast hM f, h1, h2]
      show _ = (acc : ZMod p) * mv (kron (factorMat p (fun k => dims.getD k 0) M f)
        (compMat p (fun k => dims.getD k 0) M c)) (i % (df * b)) (j % (df * b))
      rw [mv_kron, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod,
        Nat.mod_mul_left_mod]
      ring

/-- `compEntry` is the entry of the component matrix. -/
theorem compEntry_cast (hM : FacOK p dims as ais M) (c : Component) {i j : ℕ} (hi : i < compDim (fun k => dims.getD k 0) c)
    (hj : j < compDim (fun k => dims.getD k 0) c) :
    ((compEntry p dims as ais (c.map toT) i j : ℕ) : ZMod p) =
      mv (compMat p (fun k => dims.getD k 0) M c) i j := by
  obtain ⟨-, -, h⟩ := compFold_spec hM c i j (md p 1)
  rw [compEntry, h, cast_md, Nat.cast_one, one_mul, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

theorem capFold_eq (D : ℕ) (g : ℕ × Bool × ℕ → ℕ) (l : List (ℕ × Bool × ℕ)) :
    ∀ a, a ≤ D + 1 → l.foldl (fun acc f => min (acc * g f) (D + 1)) a =
      min (a * (l.map g).prod) (D + 1) := by
  induction l with
  | nil => intro a ha; simp [ha]
  | cons x l ih =>
    intro a ha
    rw [List.foldl_cons, ih _ (min_le_right _ _), List.map_cons, List.prod_cons]
    by_cases h : a * g x ≤ D + 1
    · rw [min_eq_left h, Nat.mul_assoc]
    · rw [min_eq_right (Nat.le_of_not_le h)]
      rcases Nat.eq_zero_or_pos (l.map g).prod with h0 | h0
      · simp [h0]
      · rw [min_eq_right (Nat.le_mul_of_pos_right _ h0), min_eq_right]
        rw [← Nat.mul_assoc]
        exact (Nat.le_of_not_le h).trans (Nat.le_mul_of_pos_right _ h0)

theorem capDim_eq (D : ℕ) (c : Component) :
    capDim D dims (c.map toT) = min (compDim (fun k => dims.getD k 0) c) (D + 1) := by
  rw [capDim, capFold_eq D (fun f => dims.getD f.1 0) _ 1 (by omega), one_mul, List.map_map]
  rfl

omit hp in
theorem shapeFold_left (D : ℕ) (i j : ℕ) (Z : List (List (ℕ × Bool × ℕ))) :
    ∀ o v, (i < o ∨ j < o) → (Z.foldl (shapeStep p D dims as ais i j) (o, v)).2 = v := by
  induction Z with
  | nil => intro o v _; rfl
  | cons c Z ih =>
    intro o v h
    rw [List.foldl_cons, shapeStep]
    rw [ih _ _ (by omega), ite_eq_right (by omega)]

theorem shapeFold_spec (hM : FacOK p dims as ais M) (D : ℕ) (Z : TensorShape)
    (hD : ∀ c ∈ Z, compDim (fun k => dims.getD k 0) c ≤ D) (i j : ℕ) :
    ∀ o, o ≤ i → o ≤ j →
      (((shapeT Z).foldl (shapeStep p D dims as ais i j) (o, 0)).2 : ZMod p) =
        mv (shapeMat p (fun k => dims.getD k 0) M Z) (i - o) (j - o) := by
  induction Z with
  | nil =>
    intro o _ _
    show ((0 : ℕ) : ZMod p) = mv (1 : Matrix (Fin 0) (Fin 0) (ZMod p)) _ _
    rw [mv_of_le_left _ _ (Nat.zero_le _), Nat.cast_zero]
  | cons c Z ih =>
    intro o hoi hoj
    have hcap : capDim D dims (c.map toT) = compDim (fun k => dims.getD k 0) c := by
      rw [capDim_eq, min_eq_left ((hD c (List.mem_cons_self ..)).trans (Nat.le_succ D))]
    simp only [shapeT, List.map_cons, List.foldl_cons] at ih ⊢
    rw [shapeStep, hcap]
    set a := compDim (fun k => dims.getD k 0) c
    show _ = mv (blockSum (compMat p (fun k => dims.getD k 0) M c)
      (shapeMat p (fun k => dims.getD k 0) M Z)) _ _
    rw [mv_blockSum]
    by_cases hi : i - o < a <;> by_cases hj : j - o < a
    · rw [ite_eq_left (by omega), shapeFold_left D i j _ _ _ (by omega), ite_eq_left hi, ite_eq_left hj,
        compEntry_cast hM c hi hj]
    · rw [ite_eq_right (by omega), shapeFold_left D i j _ _ _ (by omega), ite_eq_left hi, ite_eq_right hj,
        Nat.cast_zero]
    · rw [ite_eq_right (by omega), shapeFold_left D i j _ _ _ (by omega), ite_eq_right hi, ite_eq_left hj,
        Nat.cast_zero]
    · rw [ite_eq_right (by omega), ite_eq_right hi, ite_eq_right hj,
        ih (fun c' hc' => hD c' (List.mem_cons_of_mem _ hc')) (o + a) (by omega) (by omega),
        Nat.sub_sub, Nat.sub_sub]

theorem compDim_le_shapeDim (d : ℕ → ℕ) (Z : TensorShape) :
    ∀ c ∈ Z, compDim d c ≤ shapeDim d Z := by
  induction Z with
  | nil => intro c hc; simp at hc
  | cons c' Z ih =>
    intro c hc
    simp only [shapeDim, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Nat.le_add_right _ _
    · exact (ih c hc).trans (Nat.le_add_left _ _)

/-- **The matrix of the tensor module.** If the listed dimension is that of the tensor module and
`as`, `ais` decode to the factor matrices and their inverses, then `tensorMatP` decodes to
`shapeMat`. -/
theorem decMat_tensorMatP (hM : FacOK p dims as ais M) (Z : TensorShape) :
    decMat (decFp p) (shapeDim (fun k => dims.getD k 0) Z) (shapeDim (fun k => dims.getD k 0) Z)
        (tensorMatP p (shapeDim (fun k => dims.getD k 0) Z) dims as ais (shapeT Z)) =
      shapeMat p (fun k => dims.getD k 0) M Z := by
  ext i j
  simp only [decMat, tensorMatP]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton, shapeEntry,
    shapeFold_spec hM _ Z (compDim_le_shapeDim _ Z) i j 0 (Nat.zero_le _) (Nat.zero_le _),
    Nat.sub_zero, Nat.sub_zero, mv_fin]

end Spec

end GroupIso.FpArith
