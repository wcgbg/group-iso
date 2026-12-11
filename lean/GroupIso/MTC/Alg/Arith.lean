import GroupIso.Algo.FqLinAlg.Spec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Arithmetic over `F_q` on lists

Field, vector and matrix arithmetic over `F_q = F_p[X]/(g)` (a presentation `F : FieldPres`,
`Repr/LinAlg.lean`), on the list representation of `prelim:notation`, as needed by the point
affine transporter algorithm (`prop:affine-transporter-flag`, `subsec:lifting`): products of
affine maps, their action on points, and inverses.

Every result is in *normal form* (`rd`): the reduced coordinates of `FqLA.red`, with every entry
capped by `p`. On a valid presentation the cap changes nothing; on every input it bounds the size
of the results, which the polynomial-time certificates of loops need.

* `addE`, `scaleE`, `mulE`: sum, scalar multiple and product of field elements. The product is
  Horner's rule `r ↦ θ r + c b` over the coefficients `c` of the first factor.
* `dotE`, `mulVecR`, `matMul`: dot products, matrix-vector and matrix products.
* `idMat`, `normMat`, `invMat`: identity, normal form, and the inverse of a square matrix, column
  by column with `FqLA.solve`.
* `affL`, `extL`: the `(D+1) × (D+1)` matrix `[[L, c], [0, 1]]` of an affine map `x ↦ L x + c`,
  and the point `(x, 1)`.

The decoding lemmas (`dec_mulE`, `decMat_matMul`, `decVec_mulVecR`, `decMat_invMat`,
`decMat_affL`, …) state the results against Mathlib, for a valid presentation. The semantic
affine matrices are `affMat` and `ext`.
-/

namespace GroupIso.MTC.Alg

open GroupIso.FqLA Matrix

variable (F : FieldPres)

/-! ### Definitions -/

/-- The normal form of a field element: the reduced form, with entries capped by `p`. -/
def rd (e : FElt) : FElt := (red F e).map fun a => min a F.p

/-- Coefficientwise sum of field elements. -/
def addE (a b : FElt) : FElt :=
  (List.range (max a.length b.length)).map fun k => a.getD k 0 + b.getD k 0

/-- Multiplication of the coefficients by a natural number. -/
def scaleE (c : ℕ) (b : FElt) : FElt := b.map fun x => c * x

/-- One step of Horner's rule for the product: `r ↦ θ r + c b`, in normal form. -/
def mulStep (b r : FElt) (c : ℕ) : FElt := rd F (addE (0 :: r) (scaleE c b))

/-- The product of field elements, by Horner's rule over the coefficients of `a`. -/
def mulE (a b : FElt) : FElt := a.reverse.foldl (mulStep F (rd F b)) (rd F [])

/-- One step of a dot product: add `x_i y_i`. -/
def dotStep (x y : FVec) (acc : FElt) (i : ℕ) : FElt :=
  rd F (addE acc (mulE F (x.getD i []) (y.getD i [])))

/-- The dot product of the first `n` entries. -/
def dotE (n : ℕ) (x y : FVec) : FElt := (List.range n).foldl (dotStep F x y) (rd F [])

/-- The entry `(i, j)` of a matrix. -/
def entry (A : FMat) (i j : ℕ) : FElt := (A.getD i []).getD j []

/-- The column `k` of an `n`-row matrix. -/
def colL (n k : ℕ) (B : FMat) : FVec := (List.range n).map fun j => entry B j k

/-- The product of `n × n` matrices. -/
def matMul (n : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun k => dotE F n (A.getD i []) (colL n k B)

/-- The product of an `r × c` matrix and a vector. -/
def mulVecR (r c : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range r).map fun i => dotE F c (A.getD i []) v

/-- The `n × n` matrix in normal form. -/
def normMat (n : ℕ) (A : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => rd F (entry A i j)

/-- The identity matrix. -/
def idMat (n : ℕ) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => rd F (if i = j then [1] else [])

/-- The unit vector `e_k`. -/
def unitV (n k : ℕ) : FVec := (List.range n).map fun i => if i = k then [1] else []

/-- The inverse of an `n × n` matrix: its column `k` solves `A x = e_k`. -/
def invMat (n : ℕ) (A : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun k =>
    rd F (((solve F n n A (unitV n k)).getD []).getD i [])

/-- The `(D+1) × (D+1)` matrix `[[L, c], [0, 1]]` of the affine map `x ↦ L x + c`. -/
def affL (D : ℕ) (L : FMat) (c : FVec) : FMat :=
  (List.range (D + 1)).map fun i => (List.range (D + 1)).map fun j =>
    rd F (if i < D then (if j < D then entry L i j else c.getD i [])
      else (if j < D then [] else [1]))

/-- The point `(x, 1)` of `F_q^{D+1}`. -/
def extL (D : ℕ) (x : FVec) : FVec :=
  (List.range (D + 1)).map fun i => if i < D then x.getD i [] else [1]

/-! ### Semantic affine matrices -/

section Affine

variable {K : Type*} [CommRing K] {D : ℕ}

/-- The matrix `[[L, c], [0, 1]]` of the affine map `x ↦ L x + c` of `K^D`. -/
def affMat (L : Matrix (Fin D) (Fin D) K) (c : Fin D → K) : Matrix (Fin (D + 1)) (Fin (D + 1)) K :=
  fun i j => if hi : (i : ℕ) < D then (if hj : (j : ℕ) < D then L ⟨i, hi⟩ ⟨j, hj⟩ else c ⟨i, hi⟩)
    else (if (j : ℕ) < D then 0 else 1)

/-- The point `(x, 1)`. -/
def ext (x : Fin D → K) : Fin (D + 1) → K := fun i => if hi : (i : ℕ) < D then x ⟨i, hi⟩ else 1

/-- The first `D` coordinates. -/
def pr (z : Fin (D + 1) → K) : Fin D → K := fun i => z ⟨i, by omega⟩

@[simp] theorem pr_ext (x : Fin D → K) : pr (ext x) = x := by
  funext i
  simp [pr, ext, i.2]

theorem sum_fin_succ_split (f : Fin (D + 1) → K) :
    ∑ k, f k = ∑ k : Fin D, f ⟨k, by omega⟩ + f ⟨D, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  rfl

theorem affMat_mul (L L' : Matrix (Fin D) (Fin D) K) (c c' : Fin D → K) :
    affMat L c * affMat L' c' = affMat (L * L') (L *ᵥ c' + c) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_succ_split]
  simp only [affMat, Fin.is_lt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Pi.add_apply]
  by_cases hi : (i : ℕ) < D <;> by_cases hj : (j : ℕ) < D <;> simp [hi, hj]

theorem affMat_mulVec_ext (L : Matrix (Fin D) (Fin D) K) (c x : Fin D → K) :
    affMat L c *ᵥ ext x = ext (L *ᵥ x + c) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_succ_split]
  simp only [affMat, ext, Fin.is_lt, ↓reduceDIte, lt_self_iff_false, Pi.add_apply,
    Matrix.mulVec, dotProduct]
  by_cases hi : (i : ℕ) < D <;> simp [hi]

theorem affMat_one_zero : affMat (1 : Matrix (Fin D) (Fin D) K) 0 = 1 := by
  ext i j
  simp only [affMat, Matrix.one_apply, Pi.zero_apply, Fin.ext_iff]
  by_cases hi : (i : ℕ) < D <;> by_cases hj : (j : ℕ) < D <;>
    simp only [hi, hj, ↓reduceDIte, ↓reduceIte] <;> split_ifs <;> first | rfl | omega

end Affine

/-! ### Decoding -/

section Decode

variable {F}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem rd_eq_red (hF : F.Valid) (e : FElt) : rd F e = red F e := by
  rw [rd]
  conv_rhs => rw [← List.map_id (red F e)]
  exact List.map_congr_left fun a ha => min_eq_left (lt_of_mem_red hF ha).le

theorem dec_rd (hF : F.Valid) (e : FElt) : F.dec (rd F e) = F.dec e := by
  rw [rd_eq_red hF, dec_red hF]

@[simp] theorem length_rd (e : FElt) : (rd F e).length = F.deg := by simp [rd]

theorem le_of_mem_rd {e : FElt} {a : ℕ} (ha : a ∈ rd F e) : a ≤ F.p := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact min_le_right _ _

theorem dec_addE (a b : FElt) : F.dec (addE a b) = F.dec a + F.dec b := by
  set N := max a.length b.length
  rw [dec_eq_sum_range (addE a b) (N := N) (by simp [addE, N]),
    dec_eq_sum_range a (N := N) (le_max_left _ _), dec_eq_sum_range b (N := N) (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [addE, getD_map_range _ _ _ (Finset.mem_range.1 hk), Nat.cast_add, add_mul]

theorem dec_scaleE (c : ℕ) (b : FElt) : F.dec (scaleE c b) = c * F.dec b := by
  rw [dec_eq_sum_range (scaleE c b) (N := b.length) (by simp [scaleE]),
    dec_eq_sum_range b le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < b.length := Finset.mem_range.1 hk
  rw [scaleE, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
    List.getD_eq_getElem _ _ hk', Nat.cast_mul, mul_assoc]

@[simp] theorem dec_rd_nil (hF : F.Valid) : F.dec (rd F []) = 0 := by
  rw [dec_rd hF, dec_nil]

theorem dec_mulStep (hF : F.Valid) (b r : FElt) (c : ℕ) :
    F.dec (mulStep F b r c) = θ * F.dec r + c * F.dec b := by
  rw [mulStep, dec_rd hF, dec_addE, dec_cons, dec_scaleE, Nat.cast_zero, zero_add]

theorem dec_foldl_mulStep (hF : F.Valid) (b : FElt) (a : FElt) (r : FElt) :
    F.dec (a.reverse.foldl (mulStep F b) r) = θ ^ a.length * F.dec r + F.dec a * F.dec b := by
  induction a generalizing r with
  | nil => simp
  | cons c a ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, dec_mulStep hF,
      ih, dec_cons, List.length_cons, pow_succ]
    ring

theorem dec_mulE (hF : F.Valid) (a b : FElt) : F.dec (mulE F a b) = F.dec a * F.dec b := by
  rw [mulE, dec_foldl_mulStep hF, dec_rd_nil hF, dec_rd hF, mul_zero, zero_add]

theorem dec_dotE (hF : F.Valid) (n : ℕ) (x y : FVec) :
    F.dec (dotE F n x y) = decVec F.dec n x ⬝ᵥ decVec F.dec n y := by
  have h : ∀ k ≤ n, F.dec ((List.range k).foldl (dotStep F x y) (rd F [])) =
      ∑ i ∈ Finset.range k, F.dec (x.getD i []) * F.dec (y.getD i []) := by
    intro k _
    induction k with
    | zero => simp [dec_rd_nil hF]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dotStep,
        dec_rd hF, dec_addE, ih (by omega), dec_mulE hF, Finset.sum_range_succ]
  rw [dotE, h n le_rfl, dotProduct, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem getD_getD_map_range {α : Type*} (n m : ℕ) (g : ℕ → ℕ → α) (d : α) {i j : ℕ}
    (hi : i < n) (hj : j < m) :
    (((List.range n).map fun i => (List.range m).map fun j => g i j).getD i []).getD j d =
      g i j := by
  rw [getD_map_range _ _ _ hi, getD_map_range _ _ _ hj]

theorem decMat_matMul (hF : F.Valid) (n : ℕ) (A B : FMat) :
    decMat F.dec n n (matMul F n A B) = decMat F.dec n n A * decMat F.dec n n B := by
  ext i k
  rw [decMat, matMul, getD_getD_map_range _ _ _ _ i.2 k.2, dec_dotE hF, Matrix.mul_apply,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [decVec, decMat, colL, entry, getD_map_range _ _ _ j.2]

theorem decVec_mulVecR (hF : F.Valid) (r c : ℕ) (A : FMat) (v : FVec) :
    decVec F.dec r (mulVecR F r c A v) = decMat F.dec r c A *ᵥ decVec F.dec c v := by
  funext i
  rw [decVec, mulVecR, getD_map_range _ _ _ i.2, dec_dotE hF, Matrix.mulVec]
  rfl

theorem decMat_normMat (hF : F.Valid) (n : ℕ) (A : FMat) :
    decMat F.dec n n (normMat F n A) = decMat F.dec n n A := by
  ext i j
  rw [decMat, normMat, getD_getD_map_range _ _ _ _ i.2 j.2, dec_rd hF]
  rfl

theorem dec_one : F.dec [1] = 1 := by
  rw [dec_cons, dec_nil]; simp

theorem decMat_idMat (hF : F.Valid) (n : ℕ) : decMat F.dec n n (idMat F n) = 1 := by
  ext i j
  rw [decMat, idMat, getD_getD_map_range _ _ _ _ i.2 j.2, dec_rd hF, Matrix.one_apply]
  by_cases h : i = j
  · rw [ite_eq_left (congrArg Fin.val h), ite_eq_left h, dec_one]
  · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h, dec_nil]

theorem decVec_unitV (n k : ℕ) (hk : k < n) :
    decVec F.dec n (unitV n k) = Pi.single ⟨k, hk⟩ 1 := by
  funext i
  rw [decVec, unitV, getD_map_range _ _ _ i.2]
  by_cases h : (i : ℕ) = k
  · rw [ite_eq_left h, dec_one, show i = ⟨k, hk⟩ from Fin.ext h, Pi.single_eq_same]
  · rw [ite_eq_right h, dec_nil, Pi.single_eq_of_ne (fun h' => h (congrArg Fin.val h'))]

/-- **The inverse.** If `A B = 1`, then `invMat A` decodes to `B`. -/
theorem decMat_invMat (hF : F.Valid) (n : ℕ) (A : FMat) {B : Matrix (Fin n) (Fin n) F.K}
    (hAB : decMat F.dec n n A * B = 1) : decMat F.dec n n (invMat F n A) = B := by
  have := Fact.mk hF.prime
  have hBA : B * decMat F.dec n n A = 1 := mul_eq_one_comm.1 hAB
  ext i k
  rw [decMat, invMat, getD_getD_map_range _ _ _ _ i.2 k.2, dec_rd hF]
  have hsol : ∃ x : Fin n → F.K, decMat F.dec n n A *ᵥ x = decVec F.dec n (unitV n k) :=
    ⟨B *ᵥ decVec F.dec n (unitV n k), by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
    (mt (solve_eq_none_iff hF n n A (unitV n k)).1 (not_not.2 hsol))
  rw [hx, Option.getD_some]
  have hAx := (solve_some hF hx).1
  have hxB : decVec F.dec n x = B *ᵥ decVec F.dec n (unitV n k) := by
    rw [← hAx, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have := congrFun hxB i
  rw [decVec_unitV n k k.2, Matrix.mulVec_single_one] at this
  simpa [decVec] using this

theorem decMat_affL (hF : F.Valid) (D : ℕ) (L : FMat) (c : FVec) :
    decMat F.dec (D + 1) (D + 1) (affL F D L c) = affMat (decMat F.dec D D L) (decVec F.dec D c) := by
  ext i j
  rw [decMat, affL, getD_getD_map_range _ _ _ _ i.2 j.2, dec_rd hF]
  simp only [affMat]
  by_cases hi : (i : ℕ) < D <;> by_cases hj : (j : ℕ) < D <;>
    simp [hi, hj, decMat, decVec, dec_one, entry]

theorem decVec_extL (D : ℕ) (x : FVec) :
    decVec F.dec (D + 1) (extL D x) = ext (decVec F.dec D x) := by
  funext i
  rw [decVec, extL, getD_map_range _ _ _ i.2]
  simp only [ext]
  by_cases hi : (i : ℕ) < D <;> simp [hi, decVec, dec_one]

theorem decVec_take (D : ℕ) (z : FVec) :
    decVec F.dec D (z.take D) = pr (decVec F.dec (D + 1) z) := by
  funext i
  simp only [decVec, pr]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.2, ← List.getD_eq_getElem?_getD]

end Decode

end GroupIso.MTC.Alg
