import GroupIso.Algo.FpLinAlg.Spec
import GroupIso.Repr.PermGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Arithmetic over `F_p` on lists

The operations work on the list encodings of `prelim:notation`. Field entries are read
from the first coefficient, with zero for missing entries. Results have the requested
dimensions and use `md` to reduce entries modulo `p`, with zero when `p = 0`.
The normal forms bound the sizes of the intermediate values used by the
polynomial-time algorithms.

The decoding lemmas identify the results with the corresponding Mathlib operations
for prime `p`. Permutation normalization uses the same fixed-length convention.
-/

namespace GroupIso.FpArith

open Matrix

/-! ### Definitions -/

/-- `x mod p`, and `0` when `p = 0`. -/
def md (p x : ℕ) : ℕ := if 0 < p then x % p else 0

/-- The first coefficient of the entry `(i, j)` of a listed matrix. -/
def elt (A : FMat) (i j : ℕ) : ℕ := ((A.getD i []).getD j []).headD 0

/-- The first coefficient of the coordinate `i` of a listed vector. -/
def vel (v : FVec) (i : ℕ) : ℕ := (v.getD i []).headD 0

/-- One step of a dot product: add `r_l v_l`, modulo `p`. -/
def dotStep (p : ℕ) (r v : FVec) (acc l : ℕ) : ℕ := md p (acc + vel r l * vel v l)

/-- The dot product `Σ_{l < n} r_l v_l` modulo `p`. -/
def dotP (p n : ℕ) (r v : FVec) : ℕ := (List.range n).foldl (dotStep p r v) 0

/-- The entry `(i, j)` of a listed matrix. -/
def ent (A : FMat) (i j : ℕ) : FElt := (A.getD i []).getD j []

/-- The column `j` of a matrix with `n` rows. -/
def colL (n j : ℕ) (B : FMat) : FVec := (List.range n).map fun l => ent B l j

/-- The product of `d × d` matrices over `F_p`. -/
def matMulP (p d : ℕ) (A B : FMat) : FMat :=
  (List.range d).map fun i => (List.range d).map fun j => [dotP p d (A.getD i []) (colL d j B)]

/-- The product of a `D × D` matrix and a vector of length `D`, over `F_p`. -/
def matVecP (p D : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range D).map fun i => [dotP p D (A.getD i []) v]

/-- The `d × d` matrix in normal form. -/
def normMatP (p d : ℕ) (A : FMat) : FMat :=
  (List.range d).map fun i => (List.range d).map fun j => [md p (elt A i j)]

/-- The `d × d` identity matrix, in normal form. -/
def idMatP (p d : ℕ) : FMat :=
  (List.range d).map fun i => (List.range d).map fun j => [md p (if i = j then 1 else 0)]

/-- The unit vector `e_k` of length `d`. -/
def unitV (d k : ℕ) : FVec := (List.range d).map fun i => [if i = k then 1 else 0]

/-- The inverse of a `d × d` matrix over `F_p`: its column `k` solves `A x = e_k`. -/
def matInvP (p d : ℕ) (A : FMat) : FMat :=
  (List.range d).map fun i => (List.range d).map fun k =>
    [md p (vel ((FpLA.solve p d d A (unitV d k)).getD []) i)]

/-- The sum of vectors of length `D`. -/
def vecAddP (p D : ℕ) (u v : FVec) : FVec := (List.range D).map fun i => [md p (vel u i + vel v i)]

/-- The negative of a vector of length `D`. -/
def vecNegP (p D : ℕ) (u : FVec) : FVec := (List.range D).map fun i => [md p (p - md p (vel u i))]

/-- The normal form of a vector of length `D`. -/
def normVecP (p D : ℕ) (u : FVec) : FVec := (List.range D).map fun i => [md p (vel u i)]

/-- The sum of listed cochains with `L` values in `F_p^D`. -/
def cochAddP (p D L : ℕ) (f g : List FVec) : List FVec :=
  (List.range L).map fun t => vecAddP p D (f.getD t []) (g.getD t [])

/-- The negative of a listed cochain. -/
def cochNegP (p D L : ℕ) (f : List FVec) : List FVec :=
  (List.range L).map fun t => vecNegP p D (f.getD t [])

/-- The zero cochain. -/
def cochZeroP (p D L : ℕ) : List FVec := (List.range L).map fun _ => normVecP p D []

/-- The normal form of a listed cochain. -/
def normCochP (p D L : ℕ) (f : List FVec) : List FVec :=
  (List.range L).map fun t => normVecP p D (f.getD t [])

/-- The product `σ τ` (first `τ`) of permutations of `Fin m` listed by images, in normal form. -/
def pmul (m : ℕ) (σ τ : List ℕ) : List ℕ := (List.range m).map fun i => σ.getD (τ.getD i 0) 0 % m

/-- The normal form of a permutation of `Fin m` listed by images. -/
def pnorm (m : ℕ) (σ : List ℕ) : List ℕ := (List.range m).map fun i => σ.getD i 0 % m

/-! ### Decoding -/

theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

section Decode

variable {p : ℕ} [hp : Fact p.Prime]

local notation "M[" n "] " A => decMat (decFp p) n n A
local notation "V[" n "] " v => decVec (decFp p) n v

theorem md_eq (x : ℕ) : md p x = x % p := by
  simp [md, hp.out.pos]

@[simp] theorem cast_md (x : ℕ) : ((md p x : ℕ) : ZMod p) = x := by
  rw [md_eq, ZMod.natCast_mod]

theorem md_lt (x : ℕ) : md p x < p := by
  rw [md_eq]; exact Nat.mod_lt _ hp.out.pos

theorem md_le (p x : ℕ) : md p x ≤ p := by
  unfold md; split_ifs with h
  · exact (Nat.mod_lt _ h).le
  · exact Nat.zero_le _

@[simp] theorem decFp_singleton (x : ℕ) : decFp p [x] = x := rfl

theorem decFp_eq_vel (v : FVec) (i : ℕ) : decFp p (v.getD i []) = (vel v i : ZMod p) := rfl

theorem decFp_eq_elt (A : FMat) (i j : ℕ) :
    decFp p ((A.getD i []).getD j []) = (elt A i j : ZMod p) := rfl

theorem dotP_foldl (n : ℕ) (r v : FVec) (a : ℕ) :
    (((List.range n).foldl (dotStep p r v) a : ℕ) : ZMod p) =
      a + ∑ l : Fin n, (vel r l : ZMod p) * vel v l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dotStep, cast_md,
      Nat.cast_add, ih, Fin.sum_univ_castSucc, Nat.cast_mul]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

theorem cast_dotP (n : ℕ) (r v : FVec) :
    ((dotP p n r v : ℕ) : ZMod p) = ∑ l : Fin n, (vel r l : ZMod p) * vel v l := by
  rw [dotP, dotP_foldl, Nat.cast_zero, zero_add]

theorem decMat_matMulP (d : ℕ) (A B : FMat) :
    (M[d] (matMulP p d A B)) = (M[d] A) * (M[d] B) := by
  ext i j
  simp only [decMat, matMulP, Matrix.mul_apply]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton,
    cast_dotP]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [vel, colL]
  rw [getD_map_range _ _ l.2]
  rfl

theorem decVec_matVecP (D : ℕ) (A : FMat) (v : FVec) :
    (V[D] (matVecP p D A v)) = (M[D] A) *ᵥ (V[D] v) := by
  funext i
  simp only [decVec, matVecP, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ i.2, decFp_singleton,
    cast_dotP]
  rfl

theorem decMat_normMatP (d : ℕ) (A : FMat) : (M[d] (normMatP p d A)) = M[d] A := by
  ext i j
  simp only [decMat, normMatP]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton,
    cast_md]
  rfl

theorem decMat_idMatP (d : ℕ) : (M[d] (idMatP p d)) = 1 := by
  ext i j
  simp only [decMat, idMatP]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton,
    cast_md, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (Fin.ext h')),
      ite_eq_right h, Nat.cast_zero]

theorem decVec_unitV (d k : ℕ) (hk : k < d) : (V[d] (unitV d k)) = Pi.single ⟨k, hk⟩ 1 := by
  funext i
  simp only [decVec, unitV]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, decFp_singleton]
  by_cases h : (i : ℕ) = k
  · have : i = ⟨k, hk⟩ := Fin.ext h
    subst this; simp
  · rw [ite_eq_right h, Pi.single_apply,
      ite_eq_right (fun h' => h (by rw [h'])), Nat.cast_zero]

/-- The inverse of an invertible matrix. -/
theorem decMat_matInvP (d : ℕ) (A : FMat) {B : Matrix (Fin d) (Fin d) (ZMod p)}
    (hB : (M[d] A) * B = 1) : (M[d] (matInvP p d A)) = (M[d] A)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have hsol : ∀ k : Fin d, ∃ x, FpLA.solve p d d A (unitV d k) = some x := by
    intro k
    rcases hs : FpLA.solve p d d A (unitV d k) with _ | x
    · refine absurd ⟨B *ᵥ Pi.single k 1, ?_⟩ ((FpLA.solve_eq_none_iff d d A _).1 hs)
      rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, decVec_unitV d k k.2]
    · exact ⟨x, rfl⟩
  ext i k
  obtain ⟨x, hx⟩ := hsol k
  have hAx := (FpLA.solve_some hx).1
  rw [decVec_unitV d k k.2] at hAx
  have hcol : (fun i' => (M[d] (matInvP p d A)) i' k) = V[d] x := by
    funext i'
    simp only [decMat, matInvP]
    rw [getD_map_range _ _ i'.2, getD_map_range _ _ k.2, decFp_singleton,
      cast_md, hx, Option.getD_some]
    rfl
  have := congrFun hAx i
  rw [← hcol] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.mulVec, dotProduct] at this
  rw [this, Pi.single_apply]

theorem decVec_vecAddP (D : ℕ) (u v : FVec) :
    (V[D] (vecAddP p D u v)) = (V[D] u) + (V[D] v) := by
  funext i
  simp only [decVec, vecAddP, Pi.add_apply]
  rw [getD_map_range _ _ i.2, decFp_singleton,
    cast_md, Nat.cast_add]
  rfl

theorem decVec_vecNegP (D : ℕ) (u : FVec) : (V[D] (vecNegP p D u)) = -(V[D] u) := by
  funext i
  simp only [decVec, vecNegP, Pi.neg_apply]
  rw [getD_map_range _ _ i.2, decFp_singleton,
    cast_md, Nat.cast_sub (md_le p _), ZMod.natCast_self, cast_md, zero_sub]
  rfl

theorem decVec_normVecP (D : ℕ) (u : FVec) : (V[D] (normVecP p D u)) = V[D] u := by
  funext i
  simp only [decVec, normVecP]
  rw [getD_map_range _ _ i.2, decFp_singleton,
    cast_md]
  rfl

theorem decVec_nil (D : ℕ) : (V[D] ([] : FVec)) = 0 := by
  funext i
  simp [decVec, decFp]

/-- Vectors in normal form are well formed. -/
theorem wellFormed_normVecP (D : ℕ) (u : FVec) : WellFormedVec p 1 D (normVecP p D u) := by
  refine ⟨by simp [normVecP], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

theorem wellFormed_vecAddP (D : ℕ) (u v : FVec) : WellFormedVec p 1 D (vecAddP p D u v) := by
  refine ⟨by simp [vecAddP], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

theorem wellFormed_vecNegP (D : ℕ) (u : FVec) : WellFormedVec p 1 D (vecNegP p D u) := by
  refine ⟨by simp [vecNegP], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

end Decode

/-! ### Permutations -/

section Perm

variable {m : ℕ}

theorem permRep_pmul {σl τl : List ℕ} {σ τ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ)
    (hτ : PermRep m τl τ) : PermRep m (pmul m σl τl) (σ * τ) := by
  refine ⟨by simp [pmul], fun i => ?_⟩
  rw [pmul, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    hτ.2 i, hσ.2 (τ i), Nat.mod_eq_of_lt (σ (τ i)).2]
  rfl

theorem permRep_pnorm {σl : List ℕ} {σ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ) :
    PermRep m (pnorm m σl) σ := by
  refine ⟨by simp [pnorm], fun i => ?_⟩
  rw [pnorm, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    hσ.2 i, Nat.mod_eq_of_lt (σ i).2]

theorem permRep_range : PermRep m (List.range m) 1 :=
  ⟨by simp, fun i => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range]; rfl⟩

end Perm

end GroupIso.FpArith
