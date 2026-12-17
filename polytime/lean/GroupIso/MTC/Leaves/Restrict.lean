import GroupIso.MTC.Leaves.SSQInst
import GroupIso.MTC.RadLayer
import GroupIso.Cited.Algorithmic.Ron90
import GroupIso.MTC.Leaves.Coords
import Mathlib.RingTheory.Artinian.Ring

/-!
# Restriction of scalars for `lem:semisimple-quotient`

`prelim:algebra-structures` (the remark after `struct:algebra`) and `lem:semisimple-quotient` (the proof of
`lem:semisimple-quotient`): "Embed `F` block-diagonally in `M(2n, q)` and restrict scalars to
`F_2`. Lemma `struct:algebra`, applied with `p = 2`, computes `J` and explicit coordinates
`F/J ≅ ∏_j Mat(r_j, K_j)`."

The cited algorithms of `struct:algebra` (`GroupIso.Cited.ron90_*`) take an algebra of matrices
over `F_p`. Here `F ≤ E = M(n, q) × M(n, q)`, `q = p^f`, becomes such an algebra:

* `regRep`: the regular representation `M(n, F_q) → M(n f, F_p)`, the matrix of `A` acting on
  `F_q^n ≅ F_p^{n f}` through the coordinates `FqLA.flat`. It is an injective ring homomorphism,
  `F_p`-linear, and it is computed by `FqLA.expandMat` (`decMat_expandMat_eq`).
* `iotaE`: `E → M(2 n f, F_p)`, `(U, V) ↦ diag(regRep U, regRep V)`, again an injective
  `F_p`-linear ring homomorphism.
* `toAlgInst x`: the instance of `struct:algebra` for the image of `F`, given by the `F_p`-basis
  `ι(θ^k b_i)` (`k < f`) built from the `F_q`-basis `b_i` of `F`, where `θ` generates `F_q`.
* `mem_radF_iff`: `rad F` is the set of `z ∈ F` with `z y` nilpotent for every `y ∈ F`; so the
  radical of the `F_p`-algebra `ι(F)` is `ι(rad F)` (`iotaE_mem_radSet_iff`).
* `QuotOK x Q`: the output `Q` of the quotient algorithm describes a quotient map
  `π : F → ∏_j Mat(a_j, K_j)` with kernel `rad F`, through its values on the `F_p`-basis
  `θ^k b_i`. `quotOK_of_quotSpec` proves this for the output of `GroupIso.Cited.ron90_quotient`
  on `toAlgInst x`.
-/

namespace GroupIso.MTC.Leaves

open Matrix GroupIso.FqLA
open scoped Pointwise

/-! ### Matrices determined by their action -/

theorem matrix_ext_mulVec {R : Type*} [CommSemiring R] {m : ℕ} {M N : Matrix (Fin m) (Fin m) R}
    (h : ∀ y, M *ᵥ y = N *ᵥ y) : M = N :=
  Matrix.ext_of_mulVec_single fun _ => h _

/-! ### The regular representation `M(n, F_q) → M(n f, F_p)` -/

section RegRep

variable {F : FieldPres} (hF : F.Valid) (n : ℕ)

/-- The regular representation: the matrix over `F_p` of `A ∈ M(n, F_q)` acting on
`F_q^n ≅ F_p^{n f}` (coordinates `FqLA.flat`). -/
noncomputable def regRep (A : Matrix (Fin n) (Fin n) F.K) :
    Matrix (Fin (n * F.deg)) (Fin (n * F.deg)) (ZMod F.p) :=
  LinearMap.toMatrix' ((flat hF n).toLinearMap ∘ₗ (A.mulVecLin.restrictScalars (ZMod F.p)) ∘ₗ
    (flat hF n).symm.toLinearMap)

variable {n}

theorem regRep_mulVec (A : Matrix (Fin n) (Fin n) F.K) (y : Fin (n * F.deg) → ZMod F.p) :
    regRep hF n A *ᵥ y = flat hF n (A *ᵥ (flat hF n).symm y) := by
  rw [regRep, LinearMap.toMatrix'_mulVec]
  rfl

theorem regRep_mul (A B : Matrix (Fin n) (Fin n) F.K) :
    regRep hF n (A * B) = regRep hF n A * regRep hF n B :=
  matrix_ext_mulVec fun y => by
    rw [← Matrix.mulVec_mulVec, regRep_mulVec, regRep_mulVec, regRep_mulVec,
      LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec]

theorem regRep_one : regRep hF n (1 : Matrix (Fin n) (Fin n) F.K) = 1 :=
  matrix_ext_mulVec fun y => by
    rw [regRep_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, LinearEquiv.apply_symm_apply]

theorem regRep_add (A B : Matrix (Fin n) (Fin n) F.K) :
    regRep hF n (A + B) = regRep hF n A + regRep hF n B :=
  matrix_ext_mulVec fun y => by
    rw [Matrix.add_mulVec, regRep_mulVec, regRep_mulVec, regRep_mulVec, Matrix.add_mulVec,
      map_add]

theorem regRep_smul (c : ZMod F.p) (A : Matrix (Fin n) (Fin n) F.K) :
    regRep hF n (c • A) = c • regRep hF n A :=
  matrix_ext_mulVec fun y => by
    rw [regRep_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, regRep_mulVec, map_smul]

theorem regRep_injective : Function.Injective (regRep hF n) := by
  intro A B h
  refine matrix_ext_mulVec fun v => (flat hF n).injective ?_
  have := congrArg (· *ᵥ flat hF n v) h
  simp only [regRep_mulVec, LinearEquiv.symm_apply_apply] at this
  exact this

/-- `FqLA.expandMat` computes the regular representation. -/
theorem decMat_expandMat_eq (A : FMat) :
    decMat (decFp F.p) (n * F.deg) (n * F.deg) (expandMat F n n A) =
      regRep hF n (decMat F.dec n n A) :=
  matrix_ext_mulVec fun y => by rw [decMat_expandMat_mulVec hF, regRep_mulVec]

end RegRep

/-! ### The embedding `ι : E → M(2 n f, F_p)` -/

section Iota

variable {F : FieldPres} (hF : F.Valid) {n : ℕ}

/-- `ι(U, V) = diag(regRep U, regRep V)`: `E = M(n, q) × M(n, q)` embedded block-diagonally in
`M(2n, q)`, then restricted to `F_p` (`lem:semisimple-quotient`). -/
noncomputable def iotaE (x : E n F.K) :
    Matrix (Fin (n * F.deg + n * F.deg)) (Fin (n * F.deg + n * F.deg)) (ZMod F.p) :=
  Matrix.reindexAlgEquiv (ZMod F.p) (ZMod F.p) finSumFinEquiv
    (Matrix.fromBlocks (regRep hF n x.1) 0 0 (regRep hF n x.2))

theorem iotaE_mul (x y : E n F.K) : iotaE hF (x * y) = iotaE hF x * iotaE hF y := by
  simp only [iotaE, Prod.fst_mul, Prod.snd_mul, regRep_mul, ← map_mul, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem iotaE_one : iotaE hF (1 : E n F.K) = 1 := by
  simp only [iotaE, Prod.fst_one, Prod.snd_one, regRep_one, Matrix.fromBlocks_one, map_one]

theorem iotaE_add (x y : E n F.K) : iotaE hF (x + y) = iotaE hF x + iotaE hF y := by
  simp only [iotaE, Prod.fst_add, Prod.snd_add, regRep_add, ← map_add, Matrix.fromBlocks_add,
    add_zero]

theorem iotaE_smul (c : ZMod F.p) (x : E n F.K) : iotaE hF (c • x) = c • iotaE hF x := by
  simp only [iotaE, Prod.smul_fst, Prod.smul_snd, regRep_smul, ← map_smul, Matrix.fromBlocks_smul,
    smul_zero]

theorem iotaE_injective : Function.Injective (iotaE (n := n) hF) := by
  intro x y h
  simp only [iotaE, EmbeddingLike.apply_eq_iff_eq, Matrix.fromBlocks_inj] at h
  exact Prod.ext (regRep_injective hF h.1) (regRep_injective hF h.2.2.2)

/-- `ι` as a ring homomorphism. -/
noncomputable def iotaHom : E n F.K →+* Matrix (Fin (n * F.deg + n * F.deg))
    (Fin (n * F.deg + n * F.deg)) (ZMod F.p) where
  toFun := iotaE hF
  map_one' := iotaE_one hF
  map_mul' := iotaE_mul hF
  map_zero' := by simpa using iotaE_smul hF 0 0
  map_add' := iotaE_add hF

/-- `ι` as an `F_p`-linear map. -/
noncomputable def iotaLin : E n F.K →ₗ[ZMod F.p] Matrix (Fin (n * F.deg + n * F.deg))
    (Fin (n * F.deg + n * F.deg)) (ZMod F.p) where
  toFun := iotaE hF
  map_add' := iotaE_add hF
  map_smul' := iotaE_smul hF

@[simp] theorem iotaHom_apply (x : E n F.K) : iotaHom hF x = iotaE hF x := rfl

@[simp] theorem iotaLin_apply (x : E n F.K) : iotaLin hF x = iotaE hF x := rfl

theorem isNilpotent_iotaE_iff (x : E n F.K) : IsNilpotent (iotaE hF x) ↔ IsNilpotent x := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, iotaE_injective hF ?_⟩
    rw [← iotaHom_apply, map_pow, iotaHom_apply, hk, ← iotaHom_apply, map_zero]
  · intro h
    exact h.map (iotaHom hF)

end Iota

/-! ### The radical as the elements with nilpotent products -/

section Radical

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} (B : ι → Matrix (Fin n) (Fin n) K)

/-- In the finite-dimensional algebra `F`, `rad F` consists of the `z ∈ F` with `z y` nilpotent
for every `y ∈ F`. This is how `struct:algebra` specifies the radical
(`AlgInst.radSet`). -/
theorem mem_radF_iff (z : E n K) :
    z ∈ radF B ↔ z ∈ FAlg B ∧ ∀ y ∈ FAlg B, IsNilpotent (z * y) := by
  have : IsArtinianRing (FAlg B) := IsArtinianRing.of_finite K (FAlg B)
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_radF.1 hz
    refine ⟨w.2, fun y hy => ?_⟩
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (FAlg B)
    have h := Ideal.pow_mem_pow (Ideal.mul_mem_right ⟨y, hy⟩ _ hw) N
    rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at h
    exact ⟨N, by simpa using congrArg Subtype.val h⟩
  · rintro ⟨hz, h⟩
    refine mem_radF.2 ⟨⟨z, hz⟩, mem_jacobson_of_forall_isUnit fun y => ?_, rfl⟩
    refine isUnit_one_add_mul_swap (IsNilpotent.isUnit_one_add ?_)
    obtain ⟨N, hN⟩ := h y y.2
    exact ⟨N, Subtype.ext (by simpa using hN)⟩

end Radical

/-! ### List-level operations -/

section Lists

/-- `θ^k A`: every entry of the matrix `A` shifted by `k` places. -/
def shiftMat (k : ℕ) (A : FMat) : FMat := A.map (shiftVec k)

/-- The block-diagonal matrix `diag(A, B)` of two `N × N` matrices over `F_p`. -/
def blockDiag (N : ℕ) (A B : FMat) : FMat :=
  A.map (fun r => r ++ List.replicate N [0]) ++ B.map (fun r => List.replicate N [0] ++ r)

/-- The matrix over `F_p` of `ι(θ^k b)` for a pair `b = (U, V)`. -/
def restrictPair (F : FieldPres) (n : ℕ) (b : FPair) (k : ℕ) : FMat :=
  blockDiag (n * F.deg) (expandMat F n n (shiftMat k b.1)) (expandMat F n n (shiftMat k b.2))

/-- The `F_p`-basis `ι(θ^k b_i)`, `k < f`, of `ι(F)`, from an `F_q`-basis `b_i` of `F`. -/
def restrictBasis (F : FieldPres) (n : ℕ) (basis : List FPair) : List FMat :=
  basis.flatMap fun b => (List.range F.deg).map (restrictPair F n b)

theorem getD_flatMap_range {α β : Type*} (f : ℕ) (g : α → ℕ → β) (a₀ : α) (d : β) :
    ∀ (L : List α) (i k : ℕ), i < L.length → k < f →
      (L.flatMap fun b => (List.range f).map (g b)).getD (i * f + k) d = g (L.getD i a₀) k
  | [], i, k, hi, _ => absurd hi (by simp)
  | b :: L, 0, k, _, hk => by
    rw [List.flatMap_cons, zero_mul, zero_add, List.getD_append _ _ _ _ (by simpa using hk),
      getD_map_range _ _ _ hk, List.getD_cons_zero]
  | b :: L, i + 1, k, hi, hk => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; nlinarith),
      List.length_map, List.length_range, show (i + 1) * f + k - f = i * f + k by
        rw [add_mul, one_mul]; omega,
      getD_flatMap_range f g a₀ d L i k (by simpa using hi) hk, List.getD_cons_succ]

theorem length_restrictBasis (F : FieldPres) (n : ℕ) (basis : List FPair) :
    (restrictBasis F n basis).length = basis.length * F.deg := by
  simp [restrictBasis, List.length_flatMap, List.sum_replicate]

theorem mem_restrictBasis {F : FieldPres} {n : ℕ} {basis : List FPair} {A : FMat} :
    A ∈ restrictBasis F n basis ↔ ∃ b ∈ basis, ∃ k < F.deg, restrictPair F n b k = A := by
  simp [restrictBasis]

theorem getD_restrictBasis (F : FieldPres) (n : ℕ) (basis : List FPair) {i k : ℕ}
    (hi : i < basis.length) (hk : k < F.deg) :
    (restrictBasis F n basis).getD (i * F.deg + k) [] =
      restrictPair F n (basis.getD i ([], [])) k :=
  getD_flatMap_range F.deg (restrictPair F n) _ [] basis i k hi hk

theorem length_expandMat (F : FieldPres) (n m : ℕ) (A : FMat) :
    (expandMat F n m A).length = n * F.deg := by simp [expandMat]

theorem length_of_mem_expandMat {F : FieldPres} {n m : ℕ} {A : FMat} {r : FVec}
    (hr : r ∈ expandMat F n m A) : r.length = m * F.deg := by
  simp only [expandMat, List.mem_map, List.mem_range] at hr
  obtain ⟨s, -, rfl⟩ := hr
  simp

theorem wellFormed_expandMat {F : FieldPres} (hF : F.Valid) (n m : ℕ) (A : FMat) :
    WellFormedMat F.p 1 (n * F.deg) (m * F.deg) (expandMat F n m A) := by
  refine ⟨length_expandMat F n m A, fun r hr => ⟨length_of_mem_expandMat hr, fun e he => ?_⟩⟩
  simp only [expandMat, List.mem_map, List.mem_range] at hr
  obtain ⟨s, -, rfl⟩ := hr
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨t, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton] at ha
  subst ha
  rw [List.getD_eq_getElem?_getD]
  cases h : (red F _)[s % F.deg]? with
  | none => exact hF.p_pos
  | some a => exact lt_of_mem_red hF (List.mem_of_getElem? h)

theorem wellFormed_blockDiag {p N : ℕ} (hp : 0 < p) {A B : FMat} (hA : WellFormedMat p 1 N N A)
    (hB : WellFormedMat p 1 N N B) : WellFormedMat p 1 (N + N) (N + N) (blockDiag N A B) := by
  have h0 : ∀ e ∈ List.replicate N ([0] : FElt), e.length = 1 ∧ ∀ a ∈ e, a < p := by
    intro e he
    rw [(List.mem_replicate.1 he).2]
    exact ⟨rfl, by simpa using hp⟩
  refine ⟨by simp [blockDiag, hA.1, hB.1], fun r hr => ?_⟩
  simp only [blockDiag, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · obtain ⟨hl, he⟩ := hA.2 r hr
    refine ⟨by simp [hl], fun e he' => ?_⟩
    rcases List.mem_append.1 he' with he' | he'
    · exact he e he'
    · exact h0 e he'
  · obtain ⟨hl, he⟩ := hB.2 r hr
    refine ⟨by simp [hl], fun e he' => ?_⟩
    rcases List.mem_append.1 he' with he' | he'
    · exact h0 e he'
    · exact he e he'

end Lists

/-! ### Decoding -/

section Decoding

variable {F : FieldPres} (hF : F.Valid) {n : ℕ}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem decMat_shiftMat (k : ℕ) (A : FMat) :
    decMat F.dec n n (shiftMat k A) = θ ^ k • decMat F.dec n n A := by
  ext i j
  have e1 : (A.map (shiftVec k)).getD i [] = shiftVec k (A.getD i []) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases A[(i : ℕ)]? <;> rfl
  have e2 := congrFun (decVec_shiftVec (F := F) (j + 1) k (A.getD i [])) ⟨j, by omega⟩
  simp only [decVec, Pi.smul_apply, smul_eq_mul] at e2
  simp only [decMat, shiftMat, Matrix.smul_apply, smul_eq_mul, e1, e2]

theorem decFp_zero (p : ℕ) : decFp p [0] = 0 := by simp [decFp]

theorem getD_append_replicate_left {α : Type*} (r : List α) (N : ℕ) (a d : α) {j : ℕ}
    (hj : j < r.length) : (r ++ List.replicate N a).getD j d = r.getD j d :=
  List.getD_append _ _ _ _ hj

theorem getD_append_replicate_right {α : Type*} (r : List α) (N : ℕ) (a d : α) {j : ℕ}
    (hj : j < N) : (r ++ List.replicate N a).getD (r.length + j) d = a := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_replicate]

theorem getD_replicate_append_left {α : Type*} (r : List α) (N : ℕ) (a d : α) {j : ℕ}
    (hj : j < N) : (List.replicate N a ++ r).getD j d = a := by
  rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_replicate]

theorem getD_replicate_append_right {α : Type*} (r : List α) (N : ℕ) (a d : α) (j : ℕ) :
    (List.replicate N a ++ r).getD (N + j) d = r.getD j d := by
  rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left]

theorem decMat_blockDiag {p N : ℕ} {A B : FMat} (hA : A.length = N)
    (hAr : ∀ r ∈ A, r.length = N) (hB : B.length = N) :
    decMat (decFp p) (N + N) (N + N) (blockDiag N A B) =
      Matrix.reindexAlgEquiv (ZMod p) (ZMod p) finSumFinEquiv
        (Matrix.fromBlocks (decMat (decFp p) N N A) 0 0 (decMat (decFp p) N N B)) := by
  subst hA
  ext i j
  rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
    simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, decMat, blockDiag, Fin.val_castAdd,
      Fin.val_natAdd]
  · have hi : (i' : ℕ) < A.length := i'.isLt
    rw [getD_append_map_left _ _ _ _ _ hi, getD_append_replicate_left _ _ _ _
      (by rw [hAr _ (List.getElem_mem hi)]; exact j'.isLt), List.getD_eq_getElem _ _ hi]
  · have hi : (i' : ℕ) < A.length := i'.isLt
    have hr := hAr _ (List.getElem_mem hi)
    have := getD_append_replicate_right A[(i' : ℕ)] A.length [0] [] j'.isLt
    rw [hr] at this
    rw [getD_append_map_left _ _ _ _ _ hi, this, decFp_zero]
  · have hi : (i' : ℕ) < B.length := by rw [hB]; exact i'.isLt
    rw [getD_append_map_right _ _ _ _ _ hi, getD_replicate_append_left _ _ _ _ j'.isLt,
      decFp_zero]
  · have hi : (i' : ℕ) < B.length := by rw [hB]; exact i'.isLt
    rw [getD_append_map_right _ _ _ _ _ hi, getD_replicate_append_right,
      List.getD_eq_getElem _ _ hi]

/-- The listed matrix `restrictPair F n b k` is `ι(θ^k b)`. -/
theorem decMat_restrictPair (b : FPair) (k : ℕ) :
    decMat (decFp F.p) (n * F.deg + n * F.deg) (n * F.deg + n * F.deg) (restrictPair F n b k) =
      iotaE hF (θ ^ k • decPair F.dec n b) := by
  rw [restrictPair, decMat_blockDiag (length_expandMat _ _ _ _)
    (fun r hr => length_of_mem_expandMat hr) (length_expandMat _ _ _ _),
    decMat_expandMat_eq hF, decMat_expandMat_eq hF, decMat_shiftMat, decMat_shiftMat]
  rfl

end Decoding

/-! ### The instance of `struct:algebra` -/

section SSQ

open SSQInst

/-- The instance of `struct:algebra` for `F`, restricted to `F_p` (`lem:semisimple-quotient`): the
algebra `ι(F) ≤ M(2 n f, F_p)` given by the matrices `ι(θ^k b_i)`, `k < f`, where `b_i` is the
listed `F_q`-basis of `F`, and the unary budget `p` (the cited bound is `poly(insize, m, p)`). -/
def toAlgInst (x : SSQInst) : AlgInst :=
  ⟨x.field.p, x.n * x.field.deg + x.n * x.field.deg, restrictBasis x.field x.n x.basis, x.field.p⟩

variable {x : SSQInst} (hF : x.field.Valid)

theorem range_getElem_eq {α β : Type*} (g : α → β) (L : List α) :
    Set.range (fun i : Fin L.length => g L[i]) = {v | ∃ b ∈ L, g b = v} := by
  ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, i.isLt, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- The listed `F_q`-basis spans `F`. -/
theorem span_basis_eq (hv : x.ValidOver x.field.dec x.field.p x.field.deg) :
    Submodule.span x.field.K {v | ∃ b ∈ x.basis, decPair x.field.dec x.n b = v} =
      Subalgebra.toSubmodule (x.F x.field.dec) := by
  rw [← hv.basis_span, range_getElem_eq (decPair x.field.dec x.n)]

/-- The `F_p`-span of the matrices `ι(θ^k b_i)` is `ι(F)`. -/
theorem span_restrictBasis (hv : x.ValidOver x.field.dec x.field.p x.field.deg) :
    Submodule.span (ZMod x.field.p) {y | ∃ A ∈ restrictBasis x.field x.n x.basis,
      decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) A = y} =
      ((Subalgebra.toSubmodule (x.F x.field.dec)).restrictScalars (ZMod x.field.p)).map
        (iotaLin hF) := by
  have hset : {y | ∃ A ∈ restrictBasis x.field x.n x.basis,
      decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) A = y} =
      (iotaLin hF) '' (Set.range (powBasis hF) •
        {v | ∃ b ∈ x.basis, decPair x.field.dec x.n b = v}) := by
    ext y
    simp only [mem_restrictBasis, Set.mem_ofPred_eq, Set.mem_image, Set.mem_smul, Set.mem_range,
      iotaLin_apply]
    constructor
    · rintro ⟨A, ⟨b, hb, k, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨k, hk⟩, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩,
        by rw [decMat_restrictPair hF, powBasis_apply]⟩
    · rintro ⟨_, ⟨_, ⟨k, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨b, hb, k, k.isLt, rfl⟩, by rw [decMat_restrictPair hF, powBasis_apply]⟩
  rw [hset, Submodule.span_image,
    Submodule.span_smul_of_span_eq_top (powBasis hF).span_eq, span_basis_eq hv]

/-- The algebra of `toAlgInst x` is `ι(F)`. -/
theorem mem_toAlgInst_E (hv : x.ValidOver x.field.dec x.field.p x.field.deg)
    {y : Matrix (Fin (x.n * x.field.deg + x.n * x.field.deg))
      (Fin (x.n * x.field.deg + x.n * x.field.deg)) (ZMod x.field.p)} :
    y ∈ (toAlgInst x).E ↔ ∃ z ∈ x.F x.field.dec, iotaE hF z = y := by
  change y ∈ Submodule.span (ZMod x.field.p) {y | ∃ A ∈ restrictBasis x.field x.n x.basis,
      decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) A = y} ↔ _
  rw [span_restrictBasis hF hv]
  exact Submodule.mem_map

/-- `toAlgInst x` is a valid instance of `struct:algebra`. -/
theorem toAlgInst_valid (hF : x.field.Valid)
    (hv : x.ValidOver x.field.dec x.field.p x.field.deg) :
    (toAlgInst x).Valid := by
  refine ⟨hF.prime, fun A hA => ?_, ?_, fun y hy z hz => ?_, le_rfl⟩
  · obtain ⟨b, -, k, -, rfl⟩ := mem_restrictBasis.1 hA
    exact wellFormed_blockDiag hF.p_pos (wellFormed_expandMat hF _ _ _)
      (wellFormed_expandMat hF _ _ _)
  · exact (mem_toAlgInst_E hF hv).2 ⟨1, (x.F x.field.dec).one_mem, iotaE_one hF⟩
  · obtain ⟨y', hy', rfl⟩ := (mem_toAlgInst_E hF hv).1 hy
    obtain ⟨z', hz', rfl⟩ := (mem_toAlgInst_E hF hv).1 hz
    exact (mem_toAlgInst_E hF hv).2 ⟨y' * z', (x.F x.field.dec).mul_mem hy' hz',
      iotaE_mul hF _ _⟩

/-- **The radical of `ι(F)` is `ι(rad F)`.** -/
theorem iotaE_mem_radSet_iff (hv : x.ValidOver x.field.dec x.field.p x.field.deg)
    {z : E x.n x.field.K} (hz : z ∈ x.F x.field.dec) :
    iotaE hF z ∈ (toAlgInst x).radSet ↔ z ∈ x.J x.field.dec := by
  have := Fact.mk hF.irreducible
  have := Fact.mk hF.prime
  rw [SSQInst.J, mem_radF_iff, ← SSQInst.F]
  simp only [AlgInst.radSet]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hz, fun y hy => ?_⟩
    have := h _ ((mem_toAlgInst_E hF hv).2 ⟨y, hy, rfl⟩)
    rw [← isNilpotent_iotaE_iff hF, iotaE_mul]
    exact this
  · rintro ⟨-, h⟩
    refine ⟨(mem_toAlgInst_E hF hv).2 ⟨z, hz, rfl⟩, fun y hy => ?_⟩
    obtain ⟨y', hy', rfl⟩ := (mem_toAlgInst_E hF hv).1 hy
    have := (isNilpotent_iotaE_iff hF (z * y')).2 (h y' hy')
    rw [iotaE_mul] at this
    exact this

/-! ### The quotient map of `F` -/

/-- **The quotient of `F` in explicit coordinates** (`lem:semisimple-quotient`). `Q` lists the sizes
`a_j`, the fields `K_j` over `F_p` and, at position `i f + k`, the image of the `F_p`-basis
element `θ^k b_i` of `F`, under a map `π` that is additive (hence `F_p`-linear) and restricts to
a surjective ring homomorphism `F → ∏_j Mat(a_j, K_j)` with kernel `J = rad F`. This is the
output of `struct:algebra` for `F`, read back from `toAlgInst x` (`quotOK_of_quotSpec`). -/
def QuotOK (x : SSQInst) (Q : AlgInst.QuotOut) : Prop :=
  Q.2.1.length = Q.t ∧ (∀ j, 1 ≤ Q.a j) ∧ (∀ j, (Q.field x.field.p j).Valid) ∧
    Q.2.2.length = x.basis.length * x.field.deg ∧
    (∀ b < Q.2.2.length, ∀ j : Fin Q.t, WellFormedMat x.field.p (Q.field x.field.p j).deg
      (Q.a j) (Q.a j) ((Q.2.2.getD b []).getD j [])) ∧
    ∃ π : E x.n x.field.K →+ Q.Target x.field.p,
      (∀ i < x.basis.length, ∀ k < x.field.deg,
        π (AdjoinRoot.root x.field.toPoly ^ k • decPair x.field.dec x.n (x.basis.getD i ([], [])))
          = Q.image x.field.p (i * x.field.deg + k)) ∧
      π 1 = 1 ∧ (∀ y ∈ x.F x.field.dec, ∀ z ∈ x.F x.field.dec, π (y * z) = π y * π z) ∧
      (∀ w : Q.Target x.field.p, ∃ y ∈ x.F x.field.dec, π y = w) ∧
      ∀ y ∈ x.F x.field.dec, (π y = 0 ↔ y ∈ x.J x.field.dec)

/-- **Restriction of scalars** (`prelim:algebra-structures`, `lem:semisimple-quotient`): the output of the quotient
algorithm of `struct:algebra` on `toAlgInst x` describes the quotient map of `F`. -/
theorem quotOK_of_quotSpec (hF : x.field.Valid)
    (hv : x.ValidOver x.field.dec x.field.p x.field.deg) {Q : AlgInst.QuotOut}
    (hQ : (toAlgInst x).QuotSpec Q) : QuotOK x Q := by
  obtain ⟨h1, h2, h3, h4, h5, π', himg, hone, hmul, hsurj, hker⟩ := hQ
  have hlen : (toAlgInst x).basis.length = x.basis.length * x.field.deg :=
    length_restrictBasis _ _ _
  let π : E x.n x.field.K →+ Q.Target x.field.p :=
    { toFun := fun y => π' (iotaE hF y)
      map_zero' := by
        change π' (iotaHom hF 0) = 0
        rw [map_zero]
        exact π'.map_zero
      map_add' := fun y z => by
        change π' (iotaHom hF (y + z)) = π' (iotaHom hF y) + π' (iotaHom hF z)
        rw [map_add]
        exact π'.map_add _ _ }
  have hπ : ∀ y, π y = π' (iotaE hF y) := fun _ => rfl
  refine ⟨h1, h2, h3, h4.trans hlen, h5, π, fun i hi k hk => ?_, ?_, fun y hy z hz => ?_,
    fun w => ?_, fun y hy => ?_⟩
  · have hb : i * x.field.deg + k < (toAlgInst x).basis.length := by
      rw [hlen]; nlinarith
    rw [hπ, ← decMat_restrictPair hF, ← getD_restrictBasis _ _ _ hi hk]
    exact himg _ hb
  · rw [hπ, iotaE_one]
    exact hone
  · rw [hπ, hπ, hπ, iotaE_mul]
    exact hmul _ ((mem_toAlgInst_E hF hv).2 ⟨y, hy, rfl⟩) _
      ((mem_toAlgInst_E hF hv).2 ⟨z, hz, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := hsurj w
    obtain ⟨z, hz, rfl⟩ := (mem_toAlgInst_E hF hv).1 hy
    exact ⟨z, hz, rfl⟩
  · rw [hπ, ← iotaE_mem_radSet_iff hF hv hy]
    exact hker _ ((mem_toAlgInst_E hF hv).2 ⟨y, hy, rfl⟩)

end SSQ

end GroupIso.MTC.Leaves
