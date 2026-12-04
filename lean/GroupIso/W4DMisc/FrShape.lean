import GroupIso.W4DMisc.InterShape

/-!
# Coordinates of `Hom(E, V ⊗ C₀)` as a tensor module

`transport:frames` (proof of `transport:frames`): `Hom(E, V ⊗ M) ≅ V ⊗ M ⊗ E^*`, with the two
active positions `E^*` and `V`. For a tensor shape `Z = [C_1, …, C_n]` (the summands of `C₀`) and
dimension functions `d` (the input modules) and `d'` (with `E` inserted, `d' ∘ φ = d`), the shape
`Z.map ext` with `ext C = E^* ⊗ V ⊗ C` (factors re-indexed by `φ`) has coordinates `psiZ`: a
matrix `X : E → V ⊗ C₀` becomes a vector of `⊕_k E^* ⊗ V ⊗ C_k`. In these coordinates the action
of `(a, A ⊗ shapeMat Z)` is `X ↦ (A ⊗ shapeMat Z) X a⁻¹` (`psiZ_mulVec`), and `psiZ` is linear
and injective.

* `castM`: matrices transported along an equality of sizes;
* `compMat_shift`: the matrix of a re-indexed summand is the transported matrix;
* `psiC_mulVec`: one summand, by `kron_mulVec_vecR`;
* `rowsL`, `rowsR`: the rows of `V ⊗ (C ⊕ S)` in `V ⊗ C` and in `V ⊗ S`.
-/

namespace GroupIso.W4DMisc

open Matrix

section Cast

variable {K : Type*} [CommRing K]

/-- A square matrix transported along an equality of sizes. -/
def castM {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) : Matrix (Fin b) (Fin b) K :=
  Matrix.reindex (finCongr h) (finCongr h) A

omit [CommRing K] in
@[simp] theorem castM_rfl {a : ℕ} (h : a = a) (A : Matrix (Fin a) (Fin a) K) : castM h A = A := by
  ext i j; simp [castM]

theorem castM_mul {a b : ℕ} (h : a = b) (A B : Matrix (Fin a) (Fin a) K) :
    castM h (A * B) = castM h A * castM h B := by subst h; simp

theorem castM_one {a b : ℕ} (h : a = b) : castM h (1 : Matrix (Fin a) (Fin a) K) = 1 := by
  subst h; simp

theorem castM_inv {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) :
    castM h A⁻¹ = (castM h A)⁻¹ := by subst h; simp

omit [CommRing K] in
theorem castM_transpose {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) :
    castM h Aᵀ = (castM h A)ᵀ := by subst h; simp

omit [CommRing K] in
theorem castM_map {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) (f : K → K) :
    castM h (A.map f) = (castM h A).map f := by subst h; simp

omit [CommRing K] in
theorem castM_trans {a b c : ℕ} (h : a = b) (h' : b = c) (A : Matrix (Fin a) (Fin a) K) :
    castM h' (castM h A) = castM (h.trans h') A := by subst h; subst h'; simp

theorem kron_castM {a a' b b' : ℕ} (ha : a = a') (hb : b = b') (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) :
    kron (castM ha A) (castM hb B) = castM (by rw [ha, hb]) (kron A B) := by
  subst ha; subst hb; simp

theorem castM_mulVec {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) (v : Fin a → K) :
    castM h A *ᵥ (v ∘ finCongr h.symm) = (A *ᵥ v) ∘ finCongr h.symm := by
  subst h; ext i; simp

/-- `castM` as a monoid homomorphism. -/
def castHom {a b : ℕ} (h : a = b) : Matrix (Fin a) (Fin a) K →* Matrix (Fin b) (Fin b) K where
  toFun := castM h
  map_one' := castM_one h
  map_mul' := castM_mul h

@[simp] theorem castHom_apply {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K) :
    castHom h A = castM h A := rfl

end Cast

/-! ### Re-indexed summands -/

section Shift

variable {K : Type*} [CommRing K] (p : ℕ) {d d' : ℕ → ℕ} (φ : ℕ → ℕ) (hφ : ∀ i, d' (φ i) = d i)
  (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
  (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K)

/-- A factor re-indexed by `φ`. -/
def mapF (f : Factor) : Factor := ⟨φ f.idx, f.dual, f.twist⟩

include hφ in
theorem compDim_shift (c : Component) : compDim d' (c.map (mapF φ)) = compDim d c := by
  simp [compDim, mapF, hφ, Function.comp_def]

include hφ in
theorem factorMat_shift (hM : ∀ i, M' (φ i) = castM (hφ i).symm (M i)) (f : Factor) :
    factorMat p d' M' (mapF φ f) = castM (hφ f.idx).symm (factorMat p d M f) := by
  simp only [factorMat, mapF]
  rw [hM]
  by_cases hd : f.dual
  · simp [hd, castM_map, castM_inv, castM_transpose]; rfl
  · simp [hd, castM_map]

include hφ in
theorem compMat_shift (hM : ∀ i, M' (φ i) = castM (hφ i).symm (M i)) (c : Component) :
    compMat p d' M' (c.map (mapF φ)) = castM (compDim_shift φ hφ c).symm (compMat p d M c) := by
  induction c with
  | nil => exact (castM_one _).symm
  | cons f c ih =>
    show kron (factorMat p d' M' (mapF φ f)) (compMat p d' M' (c.map (mapF φ))) = _
    rw [ih, factorMat_shift p φ hφ M M' hM]
    exact kron_castM _ _ _ _

end Shift

/-! ### One summand -/

section Summand

variable {K : Type*} [Field K]

/-- A matrix `Y : E → W` as a vector of `E^* ⊗ W`: the coordinate `(j, r)` is `Y r j`. -/
def vecC {e n : ℕ} (Y : Matrix (Fin n) (Fin e) K) : Fin (e * n) → K := vecR Yᵀ

theorem kron_mulVec_vecC {e n : ℕ} (B : Matrix (Fin e) (Fin e) K) (A : Matrix (Fin n) (Fin n) K)
    (Y : Matrix (Fin n) (Fin e) K) : kron B A *ᵥ vecC Y = vecC (A * Y * Bᵀ) := by
  unfold vecC
  rw [kron_mulVec_vecR]
  congr 1
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

omit [Field K] in
theorem vecC_injective {e n : ℕ} : Function.Injective (vecC (K := K) (e := e) (n := n)) := by
  intro X Y h
  ext r j
  have := congrFun h (finProdFinEquiv (j, r))
  simpa [vecC, vecR] using this

end Summand

/-! ### The shape `Hom(E, V ⊗ C₀)` -/

section HomShape

variable {K : Type*} [Field K] (p : ℕ) {d d' : ℕ → ℕ} (φ : ℕ → ℕ) (hφ : ∀ i, d' (φ i) = d i)
  (fE fV : Factor) {e a : ℕ} (hE : d' fE.idx = e) (hV : d' fV.idx = a)

/-- The summand `E^* ⊗ V ⊗ C` (factors of `C` re-indexed by `φ`). -/
def ext (c : Component) : Component := fE :: fV :: c.map (mapF φ)

include hφ hE hV in
theorem compDim_ext (c : Component) : compDim d' (ext φ fE fV c) = e * (a * compDim d c) := by
  show d' fE.idx * (d' fV.idx * compDim d' (c.map (mapF φ))) = _
  rw [hE, hV, compDim_shift φ hφ]

/-- The coordinates of `Y : E → V ⊗ C` in `E^* ⊗ V ⊗ C`. -/
def psiC (c : Component) (Y : Matrix (Fin (a * compDim d c)) (Fin e) K) :
    Fin (compDim d' (ext φ fE fV c)) → K :=
  vecC Y ∘ finCongr (compDim_ext φ hφ fE fV hE hV c)

/-- The rows of `V ⊗ (C ⊕ S)` lying in `V ⊗ C`. -/
def rowsL {m n e : ℕ} (X : Matrix (Fin (a * (m + n))) (Fin e) K) : Matrix (Fin (a * m)) (Fin e) K :=
  fun r j => X (finProdFinEquiv ((finProdFinEquiv.symm r).1, Fin.castAdd n (finProdFinEquiv.symm r).2)) j

/-- The rows of `V ⊗ (C ⊕ S)` lying in `V ⊗ S`. -/
def rowsR {m n e : ℕ} (X : Matrix (Fin (a * (m + n))) (Fin e) K) : Matrix (Fin (a * n)) (Fin e) K :=
  fun r j => X (finProdFinEquiv ((finProdFinEquiv.symm r).1, Fin.natAdd m (finProdFinEquiv.symm r).2)) j

/-- **The coordinates of `X : E → V ⊗ C₀` in `⊕_k E^* ⊗ V ⊗ C_k`.** -/
def psiZ : (Z : TensorShape) → Matrix (Fin (a * shapeDim d Z)) (Fin e) K →
    Fin (shapeDim d' (Z.map (ext φ fE fV))) → K
  | [], _ => fun _ => 0
  | c :: Z, X => Fin.append (psiC φ hφ fE fV hE hV c (rowsL (a := a) X))
      (psiZ Z (rowsR (a := a) X))

/-! #### Block lemmas -/

omit [Field K] in
theorem kron_apply_fp {K : Type*} [CommRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin n) (Fin n) K) (i i' : Fin m) (k k' : Fin n) :
    kron A B (finProdFinEquiv (i, k)) (finProdFinEquiv (i', k')) = A i i' * B k k' := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

omit [Field K] in
theorem blockSum_mulVec_append {K : Type*} [CommRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin n) (Fin n) K) (u : Fin m → K) (v : Fin n → K) :
    blockSum A B *ᵥ Fin.append u v = Fin.append (A *ᵥ u) (B *ᵥ v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [blockSum, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

theorem rowsL_mul {m n : ℕ} (A : Matrix (Fin a) (Fin a) K) (C : Matrix (Fin m) (Fin m) K)
    (S : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin (a * (m + n))) (Fin e) K)
    (B : Matrix (Fin e) (Fin e) K) :
    rowsL (a := a) (kron A (blockSum C S) * X * B) = kron A C * rowsL (a := a) X * B := by
  ext r j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [rowsL, Matrix.mul_apply, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Fin.sum_univ_add]
  simp [kron_apply_fp, blockSum, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

theorem rowsR_mul {m n : ℕ} (A : Matrix (Fin a) (Fin a) K) (C : Matrix (Fin m) (Fin m) K)
    (S : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin (a * (m + n))) (Fin e) K)
    (B : Matrix (Fin e) (Fin e) K) :
    rowsR (a := a) (kron A (blockSum C S) * X * B) = kron A S * rowsR (a := a) X * B := by
  ext r j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [rowsR, Matrix.mul_apply, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Fin.sum_univ_add]
  simp [kron_apply_fp, blockSum, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

/-! #### The action -/

variable (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
  (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K)
  (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin e) (Fin e) K)

theorem psiC_mulVec (hM : ∀ i, M' (φ i) = castM (hφ i).symm (M i))
    (hFE : factorMat p d' M' fE = castM hE.symm B) (hFV : factorMat p d' M' fV = castM hV.symm A)
    (c : Component) (Y : Matrix (Fin (a * compDim d c)) (Fin e) K) :
    compMat p d' M' (ext φ fE fV c) *ᵥ psiC φ hφ fE fV hE hV c Y =
      psiC φ hφ fE fV hE hV c (kron A (compMat p d M c) * Y * Bᵀ) := by
  have hK : compMat p d' M' (ext φ fE fV c) =
      castM (compDim_ext φ hφ fE fV hE hV c).symm (kron B (kron A (compMat p d M c))) := by
    show kron (factorMat p d' M' fE) (kron (factorMat p d' M' fV)
      (compMat p d' M' (c.map (mapF φ)))) = _
    rw [hFE, hFV, compMat_shift p φ hφ M M' hM, kron_castM, kron_castM]
    rfl
  rw [hK]
  unfold psiC
  rw [castM_mulVec, kron_mulVec_vecC]

omit [Field K] in
theorem psiZ_cons {K : Type*} [Field K] (c : Component) (Z : TensorShape)
    (X : Matrix (Fin (a * shapeDim d (c :: Z))) (Fin e) K) :
    psiZ φ hφ fE fV hE hV (c :: Z) X = Fin.append
      (psiC φ hφ fE fV hE hV c (rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) X))
      (psiZ φ hφ fE fV hE hV Z (rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) X)) := rfl

/-- **The action in the coordinates `psiZ`**: `X ↦ (A ⊗ shapeMat Z) X Bᵀ`. -/
theorem psiZ_mulVec (hM : ∀ i, M' (φ i) = castM (hφ i).symm (M i))
    (hFE : factorMat p d' M' fE = castM hE.symm B) (hFV : factorMat p d' M' fV = castM hV.symm A) :
    ∀ (Z : TensorShape) (X : Matrix (Fin (a * shapeDim d Z)) (Fin e) K),
      shapeMat p d' M' (Z.map (ext φ fE fV)) *ᵥ psiZ φ hφ fE fV hE hV Z X =
        psiZ φ hφ fE fV hE hV Z (kron A (shapeMat p d M Z) * X * Bᵀ)
  | [], _ => funext fun t => Fin.elim0 t
  | c :: Z, X => by
    rw [psiZ_cons, psiZ_cons]
    have e1 : rowsL (a := a) (m := compDim d c) (n := shapeDim d Z)
        (kron A (shapeMat p d M (c :: Z)) * X * Bᵀ) =
        kron A (compMat p d M c) * rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) X * Bᵀ :=
      rowsL_mul A _ _ X Bᵀ
    have e2 : rowsR (a := a) (m := compDim d c) (n := shapeDim d Z)
        (kron A (shapeMat p d M (c :: Z)) * X * Bᵀ) =
        kron A (shapeMat p d M Z) * rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) X * Bᵀ :=
      rowsR_mul A _ _ X Bᵀ
    rw [e1, e2, ← psiC_mulVec p φ hφ fE fV hE hV M M' A B hM hFE hFV,
      ← psiZ_mulVec hM hFE hFV Z]
    exact blockSum_mulVec_append _ _ _ _

/-! #### Linearity and injectivity -/

omit [Field K] in
theorem append_add {K : Type*} [Field K] {m n : ℕ} (u u' : Fin m → K) (v v' : Fin n → K) :
    Fin.append u v + Fin.append u' v' = Fin.append (u + u') (v + v') := by
  funext t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;> simp

omit [Field K] in
theorem append_smul {K : Type*} [Field K] {m n : ℕ} (k : K) (u : Fin m → K) (v : Fin n → K) :
    k • Fin.append u v = Fin.append (k • u) (k • v) := by
  funext t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;> simp

theorem psiZ_add : ∀ (Z : TensorShape) (X Y : Matrix (Fin (a * shapeDim d Z)) (Fin e) K),
    psiZ φ hφ fE fV hE hV Z (X + Y) = psiZ φ hφ fE fV hE hV Z X + psiZ φ hφ fE fV hE hV Z Y
  | [], _, _ => funext fun t => Fin.elim0 t
  | c :: Z, X, Y => by
    rw [psiZ_cons, psiZ_cons, psiZ_cons]
    have h1 : rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) (X + Y) =
      rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) X +
        rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) Y := rfl
    have h2 : rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) (X + Y) =
      rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) X +
        rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) Y := rfl
    rw [h1, h2, psiZ_add Z]
    refine Eq.trans ?_ (append_add _ _ _ _).symm
    congr 1

theorem psiZ_smul (k : K) : ∀ (Z : TensorShape) (X : Matrix (Fin (a * shapeDim d Z)) (Fin e) K),
    psiZ φ hφ fE fV hE hV Z (k • X) = k • psiZ φ hφ fE fV hE hV Z X
  | [], _ => funext fun t => Fin.elim0 t
  | c :: Z, X => by
    rw [psiZ_cons, psiZ_cons]
    have h1 : rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) (k • X) =
      k • rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) X := rfl
    have h2 : rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) (k • X) =
      k • rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) X := rfl
    rw [h1, h2, psiZ_smul k Z]
    refine Eq.trans ?_ (append_smul _ _ _).symm
    congr 1

theorem psiZ_injective : ∀ (Z : TensorShape),
    Function.Injective (psiZ (K := K) φ hφ fE fV hE hV Z)
  | [], X, Y, _ => by
    ext r j
    exact Fin.elim0 (finCongr (by simp [shapeDim]) (finProdFinEquiv.symm r).2)
  | c :: Z, X, Y, h => by
    rw [psiZ_cons, psiZ_cons] at h
    have hL : rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) X =
        rowsL (a := a) (m := compDim d c) (n := shapeDim d Z) Y := by
      refine vecC_injective ?_
      funext t
      have := congrFun h (Fin.castAdd _ (finCongr (compDim_ext φ hφ fE fV hE hV c).symm t))
      simpa [Fin.append_left, psiC] using this
    have hR : rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) X =
        rowsR (a := a) (m := compDim d c) (n := shapeDim d Z) Y := by
      refine psiZ_injective Z ?_
      funext t
      have := congrFun h (Fin.natAdd _ t)
      simpa [Fin.append_right] using this
    ext r j
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective r
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · have := congrFun (congrFun hL (finProdFinEquiv (i, k))) j
      simp only [rowsL, Equiv.symm_apply_apply] at this
      exact this
    · have := congrFun (congrFun hR (finProdFinEquiv (i, k))) j
      simp only [rowsR, Equiv.symm_apply_apply] at this
      exact this

/-- `psiZ` as a linear map. -/
def psiZL (Z : TensorShape) : Matrix (Fin (a * shapeDim d Z)) (Fin e) K →ₗ[K]
    (Fin (shapeDim d' (Z.map (ext φ fE fV))) → K) where
  toFun := psiZ φ hφ fE fV hE hV Z
  map_add' := psiZ_add φ hφ fE fV hE hV Z
  map_smul' k X := psiZ_smul φ hφ fE fV hE hV k Z X

end HomShape

end GroupIso.W4DMisc
