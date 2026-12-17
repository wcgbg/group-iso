import GroupIso.Deg2.R2.ConvPres

/-!
# Tensor products of linear maps between tensor modules

`def:tensor-module`, `transport:substituting-an-auxiliary-presentation` (`transport:section`) and `transport:transport-quotient-its-affine-equation` (the
substitution map `η`: in each labelled tensor summand, the tensor product of the maps of its
factors, and the direct sum over the summands).

For dimension functions `ra`, `ca` and families of rectangular matrices `M i`, `Md i`
(`ra i × ca i`), `shapeMatR ra ca M Md Z` is the block-diagonal sum, over the summands of the
shape `Z`, of the Kronecker products of the factor matrices, `M` for a factor and `Md` for a dual
factor. It is a `shapeDim ra Z × shapeDim ca Z` matrix.

* `shapeMatR_mul`: functoriality, `shapeMatR M Md · shapeMatR N Nd = shapeMatR (M N) (Md Nd)`.
* `shapeMatR_one`: identities give the identity.
* `shapeMat_eq_shapeMatR`: over `F_p`, the matrix `shapeMat` of an element on a tensor module is
  `shapeMatR` with the matrices `ρ_i(h)` and their inverse transposes (Frobenius twists are
  trivial over `F_p`).
-/

namespace GroupIso.Deg2.W3Convert

open Matrix

noncomputable section

variable {K : Type*} [CommRing K]

/-- The Kronecker product of rectangular matrices, indexed by `Fin (a * c) × Fin (b * e)`. -/
def kronR {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin c) (Fin e) K) :
    Matrix (Fin (a * c)) (Fin (b * e)) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)

/-- The block-diagonal sum of rectangular matrices. -/
def blockSumR {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin c) (Fin e) K) :
    Matrix (Fin (a + c)) (Fin (b + e)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem kronR_mul {a b b' c e e' : ℕ} (A : Matrix (Fin a) (Fin b) K)
    (A' : Matrix (Fin b) (Fin b') K) (B : Matrix (Fin c) (Fin e) K)
    (B' : Matrix (Fin e) (Fin e') K) : kronR (A * A') (B * B') = kronR A B * kronR A' B' := by
  simp only [kronR, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem blockSumR_mul {a b b' c e e' : ℕ} (A : Matrix (Fin a) (Fin b) K)
    (A' : Matrix (Fin b) (Fin b') K) (B : Matrix (Fin c) (Fin e) K)
    (B' : Matrix (Fin e) (Fin e') K) :
    blockSumR (A * A') (B * B') = blockSumR A B * blockSumR A' B' := by
  simp only [blockSumR, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

variable (ra ca : ℕ → ℕ)

/-- The matrix of a factor: `M` for a factor, `Md` for a dual factor. -/
def facMatR (M Md : (i : ℕ) → Matrix (Fin (ra i)) (Fin (ca i)) K) (f : Factor) :
    Matrix (Fin (ra f.idx)) (Fin (ca f.idx)) K :=
  if f.dual then Md f.idx else M f.idx

/-- The Kronecker product of the factor matrices of a summand. -/
def compMatR (M Md : (i : ℕ) → Matrix (Fin (ra i)) (Fin (ca i)) K) :
    (c : Component) → Matrix (Fin (compDim ra c)) (Fin (compDim ca c)) K
  | [] => Matrix.of fun _ _ => 1
  | f :: c => kronR (facMatR ra ca M Md f) (compMatR M Md c)

/-- **The tensor product of linear maps between tensor modules**: the block-diagonal sum of the
summand matrices. -/
def shapeMatR (M Md : (i : ℕ) → Matrix (Fin (ra i)) (Fin (ca i)) K) :
    (Z : TensorShape) → Matrix (Fin (shapeDim ra Z)) (Fin (shapeDim ca Z)) K
  | [] => 0
  | c :: Z => blockSumR (compMatR ra ca M Md c) (shapeMatR M Md Z)

variable {ra ca} {cb : ℕ → ℕ}

theorem facMatR_mul (M Md : (i : ℕ) → Matrix (Fin (ra i)) (Fin (ca i)) K)
    (N Nd : (i : ℕ) → Matrix (Fin (ca i)) (Fin (cb i)) K) (f : Factor) :
    facMatR ra cb (fun i => M i * N i) (fun i => Md i * Nd i) f =
      facMatR ra ca M Md f * facMatR ca cb N Nd f := by
  unfold facMatR; split <;> rfl

theorem compMatR_mul (M Md : (i : ℕ) → Matrix (Fin (ra i)) (Fin (ca i)) K)
    (N Nd : (i : ℕ) → Matrix (Fin (ca i)) (Fin (cb i)) K) (c : Component) :
    compMatR ra cb (fun i => M i * N i) (fun i => Md i * Nd i) c =
      compMatR ra ca M Md c * compMatR ca cb N Nd c := by
  induction c with
  | nil =>
    ext a b
    simp only [compMatR, Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    simp [compDim]
  | cons f c ih =>
    simp only [compMatR, ih, facMatR_mul]
    exact kronR_mul _ _ _ _

/-- **Functoriality** of the tensor product of maps. -/
theorem shapeMatR_mul (M Md : (i : ℕ) → Matrix (Fin (ra i)) (Fin (ca i)) K)
    (N Nd : (i : ℕ) → Matrix (Fin (ca i)) (Fin (cb i)) K) (Z : TensorShape) :
    shapeMatR ra cb (fun i => M i * N i) (fun i => Md i * Nd i) Z =
      shapeMatR ra ca M Md Z * shapeMatR ca cb N Nd Z := by
  induction Z with
  | nil => ext a; exact absurd a.2 (by simp [shapeDim])
  | cons c Z ih =>
    simp only [shapeMatR, ih, compMatR_mul]
    exact blockSumR_mul _ _ _ _

theorem compMatR_one (c : Component) :
    compMatR ra ra (fun i => (1 : Matrix (Fin (ra i)) (Fin (ra i)) K)) (fun _ => 1) c = 1 := by
  induction c with
  | nil =>
    ext a b
    have hab : a = b := Fin.ext (by
      have ha := a.2; have hb := b.2; simp only [compDim, List.map_nil, List.prod_nil] at ha hb
      omega)
    subst hab
    simp [compMatR]
  | cons f c ih =>
    simp only [compMatR, ih, facMatR, ite_self]
    exact kron_one

/-- Identities give the identity. -/
theorem shapeMatR_one (Z : TensorShape) :
    shapeMatR ra ra (fun i => (1 : Matrix (Fin (ra i)) (Fin (ra i)) K)) (fun _ => 1) Z = 1 := by
  induction Z with
  | nil => ext a; exact absurd a.2 (by simp [shapeDim])
  | cons c Z ih =>
    simp only [shapeMatR, ih, compMatR_one]
    exact blockSum_one

/-- Over `F_p`, the matrix of an element on a tensor module is the tensor product of the matrices
`ρ_i(h)` and their inverse transposes: Frobenius twists are trivial over `F_p`. -/
theorem shapeMat_eq_shapeMatR {p : ℕ} [Fact p.Prime] (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (Z : TensorShape) :
    shapeMat p d M Z = shapeMatR d d M (fun i => ((M i)⁻¹)ᵀ) Z := by
  have hf : ∀ f : Factor, factorMat p d M f = facMatR d d M (fun i => ((M i)⁻¹)ᵀ) f := by
    intro f
    obtain ⟨i, b, t⟩ := f
    have e : (M i).map (· ^ (p ^ t)) = M i := by
      ext a c
      simp only [Matrix.map_apply, ZMod.pow_card_pow]
    simp only [factorMat, facMatR, e]
  have hc : ∀ c : Component, compMat p d M c = compMatR d d M (fun i => ((M i)⁻¹)ᵀ) c := by
    intro c
    induction c with
    | nil =>
      ext a b
      have hab : a = b := Fin.ext (by
        have ha := a.2; have hb := b.2; simp only [compDim, List.map_nil, List.prod_nil] at ha hb
        omega)
      subst hab
      simp [compMat, compMatR]
    | cons f c ih => simp only [compMat, compMatR, ih, hf]; rfl
  induction Z with
  | nil => ext a; exact absurd a.2 (by simp [shapeDim])
  | cons c Z ih => simp only [shapeMat, shapeMatR, ih, hc]; rfl

end

end GroupIso.Deg2.W3Convert
