import GroupIso.ThreeTensor.TTI2.Deep.G2.AltLift

/-!
# Step G2 for an alternating component: the linear algebra of the presentation

`tensor:degree-two-exit`: "The substitutions give an invariant subspace
`Ũ ≤ Z'` and an equivariant surjection `q : Ũ ↠ Z`. Then `N ≅ q^{-1}(N)/ker q`."

At the position `k` the data are matrices: `ε = E` (`dim V_k × a m`), the letter sums `Σ`
(`m × a m`), a section `S` of `E` on `ker Σ = P_aug ⊗ F_p^m` (`E S = 1`, `Σ S = 0`) and a basis `K`
of `ker E ∩ ker Σ`. On the triple tensor products they act factorwise (`tmapN (posN k ·)`):
`q = E ⊗ 1 ⊗ 1`, `S ⊗ 1 ⊗ 1`, `Σ ⊗ 1 ⊗ 1`, `K ⊗ 1 ⊗ 1` up to the position.

* `exists_mul_eq_of_ker`: a matrix vanishing on `ker A` factors through `A`;
* `exists_decomp`: `1 = S E + K G + X Σ` for some `G`, `X`;
* `tmapN_pos_comp`, `tmapN_upd_pos`, `tmapN_pos_upd`: composition at the position is the matrix
  product.

These give, in `TTI2/Deep/G2/AltCoord.lean`, `q ∘ (S ⊗ 1 ⊗ 1) = 1`, `Σ ∘ (S ⊗ 1 ⊗ 1) = 0`, the
vanishing of `q` and `Σ` on the image of `K ⊗ 1 ⊗ 1` and its converse (`ql_Sl`, `Sgl_Sl`,
`ql_Kl`, `Sgl_Kl`, `exists_Kl`), and in `TTI2/Deep/G2/AltRepA.lean` the invariance of
`Ũ = ker(Σ ⊗ 1 ⊗ 1)` and the equivariance of `q` on it (`SgL_alt`, `qL_alt`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.W4Deep (Tri)

section Mat

variable {K : Type*} [Field K]

/-- **A matrix vanishing on `ker A` factors through `A`.** -/
theorem exists_mul_eq_of_ker {a b c : ℕ} (Z : Matrix (Fin a) (Fin b) K)
    (A : Matrix (Fin c) (Fin b) K) (h : ∀ v, A *ᵥ v = 0 → Z *ᵥ v = 0) :
    ∃ X : Matrix (Fin a) (Fin c) K, Z = X * A := by
  set Al := Matrix.mulVecLin A
  set Zl := Matrix.mulVecLin Z
  have hker : LinearMap.ker Al ≤ LinearMap.ker Zl := fun v hv => h v hv
  let f0 : ((Fin b → K) ⧸ LinearMap.ker Al) →ₗ[K] (Fin a → K) := (LinearMap.ker Al).liftQ Zl hker
  let e := Al.quotKerEquivRange
  let f1 : LinearMap.range Al →ₗ[K] (Fin a → K) := f0.comp e.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f1
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have hv : g (A *ᵥ v) = f1 ⟨A *ᵥ v, v, rfl⟩ := by
    rw [← hg]; rfl
  rw [hv]
  have he : e.symm ⟨A *ᵥ v, v, rfl⟩ = Submodule.Quotient.mk v := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  show Z *ᵥ v = f0 (e.symm ⟨A *ᵥ v, v, rfl⟩)
  rw [he]
  rfl

/-- **The decomposition `1 = S E + K G + X Σ`.** -/
theorem exists_decomp {dk am m r : ℕ} (E : Matrix (Fin dk) (Fin am) K)
    (S : Matrix (Fin am) (Fin dk) K) (Sg : Matrix (Fin m) (Fin am) K)
    (Km : Matrix (Fin am) (Fin r) K) (hES : E * S = 1) (hSS : Sg * S = 0)
    (hinj : ∀ w, Km *ᵥ w = 0 → w = 0)
    (hspan : ∀ v, E *ᵥ v = 0 → Sg *ᵥ v = 0 → ∃ w, Km *ᵥ w = v) :
    ∃ (G : Matrix (Fin r) (Fin am) K) (X : Matrix (Fin am) (Fin m) K),
      S * E + Km * G + X * Sg = 1 := by
  have hKinj : LinearMap.ker (Matrix.mulVecLin Km) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    exact (Submodule.mem_bot K).2 (hinj w hw)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hKinj
  set Lk := LinearMap.toMatrix' g
  have hLk : ∀ w, Lk *ᵥ (Km *ᵥ w) = w := fun w => by
    rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun f => f w) hg
  set G := Lk * (1 - S * E)
  have hZ : ∀ v, Sg *ᵥ v = 0 → (1 - S * E - Km * G) *ᵥ v = 0 := by
    intro v hv
    have h1 : E *ᵥ ((1 - S * E) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hES,
        Matrix.one_mul, sub_self, Matrix.zero_mulVec]
    have h2 : Sg *ᵥ ((1 - S * E) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSS,
        Matrix.zero_mul, sub_zero, hv]
    obtain ⟨w, hw⟩ := hspan _ h1 h2
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← hw]
    simp only [G, ← Matrix.mulVec_mulVec]
    rw [← hw, hLk, sub_self]
  obtain ⟨X, hX⟩ := exists_mul_eq_of_ker _ Sg hZ
  refine ⟨G, X, ?_⟩
  rw [← hX]
  abel

end Mat

/-! ### Matrices at one position of a triple tensor product -/

section Pos

variable {F : Type*} [CommRing F] {k : ℕ}

theorem rv_mul {a b c : ℕ} (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F)
    {i j : ℕ} (hi : i < a) (hj : j < c) :
    ∑ t : Fin b, rv X i t * rv Y t j = rv (X * Y) i j := by
  simp only [rv, hi, hj, and_true, Fin.is_lt, dite_true, Matrix.mul_apply]

/-- **Composition at the position `k` is the matrix product.** -/
theorem tmapN_pos_comp (hk : k < 3) {n m n' : ℕ → ℕ} (hmn : ∀ i < 3, i ≠ k → n i ≤ m i)
    {a b c : ℕ} (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) (ha : n k = a)
    (hb : m k = b) (hc : n' k = c) (u : Tri n' → F) :
    tmapN (posN k (rv X)) n m (tmapN (posN k (rv Y)) m n' u) =
      tmapN (posN k (rv (X * Y))) n n' u := by
  rw [tmapN_tmapN, tmapN_congr (fun i hi a' ha' c' hc' =>
    mulN_posN_posN hk hmn (rv X) (rv Y) i hi a' ha' c' hc')]
  refine congrFun (congrArg _ (tmapN_congr fun i hi a' ha' c' hc' => ?_)) u
  by_cases h : i = k
  · rw [h] at ha' hc'
    simp only [posN, h, ↓reduceIte]
    rw [← rv_mul X Y (ha ▸ ha') (hc ▸ hc')]
    rw [Fin.sum_univ_eq_sum_range (fun t => rv X a' t * rv Y t c') (m k),
      Fin.sum_univ_eq_sum_range (fun t => rv X a' t * rv Y t c') b, hb]
  · simp only [posN, h, ↓reduceIte]

/-- The identity matrix at the position `k` is the identity. -/
theorem tmapN_pos_one (_hk : k < 3) {n : ℕ → ℕ} {a : ℕ} (ha : n k = a) (u : Tri n → F) :
    tmapN (posN k (rv (1 : Matrix (Fin a) (Fin a) F))) n n u = u := by
  rw [tmapN_congr (B := idN) fun i hi a' ha' c' hc' => ?_, tmapN_idN]
  by_cases h : i = k
  · rw [h] at ha' hc'
    simp only [posN, idN, h, ↓reduceIte, rv, ha ▸ ha', ha ▸ hc', and_self, dite_true,
      Matrix.one_apply, Fin.mk.injEq]
  · simp only [posN, idN, h, ↓reduceIte]

/-- The zero matrix at the position `k` is zero. -/
theorem tmapN_pos_zero (hk : k < 3) {n n' : ℕ → ℕ} {a c : ℕ} (u : Tri n' → F) :
    tmapN (posN k (rv (0 : Matrix (Fin a) (Fin c) F))) n n' u = 0 := by
  have : rv (0 : Matrix (Fin a) (Fin c) F) = 0 := by
    funext i j; simp [rv]
  rw [this]
  exact tmapN_posN_zero hk n n' u

/-- Additivity at the position `k`. -/
theorem tmapN_pos_add (hk : k < 3) {n n' : ℕ → ℕ} {a c : ℕ} (X Y : Matrix (Fin a) (Fin c) F)
    (u : Tri n' → F) :
    tmapN (posN k (rv (X + Y))) n n' u =
      tmapN (posN k (rv X)) n n' u + tmapN (posN k (rv Y)) n n' u := by
  have : rv (X + Y) = rv X + rv Y := by
    funext i j; simp only [rv, Pi.add_apply]; split_ifs <;> simp
  rw [this]
  exact tmapN_posN_add hk _ _ n n' u

/-- Composition of a modified family with a position family. -/
theorem tmapN_upd_pos (_hk : k < 3) {n m n' : ℕ → ℕ} (hmn : ∀ i < 3, i ≠ k → n' i ≤ m i)
    (A : ℕ → ℕ → ℕ → F) {a b c : ℕ} (X : Matrix (Fin a) (Fin b) F)
    (Y : Matrix (Fin b) (Fin c) F) (ha : n k = a) (hb : m k = b) (hc : n' k = c)
    (u : Tri n' → F) :
    tmapN (upd k A (rv X)) n m (tmapN (posN k (rv Y)) m n' u) =
      tmapN (upd k A (rv (X * Y))) n n' u := by
  rw [tmapN_tmapN, posN_eq_upd, mulN_upd]
  refine congrFun (congrArg _ (tmapN_congr fun i hi a' ha' c' hc' => ?_)) u
  refine upd_congr (fun i hi hik a' ha' c' hc' => ?_) (fun a' ha' c' hc' => ?_) i hi a' ha' c' hc'
  · simp only [mulN, idN]
    rw [Finset.sum_eq_single ⟨c', lt_of_lt_of_le hc' (hmn i hi hik)⟩]
    · simp
    · intro t _ ht
      have : (t : ℕ) ≠ c' := fun h => ht (Fin.ext h)
      simp [this]
    · simp
  · rw [← rv_mul X Y (ha ▸ ha') (hc ▸ hc'),
      Fin.sum_univ_eq_sum_range (fun t => rv X a' t * rv Y t c') (m k),
      Fin.sum_univ_eq_sum_range (fun t => rv X a' t * rv Y t c') b, hb]

/-- Composition of a position family with a modified family. -/
theorem tmapN_pos_upd (_hk : k < 3) {n m n' : ℕ → ℕ} (hmn : ∀ i < 3, i ≠ k → n i ≤ m i)
    (B : ℕ → ℕ → ℕ → F) {a b c : ℕ} (X : Matrix (Fin a) (Fin b) F)
    (Y : Matrix (Fin b) (Fin c) F) (ha : n k = a) (hb : m k = b) (hc : n' k = c)
    (u : Tri n' → F) :
    tmapN (posN k (rv X)) n m (tmapN (upd k B (rv Y)) m n' u) =
      tmapN (upd k B (rv (X * Y))) n n' u := by
  rw [tmapN_tmapN, posN_eq_upd, mulN_upd]
  refine congrFun (congrArg _ (tmapN_congr fun i hi a' ha' c' hc' => ?_)) u
  refine upd_congr (fun i hi hik a' ha' c' hc' => ?_) (fun a' ha' c' hc' => ?_) i hi a' ha' c' hc'
  · simp only [mulN, idN]
    rw [Finset.sum_eq_single ⟨a', lt_of_lt_of_le ha' (hmn i hi hik)⟩]
    · simp
    · intro t _ ht
      have : a' ≠ (t : ℕ) := fun h => ht (Fin.ext h.symm)
      simp [this]
    · simp
  · rw [← rv_mul X Y (ha ▸ ha') (hc ▸ hc'),
      Fin.sum_univ_eq_sum_range (fun t => rv X a' t * rv Y t c') (m k),
      Fin.sum_univ_eq_sum_range (fun t => rv X a' t * rv Y t c') b, hb]

/-- Additivity at the position `k` of a modified family. -/
theorem tmapN_upd_rv_add (hk : k < 3) (A : ℕ → ℕ → ℕ → F) {n n' : ℕ → ℕ} {a c : ℕ}
    (X Y : Matrix (Fin a) (Fin c) F) (u : Tri n' → F) :
    tmapN (upd k A (rv (X + Y))) n n' u =
      tmapN (upd k A (rv X)) n n' u + tmapN (upd k A (rv Y)) n n' u := by
  have : rv (X + Y) = rv X + rv Y := by
    funext i j; simp only [rv, Pi.add_apply]; split_ifs <;> simp
  rw [this]
  exact tmapN_upd_add hk A _ _ n n' u

end Pos

end GroupIso.W11DeepG2
