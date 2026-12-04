import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Pos
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Math

/-!
# The unbalanced one-pair pattern: the canonical pencil and its covariance

The pencil of the low-rank case of `tensor:g7-unbalanced-pairing`:
`D̃_v : Y → C ⊕ F`, `y ↦ (T(v, y), Q(v, y))` for `v ∈ X`. The value `Q(v, y)` of the pairing is
written over `F_p` through a listed basis `η_1, …, η_n` of the invariant pairings
`B_i = (V_j ⊗ V_l)^D` (`tensor:pairing-map-its-parameters`), as the vector `(η_k(v, y))_k ∈ F_p^n`; this is the
paired value `Q(v, y) ∈ F` in the coordinates of the `F_p`-dual of `B_i ≅ F` (`tensor:writing-pairing-maps-coordinates`: the invariant forms are `(y, z) ↦ Tr(t b(y, z))`).

* `qmat η v`: the matrix of `y ↦ (η_k(v, y))_k`; `pen T η v`: the matrix of `D̃_v`, with the
  `d_i` rows of `con_v(T)` above the `n` rows of `qmat η v`; `penS T η`: the space
  `𝓑_T = {D̃_v : v ∈ X}` (`tensor:g7-unbalanced-pairing`).
* `blk A B D`: the block upper triangular matrix `[[A, B], [0, D]]`; `blk_injective`.
* `pen_cov`: **covariance of the pencil for the affine equation** (`tensor:g7-unbalanced-pairing`): if `h`
  maps `T` to `T' = ρ_h T + c_h` with `c_h ∈ J(Z)` (so that `con_v(c_h) = U Q_v`), and acts on the
  pairing values by `τ` (`Q_{h v} = τ Q_v ρ_l(h)^T`), then
  `D̃'_{h v} = [[ρ_i(h), U τ], [0, τ]] D̃_v ρ_l(h)^T`: the output map is
  `(d, s) ↦ (h_C d + u_h(τ_h s), τ_h s)`.
* `penS_cov`: hence `𝓑_{T'}` is the image of `𝓑_T` under the conjugation by these maps.
* `ι₁`, `comap_map_blk`: the first block `C ⊕ 0`; the output map carries `E ∩ (C ⊕ 0)` to
  `ρ_i(h) (E ∩ (C ⊕ 0))` (`tensor:g7-unbalanced-pairing`: "The output shear acts trivially on its
  last-coordinate kernel, so every affine solution satisfies `h_C E_0 = E'_0`").

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Unbal

open Matrix Module
open GroupIso.ThreeTensor (img bnum IsSmallestMin conjMap conjMap_apply)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.W9Deep (othJ othL)

section Pen

variable {K : Type*} [Field K] {d : ℕ → ℕ} {i : ℕ} (hi : i < 3) {nB : ℕ}

/-- The matrix of `y ↦ (η_k(v, y))_k` (the paired value `Q(v, y)` in coordinates). -/
noncomputable def qmat (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K)
    (v : Fin (d (othJ i)) → K) : Matrix (Fin nB) (Fin (d (othL i))) K :=
  fun k c => qrow d (η k) v c

/-- **The matrix of the pencil member `D̃_v`** (`tensor:g7-unbalanced-pairing`): the rows of `con_v(T)`
followed by the rows of `qmat η v`. -/
noncomputable def pen (T : Fin (shapeDim d rootShape) → K)
    (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K) (v : Fin (d (othJ i)) → K) :
    Matrix (Fin (d i + nB)) (Fin (d (othL i))) K :=
  fun r c => Fin.addCases (motive := fun _ => K) (fun a => con d hi v T a c)
    (fun k => qmat η v k c) r

/-- **The block upper triangular matrix** `[[A, B], [0, D]]`. -/
def blk {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin a) (Fin b) K)
    (D : Matrix (Fin b) (Fin b) K) : Matrix (Fin (a + b)) (Fin (a + b)) K :=
  fun r r' => Fin.addCases (motive := fun _ => K)
    (fun x => Fin.addCases (motive := fun _ => K) (fun x' => A x x') (fun k' => B x k') r')
    (fun k => Fin.addCases (motive := fun _ => K) (fun _ => 0) (fun k' => D k k') r') r

variable {hi}

@[simp] theorem pen_castAdd (T : Fin (shapeDim d rootShape) → K)
    (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K) (v : Fin (d (othJ i)) → K) (a : Fin (d i))
    (c : Fin (d (othL i))) : pen hi T η v (Fin.castAdd nB a) c = con d hi v T a c := by
  simp [pen]

@[simp] theorem pen_natAdd (T : Fin (shapeDim d rootShape) → K)
    (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K) (v : Fin (d (othJ i)) → K) (k : Fin nB)
    (c : Fin (d (othL i))) : pen hi T η v (Fin.natAdd (d i) k) c = qmat η v k c := by
  simp [pen]

section Blk

variable {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin a) (Fin b) K)
  (D : Matrix (Fin b) (Fin b) K)

@[simp] theorem blk_cc (x x' : Fin a) : blk A B D (Fin.castAdd b x) (Fin.castAdd b x') = A x x' := by
  simp [blk]

@[simp] theorem blk_cn (x : Fin a) (k' : Fin b) :
    blk A B D (Fin.castAdd b x) (Fin.natAdd a k') = B x k' := by
  simp [blk]

@[simp] theorem blk_nc (k : Fin b) (x' : Fin a) :
    blk A B D (Fin.natAdd a k) (Fin.castAdd b x') = 0 := by
  simp [blk]

@[simp] theorem blk_nn (k k' : Fin b) : blk A B D (Fin.natAdd a k) (Fin.natAdd a k') = D k k' := by
  simp [blk]

/-- The first block `C ⊕ 0` of `C ⊕ F`. -/
def ι₁ : (Fin a → K) →ₗ[K] (Fin (a + b) → K) where
  toFun e r := Fin.addCases (motive := fun _ => K) (fun x => e x) (fun _ => 0) r
  map_add' e e' := by
    funext r; refine Fin.addCases (fun x => ?_) (fun k => ?_) r <;> simp
  map_smul' c e := by
    funext r; refine Fin.addCases (fun x => ?_) (fun k => ?_) r <;> simp

@[simp] theorem ι₁_castAdd (e : Fin a → K) (x : Fin a) : ι₁ (b := b) e (Fin.castAdd b x) = e x := by
  simp [ι₁]

@[simp] theorem ι₁_natAdd (e : Fin a → K) (k : Fin b) : ι₁ (b := b) e (Fin.natAdd a k) = 0 := by
  simp [ι₁]

theorem ι₁_injective : Function.Injective (ι₁ (K := K) (a := a) (b := b)) := by
  intro e e' h
  funext x
  have := congrFun h (Fin.castAdd b x)
  simpa using this

theorem blk_mulVec_castAdd (y : Fin (a + b) → K) (x : Fin a) :
    (blk A B D *ᵥ y) (Fin.castAdd b x) =
      (A *ᵥ fun x' => y (Fin.castAdd b x')) x + (B *ᵥ fun k' => y (Fin.natAdd a k')) x := by
  simp [mulVec, dotProduct, Fin.sum_univ_add]

theorem blk_mulVec_natAdd (y : Fin (a + b) → K) (k : Fin b) :
    (blk A B D *ᵥ y) (Fin.natAdd a k) = (D *ᵥ fun k' => y (Fin.natAdd a k')) k := by
  simp [mulVec, dotProduct, Fin.sum_univ_add]

/-- The output map preserves the first block. -/
theorem blk_ι₁ (e : Fin a → K) : blk A B D *ᵥ ι₁ e = ι₁ (A *ᵥ e) := by
  have h0 : (fun _ : Fin b => (0 : K)) = 0 := rfl
  funext r
  refine Fin.addCases (fun x => ?_) (fun k => ?_) r
  · rw [blk_mulVec_castAdd]
    simp only [ι₁_castAdd, ι₁_natAdd, h0, mulVec_zero, Pi.zero_apply, add_zero]
  · rw [blk_mulVec_natAdd]
    simp only [ι₁_natAdd, h0, mulVec_zero, Pi.zero_apply]

theorem blk_mul_castAdd {n : ℕ} (X : Matrix (Fin (a + b)) (Fin n) K) (x : Fin a) (c : Fin n) :
    (blk A B D * X) (Fin.castAdd b x) c =
      (A * Matrix.of fun x' c => X (Fin.castAdd b x') c) x c +
        (B * Matrix.of fun k' c => X (Fin.natAdd a k') c) x c := by
  simp [Matrix.mul_apply, Fin.sum_univ_add]

theorem blk_mul_natAdd {n : ℕ} (X : Matrix (Fin (a + b)) (Fin n) K) (k : Fin b) (c : Fin n) :
    (blk A B D * X) (Fin.natAdd a k) c = (D * Matrix.of fun k' c => X (Fin.natAdd a k') c) k c := by
  simp [Matrix.mul_apply, Fin.sum_univ_add]

variable {A B D}

/-- **A block triangular matrix with invertible diagonal blocks is injective.** -/
theorem blk_injective {A' : Matrix (Fin a) (Fin a) K} {D' : Matrix (Fin b) (Fin b) K}
    (hA : A' * A = 1) (hD : D' * D = 1) : Function.Injective (blk A B D).mulVec := by
  have hinjA : Function.Injective A.mulVec := fun x y h => by
    have := congrArg (A' *ᵥ ·) h
    simpa [mulVec_mulVec, hA] using this
  have hinjD : Function.Injective D.mulVec := fun x y h => by
    have := congrArg (D' *ᵥ ·) h
    simpa [mulVec_mulVec, hD] using this
  have key : ∀ y : Fin (a + b) → K, blk A B D *ᵥ y = 0 → y = 0 := by
    intro y hy'
    have h2 : (fun k' => y (Fin.natAdd a k')) = 0 := by
      apply hinjD
      funext k
      have := congrFun hy' (Fin.natAdd a k)
      rw [blk_mulVec_natAdd] at this
      rw [this, mulVec_zero]
      rfl
    have h1 : (fun x' => y (Fin.castAdd b x')) = 0 := by
      apply hinjA
      funext x
      have := congrFun hy' (Fin.castAdd b x)
      rw [blk_mulVec_castAdd, h2, mulVec_zero, Pi.zero_apply, add_zero] at this
      rw [this, mulVec_zero]
      rfl
    funext r
    refine Fin.addCases (fun x => ?_) (fun k => ?_) r
    · exact congrFun h1 x
    · exact congrFun h2 k
  intro y z hyz
  have := key (y - z) (by rw [mulVec_sub, hyz, sub_self])
  exact sub_eq_zero.1 this

/-- **The output map carries `E ∩ (C ⊕ 0)` to `A (E ∩ (C ⊕ 0))`** (`tensor:g7-unbalanced-pairing`). -/
theorem comap_map_blk {D' : Matrix (Fin b) (Fin b) K} (hD : D' * D = 1)
    (E : Submodule K (Fin (a + b) → K)) :
    (E.map (Matrix.toLin' (blk A B D))).comap ι₁ = (E.comap ι₁).map (Matrix.toLin' A) := by
  have hinjD : Function.Injective D.mulVec := fun x y h => by
    have := congrArg (D' *ᵥ ·) h
    simpa [mulVec_mulVec, hD] using this
  ext e'
  simp only [Submodule.mem_comap, Submodule.mem_map, Matrix.toLin'_apply]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have h2 : (fun k' => x (Fin.natAdd a k')) = 0 := by
      apply hinjD
      funext k
      have := congrFun hxe (Fin.natAdd a k)
      rw [blk_mulVec_natAdd, ι₁_natAdd] at this
      rw [this, mulVec_zero]
      rfl
    have hx1 : x = ι₁ (fun x' => x (Fin.castAdd b x')) := by
      funext r
      refine Fin.addCases (fun x' => ?_) (fun k => ?_) r
      · simp
      · rw [ι₁_natAdd]; exact congrFun h2 k
    refine ⟨fun x' => x (Fin.castAdd b x'), by rw [← hx1]; exact hx, ?_⟩
    apply ι₁_injective (b := b)
    rw [← blk_ι₁ A B D, ← hx1, hxe]
  · rintro ⟨e, he, rfl⟩
    exact ⟨ι₁ e, he, blk_ι₁ A B D e⟩

end Blk

/-! ### The pencil as a space of linear maps -/

/-- The pencil `v ↦ D̃_v` as a linear map. -/
noncomputable def penV (hi : i < 3) (T : Fin (shapeDim d rootShape) → K)
    (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K) :
    (Fin (d (othJ i)) → K) →ₗ[K] ((Fin (d (othL i)) → K) →ₗ[K] (Fin (d i + nB) → K)) where
  toFun v := Matrix.toLin' (pen hi T η v)
  map_add' v v' := by
    rw [← map_add]
    congr 1
    ext r c
    refine Fin.addCases (fun a => ?_) (fun k => ?_) r
    · simp [con_add_left]
    · simp [qmat, qrow_add_left]
  map_smul' a v := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext r c
    refine Fin.addCases (fun x => ?_) (fun k => ?_) r
    · simp [con_smul_left]
    · simp [qmat, qrow_smul_left]

/-- **The pencil space** `𝓑_T = {D̃_v : v ∈ X}` (`tensor:g7-unbalanced-pairing`). -/
noncomputable def penS (hi : i < 3) (T : Fin (shapeDim d rootShape) → K)
    (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K) :
    Submodule K ((Fin (d (othL i)) → K) →ₗ[K] (Fin (d i + nB) → K)) :=
  LinearMap.range (penV hi T η)

theorem penS_eq_span (T : Fin (shapeDim d rootShape) → K)
    (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K) :
    penS hi T η = Submodule.span K
      (Set.range fun s : Fin (d (othJ i)) => Matrix.toLin' (pen hi T η (Pi.single s 1))) := by
  rw [penS, LinearMap.range_eq_map, ← (Pi.basisFun K (Fin (d (othJ i)))).span_eq,
    Submodule.map_span, ← Set.range_comp]
  congr 1
  ext s
  simp [penV]

/-! ### Covariance -/

/-- **Covariance of the pencil for the affine equation** (`tensor:g7-unbalanced-pairing`): if
`T' = M T + T_c` with `con_v(T_c) = U Q_v` for all `v` (the translation lies in `J(Z)`) and
`Q_{(M_j^{-1})^T v} = τ Q_v M_l^T` (the action on the pairing values), then
`D̃'_{(M_j^{-1})^T v} = [[M_i, U τ], [0, τ]] D̃_v M_l^T`. -/
theorem pen_cov (p : ℕ) (M : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) K)
    (hM : (M (othJ i))⁻¹ * M (othJ i) = 1) (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K)
    (τ : Matrix (Fin nB) (Fin nB) K)
    (hτ : ∀ v, qmat η ((M (othJ i))⁻¹ᵀ *ᵥ v) = τ * qmat η v * (M (othL i))ᵀ)
    (U : Matrix (Fin (d i)) (Fin nB) K) {T Tc : Fin (shapeDim d rootShape) → K}
    (hU : ∀ v, con d hi v Tc = U * qmat η v) (v : Fin (d (othJ i)) → K) :
    pen hi (shapeMat p d M rootShape *ᵥ T + Tc) η ((M (othJ i))⁻¹ᵀ *ᵥ v) =
      blk (M i) (U * τ) τ * pen hi T η v * (M (othL i))ᵀ := by
  have htop : (Matrix.of fun x c => (pen hi T η v * (M (othL i))ᵀ) (Fin.castAdd nB x) c) =
      con d hi v T * (M (othL i))ᵀ := by
    ext x c
    simp only [Matrix.of_apply, Matrix.mul_apply, pen_castAdd]
  have hbot : (Matrix.of fun k c => (pen hi T η v * (M (othL i))ᵀ) (Fin.natAdd (d i) k) c) =
      qmat η v * (M (othL i))ᵀ := by
    ext k c
    simp only [Matrix.of_apply, Matrix.mul_apply, pen_natAdd]
  ext r c
  refine Fin.addCases (fun a => ?_) (fun k => ?_) r
  · rw [Matrix.mul_assoc (blk _ _ _), blk_mul_castAdd, htop, hbot, pen_castAdd, con_add_right,
      con_cov p hi M hM, hU, hτ, Matrix.add_apply]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc (blk _ _ _), blk_mul_natAdd, hbot, pen_natAdd, hτ]
    simp only [Matrix.mul_assoc]

/-- **Ranges of covariant families**: if `F' (r v) = φ (F v)` for a bijective `r`, then the range
of `F'` is the image of the range of `F`. -/
theorem range_cov {R X V W : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (F : X →ₗ[R] V) (F' : X →ₗ[R] W) (φ : V →ₗ[R] W)
    (r : X → X) (hr : Function.Surjective r) (h : ∀ v, F' (r v) = φ (F v)) :
    LinearMap.range F' = (LinearMap.range F).map φ := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := hr x
    exact ⟨F v, ⟨v, rfl⟩, (h v).symm⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨r v, h v⟩

end Pen

end GroupIso.W17Unbal
