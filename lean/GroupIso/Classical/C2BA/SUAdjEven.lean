import GroupIso.Classical.C2BA.SUAdjHom
import GroupIso.Classical.DerivedTransfer

/-!
# The adjoint module of the special unitary group of even dimension in characteristic two

Helpers for `GroupIso.Classical.su_adjoint_h1` (`family:binary-acyclic`,
the even-dimensional case), namespace `GroupIso.Classical.P6bC2BA`:

* `adS`: `End_K(V)` under conjugation; `adS_levU`, `adS_uU`: the Levi and the radical in blocks;
* `levi_su`: the Levi normalization ("Every Levi block of `End_K(V)` is a tensor product of length
  at most two, so normalize a cocycle to zero on `L`"), from `family:finite-gl` (i) for the
  intermediate group `SL_m(K) ≤ {det ∈ K₀} ≤ GL_m(K)` (the hypothesis `hGL`);
* `radical_su`: the radical grades ("The four-factor matching ... leaves only the top block
  `Z ↦ aZ`. This is the coboundary of `a` times the projector onto the first half"), from
  `herm_dual_zero₂` and `herm_nat₂`;
* `su0_adj_h1`: `H^1(SU(σ, hypH), End_K(V)) = 0` ("Restriction to an odd-index subgroup is
  injective in characteristic 2", `parU_index_isUnit`);
* `su_adjoint_h1_even`: the same for every nondegenerate Hermitian form of even dimension, in a
  hyperbolic basis built from an orthonormal one (`unitary_frame`, stated in
  `DerivedTransfer.lean`) and the `2 × 2` blocks `[[1, θ], [1, σ(θ)]]`, `θ + σ(θ) = 1`.
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical GroupIso.Classical.P6Sym Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0 conjGL conjGL_val conjEquiv suI_eq_suG)

variable {K : Type} [Field K]

/-! ## The adjoint representation -/

/-- `End_K(K^ι)` under conjugation, `X ↦ g X g⁻¹`, for a subgroup `G ≤ GL(ι, K)`. -/
noncomputable def adS {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι K)) :
    Representation K G (Matrix ι ι K) where
  toFun g :=
    { toFun := fun X => ((g : GL ι K) : Matrix ι ι K) * X *
        (((g : GL ι K)⁻¹ : GL ι K) : Matrix ι ι K)
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, _root_.mul_inv_rev]

theorem adS_apply {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι K)) (g : G)
    (X : Matrix ι ι K) : adS G g X = ((g : GL ι K) : Matrix ι ι K) * X *
      (((g : GL ι K)⁻¹ : GL ι K) : Matrix ι ι K) := rfl

variable [CharP K 2] {m : ℕ}

/-- The Levi in blocks: `End_K(V)` restricted to `diag(A, A^{-H})` is the sum of the four tensor
products `E ⊗ E^*`, `E ⊗ E^{[f]}`, `(E^{[f]})^* ⊗ E^*`, `(E^{[f]})^* ⊗ E^{[f]}`. -/
theorem adS_levU {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {f : ℕ}
    (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (A : detK0 m σ) (X : Matrix (Ix m) (Ix m) K) :
    adS (su0 m σ) (levU hσσ A) X =
      fromBlocks
        (((twistDualHom 2 m 0 false (A : GL (Fin m) K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          X.toBlocks₁₁ * ((twistDualHom 2 m 0 true (A : GL (Fin m) K) : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K)ᵀ)
        (((twistDualHom 2 m 0 false (A : GL (Fin m) K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          X.toBlocks₁₂ * ((twistDualHom 2 m f false (A : GL (Fin m) K) : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K)ᵀ)
        (((twistDualHom 2 m f true (A : GL (Fin m) K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          X.toBlocks₂₁ * ((twistDualHom 2 m 0 true (A : GL (Fin m) K) : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K)ᵀ)
        (((twistDualHom 2 m f true (A : GL (Fin m) K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          X.toBlocks₂₂ * ((twistDualHom 2 m f false (A : GL (Fin m) K) : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K)ᵀ) := by
  set a := ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  set ai := (((A : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  have hσf : ∀ M : Matrix (Fin m) (Fin m) K, M.map (iterateFrobenius K 2 f) = M.map σ := fun M => by
    ext i j
    simp [hf]
  have h0f : ((twistDualHom 2 m 0 false (A : GL (Fin m) K) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = a := by rw [twistDualHom_false_coe, map_frob_zero]
  have h0t : ((twistDualHom 2 m 0 true (A : GL (Fin m) K) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = aiᵀ := by rw [twistDualHom_true_coe, map_frob_zero]
  have hff : ((twistDualHom 2 m f false (A : GL (Fin m) K) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = (cT σ a)ᵀ := by
    rw [twistDualHom_false_coe, hσf, cT, Matrix.transpose_transpose]
  have hft : ((twistDualHom 2 m f true (A : GL (Fin m) K) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = cT σ ai := by
    rw [twistDualHom_true_coe, hσf]
    rfl
  have hinv : ((((levU hσσ A : su0 m σ) : GL (Ix m) K))⁻¹ : GL (Ix m) K) =
      levUGL σ (A : GL (Fin m) K)⁻¹ := by
    rw [map_inv]
    rfl
  rw [adS_apply, hinv, levU_coe, levUGL_coe, h0f, h0t, hff, hft, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  have e : levUMat σ ((A : GL (Fin m) K)⁻¹) = (fromBlocks aiᵀ 0 0 (cT σ a)ᵀ)ᵀ := by
    rw [levUMat, inv_inv, fromBlocks_transpose, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_zero]
  rw [e, levUMat, sandwich_blocks]
  simp only [Matrix.transpose_transpose]
  rfl

/-- The radical: `u(Z) X u(Z)⁻¹` in blocks. -/
theorem adS_uU (σ : K ≃+* K) (Z : hermS m σ) (X : Matrix (Ix m) (Ix m) K) :
    adS (su0 m σ) (uU σ (Multiplicative.ofAdd Z)) X =
      fromBlocks (X.toBlocks₁₁ + (Z : Matrix (Fin m) (Fin m) K) * X.toBlocks₂₁)
        ((X.toBlocks₁₁ + (Z : Matrix (Fin m) (Fin m) K) * X.toBlocks₂₁) *
            (-(Z : Matrix (Fin m) (Fin m) K)) +
          (X.toBlocks₁₂ + (Z : Matrix (Fin m) (Fin m) K) * X.toBlocks₂₂))
        X.toBlocks₂₁ (X.toBlocks₂₁ * (-(Z : Matrix (Fin m) (Fin m) K)) + X.toBlocks₂₂) := by
  change uMat m (Z : Matrix (Fin m) (Fin m) K) * X * uMat m (-(Z : Matrix (Fin m) (Fin m) K)) = _
  conv_lhs => rw [← fromBlocks_toBlocks X]
  simp only [uMat, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.mul_zero]

/-! ## The Levi -/

omit [CharP K 2] in
theorem slG_le_detK0 (σ : K ≃+* K) : slG K m ≤ detK0 m σ := by
  intro A hA
  have h : (A : Matrix (Fin m) (Fin m) K).det = 1 := by
    simpa using congrArg Units.val (MonoidHom.mem_ker.1 hA)
  change σ (A : Matrix (Fin m) (Fin m) K).det = (A : Matrix (Fin m) (Fin m) K).det
  rw [h, map_one]

/-- `H^1(G, E_{d₁}^{[a]} ⊗ E_{d₂}^{[b]}) = 0` for `G ≤ GL_m(K)` from the tensor module of one
component of length two, in the tensor basis `tensorVec2`. -/
theorem gl_block_h1G (G : Subgroup (GL (Fin m) K)) (a b : ℕ) (d₁ d₂ : Bool)
    (h : H1Zero ((glTensorRep (K := K) (F := K) 2 m [[⟨0, d₁, a⟩, ⟨0, d₂, b⟩]]).comp
      G.subtype)) :
    H1Zero ((sideRep (twistDualHom (K := K) 2 m a d₁) (twistDualHom 2 m b d₂)).comp G.subtype) := by
  refine GroupIso.Classical.h1Zero_of_addEquiv _ _ (tensorVec2 m) (fun g X => ?_) h
  rw [MonoidHom.comp_apply, sideRep_apply, tensorVec2_mul]
  change _ = blockSum (kron (factorMat 2 (fun _ => m)
    (fun _ => glToF (K := K) (F := K) m (g : GL (Fin m) K)) ⟨0, d₁, a⟩)
    (kron (factorMat 2 (fun _ => m) (fun _ => glToF (K := K) (F := K) m (g : GL (Fin m) K))
      ⟨0, d₂, b⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ
    tensorVec2 m X
  rw [factorMat_glToF, factorMat_glToF]
  rfl

/-- **The Levi normalization** (`family:binary-acyclic`): a cocycle of `End_K(V)` restricted to the
Levi `{diag(A, A^{-H}) : det A ∈ K₀}` is a coboundary: each of the four blocks is a tensor product
of length two (`adS_levU`), with no first cohomology by `hGL` (`gl_block_h1G`). -/
theorem levi_su {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {f : ℕ}
    (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype))
    (c : detK0 m σ → Matrix (Ix m) (Ix m) K)
    (hc : ∀ A B, c (A * B) = c A + adS (su0 m σ) (levU hσσ A) (c B)) :
    ∃ β, ∀ A, c A = adS (su0 m σ) (levU hσσ A) β - β := by
  have blk : ∀ (r₁ r₂ : ℕ) (d₁ d₂ : Bool)
      (t : Matrix (Ix m) (Ix m) K → Matrix (Fin m) (Fin m) K),
      (∀ X Y, t (X + Y) = t X + t Y) →
      (∀ A X, t (adS (su0 m σ) (levU hσσ A) X) =
        sideRep (twistDualHom 2 m r₁ d₁) (twistDualHom 2 m r₂ d₂) (A : GL (Fin m) K) (t X)) →
      ∃ β, ∀ A, t (c A) =
        sideRep (twistDualHom 2 m r₁ d₁) (twistDualHom 2 m r₂ d₂) (A : GL (Fin m) K) β - β := by
    intro r₁ r₂ d₁ d₂ t ht hteq
    have h := gl_block_h1G (detK0 m σ) r₁ r₂ d₁ d₂
      (hGL m hm (detK0 m σ) (slG_le_detK0 σ) _ (by simp))
    exact (h1Zero_iff _).1 h (fun A => t (c A)) fun A B => by
      show t (c (A * B)) = t (c A) + _
      rw [hc, ht, hteq]
      rfl
  obtain ⟨β₁₁, h₁₁⟩ := blk 0 0 false true toBlocks₁₁ (fun _ _ => rfl)
    (fun A X => by rw [adS_levU hσσ hf, toBlocks_fromBlocks₁₁]; rfl)
  obtain ⟨β₁₂, h₁₂⟩ := blk 0 f false false toBlocks₁₂ (fun _ _ => rfl)
    (fun A X => by rw [adS_levU hσσ hf, toBlocks_fromBlocks₁₂]; rfl)
  obtain ⟨β₂₁, h₂₁⟩ := blk f 0 true true toBlocks₂₁ (fun _ _ => rfl)
    (fun A X => by rw [adS_levU hσσ hf, toBlocks_fromBlocks₂₁]; rfl)
  obtain ⟨β₂₂, h₂₂⟩ := blk f f true false toBlocks₂₂ (fun _ _ => rfl)
    (fun A X => by rw [adS_levU hσσ hf, toBlocks_fromBlocks₂₂]; rfl)
  refine ⟨fromBlocks β₁₁ β₁₂ β₂₁ β₂₂, fun A => ?_⟩
  rw [adS_levU hσσ hf]
  refine Matrix.ext_iff_blocks.2 ⟨?_, ?_, ?_, ?_⟩
  · exact (h₁₁ A).trans rfl
  · exact (h₁₂ A).trans rfl
  · exact (h₂₁ A).trans rfl
  · exact (h₂₂ A).trans rfl

/-! ## The radical -/

/-- **The radical step** (`family:binary-acyclic`). Let `C(Z)` be the values on the radical `u(Z)`
of a cocycle normalized on the Levi. The bottom block `E'' → E'` (`(E^{[f]})^* ⊗ E^*`) vanishes
by `herm_dual_zero₂`, then the diagonal blocks (`E ⊗ E^*`, `(E^{[f]})^* ⊗ E^{[f]}`), and the top
block is `Z ↦ κ Z` (`herm_nat₂`), the coboundary of `-κ` times the first-half projector. -/
theorem radical_su {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    [Fintype K] {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (hm : 6 ≤ m)
    (C : hermS m σ → Matrix (Ix m) (Ix m) K)
    (hadd : ∀ Z W, C (Z + W) = C Z + adS (su0 m σ) (uU σ (Multiplicative.ofAdd Z)) (C W))
    (hequiv : ∀ (A : detK0 m σ) Z,
      C (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z) =
        adS (su0 m σ) (levU hσσ A) (C Z)) :
    ∃ β₀ : Matrix (Ix m) (Ix m) K, (∀ A, adS (su0 m σ) (levU hσσ A) β₀ = β₀) ∧
      ∀ Z, C Z = adS (su0 m σ) (uU σ (Multiplicative.ofAdd Z)) β₀ - β₀ := by
  classical
  -- the block functions on all matrices
  let ext : (Matrix (Ix m) (Ix m) K → Matrix (Fin m) (Fin m) K) →
      Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun t B => if h : cT σ B = B then t (C ⟨B, h⟩) else 0
  have hext' : ∀ t B (hB : cT σ B = B), ext t B = t (C ⟨B, hB⟩) := by
    intro t B hB
    simp only [ext]
    split_ifs
    rfl
  have hext : ∀ t (Z : hermS m σ), ext t (Z : Matrix (Fin m) (Fin m) K) = t (C Z) :=
    fun t Z => hext' t Z Z.2
  have hextAdd : ∀ t, ∀ B B' (hB : cT σ B = B) (hB' : cT σ B' = B'),
      ext t (B + B') = t (C (⟨B, hB⟩ + ⟨B', hB'⟩)) := by
    intro t B B' hB hB'
    exact hext t (⟨B, hB⟩ + ⟨B', hB'⟩)
  have hextEq : ∀ t, ∀ A (hA : A ∈ slG K m), ∀ B (hB : cT σ B = B),
      ext t ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        t (adS (su0 m σ) (levU hσσ ⟨A, slG_le_detK0 σ hA⟩) (C ⟨B, hB⟩)) := by
    intro t A hA B hB
    rw [← hequiv]
    exact hext t (hermConj hσσ (A : Matrix (Fin m) (Fin m) K) ⟨B, hB⟩)
  have hT0 : ∀ A : GL (Fin m) K, ((twistDualHom 2 m 0 true A : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = ((glTwistF (K := K) (F := K) 2 m 0 A)⁻¹)ᵀ :=
    fun A => (twistDualHom_eq_glTwistF 2 m 0 A).2
  have hTf : ∀ A : GL (Fin m) K, ((twistDualHom 2 m f true A : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = ((glTwistF (K := K) (F := K) 2 m f A)⁻¹)ᵀ :=
    fun A => (twistDualHom_eq_glTwistF 2 m f A).2
  have hS0 : ∀ A : GL (Fin m) K, ((twistDualHom 2 m 0 false A : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = glTwistF (K := K) (F := K) 2 m 0 A :=
    fun A => (twistDualHom_eq_glTwistF 2 m 0 A).1
  have hSf : ∀ A : GL (Fin m) K, ((twistDualHom 2 m f false A : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = glTwistF (K := K) (F := K) 2 m f A :=
    fun A => (twistDualHom_eq_glTwistF 2 m f A).1
  -- the bottom block
  have a21 : ∀ Z W, (C (Z + W)).toBlocks₂₁ = (C Z).toBlocks₂₁ + (C W).toBlocks₂₁ := by
    intro Z W
    rw [hadd, adS_uU]
    rfl
  have h21 : ∀ Z, (C Z).toBlocks₂₁ = 0 := by
    have := herm_dual_zero₂ hm σ hσσ hσ1 hf f 0 _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (ext toBlocks₂₁) (fun B B' hB hB' => by
        rw [hextAdd _ B B' hB hB', hext' _ B hB, hext' _ B' hB']
        exact a21 _ _)
      (fun A hA B hB => by
        rw [hextEq _ A hA B hB, adS_levU hσσ hf, toBlocks_fromBlocks₂₁, hext' _ B hB, hTf, hT0])
    intro Z
    exact (hext _ Z).symm.trans (this _ Z.2)
  -- the diagonal blocks
  have a11 : ∀ Z W, (C (Z + W)).toBlocks₁₁ = (C Z).toBlocks₁₁ + (C W).toBlocks₁₁ := by
    intro Z W
    rw [hadd, adS_uU]
    show (C Z).toBlocks₁₁ + ((C W).toBlocks₁₁ + (Z : Matrix (Fin m) (Fin m) K) *
      (C W).toBlocks₂₁) = _
    rw [h21, Matrix.mul_zero, add_zero]
  have h11 : ∀ Z, (C Z).toBlocks₁₁ = 0 := by
    have := herm_dual_zero₂ hm σ hσσ hσ1 hf 0 0 _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (ext toBlocks₁₁) (fun B B' hB hB' => by
        rw [hextAdd _ B B' hB hB', hext' _ B hB, hext' _ B' hB']
        exact a11 _ _)
      (fun A hA B hB => by
        rw [hextEq _ A hA B hB, adS_levU hσσ hf, toBlocks_fromBlocks₁₁, hext' _ B hB, hS0, hT0])
    intro Z
    exact (hext _ Z).symm.trans (this _ Z.2)
  have a22 : ∀ Z W, (C (Z + W)).toBlocks₂₂ = (C Z).toBlocks₂₂ + (C W).toBlocks₂₂ := by
    intro Z W
    rw [hadd, adS_uU]
    show (C Z).toBlocks₂₂ + ((C W).toBlocks₂₁ * (-(Z : Matrix (Fin m) (Fin m) K)) +
      (C W).toBlocks₂₂) = _
    rw [h21, Matrix.zero_mul, zero_add]
  have h22 : ∀ Z, (C Z).toBlocks₂₂ = 0 := by
    have := herm_dual_zero₂ hm σ hσσ hσ1 hf f f _ _ (Or.inl ⟨rfl, rfl⟩)
      (ext toBlocks₂₂) (fun B B' hB hB' => by
        rw [hextAdd _ B B' hB hB', hext' _ B hB, hext' _ B' hB']
        exact a22 _ _)
      (fun A hA B hB => by
        rw [hextEq _ A hA B hB, adS_levU hσσ hf, toBlocks_fromBlocks₂₂, hext' _ B hB, hTf, hSf])
    intro Z
    exact (hext _ Z).symm.trans (this _ Z.2)
  -- the top block
  have a12 : ∀ Z W, (C (Z + W)).toBlocks₁₂ = (C Z).toBlocks₁₂ + (C W).toBlocks₁₂ := by
    intro Z W
    rw [hadd, adS_uU]
    show (C Z).toBlocks₁₂ + (((C W).toBlocks₁₁ + (Z : Matrix (Fin m) (Fin m) K) *
      (C W).toBlocks₂₁) * (-(Z : Matrix (Fin m) (Fin m) K)) + ((C W).toBlocks₁₂ +
        (Z : Matrix (Fin m) (Fin m) K) * (C W).toBlocks₂₂)) = _
    simp only [h21, h11, h22, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  obtain ⟨κ, hκ⟩ := herm_nat₂ hm σ hσσ hσ1 hf 0 f (ext toBlocks₁₂)
    (fun B B' hB hB' => by
      rw [hextAdd _ B B' hB hB', hext' _ B hB, hext' _ B' hB']
      exact a12 _ _)
    (fun A hA B hB => by
      rw [hextEq _ A hA B hB, adS_levU hσσ hf, toBlocks_fromBlocks₁₂, hext' _ B hB,
        twistDualHom_false_coe, twistDualHom_false_coe])
  have h12 : ∀ Z, (C Z).toBlocks₁₂ = κ • (Z : Matrix (Fin m) (Fin m) K) := by
    intro Z
    rw [← hext toBlocks₁₂ Z, hκ _ Z.2, map_frob_zero]
  refine ⟨fromBlocks (-κ • 1) 0 0 0, fun A => ?_, fun Z => ?_⟩
  · rw [adS_levU hσσ hf]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    rw [twistDualHom_false_coe, twistDualHom_true_coe, map_frob_zero, map_frob_zero,
      Matrix.transpose_transpose, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [adS_uU]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [← fromBlocks_toBlocks (C Z), h11, h12, h21, h22]
    rw [show fromBlocks (-κ • 1 : Matrix (Fin m) (Fin m) K) (-κ • 1 * -(Z : Matrix (Fin m) (Fin m) K))
        0 0 - fromBlocks (-κ • 1) 0 0 0 = fromBlocks 0 (κ • (Z : Matrix (Fin m) (Fin m) K)) 0 0 by
      rw [sub_eq_iff_eq_add, fromBlocks_add]
      simp]

/-! ## `SU(σ, hypH)` -/

/-- **`H^1(SU(σ, hypH), End_K(V)) = 0`** in characteristic `2` given `hGL` (`family:binary-acyclic`):
Levi normalization (`levi_su`), the radical step (`radical_su`), and restriction to the odd-index
Siegel parabolic (`P6Sym.affCoboundary_of_restrict`, `parU_index_isUnit`). -/
theorem su0_adj_h1 [Fintype K] {σ : K ≃+* K} (hσ1 : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype)) :
    H1Zero (adS (su0 m σ)) := by
  obtain ⟨f, -, -, -, hσf⟩ := unitary_frob σ hσ1 hσσ
  have hf : ∀ x, σ x = iterateFrobenius K 2 f x := fun x => by rw [hσf, iterateFrobenius_def]
  rw [h1Zero_iff]
  intro c hc
  have hcb : ∀ g h, c (g * h) = c g + adS (su0 m σ) g (c h) := hc
  obtain ⟨β, hβ⟩ := levi_su hσσ hf hm hGL (fun A => c (levU hσσ A)) fun A B => by
    rw [map_mul]
    exact hcb _ _
  set c' : su0 m σ → Matrix (Ix m) (Ix m) K := fun g => c g - (adS (su0 m σ) g β - β) with hc'def
  have hc' : ∀ g h, c' (g * h) = c' g + adS (su0 m σ) g (c' h) := by
    intro g h
    simp only [hc'def, hcb, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc'lev : ∀ A, c' (levU hσσ A) = 0 := fun A => by
    simp only [hc'def]
    rw [show c (levU hσσ A) = _ from hβ A]
    simp
  set C : hermS m σ → Matrix (Ix m) (Ix m) K := fun Z => c' (uU σ (Multiplicative.ofAdd Z))
    with hCdef
  have hadd : ∀ Z W, C (Z + W) = C Z + adS (su0 m σ) (uU σ (Multiplicative.ofAdd Z)) (C W) :=
    fun Z W => by simp only [hCdef, ofAdd_add, map_mul, hc']
  have hequiv : ∀ (A : detK0 m σ) Z,
      C (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z) =
        adS (su0 m σ) (levU hσσ A) (C Z) := by
    intro A Z
    have h := congrArg c' (levU_mul_uU hσσ A Z)
    rw [hc', hc', hc'lev, map_zero, add_zero, zero_add] at h
    exact h.symm
  obtain ⟨β₀, hβ₀lev, hβ₀⟩ := radical_su hσσ hσ1 hf (by omega) C hadd hequiv
  have hP : ∀ x ∈ parU m σ, c' x = adS (su0 m σ) x β₀ - β₀ := by
    intro x hx
    obtain ⟨A, Z, rfl⟩ := parU_decomp hσσ hx
    rw [hc', hc'lev, zero_add, show c' (uU σ (Multiplicative.ofAdd Z)) = C Z from rfl, hβ₀ Z,
      map_sub, map_mul, mul_apply_eq_comp, hβ₀lev]
  obtain ⟨b', hb'⟩ := affCoboundary_of_restrict (adS (su0 m σ)) (parU m σ)
    (parU_index_isUnit hσσ) (show AffCocycle (adS (su0 m σ)) c' from hc') β₀ hP
  refine ⟨b' + β, fun g => ?_⟩
  have h := hb' g
  simp only [hc'def] at h
  rw [map_add]
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

/-! ## A hyperbolic basis -/

/-- **`H^1(SU_{2m}(K/K₀), End_K(V)) = 0`** in characteristic `2` for every nondegenerate Hermitian
form `H` of even dimension `2m`, `m ≥ 8`, given `hGL` (`family:binary-acyclic`). An orthonormal
basis `P` (`unitary_frame`, `(P^σ)ᵀ H P = 1`) and the blocks `N₀ = [[1, θ], [1, σ(θ)]]`
(`θ + σ(θ) = 1`, so `N₀ᴴ N₀ = [[0, 1], [1, 0]]` in characteristic `2`) give `Q = P N₀` with
`Qᴴ H Q = hypH`; conjugation by `Q` carries `SU(σ, H)` and its adjoint module to `su0` and
`adS`, where `su0_adj_h1` applies. -/
theorem su_adjoint_h1_even [Fintype K] (σ : K ≃+* K) (H : Matrix (Fin (m + m)) (Fin (m + m)) K)
    (hV : (ClForm.unitary σ H).Valid) (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype)) :
    H1Zero (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 true) := by
  obtain ⟨P, hP⟩ := unitary_frame σ H hV
  obtain ⟨hσ1, hσσ, -, -⟩ := hV
  obtain ⟨θ, hθ⟩ := exists_add_inv_eq_one₂ σ hσ1 hσσ
  have hθ' : σ θ + θ = 1 := by rw [add_comm, hθ]
  let τ : Ix m ≃ Fin (m + m) := finSumFinEquiv
  let N₀ : Matrix (Ix m) (Ix m) K := fromBlocks ((1 : K) • 1) (θ • 1) ((1 : K) • 1) (σ θ • 1)
  let N₁ : Matrix (Ix m) (Ix m) K := fromBlocks (σ θ • 1) (θ • 1) ((1 : K) • 1) ((1 : K) • 1)
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hs : ∀ a b : K, (a • (1 : Matrix (Fin m) (Fin m) K)) * (b • 1) = (a * b) • 1 := by
    intro a b
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have ha : ∀ a b : K, (a • (1 : Matrix (Fin m) (Fin m) K)) + b • 1 = (a + b) • 1 :=
    fun a b => (add_smul a b 1).symm
  have hone : fromBlocks ((1 : K) • (1 : Matrix (Fin m) (Fin m) K)) ((0 : K) • 1) ((0 : K) • 1)
      ((1 : K) • 1) = (1 : Matrix (Ix m) (Ix m) K) := by
    simp only [one_smul, zero_smul]
    exact fromBlocks_one
  have hN01 : N₀ * N₁ = 1 := by
    simp only [N₀, N₁, fromBlocks_multiply, hs, ha]
    rw [← hone]
    congr 2 <;> [linear_combination hθ'; linear_combination θ * h2;
      linear_combination σ θ * h2; linear_combination hθ]
  have hN10 : N₁ * N₀ = 1 := by
    simp only [N₀, N₁, fromBlocks_multiply, hs, ha]
    rw [← hone]
    congr 2 <;> [linear_combination hθ'; linear_combination θ * σ θ * h2;
      linear_combination h2; linear_combination hθ]
  have hNH : cT σ N₀ * N₀ = hypH m := by
    simp only [N₀, cT_fromBlocks, cT_smul_one, map_one, hσσ, fromBlocks_multiply, hs, ha]
    have h0 : fromBlocks ((0 : K) • (1 : Matrix (Fin m) (Fin m) K)) ((1 : K) • 1) ((1 : K) • 1)
        ((0 : K) • 1) = hypH (K := K) m := by
      simp only [one_smul, zero_smul]
      rfl
    rw [← h0]
    congr 2 <;> [linear_combination h2; linear_combination hθ; linear_combination hθ';
      linear_combination θ * σ θ * h2]
  set Pm := (P : Matrix (Fin (m + m)) (Fin (m + m)) K) with hPm
  set Pi := ((P⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) with hPi
  have hPPi : Pm * Pi = 1 := by rw [hPm, hPi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPiP : Pi * Pm = 1 := by rw [hPm, hPi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let Q : Matrix (Fin (m + m)) (Ix m) K := Pm.submatrix id τ * N₀
  let Q' : Matrix (Ix m) (Fin (m + m)) K := N₁ * Pi.submatrix τ id
  have h2 : Q * Q' = 1 := by
    calc Q * Q' = Pm.submatrix id τ * (N₀ * N₁) * Pi.submatrix τ id := by
          simp only [Q, Q', Matrix.mul_assoc]
      _ = 1 := by
        rw [hN01, Matrix.mul_one, Matrix.submatrix_mul_equiv, hPPi, Matrix.submatrix_id_id]
  have h1 : Q' * Q = 1 := by
    calc Q' * Q = N₁ * (Pi.submatrix τ id * Pm.submatrix id τ) * N₀ := by
          simp only [Q, Q', Matrix.mul_assoc]
      _ = 1 := by
        rw [show Pi.submatrix τ id = Pi.submatrix τ (Equiv.refl _) from rfl,
          show Pm.submatrix id τ = Pm.submatrix (Equiv.refl _) τ from rfl,
          Matrix.submatrix_mul_equiv, hPiP, Matrix.submatrix_one_equiv, Matrix.mul_one, hN10]
  have hQ : cT σ Q * H * Q = hypH m := by
    have hcT : cT σ (Pm.submatrix id τ) = (cT σ Pm).submatrix τ id := by
      ext i j
      rfl
    have hP' : cT σ Pm * H * Pm = 1 := hP
    calc cT σ Q * H * Q = cT σ N₀ * ((cT σ Pm).submatrix τ (Equiv.refl _) *
          H.submatrix (Equiv.refl _) (Equiv.refl _) * Pm.submatrix (Equiv.refl _) τ) * N₀ := by
          simp only [Q, cT_mul, hcT, Matrix.mul_assoc]
          rfl
      _ = hypH m := by
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hP',
          Matrix.submatrix_one_equiv, Matrix.mul_one, hNH]
  let φ : (ClForm.unitary σ H).derived ≃* su0 m σ :=
    (MulEquiv.subgroupCongr (suI_eq_suG σ H)).symm.trans (conjEquiv σ h1 h2 hQ)
  have hφ : ∀ g : (ClForm.unitary σ H).derived,
      (((φ g : su0 m σ) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
        Q' * ((g : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) * Q := fun _ => rfl
  have hφi : ∀ g : (ClForm.unitary σ H).derived,
      ((((φ g : su0 m σ) : GL (Ix m) K))⁻¹ : GL (Ix m) K) = conjGL Q Q' h1 h2
        ((g : GL (Fin (m + m)) K))⁻¹ := fun g => by
    rw [map_inv]
    rfl
  let E : Matrix (Fin (m + m)) (Fin (m + m)) K ≃+ Matrix (Ix m) (Ix m) K :=
    { toFun := fun X => Q' * X * Q
      invFun := fun Y => Q * Y * Q'
      left_inv := fun X => by
        simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine P6Sym.h1Zero_of_equiv _ _ φ E (fun g X => ?_) (su0_adj_h1 hσ1 hσσ hm hGL)
  change Q' * (((twistDualHom 2 (m + m) 0 false (g : GL (Fin (m + m)) K) : GL (Fin (m + m)) K) :
      Matrix (Fin (m + m)) (Fin (m + m)) K) * X *
      ((twistDualHom 2 (m + m) 0 true (g : GL (Fin (m + m)) K) : GL (Fin (m + m)) K) :
        Matrix (Fin (m + m)) (Fin (m + m)) K)ᵀ) * Q = adS (su0 m σ) (φ g) (Q' * X * Q)
  rw [adS_apply, hφ, hφi, conjGL_val, twistDualHom_false_coe, twistDualHom_true_coe,
    map_frob_zero, map_frob_zero, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Q', h2, Matrix.one_mul, ← Matrix.mul_assoc Q Q', h2, Matrix.one_mul]

end GroupIso.Classical.P6bC2BA
