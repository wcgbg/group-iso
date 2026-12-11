import GroupIso.MatrixGroup.LC.CentBasic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Transport of classical groups along a semilinear change of coordinates

`matrix:local-structural-input-its-construction` (natural coordinates are unique up to a semilinear change). For a field
isomorphism `σ : K' ≅ K` and `N ∈ GL(a, K)`, the map `g ↦ N σ(g) N⁻¹` (`transE`) carries a
classical group in natural coordinates to a classical group in natural coordinates
(`transport_classical`): the forms become `N^{-T} σ(B) N⁻¹` (alternating), `σ₁(N⁻¹)ᵀ σ(B) N⁻¹`
with the conjugated involution `σ₁ = σ τ σ⁻¹` (Hermitian), and `N^{-T} σ(Q) N⁻¹` (quadratic).
The Witt index is not transported here (it is recovered by `classical_witt`).
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix

variable {K K' : Type*} [Field K] [Field K'] {a : ℕ} (σ : K' ≃+* K) (N : GL (Fin a) K)

/-- The transport `g ↦ N σ(g) N⁻¹`, as a group isomorphism. -/
def transE : GL (Fin a) K' ≃* GL (Fin a) K :=
  (Units.mapEquiv (RingEquiv.mapMatrix σ :
    Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMulEquiv).trans (MulAut.conj N)

theorem transE_toMonoidHom : (transE σ N).toMonoidHom =
    (MulAut.conj N).toMonoidHom.comp (Units.map (RingEquiv.mapMatrix σ :
      Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom) := by
  ext g
  rfl

/-- The inverse transport, `g ↦ σ⁻¹(N⁻¹ g N)`. -/
theorem transE_symm_val (g : GL (Fin a) K) :
    (((transE σ N).symm g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') =
      (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) *
        (N : Matrix (Fin a) (Fin a) K)).map σ.symm := by
  rfl

variable {σ N}

/-- `X ↦ X.map σ` is injective. -/
theorem map_inj_iff {X Y : Matrix (Fin a) (Fin a) K'} : X.map σ = Y.map σ ↔ X = Y := by
  constructor
  · intro h
    ext i j
    exact σ.injective (congrFun (congrFun h i) j)
  · rintro rfl; rfl

theorem map_symm_map (X : Matrix (Fin a) (Fin a) K) : (X.map σ.symm).map σ = X := by
  ext i j; simp

/-- The congruence identity `τ(g)ᵀ (τ(M⁻¹)ᵀ C M⁻¹) g = τ(M⁻¹)ᵀ (τ(X)ᵀ C X) M⁻¹` for
`X = M⁻¹ g M`. -/
theorem congr_ident {F : Type*} [FunLike F K K] [RingHomClass F K K] (τ : F) (g : GL (Fin a) K) (C : Matrix (Fin a) (Fin a) K) :
    ((g : Matrix (Fin a) (Fin a) K).map τ)ᵀ *
      ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map τ)ᵀ * C *
        ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) * (g : Matrix (Fin a) (Fin a) K) =
    (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map τ)ᵀ *
      (((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) *
        (N : Matrix (Fin a) (Fin a) K)).map τ)ᵀ * C *
       (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) *
        (N : Matrix (Fin a) (Fin a) K))) * ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) := by
  set Mi := ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
  set M := (N : Matrix (Fin a) (Fin a) K)
  have h1 : M * Mi = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hX : Mi * (g : Matrix (Fin a) (Fin a) K) * M * Mi = Mi * (g : Matrix (Fin a) (Fin a) K) := by
    rw [Matrix.mul_assoc _ M Mi, h1, Matrix.mul_one]
  calc ((g : Matrix (Fin a) (Fin a) K).map τ)ᵀ * ((Mi.map τ)ᵀ * C * Mi) *
        (g : Matrix (Fin a) (Fin a) K)
      = ((Mi * (g : Matrix (Fin a) (Fin a) K)).map τ)ᵀ * C *
          (Mi * (g : Matrix (Fin a) (Fin a) K)) := by
        rw [Matrix.map_mul, transpose_mul]; simp only [Matrix.mul_assoc]
    _ = ((Mi * (g : Matrix (Fin a) (Fin a) K) * M * Mi).map τ)ᵀ * C *
        (Mi * (g : Matrix (Fin a) (Fin a) K) * M * Mi) := by rw [hX]
    _ = _ := by rw [Matrix.map_mul, transpose_mul]; simp only [Matrix.mul_assoc]

theorem isUnit_congr_det (C : Matrix (Fin a) (Fin a) K) (hC : IsUnit C.det) {F : Type*}
    [FunLike F K K] [RingHomClass F K K] (τ : F) :
    IsUnit ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map τ)ᵀ * C *
      ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).det := by
  rw [det_mul, det_mul, det_transpose]
  refine ((IsUnit.mul ?_ hC).mul ?_)
  · rw [show ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map τ =
        (τ : K →+* K).mapMatrix ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) from rfl,
      ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (N⁻¹).isUnit).map τ
  · exact (Matrix.isUnit_iff_isUnit_det _).1 (N⁻¹).isUnit

/-- Cancellation of the congruence by `M⁻¹`. -/
theorem congr_cancel {F : Type*} [FunLike F K K] [RingHomClass F K K] (τ : F)
    {P R : Matrix (Fin a) (Fin a) K} :
    (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map τ)ᵀ * P *
        ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) =
      (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map τ)ᵀ * R *
        ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) ↔ P = R := by
  constructor
  · intro h
    set Mi := ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
    set M := (N : Matrix (Fin a) (Fin a) K)
    have h1 : Mi * M = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1' : (M.map τ)ᵀ * (Mi.map τ)ᵀ = 1 := by
      rw [← transpose_mul, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero τ) (map_one τ),
        transpose_one]
    have := congrArg (fun Z => (M.map τ)ᵀ * Z * M) h
    simp only [← Matrix.mul_assoc, h1'] at this
    simpa [Matrix.mul_assoc, h1] using this
  · rintro rfl; rfl

variable (σ N) in
theorem mem_map_transE {T' : Subgroup (GL (Fin a) K')} (g : GL (Fin a) K) :
    g ∈ T'.map ((MulAut.conj N).toMonoidHom.comp (Units.map (RingEquiv.mapMatrix σ :
      Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom)) ↔
      (transE σ N).symm g ∈ T' := by
  rw [← transE_toMonoidHom, Subgroup.mem_map_equiv]

theorem det_map_symm (X : Matrix (Fin a) (Fin a) K) : (X.map σ.symm).det = σ.symm X.det := by
  rw [show X.map σ.symm = (σ.symm : K →+* K').mapMatrix X from rfl, ← RingHom.map_det]
  rfl

theorem det_conj (g : GL (Fin a) K) :
    (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) *
      (N : Matrix (Fin a) (Fin a) K)).det = (g : Matrix (Fin a) (Fin a) K).det := by
  rw [det_mul, det_mul, mul_comm _ (N : Matrix (Fin a) (Fin a) K).det, ← mul_assoc, ← det_mul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, one_mul]

/-- Transport of the condition `det = 1`. -/
theorem det_transE_symm (g : GL (Fin a) K) :
    (((transE σ N).symm g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K').det = 1 ↔
      (g : Matrix (Fin a) (Fin a) K).det = 1 := by
  rw [transE_symm_val, det_map_symm, det_conj]
  constructor
  · intro h
    have := congrArg σ h
    simpa using this
  · intro h; rw [h, map_one]

/-- Transport of a congruence `τ(Y)ᵀ C Y = C` to `K`: with `Y = σ⁻¹(X)`, it holds exactly when
`τ'(X)ᵀ σ(C) X = σ(C)`. -/
theorem congr_transport (τ : K' → K') (τ' : K → K) (hττ : ∀ c, σ (τ c) = τ' (σ c))
    (C : Matrix (Fin a) (Fin a) K') (X : Matrix (Fin a) (Fin a) K) :
    ((X.map σ.symm).map τ)ᵀ * C * X.map σ.symm = C ↔
      (X.map τ')ᵀ * C.map σ * X = C.map σ := by
  have hX : ((X.map σ.symm).map τ).map σ = X.map τ' := by
    ext i j
    simp only [Matrix.map_apply]
    rw [hττ, RingEquiv.apply_symm_apply]
  rw [← map_inj_iff (σ := σ)]
  simp only [Matrix.map_mul, transpose_map, hX, map_symm_map]

theorem map_ringHom_id {R : Type*} [Semiring R] (X : Matrix (Fin a) (Fin a) R) :
    X.map (RingHom.id R) = X := by
  ext; rfl

theorem isUnit_congr_det_id (C : Matrix (Fin a) (Fin a) K) (hC : IsUnit C.det) :
    IsUnit ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * C *
      ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).det := by
  have := isUnit_congr_det (N := N) C hC (RingHom.id K)
  rwa [map_ringHom_id] at this

theorem dot_congr (A C : Matrix (Fin a) (Fin a) K) (x y : Fin a → K) :
    x ⬝ᵥ (Aᵀ * C * A) *ᵥ y = (A *ᵥ x) ⬝ᵥ C *ᵥ (A *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem diag_eq_dot (M : Matrix (Fin a) (Fin a) K) (i : Fin a) :
    M i i = Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single i 1 := by
  rw [mulVec_single_one, single_dotProduct, one_mul]
  rfl

theorem map_det_isUnit (B : Matrix (Fin a) (Fin a) K') (hB : IsUnit B.det) :
    IsUnit (B.map σ).det := by
  rw [show B.map σ = (σ : K' →+* K).mapMatrix B from rfl, ← RingHom.map_det]
  exact hB.map _

theorem quadForm_map (Q : Matrix (Fin a) (Fin a) K') (v : Fin a → K') :
    σ (quadForm Q v) = quadForm (Q.map σ) (fun i => σ (v i)) := by
  unfold quadForm
  show (σ : K' →+* K) (v ⬝ᵥ Q *ᵥ v) = _
  rw [RingHom.map_dotProduct (σ : K' →+* K)]
  congr 1
  funext i
  exact RingHom.map_mulVec (σ : K' →+* K) Q v i

theorem map_mulVec_symm (X : Matrix (Fin a) (Fin a) K) (x : Fin a → K') :
    (fun i => σ ((X.map σ.symm *ᵥ x) i)) = X *ᵥ (fun i => σ (x i)) := by
  funext i
  show (σ : K' →+* K) ((X.map σ.symm *ᵥ x) i) = _
  rw [RingHom.map_mulVec (σ : K' →+* K)]
  congr 1
  ext k l
  simp

/-- The orthogonal groups are transported. -/
theorem orthSub_map (Q : Matrix (Fin a) (Fin a) K') :
    (orthSub Q).map ((MulAut.conj N).toMonoidHom.comp (Units.map (RingEquiv.mapMatrix σ :
      Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom)) =
    orthSub ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * Q.map σ *
      ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) := by
  ext g
  rw [mem_map_transE]
  set Mi := ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
  set M := (N : Matrix (Fin a) (Fin a) K)
  set X := Mi * (g : Matrix (Fin a) (Fin a) K) * M
  have h1 : M * Mi = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : Mi * M = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hq : ∀ z, quadForm (Miᵀ * Q.map σ * Mi) z = quadForm (Q.map σ) (Mi *ᵥ z) := fun z =>
    dot_congr Mi (Q.map σ) z z
  -- both sides are `X ∈ O(σ(Q))`
  have hR : g ∈ orthSub (Miᵀ * Q.map σ * Mi) ↔
      ∀ y, quadForm (Q.map σ) (X *ᵥ y) = quadForm (Q.map σ) y := by
    show (∀ x, quadForm _ ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) = quadForm _ x) ↔ _
    simp only [hq]
    constructor
    · intro h y
      have := h (M *ᵥ y)
      have e1 : Mi *ᵥ ((g : Matrix (Fin a) (Fin a) K) *ᵥ (M *ᵥ y)) = X *ᵥ y := by
        simp only [X, mulVec_mulVec, Matrix.mul_assoc]
      have e2 : Mi *ᵥ (M *ᵥ y) = y := by rw [mulVec_mulVec, h2, one_mulVec]
      rwa [e1, e2] at this
    · intro h x
      have := h (Mi *ᵥ x)
      rwa [show X *ᵥ (Mi *ᵥ x) = Mi *ᵥ ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ M Mi, h1, Matrix.mul_one]] at this
  rw [hR]
  show (∀ x, quadForm Q ((((transE σ N).symm g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') *ᵥ x) =
    quadForm Q x) ↔ _
  rw [transE_symm_val]
  constructor
  · intro h y
    have := congrArg σ (h (fun i => σ.symm (y i)))
    rw [quadForm_map, quadForm_map, map_mulVec_symm] at this
    have hy : (fun i => σ (σ.symm (y i))) = y := by funext i; simp
    rwa [hy] at this
  · intro h x
    apply σ.injective
    rw [quadForm_map, quadForm_map, map_mulVec_symm]
    exact h _

/-- **Transport of classical groups** along `g ↦ N σ(g) N⁻¹` (without the Witt index). -/
theorem transport_classical {a₀ : ℕ} {T' : Subgroup (GL (Fin a) K')}
    (hT : IsClassicalMatrixGroup a₀ 0 T') :
    IsClassicalMatrixGroup a₀ 0 (T'.map ((MulAut.conj N).toMonoidHom.comp
      (Units.map (RingEquiv.mapMatrix σ :
        Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom))) := by
  obtain ⟨ha, hcases⟩ := hT
  refine ⟨ha, ?_⟩
  have hbot : ∀ (τ : K →+* K) (B : Matrix (Fin a) (Fin a) K), HasIsotropic τ B 0 :=
    fun τ B => ⟨⊥, by simp, fun x hx y _ => by
      rw [(Submodule.mem_bot K).1 hx]; simp⟩
  rcases hcases with h | ⟨B, hBu, hskew, hdiag, -, h⟩ | ⟨τ, hτ1, hτ2, B, hBu, hBh, -, h⟩ |
    ⟨Q, hQu, -, h⟩
  · -- `SL`
    refine Or.inl (Set.ext fun g => ?_)
    rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h]
    exact det_transE_symm g
  · -- `Sp`
    have hskewC : (B.map σ)ᵀ = -(B.map σ) := by rw [← transpose_map, hskew]; ext; simp
    have hdiagC : ∀ i, (B.map σ) i i = 0 := fun i => by simp [hdiag i]
    refine Or.inr (Or.inl ⟨(((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * B.map σ *
      ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K),
      isUnit_congr_det_id (B.map σ) (map_det_isUnit B hBu), ?_, fun i => ?_, hbot _ _,
      Set.ext fun g => ?_⟩)
    · rw [transpose_mul, transpose_mul, transpose_transpose, hskewC]
      simp [Matrix.mul_assoc]
    · rw [diag_eq_dot ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * B.map σ *
        ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) i, dot_congr]
      exact LCCent.dot_self_alt hskewC hdiagC _
    · rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, transE_symm_val]
      have h1 := congr_transport (σ := σ) id id (fun _ => rfl) B
        (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) *
          (N : Matrix (Fin a) (Fin a) K))
      simp only [Matrix.map_id] at h1
      have h2 := congr_ident (N := N) (RingHom.id K) g (B.map σ)
      have h3 := congr_cancel (N := N) (RingHom.id K) (P := (((N⁻¹ : GL (Fin a) K) :
        Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) * (N : Matrix (Fin a) (Fin a) K))ᵀ *
          B.map σ * (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
            (g : Matrix (Fin a) (Fin a) K) * (N : Matrix (Fin a) (Fin a) K))) (R := B.map σ)
      simp only [map_ringHom_id] at h2 h3
      rw [h1, ← h3, ← h2]
  · -- `SU`
    set τ₁ : K ≃+* K := (σ.symm.trans τ).trans σ with hτ₁
    have hτ₁a : ∀ c, σ (τ c) = τ₁ (σ c) := fun c => by simp [hτ₁]
    have hinv : ∀ c, τ₁ (τ₁ c) = c := fun c => by
      have := congrArg (fun e : K' ≃+* K' => e (σ.symm c)) hτ2
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      simp [hτ₁, this]
    refine Or.inr (Or.inr (Or.inl ⟨τ₁, ?_, ?_, (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map
      τ₁)ᵀ * B.map σ * ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K),
      isUnit_congr_det (B.map σ) (map_det_isUnit B hBu) τ₁, ?_, hbot _ _, Set.ext fun g => ?_⟩))
    · intro h1
      apply hτ1
      ext c
      have := congrArg (fun e : K ≃+* K => e (σ c)) h1
      simpa [hτ₁] using this
    · ext c
      simp [hinv]
    · set Mi := ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
      have hB' : ((B.map σ).map τ₁)ᵀ = B.map σ := by
        ext i j
        simp only [transpose_apply, Matrix.map_apply]
        rw [← hτ₁a]
        congr 1
        have := congrFun (congrFun hBh i) j
        simpa using this
      have hMi : (Mi.map τ₁).map τ₁ = Mi := by ext i j; simp [hinv]
      calc (((Mi.map τ₁)ᵀ * B.map σ * Mi).map τ₁)ᵀ
          = (((Mi.map τ₁).map τ₁)ᵀ * (B.map σ).map τ₁ * Mi.map τ₁)ᵀ := by
            rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
        _ = (Mi.map τ₁)ᵀ * ((B.map σ).map τ₁)ᵀ * Mi := by
            rw [hMi, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = (Mi.map τ₁)ᵀ * B.map σ * Mi := by rw [hB']
    · rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, det_transE_symm, transE_symm_val]
      refine and_congr Iff.rfl ?_
      rw [congr_transport (σ := σ) τ τ₁ hτ₁a B, ← congr_cancel (N := N) τ₁,
        ← congr_ident (N := N) τ₁ g]
  · -- `Ω`
    refine Or.inr (Or.inr (Or.inr ⟨(((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * Q.map σ *
      ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K), ?_, ⟨⊥, by simp, fun x hx => by
        rw [(Submodule.mem_bot K).1 hx]; simp [quadForm]⟩, ?_⟩))
    · have heq : (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * Q.map σ *
          ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) +
          ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * Q.map σ *
            ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ =
          (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * (Q + Qᵀ).map σ *
            ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) := by
        rw [Matrix.map_add σ (map_add σ), transpose_map, Matrix.mul_add, Matrix.add_mul,
          transpose_mul, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [heq]
      exact isUnit_congr_det_id _ (map_det_isUnit _ hQu)
    · rw [h, Subgroup.map_commutator, orthSub_map]

end GroupIso.MatrixGroup.W3Coords
