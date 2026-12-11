import GroupIso.Classical.C2BA.Transfer

/-!
# The symplectic tensor-square modules in characteristic two

Helpers for `GroupIso.Classical.sp_square_h1` (`family:binary-acyclic`),
namespace `GroupIso.Classical.P6bC2BA`. The Siegel-parabolic argument of the odd-characteristic
step `P6Sym.sp0_pairRep_h1` (`family:odd-whole-hom`) carries over to characteristic `2` for the modules
`Mat(2m, K)` with `g · X = g^{[a]} X (g^{[b]})ᵀ` (`P6Sym.pairRep`), which include `T = V ⊗ V`
(`a = b = 0`) and `V^{[a]} ⊗ V^{[b]}`:

* `gl_block_h1₂`, `levi_h1₂`: Levi normalization from the vanishing of `H^1(GL_m(K), M)` for tensor
  products `M` of length two (the hypothesis `hGL` of `sp_square_h1`);
* `gamma_dual_zero`, `sym_addHom_dual_zero₂`: additive equivariant maps from `Γ²(E)` to the blocks
  with a dual target factor vanish (part (2) of `family:parabolic-hom`; in characteristic `2` the
  map `T → Γ²`, `X ↦ X + Xᵀ`, is not onto, and the argument of `parabolic_hom_dual_targets` goes
  through the exterior submodule and the diagonal quotient `E^{[s+1]}`; here over `F = K`);
* `radical₂`, `sp0_pairRep_h1₂`: the radical grades and the glue, as in `P6Sym.radical` and
  `P6Sym.sp0_pairRep_h1`; the top grade is `S ↦ κ S^{[a]}` (`P6Sym.sym_addHom_eq`, all
  characteristics), the coboundary of the first-half projector ("the top maps `Γ²E → E ⊗ E` are
  scalar multiples of its inclusion … `u(B) r - r = B`", `family:binary-acyclic`);
* `spG_matPair_h1₂`: transport to `Sp(J)` along a symplectic basis (`P6Sym.exists_sympl_change`,
  `P6Sym.spEquiv`), as in `P6Sym.clPairRep_untwisted_h1`; its cases `spG_sq_h1₂` (`T`) and
  `spG_twist_pair_h1₂` (`V^{[a]} ⊗ V^{[b]}` for all twists, reduced modulo `[K : F_2]`).

The module `T/A` is treated in `SpSymLevi.lean` and `SpSymRad.lean`.
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical GroupIso.Classical.P6Sym Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] (m : ℕ)

/-! ## The Levi -/

omit [Fintype K] in
/-- `H^1(GL(m, K), E_{d₁}^{[a]} ⊗ E_{d₂}^{[b]}) = 0` from `hGL`, in the tensor basis `tensorVec2`
(as `P6Sym.gl_block_h1`). -/
theorem gl_block_h1₂ (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) (a b : ℕ) (d₁ d₂ : Bool) :
    H1Zero (sideRep (twistDualHom (K := K) 2 m a d₁) (twistDualHom 2 m b d₂)) := by
  have h := hGL [⟨0, d₁, a⟩, ⟨0, d₂, b⟩] (by simp) (by simp)
  refine h1Zero_of_equiv _ _ (MulEquiv.refl _) (tensorVec2 m) (fun g X => ?_) h
  rw [sideRep_apply, tensorVec2_mul]
  change _ = blockSum (kron (factorMat 2 (fun _ => m) (fun _ => glToF (K := K) (F := K) m g)
    ⟨0, d₁, a⟩) (kron (factorMat 2 (fun _ => m) (fun _ => glToF (K := K) (F := K) m g)
      ⟨0, d₂, b⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ
    tensorVec2 m X
  rw [factorMat_glToF, factorMat_glToF]

omit [Fintype K] in
/-- **The Levi step** in characteristic `2` (`family:binary-acyclic`, "Levi `GL(E)`"), as
`P6Sym.levi_h1`. -/
theorem levi_h1₂ (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) (a b : ℕ) :
    H1Zero ((pairRep (K := K) 2 m a b).comp (lev m)) := by
  rw [h1Zero_iff]
  intro c hc
  have hcb : ∀ A B, c (A * B) = c A + pairRep 2 m a b (lev m A) (c B) := hc
  have blk : ∀ (d₁ d₂ : Bool) (t : Matrix (Ix m) (Ix m) K → Matrix (Fin m) (Fin m) K),
      (∀ X Y, t (X + Y) = t X + t Y) →
      (∀ A X, t (pairRep 2 m a b (lev m A) X) =
        sideRep (twistDualHom 2 m a d₁) (twistDualHom 2 m b d₂) A (t X)) →
      ∃ β, ∀ A, t (c A) = sideRep (twistDualHom 2 m a d₁) (twistDualHom 2 m b d₂) A β - β := by
    intro d₁ d₂ t ht hteq
    exact (h1Zero_iff _).1 (gl_block_h1₂ m hGL a b d₁ d₂) (fun A => t (c A)) fun A B => by
      show t (c (A * B)) = t (c A) + _
      rw [hcb, ht, hteq]
  obtain ⟨β₁₁, h₁₁⟩ := blk false false toBlocks₁₁ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₁₁])
  obtain ⟨β₁₂, h₁₂⟩ := blk false true toBlocks₁₂ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₁₂])
  obtain ⟨β₂₁, h₂₁⟩ := blk true false toBlocks₂₁ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₂₁])
  obtain ⟨β₂₂, h₂₂⟩ := blk true true toBlocks₂₂ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₂₂])
  refine ⟨fromBlocks β₁₁ β₁₂ β₂₁ β₂₂, fun A => ?_⟩
  change c A = pairRep 2 m a b (lev m A) (fromBlocks β₁₁ β₁₂ β₂₁ β₂₂) - fromBlocks β₁₁ β₁₂ β₂₁ β₂₂
  rw [pairRep_lev']
  refine Matrix.ext_iff_blocks.2 ⟨?_, ?_, ?_, ?_⟩
  · exact (h₁₁ A).trans rfl
  · exact (h₁₂ A).trans rfl
  · exact (h₂₁ A).trans rfl
  · exact (h₂₂ A).trans rfl


/-! ## Maps from `Γ²(E)` to dual targets -/

/-- Part (2) of `family:parabolic-hom` over `F = K`, characteristic `2`, for `G = GL(m, K)`: a
`K`-linear map `Γ²(E^{[s]}) → Mat(m, K)` intertwining `X ↦ g^{[s]} X (g^{[s]})ᵀ` with
`Y ↦ L(g) Y R(g)ᵀ`, one or both of `L, R` contragredient, vanishes. The argument of the
characteristic-two branch of `parabolic_hom_dual_targets`: it vanishes on the exterior submodule
(precompose with `X ↦ X - Xᵀ` from the tensor square) and on the diagonal quotient `E^{[s+1]}`, by
`dual_any_hom_zero`. -/
theorem gamma_dual_zero (hm : 6 ≤ m) (s a b : ℕ) (L R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hLR : (L = (fun g => ((glTwistF (F := K) 2 m a g)⁻¹)ᵀ) ∧
        R = fun g => glTwistF (F := K) 2 m b g) ∨
      (L = (fun g => glTwistF (F := K) 2 m a g) ∧
        R = fun g => ((glTwistF (F := K) 2 m b g)⁻¹)ᵀ) ∨
      (L = (fun g => ((glTwistF (F := K) 2 m a g)⁻¹)ᵀ) ∧
        R = fun g => ((glTwistF (F := K) 2 m b g)⁻¹)ᵀ))
    (φ : gammaSq (F := K) m →ₗ[K] Matrix (Fin m) (Fin m) K)
    (hTS : TwoSidedEquivariant (gammaSq m)
      (fun g : (⊤ : Subgroup (GL (Fin m) K)) => glTwistF (F := K) 2 m s (g : GL (Fin m) K))
      (fun g => L g) (fun g => R g) φ) : φ = 0 := by
  classical
  have hquot : ∀ (Q : Submodule K (Matrix (Fin m) (Fin m) K)) (ψ : Q →ₗ[K] Matrix (Fin m) (Fin m) K)
      (q : Matrix (Fin m) (Fin m) K →ₗ[K] Q), Function.Surjective q →
      (∀ (g : GL (Fin m) K) X, ((q (glTwistF (F := K) 2 m s g * X * (glTwistF (F := K) 2 m s g)ᵀ) :
        Q) : Matrix (Fin m) (Fin m) K) = glTwistF (F := K) 2 m s g * (q X : Matrix (Fin m) (Fin m) K) *
          (glTwistF (F := K) 2 m s g)ᵀ) →
      TwoSidedEquivariant Q
        (fun g : (⊤ : Subgroup (GL (Fin m) K)) => glTwistF (F := K) 2 m s (g : GL (Fin m) K))
        (fun g => L g) (fun g => R g) ψ → ψ = 0 := by
    intro Q ψ q hq hqeq hψ
    have h0 := dual_any_hom_zero (K := K) (F := K) (p := 2) (by omega) (by omega) ![s, s] a b ⊤
      le_top (ψ ∘ₗ q ∘ₗ (matTensor (F := K) m).symm.toLinearMap) L R hLR fun g hg z => by
        obtain ⟨X, rfl⟩ := (matTensor (F := K) m).surjective z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← matTensor_act,
          LinearEquiv.symm_apply_apply]
        rw [← hψ ⟨g, hg⟩ (q X) (by rw [← hqeq g X]; exact (q _).2)]
        congr 1
        exact Subtype.ext (hqeq g X)
    refine LinearMap.ext fun y => ?_
    obtain ⟨X, rfl⟩ := hq y
    have := LinearMap.congr_fun h0 (matTensor m X)
    simpa using this
  have hqAlt : ∀ (g : GL (Fin m) K) X, ((qAlt m (glTwistF (K := K) (F := K) 2 m s g * X *
      (glTwistF (F := K) 2 m s g)ᵀ) : antiSub (F := K) m) : Matrix (Fin m) (Fin m) K) =
      glTwistF (F := K) 2 m s g * (qAlt m X : Matrix (Fin m) (Fin m) K) *
        (glTwistF (F := K) 2 m s g)ᵀ := by
    intro g X
    simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hle := antiSub_le_gammaSq (F := K) m
  have halt0 := hquot _ (φ ∘ₗ Submodule.inclusion hle) (qAlt m) (qAlt_surjective m) hqAlt
    fun g Y hY => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hTS g (Submodule.inclusion hle Y)
        (hle hY)]
      rfl
  have halt : ∀ Y : gammaSq (F := K) m, (Y : Matrix (Fin m) (Fin m) K) ∈ antiSub (F := K) m →
      φ Y = 0 := fun Y hY => LinearMap.congr_fun halt0 ⟨Y, hY⟩
  have hd : ∀ Y : gammaSq (F := K) m, (∀ i, (Y : Matrix (Fin m) (Fin m) K) i i = 0) → φ Y = 0 :=
    fun Y hd => halt Y (mem_antiSub_of_diag_zero _ Y.2 hd)
  let diagL : (Fin m → K) →ₗ[K] gammaSq (F := K) m :=
    LinearMap.codRestrict _ (Matrix.diagonalLinearMap (Fin m) K K) fun v => by
      change (Matrix.diagonal v)ᵀ = Matrix.diagonal v
      exact Matrix.diagonal_transpose v
  have hdiagL : ∀ v, ((diagL v : gammaSq (F := K) m) : Matrix (Fin m) (Fin m) K) =
      Matrix.diagonal v := fun v => rfl
  have hsq : ∀ (g : GL (Fin m) K) (i k : Fin m),
      glTwistF (F := K) 2 m (s + 1) g i k = (glTwistF (F := K) 2 m s g i k) ^ 2 := by
    intro g i k
    rw [glTwistF_apply, glTwistF_apply, ← map_pow, iterateFrobenius_def, iterateFrobenius_def,
      pow_succ, pow_mul]
  have hχ := dual_any_hom_zero (K := K) (F := K) (p := 2) le_rfl (by omega) ![s + 1] a b ⊤ le_top
    (φ ∘ₗ diagL ∘ₗ (vecTensor (F := K) m).symm.toLinearMap) L R hLR fun g hg z => by
      obtain ⟨v, rfl⟩ := (vecTensor (F := K) m).surjective z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← vecTensor_act,
        LinearEquiv.symm_apply_apply]
      have hmem := mem_gammaSq_sandwich (glTwistF (K := K) (F := K) 2 m s g) _ (diagL v).2
      rw [← hTS ⟨g, hg⟩ (diagL v) hmem, ← sub_eq_zero, ← LinearMap.map_sub]
      refine hd _ fun i => ?_
      simp only [Submodule.coe_sub, hdiagL, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hsq]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  refine LinearMap.ext fun Y => ?_
  have h1 : φ (diagL fun i => (Y : Matrix (Fin m) (Fin m) K) i i) = 0 := by
    have := LinearMap.congr_fun hχ (vecTensor m fun i => (Y : Matrix (Fin m) (Fin m) K) i i)
    simpa using this
  have h2 : φ (Y - diagL fun i => (Y : Matrix (Fin m) (Fin m) K) i i) = 0 :=
    hd _ fun i => by simp [hdiagL]
  rw [LinearMap.map_sub, h1, sub_zero] at h2
  rw [h2, LinearMap.zero_apply]

variable {m} in
/-- Part (2) of `family:parabolic-hom` for additive maps, characteristic `2` (the analogue of
`P6Sym.sym_addHom_dual_zero`): each semilinear component (`P6Sym.semilinear_components`) vanishes by
`gamma_dual_zero`. -/
theorem sym_addHom_dual_zero₂ (hm : 6 ≤ m) (a b : ℕ)
    (L R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hLR : (L = (fun g => ((glTwistF (F := K) 2 m a g)⁻¹)ᵀ) ∧
        R = fun g => glTwistF (F := K) 2 m b g) ∨
      (L = (fun g => glTwistF (F := K) 2 m a g) ∧
        R = fun g => ((glTwistF (F := K) 2 m b g)⁻¹)ᵀ) ∨
      (L = (fun g => ((glTwistF (F := K) 2 m a g)⁻¹)ᵀ) ∧
        R = fun g => ((glTwistF (F := K) 2 m b g)⁻¹)ᵀ))
    (φ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K)
    (hφ : ∀ (g : GL (Fin m) K) (X : gammaSq (F := K) m),
      φ (symConj m g X) = L g * φ X * (R g)ᵀ) :
    ∀ X, φ X = 0 := by
  obtain ⟨ψ, hsum, heq⟩ := semilinear_components (p := 2) L R φ hφ
  have hz : ∀ s, s < Nat.log 2 (Fintype.card K) → ψ s = 0 := fun s hs =>
    gamma_dual_zero m hm s a b L R hLR (ψ s) (heq s hs)
  intro X
  rw [hsum]
  exact Finset.sum_eq_zero fun s hs => by rw [hz s (Finset.mem_range.1 hs)]; rfl

/-! ## The radical -/

/-- **The radical step** in characteristic `2` (`family:binary-acyclic`), as `P6Sym.radical`. -/
theorem radical₂ (hm : 6 ≤ m) {a b : ℕ} (ha : a < Nat.log 2 (Fintype.card K))
    (hb : b < Nat.log 2 (Fintype.card K)) (C : gammaSq (F := K) m → Matrix (Ix m) (Ix m) K)
    (hadd : ∀ S T, C (S + T) = C S + pairRep 2 m a b (uHom m (Multiplicative.ofAdd S)) (C T))
    (hequiv : ∀ (A : GL (Fin m) K) S,
      C (symConj m (A : Matrix (Fin m) (Fin m) K) S) = pairRep 2 m a b (lev m A) (C S)) :
    ∃ β : Matrix (Ix m) (Ix m) K, (∀ A, pairRep 2 m a b (lev m A) β = β) ∧
      ∀ S, C S = pairRep 2 m a b (uHom m (Multiplicative.ofAdd S)) β - β := by
  have hadd' := fun S T => (hadd S T).trans (by rw [pairRep_u])
  have hequiv' := fun A S => (hequiv A S).trans (by rw [pairRep_lev])
  have h0 : C 0 = 0 := by
    have := hadd 0 0
    rw [add_zero, ofAdd_zero, map_one, map_one, one_apply_eq_self] at this
    exact (left_eq_add.1 this)
  -- the bottom grade
  let φ₂₂ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₂₂
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by rw [hadd' S T]; rfl }
  have h₂₂ := sym_addHom_dual_zero₂ hm a b _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) φ₂₂
    fun A S => by
      change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₂ = _
      rw [hequiv' A S, toBlocks_fromBlocks₂₂]
      rfl
  have h22 : ∀ S, (C S).toBlocks₂₂ = 0 := h₂₂
  -- the middle grades
  let φ₁₂ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₁₂
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by
        rw [hadd' S T]
        change (C S).toBlocks₁₂ + ((C T).toBlocks₁₂ + _ * (C T).toBlocks₂₂) = _
        rw [h22, Matrix.mul_zero, add_zero] }
  have h₁₂ := sym_addHom_dual_zero₂ hm a b _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) φ₁₂
    fun A S => by
      change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₂ = _
      rw [hequiv' A S, toBlocks_fromBlocks₁₂]
      rfl
  have h12 : ∀ S, (C S).toBlocks₁₂ = 0 := h₁₂
  let φ₂₁ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₂₁
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by
        rw [hadd' S T]
        change (C S).toBlocks₂₁ + ((C T).toBlocks₂₁ + (C T).toBlocks₂₂ * _) = _
        rw [h22, Matrix.zero_mul, add_zero] }
  have h₂₁ := sym_addHom_dual_zero₂ hm a b _ _ (Or.inl ⟨rfl, rfl⟩) φ₂₁
    fun A S => by
      change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₁ = _
      rw [hequiv' A S, toBlocks_fromBlocks₂₁]
      rfl
  have h21 : ∀ S, (C S).toBlocks₂₁ = 0 := h₂₁
  -- the top grade
  let φ₁₁ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₁₁
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by
        rw [hadd' S T]
        change (C S).toBlocks₁₁ + ((C T).toBlocks₁₁ + _ * (C T).toBlocks₂₁ +
          ((C T).toBlocks₁₂ + _ * (C T).toBlocks₂₂) * _) = _
        rw [h22, h21, h12, Matrix.mul_zero, add_zero, add_zero, Matrix.zero_mul, add_zero] }
  obtain ⟨κ, hκ, h11⟩ := sym_addHom_eq (p := 2) hm ha hb φ₁₁ fun A S => by
    change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₁ = _
    rw [hequiv' A S, toBlocks_fromBlocks₁₁]
    rfl
  refine ⟨fromBlocks 0 (κ • 1) 0 0, fun A => ?_, fun S => ?_⟩
  · rw [pairRep_lev']
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, sideRep_apply, Matrix.mul_zero, Matrix.zero_mul]
    congr 1
    by_cases hab : a = b
    · subst hab
      rw [twistDualHom_false_coe, twistDualHom_true_coe, Matrix.transpose_transpose,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    · simp [hκ hab]
  · have s₁₁ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₁₁ = X.toBlocks₁₁ - Y.toBlocks₁₁ :=
      fun _ _ => rfl
    have s₁₂ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₁₂ = X.toBlocks₁₂ - Y.toBlocks₁₂ :=
      fun _ _ => rfl
    have s₂₁ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₂₁ = X.toBlocks₂₁ - Y.toBlocks₂₁ :=
      fun _ _ => rfl
    have s₂₂ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₂₂ = X.toBlocks₂₂ - Y.toBlocks₂₂ :=
      fun _ _ => rfl
    refine Matrix.ext_iff_blocks.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [show (C S).toBlocks₁₁ = φ₁₁ S from rfl, h11 S, s₁₁, pairRep_u]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, zero_add, sub_zero, Matrix.smul_mul,
        Matrix.one_mul]
      by_cases hab : a = b
      · subst hab
        rfl
      · simp [hκ hab]
    · rw [h12 S, s₁₂, pairRep_u]
      simp
    · rw [h21 S, s₂₁, pairRep_u]
      simp
    · rw [h22 S, s₂₂, pairRep_u]
      simp


/-! ## `Sp(J0)` and `Sp(J)` -/

/-- **`H^1(Sp(J0), Mat(2m, K)) = 0`** for `g · X = g^{[a]} X (g^{[b]})ᵀ`, `a, b < [K : F_2]`, in
characteristic `2`, given `hGL` (`family:binary-acyclic`), as `P6Sym.sp0_pairRep_h1`. -/
theorem sp0_pairRep_h1₂ (hm : 10 ≤ m)
    (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) {a b : ℕ}
    (ha : a < Nat.log 2 (Fintype.card K)) (hb : b < Nat.log 2 (Fintype.card K)) :
    H1Zero (pairRep (K := K) 2 m a b) := by
  rw [h1Zero_iff]
  intro c hc
  have hcb : ∀ g h, c (g * h) = c g + pairRep 2 m a b g (c h) := hc
  -- normalize on the Levi
  obtain ⟨β, hβ⟩ := (h1Zero_iff _).1 (levi_h1₂ m hGL a b) (fun A => c (lev m A))
    fun A B => by
      show c (lev m (A * B)) = c (lev m A) + _
      rw [map_mul, hcb]
      rfl
  set c' : sp0 (K := K) m → Matrix (Ix m) (Ix m) K :=
    fun g => c g - (pairRep 2 m a b g β - β) with hc'def
  have hc' : ∀ g h, c' (g * h) = c' g + pairRep 2 m a b g (c' h) := by
    intro g h
    simp only [hc'def, hcb, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc'lev : ∀ A, c' (lev m A) = 0 := fun A => by
    simp only [hc'def]
    rw [show c (lev m A) = _ from hβ A]
    simp
  -- the radical
  set C : gammaSq (F := K) m → Matrix (Ix m) (Ix m) K :=
    fun S => c' (uHom m (Multiplicative.ofAdd S)) with hCdef
  have hadd : ∀ S T, C (S + T) = C S + pairRep 2 m a b (uHom m (Multiplicative.ofAdd S)) (C T) :=
    fun S T => by simp only [hCdef, ofAdd_add, map_mul, hc']
  have hequiv : ∀ (A : GL (Fin m) K) S,
      C (symConj m (A : Matrix (Fin m) (Fin m) K) S) = pairRep 2 m a b (lev m A) (C S) := by
    intro A S
    have h := congrArg c' (lev_mul_uHom m A S)
    rw [hc', hc', hc'lev, map_zero, add_zero, zero_add] at h
    exact h.symm
  obtain ⟨β₀, hβ₀lev, hβ₀⟩ := radical₂ m (by omega) ha hb C hadd hequiv
  -- a coboundary on the parabolic
  have hP : ∀ x ∈ parP m, c' x = pairRep 2 m a b x β₀ - β₀ := by
    intro x hx
    obtain ⟨A, S, rfl⟩ := parP_decomp m hx
    rw [hc', hc'lev, zero_add, show c' (uHom m (Multiplicative.ofAdd S)) = C S from rfl, hβ₀ S,
      map_sub, map_mul, mul_apply_eq_comp, hβ₀lev]
  obtain ⟨b', hb'⟩ := affCoboundary_of_restrict (pairRep (K := K) 2 m a b) (parP m)
    (parP_index_isUnit m 2) (show AffCocycle (pairRep (K := K) 2 m a b) c' from hc') β₀ hP
  refine ⟨b' + β, fun g => ?_⟩
  have h := hb' g
  simp only [hc'def] at h
  rw [map_add]
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel


/-- **`H^1(Sp(J), V^{[a]} ⊗ V^{[b]}) = 0`** in characteristic `2`, `a, b < [K : F_2]`, in matrix
coordinates `X ↦ g^{[a]} X (g^{[b]})ᵀ`: transport `sp0_pairRep_h1₂` along a symplectic basis
(`P6Sym.exists_sympl_change`, `P6Sym.spEquiv`) and `X ↦ Q⁻¹^{[a]} X (Q⁻¹^{[b]})ᵀ`, as in
`P6Sym.clPairRep_untwisted_h1`. -/
theorem spG_matPair_h1₂ {m : ℕ} (hm : 10 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hV : (ClForm.symplectic J).Valid)
    (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) {a b : ℕ}
    (ha : a < Nat.log 2 (Fintype.card K)) (hb : b < Nat.log 2 (Fintype.card K)) :
    H1Zero (Cited.matPairRep ((twistHom 2 (2 * m) a).comp (spG J).subtype)
      ((twistHom 2 (2 * m) b).comp (spG J).subtype)) := by
  obtain ⟨hJt, hJd, hJu⟩ := hV
  obtain ⟨m', Q, Q', hmn, hQQ', hQ'Q, hQJ⟩ := exists_sympl_change J hJt hJd hJu
  obtain rfl : m' = m := by omega
  set fa := iterateFrobenius K 2 a
  set fb := iterateFrobenius K 2 b
  have hid : ∀ (f : K →+* K), Q.map f * Q'.map f = 1 := fun f => by
    rw [← Matrix.map_mul, hQQ', Matrix.map_one _ (map_zero f) (map_one f)]
  have hid' : ∀ (f : K →+* K), Q'.map f * Q.map f = 1 := fun f => by
    rw [← Matrix.map_mul, hQ'Q, Matrix.map_one _ (map_zero f) (map_one f)]
  let E : Matrix (Fin (2 * m')) (Fin (2 * m')) K ≃+ Matrix (Ix m') (Ix m') K :=
    { toFun := fun X => Q'.map fa * X * (Q'.map fb)ᵀ
      invFun := fun Y => Q.map fa * Y * (Q.map fb)ᵀ
      left_inv := fun X => by
        simp only [← Matrix.mul_assoc, hid, Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hid, Matrix.transpose_one, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [← Matrix.mul_assoc, hid', Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hid', Matrix.transpose_one, Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine h1Zero_of_equiv _ _ (spEquiv J Q Q' hQQ' hQ'Q hQJ) E (fun g X => ?_)
    (sp0_pairRep_h1₂ m' hm hGL ha hb)
  change Q'.map fa * (((twistHom 2 (2 * m') a g : GL (Fin (2 * m')) K) :
      Matrix (Fin (2 * m')) (Fin (2 * m')) K) * X *
      ((twistHom 2 (2 * m') b g : GL (Fin (2 * m')) K) : Matrix (Fin (2 * m')) (Fin (2 * m')) K)ᵀ) *
      (Q'.map fb)ᵀ =
    (Q' * ((g : GL (Fin (2 * m')) K) : Matrix (Fin (2 * m')) (Fin (2 * m')) K) * Q).map fa *
      (Q'.map fa * X * (Q'.map fb)ᵀ) *
      ((Q' * ((g : GL (Fin (2 * m')) K) : Matrix (Fin (2 * m')) (Fin (2 * m')) K) * Q).map fb)ᵀ
  rw [P6Sym.twistHom_coe 2 a, P6Sym.twistHom_coe 2 b]
  simp only [Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q.map fa) (Q'.map fa), hid, Matrix.one_mul]
  rw [← Matrix.mul_assoc ((Q'.map fb)ᵀ) ((Q.map fb)ᵀ), ← Matrix.transpose_mul (Q.map fb), hid,
    Matrix.transpose_one, Matrix.one_mul]

/-- **`H^1(Sp(J), T) = 0`** in characteristic `2` (`family:binary-acyclic`): the case `a = b = 0` of
`spG_matPair_h1₂`. -/
theorem spG_sq_h1₂ {m : ℕ} (hm : 10 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hV : (ClForm.symplectic J).Valid)
    (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) :
    H1Zero (sqRep (spG J)) := by
  have h0 : 0 < Nat.log 2 (Fintype.card K) := log_card_pos (p := 2)
  refine (h1QuotZero_congr _ _ (fun g X => ?_) _ _).2 (spG_matPair_h1₂ hm J hV hGL h0 h0)
  have h0' : twistHom (K := K) 2 (2 * m) 0 (g : GL (Fin (2 * m)) K) = g :=
    twistDualHom_zero_false 2 _
  rw [Cited.matPairRep_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, h0']
  rfl

/-- **`H^1(Sp(J), V^{[a]} ⊗ V^{[b]}) = 0`** in characteristic `2`, for all twists `a, b`
(`family:binary-acyclic`): twists only matter modulo `[K : F_2]` (`P6Sym.twistHom_mod`), then
`spG_matPair_h1₂` and the tensor-to-matrix identification `h1Zero_tprod_of_matPairRep`. -/
theorem spG_twist_pair_h1₂ {m : ℕ} (hm : 10 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hV : (ClForm.symplectic J).Valid)
    (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) (a b : ℕ) :
    H1Zero ((Representation.tprod (matRep (twistHom 2 (2 * m) a))
      (matRep (twistHom 2 (2 * m) b))).comp (spG J).subtype) := by
  have h0 : 0 < Nat.log 2 (Fintype.card K) := log_card_pos (p := 2)
  have h := spG_matPair_h1₂ hm J hV hGL (Nat.mod_lt a h0) (Nat.mod_lt b h0)
  rw [P6Sym.twistHom_mod, P6Sym.twistHom_mod] at h
  refine (h1QuotZero_congr _ _ (fun g x => ?_) _ _).2 (h1Zero_tprod_of_matPairRep _ _ h)
  rw [MonoidHom.comp_apply, Representation.tprod_apply, Representation.tprod_apply]
  rfl

end GroupIso.Classical.P6bC2BA
