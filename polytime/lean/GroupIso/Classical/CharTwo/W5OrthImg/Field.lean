import GroupIso.Classical.CharTwo.W5OrthImg.Decomp
import GroupIso.Classical.W4SqR.BaseChange

/-!
# The block calculation of `family:orthogonal-image` over the algebraic closure

Helpers (wave 5, key `OrthImg`) for `GroupIso.Classical.orthAlg_subset_envAlg_odd` and
`GroupIso.Classical.orthAlg_subset_envAlg_even` (`family:orthogonal-image`). Let `K` be finite of
characteristic 2, `Q` stable, `F` an algebraically closed extension, and `𝓔 ≤ End_F(Mat(n, F))` the
`F`-span of the tensor-square matrices of the finite group `Ω(Q)` (`omegaEnvF`).

* `siegel_mem_omegaEnvF`: `𝓔` contains the tensor squares of all Siegel transformations of `Q_F`
  (the generation step of `family:orthogonal-density`);
* `Lops_mem`: hence (the parameter `t` ranges over the infinite field `F`) the coefficients
  `L₁, L₂, L₄` of `ρ(ρ_{c, t d})`;
* `hypFrame_exists`: three orthogonal hyperbolic pairs (Witt index `≥ 32`);
* `orthAlg_subset_envAlg`: every element of `𝓑` lies in the defining-field enveloping algebra:
  by `mem_span_of_orthAlg` it is `c · 1 + Σ s + Σ r`, each `s`, `r` lies in `𝓔` after scalar
  extension (`spans_le_of_moves`), and descends to `K` (`W4SqR.mem_of_bcE_mem_span`).
-/

namespace GroupIso.W5OrthImg

open GroupIso.Classical GroupIso.Classical.P6bC2Img Matrix

section Extract

variable {F V : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]

/-- **Coefficient extraction.** If a polynomial curve of degree `≤ 4` in a vector space over an
infinite field lies in a subspace, so do its coefficients. -/
theorem coeffs_mem (M : Submodule F V) (c₀ c₁ c₂ c₃ c₄ : V)
    (hc : ∀ t : F, c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ + t ^ 4 • c₄ ∈ M) :
    c₁ ∈ M ∧ c₂ ∈ M ∧ c₄ ∈ M := by
  have key : ∀ φ : Module.Dual F V, (∀ x ∈ M, φ x = 0) →
      φ c₁ = 0 ∧ φ c₂ = 0 ∧ φ c₄ = 0 := by
    intro φ hφ
    set P : Polynomial F := Polynomial.C (φ c₀) + Polynomial.C (φ c₁) * Polynomial.X +
      Polynomial.C (φ c₂) * Polynomial.X ^ 2 + Polynomial.C (φ c₃) * Polynomial.X ^ 3 +
      Polynomial.C (φ c₄) * Polynomial.X ^ 4
    have hP : P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot P ?_
      have hroot : {x | P.IsRoot x} = Set.univ := Set.eq_univ_of_forall fun t => by
        show P.IsRoot t
        simp only [Polynomial.IsRoot.def, P,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
        have := hφ _ (hc t)
        simp only [map_add, map_smul, smul_eq_mul] at this
        linear_combination this
      rw [hroot]; exact Set.infinite_univ
    have hco : ∀ k, P.coeff k = 0 := fun k => by rw [hP, Polynomial.coeff_zero]
    refine ⟨?_, ?_, ?_⟩
    · have := hco 1; simpa [P, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
        using this
    · have := hco 2; simpa [P, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
        using this
    · have := hco 4; simpa [P, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
        using this
  have mem : ∀ x : V, (∀ φ : Module.Dual F V, (∀ y ∈ M, φ y = 0) → φ x = 0) → x ∈ M := by
    intro x hx
    by_contra hxM
    obtain ⟨φ, hφx, hφM⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxM inferInstance
    refine hφx (hx φ fun y hy => ?_)
    have : φ y ∈ M.map φ := ⟨y, hy, rfl⟩
    rwa [hφM, Submodule.mem_bot] at this
  exact ⟨mem _ fun φ hφ => (key φ hφ).1, mem _ fun φ hφ => (key φ hφ).2.1,
    mem _ fun φ hφ => (key φ hφ).2.2⟩

end Extract

section Expand

variable {L : Type} [Field L] {n : ℕ}

/-- `(1 + t E + t² q F) Y (1 + t E + t² q F)ᵀ = Y + t L₁ Y + t² L₂ Y + t³ L₃ Y + t⁴ L₄ Y`. -/
theorem lr_siegel_expand (J X : Matrix (Fin n) (Fin n) L) (c d : Fin n → L) (t : L) :
    lr (1 + t • Emat J c d + (t ^ 2 * qf J X d) • Fmat J c)
        (1 + t • Emat J c d + (t ^ 2 * qf J X d) • Fmat J c) =
      1 + t • Lop1 J c d + t ^ 2 • Lop2 J X c d + t ^ 3 • Lop3 J X c d + t ^ 4 • Lop4 J X c d := by
  refine LinearMap.ext fun Y => ?_
  simp only [lr_apply, Lop1, Lop2, Lop3, Lop4, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_add, smul_smul]
  module

end Expand


section Conj

variable {L : Type} [Field L] {n : ℕ}

/-- `⟨G Y Gᵀ, Z⟩ = ⟨Y, G⁻¹ Z G⁻ᵀ⟩` when `Gᵀ J G = J`. -/
theorem pp_conj {J G Gi : Matrix (Fin n) (Fin n) L} (hJ : Jᵀ = J) (hG : Gᵀ * J * G = J)
    (hGi : G * Gi = 1) (Y Z : Matrix (Fin n) (Fin n) L) :
    pp J (G * Y * Gᵀ) Z = pp J Y (Gi * Z * Giᵀ) := by
  have e1 : Gᵀ * J = J * Gi := by
    calc Gᵀ * J = Gᵀ * J * (G * Gi) := by rw [hGi, Matrix.mul_one]
      _ = J * Gi := by rw [← Matrix.mul_assoc, hG]
  have e2 : Jᵀ * G = Giᵀ * Jᵀ := by
    rw [← Matrix.transpose_transpose (Jᵀ * G), Matrix.transpose_mul, Matrix.transpose_transpose,
      hJ, e1, Matrix.transpose_mul, hJ]
  rw [pp_eq_trace, pp_eq_trace]
  calc Matrix.trace ((G * Y * Gᵀ)ᵀ * (J * Z * Jᵀ))
      = Matrix.trace (G * (Yᵀ * Gᵀ * (J * Z * Jᵀ))) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.trace (Yᵀ * Gᵀ * (J * Z * Jᵀ) * G) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Yᵀ * ((Gᵀ * J) * Z * (Jᵀ * G))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Yᵀ * (J * (Gi * Z * Giᵀ) * Jᵀ)) := by
        rw [e1, e2]; simp only [Matrix.mul_assoc]

end Conj

section FieldSide

variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

local notation "ι" => algebraMap K F

theorem omegaMat_map {J : Matrix (Fin n) (Fin n) K} (hJ : IsUnit J.det) :
    omegaMat (J.map ι) = (omegaMat J).map ι :=
  Matrix.inv_eq_right_inv (by
    rw [← Matrix.map_mul, omegaMat, Matrix.mul_nonsing_inv _ hJ, Matrix.map_one _ (map_zero _)
      (map_one _)])

theorem sqX_map (Y : Matrix (Fin n) (Fin n) K) : sqX (Y.map ι) = (sqX Y).map ι := by
  change Y.map ι + (Y.map ι)ᵀ = (Y + Yᵀ).map ι
  rw [Matrix.map_add _ (map_add _), Matrix.transpose_map]

theorem pp_map (J Y Z : Matrix (Fin n) (Fin n) K) :
    pp (J.map ι) (Y.map ι) (Z.map ι) = ι (pp J Y Z) := by
  simp [pp_apply, polPair, map_sum, map_mul]

theorem od_map {J X : Matrix (Fin n) (Fin n) K} (h : OD J X) : OD (J.map ι) (X.map ι) where
  symm := by rw [← Matrix.transpose_map, h.symm]
  diag i := by simp [h.diag]
  unit := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h.unit.map _
  sqX_X := by rw [sqX_map, h.sqX_X, omegaMat_map h.unit]

theorem vmv_map (v w : Fin n → K) :
    vecMulVec (vecToF (F := F) v) (vecToF w) = (vecMulVec v w).map ι := by
  ext i j; simp [vecMulVec_apply, vecToF]

theorem qf_map (J X : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    qf (J.map ι) (X.map ι) (vecToF v) = ι (qf J X v) := by
  rw [qf, vmv_map, pp_map]; rfl

theorem bf_map (J : Matrix (Fin n) (Fin n) K) (v w : Fin n → K) :
    bf (J.map ι) (vecToF v) (vecToF w) = ι (bf J v w) := vecToF_dot J v w

variable (Q : QuadraticForm K (Fin n → K))

/-- The polar form of `Q_F` is `b` for the scalar-extended Gram matrix. -/
theorem polar_quadF_eq [CharP K 2] (x y : Fin n → F) :
    QuadraticMap.polar (quadF F Q) x y = bf ((polarMat Q).map ι) x y := by
  rw [← QuadraticMap.polarBilin_apply_apply, polarBilin_quadF, Matrix.toLinearMap₂'_apply']; rfl

/-- `Q_F(v) = ⟨X_F, v vᵀ⟩`. -/
theorem quadF_eq [CharP K 2] (hV : (ClForm.orthogonal Q).Valid) (v : Fin n → F) :
    quadF F Q v = qf ((polarMat Q).map ι) ((qRepX Q).map ι) v := by
  have h := od_map (F := F) (od_of Q hV)
  have hJ : IsUnit (polarMat Q).det := (od_of Q hV).unit
  rw [qf, pp_vmv, quadF_apply]
  have hX : (qRepX Q).map ι = ((polarMat Q).map ι)⁻¹ * (qMat Q).map ι * ((polarMat Q).map ι)⁻¹ := by
    rw [qRepX, Matrix.map_mul, Matrix.map_mul, ← omegaMat, ← omegaMat_map hJ]; rfl
  have e1 : ((polarMat Q).map ι)⁻¹ *ᵥ ((polarMat Q).map ι *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h.unit, Matrix.one_mulVec]
  have e2 : ∀ w, (polarMat Q).map ι *ᵥ (((polarMat Q).map ι)⁻¹ *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.unit, Matrix.one_mulVec]
  rw [hX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, dot_J h, bf, e2]

end FieldSide


section Env

variable {K F : Type} [Field K] [Fintype K] [CharP K 2] [Field F] [Algebra K F] [IsAlgClosed F]
  {n : ℕ}

local notation "ι" => algebraMap K F

/-- **The Siegel transformations of `Q_F` lie in the span of the finite group** (the generation step
of `family:orthogonal-density`, as in the proof of
`family_orthogonal_density`): every Siegel transformation is generated by the radicals of two
opposite singular lines, which lie in the group generated by a Witt cocharacter and `Ω(Q)`, whose
tensor squares lie in `𝓔`. -/
theorem siegel_mem_omegaEnvF (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) {g : GL (Fin n) F}
    (hg : g ∈ Cited.siegelSet (quadF F Q)) : sqRepGL F n g ∈ omegaEnvF F Q := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  obtain ⟨U, U', h, hh⟩ := exists_wittCochar (F := F) Q hV
  obtain ⟨hnd, W, W', hW, hW', hW0, hdim, hpair, hrad⟩ := wittCochar_radical_curves Q hV hS hh
  have hsieg := siegel_subset_closure_unipRad (quadF F Q) hnd hS.1 W W' hW hW' hW0 hdim hpair hg
  set Xs := Set.range h ∪ glMapF F n '' (omegaG Q : Set (GL (Fin n) K))
  have hle : Subgroup.closure (unipRad (quadF F Q) W ∪ unipRad (quadF F Q) W') ≤
      Subgroup.closure Xs := (Subgroup.closure_le _).2 hrad
  have hmem : ∀ g ∈ omegaG Q, sqRepGL F n (glMapF F n g) ∈ omegaEnvF F Q :=
    fun g hg => Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
  have hX : ∀ x ∈ Xs, sqRepGL F n x ∈ omegaEnvF F Q ∧ sqRepGL F n x⁻¹ ∈ omegaEnvF F Q := by
    rintro x (⟨t, rfl⟩ | ⟨g, hg, rfl⟩)
    · rw [← map_inv]
      exact ⟨wittCochar_sq_mem Q hV hS hh t, wittCochar_sq_mem Q hV hS hh t⁻¹⟩
    · rw [← map_inv]
      exact ⟨hmem g hg, hmem _ ((omegaG Q).inv_mem hg)⟩
  have hcl : ∀ x ∈ Subgroup.closure Xs,
      sqRepGL F n x ∈ omegaEnvF F Q ∧ sqRepGL F n x⁻¹ ∈ omegaEnvF F Q := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hX x hx
    | one =>
      have := hmem 1 (omegaG Q).one_mem
      rw [map_one] at this
      simpa using this
    | mul x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · rw [map_mul]; exact omegaEnvF_mul_mem Q hx.1 hy.1
      · rw [_root_.mul_inv_rev, map_mul]; exact omegaEnvF_mul_mem Q hy.2 hx.2
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  exact (hcl g (hle hsieg)).1

variable (Q : QuadraticForm K (Fin n → K))

omit [Fintype K] [CharP K 2] [IsAlgClosed F] in
/-- The elements of `𝓔` commute with `x`. -/
theorem omegaEnvF_sqX {a : Module.End F (Matrix (Fin n) (Fin n) F)} (ha : a ∈ omegaEnvF F Q)
    (Y : Matrix (Fin n) (Fin n) F) : a (sqX Y) = sqX (a Y) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    change _ * (Y + Yᵀ) * _ = _ * Y * _ + (_ * Y * _)ᵀ
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

omit [Fintype K] [IsAlgClosed F] in
/-- `𝓔` is closed under adjoints for the tensor polar pairing. -/
theorem omegaEnvF_adj (hV : (ClForm.orthogonal Q).Valid) {a : Module.End F (Matrix (Fin n) (Fin n) F)}
    (ha : a ∈ omegaEnvF F Q) : ∃ a' ∈ omegaEnvF F Q,
      ∀ Y Z, pp ((polarMat Q).map ι) (a Y) Z = pp ((polarMat Q).map ι) Y (a' Z) := by
  have h := od_map (F := F) (od_of Q hV)
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    refine ⟨sqRepGL F n (glMapF F n ((g⁻¹ : omegaG Q) : GL (Fin n) K)),
      Submodule.subset_span ⟨g⁻¹, rfl⟩, fun Y Z => ?_⟩
    have hgO : (g : GL (Fin n) K) ∈ oG Q := ClForm.derived_le_full (.orthogonal Q) g.2
    have hG : ((glMapF F n (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) F))ᵀ * (polarMat Q).map ι *
        (glMapF F n (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) F) = (polarMat Q).map ι := by
      change (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map ι)ᵀ * _ *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map ι = _
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, oG_gram Q hgO]
    have hGi : (glMapF F n (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) F) *
        (glMapF F n ((g⁻¹ : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← Units.val_mul, ← map_mul, InvMemClass.coe_inv, mul_inv_cancel, map_one]; rfl
    exact pp_conj h.symm hG hGi Y Z
  | zero => exact ⟨0, Submodule.zero_mem _, fun Y Z => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', hx''⟩ := hx
    obtain ⟨y', hy', hy''⟩ := hy
    exact ⟨x' + y', Submodule.add_mem _ hx' hy', fun Y Z => by
      simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, hx'', hy'']⟩
  | smul c x _ hx =>
    obtain ⟨x', hx', hx''⟩ := hx
    exact ⟨c • x', Submodule.smul_mem _ c hx', fun Y Z => by
      simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hx'']⟩

/-- **The Siegel coefficients lie in `𝓔`** (`t` ranges over the infinite field `F`). -/
theorem Lops_mem (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    (c d : Fin n → F) (hc : qf ((polarMat Q).map ι) ((qRepX Q).map ι) c = 0)
    (hcd : bf ((polarMat Q).map ι) c d = 0) :
    Lop1 ((polarMat Q).map ι) c d ∈ omegaEnvF F Q ∧
      Lop2 ((polarMat Q).map ι) ((qRepX Q).map ι) c d ∈ omegaEnvF F Q ∧
      Lop4 ((polarMat Q).map ι) ((qRepX Q).map ι) c d ∈ omegaEnvF F Q := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have h := od_map (F := F) (od_of Q hV)
  set JF := (polarMat Q).map ι
  set XF := (qRepX Q).map ι
  have hneg : ∀ y : Fin n → F, -y = y := fun y => by ext i; simp [CharTwo.neg_eq]
  refine coeffs_mem (omegaEnvF F Q) 1 _ _ (Lop3 JF XF c d) _ fun t => ?_
  have hu : quadF F Q c = 0 := by rw [quadF_eq Q hV]; exact hc
  have huv : QuadraticMap.polar (quadF F Q) c (t • d) = 0 := by
    rw [polar_quadF_eq, bf_smul_right, hcd, mul_zero]
  obtain ⟨g, hg⟩ := P6bC2Dens.isSieg_exists hu huv
  have hgS : g ∈ Cited.siegelSet (quadF F Q) := ⟨c, t • d, hu, huv, fun x => hg x⟩
  have hM : (g : Matrix (Fin n) (Fin n) F) = 1 + t • Emat JF c d + (t ^ 2 * qf JF XF d) • Fmat JF c := by
    refine P6bC2Dens.mat_ext_mulVec' fun x => ?_
    rw [hg, P6bC2Dens.siegLin_apply, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Emat_mulVec h, Fmat_mulVec h, Matrix.one_mulVec, polar_quadF_eq,
      polar_quadF_eq, QuadraticMap.map_smul, quadF_eq Q hV, bf_smul_right, bf_symm h x d,
      bf_symm h x c, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg]
    module
  have e : sqRepGL F n g = lr (1 + t • Emat JF c d + (t ^ 2 * qf JF XF d) • Fmat JF c)
      (1 + t • Emat JF c d + (t ^ 2 * qf JF XF d) • Fmat JF c) :=
    LinearMap.ext fun Y => by rw [sqRepGL_apply, lr_apply, hM]
  have hmem := siegel_mem_omegaEnvF Q hV hS hgS
  rw [e, lr_siegel_expand] at hmem
  exact hmem

end Env


section Frame

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} (Q : QuadraticForm K (Fin n → K))

local notation "P" => QuadraticMap.polar Q

theorem polar_self_two (x : Fin n → K) : P x x = 0 := by
  rw [QuadraticMap.polar_self, two_smul, CharTwo.add_self_eq_zero]

/-- A singular partner: if `Q e = 0` and `b(e, w) = 1`, then `f = w + Q(w) e` is singular with
`b(e, f) = 1`, and `f ⊥ x` whenever `x ⊥ e, w`. -/
theorem singular_partner {e w : Fin n → K} (he : Q e = 0) (hw : P e w = 1) :
    Q (w + Q w • e) = 0 ∧ P e (w + Q w • e) = 1 ∧
      ∀ x, P x e = 0 → P x w = 0 → P x (w + Q w • e) = 0 := by
  have hwe : P w e = 1 := by rw [QuadraticMap.polar_comm]; exact hw
  refine ⟨?_, ?_, fun x hxe hxw => ?_⟩
  · rw [QuadraticMap.map_add Q w (Q w • e), QuadraticMap.map_smul, he, smul_zero, add_zero,
      QuadraticMap.polar_smul_right, hwe, smul_eq_mul, mul_one, CharTwo.add_self_eq_zero]
  · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, polar_self_two, hw,
      smul_zero, add_zero]
  · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hxe, hxw, smul_zero,
      add_zero]

omit [CharP K 2] in
theorem exists_polar_one (hV : (ClForm.orthogonal Q).Valid) {e : Fin n → K} (he : e ≠ 0) :
    ∃ v, P e v = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, P e x ≠ 0 := by
    by_contra h
    push Not at h
    exact he (hV.1 e fun y => by rw [QuadraticMap.polarBilin_apply_apply]; exact h y)
  exact ⟨(P e x)⁻¹ • x, by rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hx]⟩

omit [CharP K 2] in
theorem exists_ker_ne_zero {U : Submodule K (Fin n → K)} {m : ℕ}
    (φ : U →ₗ[K] (Fin m → K)) (hm : m < Module.finrank K U) :
    ∃ u : U, (u : Fin n → K) ≠ 0 ∧ φ u = 0 := by
  have hk := φ.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_fin_fun])
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨u, fun h => hne (Subtype.ext h), hu⟩

/-- **Three orthogonal hyperbolic pairs** over `K`, from the stable Witt index (`≥ 32`). -/
theorem hypFrame_exists (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    Nonempty (HypFrame (polarMat Q) (qRepX Q)) := by
  have h := od_of Q hV
  have hq : ∀ v, qf (polarMat Q) (qRepX Q) v = Q v := fun v => fQ_vecMulVec Q hV v
  have hb : ∀ v w, bf (polarMat Q) v w = P v w := fun v w => (polar_eq_dot Q v w).symm
  have hc : ∀ x y, P x y = P y x := fun x y => QuadraticMap.polar_comm Q x y
  obtain ⟨U, hU, hUQ⟩ := hS.2
  have hUP : ∀ u ∈ U, ∀ u' ∈ U, P u u' = 0 := fun u hu u' hu' => by
    rw [QuadraticMap.polar, hUQ _ (U.add_mem hu hu'), hUQ u hu, hUQ u' hu']; simp
  -- the first pair
  obtain ⟨⟨e, heU⟩, he0, -⟩ := exists_ker_ne_zero (U := U) (m := 0) 0 (by rw [hU]; norm_num)
  obtain ⟨v, hv⟩ := exists_polar_one Q hV he0
  obtain ⟨hQf, hef, -⟩ := singular_partner Q (hUQ e heU) hv
  set f := v + Q v • e
  -- the second pair
  obtain ⟨⟨e₁, he₁U⟩, he₁0, he₁k⟩ := exists_ker_ne_zero
    (LinearMap.pi fun _ : Fin 1 => ((QuadraticMap.polarBilin Q).flip f).comp U.subtype)
    (by rw [hU]; norm_num)
  have he₁f : P e₁ f = 0 := by
    simpa [QuadraticMap.polarBilin_apply_apply] using congrFun he₁k 0
  have hee₁ := hUP e heU e₁ he₁U
  obtain ⟨v₁, hv₁⟩ := exists_polar_one Q hV he₁0
  set w₁ := v₁ - P v₁ f • e - P v₁ e • f
  have hw₁ : P e₁ w₁ = 1 := by
    simp only [w₁, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, hv₁, hc e₁ e,
      hee₁, he₁f, smul_zero, sub_zero]
  have hew₁ : P e w₁ = 0 := by
    simp only [w₁, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_self_two,
      hef, smul_eq_mul, mul_zero, mul_one, sub_zero, hc e v₁, sub_self]
  have hfw₁ : P f w₁ = 0 := by
    simp only [w₁, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_self_two,
      hc f e, hef, smul_eq_mul, mul_zero, mul_one, hc f v₁, sub_self]
  obtain ⟨hQf₁, he₁f₁, hf₁o⟩ := singular_partner Q (hUQ e₁ he₁U) hw₁
  set f₁ := w₁ + Q w₁ • e₁
  have hef₁ : P e f₁ = 0 := hf₁o e hee₁ hew₁
  have hff₁ : P f f₁ = 0 := hf₁o f (by rw [hc]; exact he₁f) hfw₁
  -- the third pair
  obtain ⟨⟨e₂, he₂U⟩, he₂0, he₂k⟩ := exists_ker_ne_zero
    (LinearMap.pi ![((QuadraticMap.polarBilin Q).flip f).comp U.subtype,
      ((QuadraticMap.polarBilin Q).flip f₁).comp U.subtype]) (by rw [hU]; norm_num)
  have he₂f : P e₂ f = 0 := by
    simpa [QuadraticMap.polarBilin_apply_apply] using congrFun he₂k 0
  have he₂f₁ : P e₂ f₁ = 0 := by
    simpa [QuadraticMap.polarBilin_apply_apply] using congrFun he₂k 1
  have hee₂ := hUP e heU e₂ he₂U
  have he₁e₂ := hUP e₁ he₁U e₂ he₂U
  obtain ⟨v₂, hv₂⟩ := exists_polar_one Q hV he₂0
  set w₂ := v₂ - P v₂ f • e - P v₂ e • f - P v₂ f₁ • e₁ - P v₂ e₁ • f₁
  have hw₂ : P e₂ w₂ = 1 := by
    simp only [w₂, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, hv₂, hc e₂ e,
      hee₂, he₂f, hc e₂ e₁, he₁e₂, he₂f₁, smul_zero, sub_zero]
  have hew₂ : P e w₂ = 0 := by
    simp only [w₂, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_self_two,
      hef, hee₁, hef₁, smul_eq_mul, mul_zero, mul_one, sub_zero, hc e v₂, sub_self]
  have hfw₂ : P f w₂ = 0 := by
    simp only [w₂, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_self_two,
      hc f e, hef, hc f e₁, he₁f, hff₁, smul_eq_mul, mul_zero, mul_one, hc f v₂,
      sub_self]
  have he₁w₂ : P e₁ w₂ = 0 := by
    simp only [w₂, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_self_two,
      hc e₁ e, hee₁, he₁f, he₁f₁, smul_eq_mul, mul_zero, mul_one, sub_zero, hc e₁ v₂, sub_self]
  have hf₁w₂ : P f₁ w₂ = 0 := by
    simp only [w₂, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_self_two,
      hc f₁ e, hef₁, hc f₁ f, hff₁, hc f₁ e₁, he₁f₁, smul_eq_mul, mul_zero, mul_one, sub_zero,
      hc f₁ v₂, sub_self]
  obtain ⟨hQf₂, he₂f₂, hf₂o⟩ := singular_partner Q (hUQ e₂ he₂U) hw₂
  set f₂ := w₂ + Q w₂ • e₂
  exact ⟨{ od := h, e := e, f := f, e₁ := e₁, f₁ := f₁, e₂ := e₂, f₂ := f₂
           q_e := by rw [hq]; exact hUQ e heU
           q_f := by rw [hq]; exact hQf
           q_e₁ := by rw [hq]; exact hUQ e₁ he₁U
           q_f₁ := by rw [hq]; exact hQf₁
           q_e₂ := by rw [hq]; exact hUQ e₂ he₂U
           q_f₂ := by rw [hq]; exact hQf₂
           b_ef := by rw [hb]; exact hef
           b_e₁f₁ := by rw [hb]; exact he₁f₁
           b_e₂f₂ := by rw [hb]; exact he₂f₂
           b_ee₁ := by rw [hb]; exact hee₁
           b_ef₁ := by rw [hb]; exact hef₁
           b_fe₁ := by rw [hb, hc]; exact he₁f
           b_ff₁ := by rw [hb]; exact hff₁
           b_ee₂ := by rw [hb]; exact hee₂
           b_ef₂ := by rw [hb]; exact hf₂o e hee₂ hew₂
           b_fe₂ := by rw [hb, hc]; exact he₂f
           b_ff₂ := by rw [hb]; exact hf₂o f (by rw [hc]; exact he₂f) hfw₂
           b_e₁e₂ := by rw [hb]; exact he₁e₂
           b_e₁f₂ := by rw [hb]; exact hf₂o e₁ he₁e₂ he₁w₂
           b_f₁e₂ := by rw [hb, hc]; exact he₂f₁
           b_f₁f₂ := by rw [hb]; exact hf₂o f₁ (by rw [hc]; exact he₂f₁) hf₁w₂ }⟩

end Frame


section Descent

variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

local notation "ι" => algebraMap K F

/-- The image of a frame over `K` in `F^n`. -/
def HypFrame.mapF {J X : Matrix (Fin n) (Fin n) K} (H : HypFrame J X) :
    HypFrame (J.map ι) (X.map ι) where
  od := od_map H.od
  e := vecToF H.e
  f := vecToF H.f
  e₁ := vecToF H.e₁
  f₁ := vecToF H.f₁
  e₂ := vecToF H.e₂
  f₂ := vecToF H.f₂
  q_e := by rw [qf_map, H.q_e, map_zero]
  q_f := by rw [qf_map, H.q_f, map_zero]
  q_e₁ := by rw [qf_map, H.q_e₁, map_zero]
  q_f₁ := by rw [qf_map, H.q_f₁, map_zero]
  q_e₂ := by rw [qf_map, H.q_e₂, map_zero]
  q_f₂ := by rw [qf_map, H.q_f₂, map_zero]
  b_ef := by rw [bf_map, H.b_ef, map_one]
  b_e₁f₁ := by rw [bf_map, H.b_e₁f₁, map_one]
  b_e₂f₂ := by rw [bf_map, H.b_e₂f₂, map_one]
  b_ee₁ := by rw [bf_map, H.b_ee₁, map_zero]
  b_ef₁ := by rw [bf_map, H.b_ef₁, map_zero]
  b_fe₁ := by rw [bf_map, H.b_fe₁, map_zero]
  b_ff₁ := by rw [bf_map, H.b_ff₁, map_zero]
  b_ee₂ := by rw [bf_map, H.b_ee₂, map_zero]
  b_ef₂ := by rw [bf_map, H.b_ef₂, map_zero]
  b_fe₂ := by rw [bf_map, H.b_fe₂, map_zero]
  b_ff₂ := by rw [bf_map, H.b_ff₂, map_zero]
  b_e₁e₂ := by rw [bf_map, H.b_e₁e₂, map_zero]
  b_e₁f₂ := by rw [bf_map, H.b_e₁f₂, map_zero]
  b_f₁e₂ := by rw [bf_map, H.b_f₁e₂, map_zero]
  b_f₁f₂ := by rw [bf_map, H.b_f₁f₂, map_zero]

theorem single_map (i j : Fin n) :
    (Matrix.single i j (1 : F)) = (Matrix.single i j (1 : K)).map ι := by
  rw [Matrix.map_single, map_one]

theorem bcE_rk (J u v : Matrix (Fin n) (Fin n) K) :
    W4SqR.bcE (F := F) (rk J u v) = rk (J.map ι) (u.map ι) (v.map ι) :=
  W4SqR.endF_ext' fun i j => by
    rw [W4SqR.bcE_single, single_map (K := K) (F := F) i j, rk_apply, rk_apply, pp_map]
    ext a b; simp

theorem bcE_sk (J u v : Matrix (Fin n) (Fin n) K) :
    W4SqR.bcE (F := F) (sk J u v) = sk (J.map ι) (u.map ι) (v.map ι) := by
  rw [sk, W4SqR.bcE_add, bcE_rk, bcE_rk, ← sqX_map, ← sqX_map]; rfl

theorem bcE_sqRep (Q : QuadraticForm K (Fin n → K)) (g : omegaG Q) :
    W4SqR.bcE (F := F) (sqRep (omegaG Q) g) = sqRepGL F n (glMapF F n (g : GL (Fin n) K)) :=
  W4SqR.endF_ext' fun i j => by
    rw [W4SqR.bcE_single, single_map (K := K) (F := F) i j, sqRepGL_apply]
    change (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * _ * _).map ι = _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; rfl

/-- **Descent** from `𝓔` to the defining-field enveloping algebra. -/
theorem mem_envAlg_of_bcE (Q : QuadraticForm K (Fin n → K)) {a : Module.End K (Matrix (Fin n) (Fin n) K)}
    (ha : W4SqR.bcE (F := F) a ∈ omegaEnvF F Q) : a ∈ envAlg (sqRep (omegaG Q)) := by
  refine W4SqR.mem_of_bcE_mem_span (F := F) _ a ?_
  refine (Submodule.span_le.2 ?_) ha
  rintro _ ⟨g, rfl⟩
  exact Submodule.subset_span ⟨sqRep (omegaG Q) g, Submodule.subset_span ⟨g, rfl⟩, bcE_sqRep Q g⟩

theorem omPerp_map {J X : Matrix (Fin n) (Fin n) K} (h : OD J X) {p : Matrix (Fin n) (Fin n) K}
    (hp : p ∈ omPerp J) : p.map ι ∈ omPerp (J.map ι) := by
  rw [mem_omPerp, omegaMat_map h.unit, pp_map, mem_omPerp.1 hp, map_zero]

theorem gam0_map {J X : Matrix (Fin n) (Fin n) K} {p : Matrix (Fin n) (Fin n) K}
    (hp : p ∈ gam0 J X) : p.map ι ∈ gam0 (J.map ι) (X.map ι) := by
  rw [mem_gam0] at hp ⊢
  rw [sqX_map, hp.1, pp_map, hp.2, map_zero]
  exact ⟨Matrix.map_zero _ (map_zero _), rfl⟩

end Descent

/-- **`𝓑` lies in the defining-field enveloping algebra** (`family:orthogonal-image`, both
parities). -/
theorem orthAlg_subset_envAlg {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) :
    orthAlg Q ⊆ (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
  intro b hb
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  obtain ⟨hx, c, b', hω, hadj, hX, hX'⟩ := orthAlg_props Q hb
  have hy : ∀ Y, b (yOp (polarMat Q) Y) = yOp (polarMat Q) (b Y) := fun Y =>
    LinearMap.congr_fun (hb.1 (yOp (polarMat Q)) (Set.mem_insert_of_mem _ rfl)) Y
  obtain ⟨γ₀, hγ₀, h1⟩ := exists_gamma0 Q hV hn
  have hmem := mem_span_of_orthAlg h hn hγ₀ h1 b b' c hx hy hω hadj hX hX'
  obtain ⟨H⟩ := hypFrame_exists Q hV hS
  obtain ⟨hR, hSs⟩ := spans_le_of_moves (H.mapF (F := AlgebraicClosure K))
    (omegaEnvF (AlgebraicClosure K) Q) (fun a b ha hb => omegaEnvF_mul_mem Q ha hb)
    (fun a ha => omegaEnvF_sqX Q ha) (fun a ha => omegaEnvF_adj Q hV ha)
    (fun c d hc hcd => Lops_mem Q hV hS c d hc hcd)
  suffices hle : Submodule.span K {(1 : Module.End K (Matrix (Fin n) (Fin n) K))} ⊔
      sSpan (polarMat Q) ⊔ rSpan (polarMat Q) (qRepX Q) ≤ envAlg (sqRep (omegaG Q)) from hle hmem
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨1, map_one _⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    refine mem_envAlg_of_bcE (F := AlgebraicClosure K) Q ?_
    rw [bcE_sk]
    exact hSs (Submodule.subset_span ⟨_, omPerp_map h hp, _, omPerp_map h hq, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    refine mem_envAlg_of_bcE (F := AlgebraicClosure K) Q ?_
    rw [bcE_rk]
    exact hR (Submodule.subset_span ⟨_, gam0_map hp, _, gam0_map hq, rfl⟩)

end GroupIso.W5OrthImg
