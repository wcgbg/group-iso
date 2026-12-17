import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Dec
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Facts
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Equiv

/-!
# The unbalanced one-pair pattern: covariance at the comparison of Step G7

The covariance of the pencil of `tensor:g7-unbalanced-pairing` for the actual affine equation
(`tensor:g7-unbalanced-pairing`), at the comparison produced by Step G6 in the unbalanced one-pair pattern:

* `uIdx_spec`, `pairB_false`, `jBasis_one`: the unpaired position `i`, the other pairs are not
  paired, so `J(Z) = κ_i(V_i ⊗ B_i)` (`tensor:paired-pair-larger-unpaired-argument`: "The only pairing terms in this case
  are `κ(u)(v, w) = u(Q(v, w))`");
* `decVec_insV`, `mem_span_insI`: the listed insertions decode to `insI`, so the decoded
  translations lie in the span of the `insI d i a η_k`;
* `con_of_mem_span`: the contractions of an element of `κ_i(V_i ⊗ B_i)` are `U Q_v`;
* `qmat_cov`: the action on the pairing values: `Q_{h v} = τ_h Q_v ρ_l(h)^T` with
  `τ_h = (ρ_B(h^{-1}))^T` (`tensor:paired-pair-larger-unpaired-argument`: `Q(h_X v, h_Y w) = τ_h(Q(v, w))`);
* `pen_cov_call`: hence for every element `h` of `H` with `ρ_h x + ĉ_h = y`, the pencils of `y`
  and `x` satisfy `D̃'_{h v} = [[ρ_i(h), U τ], [0, τ]] D̃_v ρ_l(h)^T`, with `τ` invertible.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Unbal

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (bSp othJ othL jBasis jPart insV tCall lcC1)
open GroupIso.W10Deep (jSpan)
open GroupIso.W16Jz (bB eB bMat bMat_col rhoB bMat_mul_rhoB kzB kzB_apply BInv reD)
open GroupIso.W16Pair (pairB onePairB unbalAt unbalB)

/-! ### The pattern -/

theorem uIdx_spec {C : ℕ} {I : QTMTInst} (h : unbalB C I = true) :
    uIdx C I < 3 ∧ unbalAt C I (uIdx C I) = true := by
  unfold unbalB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨-, (h0 | h1) | h2⟩ := h
  · simp [uIdx, h0]
  · by_cases h0 : unbalAt C I 0 = true
    · simp [uIdx, h0]
    · simp [uIdx, h0, h1]
  · by_cases h0 : unbalAt C I 0 = true
    · simp [uIdx, h0]
    · by_cases h1 : unbalAt C I 1 = true
      · simp [uIdx, h0, h1]
      · simp [uIdx, h0, h1, h2]

theorem pairB_of_unbalAt {C : ℕ} {I : QTMTInst} {i : ℕ} (h : unbalAt C I i = true) :
    pairB C I i = true := by
  unfold unbalAt at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem pairB_false {C : ℕ} {I : QTMTInst} (h : unbalB C I = true) {k : ℕ} (hk : k < 3)
    (hne : k ≠ uIdx C I) : pairB C I k = false := by
  obtain ⟨hi, hu⟩ := uIdx_spec h
  have hpi := pairB_of_unbalAt hu
  have h1 : onePairB C I = true := by
    unfold unbalB at h; simp only [Bool.and_eq_true] at h; exact h.1
  unfold onePairB at h1
  generalize uIdx C I = i at hi hpi hne
  interval_cases i <;> interval_cases k <;> simp_all

theorem bSp_nil_of_pairB' {C : ℕ} {I : QTMTInst} {i : ℕ} (h : pairB C I i = false) :
    bSp C I (othJ i) (othL i) = [] := by
  unfold pairB at h
  exact List.eq_nil_of_length_eq_zero (by simpa using h)

/-- **In the unbalanced one-pair pattern, `J(Z) = κ_i(V_i ⊗ B_i)`.** -/
theorem jBasis_one {C : ℕ} {I : QTMTInst} (h : unbalB C I = true) :
    jBasis C I = jPart C I (uIdx C I) := by
  obtain ⟨hi, -⟩ := uIdx_spec h
  have hz : ∀ k < 3, k ≠ uIdx C I → jPart C I k = [] := fun k hk hne => by
    simp [jPart, bSp_nil_of_pairB' (pairB_false h hk hne)]
  generalize hu : uIdx C I = i at hi hz ⊢
  interval_cases i
  · simp [jBasis, hz 1 (by norm_num) (by norm_num), hz 2 (by norm_num) (by norm_num)]
  · simp [jBasis, hz 0 (by norm_num) (by norm_num), hz 2 (by norm_num) (by norm_num)]
  · simp [jBasis, hz 0 (by norm_num) (by norm_num), hz 1 (by norm_num) (by norm_num)]

/-! ### Insertions -/

section Ins

variable {I : QTMTInst} (hs : I.shape = rootShape)

/-- **The listed insertions decode to `insI`.** -/
theorem decVec_insV {i : ℕ} (hi : i < 3) (η : FVec) {a : ℕ} (ha : a < I.d i) :
    decVec (decFp I.field.p) I.D (insV I i a η) =
      reD I hs (insI I.d hi ⟨a, ha⟩ (decVec (decFp I.field.p) (I.d (othJ i) * I.d (othL i)) η)) := by
  interval_cases i
  · rw [GroupIso.W16Jz.insV_reD0 hs η ha, insI_eq0]; rfl
  · rw [GroupIso.W16Jz.insV_reD1 hs η ha, insI_eq1]; rfl
  · rw [GroupIso.W16Jz.insV_reD2 hs η ha, insI_eq2]; rfl

/-- **The decoded translations lie in the span of the insertions** `κ_i(e_a ⊗ η_k)`. -/
theorem mem_span_insI {C i : ℕ} (hi : i < 3) {w : Fin I.D → ZMod I.field.p}
    (hw : w ∈ spanVecs (decFp I.field.p) I.D (jPart C I i)) :
    (reD I hs).symm w ∈ Submodule.span (ZMod I.field.p)
      (Set.range fun x : Fin (bB C I i).length × Fin (I.d i) =>
        insI I.d hi x.2 (etaF (p := I.field.p) I i (bB C I i) x.1)) := by
  have hmap : (spanVecs (decFp I.field.p) I.D (jPart C I i)).map (reD I hs).symm.toLinearMap ≤
      Submodule.span (ZMod I.field.p) (Set.range fun x : Fin (bB C I i).length × Fin (I.d i) =>
        insI I.d hi x.2 (etaF (p := I.field.p) I i (bB C I i) x.1)) := by
    rw [spanVecs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨η, hη, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hη
    refine Submodule.subset_span ⟨(⟨k, hk⟩, ⟨a, List.mem_range.1 ha⟩), ?_⟩
    simp only [LinearEquiv.coe_coe]
    rw [decVec_insV hs hi _ (List.mem_range.1 ha), LinearEquiv.symm_apply_apply,
      etaF_eq I i (bB C I i) ⟨k, hk⟩]
    rfl
  exact hmap ⟨w, hw, rfl⟩

end Ins

/-! ### Contractions of elements of `κ_i(V_i ⊗ B_i)` -/

section ConSpan

variable {K : Type*} [Field K] {d : ℕ → ℕ} {i : ℕ} (hi : i < 3) {nB : ℕ}
  (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K)

/-- **The contractions of an element of `κ_i(V_i ⊗ B_i)` are `U Q_v`** (`tensor:paired-pair-larger-unpaired-argument`). -/
theorem con_of_mem_span {Tc : Fin (shapeDim d rootShape) → K}
    (hT : Tc ∈ Submodule.span K (Set.range fun x : Fin nB × Fin (d i) => insI d hi x.2 (η x.1))) :
    ∃ U : Matrix (Fin (d i)) (Fin nB) K, ∀ v, con d hi v Tc = U * qmat η v := by
  induction hT using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨k, a⟩, rfl⟩ := hw
    refine ⟨Matrix.of fun a' k' => if a' = a ∧ k' = k then 1 else 0, fun v => ?_⟩
    ext r c
    rw [con_insI]
    simp only [Matrix.mul_apply, Matrix.of_apply, qmat, ite_mul, one_mul, zero_mul]
    by_cases hr : r = a
    · subst hr
      simp
    · simp [hr]
  | zero => exact ⟨0, fun v => by rw [Matrix.zero_mul]; ext r c; simp [con]⟩
  | add x z _ _ hx hz =>
    obtain ⟨U, hU⟩ := hx
    obtain ⟨U', hU'⟩ := hz
    exact ⟨U + U', fun v => by rw [con_add_right, hU, hU', Matrix.add_mul]⟩
  | smul c x _ hx =>
    obtain ⟨U, hU⟩ := hx
    exact ⟨c • U, fun v => by rw [con_smul_right, hU, Matrix.smul_mul]⟩

end ConSpan

/-! ### The action on the pairing values -/

section Tau

variable {K : Type*} [Field K] {d : ℕ → ℕ} {i : ℕ}

theorem qrow_sum_right {ι : Type*} (S : Finset ι) (η : ι → Fin (d (othJ i) * d (othL i)) → K)
    (v : Fin (d (othJ i)) → K) : qrow d (∑ t ∈ S, η t) v = ∑ t ∈ S, qrow d (η t) v := by
  classical
  induction S using Finset.induction_on with
  | empty => funext c; simp [qrow]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qrow_add_right, ih]

theorem qrow_lin {n : ℕ} (a : Fin n → K) (η : Fin n → Fin (d (othJ i) * d (othL i)) → K)
    (v : Fin (d (othJ i)) → K) (c : Fin (d (othL i))) :
    qrow d (∑ k, a k • η k) v c = ∑ k, a k * qrow d (η k) v c := by
  rw [qrow_sum_right, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [qrow_smul_right, Pi.smul_apply, smul_eq_mul]

end Tau

section TauCall

variable {C : ℕ} {I : QTMTInst} [Fact I.field.p.Prime]
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}

/-- The listed basis of `B_i`, as a matrix indexed by the list. -/
noncomputable def bM (C : ℕ) (I : QTMTInst) (i : ℕ) :
    Matrix (Fin (I.d (othJ i) * I.d (othL i))) (Fin (bB C I i).length) (ZMod I.field.p) :=
  bMat C I i

/-- The action of `H` on `B_i` in the listed basis, as a matrix indexed by the list. -/
noncomputable def rB (hB : BInv ρ C) (i : ℕ) (h : I.H) :
    Matrix (Fin (bB C I i).length) (Fin (bB C I i).length) (ZMod I.field.p) :=
  rhoB hB i h

theorem rB_mul (hB : BInv ρ C) (i : ℕ) (g h : I.H) : rB hB i (g * h) = rB hB i g * rB hB i h :=
  map_mul (rhoB hB i) g h

theorem rB_one (hB : BInv ρ C) (i : ℕ) : rB hB i 1 = 1 := map_one (rhoB hB i)

theorem bM_mul_rB (hB : BInv ρ C) (i : ℕ) (h : I.H) :
    bM C I i * rB hB i h = GroupIso.kron (ρ (othJ i) h) (ρ (othL i) h) * bM C I i :=
  bMat_mul_rhoB hB i h

omit [Fact I.field.p.Prime] in
theorem etaF_bB (i : ℕ) (k : Fin (bB C I i).length) :
    etaF (p := I.field.p) I i (bB C I i) k = (bM C I i).col k := by
  rw [etaF_eq]
  exact (bMat_col C i k).symm

/-- **The action on the pairing values** (`tensor:paired-pair-larger-unpaired-argument`: `Q(h_X v, h_Y w) = τ_h(Q(v, w))`):
`Q_{(ρ_j(h)^{-1})^T v} = (ρ_B(h^{-1}))^T Q_v ρ_l(h)^T`. -/
theorem qmat_cov (hB : BInv ρ C) (i : ℕ) (h : I.H) (v : Fin (I.d (othJ i)) → ZMod I.field.p) :
    qmat (etaF (p := I.field.p) I i (bB C I i)) ((ρ (othJ i) h)⁻¹ᵀ *ᵥ v) =
      (rB hB i h⁻¹)ᵀ * qmat (etaF (p := I.field.p) I i (bB C I i)) v * (ρ (othL i) h)ᵀ := by
  have hA : (ρ (othJ i) h)⁻¹ * ρ (othJ i) h = 1 :=
    Matrix.nonsing_inv_mul _ (GroupIso.W11DeepT.isUnit_det_rho ρ (othJ i) h)
  -- the columns of `bMat R = kzB bMat`
  have hcol : ∀ m, ∑ k, rB hB i h k m • etaF (p := I.field.p) I i (bB C I i) k =
      GroupIso.kron (ρ (othJ i) h) (ρ (othL i) h) *ᵥ etaF (p := I.field.p) I i (bB C I i) m := by
    intro m
    have e : (bM C I i * rB hB i h).col m =
        (GroupIso.kron (ρ (othJ i) h) (ρ (othL i) h) * bM C I i).col m := by
      rw [bM_mul_rB]
    rw [GroupIso.W16Jz.col_mul, GroupIso.W16Jz.mul_col] at e
    have he : etaF (p := I.field.p) I i (bB C I i) = fun k => (bM C I i).col k := funext (etaF_bB i)
    rw [he]
    exact e
  -- `Rᵀ Q_{h v} = Q_v ρ_l^T`
  have key : (rB hB i h)ᵀ * qmat (etaF (p := I.field.p) I i (bB C I i))
      ((ρ (othJ i) h)⁻¹ᵀ *ᵥ v) = qmat (etaF (p := I.field.p) I i (bB C I i)) v * (ρ (othL i) h)ᵀ := by
    ext m c
    have e1 : qrow I.d (∑ k, rB hB i h k m • etaF (p := I.field.p) I i (bB C I i) k)
        ((ρ (othJ i) h)⁻¹ᵀ *ᵥ v) c =
        qrow I.d (GroupIso.kron (ρ (othJ i) h) (ρ (othL i) h) *ᵥ
          etaF (p := I.field.p) I i (bB C I i) m) ((ρ (othJ i) h)⁻¹ᵀ *ᵥ v) c := by
      rw [hcol m]
    rw [qrow_lin, qrow_kron _ _ hA] at e1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, qmat]
    rw [e1]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hRR : (rB hB i h⁻¹)ᵀ * (rB hB i h)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← rB_mul, mul_inv_cancel, rB_one, Matrix.transpose_one]
  rw [Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hRR, Matrix.one_mul]

end TauCall

/-! ### The pencils of the source and of the target -/

section Call

variable {C : ℕ} {I : QTMTInst} [Fact I.field.p.Prime] (hs : I.shape = rootShape)

/-- **Covariance of the pencils for the affine equation at the comparison** (`tensor:g7-unbalanced-pairing`): in the unbalanced one-pair pattern, if `ρ_h X + w = Y` with `w ∈ J(Z)`, then
`D̃^Y_{(ρ_j(h)^{-1})^T v} = [[ρ_i(h), U τ], [0, τ]] D̃^X_v ρ_l(h)^T` for some `U`, with
`τ = (ρ_B(h^{-1}))^T` (`rB`). -/
theorem pen_cov_call (hun : unbalB C I = true)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)} (hB : BInv ρ C)
    (h : I.H) {X Y w : Fin I.D → ZMod I.field.p}
    (hw : w ∈ spanVecs (decFp I.field.p) I.D (jBasis C I)) (hT : I.L ρ h *ᵥ X + w = Y) :
    ∃ U : Matrix (Fin (I.d (uIdx C I))) (Fin (bB C I (uIdx C I)).length) (ZMod I.field.p),
      ∀ v, pen (uIdx_spec hun).1 ((reD I hs).symm Y) (etaF (p := I.field.p) I (uIdx C I)
          (bB C I (uIdx C I))) ((ρ (othJ (uIdx C I)) h)⁻¹ᵀ *ᵥ v) =
        blk (ρ (uIdx C I) h) (U * (rB hB (uIdx C I) h⁻¹)ᵀ) (rB hB (uIdx C I) h⁻¹)ᵀ *
          pen (uIdx_spec hun).1 ((reD I hs).symm X)
            (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I))) v *
          (ρ (othL (uIdx C I)) h)ᵀ := by
  have hi := (uIdx_spec hun).1
  rw [jBasis_one hun] at hw
  obtain ⟨U, hU⟩ := con_of_mem_span hi (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I)))
    (mem_span_insI hs hi hw)
  refine ⟨U, fun v => ?_⟩
  have hY : (reD I hs).symm Y = shapeMat I.field.p I.d (fun k => ρ k h) rootShape *ᵥ
      (reD I hs).symm X + (reD I hs).symm w := by
    rw [← hT, map_add]
    congr 1
    rw [show I.L ρ h = GroupIso.W16Jz.lZ I (fun k => ρ k h) from rfl,
      ← LinearEquiv.apply_symm_apply (reD I hs) X, GroupIso.W16Jz.L_reD hs,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [hY]
  exact pen_cov (hi := hi) I.field.p (fun k => ρ k h)
    (Matrix.nonsing_inv_mul _ (GroupIso.W11DeepT.isUnit_det_rho ρ (othJ (uIdx C I)) h)) _ _
    (fun v => qmat_cov hB (uIdx C I) h v) U hU v

end Call

end GroupIso.W17Unbal
