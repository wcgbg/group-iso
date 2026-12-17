import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Basis

/-!
# The high-rank marked family: covariance of the compressed contraction

`obs_cov` (`tensor:g7-unbalanced-pairing`): if `h ∈ H` maps the source pair `(v, w)` to
`(v', w') = (h v, h w)`, with `Q(v, w) ≠ 0`, and maps the contractions of `T` to those of `T'`
up to pairing terms (`con_{v'}(T') = ρ_k(h) con_v(T) ρ_l(h)^T + U Q_{v'}`, the shape of the
contractions of an affine solution with translations in `J(Z)`, `tensor:paired-pair-larger-unpaired-argument`), then
`D_{v',w'}(T') = ρ_k(h) D_{v,w}(T) ρ_l(h)^T`: the pairing terms vanish after the projection
(`Q_{v'} P_{v',w'} = 0`, `tensor:g7-unbalanced-pairing`: "`D_{v,w}(κ(u)) = 0` for every `u`"), and the
projection is covariant (`proj_cov`, `line_cov`).

Also `qw_unit_call`: on such a call, `Q_v W` is invertible when `Q(v, w) ≠ 0`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W12Cubic (Dh vmat vmat_kron)
open GroupIso.W16Jz (bB pairSp BInv nB span_bB IrrOn)
open GroupIso.W17Unbal (etaF qmat qrow qM con rB)

theorem mulVec_eq_sum' {K : Type*} [CommRing K] {a b : ℕ} (M : Matrix (Fin a) (Fin b) K)
    (c : Fin b → K) : M *ᵥ c = ∑ m, c m • (fun t => M t m) := by
  funext t
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The final computation of `obs_cov`. -/
theorem final_alg {K : Type*} [CommRing K] {a b n : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (Rt P P' : Matrix (Fin b) (Fin b) K) (C0 : Matrix (Fin a) (Fin b) K)
    (U0 : Matrix (Fin a) (Fin n) K) (Q' : Matrix (Fin n) (Fin b) K) (hQP : Q' * P' = 0)
    (hRP : Rt * P' = P * Rt) : A * (C0 * P) * Rt = (A * C0 * Rt + U0 * Q') * P' := by
  rw [Matrix.add_mul, Matrix.mul_assoc U0, hQP, Matrix.mul_zero, add_zero, Matrix.mul_assoc (A * C0),
    hRP]
  simp only [Matrix.mul_assoc]

theorem conj_comm {K : Type*} [CommRing K] {b : ℕ} (R S P P' : Matrix (Fin b) (Fin b) K)
    (hRS : R * S = 1) (hSR : S * R = 1) (hPS : P' * S = S * P) : R * P' = P * R := by
  calc R * P' = R * P' * (S * R) := by rw [hSR, Matrix.mul_one]
    _ = R * (P' * S) * R := by simp only [Matrix.mul_assoc]
    _ = R * (S * P) * R := by rw [hPS]
    _ = (R * S) * P * R := by simp only [Matrix.mul_assoc]
    _ = P * R := by rw [hRS, Matrix.one_mul]

section Cov

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k) {k : ℕ}
  (hDj : IrrOn (Dh C f ρ) (ρ (othJ k))) (hDl : IrrOn (Dh C f ρ) (ρ (othL k)))
  (hn : 0 < (bB C f.1 k).length)
include hf hC hρ hirr hDj hDl hn

omit hDl in
/-- The decoded vectors `x_m`: `N_1 x_m = N_m w`. -/
theorem xVs_spec (w : FVec) (m : Fin (bB C f.1 k).length) :
    vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) ⟨0, hn⟩) *ᵥ
        (fun t => wDec (p := f.1.field.p) (f.1.d (othL k)) (bB C f.1 k).length
          (xVs f.1.field.p (f.1.d (othJ k)) (f.1.d (othL k)) (bB C f.1 k) w) t m) =
      vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) m) *ᵥ
        decVec (decFp f.1.field.p) (f.1.d (othL k)) w := by
  have hN0 := nB_mem hf hC hρ hirr k ⟨0, hn⟩
  have hne : vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) ⟨0, hn⟩) ≠ 0 := by
    have hli := nB_li (C := C) (f := f) k
    exact hli.ne_zero _
  have hcol : (fun t => wDec (p := f.1.field.p) (f.1.d (othL k)) (bB C f.1 k).length
      (xVs f.1.field.p (f.1.d (othJ k)) (f.1.d (othL k)) (bB C f.1 k) w) t m) =
      decVec (decFp f.1.field.p) (f.1.d (othL k)) (xV f.1.field.p (f.1.d (othJ k)) (f.1.d (othL k))
        ((bB C f.1 k).getD 0 []) ((bB C f.1 k).getD m []) w) := by
    funext t
    simp only [wDec, Matrix.of_apply, xVs]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, ← List.getD_eq_getElem _ [] m.2]
  have e0 : decMat (decFp f.1.field.p) (f.1.d (othJ k)) (f.1.d (othL k))
      (nMat (f.1.d (othJ k)) (f.1.d (othL k)) ((bB C f.1 k).getD 0 [])) =
      vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) ⟨0, hn⟩) := decMat_nMat _ _ _
  have em : decVec (decFp f.1.field.p) (f.1.d (othJ k))
      (nVec f.1.field.p (f.1.d (othJ k)) (f.1.d (othL k)) ((bB C f.1 k).getD m []) w) =
      vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) m) *ᵥ
        decVec (decFp f.1.field.p) (f.1.d (othL k)) w := decVec_nVec _ _ _ _
  have hr := GroupIso.W16Jz.range_top hDj hN0 hne
  obtain ⟨x, hx⟩ : vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) m) *ᵥ
      decVec (decFp f.1.field.p) (f.1.d (othL k)) w ∈
      LinearMap.range (Matrix.toLin' (vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) ⟨0, hn⟩))) := by
    rw [hr]; trivial
  have hsol := GroupIso.W16Jz.solN_spec (p := f.1.field.p) (n := f.1.d (othJ k))
    (m := f.1.d (othL k)) (A := nMat (f.1.d (othJ k)) (f.1.d (othL k)) ((bB C f.1 k).getD 0 []))
    (v := nVec f.1.field.p (f.1.d (othJ k)) (f.1.d (othL k)) ((bB C f.1 k).getD m []) w)
    ⟨x, by rw [e0, em, ← hx, Matrix.toLin'_apply]⟩
  rw [e0, em] at hsol
  rw [hcol]
  exact hsol

/-- **`Q_v W` is invertible** when `Q(v, w) ≠ 0` (`tensor:g7-unbalanced-pairing`). -/
theorem qw_unit_call (v w : FVec)
    (hvw : ∃ m, decVec (decFp f.1.field.p) (f.1.d (othJ k)) v ⬝ᵥ
      (vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) m) *ᵥ
        decVec (decFp f.1.field.p) (f.1.d (othL k)) w) ≠ 0) :
    IsUnit (qmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k))
      (decVec (decFp f.1.field.p) (f.1.d (othJ k)) v) *
        wDec (p := f.1.field.p) (f.1.d (othL k)) (bB C f.1 k).length
          (xVs f.1.field.p (f.1.d (othJ k)) (f.1.d (othL k)) (bB C f.1 k) w)).det := by
  rw [qmat_eq]
  exact qw_unit hDj hDl _ (nB_mem hf hC hρ hirr k) (nB_li (C := C) k)
    (nB_span hf hC hρ hirr k) ⟨0, hn⟩ _ _ _ (xVs_spec hf hC hρ hirr hDj hn w) hvw

/-- **Covariance of the compressed contraction** (`tensor:g7-unbalanced-pairing`). -/
theorem obs_cov (hB : BInv ρ C) (hk : k < 3) (h : f.1.H) {v w v' w' X Y : FVec}
    (hv' : decVec (decFp f.1.field.p) (f.1.d (othJ k)) v' =
      (ρ (othJ k) h)⁻¹ᵀ *ᵥ decVec (decFp f.1.field.p) (f.1.d (othJ k)) v)
    (hw' : decVec (decFp f.1.field.p) (f.1.d (othL k)) w' =
      (ρ (othL k) h)⁻¹ᵀ *ᵥ decVec (decFp f.1.field.p) (f.1.d (othL k)) w)
    (hvw : ∃ m, decVec (decFp f.1.field.p) (f.1.d (othJ k)) v ⬝ᵥ
      (vmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k) m) *ᵥ
        decVec (decFp f.1.field.p) (f.1.d (othL k)) w) ≠ 0)
    (U : Matrix (Fin (f.1.d k)) (Fin (bB C f.1 k).length) (ZMod f.1.field.p))
    (hcon : con f.1.d hk (decVec (decFp f.1.field.p) (f.1.d (othJ k)) v')
        (decVec (decFp f.1.field.p) (shapeDim f.1.d rootShape) Y) =
      ρ k h * con f.1.d hk (decVec (decFp f.1.field.p) (f.1.d (othJ k)) v)
          (decVec (decFp f.1.field.p) (shapeDim f.1.d rootShape) X) * (ρ (othL k) h)ᵀ +
        U * qmat (etaF (p := f.1.field.p) f.1 k (bB C f.1 k))
          (decVec (decFp f.1.field.p) (f.1.d (othJ k)) v')) :
    ρ k h * partM (p := f.1.field.p) k f.1 (pairV C k f.1 v w X) * (ρ (othL k) h)ᵀ =
      partM (p := f.1.field.p) k f.1 (pairV C k f.1 v' w' Y) := by
  set dj := f.1.d (othJ k)
  set dl := f.1.d (othL k)
  set η := etaF (p := f.1.field.p) f.1 k (bB C f.1 k) with hηdef
  set vd := decVec (decFp f.1.field.p) dj v
  set wd := decVec (decFp f.1.field.p) dl w
  set vd' := decVec (decFp f.1.field.p) dj v'
  set wd' := decVec (decFp f.1.field.p) dl w'
  set Q := qmat η vd with hQ
  set Q' := qmat η vd' with hQ'
  set W := wDec (p := f.1.field.p) dl (bB C f.1 k).length (xVs f.1.field.p dj dl (bB C f.1 k) w) with hW
  set W' := wDec (p := f.1.field.p) dl (bB C f.1 k).length (xVs f.1.field.p dj dl (bB C f.1 k) w') with hW'
  set S := (ρ (othL k) h)⁻¹ᵀ with hS
  set τ := (rB hB k h⁻¹)ᵀ with hτ
  have hdl := GroupIso.W11DeepT.isUnit_det_rho ρ (othL k) h
  have hRS : (ρ (othL k) h)ᵀ * S = 1 := by
    rw [hS, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdl, Matrix.transpose_one]
  have hSR : S * (ρ (othL k) h)ᵀ = 1 := by
    rw [hS, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdl, Matrix.transpose_one]
  have hττ : (rB hB k h)ᵀ * τ = 1 := by
    rw [hτ, ← Matrix.transpose_mul, ← GroupIso.W17Unbal.rB_mul, inv_mul_cancel,
      GroupIso.W17Unbal.rB_one, Matrix.transpose_one]
  -- the pairing values at `(v', w')`
  have hQcov : Q' = τ * Q * (ρ (othL k) h)ᵀ := by
    rw [hQ', hQ, hv']
    exact GroupIso.W17Unbal.qmat_cov hB k h vd
  have hdot : ∀ (u : Fin dj → ZMod f.1.field.p) (y : Fin dl → ZMod f.1.field.p) (m : Fin (bB C f.1 k).length),
      (qmat η u *ᵥ y) m = u ⬝ᵥ (vmat (η m) *ᵥ y) := by
    intro u y m
    rw [qmat_eq, dotProduct_mulVec]
    rfl
  have hQw : Q' *ᵥ wd' = τ *ᵥ (Q *ᵥ wd) := by
    rw [hQcov, hw', mulVec_mulVec, Matrix.mul_assoc (τ * Q), hRS, Matrix.mul_one, mulVec_mulVec]
  have hvw' : ∃ m, vd' ⬝ᵥ (vmat (η m) *ᵥ wd') ≠ 0 := by
    obtain ⟨m, hm⟩ := hvw
    have hne : Q *ᵥ wd ≠ 0 := fun h0 => hm (by rw [← hdot, h0]; rfl)
    have hne' : Q' *ᵥ wd' ≠ 0 := by
      intro h0
      apply hne
      have : τ *ᵥ (Q *ᵥ wd) = 0 := by rw [← hQw, h0]
      have h2 := congrArg (fun z => (rB hB k h)ᵀ *ᵥ z) this
      simp only [mulVec_zero] at h2
      rwa [mulVec_mulVec, hττ, one_mulVec] at h2
    obtain ⟨m', hm'⟩ := Function.ne_iff.1 hne'
    exact ⟨m', by rw [← hdot]; exact hm'⟩
  have hU := qw_unit_call hf hC hρ hirr hDj hDl hn v w hvw
  have hU' := qw_unit_call hf hC hρ hirr hDj hDl hn v' w' hvw'
  -- the columns of `W` are carried into the span of the columns of `W'`
  have hN0 := nB_mem hf hC hρ hirr k ⟨0, hn⟩
  have hne : vmat (η ⟨0, hn⟩) ≠ 0 := by
    have hli := nB_li (C := C) (f := f) k
    exact hli.ne_zero _
  have hinj := GroupIso.W16Jz.ker_bot hDl hN0 hne
  have hcolm : ∀ m : Fin (bB C f.1 k).length, ∃ a : Fin (bB C f.1 k).length → ZMod f.1.field.p, S *ᵥ (fun t => W t m) = W' *ᵥ a := by
    intro m
    have hx := xVs_spec hf hC hρ hirr hDj hn w m
    have hspan : ∀ η' : Fin (nB f.1 k) → ZMod f.1.field.p, η' ∈ spanVecs (decFp f.1.field.p) (nB f.1 k) (bB C f.1 k) ↔
        vmat η' ∈ pairSp (Dh C f ρ) (ρ (othJ k)) (ρ (othL k)) := span_bB hf hC hρ hirr k
    obtain ⟨N'', hN'', hNe⟩ := line_cov hDj hDl hN0 hne (nB_mem hf hC hρ hirr k m) h
      (fun M hM => pair_inv k hB h hspan M hM) hx
    rw [← GroupIso.W11DeepT.inv_rho] at hNe
    obtain ⟨a, rfl⟩ := nB_span hf hC hρ hirr k N'' hN''
    refine ⟨a, hinj ?_⟩
    rw [hNe, ← hS, ← hw', mulVec_eq_sum' W' a, mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.smul_mulVec, mulVec_smul]
    congr 1
    exact (xVs_spec hf hC hρ hirr hDj hn w' m').symm
  choose a ha using hcolm
  have hcol : ∀ c : Fin (bB C f.1 k).length → ZMod f.1.field.p, ∃ c', S *ᵥ (W *ᵥ c) = W' *ᵥ c' := by
    intro c
    refine ⟨∑ m, c m • a m, ?_⟩
    rw [mulVec_eq_sum' W c, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mulVec_smul, mulVec_smul, ← ha m]
  have hker : ∀ y, Q *ᵥ y = 0 → Q' *ᵥ (S *ᵥ y) = 0 := by
    intro y hy
    rw [hQcov, mulVec_mulVec, Matrix.mul_assoc (τ * Q), hRS, Matrix.mul_one,
      ← mulVec_mulVec, hy, mulVec_zero]
  have hPS := proj_cov hU hU' hker hcol
  -- the final computation
  rw [partM_pairV rfl, partM_pairV rfl, GroupIso.W17Unbal.decMat_conM rfl hk, GroupIso.W17Unbal.decMat_conM rfl hk,
    decMat_projL _ _ _ _ (by rw [GroupIso.W17Unbal.decMat_qM rfl]; exact hU),
    decMat_projL _ _ _ _ (by rw [GroupIso.W17Unbal.decMat_qM rfl]; exact hU'), GroupIso.W17Unbal.decMat_qM rfl, GroupIso.W17Unbal.decMat_qM rfl, hcon]
  have hQP : Q' * (1 - W' * (Q' * W')⁻¹ * Q') = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hU', Matrix.one_mul, sub_self]
  have hRP : (ρ (othL k) h)ᵀ * (1 - W' * (Q' * W')⁻¹ * Q') =
      (1 - W * (Q * W)⁻¹ * Q) * (ρ (othL k) h)ᵀ := conj_comm _ _ _ _ hRS hSR hPS
  exact final_alg _ _ _ _ _ _ _ hQP hRP

end Cov

end GroupIso.W18Unbal
