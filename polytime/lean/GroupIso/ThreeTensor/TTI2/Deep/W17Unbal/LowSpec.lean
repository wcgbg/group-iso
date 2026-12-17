import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Low
import GroupIso.ThreeTensor.TTI2.Deep.G7.Main

/-!
# The unbalanced one-pair pattern: correctness of the low-rank case

`low_spec`: the low-rank case of `tensor:g7-unbalanced-pairing` returns a
correct outcome with at most one candidate coset: when no mark of the source has compressed rank
at least `dim X / 64`, the canonical pair `(W, E)` of the source pencil has
`codim W + dim E ≤ 4(r_0 + f) < b` (`tensor:g7-unbalanced-pairing`); every affine solution maps it to the
canonical pair of the target (`tensor:g7-unbalanced-pairing`); if `W ≠ Y` the transporter of `W` is one coset
of a proper subgroup (`tensor:g7-unbalanced-pairing`); if `W = Y` and `E_0 ≠ 0`, the transporter of
`W_C = E_0` is (`tensor:g7-unbalanced-pairing`); if `W = Y` and `E_0 = 0`, the source lies in `J(Z)`
(`tensor:g7-unbalanced-pairing`), which the failed direct test (i) excludes.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Unbal

open Matrix Module
open GroupIso.ThreeTensor (img bnum IsSmallestMin conjMap)
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (bSp othJ othL jBasis jPart tCall lcC1)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (locOf CoreOK)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W12T (matEquiv perp xPerp coreOf subTr ArgFactorAt)
open GroupIso.W14G7P (AltOut AltOK G7Charge)
open GroupIso.W15Alt (exitIB emptyOut)
open GroupIso.W16Jz (bB BInv reD)
open GroupIso.W16Pair (pairB unbalAt unbalB)

/-- **A subspace match has at most one candidate coset.** -/
theorem charge_coreOf (C : ℕ) (g : CallSt) (a : TransOut) :
    G7Charge C g (locOf g (coreOf g.1.m a)) := by
  intro pl hpl
  obtain ⟨h1, -, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  left
  rcases a with _ | ⟨u, gs⟩
  · simp [coreOf] at h1
  · simp [coreOf, GroupIso.W11DeepT.planT]

theorem matEquiv_coe {K : Type*} [CommRing K] {n : ℕ} (A A' : Matrix (Fin n) (Fin n) K)
    (h1 : A * A' = 1) (h2 : A' * A = 1) :
    (matEquiv A A' h1 h2 : (Fin n → K) →ₗ[K] (Fin n → K)) = Matrix.toLin' A := by
  ext x; rfl

theorem finrank_comap_ι₁_le {K : Type*} [Field K] {a b : ℕ} (E : Submodule K (Fin (a + b) → K)) :
    finrank K (E.comap ι₁) ≤ finrank K E := by
  have h := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (ι₁_injective (K := K)
    (a := a) (b := b)) (E.comap ι₁))
  rw [h]
  exact Submodule.finrank_mono (Submodule.map_comap_le _ _)

theorem spanVecs_ne_bot_of_xPerp {p : ℕ} [Fact p.Prime] {n : ℕ} {X : List FVec}
    (h : (xPerp p n X).isEmpty = false) : spanVecs (decFp p) n (xPerp p n X) ≠ ⊥ := by
  rw [GroupIso.W12T.xPerp_spec]
  intro h0
  have := (GroupIso.W12T.isEmpty_xPerp (p := p) n X).2 h0
  rw [h] at this
  exact Bool.false_ne_true this

/-- **The low-rank case is correct** (`tensor:g7-unbalanced-pairing`): on a call reaching Step G7 whose
comparison after Step G6 has the unbalanced one-pair pattern, fails the direct test (i), has paired
arguments of equal dimension `b ≥ 64 n` (`pair_dims`), and no mark of the source of compressed rank
at least `b/64`, the outcome of `lowAlg` is correct (`AltOK`) and has at most one candidate coset
(`G7Charge`). -/
theorem low_spec {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ∀ (q n budget : ℕ) (Ms : List FMat) [Fact q.Prime], q ^ n ≤ budget →
      IsSmallestMin (GroupIso.W12T.matS (GroupIso.W12T.decSet q n Ms))
        (spanVecs (decFp q) n (can (q, n, budget, Ms))))
    {C₀ : ℕ} {fr : FramesInst → TransOut} (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C₀ → J.Spec (fr J))
    {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    (hexit : exitIB C (tCall C f).1 = false) (hun : unbalB C (tCall C f).1 = true)
    (hdim : (tCall C f).1.d (othJ (uIdx C (tCall C f).1)) =
        (tCall C f).1.d (othL (uIdx C (tCall C f).1)) ∧
      64 * (bB C (tCall C f).1 (uIdx C (tCall C f).1)).length ≤
        (tCall C f).1.d (othJ (uIdx C (tCall C f).1)))
    (hlo : hiB C (tCall C f).1 (tCall C f).1.x = false) :
    AltOK R (tCall C f) (lowAlg can fr C (tCall C f)) ∧
      ((lowAlg can fr C (tCall C f)).1 = none →
        G7Charge C (tCall C f) (locOf (tCall C f) (lowAlg can fr C (tCall C f)).2)) := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact g.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have : Fact f.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp g.1.field.p) 3 := hg.ok.1.2.2
  have hI : g.1.ValidFp 3 := hg.ok.1
  have hs : g.1.shape = rootShape := hg.shape
  have h3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨hi, hu⟩ := uIdx_spec hun
  set i := uIdx C g.1 with hidef
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hB : BInv ρ C := GroupIso.W16Jz.bInv_of hf.inv hC hρ hf.irr
  -- the dimensions
  have hpos : 0 < (bB C g.1 i).length := by
    have := pairB_of_unbalAt hu
    unfold pairB at this
    simpa [bB] using this
  have hdl : g.1.d (othL i) < g.1.d i := by
    have := hu
    unfold unbalAt at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hsum : g.1.d i + g.1.d (othJ i) + g.1.d (othL i) ≤ g.1.dims.sum := by
    have := GroupIso.ThreeTensor.TTI2.sum3_le_sum g.1.dims
    have e : g.1.d i + g.1.d (othJ i) + g.1.d (othL i) = g.1.d 0 + g.1.d 1 + g.1.d 2 := by
      clear_value i
      interval_cases i <;> simp [othJ, othL] <;> ring
    simp only [QTMTInst.d] at e ⊢
    omega
  have hdeg : g.1.field.deg = 1 := by rw [hI.2.1]; rfl
  have hbud0 : g.1.field.p ^ g.1.dims.sum ≤ g.1.budget := by
    have hb := hv.budget
    rwa [hdeg, one_mul] at hb
  have hbud : g.1.field.p ^ nP C g.1 ≤ g.1.budget :=
    le_trans (Nat.pow_le_pow_right hg.ok.1.1.pos
      (show g.1.d (othL i) + (g.1.d i + (bB C g.1 i).length) ≤ g.1.dims.sum by omega)) hbud0
  have hbudj : g.1.field.p ^ g.1.d (othJ i) ≤ g.1.budget :=
    le_trans (Nat.pow_le_pow_right hg.ok.1.1.pos (by omega)) hbud0
  -- the pencils and their canonical pairs
  set η := etaF (p := g.1.field.p) g.1 i (bB C g.1 i) with hηdef
  set Tx := decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.x with hTx
  set Ty := decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.y with hTy
  set Wx := spanVecs (decFp g.1.field.p) (g.1.d (othL i)) (wB can C g.1 g.1.x) with hWxdef
  set Wy := spanVecs (decFp g.1.field.p) (g.1.d (othL i)) (wB can C g.1 g.1.y) with hWydef
  have hWx : IsSmallestMin (penS hi Tx η) Wx := wB_spec rfl hi hcan hbud g.1.x
  have hWy : IsSmallestMin (penS hi Ty η) Wy := wB_spec rfl hi hcan hbud g.1.y
  -- every compressed rank of the source is below `b / 64`
  have hlow : ∀ v, ¬ g.1.d (othJ i) ≤ 64 * ((pen hi Tx η v).rank - (qmat η v).rank) := by
    intro v hv'
    obtain ⟨w, hw, rfl⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hbudj v
    have hany : hiB C g.1 g.1.x = true := by
      unfold hiB
      rw [List.any_eq_true]
      refine ⟨w, hw, decide_eq_true ?_⟩
      unfold crk
      rw [FpLA.rank_eq, FpLA.rank_eq, decMat_penM rfl hi, decMat_qM rfl]
      exact hv'
    rw [hany] at hlo
    exact absurd hlo (by simp)
  -- the bound on the canonical pair (`tensor:g7-unbalanced-pairing`)
  have hR := rank_pen_le hlow
  obtain ⟨U₀, hU₀⟩ := GroupIso.ThreeTensor.tensor_g7_canonical_boundary_bound (penS hi Tx η) _ hR
  have hbW : bnum (penS hi Tx η) Wx ≤ 4 * ((g.1.d (othJ i) - 1) / 64 + (bB C g.1 i).length) :=
    (hWx.1 U₀).trans hU₀
  have h4 : 4 * ((g.1.d (othJ i) - 1) / 64 + (bB C g.1 i).length) < g.1.d (othL i) := by omega
  -- covariance for the transporter elements (`tensor:g7-unbalanced-pairing`)
  have hcov : ∀ h : g.1.H, g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + ch h =
      decVec (decFp g.1.field.p) g.1.D g.1.y →
      Wy = Wx.map (Matrix.toLin' (ρ (othL i) h⁻¹)ᵀ) ∧
      (img (penS hi Ty η) Wy).comap ι₁ =
        ((img (penS hi Tx η) Wx).comap ι₁).map (Matrix.toLin' (ρ i h)) := by
    intro h hT
    have hw : ch h ∈ spanVecs (decFp g.1.field.p) g.1.D (jBasis C g.1) := hf.input.2 ρ hρ ch hch h
    obtain ⟨U, hU⟩ := pen_cov_call hs hun hB h hw hT
    have ex : (reD g.1 hs).symm (decVec (decFp g.1.field.p) g.1.D g.1.x) = Tx := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    have ey : (reD g.1 hs).symm (decVec (decFp g.1.field.p) g.1.D g.1.y) = Ty := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [ex, ey] at hU
    have hA : ρ i h⁻¹ * ρ i h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hD : (rB hB i h)ᵀ * (rB hB i h⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← rB_mul, inv_mul_cancel, rB_one, Matrix.transpose_one]
    have hinj := blk_injective (B := U * (rB hB i h⁻¹)ᵀ) hA hD
    have hMj : (ρ (othJ i) h)⁻¹ᵀ * (ρ (othJ i) h)ᵀ = 1 := by
      rw [← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ (GroupIso.W11DeepT.isUnit_det_rho ρ (othJ i) h), Matrix.transpose_one]
    have h1 : (ρ (othL i) h⁻¹)ᵀ * (ρ (othL i) h)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
    have h2 : (ρ (othL i) h)ᵀ * (ρ (othL i) h⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
    have hS := penS_cov (ρ (othJ i) h) ((ρ (othJ i) h)⁻¹ᵀ) hMj (ρ (othL i) h) ((ρ (othL i) h⁻¹)ᵀ)
      h1 h2 _ hinj hU
    obtain ⟨e1, e2⟩ := canon_cov _ _ hS hWx hWy
    refine ⟨by rw [e1, matEquiv_coe], ?_⟩
    rw [e2]
    have ht : ((LinearEquiv.ofInjectiveEndo (Matrix.toLin' (blk (ρ i h) (U * (rB hB i h⁻¹)ᵀ)
        (rB hB i h⁻¹)ᵀ)) (by intro x y hxy; exact hinj (by simpa using hxy))) :
          (Fin (g.1.d i + (bB C g.1 i).length) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p] _) =
        Matrix.toLin' (blk (ρ i h) (U * (rB hB i h⁻¹)ᵀ) (rB hB i h⁻¹)ᵀ) :=
      LinearMap.ext fun _ => rfl
    rw [ht]
    exact comap_map_blk hD _
  -- the outcome
  have hfac : ∀ k < 3, ArgFactorAt R g k := fun k hk ρ' hρ' σ τ he => hf.args ρ' hρ' σ τ he k hk
  have htr : ∀ σ ∈ tr g g.1.m, ∃ h : g.1.H, h.1 = σ ∧
      g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + ch h =
        decVec (decFp g.1.field.p) g.1.D g.1.y :=
    fun σ hσ => (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
  have hEb : finrank (ZMod g.1.field.p) (img (penS hi Tx η) Wx) < g.1.d (othL i) := by
    have : finrank (ZMod g.1.field.p) (img (penS hi Tx η) Wx) ≤ bnum (penS hi Tx η) Wx := by
      unfold bnum; omega
    omega
  unfold lowAlg
  rw [← hidef]
  split_ifs with hA hE
  · -- `W = Y` and `E_0 = 0`: the source would lie in `J(Z)`
    exfalso
    have hWtop : Wx = ⊤ :=
      (GroupIso.W12T.perp_eq_bot_iff Wx).1 ((GroupIso.W12T.isEmpty_xPerp _ _).1 hA)
    have hE0 : (img (penS hi Tx η) ⊤).comap ι₁ = ⊥ := by
      rw [← hWtop, ← e0B_spec rfl hi g.1.x (wB can C g.1 g.1.x)]
      rw [List.isEmpty_iff] at hE
      rw [hE]
      simp [spanVecs]
    have hj := reD_mem_of_span hs hi (mem_span_of_graph hE0)
    rw [← jBasis_one hun] at hj
    have hx := exitIB_of_mem hf hj
    rw [hx] at hexit
    exact absurd hexit (by simp)
  · -- `W = Y` and `E_0 ≠ 0`: the transporter of `W_C = E_0`
    refine ⟨⟨fun g' h => by simp at h, fun _ => ?_⟩, fun _ => charge_coreOf C g _⟩
    refine GroupIso.W12T.coreOf_ok hg (hfac i hi) hρ
      (GroupIso.W12T.subTr_spec hfr hI (by omega) ρ hρ _ _) ?_ ?_
    · intro σ hσ
      obtain ⟨h, rfl, hT⟩ := htr σ hσ
      refine ⟨h, rfl, ?_⟩
      rw [e0B_spec rfl hi, e0B_spec rfl hi, (hcov h hT).2]
    · have hWtop : Wx = ⊤ :=
        (GroupIso.W12T.perp_eq_bot_iff Wx).1 ((GroupIso.W12T.isEmpty_xPerp _ _).1 hA)
      have hirr : IrredArg g i := hf.irr i hi
      apply GroupIso.W12T.exists_move hirr hρ
      · have hE' : (e0B C g.1 g.1.x (wB can C g.1 g.1.x)).isEmpty = false := by simpa using hE
        exact spanVecs_ne_bot_of_xPerp hE'
      · intro htop
        rw [e0B_spec rfl hi] at htop
        have h1 := finrank_comap_ι₁_le (img (penS hi Tx η) Wx)
        rw [htop] at h1
        simp only [finrank_top, Module.finrank_fin_fun] at h1
        omega
  · -- `W ≠ Y`: the transporter of `W` (through `W^⊥ ≤ V_l`)
    refine ⟨⟨fun g' h => by simp at h, fun _ => ?_⟩, fun _ => charge_coreOf C g _⟩
    have hl3 : othL i < 3 := othL_lt i
    refine GroupIso.W12T.coreOf_ok hg (hfac (othL i) hl3) hρ
      (GroupIso.W12T.subTr_spec hfr hI (by omega) ρ hρ _ _) ?_ ?_
    · intro σ hσ
      obtain ⟨h, rfl, hT⟩ := htr σ hσ
      refine ⟨h, rfl, ?_⟩
      rw [GroupIso.W12T.xPerp_spec, GroupIso.W12T.xPerp_spec, ← hWxdef, ← hWydef, (hcov h hT).1]
      exact (GroupIso.W12T.perp_map (ρ (othL i) h) (ρ (othL i) h⁻¹)
        (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
        Wx).symm
    · have hirr : IrredArg g (othL i) := hf.irr (othL i) hl3
      apply GroupIso.W12T.exists_move hirr hρ
      · exact spanVecs_ne_bot_of_xPerp (by simpa using hA)
      · intro htop
        rw [GroupIso.W12T.xPerp_spec, ← hWxdef] at htop
        have hbot : Wx = ⊥ := (GroupIso.W12T.perp_eq_top_iff Wx).1 htop
        have hb := hbW
        unfold bnum at hb
        rw [hbot, finrank_bot, Module.finrank_fin_fun] at hb
        omega

end GroupIso.W17Unbal
