import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.LowSpec
import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Steps

/-!
# The unbalanced one-pair pattern: the case analysis

The case analysis of `tensor:g7-unbalanced-pairing`: "Enumerate these pairs
for both tensors and compute their ranks. [...] The existence of a rank at least `b/64` is
preserved by every affine transporter, because pairing translations disappear and changes of
arguments and values are invertible. If precisely one tensor has such a pair, return emptiness.
Otherwise, if one exists, [the high-rank marked family]"; otherwise the low-rank case.

* `hiB_iff`: the rank test in matrix terms;
* `hiB_eq`: the rank test is invariant under every affine transporter (the compressed ranks of `x`
  at `v` and of `y` at `h v` agree, by `pen_cov_call` and `qmat_cov`);
* `emptyOut_ok`: emptiness is a correct outcome when the transporter is empty;
* `unbal_spec`: the algorithm `unbalWith algH can fr C` of the pattern is correct with the charge
  of the paper, from an algorithm `algH` of the high-rank marked family.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Unbal

open Matrix Module
open GroupIso.ThreeTensor (IsSmallestMin)
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL jBasis tCall lcC1 zeroC)
open GroupIso.W11DeepT (locOf CoreOK)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut AltOK G7Charge)
open GroupIso.W15Alt (exitIB emptyOut)
open GroupIso.W16Jz (bB BInv reD)
open GroupIso.W16Pair (unbalB)

/-- **The rank test in matrix terms.** -/
theorem hiB_iff {C : ℕ} {I : QTMTInst} [Fact I.field.p.Prime] (hi : uIdx C I < 3)
    (hb : I.field.p ^ I.d (othJ (uIdx C I)) ≤ I.budget) (T : FVec) :
    hiB C I T = true ↔ ∃ v, I.d (othJ (uIdx C I)) ≤
      64 * ((pen hi (decVec (decFp I.field.p) (shapeDim I.d rootShape) T)
          (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I))) v).rank -
        (qmat (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I))) v).rank) := by
  have hcrk : ∀ w, crk C I T w =
      (pen hi (decVec (decFp I.field.p) (shapeDim I.d rootShape) T)
          (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I)))
          (decVec (decFp I.field.p) (I.d (othJ (uIdx C I))) w)).rank -
        (qmat (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I)))
          (decVec (decFp I.field.p) (I.d (othJ (uIdx C I))) w)).rank := by
    intro w
    unfold crk
    rw [FpLA.rank_eq, FpLA.rank_eq, decMat_penM rfl hi, decMat_qM rfl]
  unfold hiB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, -, hw⟩
    exact ⟨_, by rw [← hcrk]; exact of_decide_eq_true hw⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw, rfl⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb v
    exact ⟨w, hw, decide_eq_true (by rw [hcrk]; exact hv)⟩

theorem isUnit_det_of_inj {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : Function.Injective A.mulVec) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_injective_iff_isUnit.1 h)

/-- **The rank test is invariant under every affine transporter** (`tensor:g7-unbalanced-pairing`). -/
theorem hiB_eq {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    (hun : unbalB C (tCall C f).1 = true)
    (hb : (tCall C f).1.field.p ^ (tCall C f).1.d (othJ (uIdx C (tCall C f).1)) ≤
      (tCall C f).1.budget)
    {σ : Equiv.Perm (Fin (tCall C f).1.m)} (hσ : σ ∈ tr (tCall C f) (tCall C f).1.m) :
    hiB C (tCall C f).1 (tCall C f).1.x = hiB C (tCall C f).1 (tCall C f).1.y := by
  revert σ
  set g := tCall C f with hgdef
  intro σ hσ
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact g.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have : Fact f.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp g.1.field.p) 3 := hg.ok.1.2.2
  have hs : g.1.shape = rootShape := hg.shape
  obtain ⟨hi, -⟩ := uIdx_spec hun
  set i := uIdx C g.1 with hidef
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hB : BInv ρ C := GroupIso.W16Jz.bInv_of hf.inv hC hρ hf.irr
  obtain ⟨h, -, hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
  have hw : ch h ∈ spanVecs (decFp g.1.field.p) g.1.D (jBasis C g.1) := hf.input.2 ρ hρ ch hch h
  obtain ⟨U, hU⟩ := pen_cov_call hs hun hB h hw hT
  have ex : (reD g.1 hs).symm (decVec (decFp g.1.field.p) g.1.D g.1.x) =
      decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  have ey : (reD g.1 hs).symm (decVec (decFp g.1.field.p) g.1.D g.1.y) =
      decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.y := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [ex, ey] at hU
  have hA : ρ i h⁻¹ * ρ i h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hD : (rB hB i h)ᵀ * (rB hB i h⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← rB_mul, inv_mul_cancel, rB_one, Matrix.transpose_one]
  have hblk := isUnit_det_of_inj (blk_injective (B := U * (rB hB i h⁻¹)ᵀ) hA hD)
  have hτ : IsUnit (rB hB i h⁻¹)ᵀ.det := Matrix.isUnit_det_of_left_inverse hD
  have hMl : IsUnit (ρ (othL i) h)ᵀ.det := by
    rw [Matrix.det_transpose]; exact GroupIso.W11DeepT.isUnit_det_rho ρ (othL i) h
  -- the compressed ranks correspond
  have hrk : ∀ v,
      (pen hi (decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.y)
          (etaF (p := g.1.field.p) g.1 i (bB C g.1 i)) ((ρ (othJ i) h)⁻¹ᵀ *ᵥ v)).rank -
        (qmat (etaF (p := g.1.field.p) g.1 i (bB C g.1 i)) ((ρ (othJ i) h)⁻¹ᵀ *ᵥ v)).rank =
      (pen hi (decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.x)
          (etaF (p := g.1.field.p) g.1 i (bB C g.1 i)) v).rank -
        (qmat (etaF (p := g.1.field.p) g.1 i (bB C g.1 i)) v).rank := by
    intro v
    rw [hU, qmat_cov hB i h, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hMl,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hblk,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hMl,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hτ]
  have hsurj : ∀ v', ∃ v, (ρ (othJ i) h)⁻¹ᵀ *ᵥ v = v' := fun v' => ⟨(ρ (othJ i) h)ᵀ *ᵥ v', by
    rw [mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (GroupIso.W11DeepT.isUnit_det_rho ρ (othJ i) h),
      Matrix.transpose_one, one_mulVec]⟩
  apply Bool.eq_iff_iff.2
  rw [hiB_iff hi hb, hiB_iff hi hb]
  constructor
  · rintro ⟨v, hv'⟩
    exact ⟨_, by rw [hrk]; exact hv'⟩
  · rintro ⟨v', hv'⟩
    obtain ⟨v, rfl⟩ := hsurj v'
    exact ⟨v, by rw [← hrk]; exact hv'⟩

/-- **Emptiness is a correct outcome when the transporter is empty**, with no candidate coset. -/
theorem emptyOut_ok {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g)
    (he : ∀ σ, σ ∉ tr g g.1.m) : AltOK R g emptyOut ∧ (emptyOut.1 = none →
      G7Charge C g (locOf g emptyOut.2)) := by
  refine ⟨⟨fun g' h => by simp [emptyOut] at h, fun _ => ⟨fun a ha => ?_, fun h => ?_,
    fun h => ?_⟩⟩, fun _ pl hpl => ?_⟩
  · simp only [emptyOut, Option.some.injEq] at ha
    subst ha
    have hm : g.1.m = R.m := hg.ok.2
    refine ⟨fun σ _ hσ => ?_, fun w gs h => by simp at h⟩
    obtain ⟨Rm, RL⟩ := R
    dsimp only at hm
    subst hm
    exact he σ hσ
  · simp [emptyOut] at h
  · simp [emptyOut] at h
  · simp [emptyOut, locOf] at hpl

/-- The budget pays for the marks of `X`. -/
theorem budget_X {R : TRoot} {g : CallSt} (hg : TInv R g) (i : ℕ) :
    g.1.field.p ^ g.1.d (othJ i) ≤ g.1.budget := by
  have hI : g.1.ValidFp 3 := hg.ok.1
  have hdeg : g.1.field.deg = 1 := by rw [hI.2.1]; rfl
  have hb := hg.ok.1.2.2.budget
  rw [hdeg, one_mul] at hb
  refine le_trans (Nat.pow_le_pow_right hg.ok.1.1.pos ?_) hb
  have := GroupIso.ThreeTensor.TTI2.sum3_le_sum g.1.dims
  have hj := othJ_lt i
  simp only [QTMTInst.d] at this ⊢
  interval_cases (othJ i) <;> omega

/-- **The algorithm of the unbalanced one-pair pattern is correct** (`tensor:g7-unbalanced-pairing`): from
an algorithm `algH` of the high-rank marked family (`high_rank_family`), an algorithm `can` of the
canonical subspace and an algorithm `fr` of `transport:frames`, the outcome of
`unbalWith algH can fr C` at the comparison produced by Step G6 is correct with the charge of the
paper, on the inputs of `W16Pair.unbalanced_alt`. -/
theorem unbal_spec {C : ℕ} {algH : CallSt → AltOut}
    (hH : ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → unbalB C (tCall C f).1 = true →
      hiB C (tCall C f).1 (tCall C f).1.x = true → hiB C (tCall C f).1 (tCall C f).1.y = true →
      AltOK R (tCall C f) (algH (tCall C f)) ∧
        ((algH (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algH (tCall C f)).2)))
    {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ∀ (q n budget : ℕ) (Ms : List FMat) [Fact q.Prime], q ^ n ≤ budget →
      IsSmallestMin (GroupIso.W12T.matS (GroupIso.W12T.decSet q n Ms))
        (spanVecs (decFp q) n (can (q, n, budget, Ms))))
    {C₀ : ℕ} {fr : FramesInst → TransOut} (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C₀ → J.Spec (fr J))
    (hC : lcC1 ≤ C) {R : TRoot} {f : CallSt} (hf : G7Hyp R C f)
    (hz : zeroC (tCall C f).1 = false) (hx : exitC (tCall C f) = none)
    (hexit : exitIB C (tCall C f).1 = false) (hun : unbalB C (tCall C f).1 = true) :
    AltOK R (tCall C f) (unbalWith algH can fr C (tCall C f)) ∧
      ((unbalWith algH can fr C (tCall C f)).1 = none →
        G7Charge C (tCall C f) (locOf (tCall C f) (unbalWith algH can fr C (tCall C f)).2)) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨hi, hu⟩ := uIdx_spec hun
  have hdim := pair_dims hC hf hi hu
  unfold unbalWith
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true] at h1
    exact hH R f hf hz hx hexit hun h1.1 h1.2
  · refine emptyOut_ok hg fun σ hσ => ?_
    have he := hiB_eq hC hf hun (budget_X hg _) hσ
    rw [he] at h1 h2
    simp at h1 h2
    simp_all
  · simp only [Bool.or_eq_true, not_or] at h2
    exact low_spec hcan hfr hC hf hexit hun hdim (by simpa using h2.1)

end GroupIso.W17Unbal
