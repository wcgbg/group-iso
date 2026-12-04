import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Spec
import GroupIso.ThreeTensor.TTI2.Deep.T.T23Cos

/-!
# The high-rank marked family: correctness and the number of cosets

* `firstPair_some`: when the source has a mark `v` of compressed rank at least `dim X / 64`
  (`W17Unbal.hiB`, `tensor:g7-unbalanced-pairing`), a source pair `(v, w)` with `Q(v, w) ≠ 0` is found
  (`v ≠ 0`, and `Q(v, -) ≠ 0` since a nonzero invariant pairing is bijective);
* `hr_ok`: the outcome of `hrWith` is correct (`W14G7P.AltOK`);
* `hr_count`: its plans have at most `p^{2b}` candidate cosets, `b = dim X = dim Y` the least
  argument dimension (`tensor:g7-unbalanced-pairing`: "There are at most `p^{2b}` pairs").

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.Deg2.Alg2.FpA (dotP)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W11DeepT (CoreOK locOf)
open GroupIso.W12G7 (G7Hyp minDim)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W14G7P (AltOK)
open GroupIso.W16Jz (bB)
open GroupIso.W16Pair (unbalB)
open GroupIso.W17Unbal (uIdx etaF qmat qM hiB othJ_lt othL_lt)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-- The listed row `m` of `Q(v, -)` applied to `w` is `vᵀ N_m w`. -/
theorem cast_dotP_qM {p : ℕ} [Fact p.Prime] {C k : ℕ} {I : QTMTInst} (hpI : I.field.p = p)
    (v w : FVec) {m : ℕ} (hm : m < (bB C I k).length) :
    ((dotP I.field.p (I.d (othL k)) ((qM I k (bB C I k) v).getD m []) w : ℕ) : ZMod p) =
      decVec (decFp p) (I.d (othJ k)) v ⬝ᵥ
        (vmat (etaF (p := p) I k (bB C I k) ⟨m, hm⟩) *ᵥ decVec (decFp p) (I.d (othL k)) w) := by
  subst hpI
  have hdec := GroupIso.W17Unbal.decMat_qM (I := I) (i := k) rfl (bB C I k) v
  rw [GroupIso.Deg2.Alg2.FpA.cast_dotP]
  have e2 : (qmat (etaF (p := I.field.p) I k (bB C I k)) (decVec (decFp I.field.p) (I.d (othJ k)) v) *ᵥ
      decVec (decFp I.field.p) (I.d (othL k)) w) ⟨m, hm⟩ =
      decVec (decFp I.field.p) (I.d (othJ k)) v ⬝ᵥ
        (vmat (etaF (p := I.field.p) I k (bB C I k) ⟨m, hm⟩) *ᵥ
          decVec (decFp I.field.p) (I.d (othL k)) w) := by
    rw [qmat_eq, dotProduct_mulVec]
    rfl
  rw [← e2, ← hdec]
  simp only [mulVec, dotProduct, decMat, decVec]
  rfl

/-- **A source pair is found** (`tensor:g7-unbalanced-pairing`). -/
theorem firstPair_some {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    (hun : unbalB C (tCall C f).1 = true)
    (hpos : 0 < (tCall C f).1.d (othJ (uIdx C (tCall C f).1)))
    (hx : hiB C (tCall C f).1 (tCall C f).1.x = true) :
    ∃ vw, firstPair C (uIdx C (tCall C f).1) (tCall C f).1 (tCall C f).1.x = some vw := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact g.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have : Fact f.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp g.1.field.p) 3 := hg.ok.1.2.2
  obtain ⟨hk, hu⟩ := GroupIso.W17Unbal.uIdx_spec hun
  set k := uIdx C g.1 with hkdef
  have hbl : pOf g ^ g.1.d (othL k) ≤ g.1.budget := GroupIso.W4Deep.pd_le_budget hg (othL_lt k)
  have hn : 0 < (bB C g.1 k).length := by
    have := GroupIso.W17Unbal.pairB_of_unbalAt hu
    unfold GroupIso.W16Pair.pairB at this
    simpa [bB] using this
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hD := irrOn_all hC hf hρ
  -- the mark of high compressed rank
  unfold hiB at hx
  rw [List.any_eq_true] at hx
  obtain ⟨v, hvm, hvr⟩ := hx
  rw [decide_eq_true_eq, ← hkdef] at hvr
  set vd := decVec (decFp g.1.field.p) (g.1.d (othJ k)) v with hvd
  have hvd0 : vd ≠ 0 := by
    intro h0
    have hpen : decMat (decFp g.1.field.p) (g.1.d k + (bB C g.1 k).length) (g.1.d (othL k))
        (GroupIso.W17Unbal.penM g.1 k (bB C g.1 k) v g.1.x) = 0 := by
      rw [GroupIso.W17Unbal.decMat_penM rfl hk, ← hvd, h0]
      ext r c
      refine Fin.addCases (fun a => ?_) (fun m => ?_) r
      · simp [GroupIso.W17Unbal.pen, GroupIso.W17Unbal.con_zero_left]
      · simp [GroupIso.W17Unbal.pen, qmat, GroupIso.W17Unbal.qrow]
    have hcrk : GroupIso.W17Unbal.crk C g.1 g.1.x v = 0 := by
      unfold GroupIso.W17Unbal.crk
      rw [← hkdef, FpLA.rank_eq, hpen, Matrix.rank_zero, Nat.zero_sub]
    rw [hcrk] at hvr
    omega
  -- a target-side vector with `Q(v, w) ≠ 0`
  have hN0 := nB_mem hf.inv hC hρ hf.irr k ⟨0, hn⟩
  have hne : vmat (etaF (p := g.1.field.p) g.1 k (bB C g.1 k) ⟨0, hn⟩) ≠ 0 := by
    have hli := nB_li (C := C) (f := f) k
    exact hli.ne_zero _
  have hT := GroupIso.W16Jz.transpose_mem hN0
  have hinjT := GroupIso.W16Jz.ker_bot (hD _ (othJ_lt k)) hT
    (fun h => hne (by
      have := congrArg Matrix.transpose h
      rw [Matrix.transpose_transpose, Matrix.transpose_zero] at this
      exact this))
  have hTv : (vmat (etaF (p := g.1.field.p) g.1 k (bB C g.1 k) ⟨0, hn⟩))ᵀ *ᵥ vd ≠ 0 := by
    intro h0
    exact hvd0 (hinjT (h0.trans (mulVec_zero _).symm))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hTv
  obtain ⟨w, hwm, hwd⟩ := allVecs_complete hbl (Pi.single c 1)
  have hdot : vd ⬝ᵥ (vmat (etaF (p := g.1.field.p) g.1 k (bB C g.1 k) ⟨0, hn⟩) *ᵥ
      decVec (decFp g.1.field.p) (g.1.d (othL k)) w) ≠ 0 := by
    rw [hwd, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]
    exact hc
  have hok : okPair C k g.1 g.1.x (v, w) = true := by
    unfold okPair
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    refine ⟨hvr, (qM g.1 k (bB C g.1 k) v).getD 0 [], ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simpa [qM] using hn)]
      exact List.getElem_mem _
    · have e := cast_dotP_qM (C := C) (k := k) (I := g.1) rfl v w hn
      rw [← e] at hdot
      refine Nat.pos_of_ne_zero fun h0 => hdot ?_
      rw [h0, Nat.cast_zero]
  have hpm : (v, w) ∈ pairsK k g.1 := List.mem_flatMap.2 ⟨v, hvm, List.mem_map.2 ⟨w, hwm, rfl⟩⟩
  unfold firstPair
  cases e : (pairsK k g.1).find? (okPair C k g.1 g.1.x) with
  | some vw => exact ⟨vw, rfl⟩
  | none => exact absurd hok (List.find?_eq_none.1 e _ hpm)

/-- **The outcome of the high-rank marked family is correct** (`tensor:g7-unbalanced-pairing`). -/
theorem hr_ok (C₀ : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    (hun : unbalB C (tCall C f).1 = true)
    (hdim : 64 * (bB C (tCall C f).1 (uIdx C (tCall C f).1)).length ≤
      (tCall C f).1.d (othJ (uIdx C (tCall C f).1)))
    (hx : hiB C (tCall C f).1 (tCall C f).1.x = true) :
    AltOK R (tCall C f) (hrWith alg2 C (tCall C f)) := by
  have hn : 0 < (bB C (tCall C f).1 (uIdx C (tCall C f).1)).length := by
    have := GroupIso.W17Unbal.pairB_of_unbalAt (GroupIso.W17Unbal.uIdx_spec hun).2
    unfold GroupIso.W16Pair.pairB at this
    simpa [bB] using this
  obtain ⟨vw, hvw⟩ := firstPair_some hC hf hun (by omega) hx
  unfold hrWith hrK
  rw [hvw]
  refine ⟨fun g' h => by simp at h, fun _ => ?_⟩
  exact cosU_ok C₀ halg hC hf hun (by omega) (List.find?_some hvw)

/-- The number of marks. -/
theorem length_pairsK (k : ℕ) (I : QTMTInst) :
    (pairsK k I).length ≤ I.field.p ^ I.d (othJ k) * I.field.p ^ I.d (othL k) := by
  unfold pairsK
  rw [List.length_flatMap]
  simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul (GroupIso.W14T23.length_allVecs_le _ _ _)
    (GroupIso.W14T23.length_allVecs_le _ _ _)

/-- **At most `p^{2b}` candidate cosets** (`tensor:g7-unbalanced-pairing`). -/
theorem hr_count {alg2 : EvalQTMTInst → TransOut} {C : ℕ} {g : CallSt}
    (hun : unbalB C g.1 = true) (hdl : g.1.d (othJ (uIdx C g.1)) = g.1.d (othL (uIdx C g.1))) :
    ∀ pl, (locOf g (hrWith alg2 C g).2).1 = some pl → pl.1.length ≤ pOf g ^ (2 * minDim g) := by
  intro pl hpl
  obtain ⟨hk, hu⟩ := GroupIso.W17Unbal.uIdx_spec hun
  obtain ⟨h1, -, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  have hlt : g.1.d (othJ (uIdx C g.1)) < g.1.d (uIdx C g.1) ∧
      g.1.d (othL (uIdx C g.1)) < g.1.d (uIdx C g.1) := by
    unfold GroupIso.W16Pair.unbalAt at hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    exact ⟨hu.1.2, hu.2⟩
  have hmin : minDim g = g.1.d (othJ (uIdx C g.1)) := by
    unfold minDim
    generalize uIdx C g.1 = k at hk hlt hdl
    interval_cases k <;> simp [othJ, othL] at hlt hdl ⊢ <;> omega
  unfold hrWith hrK at h1 ⊢
  rcases e : firstPair C (uIdx C g.1) g.1 g.1.x with _ | vw
  · rw [e] at h1; simp [GroupIso.W15Alt.emptyOut] at h1
  · simp only [Option.elim, GroupIso.W11DeepT.planT, cosU, List.length_map]
    calc (ansU alg2 C (uIdx C g.1) g.1 vw).length ≤ (pairsK (uIdx C g.1) g.1).length :=
          List.length_filterMap_le _ _
      _ ≤ _ := length_pairsK _ _
      _ = pOf g ^ (2 * minDim g) := by rw [hmin, ← hdl, two_mul, pow_add]

end GroupIso.W18Unbal
