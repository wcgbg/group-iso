import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PFsGen
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Marks
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupPoly
import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.G7
import GroupIso.ThreeTensor.TTI2.Deep.W19NatSmall.Call

/-!
# The compatible field-value maps of the projected operators at a call of Step G7

The construction of `tensor:compatible-field-quotients` (construction
`tensor:compatible-field-quotients`) for the projected operators of `tensor:projected-pairing-contractions` in the self-dual pattern of `tensor:affine-reduction`, for the
orientation `i` (paired arguments `j = othJ i`, `l = othL i`):

* `etaL`, `markL`: for each unit vector `eₜ` of `V_i^*`, the first listed `η` such that
  `(eₜ, η)` is admissible (`W18Paired.admP`; one exists by `W20PNoFail.sd_marks`, and
  `p^{d_i} ≤ budget` bounds the enumeration);
* `pIn`, `fsP`: the instance of `W19FSys.fsGen` with the listed basis of `𝕂` and the projected
  operators `P_{vₜ} X_{vₜ} P_{vₜ}` of these marks (`W18Paired.dOp`) for the source and the target,
  and the algorithm (with the images of all elements of `𝕂`, `W19FSys.esL`); `fsP_polyTime`;
* `fsP_spec`: the conclusion of `W20PNoFail.sd_field_sys` for the orientation `i`, from
  `W20PNoFail.fsGen_pspec`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Module Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC lcC1 qp_polyTime qdk_polyTime qx_polyTime
  qbudget_polyTime)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Jz (commSub)
open GroupIso.W17Bal (kBas needT eta0 slcN con)
open GroupIso.W18Paired (admP dOp dmP tupM jSl nZ Adm)
open GroupIso.W19FSys (FSIn fsGen esL)
open GroupIso.Deg2.Alg2.FpA (unitV unitV_polyTime')
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.ThreeTensor.Alg2 (unflatM unflatM_polyTime)
open QTMTInst (encFMat encFVec)

/-! ### The algorithm -/

/-- **The chosen second vector of the unit vector `eₜ`**: the first listed `η` with `(eₜ, η)`
admissible (`[]` if there is none). -/
noncomputable def etaL (C : ℕ) (I : QTMTInst) (i t : ℕ) : FVec :=
  ((allVecs I.field.p (I.d i) I.budget).filter fun η => admP C I i (unitV (I.d i) t, η)).headD []

/-- **The chosen mark** `(eₜ, ηₜ)` of the unit vector `eₜ`. -/
noncomputable def markL (C : ℕ) (I : QTMTInst) (i t : ℕ) : FVec × FVec :=
  (unitV (I.d i) t, etaL C I i t)

/-- **The instance of `W19FSys.fsGen`** at a call, for the orientation `i`: the listed basis of
`𝕂` and the projected operators of the chosen marks of the unit vectors for the source and the
target. -/
noncomputable abbrev pIn (C i : ℕ) (g : CallSt) : FSIn where
  p := g.1.field.p
  n := g.1.d (othJ i)
  d0 := g.1.d i
  budget := g.1.budget
  need := needT C g.1 i
  bF := (kBas C g.1 i).map (unflatM g.1.field.p (g.1.d (othJ i)))
  ox := (List.range (g.1.d i)).map fun t => dOp C g.1 i g.1.x (markL C g.1 i t)
  oy := (List.range (g.1.d i)).map fun t => dOp C g.1 i g.1.y (markL C g.1 i t)

/-- **The algorithm for the orientation `i`**: the size `L`, the images of all elements of `𝕂`,
and the values of the source and the target on the unit vectors. -/
noncomputable def fsP (C i : ℕ) (g : CallSt) : ℕ × List FMat × List FMat × List FMat :=
  ((fsGen (pIn C i g)).1,
    esL g.1.field.p (fsGen (pIn C i g)).1 (kBas C g.1 i).length g.1.budget
      (fsGen (pIn C i g)).2.1,
    (fsGen (pIn C i g)).2.2.1, (fsGen (pIn C i g)).2.2.2)

/-! ### Polynomial time -/

section Poly

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem markL_polyTime (i : ℕ) :
    ComputableInPolyTime (fun y : CallSt × ℕ => markL C y.1.1 i y.2) (encPair encCallSt encUnary)
      (encPair encFVec encFVec) := by
  have hI : ComputableInPolyTime (fun y : CallSt × ℕ => y.1.1) (encPair encCallSt encUnary)
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hd := (qdk_polyTime i).comp hI
  have hu : ComputableInPolyTime (fun y : CallSt × ℕ => unitV (y.1.1.d i) y.2)
      (encPair encCallSt encUnary) encFVec := unitV_polyTime' hd (snd _ _)
  have hl : ComputableInPolyTime (fun y : CallSt × ℕ =>
      allVecs y.1.1.field.p (y.1.1.d i) y.1.1.budget) (encPair encCallSt encUnary)
      (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' (qp_polyTime.comp hI) hd
      (qbudget_polyTime.comp hI)
  have ht : ComputableInPolyTime (fun q : (CallSt × ℕ) × FVec =>
      admP C q.1.1.1 i (unitV (q.1.1.1.d i) q.1.2, q.2))
      (encPair (encPair encCallSt encUnary) encFVec) encBool :=
    GroupIso.W18Paired.admP_polyTime' hC i (hI.comp (fst _ _))
      ((hu.comp (fst _ _)).prod (snd _ _))
  have hf := filterWithInput (test := fun (y : CallSt × ℕ) (η : FVec) =>
    admP C y.1.1 i (unitV (y.1.1.d i) y.2, η)) hl ht
  have he : ComputableInPolyTime (fun y : CallSt × ℕ => etaL C y.1.1 i y.2)
      (encPair encCallSt encUnary) encFVec := by
    unfold etaL
    polytime
  unfold markL
  exact hu.prod he

theorem pIn_polyTime (i : ℕ) : ComputableInPolyTime (pIn C i) encCallSt FSIn.enc := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hn := (qdk_polyTime (othJ i)).comp hI
  have hd := (qdk_polyTime i).comp hI
  have hb := qbudget_polyTime.comp hI
  have hc := (GroupIso.W17Bal.needT_polyTime hC i).comp hI
  have hk := (GroupIso.W17Bal.kBas_polyTime hC i).comp hI
  simp only [Function.comp_def] at hp hn hd hb hc hk
  have hF : ComputableInPolyTime (fun g : CallSt =>
      (kBas C g.1 i).map (unflatM g.1.field.p (g.1.d (othJ i)))) encCallSt
      (encList QTMTInst.encFMat) :=
    mapWithInput (f := fun (g : CallSt) v => unflatM g.1.field.p (g.1.d (othJ i)) v) hk
      (unflatM_polyTime.comp (g := fun q : CallSt × FVec => (q.1.1.field.p, q.1.1.d (othJ i), q.2))
        ((hp.comp (fst _ _)).prod ((hn.comp (fst _ _)).prod (snd _ _))))
  have hm := markL_polyTime hC i
  have hO : ∀ (t : CallSt → FVec), ComputableInPolyTime t encCallSt QTMTInst.encFVec →
      ComputableInPolyTime (fun g : CallSt =>
        (List.range (g.1.d i)).map fun k => dOp C g.1 i (t g) (markL C g.1 i k)) encCallSt
        (encList QTMTInst.encFMat) := by
    intro t ht
    refine mapWithInput (f := fun (g : CallSt) k => dOp C g.1 i (t g) (markL C g.1 i k))
      (show ComputableInPolyTime (fun g : CallSt => List.range (g.1.d i)) encCallSt
        (encList encUnary) by clear hF ht hm; polytime) ?_
    exact GroupIso.W18Paired.dOp_polyTime' hC i (hI.comp (fst _ _)) hm (ht.comp (fst _ _))
  have hx := hO _ (qx_polyTime.comp hI)
  have hy := hO _ (GroupIso.W18FMaps.qy_polyTime.comp hI)
  exact GroupIso.W19FSys.fsIn_polyTime' hp hn hd hb hc hF hx hy

/-- **The algorithm runs in polynomial time.** -/
theorem fsP_polyTime (i : ℕ) : ComputableInPolyTime (fsP C i) encCallSt
    (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) := by
  have hG := GroupIso.W19FSys.fsGen_polyTime.comp (pIn_polyTime hC i)
  simp only [Function.comp_def] at hG
  have hL : ComputableInPolyTime (fun g : CallSt => (fsGen (pIn C i g)).1) encCallSt encUnary :=
    (fst _ _).comp hG
  have hes : ComputableInPolyTime (fun g : CallSt => (fsGen (pIn C i g)).2.1) encCallSt
      (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp hG)
  have hlx : ComputableInPolyTime (fun g : CallSt => (fsGen (pIn C i g)).2.2.1) encCallSt
      (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hG))
  have hly : ComputableInPolyTime (fun g : CallSt => (fsGen (pIn C i g)).2.2.2) encCallSt
      (encList QTMTInst.encFMat) := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hG))
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hb := qbudget_polyTime.comp hI
  have hf := (length_list _).comp ((GroupIso.W17Bal.kBas_polyTime hC i).comp hI)
  simp only [Function.comp_def] at hp hb hf
  have hk := GroupIso.W17FMaps.kapL_polyTime.comp (g := fun g : CallSt =>
    (g.1.field.p, (fsGen (pIn C i g)).1, (kBas C g.1 i).length, g.1.budget,
      (fsGen (pIn C i g)).2.1)) (hp.prod (hL.prod (hf.prod (hb.prod hes))))
  simp only [Function.comp_def] at hk
  have hE : ComputableInPolyTime (fun g : CallSt => esL g.1.field.p (fsGen (pIn C i g)).1
      (kBas C g.1 i).length g.1.budget (fsGen (pIn C i g)).2.1) encCallSt
      (encList QTMTInst.encFMat) := by
    unfold esL
    have := (listAppend QTMTInst.encFMat).comp (hk.prod (const [([] : FMat)]))
    simp only [Function.comp_def] at this
    exact this
  unfold fsP
  exact hL.prod (hE.prod (hlx.prod hly))

end Poly

/-! ### Correctness -/

/-- In the self-dual pattern, no failing triple in the projected tuple test means no failing
triple in each orientation. -/
theorem tupP_false {C : ℕ} {I : QTMTInst} {t : FVec} (hall : allPB C I = true)
    (h : tupM C I t = false) {i : ℕ} (hi : i < 3) : GroupIso.W18Paired.tupP C I i t = false := by
  simp only [allPB, Bool.and_eq_true] at hall
  obtain ⟨⟨h0, h1⟩, h2⟩ := hall
  simp only [tupM, h0, h1, h2, Bool.true_and, Bool.or_eq_false_iff] at h
  interval_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- **The conclusion of `W20PNoFail.sd_field_sys` for the orientation `i`** (`tensor:putting-field-values-one-field`
with `tensor:removing-pairing-terms-from-marked-contractions` and `tensor:affine-reduction`). -/
theorem fsP_spec {C : ℕ} (hC : lcC1 ≤ C) {i : ℕ} (hi : i < 3) {R : TRoot} {f : CallSt}
    (hf : G7Hyp R C f) (hall : allPB C (tCall C f).1 = true)
    (htx : tupM C (tCall C f).1 (tCall C f).1.x = false)
    (hty : tupM C (tCall C f).1 (tCall C f).1.y = false)
    [hp : Fact (tCall C f).1.field.p.Prime]
    {ρ : (k : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d k))
      (Fin ((tCall C f).1.d k)) (ZMod (tCall C f).1.field.p)}
    (hρ : (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ) :
    ∃ (K : Subalgebra (ZMod (tCall C f).1.field.p)
        (Matrix (Fin (fsP C i (tCall C f)).1) (Fin (fsP C i (tCall C f)).1)
          (ZMod (tCall C f).1.field.p)))
      (_ : IsField K) (ε : commSub (Dh C (tCall C f) ρ) (ρ (othJ i)) →+* K),
      (∀ c, ∃ e ∈ (fsP C i (tCall C f)).2.1,
        decMat (decFp (tCall C f).1.field.p) (fsP C i (tCall C f)).1 (fsP C i (tCall C f)).1 e =
          ((ε c : K) : Matrix (Fin (fsP C i (tCall C f)).1) (Fin (fsP C i (tCall C f)).1)
            (ZMod (tCall C f).1.field.p))) ∧
      (∀ e ∈ (fsP C i (tCall C f)).2.1, ∃ c,
        decMat (decFp (tCall C f).1.field.p) (fsP C i (tCall C f)).1 (fsP C i (tCall C f)).1 e =
          ((ε c : K) : Matrix (Fin (fsP C i (tCall C f)).1) (Fin (fsP C i (tCall C f)).1)
            (ZMod (tCall C f).1.field.p))) ∧
      PSys (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) (needT C (tCall C f).1 i)
        (slcN (tCall C f).1.d i
          (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.x)) K ε
        (GroupIso.W16T3b.lamM (tCall C f).1.field.p (fsP C i (tCall C f)).1 ((tCall C f).1.d i)
          (fsP C i (tCall C f)).2.2.1) ∧
      PSys (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) (needT C (tCall C f).1 i)
        (slcN (tCall C f).1.d i
          (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.y)) K ε
        (GroupIso.W16T3b.lamM (tCall C f).1.field.p (fsP C i (tCall C f)).1 ((tCall C f).1.d i)
          (fsP C i (tCall C f)).2.2.2) := by
  obtain ⟨hmk0, hUv⟩ := sd_marks hC hf hall hρ hi
  obtain ⟨a', hda, ha68, -⟩ := GroupIso.W19NatSmall.dj_big hC hf hρ (GroupIso.W16Jz.othJ_lt' i)
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hfK := GroupIso.W17Bal.fK_eq hg hC hρ hirr (i := i)
  set g := tCall C f with hgdef
  have hD := GroupIso.W17Bal.irrOn_g hC hf hρ
  have hpall : ∀ k < 3, GroupIso.W16Pair.pairB C g.1 k = true := by
    simp only [allPB, Bool.and_eq_true] at hall
    intro k hk
    interval_cases k
    · exact hall.1.1
    · exact hall.1.2
    · exact hall.2
  have hS := GroupIso.W17Bal.setting_g hg hC hρ hirr hD (hpall i hi)
  -- the numerical facts
  set fk := finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i))) with hfk
  have hdpos : 0 < g.1.d (othJ i) := GroupIso.W19NatSmall.pos_a hS
  have hfpos : 0 < fk := by
    rcases Nat.eq_zero_or_pos fk with h0 | h0
    · exfalso
      have : g.1.d (othJ i) = 0 := by rw [hda, h0, zero_mul]
      omega
    · exact h0
  have hneed : needT C g.1 i = fk * (a' - a' / 32) := by
    rw [GroupIso.W17Bal.needT, hfK, hda, Nat.mul_div_cancel_left _ hfpos]
  have hu6 : ∀ v, Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (nZ C g i) v → 6 * finrank (ZMod g.1.field.p) (GroupIso.W18Paired.Uv (jSl C g i (othL i)) v) <
        needT C g.1 i := by
    intro v hv
    have h1 : finrank (ZMod g.1.field.p) (GroupIso.W18Paired.Uv (jSl C g i (othL i)) v) ≤ 2 * fk :=
      hUv v hv
    have h13 : 13 ≤ a' - a' / 32 := by omega
    have h2 : fk * 13 ≤ fk * (a' - a' / 32) := Nat.mul_le_mul_left _ h13
    rw [hneed]
    omega
  have hmk : ∀ ξ : Fin (g.1.d i) → ZMod g.1.field.p, ∃ η, Adm (Dh C g ρ) (ρ (othJ i))
      (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i) (ξ, η) := by
    intro ξ
    by_cases h0 : ξ = 0
    · subst h0
      exact ⟨0, adm_zero hS⟩
    · exact hmk0 ξ h0
  -- the chosen marks
  have hb := GroupIso.W4Deep.pd_le_budget hg hi
  have hmarks : ∀ t : Fin (g.1.d i), Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
      (jSl C g i (othJ i)) (nZ C g i) (dmP g.1.field.p (g.1.d i) (markL C g.1 i t)) ∧
      (dmP g.1.field.p (g.1.d i) (markL C g.1 i t)).1 = Pi.single t 1 := by
    intro t
    have he1 : decVec (decFp g.1.field.p) (g.1.d i) (unitV (g.1.d i) t) = Pi.single t 1 :=
      GroupIso.Deg2.Alg2.FpA.decVec_unitV (g.1.d i) t t.2
    refine ⟨?_, he1⟩
    have ht0 : (Pi.single t 1 : Fin (g.1.d i) → ZMod g.1.field.p) ≠ 0 := by
      intro h; have := congrFun h t; simp at this
    obtain ⟨η, hη⟩ := hmk0 _ ht0
    obtain ⟨u, hu, hud⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb η
    have hadm : admP C g.1 i (unitV (g.1.d i) t, u) = true := by
      rw [GroupIso.W18Paired.admP_iff hg hi hC hρ hirr hS]
      show Adm _ _ _ _ _ (decVec (decFp g.1.field.p) (g.1.d i) (unitV (g.1.d i) t),
        decVec (decFp g.1.field.p) (g.1.d i) u)
      rw [he1, hud]
      exact hη
    have hmem : u ∈ (allVecs g.1.field.p (g.1.d i) g.1.budget).filter
        (fun η => admP C g.1 i (unitV (g.1.d i) t, η)) := List.mem_filter.2 ⟨hu, hadm⟩
    obtain ⟨a0, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
    have hhead : etaL C g.1 i t = a0 := by rw [etaL, hl]; rfl
    have ha0 : a0 ∈ (allVecs g.1.field.p (g.1.d i) g.1.budget).filter
        (fun η => admP C g.1 i (unitV (g.1.d i) t, η)) := by rw [hl]; exact List.mem_cons_self
    have hadm0 := (List.mem_filter.1 ha0).2
    rw [← hhead] at hadm0
    exact (GroupIso.W18Paired.admP_iff hg hi hC hρ hirr hS _).1 hadm0
  -- the listed operators
  have hd : ∀ (T : FVec) (t : ℕ) (ht : t < g.1.d i),
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
        (((List.range (g.1.d i)).map fun t => dOp C g.1 i T (markL C g.1 i t)).getD t []) =
      dv (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D T))
        (dmP g.1.field.p (g.1.d i) (markL C g.1 i t)) := by
    intro T t ht
    rw [GroupIso.FqLA.getD_map_range _ _ _ ht, dOp, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
      GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
      GroupIso.W18Paired.decMat_prjL hg hi _ (hmarks ⟨t, ht⟩).1]
    have e : opT (nZ C g i) (con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D T))
        (dmP g.1.field.p (g.1.d i) (markL C g.1 i t)).1) =
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
          (GroupIso.W17Bal.opBL C g.1 i T (markL C g.1 i t).1) :=
      opT_eq hS (GroupIso.W17Bal.opBL_mul hg hi hS T _)
    rw [dv, e]
  -- the scalar field
  have hH0 := GroupIso.W19FSys.g7_FdHyp hg hC hρ hirr hS
  have hH : GroupIso.W19FSys.FdHyp (pIn C i g) (commSub (Dh C g ρ) (ρ (othJ i))) :=
    ⟨hH0.field, hH0.E, hH0.wf, hH0.pos, hH0.budget, hH0.two, hH0.le⟩
  obtain ⟨K, hK, ε, hεb, hsx, hsy⟩ := fsGen_pspec (P := pIn C i g) hH hS hmk hu6
    (μx := fun t => dmP g.1.field.p (g.1.d i) (markL C g.1 i t))
    (μy := fun t => dmP g.1.field.p (g.1.d i) (markL C g.1 i t)) hmarks hmarks
    (hd g.1.x) (hd g.1.y)
  have hb' : g.1.field.p ^ (pIn C i g).bF.length ≤ g.1.budget := by
    show g.1.field.p ^ ((kBas C g.1 i).map _).length ≤ g.1.budget
    rw [List.length_map]
    exact le_trans (Nat.pow_le_pow_right hp.out.pos
      (GroupIso.W17Bal.length_kBas_le hg hC hρ hirr hS))
      (GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i))
  have hes := GroupIso.W19FSys.esL_spec ε hH.E hb' hεb
  have hlen : (pIn C i g).bF.length = (kBas C g.1 i).length := List.length_map _
  rw [hlen] at hes
  -- no failing triple
  have hpass : ∀ T : FVec, tupM C g.1 T = false → ∀ V, GroupIso.W18Paired.AdmV (Dh C g ρ)
      (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i) V →
      GroupIso.W17Bal.QPass (needT C g.1 i) (GroupIso.W18Paired.tAlgP (Dh C g ρ) (ρ (othJ i))
        (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D T)) V) := by
    intro T hT V hV
    have h1 := tupP_false hall hT hi
    by_contra hn
    have := (GroupIso.W18Paired.tupP_iff hg hi hC hρ hirr hS T).2 ⟨V, fun h => hn (h hV)⟩
    rw [h1] at this
    exact Bool.false_ne_true this
  exact ⟨K, hK, ε, hes.1, hes.2, hsx (hpass _ htx), hsy (hpass _ hty)⟩

end GroupIso.W20PNoFail
