import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GFsGen
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GMarks
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GPoly
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PCall

/-!
# The mixed general-linear pattern: the compatible field-value maps at a call of Step G7

The construction of `tensor:compatible-field-quotients` (construction
`tensor:compatible-field-quotients`) for the projected operators of the marks `(x, φ)` of the mixed general-linear pattern
(`tensor:mixed-general-linear-pattern`) in `tensor:affine-reduction`, for an orientation `i`
with `B_i ≠ 0` (paired arguments `j = othJ i`, `l = othL i`). This is
`TTI2/Deep/W20PNoFail/PCall.lean` for these marks.

* `mkG`, `zL`, `markG`: for each unit vector `eₜ` of `V_i^*`, the first listed datum `z` such that
  the mark of the shape of the orientation with first vector `eₜ` and datum `z` is admissible
  (`W21PGL.admG`; one exists by `W21PGL.gl_marks_of`, and `p^{d_j} ≤ budget` bounds the
  enumeration);
* `pInG`, `fsG`: the instance of `W19FSys.fsGen` with the listed basis of `𝕂` and the projected
  operators `P_{vₜ} X_{vₜ} P_{vₜ}` of these marks (`W21PGL.dOpG`) for the source and the target,
  and the algorithm; `fsG_polyTime`;
* `fsG_spec`: compatible field-value systems of the projected operators of the source and of the
  target in one field over one embedding of `𝕂`, from `W21PGL.fsGen_pspec`, when neither has a
  failing triple in the orientation `i`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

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
open GroupIso.W16Pair (pairB)
open GroupIso.W17Bal (kBas needT eta0 slcN con)
open GroupIso.W18Paired (jSl nZ)
open GroupIso.W19FSys (FSIn fsGen esL)
open GroupIso.Deg2.Alg2.FpA (unitV unitV_polyTime')
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.ThreeTensor.Alg2 (unflatM unflatM_polyTime)
open QTMTInst (encFMat encFVec)

/-! ### The algorithm -/

/-- **The listed mark of the shape `o`** with first vector `ξ` and second datum `z`: `(ξ, [], z)`
when `o`, `(ξ, z, [])` otherwise. -/
def mkG (o : Bool) (ξ z : FVec) : MLG := if o then (ξ, [], z) else (ξ, z, [])

/-- **The chosen datum of the unit vector `eₜ`**: the first listed `z` such that the mark of the
shape of the orientation with first vector `eₜ` and datum `z` is admissible (`[]` if there is
none). -/
noncomputable def zL (C : ℕ) (I : QTMTInst) (i t : ℕ) : FVec :=
  ((allVecs I.field.p (I.d (othJ i)) I.budget).filter fun z =>
    admG C I i (mkG (oG C I i) (unitV (I.d i) t) z)).headD []

/-- **The chosen mark** of the unit vector `eₜ` (the paper's `(eₜ, φₜ)`). -/
noncomputable def markG (C : ℕ) (I : QTMTInst) (i t : ℕ) : MLG :=
  mkG (oG C I i) (unitV (I.d i) t) (zL C I i t)

/-- **The instance of `W19FSys.fsGen`** at a call, for the orientation `i`: the listed basis of
`𝕂` and the projected operators of the chosen marks of the unit vectors for the source and the
target. -/
noncomputable abbrev pInG (C i : ℕ) (g : CallSt) : FSIn where
  p := g.1.field.p
  n := g.1.d (othJ i)
  d0 := g.1.d i
  budget := g.1.budget
  need := needT C g.1 i
  bF := (kBas C g.1 i).map (unflatM g.1.field.p (g.1.d (othJ i)))
  ox := (List.range (g.1.d i)).map fun t => dOpG C g.1 i g.1.x (markG C g.1 i t)
  oy := (List.range (g.1.d i)).map fun t => dOpG C g.1 i g.1.y (markG C g.1 i t)

/-- **The algorithm for the orientation `i`**: the size `L`, the images of all elements of `𝕂`,
and the values of the source and the target on the unit vectors. -/
noncomputable def fsG (C i : ℕ) (g : CallSt) : ℕ × List FMat × List FMat × List FMat :=
  ((fsGen (pInG C i g)).1,
    esL g.1.field.p (fsGen (pInG C i g)).1 (kBas C g.1 i).length g.1.budget
      (fsGen (pInG C i g)).2.1,
    (fsGen (pInG C i g)).2.2.1, (fsGen (pInG C i g)).2.2.2)

/-! ### Polynomial time -/

section Poly

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

omit hC in
theorem mkG_polyTime {γ : Type} {enc : γ ↪ List Bool} {o : γ → Bool} {ξ z : γ → FVec}
    (ho : ComputableInPolyTime o enc encBool) (hξ : ComputableInPolyTime ξ enc encFVec)
    (hz : ComputableInPolyTime z enc encFVec) :
    ComputableInPolyTime (fun y => mkG (o y) (ξ y) (z y)) enc GroupIso.W21PGL.encMG := by
  unfold mkG
  have h1 : ComputableInPolyTime (fun y => ((ξ y, [], z y) : MLG)) enc GroupIso.W21PGL.encMG :=
    hξ.prod ((const _).prod hz)
  have h2 : ComputableInPolyTime (fun y => ((ξ y, z y, []) : MLG)) enc GroupIso.W21PGL.encMG :=
    hξ.prod (hz.prod (const _))
  exact ComputableInPolyTime.ite ho h1 h2

theorem markG_polyTime (i : ℕ) :
    ComputableInPolyTime (fun y : CallSt × ℕ => markG C y.1.1 i y.2) (encPair encCallSt encUnary)
      GroupIso.W21PGL.encMG := by
  have hI : ComputableInPolyTime (fun y : CallSt × ℕ => y.1.1) (encPair encCallSt encUnary)
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hd := (qdk_polyTime i).comp hI
  have hdj := (qdk_polyTime (othJ i)).comp hI
  have ho : ComputableInPolyTime (fun y : CallSt × ℕ => oG C y.1.1 i) (encPair encCallSt encUnary)
      encBool := (GroupIso.W17Bal.pairBal_polyTime hC (othL i)).comp hI
  have hu : ComputableInPolyTime (fun y : CallSt × ℕ => unitV (y.1.1.d i) y.2)
      (encPair encCallSt encUnary) encFVec := unitV_polyTime' hd (snd _ _)
  have hl : ComputableInPolyTime (fun y : CallSt × ℕ =>
      allVecs y.1.1.field.p (y.1.1.d (othJ i)) y.1.1.budget) (encPair encCallSt encUnary)
      (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' (qp_polyTime.comp hI) hdj
      (qbudget_polyTime.comp hI)
  have ht : ComputableInPolyTime (fun q : (CallSt × ℕ) × FVec =>
      admG C q.1.1.1 i (mkG (oG C q.1.1.1 i) (unitV (q.1.1.1.d i) q.1.2) q.2))
      (encPair (encPair encCallSt encUnary) encFVec) encBool :=
    GroupIso.W21PGL.admG_polyTime' hC i (hI.comp (fst _ _))
      (mkG_polyTime (ho.comp (fst _ _)) (hu.comp (fst _ _)) (snd _ _))
  have hf := filterWithInput (test := fun (y : CallSt × ℕ) (z : FVec) =>
    admG C y.1.1 i (mkG (oG C y.1.1 i) (unitV (y.1.1.d i) y.2) z)) hl ht
  have he : ComputableInPolyTime (fun y : CallSt × ℕ => zL C y.1.1 i y.2)
      (encPair encCallSt encUnary) encFVec := by
    unfold zL
    polytime
  unfold markG
  exact mkG_polyTime ho hu he

theorem pInG_polyTime (i : ℕ) : ComputableInPolyTime (pInG C i) encCallSt FSIn.enc := by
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
  have hm := markG_polyTime hC i
  have hO : ∀ (t : CallSt → FVec), ComputableInPolyTime t encCallSt QTMTInst.encFVec →
      ComputableInPolyTime (fun g : CallSt =>
        (List.range (g.1.d i)).map fun k => dOpG C g.1 i (t g) (markG C g.1 i k)) encCallSt
        (encList QTMTInst.encFMat) := by
    intro t ht
    refine mapWithInput (f := fun (g : CallSt) k => dOpG C g.1 i (t g) (markG C g.1 i k))
      (show ComputableInPolyTime (fun g : CallSt => List.range (g.1.d i)) encCallSt
        (encList encUnary) by clear hF ht hm; polytime) ?_
    exact GroupIso.W21PGL.dOpG_polyTime' hC i (hI.comp (fst _ _)) hm (ht.comp (fst _ _))
  have hx := hO _ (qx_polyTime.comp hI)
  have hy := hO _ (GroupIso.W18FMaps.qy_polyTime.comp hI)
  exact GroupIso.W19FSys.fsIn_polyTime' hp hn hd hb hc hF hx hy

/-- **The algorithm runs in polynomial time.** -/
theorem fsG_polyTime (i : ℕ) : ComputableInPolyTime (fsG C i) encCallSt
    (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) := by
  have hG := GroupIso.W19FSys.fsGen_polyTime.comp (pInG_polyTime hC i)
  simp only [Function.comp_def] at hG
  have hL : ComputableInPolyTime (fun g : CallSt => (fsGen (pInG C i g)).1) encCallSt encUnary :=
    (fst _ _).comp hG
  have hes : ComputableInPolyTime (fun g : CallSt => (fsGen (pInG C i g)).2.1) encCallSt
      (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp hG)
  have hlx : ComputableInPolyTime (fun g : CallSt => (fsGen (pInG C i g)).2.2.1) encCallSt
      (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hG))
  have hly : ComputableInPolyTime (fun g : CallSt => (fsGen (pInG C i g)).2.2.2) encCallSt
      (encList QTMTInst.encFMat) := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hG))
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hb := qbudget_polyTime.comp hI
  have hf := (length_list _).comp ((GroupIso.W17Bal.kBas_polyTime hC i).comp hI)
  simp only [Function.comp_def] at hp hb hf
  have hk := GroupIso.W17FMaps.kapL_polyTime.comp (g := fun g : CallSt =>
    (g.1.field.p, (fsGen (pInG C i g)).1, (kBas C g.1 i).length, g.1.budget,
      (fsGen (pInG C i g)).2.1)) (hp.prod (hL.prod (hf.prod (hb.prod hes))))
  simp only [Function.comp_def] at hk
  have hE : ComputableInPolyTime (fun g : CallSt => esL g.1.field.p (fsGen (pInG C i g)).1
      (kBas C g.1 i).length g.1.budget (fsGen (pInG C i g)).2.1) encCallSt
      (encList QTMTInst.encFMat) := by
    unfold esL
    have := (listAppend QTMTInst.encFMat).comp (hk.prod (const [([] : FMat)]))
    simp only [Function.comp_def] at this
    exact this
  unfold fsG
  exact hL.prod (hE.prod (hlx.prod hly))

end Poly

/-! ### Correctness -/

theorem shO_mkG {p m n : ℕ} [Fact p.Prime] (o : Bool) (ξ z : FVec) : ShO o (dmG p m n (mkG o ξ z)) := by
  cases o
  · show decVec (decFp p) n [] = 0
    exact GroupIso.W18Paired.decVec_nil _
  · show decVec (decFp p) n [] = 0
    exact GroupIso.W18Paired.decVec_nil _

theorem fst_dmG_mkG {p m n : ℕ} (o : Bool) (ξ z : FVec) :
    (dmG p m n (mkG o ξ z)).1 = decVec (decFp p) m ξ := by
  cases o <;> rfl

/-- **The compatible field-value maps of the marks `(x, φ)` for the orientation `i`** (`tensor:putting-field-values-one-field` with `tensor:removing-pairing-terms-from-marked-contractions`, `tensor:mixed-general-linear-pattern` and `tensor:affine-reduction`): at a call of Step G7 with exactly two
paired pairs, for an orientation `i` with `B_i ≠ 0` at which neither the source nor the target has
a failing triple of admissible marks of its shape, the output of `fsG` is a field `K`, the images
of all elements of `𝕂` under an embedding `ε`, and the values on the unit vectors of compatible
field-value systems (`W21PGL.PSysG`) of the source and of the target. -/
theorem fsG_spec {C : ℕ} (hC : lcC1 ≤ C) {i : ℕ} (hi : i < 3) {R : TRoot} {f : CallSt}
    (hf : G7Hyp R C f) (hpi : pairB C (tCall C f).1 i = true)
    (hGL : pairB C (tCall C f).1 (othJ i) ≠ pairB C (tCall C f).1 (othL i))
    (htx : tupPG C (tCall C f).1 i (oG C (tCall C f).1 i) (tCall C f).1.x = false)
    (hty : tupPG C (tCall C f).1 i (oG C (tCall C f).1 i) (tCall C f).1.y = false)
    [hp : Fact (tCall C f).1.field.p.Prime]
    {ρ : (k : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d k))
      (Fin ((tCall C f).1.d k)) (ZMod (tCall C f).1.field.p)}
    (hρ : (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ) :
    ∃ (K : Subalgebra (ZMod (tCall C f).1.field.p)
        (Matrix (Fin (fsG C i (tCall C f)).1) (Fin (fsG C i (tCall C f)).1)
          (ZMod (tCall C f).1.field.p)))
      (_ : IsField K) (ε : commSub (Dh C (tCall C f) ρ) (ρ (othJ i)) →+* K),
      (∀ c, ∃ e ∈ (fsG C i (tCall C f)).2.1,
        decMat (decFp (tCall C f).1.field.p) (fsG C i (tCall C f)).1 (fsG C i (tCall C f)).1 e =
          ((ε c : K) : Matrix (Fin (fsG C i (tCall C f)).1) (Fin (fsG C i (tCall C f)).1)
            (ZMod (tCall C f).1.field.p))) ∧
      (∀ e ∈ (fsG C i (tCall C f)).2.1, ∃ c,
        decMat (decFp (tCall C f).1.field.p) (fsG C i (tCall C f)).1 (fsG C i (tCall C f)).1 e =
          ((ε c : K) : Matrix (Fin (fsG C i (tCall C f)).1) (Fin (fsG C i (tCall C f)).1)
            (ZMod (tCall C f).1.field.p))) ∧
      PSysG (oG C (tCall C f).1 i) (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) (needT C (tCall C f).1 i)
        (slcN (tCall C f).1.d i
          (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.x)) K ε
        (GroupIso.W16T3b.lamM (tCall C f).1.field.p (fsG C i (tCall C f)).1 ((tCall C f).1.d i)
          (fsG C i (tCall C f)).2.2.1) ∧
      PSysG (oG C (tCall C f).1 i) (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) (needT C (tCall C f).1 i)
        (slcN (tCall C f).1.d i
          (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.y)) K ε
        (GroupIso.W16T3b.lamM (tCall C f).1.field.p (fsG C i (tCall C f)).1 ((tCall C f).1.d i)
          (fsG C i (tCall C f)).2.2.2) := by
  obtain ⟨a', hda, ha68, -⟩ := GroupIso.W19NatSmall.dj_big hC hf hρ (GroupIso.W16Jz.othJ_lt' i)
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hfK := GroupIso.W17Bal.fK_eq hg hC hρ hirr (i := i)
  set g := tCall C f with hgdef
  have hD := GroupIso.W17Bal.irrOn_g hC hf hρ
  have hS := GroupIso.W17Bal.setting_g hg hC hρ hirr hD hpi
  obtain ⟨hmk0, hUv⟩ := gl_marks_of hg hC hρ hirr hD hi hpi hGL
  set o := oG C g.1 i with hodef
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
  have hu6 : ∀ v, AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (nZ C g i) v → 6 * finrank (ZMod g.1.field.p)
        (UvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) v) < needT C g.1 i := by
    intro v hv
    have h1 : finrank (ZMod g.1.field.p) (UvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) v) ≤
      2 * fk := hUv v hv
    have h13 : 13 ≤ a' - a' / 32 := by omega
    have h2 : fk * 13 ≤ fk * (a' - a' / 32) := Nat.mul_le_mul_left _ h13
    rw [hneed]
    omega
  have hmk : ∀ ξ : Fin (g.1.d i) → ZMod g.1.field.p, ∃ η, AdmG o (Dh C g ρ) (ρ (othJ i))
      (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i) (ξ, η) := by
    intro ξ
    by_cases h0 : ξ = 0
    · subst h0
      exact ⟨0, admG_zero hS⟩
    · exact hmk0 ξ h0
  -- the chosen marks
  have hbj := GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i)
  have hmarks : ∀ t : Fin (g.1.d i), AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
      (jSl C g i (othJ i)) (nZ C g i) (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i))
        (markG C g.1 i t)) ∧
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (markG C g.1 i t)).1 = Pi.single t 1 := by
    intro t
    have he1 : decVec (decFp g.1.field.p) (g.1.d i) (unitV (g.1.d i) t) = Pi.single t 1 :=
      GroupIso.Deg2.Alg2.FpA.decVec_unitV (g.1.d i) t t.2
    refine ⟨?_, by rw [markG, fst_dmG_mkG, he1]⟩
    have ht0 : (Pi.single t 1 : Fin (g.1.d i) → ZMod g.1.field.p) ≠ 0 := by
      intro h; have := congrFun h t; simp at this
    obtain ⟨⟨u0, ψ0⟩, hη⟩ := hmk0 _ ht0
    have hsh := hη.sh
    -- the datum of the mark
    obtain ⟨z, hz, hzd⟩ : ∃ z ∈ allVecs g.1.field.p (g.1.d (othJ i)) g.1.budget,
        dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (mkG o (unitV (g.1.d i) t) z) =
          (Pi.single t 1, u0, ψ0) := by
      cases ho : o
      · rw [ho] at hsh
        simp only [ShO, Bool.false_eq_true, ite_false] at hsh
        obtain ⟨z, hz, e2⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hbj u0
        refine ⟨z, hz, ?_⟩
        show (decVec (decFp g.1.field.p) (g.1.d i) (unitV (g.1.d i) t),
          decVec (decFp g.1.field.p) (g.1.d (othJ i)) z,
          decVec (decFp g.1.field.p) (g.1.d (othJ i)) []) = _
        rw [he1, e2, GroupIso.W18Paired.decVec_nil, ← hsh]
      · rw [ho] at hsh
        simp only [ShO, ite_true] at hsh
        obtain ⟨z, hz, e2⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hbj ψ0
        refine ⟨z, hz, ?_⟩
        show (decVec (decFp g.1.field.p) (g.1.d i) (unitV (g.1.d i) t),
          decVec (decFp g.1.field.p) (g.1.d (othJ i)) [],
          decVec (decFp g.1.field.p) (g.1.d (othJ i)) z) = _
        rw [he1, e2, GroupIso.W18Paired.decVec_nil, ← hsh]
    have hadm : admG C g.1 i (mkG o (unitV (g.1.d i) t) z) = true := by
      rw [admG_iff hg hi hC hρ hirr hS _ (shO_mkG o _ _), hzd]
      exact hη
    have hmem : z ∈ (allVecs g.1.field.p (g.1.d (othJ i)) g.1.budget).filter
        (fun z => admG C g.1 i (mkG (oG C g.1 i) (unitV (g.1.d i) t) z)) :=
      List.mem_filter.2 ⟨hz, hadm⟩
    obtain ⟨a0, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
    have hhead : zL C g.1 i t = a0 := by rw [zL, hl]; rfl
    have ha0 : a0 ∈ (allVecs g.1.field.p (g.1.d (othJ i)) g.1.budget).filter
        (fun z => admG C g.1 i (mkG (oG C g.1 i) (unitV (g.1.d i) t) z)) := by
      rw [hl]; exact List.mem_cons_self
    have hadm0 := (List.mem_filter.1 ha0).2
    rw [← hhead] at hadm0
    exact (admG_iff hg hi hC hρ hirr hS _ (shO_mkG o _ _)).1 hadm0
  -- the listed operators
  have hd : ∀ (T : FVec) (t : ℕ) (ht : t < g.1.d i),
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
        (((List.range (g.1.d i)).map fun t => dOpG C g.1 i T (markG C g.1 i t)).getD t []) =
      dv (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D T))
        (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (markG C g.1 i t)) := by
    intro T t ht
    rw [GroupIso.FqLA.getD_map_range _ _ _ ht, dOpG, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
      GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
      decMat_prjG hg hi hC hρ hirr hS _ (hmarks ⟨t, ht⟩).1]
    have e : opT (nZ C g i) (con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D T))
        (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (markG C g.1 i t)).1) =
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
          (GroupIso.W17Bal.opBL C g.1 i T (markG C g.1 i t).1) :=
      opT_eq hS (GroupIso.W17Bal.opBL_mul hg hi hS T _)
    rw [dv, e]
  -- the scalar field
  have hH0 := GroupIso.W19FSys.g7_FdHyp hg hC hρ hirr hS
  have hH : GroupIso.W19FSys.FdHyp (pInG C i g) (commSub (Dh C g ρ) (ρ (othJ i))) :=
    ⟨hH0.field, hH0.E, hH0.wf, hH0.pos, hH0.budget, hH0.two, hH0.le⟩
  obtain ⟨K, hK, ε, hεb, hsx, hsy⟩ := fsGen_pspec (P := pInG C i g) hH hS hmk hu6
    (μx := fun t => dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (markG C g.1 i t))
    (μy := fun t => dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (markG C g.1 i t)) hmarks hmarks
    (hd g.1.x) (hd g.1.y)
  have hb' : g.1.field.p ^ (pInG C i g).bF.length ≤ g.1.budget := by
    show g.1.field.p ^ ((kBas C g.1 i).map _).length ≤ g.1.budget
    rw [List.length_map]
    exact le_trans (Nat.pow_le_pow_right hp.out.pos
      (GroupIso.W17Bal.length_kBas_le hg hC hρ hirr hS))
      (GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i))
  have hes := GroupIso.W19FSys.esL_spec ε hH.E hb' hεb
  have hlen : (pInG C i g).bF.length = (kBas C g.1 i).length := List.length_map _
  rw [hlen] at hes
  -- no failing triple
  have hpass : ∀ T : FVec, tupPG C g.1 i o T = false → ∀ V, AdmVG o (Dh C g ρ)
      (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i) V →
      GroupIso.W17Bal.QPass (needT C g.1 i) (tAlgG (Dh C g ρ) (ρ (othJ i))
        (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D T)) V) := by
    intro T hT V hV
    by_contra hn
    have := (tupPG_iff hg hi hC hρ hirr hS T).2 ⟨V, fun h => hn (h hV)⟩
    rw [hT] at this
    exact Bool.false_ne_true this
  exact ⟨K, hK, ε, hes.1, hes.2, hsx (hpass _ htx), hsy (hpass _ hty)⟩

end GroupIso.W21PGL
