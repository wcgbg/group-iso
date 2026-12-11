import GroupIso.Deg2.R2.Selected
import GroupIso.Deg2.R2.ConvMain
import GroupIso.MatrixGroup.LC.Main
import GroupIso.MatrixGroup.AltDom.Main

/-!
# Step R2 of the recursive transporter, assembled

`rewrite:step-evaluate` (step R2 of `rewrite:common-algorithm`). On a call `f` with irreducible active
factors:

1. R2(a): the joint matrix image `H_J = jointInst f` on `⊕_a U_a ⊕ F_p^{d-v}`
   (`Deg2/R2/Joint.lean`, proved);
2. R2(b): `thm:group-1` on `H_J` (`GroupIso.MatrixGroup.thm_group_1`): a composition flag with
   systems of imprimitivity;
3. R2(c): `thm:large-component` (`GroupIso.MatrixGroup.thm_large_component`): local components,
   the central product `C`, the selected product `D` and natural coordinates with links;
   `thm:alternating-dominant-actions` (`GroupIso.MatrixGroup.thm_alternating_dominant_actions`):
   the alternating-dominant actions and auxiliary presentations;
4. R2(d)–(e): the conversion (`convert`, `Deg2/R2/ConvMain.lean`).

The result is `Prepared` by `prepared_of_kept` (`Deg2/R2/Selected.lean`, from the sub-step
`selected_classical` and the proved `classical_nonalternating` and `classicalFactor_exists`).
The §5 algorithms are run with constants `c₀ ≥` both of their thresholds and `C_*` the root
constant, on the matrix group of dimension `d = origDim f`, so their threshold is
`T_cl = p^{C_* d}` with the original `d`.

* `prepOf`: the assembled step; `prepOf_polyTime` (proved).
* `step_prepare'` (proved from the sub-steps): the statement of `GroupIso.Deg2.Alg.step_prepare`.
-/

namespace GroupIso.Deg2.R2

open GroupIso.Deg2.Alg GroupIso.MatrixGroup Turing.MultiTapeTM ComputableInPolyTime

/-- The instance of `thm:large-component` on the joint image. -/
def lcInst (fl : MatGrpInst → FlagOut) (f : CallSt) : LargeCompInst :=
  ⟨jointInst f, fl (jointInst f)⟩

/-- The instance of `thm:alternating-dominant-actions` on the joint image. -/
def adInst (fl : MatGrpInst → FlagOut) (lc : LargeCompInst → LargeCompOut) (f : CallSt) :
    AltDomInst :=
  ⟨lcInst fl f, lc (lcInst fl f)⟩

/-- **Step R2**: the conversion applied to the call and the outputs of the three §5 algorithms on
its joint matrix image. -/
def prepOf (fl : MatGrpInst → FlagOut) (lc : LargeCompInst → LargeCompOut)
    (ad : AltDomInst → AltDomOut) (conv : ConvIn → CallSt) (f : CallSt) : CallSt :=
  conv (f, fl (jointInst f), lc (lcInst fl f), ad (adInst fl lc f))

/-! ### Polynomial time -/

theorem lcOfTuple_polyTime : ComputableInPolyTime LargeCompInst.equivTuple.symm
    (encPair MatGrpInst.enc encFlagOut) LargeCompInst.enc :=
  of_eq fun t => by simp only [LargeCompInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem adOfTuple_polyTime : ComputableInPolyTime AltDomInst.equivTuple.symm
    (encPair LargeCompInst.enc encLargeCompOut) AltDomInst.enc :=
  of_eq fun t => by simp only [AltDomInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem lcInst_polyTime {fl : MatGrpInst → FlagOut}
    (hfl : ComputableInPolyTime fl MatGrpInst.enc encFlagOut) :
    ComputableInPolyTime (lcInst fl) encCallSt LargeCompInst.enc :=
  lcOfTuple_polyTime.comp (g := fun f => (jointInst f, fl (jointInst f)))
    (jointInst_polyTime.prod (hfl.comp jointInst_polyTime))

theorem adInst_polyTime {fl : MatGrpInst → FlagOut} {lc : LargeCompInst → LargeCompOut}
    (hfl : ComputableInPolyTime fl MatGrpInst.enc encFlagOut)
    (hlc : ComputableInPolyTime lc LargeCompInst.enc encLargeCompOut) :
    ComputableInPolyTime (adInst fl lc) encCallSt AltDomInst.enc :=
  adOfTuple_polyTime.comp (g := fun f => (lcInst fl f, lc (lcInst fl f)))
    ((lcInst_polyTime hfl).prod (hlc.comp (lcInst_polyTime hfl)))

/-- **Polynomial time of step R2.** -/
theorem prepOf_polyTime {fl : MatGrpInst → FlagOut} {lc : LargeCompInst → LargeCompOut}
    {ad : AltDomInst → AltDomOut} {conv : ConvIn → CallSt}
    (hfl : ComputableInPolyTime fl MatGrpInst.enc encFlagOut)
    (hlc : ComputableInPolyTime lc LargeCompInst.enc encLargeCompOut)
    (had : ComputableInPolyTime ad AltDomInst.enc encAltDomOut)
    (hconv : ComputableInPolyTime conv encConvIn encCallSt) :
    ComputableInPolyTime (prepOf fl lc ad conv) encCallSt encCallSt :=
  hconv.comp (g := fun f => (f, fl (jointInst f), lc (lcInst fl f), ad (adInst fl lc f)))
    (id'.prod ((hfl.comp jointInst_polyTime).prod ((hlc.comp (lcInst_polyTime hfl)).prod
      (had.comp (adInst_polyTime hfl hlc)))))

/-! ### The assembled step -/

/-- **Step R2 of `rewrite:common-algorithm`**, reduced to the §5 algorithms (`thm_group_1`,
proved; `thm_large_component`; `thm_alternating_dominant_actions`) and the sub-steps `convert`
and `selected_classical` (through `prepared_of_kept`): the statement of
`GroupIso.Deg2.Alg.step_prepare`. -/
theorem step_prepare' (r : ℕ) (hr : 2 ≤ r) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ a cst c₁ : ℕ,
    ∃ prep : CallSt → CallSt, ComputableInPolyTime prep encCallSt encCallSt ∧
      ∀ R : RootPar, R.r = r → R.Cstar = Cstar → a + 1 ≤ R.kap → c₁ ≤ R.cstab → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → 1 ≤ mOf f → PrepOK R a cst f (prep f) := by
  obtain ⟨fl, hflPT, hfl⟩ := thm_group_1
  obtain ⟨cL, hL⟩ := thm_large_component
  obtain ⟨cA, hA⟩ := thm_alternating_dominant_actions
  obtain ⟨CL, hL'⟩ := hL (max cL cA) (le_max_left _ _)
  obtain ⟨CA, hA'⟩ := hA (max cL cA) (le_max_right _ _)
  obtain ⟨CC, hconv⟩ := convert r hr (max cL cA)
  obtain ⟨CP, hprep⟩ := prepared_of_kept (max cL cA)
  refine ⟨max (max CL CA) (max CC CP), fun Cstar hC => ?_⟩
  obtain ⟨lc, hlcPT, hlc⟩ := hL' Cstar (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hC))
  obtain ⟨ad, hadPT, had⟩ :=
    hA' Cstar (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hC))
  obtain ⟨a, c₁, conv, hconvPT, hconvOK⟩ :=
    hconv Cstar (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC))
  obtain ⟨cst, hP⟩ := hprep Cstar (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
  refine ⟨a, cst, c₁, prepOf fl lc ad conv, prepOf_polyTime hflPT hlcPT hadPT hconvPT,
    fun R hRr hRC ha hc hB f hf hirr _ => ?_⟩
  have hJ := (jointInst_valid hf hB (by omega)).1
  have ho : FlagOut.Spec (jointInst f).p (jointInst f).d (fl (jointInst f)) (jointInst f).H :=
    hfl (jointInst f) hJ
  have hLv : (lcInst fl f).Valid := ⟨hJ, ho⟩
  have hcomp : LargeCompSpec (jointInst f).H (fl (jointInst f)) (max cL cA) Cstar
      (lc (lcInst fl f)) := hlc (lcInst fl f) hLv
  have hAv : (adInst fl lc f).Valid (max cL cA) Cstar := ⟨hLv, hcomp⟩
  have halt : AltDomSpec (jointInst f).H (fl (jointInst f)) (max cL cA) Cstar (lc (lcInst fl f))
      (jointInst f).gens (ad (adInst fl lc f)) := had (adInst fl lc f) hAv
  have hc := hconvOK R hRr hRC ha hc hB f hf hirr _ _ _ ho hcomp halt
  exact ⟨hc.pre, hc.grp_eq, hc.tr_eq, hc.m_eq, hc.v_le, hc.b_le,
    hP R hRC hB f _ hf hirr hc.pre _ _ ho hcomp hc.kept⟩

end GroupIso.Deg2.R2
