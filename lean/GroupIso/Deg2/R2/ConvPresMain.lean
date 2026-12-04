import GroupIso.Deg2.R2.ConvMoved
import GroupIso.Deg2.R2.ConvPresAt

/-!
# The conversion: the selection and the auxiliary presentations, assembled

`rewrite:step-evaluate` (step R2(d) of `rewrite:common-algorithm`) and `rewrite:conversion` (Appendix
`rewrite:conversion`). The statement `conv_present` moved here, unchanged, from
`Deg2/R2/ConvPres.lean` (which keeps its specification `PresSpec`), so that it can import the
files of its proof. It is proved from

* the test `movedB` (`Deg2/R2/ConvMoved.lean`, proved): an active factor is moved by the selected
  classical product `D` exactly when a listed lift of `D` moves a unit vector of its block;
* `conv_presentations` (`Deg2/R2/ConvPresAt.lean`, proved from the proved steps
  `conv_layers` and `conv_altPres`): the presentations
  of the factors not moved by `D`.

`presOf presAt x` keeps the presentation `presAt (x, i)` for the active factors `i` that pass the
test, and `none` for the other modules.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix
  ComputableInPolyTime

/-- The presentations of the selected factors, computed with the test `movedB`. -/
def presOf (presAt : ConvIn × ℕ → AuxPres) (x : ConvIn) : List (Option AuxPres) :=
  (List.range (nmod x.1)).map fun i =>
    if (kindOf x.1 i == 0 && !movedB x i) then some (presAt (x, i)) else none

theorem presOf_polyTime {presAt : ConvIn × ℕ → AuxPres}
    (h : ComputableInPolyTime presAt (encPair encConvIn encUnary) encAuxPres) :
    ComputableInPolyTime (presOf presAt) encConvIn (encList (encOption encAuxPres)) := by
  have hn : ComputableInPolyTime (fun x : ConvIn => List.range (nmod x.1)) encConvIn
      (encList encUnary) := by
    have h := tupleC_polyTime.comp (fst encCallSt (encPair encFlagOut (encPair encLargeCompOut
      encAltDomOut)))
    have e : (fun x : ConvIn => List.range (nmod x.1)) =
        fun x => List.range (QTMTInst.equivTuple x.1.1).2.2.2.1.length := rfl
    rw [e]
    polytime
  have hk : ComputableInPolyTime (fun q : ConvIn × ℕ => kindOf q.1.1 q.2 == 0)
      (encPair encConvIn encUnary) encBool := by unfold kindOf; polytime
  have hm := movedB_polyTime
  have hc : ComputableInPolyTime (fun q : ConvIn × ℕ => kindOf q.1.1 q.2 == 0 && !movedB q.1 q.2)
      (encPair encConvIn encUnary) encBool := by polytime
  unfold presOf
  refine mapWithInput (f := fun (x : ConvIn) (i : ℕ) =>
    if (kindOf x.1 i == 0 && !movedB x i) then some (presAt (x, i)) else none) hn ?_
  polytime

open Classical in
theorem selPres_getD {f : CallSt}
    {D : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)))} {presAt : ℕ → AuxPres}
    {i : ℕ} (hi : i < nmod f) :
    (selPres f D presAt).getD i none =
      if kindOf f i = 0 ∧ ¬ MovedBy D (jBlock f i) then some (presAt i) else none := by
  classical
  unfold selPres
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem selPres_getD_ge {f : CallSt}
    {D : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)))} {presAt : ℕ → AuxPres}
    {i : ℕ} (hi : nmod f ≤ i) : (selPres f D presAt).getD i none = none := by
  unfold selPres
  rw [List.getD_eq_default _ _ (by simpa using hi)]

/-- **`presOf` computes the presentations of the selected factors.** -/
theorem presOf_eq {presAt : ConvIn × ℕ → AuxPres} {R : RootPar} {f : CallSt} (hf : Pre f R)
    (hB : R.Bounds) (hirr : IrredActive f R) {o : FlagOut} {comp : LargeCompOut}
    {alt : AltDomOut} {c₀ Cstar : ℕ} (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp) :
    presOf presAt (f, o, comp, alt) = selPres f (liftGroup (jointInst f).H comp.2.2.1)
      fun i => presAt ((f, o, comp, alt), i) := by
  classical
  refine List.ext_getElem (by simp [presOf, selPres]) fun i h1 h2 => ?_
  have hi : i < nmod f := by simpa [presOf] using h1
  rw [← List.getD_eq_getElem _ none h1, ← List.getD_eq_getElem _ none h2, selPres_getD hi]
  unfold presOf
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  have hcond : (kindOf f i == 0 && !movedB (f, o, comp, alt) i) = true ↔
      (kindOf f i = 0 ∧ ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i)) := by
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨hk, hm⟩
      refine ⟨hk, fun h => ?_⟩
      rw [(movedB_iff (alt := alt) hf hB hirr hcomp hi hk).2 h] at hm
      exact Bool.noConfusion hm
    · rintro ⟨hk, hm⟩
      exact ⟨hk, Bool.eq_false_iff.2 fun h => hm ((movedB_iff (alt := alt) hf hB hirr hcomp hi hk).1 h)⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hcond.1 h1) h2
  · exact absurd (hcond.2 h2) h1
  · rfl

/-- **The auxiliary presentations of the converted factors** (algorithmic step R2(d) of
`rewrite:common-algorithm`, `rewrite:step-evaluate`, and Appendix `rewrite:conversion`, with `transport:hereditary`, `transport:structural-guarantees-recursive-data`, proof of `transport:hereditary`). Input: a call
`f` with irreducible active factors and the outputs `o`, `comp`, `alt` of `thm:group-1`,
`thm:large-component` and `thm:alternating-dominant-actions` (constants `c₀`, `C_*`) on its joint
matrix image `H_J = (jointInst f).H`; `D = ⟨comp.2.2.1⟩ O_p(H_J)` is the selected classical
product. Output: presentations exactly for the active factors not moved by `D`, satisfying
`PresSpec`.

Proved (moved here unchanged from `Deg2/R2/ConvPres.lean`) from the test `movedB`
(`Deg2/R2/ConvMoved.lean`: `O_p(H_J)` acts trivially on the irreducible block of an active
factor, so `D` moves it exactly when a listed lift does) and `conv_presentations`
(`Deg2/R2/ConvPresAt.lean`: the presentations themselves). -/
theorem conv_present (c₀ : ℕ) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ c₁ : ℕ,
    ∃ pres : ConvIn → List (Option AuxPres),
      ComputableInPolyTime pres encConvIn (encList (encOption encAuxPres)) ∧
      ∀ R : RootPar, R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → ∀ (o : FlagOut) (comp : LargeCompOut) (alt : AltDomOut),
          FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
          LargeCompSpec (jointInst f).H o c₀ Cstar comp →
          AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt →
          PresSpec R c₁ f (liftGroup (jointInst f).H comp.2.2.1) (pres (f, o, comp, alt)) := by
  classical
  obtain ⟨C₁, hC⟩ := conv_presentations c₀
  refine ⟨C₁, fun Cstar hCs => ?_⟩
  obtain ⟨c₁, presAt, hPT, hspec⟩ := hC Cstar hCs
  refine ⟨c₁, presOf presAt, presOf_polyTime hPT,
    fun R hRC hB f hf hirr o comp alt ho hcomp halt => ?_⟩
  obtain ⟨hok, hjoint⟩ := hspec R hRC hB f hf hirr o comp alt ho hcomp halt
  rw [presOf_eq hf hB hirr hcomp]
  refine ⟨fun i hi => ?_, fun i pr hpr => ?_, fun i pr hpr => ?_, hjoint⟩
  · rw [selPres_getD hi]
    split_ifs with h
    · simp [h]
    · simp [h]
  · by_contra hge
    rw [selPres_getD_ge (by omega)] at hpr
    exact absurd hpr (by simp)
  · have hi : i < nmod f := by
      by_contra hge
      rw [selPres_getD_ge (by omega)] at hpr
      exact absurd hpr (by simp)
    rw [selPres_getD hi] at hpr
    split_ifs at hpr with h
    obtain rfl := Option.some.inj hpr
    exact hok i hi h.1 h.2

end GroupIso.Deg2.W3Convert
