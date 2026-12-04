import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Facts
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Poly
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Valid

/-!
# The controlled degree-2 presentation of the comparisons inside `J(Z)`

`jz_presentation_main`: the statement of `W15Alt.jz_presentation` (`tensor:affine-normalization`, statement of `tensor:affine-normalization`, construction `tensor:pairing-map-its-parameters`; used at `tensor:affine-direct-exits`, `tensor:affine-parameter-separation`), with `W15Alt.jzC` unfolded, proved with `r = 2`, `κ = 3`, `β = 2`,
`C₁ = W9Deep.lcC1`, `C₂ = 6` and the presentation `jzPres C`:

* validity (`jz_validOver`, `jz_catalogue`), from the facts `JzFacts` on the invariant pairings
  (`TTI2/Deep/W16Jz/Facts.lean`), which use that the three arguments are irreducible under the
  selected classical product `D` (`W13Cover.arg_D`: the hypotheses `G2Exit`, `PrimArg`, `¬G5Paper`
  and `Initialized` of `W12G7.G7Hyp`);
* the complete transporter (`mem_trans_jz` with `W15Alt.mem_tr_iff`);
* polynomial time (`jzPres_polyTime`, `TTI2/Deep/W16Jz/Poly.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt pOf grp tr)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (tCall lcC1)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12G7 (withPts G7Hyp)
open GroupIso.W12Cubic (Dh)

/-- A complete answer read with the permutation degree of the instance. -/
theorem transOutSpec_m {g : CallSt} {m : ℕ} (hm : g.1.m = m) {out : TransOut}
    (h : TransOutSpec (grp g g.1.m) (tr g g.1.m) out) : TransOutSpec (grp g m) (tr g m) out := by
  subst hm; exact h

/-- **The pulled-back comparison is a valid presentation with the transporter of the
comparison** on the comparisons inside `J(Z)` at the calls of Step G7. -/
theorem jz_correct {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    {t : List FVec} {a b : FVec}
    (hg : TInv R (withPts (tCall C f) (tCall C f).1.N t a b))
    (hc : ∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ ch,
      (withPts (tCall C f) (tCall C f).1.N t a b).1.CocycleOK (decFp (pOf f)) ρ ch →
        ∀ h, ch h ∈ jSpan C f)
    (ha : decVec (decFp (pOf f)) f.1.D a ∈ jSpan C f)
    (hb : decVec (decFp (pOf f)) f.1.D b ∈ jSpan C f) :
    (∀ C' ≥ 6, (jzPres C (withPts (tCall C f) (tCall C f).1.N t a b)).Valid 2 3 2 C') ∧
      ∀ out, (jzPres C (withPts (tCall C f) (tCall C f).1.N t a b)).base.SpecFp out →
        GroupIso.TransOutSpec (grp (withPts (tCall C f) (tCall C f).1.N t a b) R.m)
          (tr (withPts (tCall C f) (tCall C f).1.N t a b) R.m) out := by
  set g := withPts (tCall C f) (tCall C f).1.N t a b with hgdef
  have : Fact g.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hI : g.1.ValidFp 3 := hg.ok.1
  have hv : g.1.ValidOver (decFp g.1.field.p) 3 := hg.ok.1.2.2
  have hs : g.1.shape = rootShape := hg.shape
  have hP : g.1.P = [] := hg.P_nil
  have h3 : 3 ≤ g.1.dims.length := GroupIso.W10Deep.dims3 hg
  obtain ⟨ρ, hρ⟩ := hv.rep
  -- the arguments, irreducible under `H` and under the selected classical product
  have hirr : ∀ k < 3, IrredArg g k := fun k hk => hf.irr k hk
  have hD : ∀ k < 3, IrrOn (Dh C g ρ) (ρ k) := by
    intro k hk
    have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 k = some (sg, w) → w.length < 2 := by
      intro sg w hloc
      by_contra h2
      obtain ⟨-, -, -, hcls, hbig⟩ := hf.exit2 k hk
      exact hf.paper k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
    obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hg hk (hirr k hk) (hf.prim k hk) hC hf.init
      (hf.exit2 k hk) hmult hρ
    exact irrOn_of hD
  have hB : BInv ρ C := bInv_of hg hC hρ hirr
  have hF : JzFacts C g.1 ρ :=
    ⟨hB, fun t _ => eB_le hg hC hρ hirr hD t, fun t _ => card_rhoB hg hC hρ hirr hD hB t⟩
  have hc' : ∀ ch, g.1.CocycleOK (decFp g.1.field.p) ρ ch → ∀ h, ch h ∈ jSp C g.1 :=
    fun ch hch h => hc ρ hρ ch hch h
  refine ⟨fun C' hC' => ⟨⟨hI.1, hI.2.1, jz_validOver hI hs hP h3 hρ hF hc'⟩, ?_,
    fun ρ' hρ' => jz_catalogue hρ hF hv.reps_len h3 hC' ρ' hρ'⟩, fun out hout => ?_⟩
  · have : ∀ c ∈ sShape, (c.filter fun f => f.idx < 3).length ≤ 2 := by decide
    exact this
  · obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    have hcm : ∀ h, ch h ∈ jSp C g.1 := hc' ch hch
    have hT := hout (rhoJz hB) (repOK_rhoJz hB hρ hv.reps_len h3) (jzCoc hs hcm)
      (cocycleOK_jzCoc (hs := hs) (hP := hP) (hB := hB) (hch := hch) (hc := hcm))
    have hset : (jzInst C g.1).Trans (decFp (jzInst C g.1).field.p) (rhoJz hB) (jzCoc hs hcm) =
        tr g g.1.m := by
      ext σ
      exact (mem_trans_jz hs hB hcm ha hb σ).trans (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).symm
    change TransOutSpec (jzInst C g.1).H ((jzInst C g.1).Trans (decFp (jzInst C g.1).field.p)
      (rhoJz hB) (jzCoc hs hcm)) out at hT
    rw [hset] at hT
    exact transOutSpec_m hg.ok.2 hT

/-- **The comparisons inside the pairing submodule have a controlled degree-`2` presentation**
(the statement of `W15Alt.jz_presentation`, with `W15Alt.jzC` unfolded; `tensor:affine-normalization`, statement of `tensor:affine-normalization`, construction `tensor:pairing-map-its-parameters`, used at `tensor:affine-direct-exits`, `tensor:affine-parameter-separation`), with `r = 2`, `κ = 3`, `β = 2`, `C₁ = W9Deep.lcC1`, `C₂ = 6` and the presentation
`jzPres C`. -/
theorem jz_presentation_main : ∃ r κ β C₁ : ℕ, ∀ C ≥ C₁, ∃ (C₂ : ℕ)
    (pres : CallSt → GroupIso.Deg2.EvalQTMTInst),
    ComputableInPolyTime pres encCallSt GroupIso.Deg2.EvalQTMTInst.enc ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f → ∀ (t : List FVec) (a b : FVec),
      TInv R (withPts (tCall C f) (tCall C f).1.N t a b) →
      (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ ch,
        (withPts (tCall C f) (tCall C f).1.N t a b).1.CocycleOK (decFp (pOf f)) ρ ch →
          ∀ h, ch h ∈ jSpan C f) →
      decVec (decFp (pOf f)) f.1.D a ∈ jSpan C f →
      decVec (decFp (pOf f)) f.1.D b ∈ jSpan C f →
      (∀ C' ≥ C₂, (pres (withPts (tCall C f) (tCall C f).1.N t a b)).Valid r κ β C') ∧
      ∀ out, (pres (withPts (tCall C f) (tCall C f).1.N t a b)).base.SpecFp out →
        GroupIso.TransOutSpec (grp (withPts (tCall C f) (tCall C f).1.N t a b) R.m)
          (tr (withPts (tCall C f) (tCall C f).1.N t a b) R.m) out :=
  ⟨2, 3, 2, lcC1, fun C hC => ⟨6, jzPres C, jzPres_polyTime hC,
    fun _ _ hf _ _ _ hg hc ha hb => jz_correct hC hf hg hc ha hb⟩⟩

end GroupIso.W16Jz
