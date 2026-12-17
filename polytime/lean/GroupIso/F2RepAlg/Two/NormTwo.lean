import GroupIso.F2RepAlg.Two.Lift
import GroupIso.F2RepAlg.Two.Flag

/-!
# The norm equation in a `*`-stable subalgebra in characteristic two

`thm:matrix-tuple-now`, `linear:represented-algebra-outputs` ("The represented-algebra outputs", characteristic `2`): for an
instance whose listed basis spans an arbitrary unital subalgebra `F ≤ M(n, q) × M(n, q)`,
`q = 2^f`, stable under the exchange-transpose involution, with a unary budget `≥ q^n`, the
algorithm of `W6MTC.norm_coset` (the semisimple step `lem:semisimple-quotient`, then one point
affine transporter per radical layer, and a second run with `h = 1`) computes a solution
`x₀ ∈ F^×` of `x^* x = h` (or reports that there is none) and generators of `U(F)`
(`norm_coset_twoG`). The algorithm and its running time are those of `W6MTC.norm_coset`, with
the algorithms of `lem_semisimple_quotient` and `layer_step` written out
(`Leaves.lem_semisimple_quotient_of_step`, `W6MTC.layer_step`); the correctness is
`ssqStep_spec_gG`, `flagAlg_specG`, `layerAlg_specG` and `normAlg_specG`.
-/

namespace GroupIso.F2RepAlg

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.W7MTC ComputableInPolyTime

/-- **Validity over `F_q`, `q = 2^f`, relative to `F`**: a valid presentation of `F_q` with
`p = 2`, the data of `GValid` (a basis of the `*`-stable subalgebra `F`, `h ∈ F^×` with
`h^* = h`), and `q^n ≤ budget`. -/
def GValidTwo (x : NormInst) (F : Subalgebra x.field.K (E x.n x.field.K)) : Prop :=
  x.field.Valid ∧ x.field.p = 2 ∧ GValid x.toSSQ F ∧ x.field.p ^ (x.field.deg * x.n) ≤ x.budget

theorem oneInst_polyTime : ComputableInPolyTime oneInst NormInst.enc NormInst.enc := by
  have hs : ComputableInPolyTime NormInst.equivTuple.symm NormInst.encTuple NormInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [NormInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hT := NormInst.equivTuple_polyTime
  have hp : ComputableInPolyTime (fun t : NormInst.Tuple => t.1.1) NormInst.encTuple encUnary :=
    (fst _ _).fst'
  have hpoly : ComputableInPolyTime (fun t : NormInst.Tuple => t.1.2) NormInst.encTuple
      (encList encUnary) := (fst _ _).snd'
  have hn : ComputableInPolyTime (fun t : NormInst.Tuple => t.2.1) NormInst.encTuple encUnary :=
    (snd _ _).fst'
  have hid := idMat_polyTime' (p := fun t : NormInst.Tuple => t.1.1) (poly := fun t => t.1.2)
    hp hpoly hn
  have htup : ComputableInPolyTime (fun t : NormInst.Tuple =>
      ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, (idMat ⟨t.1.1, t.1.2⟩ t.2.1, idMat ⟨t.1.1, t.1.2⟩ t.2.1),
        t.2.2.2.2.2) : NormInst.Tuple)) NormInst.encTuple NormInst.encTuple :=
    (fst _ _).prod ((snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod ((snd _ _).snd'.snd'.fst'.prod
      ((hid.prod hid).prod (snd _ _).snd'.snd'.snd'.snd'))))
  have e : oneInst = fun x => NormInst.equivTuple.symm ((fun t : NormInst.Tuple =>
      ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, (idMat ⟨t.1.1, t.1.2⟩ t.2.1, idMat ⟨t.1.1, t.1.2⟩ t.2.1),
        t.2.2.2.2.2) : NormInst.Tuple)) (NormInst.equivTuple x)) := rfl
  rw [e]
  exact hs.comp (htup.comp hT)

/-- **The norm equation in a `*`-stable subalgebra in characteristic two** (`thm:matrix-tuple-now`, `linear:represented-algebra-outputs`): one algorithm, polynomial in the input length and the budget `≥ q^n`, that for every
instance and every `*`-stable unital subalgebra `F ≤ M(n, q) × M(n, q)` spanned by the listed
basis (`GValidTwo x F`) returns a solution `x₀ ∈ F^×` of `x^* x = h`, or `none` when there is
none, and generators of `U(F)` (`GSpecN x F`). From `starq_semisimple` (proved),
`GroupIso.Cited.ron90_quotient`, `prop_affine_transporter_flag` (proved) and
`GroupIso.Cited.sims71_succinctGens`, as in the proofs of `lem_semisimple_quotient`,
`W6MTC.layer_step` and `W6MTC.norm_coset`. -/
theorem norm_coset_twoG : ∃ alg : NormInst → Option FPair × List FPair,
    ComputableInPolyTime alg NormInst.enc SSQInst.encOut ∧
      ∀ (x : NormInst) (F : Subalgebra x.field.K (E x.n x.field.K)), GValidTwo x F →
        GSpecN x F (alg x) := by
  -- the semisimple step (`Leaves.lem_semisimple_quotient_of_step`)
  obtain ⟨quot, hquotP, hquot⟩ := GroupIso.Cited.ron90_quotient
  obtain ⟨core, hcoreP, hcore⟩ := starq_semisimple
  let ssqA : SSQInst → SSQOut := fun x => ssqStep core (x, quot (toAlgInst x))
  have hsPT : ComputableInPolyTime ssqA SSQInst.enc SSQInst.encOut :=
    (ssqStep_polyTime hcoreP).comp (g := fun x => (x, quot (toAlgInst x)))
      (ComputableInPolyTime.id'.prod (hquotP.comp toAlgInst_polyTime))
  have hsS : ∀ (y : SSQInst) (F : Subalgebra y.field.K (E y.n y.field.K)), y.field.Valid →
      y.field.p = 2 → GValid y F → GSpec y F (ssqA y) := fun y F hF hp hv =>
    ssqStep_spec_gG y (quot (toAlgInst y)) hF hv
      (quotOK_of_quotSpecG hF hv (hquot _ (toAlgInst_validG hF hv)))
      fun hy => hcore _ ⟨hp, hy.2⟩
  -- one layer (`W6MTC.layer_step`)
  obtain ⟨flA, hflPT, hflS⟩ : ∃ flA : NormInst × ℕ → FlagOut,
      ComputableInPolyTime flA encFlagIn encFlagOut ∧
        ∀ (x : GInst) (i : ℕ), x.Valid → 1 ≤ i → FlagSpecG x i (flA (x, i)) :=
    ⟨flagAlg quot, flagAlg_polyTime hquotP, fun x i hx hi => flagAlg_specG hquot x i hx hi⟩
  obtain ⟨atA, hatPT, hatS⟩ := GroupIso.MTC.prop_affine_transporter_flag
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let sg : Alg.SgPAlg := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary (encList (encList encUnary))) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsg : ComputableInPolyTime sg (encPair encUnary (encList (encList encUnary)))
      (encList encUnary) := hsgPT.comp hmkSg
  have hsgSpec : GroupIso.GroupIsoSec.SmallSubsetAlg.SgSpec sg := fun n gs hgs =>
    hsgS ⟨n, gs⟩ hgs
  let layerA := layerAlg flA atA sg
  have hlPT : ComputableInPolyTime layerA encLayerIn SSQInst.encOut :=
    layerAlg_polyTime hflPT hatPT hsg
  have hlS : ∀ (x : GInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid → 1 ≤ i →
      x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (↑x, i, w, S)) :=
    fun x i w S hx hi hw hS => layerAlg_specG hflS hatS hsgSpec hx hi hw hS
  -- the lifting (`W6MTC.norm_coset`)
  have hrun := liftRun_polyTime hlPT hsPT
  refine ⟨normAlg layerA ssqA, ?_, fun x F hx => normAlg_specG (layerA := layerA) hlS hsS
    (x := ⟨x, F⟩) hx⟩
  exact ((snd _ _).fst'.comp hrun).prod ((snd _ _).snd'.comp (hrun.comp oneInst_polyTime))

end GroupIso.F2RepAlg
