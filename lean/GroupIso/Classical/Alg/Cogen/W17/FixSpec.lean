import GroupIso.Classical.Alg.Cogen.W16.TypeCore
import GroupIso.Classical.Alg.Cogen.W17.FixLemmas

/-!
# The degree-two part modulo its fixed vectors is a target model, for a special linear factor

`W17Cogen.twoTargetFacts_fqOut` (`family:representation-reduction`), namespace
`GroupIso.W17Cogen`: for `p = 2` and a shape whose components all belong to the block of one
special linear factor `a`, the answer `fqOut I` (the degree-two part `M₂` of `M` with denominator
its fixed vectors `M₂^D`, `FixOut.lean`) is a characteristic-two target model in explicit
coordinates with vanishing first cohomology (`W8Cogen.TwoTargetFacts`).

"On a nonorthogonal nontrivial injective in `I_rem` use its identity map. Its first cohomology
vanishes by Lemma `family:binary-acyclic`; for special linear groups the intermediate-group
assertion of Lemma `family:finite-gl` gives the same vanishing. For adjoint modules modulo scalar
subspaces, also use Lemmas `family:trivial-h2` and `family:quotient-cocycles`" (`family:representation-reduction`). Here:

* the denominator is the space of fixed vectors (`mem_fixL_iff`, `fixed_iff_gens`);
* the model is the kind-`0` model of `W11Cogen.shapeOut` with the images of the fixed vectors as
  relations (`W5Cogen.isoVia_of_exact`), and the binary target model is its sum of matrix summands
  with those relations (`binOfTwoSidedC`);
* `H^1(D, M₂) = 0`: `M₂` is a sum of `V_a^{δ₁} ⊗_{F_2} V_a^{δ₂}` for the special linear factor `a`,
  whose first cohomology vanishes by `family:finite-gl` (`odd_whole_hom_oneFactor` with
  `odd_whole_hom_linear`, which hold in every characteristic); and `H^1(D, M₂/M₂^D) = 0` by
  `family:trivial-h2` and `family:quotient-cocycles` (`h1QuotZero_of_h2_fixed`).
-/

namespace GroupIso.W17Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.W11Cogen GroupIso.Deg2
  GroupIso.W16Cogen GroupIso.Classical.W3Cogen

/-- A component of length two in the block of `a` has two factors of index `a`. -/
theorem pair_of_mem {I : ReprRedInst} {a : ℕ} (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true)
    {c : Component} (hc : c ∈ I.shape.filter deg2B) :
    ∃ f₁ f₂ : Factor, c = [f₁, f₂] ∧ f₁.idx = a ∧ f₂.idx = a := by
  obtain ⟨hcZ, hc2⟩ := List.mem_filter.1 hc
  have hb := (W12Cogen.blockB_iff a c).1 (hZ c hcZ)
  have hlen : c.length = 2 := by simpa [deg2B] using hc2
  match c, hlen, hb with
  | [f₁, f₂], _, hb => exact ⟨f₁, f₂, rfl, hb.2 f₁ (by simp), hb.2 f₂ (by simp)⟩

/-- A special linear factor has the linear form. -/
theorem form_linear {p : ℕ} [Fact p.Prime] (F : ClFactor p) (h : clKind F.form = .SL) :
    F.form = .linear := by
  rcases hF : F.form with _ | J | ⟨σ, H⟩ | Q
  · rfl
  all_goals rw [hF] at h; simp [clKind] at h

/-- **The degree-two part modulo its fixed vectors is a characteristic-two target model** for the
components of one special linear factor (`family:representation-reduction`): `fqOut I` has `E = I`,
`π = id`, no kernel, and the specification apart from `ι`: a representation of `D` agreeing with
the listed generator matrices, `H^1(D, M₂/M₂^D) = 0`, a binary target model (matrix summands
`V_a^{δ₁} ⊗_{F_2} V_a^{δ₂}` with the fixed vectors as relations) for every classical witness, and
the explicit coordinates (`ReprRedInst.ModelOK`). -/
theorem twoTargetFacts_fqOut (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SL) :
    W8Cogen.TwoTargetFacts I (fqOut I) := by
  set J := W12Cogen.subInst I (I.shape.filter deg2B) with hJdef
  have hJ : J.Valid := W13Cogen.subInst_valid hI _ fun c hc => List.mem_of_mem_filter hc
  set o := shapeOut J with hodef
  obtain ⟨-, hpi, -, ρ, hpres, hnum, hden, hOK⟩ := shapeOut_facts J hJ
  set Q := (fqOut I).modE with hQdef
  have hQo : Q.dim = o.modE.dim := rfl
  -- the denominator is the space of fixed vectors
  have hlen : Q.act.length = I.gens.length := by
    change (genMatsL J.p (shDimL J.dims (shapeT J.shape)) J.dims J.gens
      (shapeT J.shape)).length = _
    rw [genMatsL, List.length_map]
  have hpresQ : I.PresRep Q ρ := hpres
  have hF : I.denOf Q = fixedSub (matRepZ ρ) := by
    ext v
    change v ∈ spanVecs (decFp I.p) Q.dim (fixL I.p Q.dim Q.act) ↔ _
    rw [mem_fixL_iff, fixed_iff_gens I hI Q ρ hpresQ hlen]
    rfl
  have hnumQ : I.numOf Q = ⊤ := hnum
  have hFfix : ∀ g, ∀ x ∈ I.denOf Q, matRepZ ρ g x = x := by
    rw [hF]; exact fun g x hx => hx g
  have hinvN : IsInv (matRepZ ρ) (I.numOf Q) := by
    rw [hnumQ]; exact fun _ _ _ => AddSubgroup.mem_top _
  have hinvP : IsInv (matRepZ ρ) (I.denOf Q) := fun g x hx => by rw [hFfix g x hx]; exact hx
  have hid : ∀ v, I.matMap Q.dim Q.dim (fqOut I).pi v = v := by
    intro v
    have hpi' : decMat (decFp I.p) Q.dim Q.dim (fqOut I).pi = scalarRect 1 := hpi
    simp [ReprRedInst.matMap, hpi', scalarRect_one]
  have hid' : ∀ v : Fin (fqOut I).modI.dim → ZMod I.p,
      I.matMap (fqOut I).modE.dim (fqOut I).modI.dim (fqOut I).pi v = v := hid
  -- the witness facts
  have hwit : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      H1QuotZero ((matRepZ ρ).comp Φ) (I.numOf Q) (I.denOf Q) ∧
      ∃ Mo : BinaryTargetModel Fs, Mo.Valid ∧ IsoAdd ((matRepZ ρ).comp Φ)
        (I.numOf Q) (I.denOf Q) Mo.rep Mo.num Mo.den := by
    intro Fs Φ hw
    have hmodel : (shapeOut J).model = shM J := rfl
    rw [ReprRedInst.ModelOK, hmodel] at hOK
    obtain ⟨hfld, hM⟩ := hOK
    have hP : ∀ j : Fin (shM J).s, Fact ((shM J).S j).field.p.Prime := shape_instP J hJ
    have hIrr : ∀ j : Fin (shM J).s, Fact (Irreducible ((shM J).S j).field.toPoly) :=
      shape_instIrr J hJ
    obtain ⟨ρ₁, ρ₂, hB₁, hB₂, -, -, -, hiso, hbas⟩ := @hM hP hIrr
    have hk := shape_hkind J
    have hiso' := isoVia_comp hiso Φ
    have hT := isoAdd_twoSided_of_isoVia (shM J) hk (shM_relSub J) _ _ _
      (fun j => (ρ₁ j).comp Φ) (fun j => (ρ₂ j).comp Φ) _ hiso'
    rw [hnum, hden] at hT
    have : ∀ j, Fintype ((shM J).S j).L := fun j => @Fintype.ofFinite _ (finite_K _)
    have : ∀ j, CharP ((shM J).S j).L I.p := fun j => charP_K _ (shape_hchar J j)
    -- `H^1(D, M₂) = 0`, summand by summand
    have hsum : H1Zero (twoSidedRep (L := fun j => ((shM J).S j).L) (fun j => (ρ₁ j).comp Φ)
        (fun j => (ρ₂ j).comp Φ)) := by
      refine h1Zero_twoSided_of_forall _ _ fun j => ?_
      have hj := shM_idx J j
      obtain ⟨f₁, f₂, hc, h₁, h₂⟩ := pair_of_mem hZ (List.getElem_mem hj)
      have hcf : ∀ g ∈ [f₁, f₂], g.idx < I.t := hc ▸ hJ.factors _ (List.getElem_mem hj)
      have ha : a < I.t := h₁ ▸ hcf f₁ (by simp)
      have hS : (shM J).S j = shapeSumL I.p I.dims ([f₁, f₂].map toT) := by rw [shM_S, hc]
      have hY := isBasicOf_basicOK₁ J hw f₁ f₂ hcf _ hS (ρ₁ j) (hB₁ j)
      have hX := isBasicOf_basicOK₂ J hw f₁ f₂ hcf _ hS (ρ₂ j) (hB₂ j)
      have e₁ : (⟨f₁.idx, hcf f₁ (by simp)⟩ : Fin I.t) = ⟨a, ha⟩ := Fin.ext h₁
      have e₂ : (⟨f₂.idx, hcf f₂ (by simp)⟩ : Fin I.t) = ⟨a, ha⟩ := Fin.ext h₂
      rw [e₁] at hY
      rw [e₂] at hX
      have hfac : FactorH1 (Fs ⟨a, ha⟩) := odd_whole_hom_linear (Fs ⟨a, ha⟩)
        (form_linear _ (hlin Fs Φ hw ha)) (hw.1 ⟨a, ha⟩).2 (finiteGLH1 I.p (Fs ⟨a, ha⟩).K)
      have hperf := stablePerfect I.p (Fs ⟨a, ha⟩).K (Fs ⟨a, ha⟩).n (Fs ⟨a, ha⟩).form
        (hw.1 ⟨a, ha⟩).1 (hw.1 ⟨a, ha⟩).2
      have h := odd_whole_hom_oneFactor Fs ⟨a, ha⟩ ((ρ₁ j).comp Φ)
        ((dualHom _).comp ((ρ₂ j).comp Φ)) (Or.inr hY) (Or.inr (P6Ext.isBasicOf_dual hX)) hfac
        hperf (family_trivial_h2 Fs hw.1).1
      rwa [dualHom_comp_dualHom] at h
    have hM₂ : H1Zero ((matRepZ ρ).comp Φ) :=
      h1QuotZero_of_isoAdd hT (fun _ _ _ => AddSubgroup.mem_top _)
        (fun g x hx => by rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _) hsum
    -- the quotient by the fixed vectors
    have hFfix' : ∀ g, ∀ x ∈ I.denOf Q, ((matRepZ ρ).comp Φ) g x = x :=
      fun g x hx => hFfix (Φ g) x hx
    obtain ⟨C', hC', hTq⟩ := isoAdd_quot hT (I.denOf Q) hFfix'
    refine ⟨?_, binOfTwoSidedC Fs (fun j => ((shM J).S j).L) _ _ (fun j => (ρ₁ j).comp Φ)
      (fun j => (ρ₂ j).comp Φ) (fun j => (hbas Fs Φ hw j).1) (fun j => (hbas Fs Φ hw j).2.1) C',
      ?_⟩
    · rw [hnumQ]
      refine h1QuotZero_of_h2_fixed _ _ hM₂ ?_
      have hfin : Finite (I.denOf Q) := Finite.of_injective _ Subtype.val_injective
      have htor : ∀ x ∈ I.denOf Q, I.p • x = 0 := by
        intro x _
        funext k
        simp [nsmul_eq_mul, CharP.cast_eq_zero]
      exact ((family_trivial_h2 Fs hw.1).1 _ ((matRepZ ρ).comp Φ) (I.denOf Q) hfin htor
        hFfix').2
    · rw [hnumQ]
      exact isoAdd_binOfTwoSidedC Fs _ _ _ _ _ _ _ C' hC' _ _ _ hTq
  -- the explicit coordinates, with the images of the fixed vectors as relations
  have hMOK : I.ModelOK (fqOut I) ρ := by
    have hmodel : (shapeOut J).model = shM J := rfl
    rw [ReprRedInst.ModelOK, hmodel] at hOK
    obtain ⟨hfld, hM⟩ := hOK
    -- the relations of the new model, kept opaque
    obtain ⟨R, hR⟩ : ∃ R, R = (fqOut I).model.rel := ⟨_, rfl⟩
    have hRval : R = (fixL I.p Q.dim Q.act).map
        (mulVecRL I.p (sumNat ((shM J).summands.map SumPres.size)) Q.dim o.toModel) := by
      rw [hR]; rfl
    have hmodelEq : (fqOut I).model = ⟨(shM J).summands, R⟩ := by rw [hR]; rfl
    unfold ReprRedInst.ModelOK
    rw [hmodelEq]
    refine ⟨hfld, fun {hP hIrr} => ?_⟩
    have hP' : ∀ j : Fin (shM J).s, Fact ((shM J).S j).field.p.Prime := hP
    have hIrr' : ∀ j : Fin (shM J).s, Fact (Irreducible ((shM J).S j).field.toPoly) := hIrr
    obtain ⟨ρ₁, ρ₂, hB₁, hB₂, hK, -, -, hiso, hbas⟩ := @hM hP' hIrr'
    have hk := shape_hkind J
    have hden0 : (shM J).den J.p = ⊥ := by rw [ModelPres.den_of_kind _ hk, shM_relSub]
    rw [hnum, hden, hden0] at hiso
    obtain ⟨hadd, hfN, -, hfe, hinj, hsurj⟩ := hiso
    set f := fun v => (shM J).unflat (J.matMap (shM J).dim o.modE.dim o.toModel v) with hfdef
    let fh : (Fin Q.dim → ZMod I.p) →+ (shM J).Amb := AddMonoidHom.mk' f hadd
    have he : ∀ g x, f (matRepZ ρ g x) = (shM J).rep ρ₁ ρ₂ g (f x) := fun g x =>
      sub_eq_zero.1 (AddSubgroup.mem_bot.1 (hfe g x (AddSubgroup.mem_top _)))
    -- the relations are the image of the fixed vectors
    have hPR : (I.denOf Q).map fh = (⟨(shM J).summands, R⟩ : ModelPres).relSub I.p := by
      change ((spanVecs (decFp I.p) Q.dim (fixL I.p Q.dim Q.act)).toAddSubgroup).map fh = _
      rw [spanVecs, span_toAddSubgroup_eq_closure, AddMonoidHom.map_closure, ModelPres.relSub]
      congr 1
      ext A
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      have hdec : ∀ v, (⟨(shM J).summands, R⟩ : ModelPres).unflat
          (decVec (decFp I.p) (⟨(shM J).summands, R⟩ : ModelPres).dim
            (mulVecRL I.p (sumNat ((shM J).summands.map SumPres.size)) Q.dim o.toModel v)) =
          f (decVec (decFp I.p) Q.dim v) := by
        intro v
        rw [show sumNat ((shM J).summands.map SumPres.size) =
          (⟨(shM J).summands, R⟩ : ModelPres).dim from (Alg.dim_eq _).symm, decVec_mulVecRL]
        rfl
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨_, hRval ▸ List.mem_map_of_mem hv, hdec v⟩
      · rintro ⟨_, hr, rfl⟩
        rw [hRval] at hr
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
        exact ⟨_, ⟨v, hv, rfl⟩, (hdec v).symm⟩
    refine ⟨ρ₁, ρ₂, hB₁, hB₂, hK, fun h => absurd hp h, fun _ => ?_, ?_, hbas⟩
    · rw [← hPR]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hfN x (AddSubgroup.mem_top _), fun g => ?_⟩
      exact (he g x).symm.trans (congrArg f (hFfix g x hx))
    · have hdenM : (⟨(shM J).summands, R⟩ : ModelPres).den I.p =
          (⟨(shM J).summands, R⟩ : ModelPres).relSub I.p :=
        den_mk_of_kind (shM J) R hk _
      rw [hnumQ, hdenM, ← hPR]
      exact isoVia_of_exact (matRepZ ρ) ((shM J).rep ρ₁ ρ₂) ⊤ (I.denOf Q) (shM J).num _ fh
        (fun x _ => hfN x (AddSubgroup.mem_top _)) rfl le_top (fun g x _ => he g x)
        (fun x hx h0 => AddSubgroup.mem_bot.1 (hinj x hx (by rw [AddSubgroup.mem_bot]; exact h0)))
        (fun y hy => by
          obtain ⟨x, hx, hxy⟩ := hsurj y hy
          exact ⟨x, hx, sub_eq_zero.1 (AddSubgroup.mem_bot.1 hxy)⟩)
  refine ⟨rfl, hpi, rfl, ρ, ρ, hpresQ, hpresQ, hinvN, hinvP, hinvN, hinvP, ?_, ?_,
    ⟨fun x hx => ?_, fun x hx => ?_, fun g x hx => ?_⟩, ?_,
    ⟨fun Fs Φ hw => ⟨fun h2 => absurd hp h2, fun _ => (hwit Fs Φ hw).2⟩, hMOK⟩,
    fun e he => absurd he List.not_mem_nil, fun y _ hy => ⟨fun e => e.elim0, ?_⟩,
    fun _ _ e => e.elim0⟩
  · change I.denOf Q ≤ I.numOf Q
    rw [hnumQ]; exact le_top
  · change I.denOf Q ≤ I.numOf Q
    rw [hnumQ]; exact le_top
  · rw [hid']; exact hx
  · rw [hid']; exact hx
  · rw [hid', hid']
    convert zero_mem (I.denOf (fqOut I).modE) using 1
    exact sub_self _
  · obtain ⟨Fs, Φ, hw⟩ := hI.classical
    exact h1QuotZero_of_comp_surj Φ hw.2.2.1 (hwit Fs Φ hw).1
  · rw [hid'] at hy
    have : IsEmpty (Fin (fqOut I).ker.length) := ⟨fun e => e.elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact hy

end GroupIso.W17Cogen
