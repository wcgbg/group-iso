import GroupIso.Deg2.W10Shifts.ShTrF

/-!
# The scalar-shift tuples in characteristic two: correctness

The specification of `W8ClTwo.two_shifts` for the algorithm `shiftAlg2` (`family:projected-equation-construction`,
with `family:scalar-shifts`):

* `sq_rel_alt`: on `T/A` and `I_0` summands, the first copies of the correlated relations `C` lie
  in `A` (`fix_alt`, with the basic modules of `basic_some`);
* `combineL2_tracked`: the combinations contain the tracked part of every realized difference
  `g·x - y ∈ ⊕_j den_j + C` (from the helpers in `W10Shifts/ShTr*.lean`);
* `shiftAlg2_realized`: every realized difference is listed modulo `locDenA` (the representatives
  `repOf_mem`).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl
  GroupIso.GroupIsoSec.ModAlg GroupIso.Deg2 Deg2.Cl

noncomputable section

variable {J : QTMTInst} [hJp : Fact J.field.p.Prime]

local notation "V[" n "] " v => decVec (decFp J.field.p) n v

/-- **The correlated relations have their `T/A` and `I_0` first copies in `A`** (characteristic
`2`; `family:binary-target-models`, `family:projected-equation-construction`). -/
theorem sq_rel_alt (o : ReprRedOut) [∀ j, Fact (o.model.S j).field.p.Prime]
    [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = J.field.p)
    (hp2 : J.field.p = 2)
    {ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
    {ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}
    (hacts : ModelActs (toRR J) o ρ₁ ρ₂) (hK : ∀ j, (o.model.S j).KindOK (ρ₁ j) (ρ₂ j))
    {Fs : Fin (toRR J).t → ClFactor (toRR J).p} {Φ : ClProd Fs →* (toRR J).grp}
    (hW : (toRR J).ClassicalWitness Fs Φ)
    (hbasic : ∀ j, IsBasicRep Fs ((ρ₁ j).comp Φ) ∧ IsBasicRep Fs ((ρ₂ j).comp Φ) ∧
      (o.model.S j).SqOK Fs)
    (j : Fin o.model.s) (hq : isQ (o.model.S j) = true) {c : (o.model.S j).Amb}
    (hc : ∀ g, (ρ₁ j g : Matrix _ _ (o.model.S j).L) * c.1 *
      (ρ₂ j g : Matrix _ _ (o.model.S j).L)ᵀ = c.1) (h : (o.model.S j).a = (o.model.S j).b) :
    sqC h c.1 ∈ altSub := by
  have hk2 : 2 ≤ (o.model.S j).kind := by
    unfold isQ at hq; simp only [Bool.or_eq_true, beq_iff_eq] at hq; omega
  obtain ⟨i, δ, hsrc, ha, -⟩ := (hbasic j).2.2 hk2
  have hB : (toRR J).BasicOK (o.model.S j).field (o.model.S j).a (some ((i : ℕ), δ))
      (o.model.S j).coord₁ (ρ₁ j) :=
    hsrc ▸ (hacts j).1
  obtain ⟨hI, hN, hC⟩ := basic_some hW (hfield j).1 hB (hbasic j).1
  have hCL := hC i.2 ha
  have : Finite (o.model.S j).L := Finite.of_equiv _ (FqLA.coord (hfield j).1).toEquiv.symm
  let _ : Fintype (o.model.S j).L := Fintype.ofFinite _
  have : CharP (o.model.S j).L 2 := by
    have h' : (o.model.S j).field.p = 2 := (hfield j).2.trans hp2
    rw [← h']
    exact charP_of_injective_algebraMap (algebraMap (ZMod (o.model.S j).field.p) _).injective _
  refine fix_alt (ρ₁ j) hI hN hCL _ fun g => ?_
  have e := sq_rho_eq (R := toRR J) (o.model.S j) (hacts j).1 (hacts j).2 (hK j) hk2 g c.1
  rw [hc g] at e
  conv_rhs => rw [e]
  ext x y
  simp [sqC]

/-- **The combinations contain the tracked part of every realized difference** (`family:projected-equation-construction`, "Collect all scalar shifts at once using Lemma `family:scalar-shifts`", with
`family:scalar-shifts`). For `p = 2` and `g ∈ D` with `g·x - y ∈ ⊕_j den_j + C`, some
combination of `combineL2` (one surviving tuple of every factor with the forced shifts) decodes to
the tracked part of `g·x - y` (`trkPart`: its tracked copies, zero elsewhere).

Proof. Write `g·x - y` as the decoding of an element `w` of the span of `relA`. On a tracked copy,
the slice of `w` lies in the candidate span (`sliceL_mem_span`), whose elements decode to fixed
matrices (`candSpan_fixed`). On an active job of factor `i`, the candidate span has at most
`p^{d_i} ≤ budget` elements (`card_basis_job`), so the slice is the candidate of a listed
coefficient vector (`exists_coef`); with the invertible fixed pivot `c₀` (`active_facts`) the
element `N = g_i` solves the equations of the job (`job_eqn`) and lies in the double commutant,
so the tuple of factor `i` survives the search (`factorSearch2_mem`, with the count
`countOK2_of`, whose hypotheses are `job_comm` and `job_inj`). The forced shifts are exact, since both basic modules of
an active summand with a trivial first module are trivial (`active_facts`); the inactive summands
have zero tracked copies; and the combinations number at most `∏_i max(d_i², 1) ≤ budget²`
(`combineL2_mem`). -/
theorem combineL2_tracked (I : ClassicalQTMTInst) (o : ReprRedOut) (x y : FVec) (_hI : I.Valid)
    (hG : Good I.qtmt) (hp2 : I.qtmt.field.p = 2)
    (hSpec : haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    (ρ₁ : ∀ j, (toRR I.qtmt).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L)
    (ρ₂ : ∀ j, (toRR I.qtmt).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L)
    (hacts : ModelActs (toRR I.qtmt) o ρ₁ ρ₂) (g : (toRR I.qtmt).grp)
    (hv : o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
      o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) ∈
        o.model.den I.qtmt.field.p) :
    ∃ c' ∈ combineL2 I.qtmt o.model.summands
        (relA I.qtmt.field.p o.model.summands o.model.rel) x y,
      o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim c') =
        trkPart o.model (o.model.rep ρ₁ ρ₂ g
          (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
            o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y)) := by
  have : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩
  have hRV := hG.rr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec
  obtain ⟨hfield, hM⟩ := hMod
  have hfield' : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR I.qtmt).p :=
    fun j => hfield _ (List.getElem_mem _)
  have hP : ∀ j, (o.model.S j).field.p = (toRR I.qtmt).p := fun j => (hfield' j).2
  obtain ⟨ρ₁', ρ₂', hB₁, hB₂, hK, -, hev, -, hbasic⟩ := @hM _ _
  have e1 : ρ₁' = ρ₁ := funext fun j => basicOK_unique' (hB₁ j) (hacts j).1
  have e2 : ρ₂' = ρ₂ := funext fun j => basicOK_unique' (hB₂ j) (hacts j).2
  subst e1 e2
  obtain ⟨Fs, Φ, hW⟩ := hRV.classical
  have hT : TgtOK (R := toRR I.qtmt) o.model ρ₁' ρ₂' :=
    ⟨hfield', hp2, hB₁, hB₂, hK, fun A hA => (hev hp2 hA).2⟩
  have hbasic' : ∀ j, IsBasicRep Fs ((ρ₁' j).comp Φ) ∧ IsBasicRep Fs ((ρ₂' j).comp Φ) :=
    fun j => ⟨(hbasic Fs Φ hW j).1, (hbasic Fs Φ hW j).2.1⟩
  set relA' := relA I.qtmt.field.p o.model.summands o.model.rel with hrelA
  set X := o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x) with hX
  set Y := o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) with hY
  set v := o.model.rep ρ₁' ρ₂' g X - Y with hvdef
  -- the realized difference as an element of the span of `relA`
  obtain ⟨d, hd, cC, hcC, hdc⟩ := AddSubgroup.mem_sup.1 hv
  obtain ⟨wd, hwd'⟩ := unflat_surjective (R := toRR I.qtmt) o.model hfield' d
  have hwd := (denGens_iff (R := toRR I.qtmt) o.model hfield' hp2 hT.hk hT.hab hT.hJ wd).2
      (hwd' ▸ hd)
  obtain ⟨wc, hwc, hwc'⟩ := exists_span_of_relSub (P := (toRR I.qtmt).p) o.model hP hcC
  obtain ⟨wv, hw, hwv⟩ : ∃ wv, wv ∈ spanVecs (decFp (toRR I.qtmt).p) o.model.dim relA' ∧
      o.model.unflat wv = v := by
    refine ⟨wd + wc, ?_, ?_⟩
    · rw [hrelA, relA, spanVecs_append, add_comm]
      exact Submodule.add_mem_sup hwc hwd
    · rw [W6Cl.unflat_add' o.model hP, hwd', hwc', hdc]
  -- the slices of `w`
  have hslice : ∀ j : Fin o.model.s, Coord (toRR I.qtmt).p (o.model.S j)
      (decVec (decFp (toRR I.qtmt).p) (mJ o.model j)
          (sliceL (vecL wv) (tOff o.model.summands j) (mJ o.model j))) =
        trkC (o.model.S j) (v j) := fun j => by
    rw [Coord_sliceL_trk (R := toRR I.qtmt) o.model (vecL wv) j, decVec_vecL, hwv]
  have hsmem : ∀ j : Fin o.model.s,
      (decVec (decFp (toRR I.qtmt).p) (mJ o.model j)
          (sliceL (vecL wv) (tOff o.model.summands j) (mJ o.model j))) ∈
        spanVecs (decFp (toRR I.qtmt).p) (mJ o.model j) (projS o.model.summands relA' j) := by
    intro j
    have hle := off_add_size_le o.model j
    have hcs : cOff (o.model.S j) ≤ mJ o.model j := by
      rw [cOff_eq]; split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have h := sliceL_mem_span (o := tOff o.model.summands j) (m := mJ o.model j)
      (by rw [tOff_eq]; have : (o.model.S j).size = 2 * mJ o.model j := rfl; omega) relA' hw
    rw [projS_eq]
    exact h
  -- the coefficients of the jobs
  have hex : ∀ j : ℕ, ∃ co : FVec, ∀ jF : Fin o.model.s, (jF : ℕ) = j →
      actS (toRR I.qtmt).p o.model.summands relA' jF = true → (o.model.S jF).src₁.isSome = true →
        co ∈ coL I.qtmt o.model.summands relA' j ∧
          (decVec (decFp (toRR I.qtmt).p) (mJ o.model jF)
              (candV (toRR I.qtmt).p o.model.summands relA' jF co)) =
            decVec (decFp (toRR I.qtmt).p) (mJ o.model jF)
                (sliceL (vecL wv) (tOff o.model.summands jF) (mJ o.model jF)) := by
    intro j
    by_cases hc : ∃ jF : Fin o.model.s, (jF : ℕ) = j ∧
        actS (toRR I.qtmt).p o.model.summands relA' jF = true ∧
        (o.model.S jF).src₁.isSome = true
    · obtain ⟨jF, rfl, hact, hsome⟩ := hc
      obtain ⟨⟨i, δ⟩, hsrc⟩ := Option.isSome_iff_exists.1 hsome
      have hB : (toRR I.qtmt).BasicOK (o.model.S jF).field (o.model.S jF).a (some (i, δ))
          (o.model.S jF).coord₁ (ρ₁' jF) :=
        hsrc ▸ hB₁ jF
      have hcard := card_basis_job hT hW hbasic' hact hsrc
      have hdi : (toRR I.qtmt).d i ≤ I.qtmt.dims.sum := by
        show I.qtmt.dims.getD i 0 ≤ _
        rw [List.getD_eq_getElem _ _ hB.1]
        exact List.le_sum_of_mem (List.getElem_mem _)
      have hb : (toRR I.qtmt).p ^ (BS (R := toRR I.qtmt) o.model jF).length ≤ I.qtmt.budget :=
        hcard.trans ((Nat.pow_le_pow_right (Fact.out : (toRR I.qtmt).p.Prime).pos hdi).trans
            hRV.budget)
      have hu : (decVec (decFp (toRR I.qtmt).p) (mJ o.model jF)
          (sliceL (vecL wv) (tOff o.model.summands jF) (mJ o.model jF))) ∈
          spanVecs (decFp (toRR I.qtmt).p) (mJ o.model jF) (BS (R := toRR I.qtmt) o.model jF) := by
        rw [BS, basisS_span o.model _ jF (trk_of_actS o.model _ hact)]
        exact hsmem jF
      obtain ⟨co, hco, hcoe⟩ := exists_coef (mJ o.model jF) I.qtmt.budget _ hb hu
      refine ⟨co, fun jF' hjF' _ _ => ?_⟩
      obtain rfl : jF' = jF := Fin.ext hjF'
      refine ⟨hco, ?_⟩
      rw [candV_dec, ← hcoe, combo_dec]
    · refine ⟨[], fun jF hjF hact hsome => absurd ⟨jF, hjF, hact, hsome⟩ hc⟩
  choose pick hpick using hex
  -- the jobs: the realized element solves their equations
  have hjob : ∀ i j, isJob2 I.qtmt.field.p o.model.summands relA' i j = true →
      gMat I.qtmt i g ≠ 0 ∧ gMat I.qtmt i g ∈ spanM I.qtmt.field.p (dN I.qtmt.dims i)
          (initB I.qtmt i) ∧
        EqOK2 I.qtmt o.model.summands relA' x y i (j, pick j) (gMat I.qtmt i g) ∧
        pick j ∈ coL I.qtmt o.model.summands relA' j := by
    intro i j hJ
    obtain ⟨jF, rfl, hact, δ, hsrc⟩ := isJob2_spec o.model hJ
    have hB : (toRR I.qtmt).BasicOK (o.model.S jF).field (o.model.S jF).a (some (i, δ))
        (o.model.S jF).coord₁ (ρ₁' jF) := hsrc ▸ hB₁ jF
    obtain ⟨hco, hcoe⟩ := hpick jF jF rfl hact (by rw [hsrc]; rfl)
    obtain ⟨hne, -, -, -⟩ := active_facts hT hW hbasic' hact
    have hD := dim_eq_of_basicOK (hfield' jF).1 (hfield' jF).2 hB
    refine ⟨?_, natGL_mem_initB hB.1 g, ?_, hco⟩
    · have ha : 0 < (o.model.S jF).a := by
        rcases Nat.eq_zero_or_pos (o.model.S jF).a with h | h
        · exact absurd (Matrix.ext fun r _ => absurd r.2 (by omega)) hne
        · exact h
      have hdeg := (hfield' jF).1.deg_pos
      have : Nonempty (Fin (dN I.qtmt.dims i)) :=
        ⟨⟨0, show 0 < (toRR I.qtmt).d i by rw [hD]; positivity⟩⟩
      exact Units.ne_zero _
    · have e3 : trkC (o.model.S jF) (v jF) =
          (ρ₁' jF g : Matrix _ _ (o.model.S jF).L) *
            trkC (o.model.S jF) (o.model.unflat (decVec (decFp (toRR I.qtmt).p) o.model.dim x) jF) *
            (ρ₂' jF g : Matrix _ _ (o.model.S jF).L)ᵀ -
          trkC (o.model.S jF)
            (o.model.unflat (decVec (decFp (toRR I.qtmt).p) o.model.dim y) jF) := by
        rw [hvdef, Pi.sub_apply, trkC_sub, trkC_rep]
      unfold EqOK2 eqM qJ qOf
      rw [getD_S o.model jF, hsrc]
      simp only [Option.getD_some]
      refine job_eqn hT hW hbasic' hact hsrc x y _ _ _ g ?_
      rw [Coord_sliceL_trk (R := toRR I.qtmt) o.model x jF,
        Coord_sliceL_trk (R := toRR I.qtmt) o.model y jF, hcoe, hslice jF, e3]
      abel
  -- the factor searches
  set w : ℕ → FVec := fun i => cOf2 I.qtmt o.model.summands relA' i
    ((jobsOf2 I.qtmt o.model.summands relA' i (List.range o.model.summands.length)).map
      fun j => (j, pick j)) with hwdef
  have hwm : ∀ i < I.qtmt.dims.length, w i ∈ factorSearch2 I.qtmt o.model.summands relA' x y i := by
    intro i _
    refine factorSearch2_mem (countOK2_of hRV i ?_ ?_ ?_) pick (gMat I.qtmt i g) (hjob i)
    · intro j hJ
      obtain ⟨jF, rfl, hact, δ, hsrc⟩ := isJob2_spec o.model hJ
      have hB : (toRR I.qtmt).BasicOK (o.model.S jF).field (o.model.S jF).a (some (i, δ))
          (o.model.S jF).coord₁ (ρ₁' jF) := hsrc ▸ hB₁ jF
      exact hB.1
    · intro j hJ co _ h
      obtain ⟨jF, rfl, hact, δ, hsrc⟩ := isJob2_spec o.model hJ
      unfold qJ qOf
      rw [getD_S o.model jF, hsrc]
      simp only [Option.getD_some]
      exact job_comm hT hW hbasic' hact hsrc _ (candV_mem o.model _ jF co) h
    · intro j hJ co hco co' hco' h
      obtain ⟨jF, rfl, hact, δ, hsrc⟩ := isJob2_spec o.model hJ
      unfold qJ qOf at h
      rw [getD_S o.model jF, hsrc] at h
      simp only [Option.getD_some] at h
      exact job_inj hT hW hbasic' hact hsrc hco hco' h
  have hcm := combineL2_mem I.qtmt o.model.summands relA' x y w hwm (prod_mF_le I.qtmt hRV.budget)
  refine ⟨_, hcm, ?_⟩
  -- the decoding, summand by summand
  have hrange : (List.range o.model.summands.length).Nodup := List.nodup_range
  have hpad : ∀ j ∈ List.range o.model.summands.length, ∀ (u : FVec) (j' : Fin o.model.s),
      j ≠ (j' : ℕ) → o.model.unflat (decVec (decFp (toRR I.qtmt).p) o.model.dim
        (padRow (mdimS o.model.summands) (tOff o.model.summands j)
          (mS (o.model.summands.getD j defS)) u)) j' = 0 := by
    intro j hj u j' hne
    rw [unflat_padRow_at (R := toRR I.qtmt) o.model hP (List.mem_range.1 hj) u j', ite_eq_right hne]
  funext j'
  have hj'r : (j' : ℕ) ∈ List.range o.model.summands.length := List.mem_range.2 j'.2
  rw [unflat_foldl_add I.qtmt o hP w, trivVec2, foldl_trivStep2, unflat_foldl_add I.qtmt o hP,
    unflat_zeroV (R := toRR I.qtmt) o.model hP, zero_add, Pi.add_apply,
    list_sum_apply (List.range I.qtmt.dims.length)]
  -- the forced shifts
  rw [sum_single_apply _ (hrange.filter _) (fun i => o.model.unflat (decVec (decFp I.qtmt.field.p)
    o.model.dim (forced2 I.qtmt.field.p o.model.summands x y i))) j' fun j hj hne =>
    hpad j (List.mem_of_mem_filter hj) _ j' hne]
  -- the tuples of the factors
  have hwj : ∀ i, o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim (w i)) j' =
      if isJob2 I.qtmt.field.p o.model.summands relA' i j' = true then
        trkPut (o.model.S j') (Coord (toRR I.qtmt).p (o.model.S j')
          (decVec (decFp (toRR I.qtmt).p) (mJ o.model j')
            (candV (toRR I.qtmt).p o.model.summands relA' j' (pick j')))) else 0 := by
    intro i
    rw [hwdef]
    dsimp only
    rw [cOf2_map, unflat_foldl_add I.qtmt o hP, unflat_zeroV (R := toRR I.qtmt) o.model hP,
      zero_add, jobsOf2, sum_single_apply _ (hrange.filter _) (fun j => o.model.unflat
        (decVec (decFp I.qtmt.field.p) o.model.dim
          (qJ I.qtmt o.model.summands relA' i j (pick j)).1)) j' fun j hj hne =>
        hpad j (List.mem_of_mem_filter hj) _ j' hne]
    simp only [List.mem_filter, hj'r, true_and]
    split_ifs with h
    · show o.model.unflat (decVec (decFp (toRR I.qtmt).p) o.model.dim
        (padRow (mdimS o.model.summands) (tOff o.model.summands j')
          (mS (o.model.summands.getD j' defS)) _)) j' = _
      rw [unflat_padRow_at (R := toRR I.qtmt) o.model hP j'.2 _ j', ite_eq_left rfl]
    · rfl
  simp only [hwj]
  show _ = trkPartS (o.model.S j') (v j')
  have hgd := getD_S o.model j'
  by_cases hact : actS (toRR I.qtmt).p o.model.summands relA' j' = true
  · have htrk := trk_of_actS o.model _ hact
    rw [trkPartS_of_trk htrk]
    rcases hsrc : (o.model.S j').src₁ with _ | ⟨i₀, δ⟩
    · -- trivial first module: the forced shift
      obtain ⟨-, -, h₂, -⟩ := active_facts hT hW hbasic' hact
      have h1 := hB₁ j'
      rw [hsrc] at h1
      have hnot : ∀ b, isJob2 I.qtmt.field.p o.model.summands relA' b j' = false := fun b => by
        unfold isJob2; rw [hgd, hsrc]; simp
      have hmem : (j' : ℕ) ∈ (List.range o.model.summands.length).filter (fun j =>
          actS I.qtmt.field.p o.model.summands relA' j &&
            !(o.model.summands.getD j defS).src₁.isSome) := by
        simp only [List.mem_filter, hj'r, true_and, hgd, hsrc, Option.isSome_none, Bool.not_false,
          Bool.and_true]
        exact hact
      rw [ite_eq_left hmem]
      simp only [hnot, Bool.false_eq_true, ite_false, List.map_const', List.sum_replicate,
        smul_zero, add_zero]
      have hf := unflat_forced2_self (R := toRR I.qtmt) o.model hP x y j'
      refine hf.trans (congrArg _ ?_)
      rw [hvdef, Pi.sub_apply, trkC_sub, trkC_rep, h1 g, h₂ hsrc g]
      simp only [Units.val_one, Matrix.one_mul, transpose_one, Matrix.mul_one]
      rfl
    · -- a job of factor `i₀`
      have hB : (toRR I.qtmt).BasicOK (o.model.S j').field (o.model.S j').a (some (i₀, δ))
          (o.model.S j').coord₁ (ρ₁' j') := hsrc ▸ hB₁ j'
      have hi₀ : i₀ < I.qtmt.dims.length := hB.1
      have hjob' : ∀ b, isJob2 I.qtmt.field.p o.model.summands relA' b j' = decide (b = i₀) :=
        fun b => by
          unfold isJob2
          rw [hgd, hsrc]
          have : actS I.qtmt.field.p o.model.summands relA' j' = true := hact
          rw [this]
          simp only [Option.isSome_some, Bool.true_and, Option.getD_some]
          by_cases h : i₀ = b
          · subst h; simp
          · simp [h, Ne.symm h]
      have hnmem : (j' : ℕ) ∉ (List.range o.model.summands.length).filter (fun j =>
          actS I.qtmt.field.p o.model.summands relA' j &&
            !(o.model.summands.getD j defS).src₁.isSome) := by
        rw [List.mem_filter]
        rintro ⟨-, h⟩
        rw [hgd, hsrc] at h
        simp at h
      rw [ite_eq_right hnmem, zero_add]
      simp only [hjob', decide_eq_true_eq]
      rw [sum_range_ite _ i₀ _ _ fun b => rfl, ite_eq_left hi₀]
      obtain ⟨-, hcoe⟩ := hpick j' j' rfl hact (by rw [hsrc]; rfl)
      rw [hcoe, hslice j']
  · -- inactive summand
    have hnot : ∀ b, isJob2 I.qtmt.field.p o.model.summands relA' b j' = false := fun b => by
      simp only [Bool.not_eq_true] at hact
      have : actS I.qtmt.field.p o.model.summands relA' j' = false := hact
      simp [isJob2, this]
    have hnmem : (j' : ℕ) ∉ (List.range o.model.summands.length).filter (fun j =>
        actS I.qtmt.field.p o.model.summands relA' j &&
          !(o.model.summands.getD j defS).src₁.isSome) := by
      simp only [Bool.not_eq_true] at hact
      have : actS I.qtmt.field.p o.model.summands relA' j' = false := hact
      simp [List.mem_filter, this]
    rw [ite_eq_right hnmem, zero_add]
    simp only [hnot, Bool.false_eq_true, ite_false, List.map_const', List.sum_replicate,
      smul_zero]
    by_cases htrk : trk (o.model.S j') = true
    · rw [trkPartS_of_trk htrk, ← hslice j']
      simp only [Bool.not_eq_true] at hact
      have hbot := span_eq_bot_of_not_actS (R := toRR I.qtmt) o.model relA' htrk hact
      have h0 := hsmem j'
      rw [hbot, Submodule.mem_bot] at h0
      rw [h0, Coord_zero (hP j'), trkPut_zero]
    · simp only [Bool.not_eq_true] at htrk
      rw [trkPartS_of_not_trk htrk]

/-- **Every realized difference is listed modulo `locDenA`** (`family:projected-equation-construction`). -/
theorem shiftAlg2_realized (I : ClassicalQTMTInst) (o : ReprRedOut) (x y : FVec) (hI : I.Valid)
    (hG : Good I.qtmt) (hp2 : I.qtmt.field.p = 2)
    (hSpec : haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    (ρ₁ : ∀ j, (toRR I.qtmt).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L)
    (ρ₂ : ∀ j, (toRR I.qtmt).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L)
    (hacts : ModelActs (toRR I.qtmt) o ρ₁ ρ₂) (g : (toRR I.qtmt).grp)
    (hv : o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
      o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) ∈
        o.model.den I.qtmt.field.p) :
    ∃ c ∈ shiftAlg2 (I.qtmt, o, x, y),
      o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
          o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) -
          o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim c) ∈
        W8ClTwo.locDenA o.model := by
  have : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩
  obtain ⟨c', hc'm, hc'⟩ := combineL2_tracked I o x y hI hG hp2 hSpec ρ₁ ρ₂ hacts g hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec
  obtain ⟨hfield, hM⟩ := hMod
  have hP : ∀ j, (o.model.S j).field.p = (toRR I.qtmt).p := fun j =>
    (hfield _ (List.getElem_mem _)).2
  have hfield' : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR I.qtmt).p :=
    fun j => hfield _ (List.getElem_mem _)
  obtain ⟨ρ₁', ρ₂', hB₁, hB₂, hK, -, hev, -, hbasic⟩ := @hM _ _
  have e1 : ρ₁' = ρ₁ := funext fun j => basicOK_unique' (hB₁ j) (hacts j).1
  have e2 : ρ₂' = ρ₂ := funext fun j => basicOK_unique' (hB₂ j) (hacts j).2
  subst e1 e2
  obtain ⟨Fs, Φ, hW⟩ := hG.rr.classical
  have hk : ∀ j, (o.model.S j).kind ≤ 5 := fun j => (hK j).1
  have hab : ∀ j, 2 ≤ (o.model.S j).kind → (o.model.S j).a = (o.model.S j).b :=
    fun j h => ((hK j).2.2.1 h).1
  have hJ : ∀ j, FormOK (o.model.S j) := fun j h => by
    obtain ⟨h1, h2, h3, -⟩ := (hK j).2.2.2 h
    exact ⟨h1, h2, h3⟩
  -- the realized difference as an element of the span of `relA`
  obtain ⟨d, hd, cC, hcC, hdc⟩ := AddSubgroup.mem_sup.1 hv
  obtain ⟨wd, hwd'⟩ := unflat_surjective (R := toRR I.qtmt) o.model hfield' d
  have hwd := (denGens_iff (R := toRR I.qtmt) o.model hfield' hp2 hk hab hJ wd).2
    (hwd' ▸ hd)
  obtain ⟨wc, hwc, hwc'⟩ := exists_span_of_relSub (P := (toRR I.qtmt).p) o.model hP hcC
  have hw : wd + wc ∈ spanVecs (decFp (toRR I.qtmt).p) o.model.dim
      (relA (toRR I.qtmt).p o.model.summands o.model.rel) := by
    rw [relA, spanVecs_append, add_comm]
    exact Submodule.add_mem_sup hwc hwd
  have hwv : o.model.unflat (wd + wc) =
      o.model.rep ρ₁' ρ₂' g (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
        o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y) := by
    rw [W6Cl.unflat_add' o.model hP, hwd', hwc', hdc]
  -- the difference with the tracked part
  have hloc : (o.model.rep ρ₁' ρ₂' g
      (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
      o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y)) -
      trkPart o.model (o.model.rep ρ₁' ρ₂' g
        (o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim x)) -
          o.model.unflat (decVec (decFp I.qtmt.field.p) o.model.dim y)) ∈
      W8ClTwo.locDenA o.model := by
    intro j _
    have hcj : cC j ∈ (o.model.S j).num := (hev hp2 hcC).1 j (Set.mem_univ _)
    have hfix : ∀ h, (ρ₁' j h : Matrix _ _ (o.model.S j).L) * (cC j).1 *
        (ρ₂' j h : Matrix _ _ (o.model.S j).L)ᵀ = (cC j).1 := fun h =>
      congrArg (fun A => (A j).1) ((hev hp2 hcC).2 h)
    have := sub_trkPartS_mem (o.model.S j) (hk j) (hab j)
      (den_le_condS (o.model.S j) (hd j (Set.mem_univ _))) hcj
      (fun hq h => sq_rel_alt (J := I.qtmt) o hfield' hp2 (ρ₁ := ρ₁') (ρ₂ := ρ₂') hacts hK hW
        (fun j => hbasic Fs Φ hW j) j hq hfix h)
    rw [← hdc]
    exact this
  -- the representative
  obtain ⟨c, hcr, hcd⟩ := repOf_mem (R := toRR I.qtmt) o.model hfield' hp2 hk hab c' hw
    (by rw [hwv, hc']; exact hloc)
  refine ⟨c, List.mem_flatMap.2 ⟨c', hc'm, hcr⟩, ?_⟩
  have := AddSubgroup.add_mem _ hloc hcd
  rw [hc'] at this
  convert this using 1
  abel

end

end GroupIso.W10Shifts
