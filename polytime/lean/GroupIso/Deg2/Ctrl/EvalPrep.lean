import GroupIso.Deg2.R2.Steps
import GroupIso.Deg2.Ctrl.EvalSplit

/-!
# Step R2 keeps at most two active factors per summand

`rewrite:step-evaluate` (step R2 of `rewrite:common-algorithm`), `rewrite:conversion` (Appendix
`rewrite:conversion`) and `transport:degree-two-evaluation` ("R2 keeps them in natural coordinates or gives them
auxiliary presentations"). Step R2 (`R2.prepOf`) ends with the conversion
`W3Convert.convAlg pres W3Convert.dropCall W3Convert.substCall`: the deletion of converted
factors that occur in no summand renumbers the modules and keeps their kinds
(`activeLe2_dropCall`), and the substitution keeps the tensor shape and makes the converted
modules auxiliary (`activeLe2_substCall`). So the conversion never increases the number of active
factors of a summand, whatever the presentations `pres` are (`activeLe2_convAlg`).

* `convOK_gen`: the proof of `R2.convert` for given presentations, drop and substitution steps
  meeting the specifications of `W3Convert.conv_present`, `W3Convert.conv_drop` and
  `W3Convert.conv_subst` (the proof of `R2.convert`, with these steps as parameters).
* `step_prepare_act'`: step R2 with the specification of `Alg.step_prepare` that keeps at most
  two active factors per summand (the proof of `R2.step_prepare'`, with the concrete drop and
  substitution steps).
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.Deg2.W3Convert GroupIso.Deg2.W3Eval
  GroupIso.MatrixGroup Turing.MultiTapeTM

/-- **The conversion for given steps** (the proof of `R2.convert`, `rewrite:conversion`, with the
presentation, drop and substitution steps as parameters meeting the specifications of
`W3Convert.conv_present`, `W3Convert.conv_drop` and `W3Convert.conv_subst`). -/
theorem convOK_gen (r c₀ Cstar c₁ : ℕ) (hr : 2 ≤ r) {pres : ConvIn → List (Option AuxPres)}
    {drop : CallSt × List Bool → CallSt} {subst : CallSt × List (Option AuxPres) → CallSt}
    (hp : ∀ R : RootPar, R.Cstar = Cstar → R.Bounds →
      ∀ f, Pre f R → IrredActive f R → ∀ (o : FlagOut) (comp : LargeCompOut) (alt : AltDomOut),
        FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
        LargeCompSpec (jointInst f).H o c₀ Cstar comp →
        AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt →
        PresSpec R c₁ f (liftGroup (jointInst f).H comp.2.2.1) (pres (f, o, comp, alt)))
    (hd : ∀ R : RootPar, ∀ f del, Pre f R →
      (∀ i < nmod f, del.getD i false = true → kindOf f i = 0 ∧ usedB f i = false) →
      DropOK R f del (drop (f, del)))
    (hs : ∀ R : RootPar, R.r = r → ∀ f pres, SubstHyp R f pres → SubstOK R f pres (subst (f, pres)))
    (R : RootPar) (hRr : R.r = r) (hRC : R.Cstar = Cstar) (ha : 3 * r + 1 ≤ R.kap)
    (hc : c₁ ≤ R.cstab) (hB : R.Bounds) (f : CallSt) (hf : Pre f R) (hirr : IrredActive f R)
    (o : FlagOut) (comp : LargeCompOut) (alt : AltDomOut)
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt) :
    ConvOK R (3 * r) f (convAlg pres drop subst (f, o, comp, alt))
      (liftGroup (jointInst f).H comp.2.2.1) := by
  set D := liftGroup (jointInst f).H comp.2.2.1
  set P := pres (f, o, comp, alt) with hPdef
  have hps : PresSpec R c₁ f D P := hp R hRC hB f hf hirr o comp alt ho hcomp halt
  set del := delOf f P with hdel
  set f₁ := drop (f, del) with hf₁
  set P₁ := presKeep f P with hP₁
  set K := keepIdx f del with hK
  -- the drop step
  have hdelOK : ∀ i < nmod f, del.getD i false = true → kindOf f i = 0 ∧ usedB f i = false := by
    intro i hi h
    rw [hdel, delOf_getD hi] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨((hps.some_iff i hi).1 h.1).1, h.2⟩
  have hD : DropOK R f del f₁ := hd R f del hf hdelOK
  -- the presentations of the kept modules
  have hP₁get : ∀ i < nmod f₁, P₁.getD i none = P.getD (K.getD i 0) none := fun i hi =>
    presKeep_getD (by rw [← hD.nmod_eq]; exact hi)
  have hP₁ge : ∀ i, nmod f₁ ≤ i → P₁.getD i none = none := fun i hi =>
    presKeep_getD_of_le (by rw [← hD.nmod_eq]; exact hi)
  have hKlt : ∀ i < nmod f₁, K.getD i 0 < nmod f := fun i hi =>
    keepIdx_lt (by rw [← hD.nmod_eq]; exact hi)
  have hKdel : ∀ i < nmod f₁, del.getD (K.getD i 0) false = false := by
    intro i hi
    have hi' : i < K.length := by rw [← hD.nmod_eq]; exact hi
    have := (mem_keepIdx.1 (List.getElem_mem hi')).2
    rwa [List.getD_eq_getElem _ _ hi']
  have hkap : 3 ≤ R.kap := by omega
  have hsh : SubstHyp R f₁ P₁ := by
    refine ⟨hD.pre, hB, by omega, hkap, fun i pr hpr => ?_, ?_⟩
    · have hi : i < nmod f₁ := by
        by_contra hge
        rw [hP₁ge i (by omega)] at hpr
        exact absurd hpr (by simp)
      rw [hP₁get i hi] at hpr
      have hik := hKlt i hi
      have hsome : (P.getD (K.getD i 0) none).isSome := by rw [hpr]; rfl
      have hk0 := ((hps.some_iff _ hik).1 hsome).1
      have hused : usedB f (K.getD i 0) = true := by
        have := hKdel i hi
        rw [hdel, delOf_getD hik, hsome] at this
        simpa using this
      refine ⟨hi, by rw [hD.kind i hi]; exact hk0, by rw [hD.used i hi]; exact hused, ?_⟩
      have hok := hps.ok _ pr hpr
      rw [hD.deg_eq, hD.gens_eq, hD.dim i hi, colOf_drop hf hD hi]
      exact presOK_mono (Nat.pow_le_pow_right (by have := hB.two_le_p; omega)
        (Nat.mul_le_mul_right _ hc)) hok
    · rw [hD.deg_eq, hD.gens_eq]
      exact jointOK_mono reduceOption_presKeep_sub hps.joint
  have hS : SubstOK R f₁ P₁ (subst (f₁, P₁)) := hs R hRr f₁ P₁ hsh
  -- assemble
  show ConvOK R (3 * r) f (subst (f₁, P₁)) D
  set f' := subst (f₁, P₁)
  have hgens : f'.1.gens = f.1.gens := hS.gens_eq.trans hD.gens_eq
  have hm : f'.1.m = f.1.m := hS.deg_eq.trans hD.deg_eq
  have hv := hS.v_eq
  refine ⟨hS.pre, ?_, hS.tr_eq.trans hD.tr_eq, hS.m_eq.trans hD.m_eq, ?_, ?_, ?_⟩
  · show genGroup R.m f'.1.gens = genGroup R.m f.1.gens
    rw [hgens]
  · have := hD.v_le; omega
  · have h1 := hS.b_le
    have h2 := hD.b_le
    have h3 := hD.v_le
    rw [hRr] at h1
    have h4 : convDim f₁ P₁ ≤ vOf f - vOf f' := by omega
    calc bnum f' ≤ bnum f₁ + 3 * r * convDim f₁ P₁ := h1
      _ ≤ bnum f + 3 * r * (vOf f - vOf f') := by
        have := Nat.mul_le_mul_left (3 * r) h4
        omega
  · -- the kept factors
    refine ⟨hgens, hm, fun i => K.getD i 0, fun i hi hk => ?_, fun i hi i' hi' hk hk' he => ?_,
      fun i hi hk => ?_⟩
    · rw [hS.nmod_eq] at hi
      have hnone : P₁.getD i none = none := by
        by_contra hne
        have := hS.conv i hi (Option.isSome_iff_ne_none.2 hne)
        rw [hk] at this
        exact absurd this (by norm_num)
      obtain ⟨hk1, hd1, hr1⟩ := hS.kept i hi hnone
      refine ⟨hKlt i hi, by rw [← hD.kind i hi, ← hk1]; exact hk, by rw [hd1, hD.dim i hi], ?_⟩
      intro j hj
      have hj₁ : j < f₁.1.gens.length := by rw [hD.gens_eq]; exact hj
      rw [hr1 j hj₁, hD.reps j hj i hi]
    · rw [hS.nmod_eq] at hi hi'
      exact keepIdx_inj (by rw [← hD.nmod_eq]; exact hi) (by rw [← hD.nmod_eq]; exact hi') he
    · constructor
      · intro hmov
        have hnone : P.getD i none = none := by
          by_contra hne
          have := (hps.some_iff i hi).1 (Option.isSome_iff_ne_none.2 hne)
          exact this.2 hmov
        have hdel0 : del.getD i false = false := by
          rw [hdel, delOf_getD hi, hnone]; rfl
        obtain ⟨i', hi', he⟩ := exists_keepIdx (mem_keepIdx.2 ⟨hi, hdel0⟩)
        have hi'₁ : i' < nmod f₁ := by rw [hD.nmod_eq]; exact hi'
        have hn1 : P₁.getD i' none = none := by rw [hP₁get i' hi'₁, he, hnone]
        refine ⟨i', by rw [hS.nmod_eq]; exact hi'₁, ?_, he⟩
        rw [(hS.kept i' hi'₁ hn1).1, hD.kind i' hi'₁, he, hk]
      · rintro ⟨i', hi', hk', he⟩
        have he' : K.getD i' 0 = i := he
        rw [hS.nmod_eq] at hi'
        have hnone : P₁.getD i' none = none := by
          by_contra hne
          have := hS.conv i' hi' (Option.isSome_iff_ne_none.2 hne)
          rw [hk'] at this
          exact absurd this (by norm_num)
        rw [hP₁get i' hi', he'] at hnone
        by_contra hmov
        have := (hps.some_iff i hi).2 ⟨hk, hmov⟩
        rw [hnone] at this
        exact absurd this (by simp)

/-! ### The conversion keeps at most two active factors per summand -/

/-- If every factor that is active after a change was active before, the number of active factors
of a summand does not grow. -/
theorem filter_length_le_of_imp {k k' : ℕ → ℕ} (c : Component)
    (h : ∀ x ∈ c, k' x.idx = 0 → k x.idx = 0) :
    (c.filter fun x => k' x.idx == 0).length ≤ (c.filter fun x => k x.idx == 0).length := by
  induction c with
  | nil => simp
  | cons a c ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    simp only [List.filter_cons]
    by_cases h1 : k' a.idx = 0
    · simp [h1, ha h1, ih']
    · by_cases h2 : k a.idx = 0
      · simp only [h1, h2, beq_iff_eq, ite_false, ite_true, List.length_cons]; omega
      · simp [h1, h2, ih']

/-- **The deletion of unused modules keeps the number of active factors of each summand**: the
factors are renumbered, and a module that occurs in a summand is not deleted. -/
theorem activeLe2_dropCall {R : RootPar} {f : CallSt} (hf : Pre f R) {del : List Bool}
    (hdel : ∀ i < nmod f, del.getD i false = true → usedB f i = false) (ha : ActiveLe2 f) :
    ActiveLe2 (dropCall (f, del)) := by
  intro c' hc'
  have hc'' : c' ∈ f.1.shape.map (List.map (dropFac del)) := hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc''
  rw [List.filter_map, List.length_map]
  have hcong : (c.filter ((fun x => kindOf (dropCall (f, del)) x.idx == 0) ∘ dropFac del)) =
      c.filter fun x => kindOf f x.idx == 0 := by
    refine List.filter_congr fun x hx => ?_
    have h1 : x.idx < nmod f := hf.valid.factors c hc x hx
    have h2 : del.getD x.idx false = false := by
      by_contra h
      have h3 := hdel x.idx h1 (by simpa using h)
      rw [usedB_iff.2 ⟨c, hc, x, hx, rfl⟩] at h3
      exact absurd h3 (by simp)
    obtain ⟨hlt, homD⟩ := newIdx_spec h1 h2
    simp only [Function.comp_apply, dropFac]
    rw [kindOf_drop hlt, homD]
  rw [hcong]
  exact ha c hc

/-- **The substitution keeps the number of active factors of each summand from growing**: the
tensor shape is unchanged, and a module stays active or becomes auxiliary. -/
theorem activeLe2_substCall {f : CallSt} {pres : List (Option AuxPres)} {r : ℕ}
    (hlen : f.2.1.length = f.1.dims.length) (ha : ActiveLe2 f) :
    ActiveLe2 (substCall f pres r) := by
  intro c hc
  have hc' : c ∈ f.1.shape := hc
  refine le_trans (filter_length_le_of_imp c fun x _ h => ?_) (ha c hc')
  change (kindsN f pres).getD x.idx 0 = 0 at h
  unfold kindOf
  by_cases hi : x.idx < f.1.dims.length
  · rw [kindsN, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getElem_range] at h
    split_ifs at h with hs
    exact h
  · rw [List.getD_eq_default _ _ (by omega)]

/-- **The conversion keeps at most two active factors per summand**, for any presentations. -/
theorem activeLe2_convAlg {R : RootPar} {pres : ConvIn → List (Option AuxPres)} {r : ℕ}
    {x : ConvIn} (hf : Pre x.1 R) (ha : ActiveLe2 x.1) :
    ActiveLe2 (convAlg pres dropCall (fun y => substCall y.1 y.2 r) x) := by
  unfold convAlg
  refine activeLe2_substCall ?_ (activeLe2_dropCall hf (fun i hi h => ?_) ha)
  · show ((keepIdx x.1 (delOf x.1 (pres x))).map (kindOf x.1)).length =
      ((keepIdx x.1 (delOf x.1 (pres x))).map fun i => x.1.1.dims.getD i 0).length
    simp
  · rw [delOf_getD hi] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2

/-! ### Step R2 -/

/-- **Step R2 keeps at most two active factors per summand** (`rewrite:step-evaluate`, `transport:degree-two-evaluation`):
the proof of `R2.step_prepare'`, with the concrete drop and substitution steps
(`W3Convert.dropCall`, `W3Convert.substCall`), for which the conversion keeps at most two active
factors per summand (`activeLe2_convAlg`). -/
theorem step_prepare_act' (r : ℕ) (hr : 2 ≤ r) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ a cst c₁ : ℕ,
    ∃ prep : CallSt → CallSt, ComputableInPolyTime prep encCallSt encCallSt ∧
      ∀ R : RootPar, R.r = r → R.Cstar = Cstar → a + 1 ≤ R.kap → c₁ ≤ R.cstab → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → 1 ≤ mOf f →
          PrepOK R a cst f (prep f) ∧ (ActiveLe2 f → ActiveLe2 (prep f)) := by
  obtain ⟨fl, hflPT, hfl⟩ := thm_group_1
  obtain ⟨cL, hL⟩ := thm_large_component
  obtain ⟨cA, hA⟩ := thm_alternating_dominant_actions
  obtain ⟨CL, hL'⟩ := hL (max cL cA) (le_max_left _ _)
  obtain ⟨CA, hA'⟩ := hA (max cL cA) (le_max_right _ _)
  obtain ⟨CC, hP⟩ := conv_present (max cL cA)
  obtain ⟨CP, hprep⟩ := prepared_of_kept (max cL cA)
  refine ⟨max (max CL CA) (max CC CP), fun Cstar hC => ?_⟩
  obtain ⟨lc, hlcPT, hlc⟩ := hL' Cstar (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hC))
  obtain ⟨ad, hadPT, had⟩ :=
    hA' Cstar (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hC))
  obtain ⟨c₁, pres, hpPT, hp⟩ :=
    hP Cstar (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC))
  obtain ⟨cst, hPr⟩ := hprep Cstar (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
  let subst : CallSt × List (Option AuxPres) → CallSt := fun x => substCall x.1 x.2 r
  let conv : ConvIn → CallSt := convAlg pres dropCall subst
  have hconvPT : ComputableInPolyTime conv encConvIn encCallSt :=
    convAlg_polyTime hpPT dropCall_polyTime (substCall_polyTime r)
  refine ⟨3 * r, cst, c₁, prepOf fl lc ad conv, prepOf_polyTime hflPT hlcPT hadPT hconvPT,
    fun R hRr hRC ha hc hB f hf hirr _ => ⟨?_, fun hact => ?_⟩⟩
  · have hJ := (jointInst_valid hf hB (by omega)).1
    have ho : FlagOut.Spec (jointInst f).p (jointInst f).d (fl (jointInst f)) (jointInst f).H :=
      hfl (jointInst f) hJ
    have hLv : (lcInst fl f).Valid := ⟨hJ, ho⟩
    have hcomp : LargeCompSpec (jointInst f).H (fl (jointInst f)) (max cL cA) Cstar
        (lc (lcInst fl f)) := hlc (lcInst fl f) hLv
    have hAv : (adInst fl lc f).Valid (max cL cA) Cstar := ⟨hLv, hcomp⟩
    have halt : AltDomSpec (jointInst f).H (fl (jointInst f)) (max cL cA) Cstar
        (lc (lcInst fl f)) (jointInst f).gens (ad (adInst fl lc f)) := had (adInst fl lc f) hAv
    have hc' := convOK_gen r (max cL cA) Cstar c₁ hr (pres := pres) (drop := dropCall)
      (subst := subst) hp (fun _ _ _ hf hdel => dropOK ⟨hf, hdel⟩)
      (fun R hRr f pres hs => by subst hRr; exact substOK hs) R hRr hRC ha hc hB f hf hirr _ _ _
      ho hcomp halt
    exact ⟨hc'.pre, hc'.grp_eq, hc'.tr_eq, hc'.m_eq, hc'.v_le, hc'.b_le,
      hPr R hRC hB f _ hf hirr hc'.pre _ _ ho hcomp hc'.kept⟩
  · exact activeLe2_convAlg (x := (f, fl (jointInst f), lc (lcInst fl f), ad (adInst fl lc f)))
      hf hact

end GroupIso.Deg2.W4Eval
