import GroupIso.Deg2.Cl.ResFinal

/-!
# Step C5: correctness of the residual step

`resAlg_spec`: given an algorithm for `prop:affine-transporter-flag`, the residual step returns
the complete transporter of the input, from the complete projected transporter `a S`
(`family:affine-projection`; `transport:two-reductions-before-solving-matrices`, `prop:deg2-classical`):

* the original transporter is contained in the projected one (`trans_sub`);
* for `s ∈ S`, `a s` solves the original equation exactly when `s` solves the residual one
  (`resTrans_iff`), so the original transporter is `a · Trans_{S,β}(0, w)`, and its stabilizer is
  the residual stabilizer.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.ModAlg GroupIso.MTC
  GroupIso.Classical

section Spec

variable {J : QTMTInst} {o : ReprRedOut} [Fact J.field.p.Prime] {ρ : Reps J}
  {hρ : J.RepOK (decFp J.field.p) ρ}
  {ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p)}
  {ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)}
  {ch : J.H → Fin J.D → ZMod J.field.p} {b : FVec}

/-- **Every solution solves the projected equation.** -/
theorem trans_sub (C : ResCtx hρ ρI ρE ch b) (hx : xv J ∈ J.Nsp (decFp J.field.p)) (h : J.H)
    (hh : J.L ρ h *ᵥ xv J + ch h - yv J ∈ J.Psp (decFp J.field.p)) :
    (ρE (kap J hρ h)).val *ᵥ Xv (o := o) b - (πM o *ᵥ (ιM o *ᵥ yv J) + bv o b) ∈
      (toRR J).denOf o.modE := by
  have h1 := proj_equivariant hρ C.hM h hx
  have h2 := C.hM.π_den _ (C.hM.ι_den _ hh)
  have h3 := origin_all hρ C.hM C.hV C.hch C.hPE C.hb h
  convert sub_mem (sub_mem h2 h1) h3 using 1
  simp only [Xv, bv, mulVec_sub, mulVec_add]
  abel

/-- Elements of the projected stabilizer coset give stabilizer elements. -/
theorem stab_of_coset (C : ResCtx hρ ρI ρE ch b) {w0 s : J.H}
    (hw0 : (ρE (kap J hρ w0)).val *ᵥ Xv (o := o) b - (πM o *ᵥ (ιM o *ᵥ yv J) + bv o b) ∈
      (toRR J).denOf o.modE)
    (hws : (ρE (kap J hρ (w0 * s))).val *ᵥ Xv (o := o) b - (πM o *ᵥ (ιM o *ᵥ yv J) + bv o b) ∈
      (toRR J).denOf o.modE) :
    Stab hρ (ρE := ρE) b s := by
  have h := C.hM.E_den (kap J hρ w0⁻¹) _ (sub_mem hws hw0)
  have hinv : (ρE (kap J hρ w0⁻¹)).val * (ρE (kap J hρ w0)).val = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Units.val_one]
  unfold Stab
  rw [map_mul, map_mul, Units.val_mul] at h
  simp only [mulVec_sub, ← mulVec_mulVec, sub_sub_sub_cancel_right] at h
  rw [mulVec_mulVec, hinv, one_mulVec, mulVec_mulVec, hinv, one_mulVec] at h
  exact h

/-- The decoded target of the residual instance. -/
theorem decVec_targetL (hxl : J.x.length = J.D) {A : FMat} {w0 : J.H}
    {vw : Fin J.D → ZMod J.field.p}
    (hA : decMat (decFp J.field.p) (J.D + 1) (J.D + 1) A = MTC.Alg.affMat (J.L ρ w0) vw) :
    decVec (decFp J.field.p) o.modI.dim (targetL J o A) =
      ιM o *ᵥ (J.L ρ w0⁻¹ *ᵥ yv J - J.L ρ w0⁻¹ *ᵥ vw - xv J) := by
  rw [targetL, hxl, decVec_iotaDiff, GroupIsoSec.CohomAlg2.decVec_matVecP, decVec_extP,
    decMat_matInvP _ _ (B := MTC.Alg.affMat (J.L ρ w0⁻¹) (-(J.L ρ w0⁻¹ *ᵥ vw)))
      (by rw [hA]; exact affMat_isUnit w0 vw), hA, affMat_inv', MTC.Alg.affMat_mulVec_ext,
    MTC.Alg.pr_ext, sub_eq_add_neg (J.L ρ w0⁻¹ *ᵥ yv J)]

/-- **Correctness of the residual step** (`transport:two-reductions-before-solving-matrices`, `prop:deg2-classical`), given
an algorithm for `prop:affine-transporter-flag`. -/
theorem resAlg_spec {atA : MTC.ATInst → TransOut}
    (hat : ∀ A : MTC.ATInst, A.ValidFq → A.SpecFq (atA A))
    (J : QTMTInst) (o : ReprRedOut) (b : FVec) (pr : TransOut × SLP) (hG : Good J)
    (ho : haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o)
    (hb : OriginOK J o b) (hpr : ProjSpec J o (ptE J o b J.x) (ptE J o b J.y) pr) :
    J.SpecFp (resAlg atA (J, o, pr)) := by
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  obtain ⟨ρI, ρE, -, hPE, -, hId, -, hEd, -, -, hι, hιinj, hπ, -, -, hker, hsurj, hinj⟩ := ho
  have hV := hG.valid.2.2
  have hfield : J.field = FieldPres.prime J.field.p := hG.valid.2.1
  have hxl : J.x.length = J.D := (hV.vecs_wf J.x (by simp)).1
  have hyl : J.y.length = J.D := (hV.vecs_wf J.y (by simp)).1
  have hx : xv J ∈ J.Nsp (decFp J.field.p) := hV.x_mem
  have hy : yv J ∈ J.Nsp (decFp J.field.p) := hV.y_mem
  intro ρ hρ ch hch
  have hM : MapsOK hρ ρI ρE := mapsOK_of_spec hρ hId hEd hι hιinj hπ
  obtain ⟨hsurj', hinj'⟩ := ker_clauses_getD J o hsurj hinj
  have C : ResCtx hρ ρI ρE ch b :=
    ⟨hV, hch, hPE, hM, hb, fun e he => (hker e he).2.1, hsurj', hinj'⟩
  obtain ⟨hTE, hSLP⟩ := hpr ρ hρ ρE hPE
  have hXd : decVec (decFp J.field.p) o.modE.dim (ptE J o b J.x) = Xv (o := o) b :=
    decVec_ptE b hxl
  have hYd : decVec (decFp J.field.p) o.modE.dim (ptE J o b J.y) =
      πM o *ᵥ (ιM o *ᵥ yv J) + bv o b := decVec_ptE b hyl
  -- membership in the projected transporter
  have hmemTE : ∀ h : J.H, h.1 ∈ transE J hρ o ρE (ptE J o b J.x) (ptE J o b J.y) ↔
      (ρE (kap J hρ h)).val *ᵥ Xv (o := o) b - (πM o *ᵥ (ιM o *ᵥ yv J) + bv o b) ∈
        (toRR J).denOf o.modE := by
    intro h
    constructor
    · rintro ⟨h', he, hh'⟩
      obtain rfl : h' = h := Subtype.ext he
      rw [hXd, hYd] at hh'; exact hh'
    · intro hh; exact ⟨h, rfl, by rw [hXd, hYd]; exact hh⟩
  have hmemT : ∀ h : J.H, h.1 ∈ J.Trans (decFp J.field.p) ρ ch ↔
      J.L ρ h *ᵥ xv J + ch h - yv J ∈ J.Psp (decFp J.field.p) := by
    intro h
    constructor
    · rintro ⟨h', he, hh'⟩
      obtain rfl : h' = h := Subtype.ext he
      exact hh'
    · intro hh; exact ⟨h, rfl, hh⟩
  rcases hpr1 : pr.1 with _ | ⟨w, gs⟩
  · -- the projected transporter is empty
    rw [hpr1] at hTE
    simp only [resAlg, hpr1, Option.elim]
    intro σ hσ hT
    obtain ⟨h, rfl, hh⟩ := hT
    exact hTE _ hσ ((hmemTE h).2 (trans_sub C hx h hh))
  · rw [hpr1] at hTE
    obtain ⟨w', hw, hw'H, hw'TE, gs', hgs, hgsH, hcl⟩ := hTE
    have hP := hSLP w gs hpr1
    set P := pr.2
    have hAH : genGroup J.m gs ≤ J.H := by
      refine (Subgroup.closure_le _).2 ?_
      rintro σ ⟨l, hl, hσ⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hi' : i < gs'.length := by rw [← hgs.length_eq]; exact hi
      rw [hσ.unique ((List.forall₂_iff_get.1 hgs).2 i hi hi')]
      exact hgsH _ (List.getElem_mem hi')
    have hSgen : ∀ s, s ∈ genGroup J.m gs ↔ s ∈ Subgroup.closure {g | g ∈ gs'} := by
      intro s
      have : {σ | ∃ l ∈ gs, PermRep J.m l σ} = {g | g ∈ gs'} := by
        ext σ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨l, hl, hσ⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
          have hi' : i < gs'.length := by rw [← hgs.length_eq]; exact hi
          rw [hσ.unique ((List.forall₂_iff_get.1 hgs).2 i hi hi')]
          exact List.getElem_mem hi'
        · intro hσ
          obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hσ
          have hi : i < gs.length := by rw [hgs.length_eq]; exact hi'
          exact ⟨gs[i], List.getElem_mem hi, (List.forall₂_iff_get.1 hgs).2 i hi hi'⟩
      rw [genGroup, this]
    have hcl' : ∀ s, s ∈ genGroup J.m gs ↔ s ∈ J.H ∧ w' * s ∈
        transE J hρ o ρE (ptE J o b J.x) (ptE J o b J.y) := fun s => (hSgen s).trans (hcl s)
    set w0 : J.H := ⟨w', hw'H⟩
    have hw0 : (ρE (kap J hρ w0)).val *ᵥ Xv (o := o) b - (πM o *ᵥ (ιM o *ᵥ yv J) + bv o b) ∈
        (toRR J).denOf o.modE := (hmemTE w0).1 hw'TE
    have hstab : ∀ s : genGroup J.m gs, Stab hρ (ρE := ρE) b (Subgroup.inclusion hAH s) := by
      intro s
      have h1 := ((hcl' s.1).1 s.2).2
      have h2 : (w0 * Subgroup.inclusion hAH s).1 = w' * s.1 := rfl
      rw [← h2] at h1
      exact stab_of_coset C hw0 ((hmemTE _).1 h1)
    -- the residual instance
    have hvalid := resAT_validFq C hP hw hgs hAH hG.rr hx hxl hfield hstab
    have hTA := hat _ hvalid (LA (o := o) hρ hAH) (linOK_LA C hP hw hgs hAH) (chA C hx hAH)
      (cocOK_chA C hP hw hgs hAH hG.rr hx hxl hstab)
    -- the target
    have hE := eval_outputs C hP hw hgs
    have hlenE : 0 < (P.eval (gensH J C.hV.perms)).length := by
      have := congrArg List.length hE; simp at this; omega
    have hE0 : (P.eval (gensH J C.hV.perms))[0] = w0 := by
      apply Subtype.ext
      have h1 := congrArg (fun l => l[0]?) hE
      simp only [List.getElem?_map, List.getElem?_cons_zero] at h1
      rw [List.getElem?_eq_getElem hlenE, Option.map_some] at h1
      exact Option.some.inj h1
    have haff := affE_spec C.hV hG.rr hρ C.hch hxl P
    obtain ⟨vw, hv1, hv2⟩ := (List.forall₂_iff_get.1 haff).2 0 (by rw [haff.length_eq]; exact hlenE)
      hlenE
    simp only [List.get_eq_getElem] at hv1 hv2
    rw [hE0] at hv1 hv2
    obtain ⟨zs, hzs⟩ := embZ_surj J o C.hsurj (target_ker C hx hy hw0 hv2).1
      (target_ker C hx hy hw0 hv2).2
    have htarget := decVec_targetL (o := o) hxl hv1
    have hzw : decVec (decFp J.field.p) (D1 J o) (resAT J o gs P).v = zs := by
      show decVec (decFp J.field.p) (D1 J o) (crdL J.field.p o.modI.dim (D1 J o)
        (kerCols J.dims o.ker o.modI.dim) o.modI.B (targetL J o ((affE J P).getD 0 []))) = zs
      refine crdL_eq J o (fun z hz => embZ_inj J o C.hinj hz) ?_
      rw [List.getD_eq_getElem _ _ (by rw [haff.length_eq]; exact hlenE), htarget]
      exact hzs
    -- the residual equation
    have hu : decVec (FieldPres.prime J.field.p).dec (resAT J o gs P).D (resAT J o gs P).u = 0 := by
      funext i
      simp only [resAT, decVec, Pi.zero_apply]
      rw [getD_map_range _ _ (show (i : ℕ) < kDim J.dims o.ker from i.2)]
      exact primeDec0 J
    have hv : decVec (FieldPres.prime J.field.p).dec (resAT J o gs P).D (resAT J o gs P).v =
        fun i => φP J.field.p (zs i) := by
      rw [← hzw]
      exact primeDecVec _ _ _
    have hu0 : decVec (FieldPres.prime J.field.p).dec (D1 J o) (resAT J o gs P).u = 0 := hu
    have hres : ∀ s : genGroup J.m gs, s.1 ∈ (resAT J o gs P).Trans
        (FieldPres.prime J.field.p).dec (LA (o := o) hρ hAH) (chA C hx hAH) ↔
        w' * s.1 ∈ J.Trans (decFp J.field.p) ρ ch := by
      intro s
      have hT := hmemT (w0 * Subgroup.inclusion hAH s)
      rw [show (w0 * Subgroup.inclusion hAH s).1 = w' * s.1 from rfl] at hT
      rw [hT, ← δC_eq_iff C hx hy (hstab s) hv2 hzs]
      have e1 : ∀ t : genGroup J.m gs, chA C hx hAH t = LA (o := o) hρ hAH t *ᵥ
          decVec (FieldPres.prime J.field.p).dec (D1 J o) (resAT J o gs P).u + chA C hx hAH t := by
        intro t; rw [hu0, mulVec_zero, zero_add]
      constructor
      · rintro ⟨h, he, heq⟩
        obtain rfl : (h : genGroup J.m gs) = s := Subtype.ext he
        have key : chA C hx hAH h = fun i => φP J.field.p (zs i) :=
          (e1 h).trans (heq.trans hv)
        funext i
        exact φP_injective _ (congrFun key i)
      · intro heq
        have key : chA C hx hAH s = fun i => φP J.field.p (zs i) := by
          funext i; simp only [chA, heq]
        exact ⟨s, rfl, (e1 s).symm.trans (key.trans hv.symm)⟩
    -- every solution is in the coset `w' S`
    have hcoset : ∀ h : J.H, h.1 ∈ J.Trans (decFp J.field.p) ρ ch →
        w'⁻¹ * h.1 ∈ genGroup J.m gs := by
      intro h hh
      refine (hcl' _).2 ⟨J.H.mul_mem (J.H.inv_mem hw'H) h.2, ?_⟩
      rw [mul_inv_cancel_left]
      exact (hmemTE h).2 (trans_sub C hx h ((hmemT h).1 hh))
    -- the answer
    simp only [resAlg, hpr1, Option.elim]
    rcases hAT : atA (resAT J o gs P) with _ | ⟨w0l, gs0⟩
    · rw [hAT] at hTA
      intro σ hσ hT
      obtain ⟨h, rfl, hh⟩ := hT
      have hs := hcoset h ⟨h, rfl, hh⟩
      refine hTA _ hs ((hres ⟨_, hs⟩).2 ?_)
      rw [mul_inv_cancel_left]
      exact ⟨h, rfl, hh⟩
    · rw [hAT] at hTA
      obtain ⟨w0'', hw0l'', hw0'A'', hw0'T'', gs0'', hgs0'', hgs0A'', hcl0''⟩ := hTA
      set w0' : Equiv.Perm (Fin J.m) := w0''
      have hw0l : PermRep J.m w0l w0' := hw0l''
      have hw0'A : w0' ∈ genGroup J.m gs := hw0'A''
      have hw0'T : (⟨w0', hw0'A⟩ : genGroup J.m gs).1 ∈ (resAT J o gs P).Trans
          (FieldPres.prime J.field.p).dec (LA (o := o) hρ hAH) (chA C hx hAH) := hw0'T''
      set gs0' : List (Equiv.Perm (Fin J.m)) := gs0''
      have hgs0 : List.Forall₂ (PermRep J.m) gs0 gs0' := hgs0''
      have hgs0A : ∀ g ∈ gs0', g ∈ genGroup J.m gs := hgs0A''
      have hcl0 : ∀ h : Equiv.Perm (Fin J.m), h ∈ Subgroup.closure {g | g ∈ gs0'} ↔
          ∃ hA : h ∈ genGroup J.m gs, (⟨w0' * h, (genGroup J.m gs).mul_mem hw0'A hA⟩ :
            genGroup J.m gs).1 ∈ (resAT J o gs P).Trans (FieldPres.prime J.field.p).dec
              (LA (o := o) hρ hAH) (chA C hx hAH) :=
        fun h => (hcl0'' h).trans ⟨fun ⟨hA, hT⟩ => ⟨hA, hT⟩, fun ⟨hA, hT⟩ => ⟨hA, hT⟩⟩
      refine ⟨w' * w0', permRep_pmul hw hw0l, J.H.mul_mem hw'H (hAH hw0'A),
        (hres ⟨w0', hw0'A⟩).1 hw0'T, gs0', hgs0, fun g hg => hAH (hgs0A g hg), fun h => ?_⟩
      rw [hcl0 h]
      constructor
      · rintro ⟨hA, hT⟩
        refine ⟨hAH hA, ?_⟩
        rw [mul_assoc]
        exact (hres ⟨w0' * h, (genGroup J.m gs).mul_mem hw0'A hA⟩).1 hT
      · rintro ⟨hH, hT⟩
        rw [mul_assoc] at hT
        have hs := hcoset ⟨w' * (w0' * h), J.H.mul_mem hw'H (J.H.mul_mem (hAH hw0'A) hH)⟩ hT
        simp only [inv_mul_cancel_left] at hs
        have hA : h ∈ genGroup J.m gs := by
          have := (genGroup J.m gs).mul_mem ((genGroup J.m gs).inv_mem hw0'A) hs
          rwa [inv_mul_cancel_left] at this
        exact ⟨hA, (hres ⟨w0' * h, hs⟩).2 hT⟩

end Spec

end GroupIso.Deg2.Cl
