import GroupIso.Deg2.W10Shifts.FormsLoc
import GroupIso.Deg2.W10Shifts.UAlg

/-!
# One characteristic-two branch: the form step with the affine target of the `ℓ`-values

`formsA_spec`: with an algorithm `alg` meeting the specification of `cor:form-tuples-char2`, the
answer of `formsA alg` satisfies `W8ClTwo.FormsSpec` for the branch condition
`g·x - z ∈ brDen = (⊕_j den_j + C) ∩ locDenA` (`family:projected-equation-construction`). The proof follows
`W9Forms.formsCore_spec`: the solution coset `aS` of the instance (`cor:form-tuples-char2`,
`family:projected-equation-construction`), projected to `∏_i GL(V_i)`, lies in the ambient group `qInv`, and its elements in
`D` are exactly the elements with `g·x - z ∈ locDenA` (`locA_iff`); `δ(h) = ℓ(hY - Y)` is additive
on `⟨S⟩`. For `g = a h`, the tuple `δ(h) - t` of `ℓ`-values is `Psi (g·x - z)`
(`ℓ(ahY - Y') = ℓ(hY - Y) - ℓ(Y' - aY)`, `I0Data.ell_shift`), and `g·x - z ∈ ⊕_j den_j + C`
exactly when it lies in `Psi (C ∩ condDen)` (`den_iff_psi`), the kernel of `P` (`pL_spec`); so the
answer maps the additive data and the target by `P`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl
  GroupIso.W6Cl

noncomputable section

variable {J : QTMTInst} [hR : Fact (toRR J).p.Prime]

local notation "R" => toRR J
local notation "M[" n ", " m "] " A => decMat (decFp J.field.p) n m A
local notation "V[" n "] " v => decVec (decFp J.field.p) n v

/-- **The form step of one branch with the affine target of the `ℓ`-values** (`family:projected-equation-construction`). -/
theorem formsA_spec {alg : MTC.FormInst → MTC.MatCosetOut}
    (halg : ∀ X : MTC.FormInst, X.ValidFq → X.SpecFq (alg X))
    (o : ReprRedOut) (x z : FVec) (hG : Good J) (hp2 : J.field.p = 2) (hSpec : (toRR J).Spec o)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    (ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L)
    (ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L)
    (hacts : ModelActs R o ρ₁ ρ₂) :
    W8ClTwo.FormsSpec R (fun g => o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) -
        o.model.unflat (V[o.model.dim] z) ∈ W8ClTwo.brDen o.model J.field.p)
      (formsA alg (J, o, x, z)) := by
  have hRV := hG.rr
  obtain ⟨hfield, hk, hab, hsq, hI0⟩ := model_facts hG o hSpec
  have hsp : (formInst J o x z).SpecOver (decFp J.field.p) (alg (formInst J o x z)) :=
    specOver_of_ringEquiv_q (e := W7ClOdd.primeEquiv J.field.p)
      (fun a => W7ClOdd.primeEquiv_dec J.field.p a) (halg _ (formInst_validFq hG hp2 o x z))
  have hQA := fun g => locA_iff o x z hacts hfield hk hab g
  have hFormOK : ∀ j, 4 ≤ (o.model.S j).kind → (o.model.S j).formMatᵀ = (o.model.S j).formMat ∧
      (∀ x, (o.model.S j).formMat x x = 0) ∧ IsUnit (o.model.S j).formMat.det := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec
    obtain ⟨ρ₁', ρ₂', -, -, hKind, -⟩ := hMod.2
    intro j h4
    obtain ⟨h1, h2, h3, -⟩ := (hKind j).2.2.2 h4
    exact ⟨h1, h2, h3⟩
  have hsol := fun g => sol_iff hG hp2 o x z hacts hfield hsq g
  unfold formsA formsCore
  rcases hA : alg (formInst J o x z) with _ | ⟨Gl, Usl⟩
  · rw [hA] at hsp
    intro g hg
    exact hsp _ ((hsol g).2 ((hQA g).1 (AddSubgroup.mem_inf.1 hg).2))
  rw [hA] at hsp
  have hsp' : ∃ L₀ : GL (Fin (wN J.dims)) (ZMod J.field.p),
      decMat (decFp J.field.p) (wN J.dims) (wN J.dims) Gl = (L₀ : Matrix _ _ _) ∧
      L₀ ∈ (formInst J o x z).SolSet (decFp J.field.p) ∧
      ∃ gs' : List (GL (Fin (wN J.dims)) (ZMod J.field.p)),
        List.Forall₂ (fun l (U : GL (Fin (wN J.dims)) (ZMod J.field.p)) =>
          decMat (decFp J.field.p) (wN J.dims) (wN J.dims) l = (U : Matrix _ _ _)) Usl gs' ∧
        ∀ U : GL (Fin (wN J.dims)) (ZMod J.field.p), U ∈ Subgroup.closure {U | U ∈ gs'} ↔
          U ∈ (formInst J o x z).AutSet (decFp J.field.p) := hsp
  obtain ⟨L₀, hL₀, hL₀s, gs', hgs', hcl⟩ := hsp'
  -- the solutions and automorphisms preserve the listed forms
  have hsolF : ∀ L : GL (Fin (wN J.dims)) (ZMod J.field.p),
      L ∈ (formInst J o x z).SolSet (decFp J.field.p) →
      StrF (J := J) (L : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) :=
    fun L hL f hf => (((solSet_iff o x z _ L).1 hL).1.1 f hf).symm
  have hautF : ∀ U : GL (Fin (wN J.dims)) (ZMod J.field.p),
      U ∈ (formInst J o x z).AutSet (decFp J.field.p) →
      StrF (J := J) (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) :=
    fun U hU f hf => ((autSet_iff o x z _ U).1 hU).1.1 f hf
  have hL₀F := hsolF L₀ hL₀s
  have hclF : ∀ U ∈ Subgroup.closure {U | U ∈ gs'},
      StrF (J := J) (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) :=
    fun U hU => hautF U ((hcl U).1 hU)
  set f : GL (Fin (wN J.dims)) (ZMod J.field.p) → (toRR J).Amb :=
    fun U => hOf hRV (U : Matrix _ _ _) with hfdef
  have hmap : ∀ U ∈ Subgroup.closure {U | U ∈ gs'},
      f U ∈ Subgroup.closure {h | h ∈ gs'.map f} := by
    intro U hU
    induction hU using Subgroup.closure_induction with
    | mem U hU => exact Subgroup.subset_closure (List.mem_map_of_mem hU)
    | one =>
      have : f 1 = 1 := hOf_one hRV
      rw [this]; exact Subgroup.one_mem _
    | mul U V hU hV ihU ihV =>
      simp only [f, Units.val_mul]
      rw [hOf_mul hRV (hclF U hU) (hclF V hV)]
      exact Subgroup.mul_mem _ ihU ihV
    | inv U hU ihU =>
      simp only [f]
      rw [hOf_inv hRV U (hclF U hU)]
      exact Subgroup.inv_mem _ ihU
  have hpre : ∀ y ∈ Subgroup.closure {h | h ∈ gs'.map f},
      ∃ U ∈ Subgroup.closure {U | U ∈ gs'}, f U = y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hy
      exact ⟨U, Subgroup.subset_closure hU, rfl⟩
    | one => exact ⟨1, Subgroup.one_mem _, hOf_one hRV⟩
    | mul y y' _ _ ihy ihy' =>
      obtain ⟨U, hU, rfl⟩ := ihy
      obtain ⟨V, hV, rfl⟩ := ihy'
      refine ⟨U * V, Subgroup.mul_mem _ hU hV, ?_⟩
      simp only [f, Units.val_mul]
      rw [hOf_mul hRV (hclF U hU) (hclF V hV)]
    | inv y _ ihy =>
      obtain ⟨U, hU, rfl⟩ := ihy
      exact ⟨U⁻¹, Subgroup.inv_mem _ hU, hOf_inv hRV U (hclF U hU)⟩
  -- the quadratic conditions on an automorphism
  have hautQ : ∀ U ∈ Subgroup.closure {U | U ∈ gs'}, (∀ f' ∈ quadsL J,
      qPoly (Γw R (f U) * (M[wN J.dims, wN J.dims] f') * (Γw R (f U))ᵀ) =
        qPoly (M[wN J.dims, wN J.dims] f')) ∧
      ∀ j, ∀ hq : isQ (o.model.S j) = true,
        sqC ((hsq j hq).1) (Coord (toRR J).p (o.model.S j)
          (RhatA (o.model.S j) (f U) *ᵥ fst₁ J.field.p o x j - fst₁ J.field.p o x j)) ∈ altSub := by
    intro U hU
    obtain ⟨hε, hdec, hgI, -⟩ := hOf_spec hRV (hclF U hU)
    obtain ⟨-, hQU, hqU⟩ := (autSet_iff o x z _ U).1 ((hcl U).1 hU)
    have hU' : (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) =
        εOf (J := J) (U : Matrix _ _ _) • Γw R (f U) := hdec
    refine ⟨fun f' hf' => ?_, fun j hq => ?_⟩
    · have := hQU f' hf'
      rwa [hU', smul_pres _ hε] at this
    · obtain ⟨hab', hsrc, hcoord, i, δ, hs⟩ := hsq j hq
      have h1 := (forall_quadL o x z (fun _ b => qPoly ((U : Matrix (Fin (wN J.dims))
        (Fin (wN J.dims)) (ZMod J.field.p)) * (M[wN J.dims, wN J.dims] b) *
        (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p))ᵀ) =
          qPoly (M[wN J.dims, wN J.dims] b))).1 hqU j hq
      have key := quad_imp (hfield j).1 (hfield j).2 hp2 hab' hsrc hcoord hs (hacts j).1 (hacts j).2
        hRV hgI (fst₁ J.field.p o x j) (fst₁ J.field.p o x j) (fun φ hφ => by
          have := h1 φ hφ
          rwa [(dataPair_decode (J := J) (x := x) (z := z) _ _ φ).2, hU', smul_pres _ hε] at this)
      exact key
  -- the witness and the generators
  obtain ⟨hε₀, hdec₀, haI, -⟩ := hOf_spec hRV hL₀F
  have hL₀' : (L₀ : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) =
      εOf (J := J) (L₀ : Matrix _ _ _) • Γw R (f L₀) := hdec₀
  obtain ⟨-, hQ₀, hq₀⟩ := (solSet_iff o x z _ L₀).1 hL₀s
  have haQ : f L₀ ∈ W7ClTwo.qInv R := ⟨haI, fun M hM => presQ_of_invQuad hRV (fun f' hf' => by
    have := hQ₀ f' hf'
    rw [hL₀', smul_pres _ hε₀] at this
    exact this.symm) hM⟩
  have hSQ : ∀ s ∈ gs'.map f, s ∈ W7ClTwo.qInv R := by
    intro s hs
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hs
    exact ⟨(hOf_spec hRV (hclF U (Subgroup.subset_closure hU))).2.2.1,
      fun M hM => presQ_of_invQuad hRV (hautQ U (Subgroup.subset_closure hU)).1 hM⟩
  have hgood : ∀ h ∈ Subgroup.closure {h | h ∈ gs'.map f}, h ∈ gInv R ∧
      ∀ j, ∀ hq : isQ (o.model.S j) = true,
        sqC ((hsq j hq).1) (Coord (toRR J).p (o.model.S j)
          (RhatA (o.model.S j) h *ᵥ fst₁ J.field.p o x j - fst₁ J.field.p o x j)) ∈ altSub := by
    intro h hh
    obtain ⟨U, hU, rfl⟩ := hpre h hh
    exact ⟨(hOf_spec hRV (hclF U hU)).2.2.1, (hautQ U hU).2⟩
  have hp0 : 0 < J.field.p := hR.out.pos
  -- the index sets of the additive data
  have hidx : ∀ j ∈ idx5 o.model.summands, ∃ j' : Fin o.model.s, (j' : ℕ) = j ∧
      o.model.summands.getD j defS = o.model.S j' ∧ (o.model.S j').kind = 5 := by
    intro j hj
    simp only [idx5, List.mem_filter, List.mem_range, beq_iff_eq] at hj
    refine ⟨⟨j, hj.1⟩, rfl, List.getD_eq_getElem _ _ hj.1, ?_⟩
    have e : o.model.S ⟨j, hj.1⟩ = o.model.summands.getD j defS :=
      (List.getD_eq_getElem _ defS hj.1).symm
    rw [e]
    exact hj.2
  have hlen : ∀ (gk : List FMat) (j : ℕ), (deltaJ J.field.p o.model.summands x gk j).length =
      degL (o.model.summands.getD j defS) := fun _ _ => by simp [deltaJ, rectVecP]
  have hlenT : ∀ (gk : List FMat) (j : ℕ), (tJ J.field.p o.model.summands x z gk j).length =
      degL (o.model.summands.getD j defS) := fun _ _ => by simp [tJ, rectVecP]
  set P := pL J.field.p o.model.summands o.model.rel with hPdef
  show W8ClTwo.FormsSpec R _ (some (projAns J.field.p P (answer J o x z (Gl, Usl))))
  simp only [projAns, answer, W8ClTwo.FormsSpec]
  refine ⟨f L₀, gs'.map f, ?_, ?_, haQ, hSQ, by simp, ?_, wf_rectVecP hp0 _ _ _ _, ?_⟩
  · have := prL_decode hRV Gl (by rw [hL₀]; exact hL₀F)
    rwa [hL₀] at this
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine (forall₂_and_mem hgs' fun U hU => hclF U (Subgroup.subset_closure hU)).imp
      fun u U ⟨hu, hs⟩ => ?_
    have := prL_decode hRV u (by rw [hu]; exact hs)
    rwa [hu] at this
  · intro e he
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
    exact wf_rectVecP hp0 _ _ _ _
  -- the additive map `δ`
  have hadd : ∀ h ∈ Subgroup.closure {h | h ∈ gs'.map f},
      ∀ k ∈ Subgroup.closure {h | h ∈ gs'.map f}, Fδ (J := J) o x (h * k) = Fδ (J :=
          J) o x h + Fδ (J := J) o x k := by
    intro h hh k hk
    unfold Fδ deltaL
    rw [mBL, sumN_eq]
    refine decVec_flatMap_add _ _ _ _ _ (fun j _ => hlen _ j) (fun j _ => hlen _ j)
      (fun j _ => hlen _ j) fun j hj => ?_
    obtain ⟨j', rfl, e, h5⟩ := hidx j hj
    obtain ⟨D⟩ := hI0 j' h5
    obtain ⟨ι, -, hell⟩ := ellL_decode (hfield j').1 (hfield j').2 D.ab
    simp only [deltaJ]
    rw [e, offM_eq]
    rw [deltaBlock (hfield j').1 (hfield j').2 (hacts j').1 (hacts j').2 x _ (tupRep_tupL _ (h *
        k)),
      deltaBlock (hfield j').1 (hfield j').2 (hacts j').1 (hacts j').2 x _ (tupRep_tupL _ h),
      deltaBlock (hfield j').1 (hfield j').2 (hacts j').1 (hacts j').2 x _ (tupRep_tupL _ k),
      hell, hell, hell, ← map_add]
    congr 1
    have hq : isQ (o.model.S j') = true := by unfold isQ; rw [h5]; rfl
    exact D.ell_add (hgood h hh).1 (hgood k hk).1 _ ((hgood k hk).2 j' hq)
  -- the additive data depend only on the element
  have hcongr : ∀ (gk : List FMat) (h : (toRR J).Amb), TupRep R gk h →
      (V[mBL o.model.summands] (deltaL J.field.p o.model.summands x gk)) = Fδ (J := J) o x h := by
    intro gk h hgk
    unfold Fδ deltaL
    rw [mBL, sumN_eq, decVec_flatMap_eq_iff _ _ _ _ (fun j _ => hlen _ j) (fun j _ => hlen _ j)]
    intro j hj
    obtain ⟨j', rfl, e, h5⟩ := hidx j hj
    simp only [deltaJ]
    rw [e, offM_eq, deltaBlock (hfield j').1 (hfield j').2 (hacts j').1 (hacts j').2 x _ hgk,
      deltaBlock (hfield j').1 (hfield j').2 (hacts j').1 (hacts j').2 x _ (tupRep_tupL _ h)]
  -- the comparison of the `ℓ`-values with the target
  have hlenP : ∀ (j : ℕ) (w : FVec), ((psiS' J.field.p o.model.summands j).map fun row =>
      [dotP J.field.p (mdimS o.model.summands) row w]).length =
      degL (o.model.summands.getD j defS) := fun _ _ => by simp [psiS']
  have hlenA : ∀ (j : ℕ) (u v : FVec), (vecAddP J.field.p (degL (o.model.summands.getD j defS))
      u v).length = degL (o.model.summands.getD j defS) := fun _ _ _ => by simp [vecAddP]
  have htarget : ∀ h ∈ Subgroup.closure {h | h ∈ gs'.map f}, ∀ g : (toRR J).grp,
      (g : (toRR J).Amb) = f L₀ * h → (∀ j, SumCond o x z g j) → ∀ w : FVec,
      (Fδ (J := J) o x h - (V[mBL o.model.summands] (tL J.field.p o.model.summands x z
        (prL J.field.p J.dims Gl))) = (V[mBL o.model.summands] ((psiRows J.field.p
          o.model.summands).map fun row => [dotP J.field.p (mdimS o.model.summands) row w])) ↔
      ∀ j : Fin o.model.s, (o.model.S j).kind = 5 →
        psiS (o.model.S j) ((o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) -
          o.model.unflat (V[o.model.dim] z)) j) =
        psiS (o.model.S j) (o.model.unflat (V[o.model.dim] w) j)) := by
    intro h hh g hg hsc w
    have hTa : TupRep R (prL J.field.p J.dims Gl) (f L₀) := by
      have := prL_decode hRV Gl (by rw [hL₀]; exact hL₀F)
      rwa [hL₀] at this
    rw [sub_eq_iff_eq_add']
    unfold Fδ deltaL tL psiRows
    rw [List.map_flatMap, mBL, sumN_eq]
    rw [← decVec_flatMap_add _ _ (tJ J.field.p o.model.summands x z (prL J.field.p J.dims Gl))
      (fun j => (psiS' J.field.p o.model.summands j).map fun row =>
        [dotP J.field.p (mdimS o.model.summands) row w])
      (fun j => vecAddP J.field.p (degL (o.model.summands.getD j defS))
        (tJ J.field.p o.model.summands x z (prL J.field.p J.dims Gl) j)
        ((psiS' J.field.p o.model.summands j).map fun row =>
          [dotP J.field.p (mdimS o.model.summands) row w]))
      (fun j _ => hlenT _ j) (fun j _ => hlenP j w)
      (fun j _ => hlenA j _ _) (fun j _ => decVec_vecAddP _ _ _)]
    rw [decVec_flatMap_eq_iff _ _ _ _ (fun j _ => hlen _ j) (fun j _ => hlenA j _ _)]
    have hblock : ∀ j' : Fin o.model.s, (o.model.S j').kind = 5 →
        ((V[degL (o.model.summands.getD j' defS)] (deltaJ J.field.p o.model.summands x
          (tupL R h) j')) = (V[degL (o.model.summands.getD j' defS)] (vecAddP J.field.p
            (degL (o.model.summands.getD j' defS)) (tJ J.field.p o.model.summands x z
              (prL J.field.p J.dims Gl) j') ((psiS' J.field.p o.model.summands j').map fun row =>
                [dotP J.field.p (mdimS o.model.summands) row w]))) ↔
        psiS (o.model.S j') ((o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) -
          o.model.unflat (V[o.model.dim] z)) j') =
        psiS (o.model.S j') (o.model.unflat (V[o.model.dim] w) j')) := by
      intro j' h5
      have e : o.model.summands.getD j' defS = o.model.S j' := List.getD_eq_getElem _ _ j'.2
      obtain ⟨D⟩ := hI0 j' h5
      have hq : isQ (o.model.S j') = true := by unfold isQ; rw [h5]; rfl
      have hX : decVec (decFp (toRR J).p) ((o.model.S j').a * (o.model.S j').b *
          (o.model.S j').field.deg) (sliceL x (o.model.off j') (mS (o.model.S j'))) =
          fst₁ J.field.p o x j' := rfl
      have hZ : decVec (decFp (toRR J).p) ((o.model.S j').a * (o.model.S j').b *
          (o.model.S j').field.deg) (sliceL z (o.model.off j') (mS (o.model.S j'))) =
          fst₁ J.field.p o z j' := rfl
      have : CharP (o.model.S j').L 2 := by
        have h' : (o.model.S j').field.p = 2 := (hfield j').2.trans hp2
        rw [← h']
        exact charP_of_injective_algebraMap (algebraMap (ZMod (o.model.S j').field.p) _).injective _
      rw [decVec_vecAddP]
      simp only [deltaJ, tJ]
      rw [e, offM_eq, deltaBlock (hfield j').1 (hfield j').2 (hacts j').1 (hacts j').2 x _
        (tupRep_tupL _ h), tBlock (hfield j').1 (hfield j').2 (hacts j').1 (hacts j').2 x z _ hTa,
        hX, hZ, ellL_dec _ (hfield j').1 (hfield j').2 D.ab,
        ellL_dec _ (hfield j').1 (hfield j').2 D.ab, psiBlock o.model hfield j' D.ab w]
      rw [← sub_eq_iff_eq_add', ← ιS_sub _ _ (hfield j').2,
        (ιS_injective _ _ (hfield j').2).eq_iff]
      have hs := D.ell_shift haI (hgood h hh).1 (fst₁ J.field.p o x j') (fst₁ J.field.p o z j')
        ((hgood h hh).2 j' hq)
      rw [← hs, ← hg, RhatA_eq_Rhat (hacts j').1 (hacts j').2 g]
      have hv := vSum o x z hacts hfield g j'
      have h2 : Rhat R (o.model.S j') g *ᵥ snd₁ J.field.p o x j' - snd₁ J.field.p o z j' = 0 := by
        rw [(hsc j').2.2, sub_self]
      rw [h2, Coord_zero (hfield j').2] at hv
      simp only [psiS, dite_eq_left (show (o.model.S j').kind = 5 ∧
        (o.model.S j').a = (o.model.S j').b from ⟨h5, D.ab⟩), AddMonoidHom.coe_comp,
        LinearMap.toAddMonoidHom_coe, Function.comp_apply, hv]
      rw [show (o.model.S j').sqView D.ab (Coord (toRR J).p (o.model.S j')
          (Rhat R (o.model.S j') g *ᵥ fst₁ J.field.p o x j' - fst₁ J.field.p o z j'), 0) =
          (sqC D.ab (Coord (toRR J).p (o.model.S j')
          (Rhat R (o.model.S j') g *ᵥ fst₁ J.field.p o x j' - fst₁ J.field.p o z j')), 0) from
          Prod.ext rfl (by ext; rfl)]
      rw [show (o.model.S j').sqView D.ab (o.model.unflat (V[o.model.dim] w) j') =
          (sqC D.ab (o.model.unflat (V[o.model.dim] w) j').1,
            sqC D.ab (o.model.unflat (V[o.model.dim] w) j').2) from rfl]
      rw [sqPsi_apply, sqPsi_apply, map_zero, sub_zero,
        CharTwo.sub_eq_add (ellMat (o.model.S j').formMat _) (corner (o.model.S j').formMat _)]
    constructor
    · intro hall j' h5
      have hj : (j' : ℕ) ∈ idx5 o.model.summands := by
        simp only [idx5, List.mem_filter, List.mem_range, beq_iff_eq]
        refine ⟨j'.2, ?_⟩
        rw [List.getD_eq_getElem _ _ j'.2]
        exact h5
      exact (hblock j' h5).1 (hall j' hj)
    · intro hall j hj
      obtain ⟨j', rfl, -, h5⟩ := hidx j hj
      exact (hblock j' h5).2 (hall j' h5)
  -- the denominator inside the branch
  have hpsiOK : ∀ j, FormOK (o.model.S j) := hFormOK
  have hchain : ∀ h ∈ Subgroup.closure {h | h ∈ gs'.map f}, ∀ g : (toRR J).grp,
      (g : (toRR J).Amb) = f L₀ * h → (∀ j, SumCond o x z g j) →
      (o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) -
        o.model.unflat (V[o.model.dim] z) ∈ o.model.den J.field.p ↔
      (decMat (decFp J.field.p) P.length (mBL o.model.summands) P) *ᵥ
        (Fδ (J := J) o x h - (V[mBL o.model.summands] (tL J.field.p o.model.summands x z
          (prL J.field.p J.dims Gl)))) = 0) := by
    intro h hh g hg hsc
    have hv := (hQA g).2 hsc
    rw [den_iff_psi o.model hk hpsiOK J.field.p hv, hPdef,
      pL_spec o.model hfield hp2 hk hab (fun j h4 => (hFormOK j h4).2.2)]
    constructor
    · rintro ⟨c, hc, hcv⟩
      obtain ⟨hcC, -⟩ := AddSubgroup.mem_inf.1 hc
      obtain ⟨η, hη⟩ := (mem_relSub_iff o.model hfield c).1 hcC
      refine ⟨vecL (∑ t, η t • decVec (decFp J.field.p) o.model.dim o.model.rel[t]), ?_, ?_⟩
      · rw [decVec_vecL, ← hη]; exact hc
      · refine (htarget h hh g hg hsc _).2 fun j _ => ?_
        rw [decVec_vecL, ← hη]
        exact (congrFun hcv j).symm
    · rintro ⟨w, hw, hX⟩
      refine ⟨o.model.unflat (V[o.model.dim] w), hw, funext fun j => ?_⟩
      by_cases h5 : (o.model.S j).kind = 5 ∧ (o.model.S j).a = (o.model.S j).b
      · exact ((htarget h hh g hg hsc w).1 hX j h5.1).symm
      · simp only [Psi_apply, psiS, dite_eq_right h5, AddMonoidHom.zero_apply]
  -- `F 1 = 0`
  have hone : Fδ (J := J) o x 1 = 0 := by
    have := hadd 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at this
    exact left_eq_add.mp this
  refine ⟨{ toFun := fun h => Multiplicative.ofAdd
              ((decMat (decFp J.field.p) P.length (mBL o.model.summands) P) *ᵥ
                Fδ (J := J) o x (h : (toRR J).Amb))
            map_one' := by
              show Multiplicative.ofAdd (_ *ᵥ Fδ (J := J) o x 1) = 1
              rw [hone, Matrix.mulVec_zero]; rfl
            map_mul' := fun h k => by
              show Multiplicative.ofAdd (_ *ᵥ Fδ (J := J) o x ((h : (toRR J).Amb) * k)) =
                Multiplicative.ofAdd (_ *ᵥ Fδ (J := J) o x h) *
                  Multiplicative.ofAdd (_ *ᵥ Fδ (J := J) o x k)
              rw [hadd h h.2 k k.2, Matrix.mulVec_add]; rfl }, fun k hk => ?_, fun g => ?_⟩
  · -- the values on the generators
    show Multiplicative.ofAdd (_ *ᵥ Fδ (J := J) o x ((gs'.map f)[k])) = _
    refine congrArg Multiplicative.ofAdd ?_
    have hk' : k < gs'.length := by simpa using hk
    have hku : k < Usl.length := by rw [hgs'.length_eq]; exact hk'
    have hgetD : (((Usl.map (prL J.field.p J.dims)).map
        (deltaL J.field.p o.model.summands x)).map (rectVecP J.field.p P.length
          (mBL o.model.summands) P)).getD k [] =
        rectVecP J.field.p P.length (mBL o.model.summands) P
          (deltaL J.field.p o.model.summands x (prL J.field.p J.dims Usl[k])) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hku)]
      simp
    rw [hgetD, rectVecP_decode, List.getElem_map]
    refine congrArg _ (hcongr _ _ ?_).symm
    have hd := hgs'.get hku hk'
    simp only [List.get_eq_getElem] at hd
    have := prL_decode hRV Usl[k] (by rw [hd]; exact hclF _ (Subgroup.subset_closure
      (List.getElem_mem hk')))
    rwa [hd] at this
  · -- the description of the branch
    have hδt : ∀ h : (toRR J).Amb, (Multiplicative.ofAdd ((decMat (decFp J.field.p) P.length
        (mBL o.model.summands) P) *ᵥ Fδ (J := J) o x h) = Multiplicative.ofAdd
          (decVec (decFp (toRR J).p) P.length (rectVecP J.field.p P.length (mBL o.model.summands) P
            (tL J.field.p o.model.summands x z (prL J.field.p J.dims Gl))))) ↔
        (decMat (decFp J.field.p) P.length (mBL o.model.summands) P) *ᵥ
          (Fδ (J := J) o x h - (V[mBL o.model.summands] (tL J.field.p o.model.summands x z
            (prL J.field.p J.dims Gl)))) = 0 := by
      intro h
      rw [Multiplicative.ofAdd.injective.eq_iff, rectVecP_decode, Matrix.mulVec_sub, sub_eq_zero]
    constructor
    · intro hgv
      obtain ⟨hden, hloc⟩ := AddSubgroup.mem_inf.1 hgv
      have hsc := (hQA g).1 hloc
      have hs := (hsol g).2 hsc
      have hc : (L₀⁻¹ * ΓwU (g : (toRR J).Amb) : GL (Fin (wN J.dims)) (ZMod J.field.p)) ∈
          Subgroup.closure {U | U ∈ gs'} := (hcl _).2 (solSet_autSet' hL₀s hs)
      have hm := hmap _ hc
      have hfe : f (L₀⁻¹ * ΓwU (g : (toRR J).Amb)) = (f L₀)⁻¹ * g := by
        simp only [f, Units.val_mul]
        rw [show ((ΓwU (g : (toRR J).Amb) : GL (Fin (wN J.dims)) (ZMod J.field.p)) :
            Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) = Γw R g from rfl,
          hOf_mul hRV (strF_inv L₀ hL₀F) (strF_Γw g.2), hOf_inv hRV L₀ hL₀F, hOf_Γw hRV g.2]
      rw [hfe] at hm
      refine ⟨(f L₀)⁻¹ * g, hm, by rw [mul_inv_cancel_left], ?_⟩
      exact (hδt _).2 ((hchain _ hm g (by rw [mul_inv_cancel_left]) hsc).1 hden)
    · rintro ⟨h, hh, hg, hδ⟩
      have hsc : ∀ j, SumCond o x z g j := by
        obtain ⟨U, hU, rfl⟩ := hpre h hh
        have hsU : L₀ * U ∈ (formInst J o x z).SolSet (decFp J.field.p) :=
          solSet_mul' hL₀s ((hcl U).1 hU)
        obtain ⟨hε, hdec, -, -⟩ := hOf_spec hRV (hsolF _ hsU)
        have hhg : f (L₀ * U) = g := by
          simp only [f, Units.val_mul]
          rw [hOf_mul hRV hL₀F (hclF U hU)]
          exact hg.symm
        have hdec' : ((L₀ * U : GL (Fin (wN J.dims)) (ZMod J.field.p)) :
            Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) =
            εOf (J := J) ((L₀ * U : GL (Fin (wN J.dims)) (ZMod J.field.p)) : Matrix _ _ _) •
              Γw R g := by
          rw [← hhg]; exact hdec
        refine (hsol g).1 ?_
        rw [W9Forms.solSet_iff] at hsU ⊢
        rw [hdec'] at hsU
        simp only [smul_pres _ hε] at hsU
        exact hsU
      exact AddSubgroup.mem_inf.2 ⟨(hchain h hh g hg hsc).2 ((hδt h).1 hδ), (hQA g).2 hsc⟩

end

end GroupIso.W10Shifts
