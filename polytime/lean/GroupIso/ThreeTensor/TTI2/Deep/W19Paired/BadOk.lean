import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Bad

/-!
# The bad-tuple family with at least two pairs: correctness and charge

`badI_ok`: on the comparison of Step G7 with at least two paired pairs, if the source has a
failing triple of admissible marks in the orientation `i` (`B_i ≠ 0`), the candidate cosets
`W19Paired.badI` are a correct outcome (`W14G7P.AltOK`) with the charge of the paper
(`W14G7P.TupleCharge`: at most `p^{6c}` cosets, `c` the least current dimension, which is `d_i`
since all three arguments are paired with each other, `tensor:affine-reduction`: "in the fully paired
cases all dimensions coincide"), given the progress of the children (`paired_natSmall`, as a
hypothesis).

Not a numbered environment; all proved.
-/

namespace GroupIso.W19Paired

open Matrix Module
open GroupIso.W17Bal (Ten con slcN eta0 Setting needT dim_eq_of_setting)
open GroupIso.W18Paired (MP pv Adm AdmV TPassP dmP dTri Tri triplesP jSl actV tupOK tupP tupOK_iff)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp minDim)
open GroupIso.W14G7P (AltOK G7Charge)
open GroupIso.W16Pair (pairB manyB noPairB onePairB)

/-- **With at least two paired pairs, another orientation is paired.** -/
theorem exists_other_pair {C : ℕ} {I : QTMTInst} (hm : manyB C I = true) {i : ℕ} (hi : i < 3)
    (hpi : pairB C I i = true) : ∃ i' < 3, i' ≠ i ∧ pairB C I i' = true := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ i' < 3, i' ≠ i → pairB C I i' = false := fun i' hi' hne => by
    have := hcon i' hi' hne
    simpa using this
  unfold manyB onePairB noPairB at hm
  interval_cases i
  · rw [hpi, h0 1 (by norm_num) (by norm_num), h0 2 (by norm_num) (by norm_num)] at hm
    simp at hm
  · rw [hpi, h0 0 (by norm_num) (by norm_num), h0 2 (by norm_num) (by norm_num)] at hm
    simp at hm
  · rw [hpi, h0 0 (by norm_num) (by norm_num), h0 1 (by norm_num) (by norm_num)] at hm
    simp at hm

/-- **All three dimensions coincide** when two orientations are paired. -/
theorem dims_eq {d : ℕ → ℕ} {i i' : ℕ} (hi : i < 3) (hi' : i' < 3) (hne : i' ≠ i)
    (h1 : d (othJ i) = d (othL i)) (h2 : d (othJ i') = d (othL i')) :
    d i = d (othJ i) ∧ d i = d (othL i) := by
  interval_cases i <;> interval_cases i' <;> simp_all [othJ, othL]

theorem min3_eq {d : ℕ → ℕ} {i : ℕ} (hi : i < 3) (hdj : d i = d (othJ i)) (hdl : d i = d (othL i)) :
    min (d 0) (min (d 1) (d 2)) = d i := by
  interval_cases i <;> simp [othJ, othL] at hdj hdl ⊢ <;> omega

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- **The bad-tuple family is correct with its charge** (`tensor:affine-reduction`, `tensor:g7-image-budget`), given
the progress of the children (`W19Paired.paired_natSmall`, as the hypothesis `hns`). -/
theorem badI_ok {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    (hC : lcC1 ≤ C) (hf : G7Hyp R C f) (hm : manyB C (tCall C f).1 = true) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (htx : tupP C (tCall C f).1 i (tCall C f).1.x = true)
    (hns : ∀ (_ : Fact (tCall C f).1.field.p.Prime)
      (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
        (Fin ((tCall C f).1.d i)) (ZMod (tCall C f).1.field.p)),
      (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ →
      ∀ S : Fin 3 → MP (ZMod (tCall C f).1.field.p) ((tCall C f).1.d i),
        ¬ TPassP (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
          (jSl C (tCall C f) i (othJ i))
          (vmat (decVec (decFp (tCall C f).1.field.p)
            ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
          (needT C (tCall C f).1 i)
          (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D
            (tCall C f).1.x)) S →
      ∀ X : Fin 3 → Matrix (Fin ((tCall C f).1.d (othJ i))) (Fin ((tCall C f).1.d (othJ i)))
          (ZMod (tCall C f).1.field.p),
        (∀ k, X k * vmat (decVec (decFp (tCall C f).1.field.p)
            ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)) =
          con (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D
            (tCall C f).1.x)) (S k).1) →
      ∀ gs : List (List ℕ), PermsOK (tCall C f).1.m gs →
        (∀ σ, σ ∈ genGroup (tCall C f).1.m gs ↔ σ ∈ (tCall C f).1.H ∧
          ∃ h : (tCall C f).1.H, h.1 = σ ∧
            FixP (Dh C (tCall C f) ρ) (ρ i) (ρ (othJ i)) (ρ (othL i))
              (jSl C (tCall C f) i (othL i)) (jSl C (tCall C f) i (othJ i))
              (vmat (decVec (decFp (tCall C f).1.field.p)
                ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i))) h S
              (fun k => pv (jSl C (tCall C f) i (othL i)) (jSl C (tCall C f) i (othJ i))
                  (vmat (decVec (decFp (tCall C f).1.field.p)
                    ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
                  (S k) * X k *
                pv (jSl C (tCall C f) i (othL i)) (jSl C (tCall C f) i (othJ i))
                  (vmat (decVec (decFp (tCall C f).1.field.p)
                    ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
                  (S k) *
                vmat (decVec (decFp (tCall C f).1.field.p)
                  ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))) →
      ∀ (u : List ℕ) (σ : Equiv.Perm (Fin (tCall C f).1.m)), PermRep (tCall C f).1.m u σ →
        σ ∈ (tCall C f).1.H →
        GroupIso.W14G7P.NatSmall C (tCall C f) (GroupIso.W11DeepT.qT (tCall C f) gs u)
          (othJ i)) :
    AltOK R (tCall C f) (badI alg2 C i (tCall C f)) ∧
      ((badI alg2 C i (tCall C f)).1 = none →
        G7Charge C (tCall C f) (locOf (tCall C f) (badI alg2 C i (tCall C f)).2)) := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hSall⟩ := GroupIso.W18Paired.setup_all hC hf
  have hS := hSall i hi hpi
  have hirr : ∀ k < 3, IrredArg g k := fun k hk => hf.irr k hk
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  set S := failP C g.1 i g.1.x with hSdef
  set dS := dTri g.1.field.p (g.1.d i) S with hdS
  -- the failing triple
  have hfail : ¬ TPassP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
      (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) dS := by
    have hsome : ((triplesP g.1 i).find? fun S => !tupOK C g.1 i g.1.x S).isSome := by
      rw [List.find?_isSome]
      obtain ⟨S', hS', h'⟩ := List.any_eq_true.1 htx
      exact ⟨S', hS', h'⟩
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.1 hsome
    have hf' := List.find?_some hS'
    have e : S = S' := by rw [hSdef, failP, hS', Option.getD_some]
    intro hp
    have hpT : tupOK C g.1 i g.1.x S = true := (tupOK_iff hg hi hC hρ hirr hS g.1.x S).2 hp
    rw [e] at hpT
    rw [hpT] at hf'
    simp at hf'
  have hV : AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ dS := by
    by_contra hn
    exact hfail fun h => absurd h hn
  -- a mark of the triple is moved
  have hmove : ∃ k, ∃ σ : g.1.H, actV (ρ i) σ (dS k) ≠ dS k := by
    obtain ⟨k, hk⟩ : ∃ k, dS k ≠ (0, 0) := by
      by_contra h
      push Not at h
      apply hfail
      have e : dS = fun _ => (0, 0) := funext h
      rw [e]
      exact tPassP_zero hS (needT_le' C g.1 i) _
    have hd : 2 ≤ g.1.d i := GroupIso.W13G7.two_le_of_largeCl hf.inv
      (GroupIso.W13G7.pos_of_not_zeroN hf.inv hf.nz hi) (hf.exit2 i hi)
    by_cases h1 : (dS k).1 = 0
    · have h2 : (dS k).2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
      obtain ⟨σ, hσ⟩ := exists_move_dual (g := g) (hirr i hi) hd hρ h2
      refine ⟨k, σ, fun he => hσ ?_⟩
      have := congrArg Prod.snd he
      simpa only [actV, rho_invT] using this
    · obtain ⟨σ, hσ⟩ := exists_move_dual (g := g) (hirr i hi) hd hρ h1
      refine ⟨k, σ, fun he => hσ ?_⟩
      have := congrArg Prod.fst he
      simpa only [actV, rho_invT] using this
  have hfac : GroupIso.W12T.ArgFactorAt R g i := fun ρ' hρ' σ τ he => hf.args ρ' hρ' σ τ he i hi
  obtain ⟨hcore, hgrp⟩ := cosP_spec hg hC hρ hi hirr hS halg
    (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h) hfac hV hmove
  -- the operators and the observations
  set X : Fin 3 → Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p) :=
    fun k => decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
      (opBLc C g.1 i g.1.x (triK S k).1 []) with hXdef
  have hX : ∀ k, X k * N₀ = con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) (dS k).1 :=
    fun k => by rw [hdS, dTri_triK]; exact opBLc_nil hg hi hS g.1.x _
  have hobs : obsS C g i g.1.x S = fun k => pv (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dS k) *
      X k * pv (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dS k) * N₀ := by
    funext k
    have hv : Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
        (dmP g.1.field.p (g.1.d i) (triK S k)) := by rw [← dTri_triK]; exact hV k
    rw [obsS, obsD_eq hg hi hS _ _ _ hv, hdS, dTri_triK]
  refine ⟨⟨fun g' h => by simp [badI] at h, fun _ => hcore⟩, fun _ pl hpl => Or.inr (Or.inl ?_)⟩
  obtain ⟨-, hne, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  have hne' : (cosP alg2 C g.1 i S).2.1 ≠ [] := fun h => hne (by
    show (cosP alg2 C g.1 i S).2.1.length = 0
    rw [h]; rfl)
  -- the dimensions
  obtain ⟨i', hi', hne'', hpi'⟩ := exists_other_pair hm hi hpi
  obtain ⟨hdj, hdl⟩ := dims_eq hi hi' hne'' (dim_eq_of_setting hS)
    (dim_eq_of_setting (hSall i' hi' hpi'))
  have hmin : minDim g = g.1.d i := min3_eq hi hdj hdl
  refine ⟨?_, othJ i, GroupIso.W16Jz.othJ_lt' i, fun j hj => ?_⟩
  · show ((cosP alg2 C g.1 i S).2.1).length ≤ _
    rw [hmin]
    exact cosP_len alg2 C g.1 i S
  · have hj' : j < (cosP alg2 C g.1 i S).2.1.length := by
      have := hj
      simp only [GroupIso.W11DeepT.planT] at this
      exact this
    show GroupIso.W14G7P.NatSmall C g (GroupIso.ThreeTensor.TTI.plQ g
      (GroupIso.W11DeepT.planT g (cosP alg2 C g.1 i S).2.1 (cosP alg2 C g.1 i S).2.2) j) (othJ i)
    rw [(GroupIso.W11DeepT.planT_getD hj').1]
    have hcov := hcore.cover rfl
    obtain ⟨σ, hσ, hσH⟩ := hcov.reps _ (GroupIso.W11DeepT.getD_mem hj')
    refine hns _ ρ hρ dS hfail X hX _ hcov.perms (fun σ' => ?_) _ σ hσ hσH
    rw [hgrp hne' σ', hobs]

end GroupIso.W19Paired
