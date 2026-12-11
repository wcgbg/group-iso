import GroupIso.ThreeTensor.TTI2.Deep.W19KerR.DegTwo
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.DComp
import GroupIso.ThreeTensor.Alg3.W19KerR.FpIns

/-!
# The translations of `R` lie in the pairing submodule: the glue

The argument of "The restriction of `c` to `R`" in the proof of `tensor:affine-normalization`
(`tensor:restriction-c-r`), on the calls of a run, from its two steps:

1. `kerR_degTwo` (`tensor:restriction-c-r`): the composition factors of the conjugation module of the
   original spaces on which the kernel on the arguments acts trivially occur in degree at most two
   for the selected classical product (proved on calls listing three modules, `deg2M_not_six`;
   on calls listing six, `kerR_degTwo_six`, proved since wave 20 from `orig_layers`, `tensor:restriction-c-r`, which is proved from the two readings of `thm:large-component`, on the original
   spaces, `W20KerR.orig_blocks` (proved in wave 21), and on the arguments,
   `W20KerR.arg_natural` (proved));
2. `fp_insertion` (`tensor:restriction-c-r`): `tensor:insertion-support` (ii) over `F_p` for the
   cover of the explicit central product of `W11Deep.g6_cover` acting on `Z = V_0 ⊗ V_1 ⊗ V_2`.

`kerR_insertion_glue` is the statement of `W18KerR.kerR_insertion`. Proof: the composition
factors of `E` for the preimage `D̂` of the selected classical product refine those for `H`
(`sq_refine`), which are isomorphic to composition factors of the conjugation module
(hypothesis), on which the kernel acts trivially since it acts trivially on `Z`; so they occur in
degree at most two (`kerR_degTwo`, `sub_transport`, `deg2M_of_sqIso`), also for the cover
(`deg2M_of_rel`, `occursDeg2Fp_of_deg2M`, with the prime-field duals of `isNatFp_slot`), and
`fp_insertion` gives `E ≤ J(Z)`, the pairing submodule of the cover (`W12Cubic.mem_jSpan_iff`,
`W5Cubic.pairingSub_eq_of_rel`).
-/

namespace GroupIso.W19KerR

open Matrix GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W9Cubic
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (OrigInv origSum)
open GroupIso.W18KerR (origConj OrigEnd zRep)
open GroupIso.W12Cubic (Dh ΨI ΨI_L cMat cMat_mulVec mem_jSpan_iff)
open GroupIso.W5Cubic (mRep pairingSub_eq_of_rel mat_ext)
open GroupIso.MatrixGroup (liftGroup)
open scoped TensorProduct

/-- **The translations of the kernel on the composition factors of the original spaces lie in
`J(Z)`: the glue** (`tensor:restriction-c-r`). The statement of `W18KerR.kerR_insertion`, proved from
`kerR_degTwo` and `fp_insertion`. -/
theorem kerR_insertion_glue : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → (Initialized f → ¬ ZeroN f → origDim f = 2 * origSum f) →
    GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∀ E : Submodule (ZMod (pOf f)) (Fin f.1.D → ZMod (pOf f)),
        (∀ g, ∀ x ∈ E, zRep f ρ g x ∈ E) →
        (∀ N P : Submodule (ZMod (pOf f)) (Fin f.1.D → ZMod (pOf f)), N ≤ E →
          IsSimpleSubquot (zRep f ρ) N P →
          ∃ N' P' : Submodule (ZMod (pOf f)) (OrigEnd f), IsSimpleSubquot (origConj f ρ) N' P' ∧
            SubquotIso (k := ZMod (pOf f)) (W' := OrigEnd f) (zRep f ρ) N P (origConj f ρ)
              N' P') →
        E ≤ GroupIso.W10Deep.jSpan C f := by
  obtain ⟨C₂, hdeg⟩ := kerR_degTwo
  refine ⟨max C₂ GroupIso.W9Deep.lcC1, fun C hC R f hf horig heq hkI hi hz hirr hprim hs h5 hnp
    hex => ?_⟩
  intro _ ρ hρ E hE hcf
  have hC₂ : C₂ ≤ C := le_trans (le_max_left _ _) hC
  have hC₁ : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_right _ _) hC
  obtain ⟨cp, hcp, hst, j, b, e, hDC, hCD⟩ :=
    GroupIso.W11Deep.g6_cover hf hC₁ hi hirr hprim hex hnp ρ hρ
  set p := f.1.field.p
  set Ψ := ΨI (F := ZMod p) f.1 hf.shape with hΨ
  set D := Dh C f ρ with hD
  -- the cover matrices on the three arguments
  let N : ∀ k : Fin 3, cp.Cover →* Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod p) :=
    fun k => cMat p cp (j k) (b k) (e k)
  have hN : ∀ (k : Fin 3) x v, e k (N k x *ᵥ v) = Deg2.Alg.natActD cp (j k) (b k) x *ᵥ e k v :=
    fun k => cMat_mulVec p cp (j k) (b k) (e k)
  -- related elements of `H` and of the cover
  let Rl : f.1.H → cp.Cover → Prop := fun h x =>
    ∀ (k : Fin 3) v, e k (ρ k h *ᵥ v) = Deg2.Alg.natActD cp (j k) (b k) x *ᵥ e k v
  have hrel : ∀ h x, Rl h x → ∀ k : Fin 3, ρ k h = N k x := by
    intro h x hR k
    apply mat_ext
    intro v
    apply (e k).injective
    rw [hR k v, hN k x v]
  have hDC' : ∀ g : D, ∃ x, Rl g x := fun g => hDC g.1 g.2
  have hCD' : ∀ x, ∃ g : D, Rl g x := fun x => by
    obtain ⟨h, hh, hR⟩ := hCD x
    exact ⟨⟨h, hh⟩, hR⟩
  -- the actions on `V_0 ⊗ V_1 ⊗ V_2`
  set TH := cubeRep (mRep (ρ 0)) (mRep (ρ 1)) (mRep (ρ 2)) with hTH
  set T' := cubeRep (mRep (N 0)) (mRep (N 1)) (mRep (N 2)) with hT'
  have hΨL : ∀ h w, Ψ (f.1.L ρ h *ᵥ w) = TH h (Ψ w) := fun h w => ΨI_L hf.shape ρ h w
  have hact : ∀ h x, Rl h x → TH h = T' x := by
    intro h x hR
    have e0 : mRep (ρ 0) h = mRep (N 0) x := by
      show Matrix.toLinAlgEquiv' (ρ 0 h) = Matrix.toLinAlgEquiv' (N 0 x)
      exact congrArg _ (hrel h x hR 0)
    have e1 : mRep (ρ 1) h = mRep (N 1) x := by
      show Matrix.toLinAlgEquiv' (ρ 1 h) = Matrix.toLinAlgEquiv' (N 1 x)
      exact congrArg _ (hrel h x hR 1)
    have e2 : mRep (ρ 2) h = mRep (N 2) x := by
      show Matrix.toLinAlgEquiv' (ρ 2 h) = Matrix.toLinAlgEquiv' (N 2 x)
      exact congrArg _ (hrel h x hR 2)
    show TensorProduct.map (mRep (ρ 0) h) (TensorProduct.map (mRep (ρ 1) h) (mRep (ρ 2) h)) =
      TensorProduct.map (mRep (N 0) x) (TensorProduct.map (mRep (N 1) x) (mRep (N 2) x))
    rw [e0, e1, e2]
  -- `J(Z)` is the pairing submodule of the cover
  have hJw := mem_jSpan_iff hf hC₁ hρ hirr
  have hJeq : pairingSub (mRep ((ρ 0).comp D.subtype)) (mRep ((ρ 1).comp D.subtype))
      (mRep ((ρ 2).comp D.subtype)) = pairingSub (mRep (N 0)) (mRep (N 1)) (mRep (N 2)) := by
    refine pairingSub_eq_of_rel _ _ _ _ _ _ (fun g => ?_) (fun x => ?_)
    · obtain ⟨x, hx⟩ := hDC' g
      refine ⟨x, ?_, ?_, ?_⟩
      · show Matrix.toLinAlgEquiv' (ρ 0 g) = Matrix.toLinAlgEquiv' (N 0 x)
        exact congrArg _ (hrel g x hx 0)
      · show Matrix.toLinAlgEquiv' (ρ 1 g) = Matrix.toLinAlgEquiv' (N 1 x)
        exact congrArg _ (hrel g x hx 1)
      · show Matrix.toLinAlgEquiv' (ρ 2 g) = Matrix.toLinAlgEquiv' (N 2 x)
        exact congrArg _ (hrel g x hx 2)
    · obtain ⟨g, hg⟩ := hCD' x
      refine ⟨g, ?_, ?_, ?_⟩
      · show Matrix.toLinAlgEquiv' (ρ 0 g) = Matrix.toLinAlgEquiv' (N 0 x)
        exact congrArg _ (hrel g x hg 0)
      · show Matrix.toLinAlgEquiv' (ρ 1 g) = Matrix.toLinAlgEquiv' (N 1 x)
        exact congrArg _ (hrel g x hg 1)
      · show Matrix.toLinAlgEquiv' (ρ 2 g) = Matrix.toLinAlgEquiv' (N 2 x)
        exact congrArg _ (hrel g x hg 2)
  -- the natural modules of the cover
  have hnat : ∀ k : Fin 3, Cited.IsNatFp cp (j k) (b k) (mRep (N k)) :=
    fun k => ⟨e k, fun x v => hN k x v⟩
  -- `Ψ(E)` and the action of `H` on it
  have hΨsymm : ∀ h t, Ψ.symm (TH h t) = zRep f ρ h (Ψ.symm t) := by
    intro h t
    apply Ψ.injective
    rw [LinearEquiv.apply_symm_apply, GroupIso.W18KerR.zRep_apply, hΨL,
      LinearEquiv.apply_symm_apply]
  have hEinv : Inv (fun h => TH h) (E.map Ψ.toLinearMap) := by
    rintro h _ ⟨w, hw, rfl⟩
    refine ⟨f.1.L ρ h *ᵥ w, hE h w hw, ?_⟩
    exact hΨL h w
  have hP : ∀ x, ∀ t ∈ E.map Ψ.toLinearMap, T' x t ∈ E.map Ψ.toLinearMap := by
    intro x t ht
    obtain ⟨g, hg⟩ := hCD' x
    rw [← hact g x hg]
    exact hEinv g t ht
  -- every composition factor of `Ψ(E)` for the cover occurs in degree at most two
  have hocc : ∀ Nn Q, Nn ≤ E.map Ψ.toLinearMap → IsSimpleSubquot T' Nn Q →
      Cited.OccursDeg2Fp cp [j 0, j 1, j 2] T' Nn Q := by
    intro Nn Q hNn hsq
    obtain ⟨hs', hne⟩ := (isq_iff _ _ _).1 hsq
    have hsB : SQ (fun g : D => TH g.1) Nn Q := by
      refine sq_of_rel (A := fun x => T' x) (fun g => ?_) (fun x => ?_) hs'
      · obtain ⟨x, hx⟩ := hDC' g
        exact ⟨x, hact g x hx⟩
      · obtain ⟨g, hg⟩ := hCD' x
        exact ⟨g, (hact g x hg).symm⟩
    obtain ⟨M, M', hsM, hneM, -, hME, X', Y', hM'Y', hX'M, hsX', hneX', hisoX'⟩ :=
      sq_refine (A := fun h => TH h) (B := fun g : D => TH g.1) (fun g => ⟨g.1, rfl⟩) ⊥
        (E.map Ψ.toLinearMap) (fun h x hx => by
          rw [(Submodule.mem_bot _).1 hx, map_zero]; exact Submodule.zero_mem _) hEinv
        Nn Q hsB hne bot_le hNn
    -- the `H`-composition factor `M/M'` in the coordinates of `Z`
    have hiso₀ := sqIso_of_equiv (A := fun h => TH h) (B := fun h => zRep f ρ h) Ψ.symm hΨsymm
      M M'
    have hsM₀ := hsM.of_sqIso hiso₀ (Submodule.map_mono hsM.le)
      (inv_map_equiv Ψ.symm hΨsymm hsM.invN) (inv_map_equiv Ψ.symm hΨsymm hsM.invP)
    have hneM₀ := ne_of_sqIso hsM hneM hiso₀
    have hM₀E : M.map Ψ.symm.toLinearMap ≤ E := by
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hME hm
      simpa using hw
    obtain ⟨N', P', hsqN', hisoN'⟩ := hcf _ _ hM₀E ((isq_iff _ _ _).2 ⟨hsM₀, hneM₀⟩)
    obtain ⟨hsN', -⟩ := (isq_iff _ _ _).1 hsqN'
    have hiso₁ : SQIso (fun h => TH h) M M' (fun h => origConj f ρ h) N' P' :=
      sqIso_trans hsM₀.le hiso₀ hisoN'
    -- transport the `D̂`-composition factor `X'/Y'` into the conjugation module
    obtain ⟨X'', Y'', -, -, hsX'', hisoX''⟩ :=
      sub_transport (A := fun h => TH h) (A' := fun h => origConj f ρ h) (fun g : D => g.1)
        hiso₁ hsN'.invP hsN'.le hsX' hM'Y' hX'M
    have hneX'' : X'' ≠ Y'' := ne_of_sqIso hsX' hneX' hisoX''
    -- the kernel on the arguments acts trivially
    have hK : ∀ h : f.1.H, (∀ k < 3, ρ k h = 1) → ∀ y ∈ X'', origConj f ρ h y - y ∈ Y'' := by
      intro h hh
      have hhD : h ∈ D := by
        show GroupIso.W10Deep.rhoJ ρ h ∈ liftGroup (GroupIso.W10Deep.GJ f.1)
          (GroupIso.W9Deep.dG C f.1)
        rw [GroupIso.W18KerC.rhoJ_eq_one hh]
        exact Subgroup.one_mem _
      have hm : ∀ k : ℕ, k < 3 → mRep (ρ k) h = 1 := by
        intro k hk
        show Matrix.toLinAlgEquiv' (ρ k h) = 1
        rw [hh k hk, map_one]
      have hTH1 : TH h = 1 := by
        show TensorProduct.map (mRep (ρ 0) h) (TensorProduct.map (mRep (ρ 1) h) (mRep (ρ 2) h)) =
          1
        rw [hm 0 (by norm_num), hm 1 (by norm_num), hm 2 (by norm_num)]
        simp only [Module.End.one_eq_id, TensorProduct.map_id]
      exact fix_of_sqIso (A := fun g : D => origConj f ρ g.1) (B := fun g : D => TH g.1)
        (g := ⟨h, hhD⟩) hsX''.invN (sqIso_symm hsX' hsX'' hisoX'') fun y _ => by
          show TH h y - y ∈ Y'
          rw [hTH1, one_apply_eq_self, sub_self]
          exact Submodule.zero_mem _
    have hdeg' := hdeg C hC₂ R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex ρ hρ X'' Y''
      ((isq_iff _ _ _).2 ⟨hsX'', hneX''⟩) hK
    -- occurrence in degree at most two for `D̂`, then for the cover
    have hdegN : Deg2M (d := fun k => f.1.d k) (argM C f ρ) (TH.comp D.subtype) Nn Q :=
      deg2M_of_sqIso (σ := TH.comp D.subtype) hsB (sqIso_trans hsX'.le hisoX' hisoX'')
        hsX''.le hdeg'
    have hdegC : Deg2M (d := fun k => f.1.d k) N T' Nn Q :=
      deg2M_of_rel (fun x g => Rl g.1 x) (fun x => (hCD' x).imp fun g hg => hg)
        (fun g => hDC' g) (fun x g hR => ⟨(hact g.1 x hR).symm, fun k => (hrel g.1 x hR k).symm⟩)
        hdegN
    refine occursDeg2Fp_of_deg2M (fun k d => ⟨j k, ?_, _, isNatFp_slot hcp (N k) (e k) (hN k) d⟩)
      hdegC
    fin_cases k <;> simp
  have key := fp_insertion hcp hst (hnat 0) (hnat 1) (hnat 2) _ hP hocc
  intro w hw
  rw [hJw, hJeq]
  exact key ⟨w, hw, rfl⟩

end GroupIso.W19KerR
