import GroupIso.ThreeTensor.TTI2.Deep.G1.Quot

/-!
# Steps T0–T4: listing the original spaces of a comparison

Not a section of the paper: a bookkeeping step for the recursive calls of Steps T1–T4 of
Algorithm `tensor:algorithm` (`tensor:tensor-reductions`). In `tensor:state` the group `H` acts on the
original spaces (`tensor:state`), and the progress of a restriction to a proper subgroup
(`tensor:tensor-reduction`(ii): `|H'| ≤ |H|/2`) is measured on them
(`tensor:recursive-call-bounds-proof`, `W3Deep.origCard`). A call lists the original spaces as modules `3, 4, 5`
once an argument has been replaced (`TTI2.CarriesOrig`). The restricted comparisons of Steps
T1–T4 keep the arguments, so they list the original spaces explicitly.

* `augI J`: the instance `J` with its original spaces listed as modules `3, 4, 5` (its arguments
  if `J` lists three modules, its modules `3, 4, 5` otherwise), with the same arguments, tensor
  module, vectors and translations. It is the layer comparison of Step G1 on the whole of `V₁`
  (`W4Deep.childInst` in the identity basis, with the whole box).
* `tinv_augC`, `tr_augC`, `carries_augC`: it satisfies the invariant, has the same transporter,
  and carries the original spaces of the comparison.
-/

namespace GroupIso.W11DeepT

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (childInst ParOK Phi child_valid tinv_childCall carries_childCall
  parOK_of_tinv TriK Tm Ed castL selL selT Supp selL_inj childBox D_root eG Tri mode_top
  Phi_L_top castL_injective childInst_d coff cdim Psp_eq_bot repOK_apply)
open GroupIso.GroupIsoSec.ModAlg (idMatL idMatL_dec)

/-- **The comparison with its original spaces listed**: the layer comparison of Step G1 on the
whole first argument, in the identity basis. -/
noncomputable def augI (J : QTMTInst) : QTMTInst :=
  childInst J 0 0 (J.d 0) (idMatL (J.d 0)) (idMatL (J.d 0))

/-- The call with its original spaces listed, with the same bookkeeping. -/
noncomputable def augC (g : CallSt) : CallSt := (augI g.1, g.2)

@[simp] theorem augI_field (J : QTMTInst) : (augI J).field = J.field := rfl
@[simp] theorem augI_m (J : QTMTInst) : (augI J).m = J.m := rfl
@[simp] theorem augI_gens (J : QTMTInst) : (augI J).gens = J.gens := rfl

theorem augI_d (J : QTMTInst) {i : ℕ} (hi : i < 3) : (augI J).d i = J.d i := by
  unfold augI
  rw [childInst_d _ _ _ _ _ _ hi]
  unfold cdim
  split_ifs with h
  · subst h; rfl
  · rfl

theorem grp_augC (g : CallSt) (m : ℕ) : grp (augC g) m = grp g m := rfl

theorem pOf_augC (g : CallSt) : pOf (augC g) = pOf g := rfl

section

variable {p : ℕ} [Fact p.Prime]

local notation "Mt[" n "] " A => decMat (decFp p) n n A

theorem hinvI (n : ℕ) : (Mt[n] (idMatL n)) * (Mt[n] (idMatL n)) = 1 := by
  rw [idMatL_dec, one_mul]

theorem triI {G : Type*} [Group G] (J : QTMTInst)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)) :
    TriK J 0 (idMatL (J.d 0)) (idMatL (J.d 0)) (hinvI (J.d 0)) ρ 0 :=
  fun _ _ _ hb _ => absurd hb (Nat.not_lt_zero _)

theorem Tm_id (J : QTMTInst) : Tm (p := p) J 0 (idMatL (J.d 0)) = 1 := by
  unfold Tm
  have : Ed (p := p) J 0 (idMatL (J.d 0)) = fun _ => 1 := by
    funext i
    rw [GroupIso.W4Deep.Ed_eq]
    split_ifs with h
    · subst h; exact idMatL_dec _
    · rfl
  rw [this]
  exact shapeMat_one _

/-- On the whole box in the identity basis, `Phi` is injective. -/
theorem phi_inj (J : QTMTInst) (hs : J.shape = rootShape) (hbox : J.d 0 + 0 ≤ J.d 0)
    (u : Fin J.D → ZMod p)
    (h : Phi (p := p) (idMatL (J.d 0)) (idMatL (J.d 0)) hs (by norm_num : 0 < 3) hbox u = 0) :
    u = 0 := by
  rw [GroupIso.W4Deep.Phi_apply, Tm_id, Matrix.one_mulVec] at h
  have hsupp : Supp (childBox (J := J) (k := 0) (off := 0) (mk := J.d 0)
      (B := idMatL (J.d 0)) (Bi := idMatL (J.d 0)) (by norm_num) hbox)
      (castL (p := p) (D_root hs) u) := by
    intro c hc
    exfalso
    have h0 : (c.1 : ℕ) < (childInst J 0 0 (J.d 0) (idMatL (J.d 0)) (idMatL (J.d 0))).d 0 := by
      rw [childInst_d _ _ _ _ _ _ (by norm_num)]; simp [cdim]
    have h1 : (c.2.1 : ℕ) < (childInst J 0 0 (J.d 0) (idMatL (J.d 0)) (idMatL (J.d 0))).d 1 := by
      rw [childInst_d _ _ _ _ _ _ (by norm_num)]; simp [cdim]
    have h2 : (c.2.2 : ℕ) < (childInst J 0 0 (J.d 0) (idMatL (J.d 0)) (idMatL (J.d 0))).d 2 := by
      rw [childInst_d _ _ _ _ _ _ (by norm_num)]; simp [cdim]
    refine hc (⟨c.1, h0⟩, ⟨c.2.1, h1⟩, ⟨c.2.2, h2⟩) ?_
    simp [selT, coff]
  exact castL_injective (D_root hs) ((selL_inj _ hsupp h).trans (map_zero _).symm)

/-- **The comparison with its original spaces listed is valid, with the same transporter.** -/
theorem augI_valid {J : QTMTInst} (hJ : ParOK J p) :
    (augI J).ValidOver (decFp p) 3 ∧
    ∀ ρ ch, J.RepOK (decFp p) ρ → J.CocycleOK (decFp p) ρ ch →
      ∀ ρ' ch', (augI J).RepOK (decFp p) ρ' → (augI J).CocycleOK (decFp p) ρ' ch' →
        ∀ σ, σ ∈ (augI J).Trans (decFp p) ρ' ch' ↔ σ ∈ J.Trans (decFp p) ρ ch := by
  have hp : J.field.p = p := by rw [hJ.field]; rfl
  have hbox : J.d 0 + 0 ≤ J.d 0 := le_rfl
  have hmode : 0 + J.d 0 = J.d 0 := zero_add _
  obtain ⟨hv, htr⟩ := child_valid (p := p) (J := J) (k := 0) (off := 0) (mk := J.d 0)
    (B := idMatL (J.d 0)) (Bi := idMatL (J.d 0)) hJ (by norm_num) hbox (mode_top hmode)
    (hinvI _) (fun ρ _ => triI J ρ)
    (fun ρ hρ g u _ => Phi_L_top hp hJ.shape (by norm_num) hbox hmode (hinvI _) (triI J ρ) g u)
  refine ⟨hv, fun ρ ch hρ hch ρ' ch' hρ' hch' σ => ?_⟩
  refine (htr ρ ch hρ hch ρ' ch' hρ' hch' σ).trans ?_
  have hPJ := Psp_eq_bot hJ.P_nil p
  constructor
  · rintro ⟨h, rfl, h0⟩
    refine ⟨h, rfl, ?_⟩
    rw [hPJ, Submodule.mem_bot]
    exact phi_inj J hJ.shape hbox _ h0
  · rintro ⟨h, rfl, h0⟩
    refine ⟨h, rfl, ?_⟩
    rw [hPJ, Submodule.mem_bot] at h0
    rw [h0, map_zero]

end

variable {R : TRoot} {g : CallSt}

/-- **The comparison with its original spaces listed satisfies the invariant.** -/
theorem tinv_augC (hg : TInv R g) (hi : Initialized g) : TInv R (augC g) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  exact tinv_childCall hg hi (augI_valid (parOK_of_tinv hg)).1 rfl hg.ok.2 rfl rfl hg.gens_le
    hg.c_le le_rfl

theorem callOK_augC (hg : TInv R g) (hi : Initialized g) : CallOK R (augC g) :=
  (tinv_augC hg hi).ok

/-- **The comparison with its original spaces listed has the same transporter.** -/
theorem tr_augC (hg : TInv R g) : tr (augC g) R.m = tr g R.m := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hm : g.1.m = R.m := hg.ok.2
  have hv := hg.ok.1.2.2
  have hJ := parOK_of_tinv hg
  obtain ⟨hvA, htr⟩ := augI_valid hJ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm ⊢
  subst hm
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨ρ', hρ'⟩ := hvA.rep
  obtain ⟨ch', hch'⟩ := hvA.cocycle ρ' hρ'
  ext σ
  simp only [tr, pOf_augC]
  constructor
  · intro hσ ρ₁ ch₁ hρ₁ hch₁
    have := (htr ρ ch hρ hch ρ' ch' hρ' hch' σ).1 (hσ ρ' ch' hρ' hch')
    exact GroupIso.Deg2.Alg.trans_unique hv rfl hρ hρ₁ hch hch₁ ▸ this
  · intro hσ ρ₁ ch₁ hρ₁ hch₁
    have := (htr ρ ch hρ hch ρ' ch' hρ' hch' σ).2 (hσ ρ ch hρ hch)
    exact GroupIso.Deg2.Alg.trans_unique hvA rfl hρ' hρ₁ hch' hch₁ ▸ this

/-- **The comparison with its original spaces listed carries the original spaces of the
comparison.** -/
theorem carries_augC (hg : TInv R g) : CarriesOrig R g (augC g) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv := hg.ok.1.2.2
  have hm : g.1.m = R.m := hg.ok.2
  have hJ := parOK_of_tinv hg
  refine carries_childCall rfl rfl hv.reps_len (by rw [← hm]; exact le_rfl)
    fun ρ hρ i hi j hj σ hσ hσf => ?_
  have hj' : j < (instM g R.m).gens.length := hj
  have hσ' : PermRep (instM g R.m).m (instM g R.m).gens[j] σ := by
    rw [← List.getD_eq_getElem _ []]; exact hσ
  have hoi : origIdx g i < g.1.dims.length := by
    unfold origIdx; split_ifs <;> rcases hJ.mods with h | h <;> omega
  exact (repOK_apply (J := instM g R.m) (i := origIdx g i) hρ hv.reps_len hoi hj' hσ' _ rfl).symm

end GroupIso.W11DeepT
