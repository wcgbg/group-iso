import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerG45

/-!
# The action through the original spaces: Step G6 and the tensor reductions

* `kerI_tCall`: the translated comparison of Step G6 (`W9Deep.tCall`, `(tensor:origin-update)`,
  `tensor:G6`) preserves the invariant `KerI`: its translations `c_h + b - ρ_h(b)` vanish
  with `c_h` on the elements acting trivially on `Z`.
* `kerI_ordinary`: an ordinary comparison with the frame of a call (the input of the tensor
  reductions, `tensor:G7`) has the invariant when the call has.
* `kerOut_tStep`: the children of the tensor reductions (`W11DeepT.tStep`: the restricted
  comparisons `(tensor:restricted-call)` with the original spaces listed, `W11DeepT.qT`, and the
  trivial fibres) carry the invariant (`tensor:the-tensor-reductions`).
-/

namespace GroupIso.W13Glue

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt Book grp tr pOf instM rep_unique cocycle_unique)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep
open GroupIso.GroupIsoSec.ModAlg (idMatL)
open GroupIso.W5Deep (rCall tinv_rCall)
open GroupIso.W11DeepT (TCore CoreOK CoverOK tStep fibT locOf locT qT planT augC augI Ordinary
  zeroT)

variable {R : TRoot}

/-! ### Step G6 -/

/-- **The translated comparison of Step G6 preserves the invariant.** -/
theorem kerI_tCall {f : CallSt} (hf : TInv R f) (hk : KerI f) (C : ℕ) :
    KerI (GroupIso.W9Deep.tCall C f) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hdeg : f.1.field.deg = 1 := by rw [hf.ok.1.2.1]; rfl
  show ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)),
    (GroupIso.W9Deep.tInst f.1 (GroupIso.W9Deep.bVec C f.1)).RepOK (decFp (pOf f)) ρ →
    ∀ ch, (GroupIso.W9Deep.tInst f.1 (GroupIso.W9Deep.bVec C f.1)).CocycleOK (decFp (pOf f)) ρ ch →
    ∀ κ : f.1.H, (∀ i < 3, ρ (origIdx f i) κ = 1) →
      (∀ k < 3, ρ k κ = 1) ∧
        ch κ ∈ (GroupIso.W9Deep.tInst f.1 (GroupIso.W9Deep.bVec C f.1)).Psp (decFp (pOf f))
  intro ρ hρ ch hch κ hκ
  obtain ⟨ch0, hch0⟩ := hv.cocycle ρ hρ
  obtain ⟨h1, h2⟩ := hk ρ hρ ch0 hch0 κ hκ
  refine ⟨h1, ?_⟩
  set b := GroupIso.W9Deep.bVec C f.1
  have hch1 := GroupIso.W9Deep.cocycleOK_tInst hv rfl hρ hch0 hf.P_nil b
  have hvb := GroupIso.W9Deep.tInst_valid hv rfl hf.P_nil hdeg b
  have e := cocycle_unique hvb rfl hρ hch hch1 κ
  have hL : f.1.L ρ κ = 1 := L_eq_one hf.shape h1
  have hr : ch0 κ + decVec (decFp (pOf f)) f.1.D b - f.1.L ρ κ *ᵥ decVec (decFp (pOf f)) f.1.D b ∈
      (GroupIso.W9Deep.tInst f.1 b).Psp (decFp (pOf f)) := by
    rw [hL, Matrix.one_mulVec, add_sub_cancel_right, GroupIso.W9Deep.Psp_tInst (p := pOf f) hf.P_nil b]
    rw [GroupIso.W4Deep.Psp_eq_bot hf.P_nil] at h2
    exact h2
  exact (Submodule.sub_mem_iff_left _ hr).1 e

/-! ### Ordinary comparisons -/

/-- **An ordinary comparison with the frame of a call has the invariant**: it has the group and
the representations of the call, and its translation lifts lie in `P` since the listed translations
vanish. -/
theorem kerI_ordinary {g g' : CallSt} (hg : TInv R g) (hfr : GroupIso.W12Glue.SameFrame g g')
    (hg' : TInv R g') (hord : Ordinary g') (hk : KerI g) : KerI g' := by
  obtain ⟨N, c, x, y, rfl⟩ := hfr
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv := hg.ok.1.2.2
  have hv' := hg'.ok.1.2.2
  intro ρ hρ ch hch κ hκ
  obtain ⟨ch0, hch0⟩ := hv.cocycle ρ hρ
  obtain ⟨h1, -⟩ := hk ρ hρ ch0 hch0 κ hκ
  refine ⟨h1, ?_⟩
  have h0 : ({ g.1 with N := N, c := c, x := x, y := y } : QTMTInst).CocycleOK
      (decFp (pOf g)) ρ 0 := by
    refine ⟨fun _ => Submodule.zero_mem _, fun a b => by simp, fun j hj σ hσ => ?_⟩
    have hz := hord j hj
    simp only [Pi.zero_apply, zero_sub, neg_mem_iff]
    rw [hz]
    exact Submodule.zero_mem _
  have e := cocycle_unique hv' rfl hρ hch h0 κ
  simpa using e

/-! ### The tensor reductions -/

/-- **The comparison with its original spaces listed preserves the invariant.** -/
theorem kerI_augC {g : CallSt} (hg : TInv R g) (hk : KerI g) : KerI (augC g) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hbox : g.1.d 0 + 0 ≤ g.1.d 0 := le_rfl
  have hmode : 0 + g.1.d 0 = g.1.d 0 := zero_add _
  exact kerI_childInst (J := g.1) (k := 0) (off := 0) (mk := g.1.d 0) (l := 0)
    (B := idMatL (g.1.d 0)) (Bi := idMatL (g.1.d 0)) (parOK_of_tinv hg) (by norm_num) hbox
    (mode_top hmode) (GroupIso.W11DeepT.hinvI _) (fun ρ _ => GroupIso.W11DeepT.triI g.1 ρ)
    (fun ρ hρ h u _ => Phi_L_top rfl hg.shape (by norm_num) hbox hmode
      (GroupIso.W11DeepT.hinvI _) (GroupIso.W11DeepT.triI g.1 ρ) h u)
    g.2 g.2 (kerI_frame rfl hk)

/-- **The restricted comparisons of the tensor reductions preserve the invariant.** -/
theorem kerI_qT {g : CallSt} (hg : TInv R g) {us gs : List (List ℕ)}
    (hc : CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us) (hk : KerI g) : KerI (qT g gs u) := by
  obtain ⟨u', hu', huH⟩ := hc.reps u hu
  exact kerI_augC (tinv_rCall hg hu' huH hc.perms hc.gsH hc.len)
    (kerI_rCall hg hu' huH hc.perms hc.gsH hk)

/-- **The children of the tensor reductions carry the invariant** (`tensor:the-tensor-reductions`, `tensor:tensor-reductions`): the restricted comparisons of a family of candidate cosets, and the trivial fibres. -/
theorem kerOut_tStep {g : CallSt} {core : CallSt → TCore} (hg : TInv R g) (hk : KerI g)
    (hcore : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
      CoreOK R g (core g)) :
    KerOut R fibT g (tStep core g) := by
  intro pl hpl
  refine ⟨fun j hj => ?_, fun j _ a gs _ => kerI_fibT _⟩
  rcases e : zeroT g with _ | a
  swap
  · simp [tStep, e] at hpl
  obtain ⟨hx, hy⟩ := GroupIso.W11DeepT.zeroT_none hg e
  have ho := hcore hx hy
  simp only [tStep, e, Option.elim_none, locOf] at hpl
  rcases e1 : (core g).1 with _ | a
  swap
  · simp [e1] at hpl
  simp only [e1, Option.elim_none] at hpl
  have hc := ho.cover e1
  by_cases h0 : (core g).2.1.length = 0
  · rw [GroupIso.W11DeepT.locT_nil h0] at hpl; simp at hpl
  rw [GroupIso.W11DeepT.locT_cons h0] at hpl
  simp only [Option.some.injEq] at hpl
  subst hpl
  have hj' : j < (core g).2.1.length := by simpa [planT] using hj
  rw [(GroupIso.W11DeepT.planT_getD hj').1]
  exact kerI_qT hg hc (GroupIso.W11DeepT.getD_mem hj') hk

end GroupIso.W13Glue
