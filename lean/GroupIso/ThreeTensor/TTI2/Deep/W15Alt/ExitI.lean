import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Valid
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Steps

/-!
# Step G7: exit (i) of `tensor:affine-direct-exits`(i) (`tensor:affine-direct-exits`, proof of `tensor:affine-direct-exits`): "If `δ_s ∈ J(Z)` for
every `s ∈ S_H`, the complete comparison is computable by the degree-2 algorithm, giving exit (a)
of Step G7." With `δ_h = α_h(x) - x` (a cocycle) and `w = y - x`: if `w ∉ J(Z)` the answer is
empty; otherwise the transporter is `{h : δ_h = w}`, the transporter of the comparison inside
`J(Z)` with translations `δ`, source `0` and target `w` (`callI`).

* `decVec_deltaL`: the listed `δ_s` decode to `ρ_s(x) + ĉ_s - x`;
* `deltaL_mem`: if the test (i) holds, every listed `δ_s` lies in `J(Z)`;
* `tinv_callI`, `tr_callI`: `callI g` satisfies the invariant and has the transporter of `g`;
* `callI_lifts`, `callI_pts`: its translation lifts and its points lie in `J(Z)` (the hypotheses of
  `jz_transporter`);
* `exitI_empty`: if the test (i) holds and `w ∉ J(Z)`, the transporter of `g` is empty.

Not a numbered environment; all proved.
-/

namespace GroupIso.W15Alt

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr pOf instM L_mul L_one)
open GroupIso.Deg2.Alg2 (affSub parQ QRel xlen_eq' decVec_affSub wf_affSub)
open GroupIso.Deg2.Alg2.FpA (vecAddP vecNegP normVecP decVec_vecAddP decVec_vecNegP
  wellFormed_vecAddP getD_map_range)
open GroupIso.ThreeTensor.TTI (TRoot PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (gData gData_rel jBasis zeroZ tCall tinv_tCall Nsp_tInst)
open GroupIso.W10Deep (jSpan cocycle_mem_of_gens)
open GroupIso.W12G7 (withPts G7Hyp)

variable {R : TRoot}

/-! ### The listed values `δ_s` -/

section Delta

variable {g : CallSt} (hg : TInv R g)
include hg

/-- **The listed `δ_s` decode to `ρ_s(x) + ĉ_s - x`** (`tensor:affine-direct-exits`). -/
theorem decVec_deltaL
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {ch : g.1.H → Fin g.1.D → ZMod (pOf g)}
    (hch : g.1.CocycleOK (decFp (pOf g)) ρ ch) (j : ℕ) (hj : j < g.1.gens.length)
    (σ : Equiv.Perm (Fin g.1.m)) (hσ : PermRep g.1.m g.1.gens[j] σ) :
    decVec (decFp (pOf g)) g.1.D ((deltaL g.1).getD j []) =
      g.1.L ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ
          decVec (decFp (pOf g)) g.1.D g.1.x +
        ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
          decVec (decFp (pOf g)) g.1.D g.1.x := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hPb : g.1.Psp (decFp (pOf g)) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hg.P_nil _
  have hrel := gData_rel hv rfl hρ hch hj hσ
  have hdc := hrel.2.2
  rw [hPb, Submodule.mem_bot, sub_eq_zero] at hdc
  have hj' : j < (deltaL g.1).length := by simpa [deltaL] using hj
  rw [deltaL, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
    decVec_affSub hv rfl hrel.1, hdc]

/-- The listed `δ_s` are well formed. -/
theorem wf_deltaL : ∀ v ∈ deltaL g.1, WellFormedVec (pOf g) 1 g.1.D v := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  intro v hvm
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hvm
  exact wf_affSub hv rfl _ _ _

/-- `w = y - x`. -/
theorem decVec_wVec : decVec (decFp (pOf g)) g.1.D (wVec g.1) =
    decVec (decFp (pOf g)) g.1.D g.1.y - decVec (decFp (pOf g)) g.1.D g.1.x := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  rw [wVec, xlen_eq' hv, decVec_vecAddP, decVec_vecNegP, sub_eq_add_neg]

theorem wf_wVec : WellFormedVec (pOf g) 1 g.1.D (wVec g.1) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  rw [wVec, xlen_eq' hv]; exact wellFormed_vecAddP _ _ _

theorem decVec_zeroZ : decVec (decFp (pOf g)) g.1.D (zeroZ g.1) = 0 := by
  funext z
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hz : (z : ℕ) < g.1.x.length := by rw [xlen_eq' hv]; exact z.2
  simp only [decVec, zeroZ, getD_map_range _ _ hz, Pi.zero_apply]
  simp [decFp]

theorem wf_zeroZ : WellFormedVec (pOf g) 1 g.1.D (zeroZ g.1) := by
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  refine ⟨by simp [zeroZ, xlen_eq' hv], fun e he => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by simp at ha; subst ha; exact hg.ok.1.1.pos⟩

end Delta

/-! ### Exit (i) at a call with `N = Z` and an invariant `J(Z)` containing the translations -/

section Call

variable {C : ℕ} {g : CallSt} (hg : TInv R g) (hN : g.1.Nsp (decFp (pOf g)) = ⊤)
include hg

/-- Membership in `J(Z)` by the listed basis. -/
theorem memSpan_jz (v : FVec) :
    FpLA.memSpan g.1.field.p g.1.x.length (jBasis C g.1) v = true ↔
      decVec (decFp (pOf g)) g.1.D v ∈ jz C g := by
  have : Fact g.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hD : g.1.x.length = g.1.D := xlen_eq' hg.ok.1.2.2
  rw [hD]
  exact FpLA.memSpan_iff _ _ _

/-- **If the test (i) holds, every listed `δ_s` lies in `J(Z)`.** -/
theorem deltaL_mem (h1 : exitIB C g.1 = true) (j : ℕ) (hj : j < g.1.gens.length) :
    decVec (decFp (pOf g)) g.1.D ((deltaL g.1).getD j []) ∈ jz C g := by
  have hj' : j < (deltaL g.1).length := by simpa [deltaL] using hj
  rw [List.getD_eq_getElem _ _ hj']
  exact (memSpan_jz hg _).1 (List.all_eq_true.1 h1 _ (List.getElem_mem hj'))

include hN

/-- The translation lift of `callI`: `h ↦ ρ_h(x) + ĉ_h - x`. -/
theorem cocycleOK_callI
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {ch : g.1.H → Fin g.1.D → ZMod (pOf g)}
    (hch : g.1.CocycleOK (decFp (pOf g)) ρ ch) :
    (callI g).1.CocycleOK (decFp (pOf g)) ρ
      (fun h => g.1.L ρ h *ᵥ decVec (decFp (pOf g)) g.1.D g.1.x + ch h -
        decVec (decFp (pOf g)) g.1.D g.1.x) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  exact cocycleOK_shift (g := g) rfl hg.P_nil hN hch _
    (fun j hj σ hσ => decVec_deltaL hg hρ hch j hj σ hσ)

/-- **`callI` satisfies the invariant.** -/
theorem tinv_callI : TInv R (callI g) := by
  refine tinv_withPts hg hN (wf_deltaL hg) (wf_zeroZ hg) (wf_wVec hg) ?_ ?_
  · simpa [deltaL] using hg.gens_le
  · intro ρ hρ
    obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
    exact ⟨_, cocycleOK_callI hg hN hρ hch⟩

/-- **`callI` has the transporter of the call** (`tensor:affine-direct-exits`: `{h : δ_h = w}`). -/
theorem tr_callI : tr (callI g) R.m = tr g R.m := by
  have hm : g.1.m = R.m := hg.ok.2
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  rw [← hm]
  ext σ
  have e1 := mem_tr_iff (tinv_callI hg hN) (ρ := ρ) hρ (cocycleOK_callI hg hN hρ hch) σ
  have e2 := mem_tr_iff hg hρ hch σ
  refine e1.trans (Iff.trans ?_ e2.symm)
  show (∃ h : g.1.H, h.1 = σ ∧ g.1.L ρ h *ᵥ decVec (decFp (pOf g)) g.1.D (zeroZ g.1) +
      (g.1.L ρ h *ᵥ decVec (decFp (pOf g)) g.1.D g.1.x + ch h -
        decVec (decFp (pOf g)) g.1.D g.1.x) =
      decVec (decFp (pOf g)) g.1.D (wVec g.1)) ↔ _
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [decVec_zeroZ hg, mulVec_zero, zero_add, decVec_wVec hg]
  exact sub_left_inj

variable (hJ : ∀ ρ, g.1.RepOK (decFp (pOf g)) ρ → ∀ h,
  (jz C g).map (Matrix.toLin' (g.1.L ρ h)) ≤ jz C g)
include hJ

omit hN in
/-- **The translation lifts of `callI` lie in `J(Z)`** when the test (i) holds (`tensor:affine-direct-exits`: the cocycle identity and the invariance of `J(Z)` extend the generator test to all
of `H`). -/
theorem callI_lifts (h1 : exitIB C g.1 = true) :
    ∀ ρ, g.1.RepOK (decFp (pOf g)) ρ → ∀ ch,
      (callI g).1.CocycleOK (decFp (pOf g)) ρ ch → ∀ h, ch h ∈ jz C g := by
  intro ρ hρ ch hch h
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  exact cocycle_mem_of_gens (I := (callI g).1) (p := pOf g) rfl (jz C g)
    (fun h => hJ ρ hρ h) hch (GroupIso.W4Deep.Psp_eq_bot hg.P_nil _)
    (fun j hj => deltaL_mem hg h1 j hj) h

/-- **The empty case of exit (i)** (`tensor:affine-direct-exits`): if the test (i) holds and
`w = y - x ∉ J(Z)`, the transporter is empty. -/
theorem exitI_empty (h1 : exitIB C g.1 = true) (h2 : wInB C g.1 = false) :
    PostT R g none := by
  have hm : g.1.m = R.m := hg.ok.2
  refine ⟨fun σ _ hσ => ?_, fun w gs h => by simp at h⟩
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨h, -, he⟩ := (mem_tr_iff hg hρ hch σ).1 hσ
  have hmem := callI_lifts hg hJ h1 ρ hρ _ (cocycleOK_callI hg hN hρ hch) h
  have hw : decVec (decFp (pOf g)) g.1.D (wVec g.1) ∈ jz C g := by
    rw [decVec_wVec hg, ← he]
    exact hmem
  rw [wInB, (memSpan_jz hg _).2 hw] at h2
  exact absurd h2 (by simp)

end Call

end GroupIso.W15Alt
