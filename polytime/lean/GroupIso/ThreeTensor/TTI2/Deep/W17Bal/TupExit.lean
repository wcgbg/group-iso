import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupAlg
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Main

/-!
# The balanced one-pair pattern: the emptiness exit of the tuple tests

The first exit of the tuple tests in the balanced one-pair pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`: "test every tuple of at most three marks for each tensor. The existence of
a tuple without a sufficiently large field quotient is invariant under the group action and
pairing translations. If precisely one tensor has such a tuple, return emptiness"), on the
comparison `W9Deep.tCall C f` of a call `f` on which Step G7 runs, with unpaired argument `i`.

* `empty_pred`: if a property of tensors (as slices along `i`) is invariant under the action of
  `H` and under the pairing submodule `J(Z)`, and exactly one of the source and the target has it,
  the transporter is empty (the source is moved to the target by some `ρ_h` followed by a
  translation by the cocycle value `c(h) ∈ J(Z)`);
* `tupA_eq`: in the one-pair pattern, `tupA` is the tuple test `tupB` of the unpaired argument;
* `tupEmpty_ok`: if the tuple tests of the source and the target differ, emptiness meets
  `W16Pair.ExtOK` (the existence of a failing triple, `W17Bal.TFail`, is invariant:
  `W17Bal.tFail_act`, `W17Bal.tFail_addJ`; and the test decides it, `W17Bal.tupB_iff`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W11DeepT (locOf)
open GroupIso.W16Pair (ExtOut ExtOK pairB)
open GroupIso.W15Alt (emptyOut)

variable {R : TRoot} {C : ℕ} {f : CallSt}

section Gen

variable {g : CallSt} (hg : TInv R g) (hC : lcC1 ≤ C) [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  {i : ℕ} (hi : i < 3) (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false)
include hg hC hρ hirr hi hpo

/-- **An invariant property held by exactly one tensor gives emptiness**: if `P` is invariant
under the action and under the pairing submodule, and exactly one of the source and the target
has it, the transporter is empty. -/
theorem empty_pred
    (P : Ten (ZMod g.1.field.p) (g.1.d i) (g.1.d (othJ i)) (g.1.d (othL i)) → Prop)
    (hact : ∀ h X, P (act (ρ i) (ρ (othJ i)) (ρ (othL i)) h X) ↔ P X)
    (hJ : ∀ X j, InJ (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ) j → (P (X + j) ↔ P X))
    (hxy : ¬ (P (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) ↔
      P (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y))))
    (hcJ : ∀ ρ', g.1.RepOK (decFp g.1.field.p) ρ' → ∀ ch, g.1.CocycleOK (decFp g.1.field.p) ρ' ch →
      ∀ h, ch h ∈ jSpan C g) :
    PostT R g none := by
  have hjs := mem_jSpan_iff hg hC hρ hirr hi hpo
  have hL : ∀ h u, slcN g.1.d i (g.1.L ρ h *ᵥ u) =
      act (ρ i) (ρ (othJ i)) (ρ (othL i)) h (slcN g.1.d i u) :=
    fun h u => slcN_L hg.shape hi ρ h u
  have hm : g.1.m = R.m := hg.ok.2
  refine ⟨fun σ _ hσ => ?_, fun w gs h => by simp at h⟩
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨h, -, he⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
  have hcJ' := (hjs (ch h)).1 (hcJ ρ hρ ch hch h)
  apply hxy
  rw [← he, slcN_add, hJ _ _ hcJ', hL, hact]

end Gen

/-- In the one-pair pattern with unpaired argument `i`, `tupA` is the tuple test of `i`. -/
theorem tupA_eq {I : QTMTInst} {i : ℕ} (hi : i < 3) (hpi : pairB C I i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C I i' = false) (t : FVec) :
    tupA C I t = tupB C I i t := by
  interval_cases i
  · simp [tupA, hpi]
  · simp [tupA, hpi, hpo 0 (by norm_num) (by norm_num)]
  · simp [tupA, hpo 0 (by norm_num) (by norm_num), hpo 1 (by norm_num) (by norm_num)]

/-- Emptiness meets `W16Pair.ExtOK` when the transporter is empty. -/
theorem emptyExt_of_post (hE : PostT R (tCall C f) none) : ExtOK R C f emptyExt := by
  refine ⟨fun o ho => ?_, fun h => by simp [emptyExt] at h⟩
  simp only [emptyExt, Option.some.injEq] at ho
  subst ho
  refine ⟨⟨fun g' h' => by simp [emptyOut] at h', fun _ => ⟨fun a' ha => ?_,
    fun h' => by simp [emptyOut] at h', fun h' => by simp [emptyOut] at h'⟩⟩,
    fun _ pl hpl => by simp [emptyOut, locOf] at hpl⟩
  simp only [emptyOut, Option.some.injEq] at ha
  exact ha ▸ hE

/-- **Exactly one tensor has a failing triple**: emptiness (`tensor:affine-reduction`). -/
theorem tupEmpty_ok (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C (tCall C f).1 i' = false)
    (hne : tupB C (tCall C f).1 i (tCall C f).1.x ≠ tupB C (tCall C f).1 i (tCall C f).1.y) :
    ExtOK R C f emptyExt := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup hC hf hpi
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  refine emptyExt_of_post (empty_pred hg hC hρ hirr hi hpo
    (TFail (Dh C (tCall C f) ρ) (ρ (othJ i))
      (vmat (decVec (decFp (tCall C f).1.field.p)
        ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
      (needT C (tCall C f).1 i))
    (fun h X => tFail_act hS h X) (fun X j hj => tFail_addJ hS hj) ?_
    (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h))
  rw [← tupB_iff hg hC hρ hi hirr hS, ← tupB_iff hg hC hρ hi hirr hS]
  revert hne
  cases tupB C (tCall C f).1 i (tCall C f).1.x <;>
    cases tupB C (tCall C f).1 i (tCall C f).1.y <;> simp

end GroupIso.W17Bal
