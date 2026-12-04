import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Cat
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Schur
import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Arg
import GroupIso.ThreeTensor.TTI2.Deep.G6.W12Cubic.Coord

/-!
# The facts about the invariant pairings on the calls of Step G7

`JzFacts` (`TTI2/Deep/W16Jz/Valid.lean`) on a call `f` that has irreducible arguments, each
irreducible under the selected classical product `D` (`W13Cover.arg_D`, `tensor:pairing-map-its-parameters`:
"On each `A_i`, its action is the specified natural, dual, or Frobenius-twisted natural action"),
for `C ≥ W9Deep.lcC1`:

* `bInv_of`: `B_i` is preserved by `H` (`W10Deep.bSp_inv`, `tensor:pairing-map-its-parameters`);
* `span_bB`: in matrix coordinates, the span of the listed basis of `B_i` is the space of
  invariant pairings `W16Jz.pairSp` of `D̂ = W12Cubic.Dh` (`W12Cubic.mem_bSp_iff_Dh`);
* `eB_eq_finrank`, `eB_le`: `dim B_i ≤ dim V_j` (`W16Jz.finrank_pairSp_le`);
* `card_rhoB`: the image of `H` on `B_i` has at most `p^{2 dim B_i}` elements
  (`W16Jz.card_range_le`; `tensor:pairing-map-its-parameters`, `B_i` is a semilinear line).

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (bSp othJ othL lcC1)
open GroupIso.W10Deep (rhoJ GJ dG_normal rhoJ_mem dims3)
open GroupIso.W12Cubic (Dh mem_Dh mem_bSp_iff_Dh vmat vmat_kron)

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k)
include hf hC hρ hirr

omit hf hC hρ hirr in
theorem mul_eq_of_cols' {n e : ℕ} {K : Type*} [CommRing K] {A A' : Matrix (Fin n) (Fin n) K}
    {B : Matrix (Fin n) (Fin e) K} (h : ∀ c, A *ᵥ B.col c = A' *ᵥ B.col c) : A * B = A' * B := by
  ext z c
  have := congrFun (h c) z
  rw [← mul_col, ← mul_col] at this
  exact this

omit hf hC hρ hirr in
theorem othJ_lt' (i : ℕ) : othJ i < 3 := by unfold othJ; split_ifs <;> omega
omit hf hC hρ hirr in
theorem othL_lt' (i : ℕ) : othL i < 3 := by unfold othL; split_ifs <;> omega

/-- **`B_i` is preserved by `H`** (`tensor:pairing-map-its-parameters`). -/
theorem bInv_of : BInv ρ C := fun i h _ hη =>
  GroupIso.W10Deep.bSp_inv hf hC hρ hirr (othJ_lt' i) (othL_lt' i) h hη

omit hirr in
/-- `D̂` is normal in `H`. -/
theorem dh_normal : ∀ (h : f.1.H), ∀ δ ∈ Dh C f ρ, h⁻¹ * δ * h ∈ Dh C f ρ := by
  intro h δ hδ
  have hv := hf.ok.1.2.2
  have hxG := rhoJ_mem hρ hv.reps_len hv.perms (dims3 hf) h⁻¹
  have hn := dG_normal hf hC _ hxG _ hδ
  rw [mem_Dh, map_mul, map_mul, map_inv]
  rwa [map_inv, inv_inv] at hn

/-- **In matrix coordinates, `B_i` is the space of `D̂`-invariant pairings.** -/
theorem span_bB (i : ℕ) (η : Fin (nB f.1 i) → ZMod f.1.field.p) :
    η ∈ spanVecs (decFp f.1.field.p) (nB f.1 i) (bB C f.1 i) ↔
      vmat η ∈ pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i)) := by
  rw [bB, mem_bSp_iff_Dh hf hC hρ hirr (othJ_lt' i) (othL_lt' i), mem_pairSp]
  refine forall₂_congr fun h _ => ?_
  rw [← vmat_kron]
  exact ⟨fun e => by rw [e], fun e => vmat.injective e⟩

/-- `dim B_i` is the dimension of the invariant pairings. -/
theorem eB_eq_finrank (i : ℕ) :
    eB C f.1 i = finrank (ZMod f.1.field.p) (pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i))) := by
  have hli := FpLA.kernel_linearIndependent (p := f.1.field.p)
    (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i)).length (f.1.d (othJ i) * f.1.d (othL i))
    (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i))
  have h1 : finrank (ZMod f.1.field.p) (spanVecs (decFp f.1.field.p) (nB f.1 i) (bB C f.1 i)) =
      eB C f.1 i := by
    rw [spanVecs]
    have : {w | ∃ v ∈ bB C f.1 i, decVec (decFp f.1.field.p) (nB f.1 i) v = w} =
        Set.range fun k : Fin (bB C f.1 i).length =>
          decVec (decFp f.1.field.p) (nB f.1 i) (bB C f.1 i)[k] := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
        exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨_, List.getElem_mem _, rfl⟩
    rw [this]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin _)
  rw [← h1]
  refine LinearEquiv.finrank_eq ?_
  refine (vmat.submoduleMap _).trans (LinearEquiv.ofEq _ _ ?_)
  ext N
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact (span_bB hf hC hρ hirr i η).1 hη
  · intro hN
    have h2 : vmat (vmat.symm N) ∈ pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i)) := by
      rw [LinearEquiv.apply_symm_apply]; exact hN
    exact ⟨vmat.symm N, (span_bB hf hC hρ hirr i _).2 h2, by simp⟩

omit hf hC hρ hirr in
/-- `IrrOn` from the irreducibility of `W13Cover.arg_D`. -/
theorem irrOn_of {k : ℕ}
    (h : ∀ W : Submodule (ZMod f.1.field.p) (Fin (f.1.d k) → ZMod f.1.field.p),
      (∀ h, rhoJ ρ h ∈ GroupIso.MatrixGroup.liftGroup (GJ f.1) (GroupIso.W9Deep.dG C f.1) →
        ∀ v ∈ W, ρ k h *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    IrrOn (Dh C f ρ) (ρ k) := fun W hW =>
  h W fun g hg v hv => hW g hg ⟨v, hv, rfl⟩

/-- **`dim B_i ≤ dim V_j`.** -/
theorem eB_le (hD : ∀ k < 3, IrrOn (Dh C f ρ) (ρ k)) (i : ℕ) : eB C f.1 i ≤ f.1.d (othJ i) := by
  rw [eB_eq_finrank hf hC hρ hirr]
  exact finrank_pairSp_le (hD _ (othJ_lt' i)) (hD _ (othL_lt' i))

/-- **The image of `H` on `B_i` has at most `p^{2 dim B_i}` elements** (`tensor:pairing-map-its-parameters`). -/
theorem card_rhoB (hD : ∀ k < 3, IrrOn (Dh C f ρ) (ρ k)) (hB : BInv ρ C) (i : ℕ) :
    Nat.card (Set.range (rhoB hB i)) ≤ f.1.field.p ^ (2 * eB C f.1 i) := by
  have key := card_range_le (dh_normal hf hC hρ) (hD _ (othJ_lt' i)) (hD _ (othL_lt' i))
    (rhoB hB i) fun h h' hact => ?_
  · rw [ZMod.card, ← eB_eq_finrank hf hC hρ hirr] at key
    exact key
  -- elements acting alike on the invariant pairings have the same matrix on `B_i`
  have hcol : kzB ρ i h * bMat C f.1 i = kzB ρ i h' * bMat C f.1 i := by
    refine mul_eq_of_cols' fun c => ?_
    have hmem : (bMat C f.1 i).col c ∈ spanVecs (decFp f.1.field.p) (nB f.1 i) (bB C f.1 i) := by
      rw [bMat_col]; exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩
    have hN := (span_bB hf hC hρ hirr i _).1 hmem
    apply vmat.injective
    rw [kzB_apply, kzB_apply, vmat_kron, vmat_kron]
    exact hact _ hN
  exact rhoB_unique hB (by rw [bMat_mul_rhoB, hcol])

end GroupIso.W16Jz
