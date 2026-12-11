import GroupIso.ThreeTensor.TTI2.Deep.G5.Faithful

/-!
# The local data of an argument with a positive dimension

Supporting lemmas for `GroupIso.W11Deep.g6_cover` (`tensor:pairing-map-its-parameters`). The block lemmas of
`TTI2/Deep/G5/Faithful.lean` (`W6Deep.t_eq_one`, `W6Deep.L_zero`, `W6Deep.U_zero`,
`W6Deep.locK_spec`) assume `¬ ZeroN f` only to know `dim V_k > 0`; this file restates them with
the hypothesis `0 < dim V_k`: on an irreducible argument without permuted decomposition, the flag
of `thm:group-1` on `V_k` has a single block, `V_k` itself, and `locK` is item 1 of
`thm:large-component` for it (`thm:group-1`, `thm:large-component`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W13Cover

open Module
open GroupIso.MatrixGroup (MatGrpInst FlagOut LargeCompInst LocalOut LocalSpec IsCompositionFlag
  IsInvariant)
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (matK flagA blocksK Yb matK_valid flagK_spec nblocks_eq block_eq flag_zero
  k_lt_dims isInvariant_matK_iff isPermutedBy_matK_iff)
open GroupIso.W6Deep (locK jK c0)

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {k : ℕ} (hk : k < 3) (hd : 0 < f.1.d k)
  (hirr : IrredArg f k)
include hf hk hd hirr

/-- On an irreducible argument the flag of `thm:group-1` has one factor. -/
theorem len_one' :
    FlagOut.len (flagA (matK f.1 k)) = 1 ∧
      FlagOut.flag (pOf f) (f.1.d k) (flagA (matK f.1 k)) 1 = ⊤ := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hspec := flagK_spec hf hk
  set o := flagA (matK f.1 k)
  set F := FlagOut.flag (pOf f) (f.1.d k) o
  have hfl : IsCompositionFlag (matK f.1 k).H (FlagOut.len o) F := hspec.isFlag
  have : Nonempty (Fin (f.1.d k)) := ⟨⟨0, hd⟩⟩
  have hirr' : ∀ W : Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f)),
      IsInvariant (matK f.1 k).H W → W = ⊥ ∨ W = ⊤ := fun W hW =>
    hirr ρ hρ W ((isInvariant_matK_iff hρ hv.reps_len hv.perms (k_lt_dims hf hk) W).1 hW)
  have hl0 : FlagOut.len o ≠ 0 := by
    intro h0
    have h1 : F (FlagOut.len o) = ⊤ := hfl.top
    rw [h0] at h1
    have h2 : F 0 = ⊥ := hfl.zero
    rw [h2] at h1
    exact bot_ne_top h1
  have hF1 : F 1 = ⊤ := by
    rcases hirr' (F 1) (hfl.invariant 1 (by omega)) with h | h
    · have : F 0 < F 1 := (hfl.irreducible 0 (by omega)).1
      rw [hfl.zero, h] at this
      exact absurd this (lt_irrefl _)
    · exact h
  refine ⟨?_, hF1⟩
  by_contra h1
  have : F 1 < F 2 := (hfl.irreducible 1 (by omega)).1
  rw [hF1] at this
  exact not_top_lt this

/-- The blocks of an irreducible argument: nonzero, independent, spanning, permuted by `H`. -/
theorem blocks_spec' :
    (∀ a : Fin (blocksK f.1 k).length, ⊥ < Yb f.1 k a) ∧
      iSupIndep (fun a : Fin (blocksK f.1 k).length => Yb f.1 k a) ∧
      (⨆ a : Fin (blocksK f.1 k).length, Yb f.1 k a) = ⊤ ∧
      (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ (h : f.1.H) (a : Fin (blocksK f.1 k).length),
        ∃ b : Fin (blocksK f.1 k).length,
          (Yb f.1 k a).map (Matrix.toLin' (ρ k h)) = Yb f.1 k b) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hspec := flagK_spec hf hk
  obtain ⟨hlen, hF1⟩ := len_one' hf hk hd hirr
  have hkd := k_lt_dims hf hk
  have hdec := hspec.decomp 0 (by rw [hlen]; omega)
  have hperm := hspec.permuted 0 (by rw [hlen]; omega)
  simp only [block_eq, nblocks_eq] at hdec hperm
  rw [flag_zero, zero_add, hF1] at hdec
  obtain ⟨h1, h2, h3⟩ := hdec
  refine ⟨fun a => (h1 a).1, ?_, by simpa using h2, fun ρ hρ => ?_⟩
  · rw [iSupIndep_def]
    intro a
    rw [disjoint_iff]
    simpa using h3 a
  · exact (isPermutedBy_matK_iff hρ hv.reps_len hv.perms hkd _).1 hperm

variable (hprim : PrimArg f k)
include hprim

theorem blocks_one' : (blocksK f.1 k).length = 1 := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  obtain ⟨hpos, hind, htop, hperm⟩ := blocks_spec' hf hk hd hirr
  obtain ⟨ρ0, hρ0⟩ := hv.rep
  have h2 : (blocksK f.1 k).length < 2 := by
    by_contra h2
    exact hprim ρ0 hρ0 _ (fun a => Yb f.1 k a) (by omega) (fun a => (hpos a).ne') hind htop
      (hperm ρ0 hρ0)
  have : Nonempty (Fin (f.1.d k)) := ⟨⟨0, hd⟩⟩
  have hne : (blocksK f.1 k).length ≠ 0 := by
    intro h0
    have : (⨆ a : Fin (blocksK f.1 k).length, Yb f.1 k a) = ⊥ := by
      rw [h0]; simp
    rw [htop] at this
    exact top_ne_bot this
  omega

theorem blockIdx_eq' : FlagOut.blockIdx (flagA (matK f.1 k)) = [(0, 0)] := by
  have hlen := (len_one' hf hk hd hirr).1
  have h1 := blocks_one' hf hk hd hirr hprim
  rw [FlagOut.blockIdx, hlen]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [nblocks_eq, h1]
  rfl

/-- The flag of `thm:group-1` on the argument has one block. -/
theorem t_eq_one' : FlagOut.t (flagA (matK f.1 k)) = 1 := by
  rw [FlagOut.t, blockIdx_eq' hf hk hd hirr hprim]; rfl

theorem L_zero' : FlagOut.L (pOf f) (f.1.d k) (flagA (matK f.1 k)) 0 = ⊥ := by
  rw [FlagOut.L, blockIdx_eq' hf hk hd hirr hprim]
  exact flag_zero f.1 k

/-- The single block is `V_k` itself. -/
theorem U_zero' : FlagOut.U (pOf f) (f.1.d k) (flagA (matK f.1 k)) 0 = ⊤ := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  rw [FlagOut.U, blockIdx_eq' hf hk hd hirr hprim]
  show FlagOut.block f.1.field.p (f.1.d k) (flagA (matK f.1 k)) 0 0 = ⊤
  rw [block_eq]
  obtain ⟨-, -, htop, -⟩ := blocks_spec' hf hk hd hirr
  have h1 := blocks_one' hf hk hd hirr hprim
  rw [← htop]
  apply le_antisymm (le_iSup (fun a : Fin (blocksK f.1 k).length => Yb f.1 k a) ⟨0, by omega⟩)
  refine iSup_le fun a => ?_
  have : (a : ℕ) = 0 := by omega
  rw [this]

theorem dim_zero' : FlagOut.dim (pOf f) (f.1.d k) (flagA (matK f.1 k)) 0 = f.1.d k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  rw [FlagOut.dim, U_zero' hf hk hd hirr hprim, L_zero' hf hk hd hirr hprim, finrank_top,
    finrank_bot, Module.finrank_fin_fun]; rfl

theorem t_pos' : 0 < FlagOut.t (jK f.1 k).flag := by
  show 0 < FlagOut.t (flagA (matK f.1 k))
  rw [t_eq_one' hf hk hd hirr hprim]; omega

/-- **The local output is item 1 of `thm:large-component`** for the block `V_k`. -/
theorem locK_spec' : LocalSpec (matK f.1 k).H (flagA (matK f.1 k)) c0 0 (locK f.1 k) :=
  GroupIso.MatrixGroup.LC.locStep_spec
    (Classical.choose_spec GroupIso.Cited.jzp11_largePrimitive) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (Classical.choose_spec GroupIso.MatrixGroup.LC.block_action).2
    (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_layer).2
    (Classical.choose_spec GroupIso.Cited.sims71_order).2
    (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_homogeneous).2
    (Classical.choose_spec GroupIso.MatrixGroup.LC.lift_gens).2 (jK f.1 k)
    (GroupIso.W6Deep.jK_valid hf hk) 0 (t_pos' hf hk hd hirr hprim)

end GroupIso.W13Cover
