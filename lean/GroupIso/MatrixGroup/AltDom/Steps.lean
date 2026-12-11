import GroupIso.MatrixGroup.Alternating

/-!
# `thm:alternating-dominant-actions`: the algorithmic sub-steps

`thm:alternating-dominant-actions`, proof `thm:alternating-dominant-actions`. The proof of
the theorem (`GroupIso.MatrixGroup.thm_alternating_dominant_actions`, in
`GroupIso.MatrixGroup.AltDom.Main`) is reduced to the block action
(`GroupIso.MatrixGroup.LC.block_action`, a sub-step of `thm:large-component`), to the proved
algorithms of `app:matrix-links` (the block permutations and `N_blk`), to the regular action of
`N_blk/C` (`nblk_regular`, proved in `GroupIso.MatrixGroup.AltDom.Regular`), to the
recognition of the alternating blocks (`alt_recognize`, moved unchanged to
`GroupIso.MatrixGroup.AltDom.Recognize` and proved there), and to the alternating actions
(`alternating_actions`: the auxiliary representations of the alternating blocks and their assembly
over the block orbits, `thm:alternating-dominant-actions`, with the section bound of the assembled image, `thm:alternating-dominant-actions`), moved unchanged to `GroupIso.MatrixGroup.AltDom.Actions`.

This module holds the vocabulary: `AltBlockOK` (the data of one alternating block),
`AltActionsSpec` (the specification of `alternating_actions`) and `encAltPart`.
-/

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM Matrix

/-- The encoding of the alternating part `(alt, mats)` of `AltDomOut` (the last two components
of `encAltDomOut`). -/
noncomputable abbrev encAltPart : List (Option AltBlockOut) × List FMat ↪ List Bool :=
  encPair (encList (encOption (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      (encPair (encList QTMTInst.encFMat) (encPair (encList (encList encUnary))
        (encList QTMTInst.encFMat))))))))
    (encList QTMTInst.encFMat)

section Spec

variable {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut)

/-- **The data of one alternating block** `s` (`thm:alternating-dominant-actions`, from
`app:matrix-alternating-realization`): lifts generating `Stab_H(U_s)`
modulo the block kernel; homomorphisms `π : Stab → Sym(a)` and `μ : Stab → End(M)` with the
listed values on the lifts, `μ` trivial on the local component `Ŝ_s` and with image of order at
most `p^{5 d_s}`; the presentation of `W_s` as `(P_aug ⊗ M)/((P_aug ∩ F_p 1) ⊗ M)` through
`ε_s`; and `dim A_s = a m ≤ 4 d_s / 3` (`app:matrix-alternating-realization`). These are the conjuncts of the field
`item2_blocks` of `AltDomSpec` other than the section bound (proved in
`GroupIso.MatrixGroup.AltDom.Sections`), together with the dimension bound of the lemma. -/
def AltBlockOK (comp : LargeCompOut) (s : ℕ) (b : AltBlockOut) : Prop :=
  LiftsOK p d H b.2.2.2.1 ∧
  matGroup p d b.2.2.2.1 ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) =
    stabSub H (FlagOut.U p d o s) ∧
  (∃ (π : stabSub H (FlagOut.U p d o s) →* Equiv.Perm (Fin b.1))
      (μ : stabSub H (FlagOut.U p d o s) →* Matrix (Fin b.2.1) (Fin b.2.1) (ZMod p)),
    HomOnMats b.2.2.2.1 (b.2.2.2.2.1.map (decPerm b.1)) π ∧
    HomOnMats b.2.2.2.1 (b.2.2.2.2.2.map (decMatP p b.2.1)) μ ∧
    (∀ q : stabSub H (FlagOut.U p d o s), (q : GLin (ZMod p) (Vec p d)) ∈
      localS H o comp.1 s → μ q = 1) ∧
    Nat.card (MonoidHom.mrange μ) ≤ p ^ (5 * FlagOut.dim p d o s) ∧
    DeletedPresentation (FlagOut.L p d o s) (FlagOut.U p d o s)
      (stabSub H (FlagOut.U p d o s)) b.1 b.2.1 (tensLin p d b.1 b.2.1 b.2.2.1) π μ) ∧
  3 * (b.1 * b.2.1) ≤ 4 * FlagOut.dim p d o s

/-- **Specification of the alternating actions** (item 2 of `thm:alternating-dominant-actions`, and the section bound of its assembled image, `thm:alternating-dominant-actions`) for the pair `x = (alt, mats)`: the alternating blocks are exactly those with data,
the data of each satisfy `AltBlockOK`, and the matrices `mats` of the generators of `H` define
an `H`-equivariant presentation on `⊕_s A_s` permuting the axes `F_p e_j ⊗ M_s` (the field
`item2_assembled` of `AltDomSpec`), whose image satisfies the section bound `T_cl = p^{C_* d}`
(the last conjunct of the field `sections` of `AltDomSpec`). -/
structure AltActionsSpec (C_star : ℕ) (comp : LargeCompOut) (gens : List FMat)
    (x : List (Option AltBlockOut) × List FMat) : Prop where
  /-- The alternating blocks and their data. -/
  blocks : x.1.length = FlagOut.t o ∧ ∀ s < FlagOut.t o,
    (IsAltLocal H o comp.1 s ↔ (x.1.getD s none).isSome) ∧
    ∀ b, x.1.getD s none = some b → AltBlockOK H o comp s b
  /-- The presentations assemble into an `H`-equivariant presentation on `⊕ A_s`. -/
  assembled : x.2.length = gens.length ∧
    ∃ R : H →* Matrix (Fin (altTotal x.1)) (Fin (altTotal x.1)) (ZMod p),
      HomOnMats gens (x.2.map (decMat (decFp p) (altTotal x.1) (altTotal x.1))) R ∧
      ∀ (h : H) (s s' : ℕ) (b b' : AltBlockOut),
        x.1.getD s none = some b → x.1.getD s' none = some b' →
        (FlagOut.U p d o s).map ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) =
          FlagOut.U p d o s' →
        ∃ σ : Fin b.1 → Fin b'.1, ∀ Y : Tens p b.1 b.2.1, ∃ Y' : Tens p b'.1 b'.2.1,
          R h *ᵥ altEmbed x.1 s Y = altEmbed x.1 s' Y' ∧
          (∀ j, (∀ j₀, j₀ ≠ j → Y j₀ = 0) → ∀ j₀, j₀ ≠ σ j → Y' j₀ = 0) ∧
          (InAug Y → InAug Y' ∧
            ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
              (tensLin p d b.1 b.2.1 b.2.2.1 Y) - tensLin p d b'.1 b'.2.1 b'.2.2.1 Y' ∈
                FlagOut.L p d o s')
  /-- The section bound for the assembled image. -/
  sections : ∀ R : H →* Matrix (Fin (altTotal x.1)) (Fin (altTotal x.1)) (ZMod p),
    HomOnMats gens (x.2.map (decMat (decFp p) (altTotal x.1) (altTotal x.1))) R →
    SectionBound R.toHomUnits.range (p ^ (C_star * d))

end Spec

-- `alternating_actions` (`thm:alternating-dominant-actions`) is stated and proved in
-- `GroupIso.MatrixGroup.AltDom.Actions` (moved there unchanged: its proof uses the algorithm of
-- `GroupIso.MatrixGroup.AltDom.ActDefs`, whose files import this module).

end GroupIso.MatrixGroup.W3AltDom
