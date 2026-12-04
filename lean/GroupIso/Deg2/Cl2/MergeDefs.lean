import GroupIso.Deg2.Classical

/-!
# The merge data of the classical solver

The interface between the two sub-steps of the setup step `Cl.cl_merge` (`sec:deg2-classical`, `app:classical-transporter`), moved from `Cl2/Merge.lean` unchanged so that the computation of the merge data
(`Cl2/MergeData.lean`) can be stated against it:

* `MergeData`, `encMD`: triples `(k, i, T)` and their encoding;
* `DualPair I k i`: the argument spaces `V_k` and `V_i` are the dual and the natural module of the
  same factor;
* `MergeOK I md`: the triples list every dual pair once, with an `F_p H`-isomorphism
  `T : V_k → V_i^*`.
-/

namespace GroupIso.Deg2.Cl2

open Turing.MultiTapeTM Matrix

/-- Merge data: triples `(k, i, T)`. -/
abbrev MergeData : Type := List (ℕ × ℕ × FMat)

/-- The encoding of merge data. -/
abbrev encMD : MergeData ↪ List Bool := encList (encPair encUnary (encPair encUnary QTMTInst.encFMat))

/-- `(k, i)` is a pair of argument spaces that are the dual (`k`) and the natural module (`i`) of
the same factor. -/
def DualPair (I : ClassicalQTMTInst) (k i : ℕ) : Prop :=
  k < I.qtmt.dims.length ∧ i < I.qtmt.dims.length ∧
    I.factorOf.getD k (0, false) = ((I.factorOf.getD i (0, false)).1, true) ∧
    (I.factorOf.getD i (0, false)).2 = false

/-- **Correct merge data** (`sec:deg2-classical`): the triples `(k, i, T)` list every dual pair
`(k, i)` exactly once, and `T` (a `d_i × d_k` matrix over `F_p`) is an invertible matrix with
`T ρ_k(g) = ρ_i(g)^{-t} T` for every listed generator `g`, so an `F_p H`-isomorphism
`V_k → V_i^*` (in the dual basis of `V_i^*`). -/
def MergeOK (I : ClassicalQTMTInst) (md : MergeData) : Prop :=
  (∀ k i, DualPair I k i ↔ ∃ T, (k, i, T) ∈ md) ∧ (md.map fun e => e.1).Nodup ∧
    ∀ e ∈ md,
      (∃ T' : Matrix (Fin (I.qtmt.d e.1)) (Fin (I.qtmt.d e.2.1)) (ZMod I.qtmt.field.p),
        T' * decMat (decFp I.qtmt.field.p) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2 = 1 ∧
        decMat (decFp I.qtmt.field.p) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2 * T' = 1) ∧
      ∀ j < I.qtmt.gens.length,
        decMat (decFp I.qtmt.field.p) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2 *
            decMat (decFp I.qtmt.field.p) (I.qtmt.d e.1) (I.qtmt.d e.1)
              ((I.qtmt.reps.getD j []).getD e.1 []) =
          ((decMat (decFp I.qtmt.field.p) (I.qtmt.d e.2.1) (I.qtmt.d e.2.1)
              ((I.qtmt.reps.getD j []).getD e.2.1 []))⁻¹)ᵀ *
            decMat (decFp I.qtmt.field.p) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2

end GroupIso.Deg2.Cl2
