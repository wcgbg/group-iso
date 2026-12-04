import GroupIso.MTC.Leaves.Coords
import GroupIso.MTC.Alg.Arith
import GroupIso.MTC.Leaves.W8.FormMath

/-!
# `A^{σt}` in coordinates

`conjTL F n sig A` is `A^{σt}` for an automorphism `σ` given by its values `sig[l] = σ(θ^l)` on
the power basis; `decMat_conjTL`. Moved unchanged from `SQFixedAlg.lean`, so that the normal
forms of `FormNF.lean` can use them.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Leaves GroupIso.FqLA GroupIso.MTC.Alg Matrix

/-- `A^{σt}`, for `σ` given by its values `sig` on the power basis. -/
def conjTL (F : FieldPres) (n : ℕ) (sig : FVec) (A : FMat) : FMat :=
  (List.range n).map fun u => (List.range n).map fun v => lcElt F.p F.deg (rd F (entry A v u)) sig

section Lists

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem decMat_conjTL (hF : F.Valid) (n : ℕ) (σ : F.K →+* F.K) (sig : FVec)
    (hsig : ∀ l < F.deg, F.dec (sig.getD l []) = σ (θ ^ l)) (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
    (A : FMat) : decMat F.dec n n (conjTL F n sig A) = conjT σ (decMat F.dec n n A) := by
  ext u v
  rw [conjT_apply]
  simp only [decMat, conjTL, getD_getD_map_range _ _ _ _ u.isLt v.isLt]
  rw [dec_lcElt hF _ _ hsl, ← dec_rd hF (((A.getD v []).getD u [])),
    dec_eq_sum_range (rd F _) (le_of_eq (length_rd _)), map_sum]
  have hl : (rd F (entry A v u)).length = F.deg := length_rd _
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (finCongr hl) _ _ fun i => ?_
  have hi : ((finCongr hl i : Fin F.deg) : ℕ) = i := rfl
  rw [hi, map_mul, map_natCast, smul_K, natCast_K, hsig i (hl ▸ i.isLt)]
  rfl

end Lists

end GroupIso.W8MTC
