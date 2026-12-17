import GroupIso.MTC.Leaves.CornerSpec

/-!
# Coordinates of the quotient of `struct:algebra`

Facts about elements of `∏_j Mat(a_j, K_j)` in the output format `AlgInst.QuotOut` of
`struct:algebra`, used by the semisimple step of `lem:semisimple-quotient`
(`lem:semisimple-quotient`). They repeat, for
`AlgInst.QuotOut`, the facts proved for `CornerInst` in `CornerSpec.lean`.

* `QO.decT`: a list of matrices read as an element of `∏_j Mat(a_j, K_j)`.
* `QO.liftEqs_iff`: the equations `liftEqs` say `Σ_b c_b π(B_b) = Z`.
* `QO.decMat_cornerP`: `cornerP` computes `Σ_b c_b π(B_b)_j`.
-/

namespace GroupIso.MTC.Leaves

open Matrix GroupIso.FqLA

namespace QO

variable (Q : AlgInst.QuotOut) (p : ℕ)

/-- A list of matrices read as an element of `∏_j Mat(a_j, K_j)`. -/
noncomputable def decT (Z : List FMat) : Q.Target p := fun j =>
  decMat (Q.field p j).dec (Q.a j) (Q.a j) (Z.getD j [])

variable {Q p} (hfield : ∀ j, (Q.field p j).Valid)
include hfield

/-- The equations of `liftEqs` for the entry `(r, s)` of the factor `j`. -/
theorem liftEqs_entry_iff (Z : List FMat) (c : Fin Q.2.2.length → ℕ) (j : Fin Q.t)
    (r s : Fin (Q.a j)) :
    (∀ k : Fin (Q.field p j).deg, ∑ b : Fin Q.2.2.length,
      (((red (Q.field p j) (((Q.2.2.getD b []).getD j []).getD r [] |>.getD s [])).getD k 0 : ℕ) :
        ZMod (Q.field p j).p) * (c b : ZMod (Q.field p j).p) =
      (((red (Q.field p j) (((Z.getD j []).getD r []).getD s [])).getD k 0 : ℕ) :
        ZMod (Q.field p j).p)) ↔
      (∑ b, c b • Q.image p b) j r s = decT Q p Z j r s := by
  rw [Finset.sum_apply, Matrix.sum_apply]
  exact coordEq_iff (hfield j)
    (fun b => (((Q.2.2.getD b []).getD j []).getD r []).getD s [])
    (((Z.getD j []).getD r []).getD s []) c

omit hfield in
theorem liftEqs_row (c : Fin Q.2.2.length → ℕ) (j r s k : ℕ) :
    ∑ b : Fin Q.2.2.length, decFp p ((Q.2.2.map fun img =>
      [(red ⟨p, Q.2.1.getD j []⟩ (((img.getD j []).getD r []).getD s [])).getD k 0]).getD
        b []) * (c b : ZMod p) =
    ∑ b : Fin Q.2.2.length,
      (((red ⟨p, Q.2.1.getD j []⟩ (((Q.2.2.getD b []).getD j []).getD r [] |>.getD s
        [])).getD k 0 : ℕ) : ZMod p) * (c b : ZMod p) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [getD_map_of_lt _ _ _ b.isLt, ← List.getD_eq_getElem _ [] b.isLt]
  rfl

/-- **The equations `liftEqs` say `Σ_b c_b π(B_b) = Z`**, in the coordinates of the factors. -/
theorem liftEqs_iff (Z : List FMat) (c : Fin Q.2.2.length → ℕ) :
    (∀ eq ∈ liftEqs p Q.1 Q.2.1 Q.2.2 Z,
      ∑ b : Fin Q.2.2.length, decFp p (eq.1.getD b []) * (c b : ZMod p) = decFp p eq.2) ↔
      ∑ b, c b • Q.image p b = decT Q p Z := by
  constructor
  · intro h
    funext j
    ext r s
    refine (liftEqs_entry_iff hfield Z c j r s).1 fun k => ?_
    have := h _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 j.isLt, List.mem_flatMap.2 ⟨r,
      List.mem_range.2 r.isLt, List.mem_flatMap.2 ⟨s, List.mem_range.2 s.isLt,
        List.mem_map.2 ⟨k, List.mem_range.2 k.isLt, rfl⟩⟩⟩⟩)
    dsimp only at this
    rw [liftEqs_row] at this
    exact this
  · intro h eq heq
    obtain ⟨j, hj, heq⟩ := List.mem_flatMap.1 heq
    obtain ⟨r, hr, heq⟩ := List.mem_flatMap.1 heq
    obtain ⟨s, hs, heq⟩ := List.mem_flatMap.1 heq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 heq
    have := (liftEqs_entry_iff hfield Z c ⟨j, List.mem_range.1 hj⟩ ⟨r, List.mem_range.1 hr⟩
      ⟨s, List.mem_range.1 hs⟩).2 (by rw [h]) ⟨k, List.mem_range.1 hk⟩
    dsimp only
    rw [liftEqs_row]
    exact this

/-- `cornerP` computes the component `Σ_b c_b π(B_b)_j`, for images whose entries have at most
`deg K_j` coefficients. -/
theorem decMat_cornerP
    (hwf : ∀ img ∈ Q.2.2, ∀ j : Fin Q.t, ∀ row ∈ img.getD j [], ∀ e ∈ row,
      e.length ≤ (Q.field p j).deg)
    (cs : List ℕ) (hcs : cs.length = Q.2.2.length) (j : Fin Q.t) :
    decMat (Q.field p j).dec (Q.a j) (Q.a j) (cornerP p Q.1 Q.2.1 Q.2.2 cs j) =
      ∑ b : Fin Q.2.2.length, cs.getD b 0 • Q.image p b j := by
  have hG := hfield j
  show decMat (Q.field p j).dec (Q.a j) (Q.a j) (lcMat (Q.field p j).p (Q.field p j).deg (Q.a j)
    (Q.a j) cs (Q.2.2.map fun img => img.getD j [])) = _
  rw [decMat_lcMat hG]
  · rw [sum_fin_eq_sum_range hcs (fun i => ((cs.getD i 0 : ℕ) : ZMod (Q.field p j).p) •
      decMat (Q.field p j).dec (Q.a j) (Q.a j) ((Q.2.2.map fun img => img.getD j []).getD i []))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [getD_map_eq Q.2.2 _ [] [] rfl, Nat.cast_smul_eq_nsmul]
    rfl
  · intro M hM row hrow x hx
    obtain ⟨img, himg, rfl⟩ := List.mem_map.1 hM
    exact hwf img himg j row hrow x hx

end QO

end GroupIso.MTC.Leaves
