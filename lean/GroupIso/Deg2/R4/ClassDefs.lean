import GroupIso.Deg2.R4.LiftVec
import GroupIso.Deg2.R4.JointCore

/-!
# The specification of the recomputed classical product

`transport:structural-guarantees-recursive-data` (the selected classical product `D ⊴ A` of a prepared call) and `rewrite:step-local`
(step R4(a) of `rewrite:common-algorithm`). The definitions used by
`GroupIso.Deg2.W3R4.classical_gens` (`Deg2/R4/CoreGens.lean`) and by its proof
(`Deg2/R4/SelAlg.lean`):

* `actFam R f x`: the factor matrices of an element of the target of the joint action;
* `ClassWit R c f ρ D`: `D` is a classical product of the call with the properties of
  `Prepared` except normality;
* `exists_classWit`: a prepared call has one;
* `ClassGens R c f out`: the listed matrices are the block-diagonal matrices of generators of
  such a `D`.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.Deg2.R4b Matrix

/-! ### The specification of the sub-step -/

section Defs

variable (R : RootPar)

/-- The factor matrices of an element `x` of the target of the joint action (`1` beyond the
factor modules). -/
noncomputable def actFam (f : CallSt) (x : ActTgt R f) (i : ℕ) :
    Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p) :=
  if h : i < nmod f then
    ((x ⟨i, h⟩ : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
      Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
  else 1

/-- **A classical product of a prepared call** (`transport:structural-guarantees-recursive-data`, the hypotheses of
`transport:joint-core`): an explicit central product `cp` of classical groups in the stable range
with nonalternating central quotients of order above `T_cl = p^{C_* d}`, and `π` from its cover
into the image `A` of the group on the active factors, with image `D` of index at most `p^{c d}`
in `A`, acting on each active factor as a direct sum of natural or dual modules. These are the
conditions of `Prepared` except that `D` need not be normal in `A` (which the proof of
`joint_gens` does not use). -/
def ClassWit (cst : ℕ) (f : CallSt)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (D : Subgroup (ActTgt R f)) : Prop :=
  ∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
    cp.Valid R.p ∧
    (∀ F ∈ cp.factors, F.Stable ∧
      GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
      R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group)) ∧
    π.range ≤ (actImage f R ρ).range ∧
    (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (cst * R.d) ∧
    NatAct R f cp π ∧ π.range = D

/-- A prepared call has such a classical product: the image of `π` in `Prepared`. -/
theorem exists_classWit {cst : ℕ} {f : CallSt} (h : Prepared f R cst)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (hρ : f.1.RepOK (decFp R.p) ρ) : ∃ D, ClassWit R cst f ρ D := by
  obtain ⟨cp, π, h1, h2, h3, -, h5, h6⟩ := h ρ hρ
  exact ⟨π.range, cp, π, h1, h2, h3, h5, h6, rfl⟩

/-- **The specification of `classical_gens`**: for every representation of the call, the listed
matrices are the block-diagonal matrices on `V_0 ⊕ ⋯ ⊕ V_{s-1}` of elements `x_1, …, x_k` of
the target of the joint action that generate a classical product `D` of the call
(`ClassWit`). -/
def ClassGens (cst : ℕ) (f : CallSt) (out : List FMat) : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∃ xs : List (ActTgt R f),
    List.Forall₂ (fun X x => decMat (decFp R.p) (dimSum f.1.dims) (dimSum f.1.dims) X =
      bdMat R.p f.1 (actFam R f x)) out xs ∧
    ClassWit R cst f ρ (Subgroup.closure {x | x ∈ xs})

end Defs

end GroupIso.Deg2.W3R4
