import GroupIso.Cited.Algorithmic.Ron90

/-!
# The semisimple step of `lem:semisimple-quotient`, in coordinates: the instance format

`lem:semisimple-quotient`. The definitions below were moved unchanged from `MTC/Leaves/StarQ.lean`, so
that the helpers of `starq_semisimple` (`MTC/Leaves/W7/`) can use them while `StarQ.lean` imports
the helpers.

* `StarQInst`: the sizes `a_j` and the fields `K_j` (as in `AlgInst.QuotOut`), elements
  `gens[l]` that span `∏_j Mat(a_j, K_j)` additively, their images `stars[l]` under an involution
  `τ` (an additive anti-automorphism of order two), and a `τ`-symmetric unit `h̄`.
* `StarQInst.Spec`: a solution of `τ(x) x = h̄` among the units, or `none` when there is none,
  and generators of the unitary group `{u : τ(u) u = 1}`.
-/

namespace GroupIso.MTC.Leaves

open Turing.MultiTapeTM

/-- An instance of the semisimple step in coordinates (`lem:semisimple-quotient`). -/
structure StarQInst where
  /-- The prime `p` (`p = 2` in the lemma). -/
  p : ℕ
  /-- The sizes `a_j` of the matrix factors. -/
  sizes : List ℕ
  /-- The fields `K_j`, by defining polynomials over `F_p`. -/
  fields : List (List ℕ)
  /-- Elements spanning `∏_j Mat(a_j, K_j)` additively; `gens[l][j]` is the `j`-th component. -/
  gens : List (List FMat)
  /-- Their images under the involution. -/
  stars : List (List FMat)
  /-- The element `h̄`. -/
  h : List FMat

/-- Outputs: a solution or `none`, and generators of the unitary group, in coordinates. -/
abbrev StarQOut := Option (List FMat) × List (List FMat)

namespace StarQInst

/-- Instances as tuples. -/
abbrev Tuple : Type := ℕ × List ℕ × List (List ℕ) × List (List FMat) × List (List FMat) × List FMat

/-- Instances as tuples. -/
def equivTuple : StarQInst ≃ Tuple where
  toFun x := (x.p, x.sizes, x.fields, x.gens, x.stars, x.h)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples. -/
abbrev encTuple : Tuple ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encPair (encList (encList QTMTInst.encFMat)) (encPair (encList (encList QTMTInst.encFMat))
      (encList QTMTInst.encFMat)))))

/-- The encoding of instances. -/
noncomputable def enc : StarQInst ↪ List Bool := encOfEquiv equivTuple encTuple

/-- The encoding of outputs. -/
abbrev encOut : StarQOut ↪ List Bool :=
  encPair (encOption (encList QTMTInst.encFMat)) (encList (encList QTMTInst.encFMat))

variable (x : StarQInst)

/-- The factors, in the format of `struct:algebra`. -/
def Q : AlgInst.QuotOut := (x.sizes, x.fields, x.gens)

/-- The algebra `∏_j Mat(a_j, K_j)`. -/
abbrev Target : Type := x.Q.Target x.p

/-- A list of matrices read as an element of `∏_j Mat(a_j, K_j)`. -/
noncomputable def decT (Z : List FMat) : x.Target := fun j =>
  decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j) (Z.getD j [])

/-- `τ` is an involution of the algebra (additive, anti-multiplicative, of order dividing two)
taking the listed values on the listed elements. -/
def InvOK (τ : x.Target →+ x.Target) : Prop :=
  (∀ l < x.gens.length, τ (x.decT (x.gens.getD l [])) = x.decT (x.stars.getD l [])) ∧
    τ 1 = 1 ∧ (∀ y z, τ (y * z) = τ z * τ y) ∧ ∀ y, τ (τ y) = y

/-- Validity: `p = 2`, valid fields and positive sizes, elements spanning the algebra additively,
and an involution with the listed values for which `h̄` is a symmetric unit. -/
def Valid : Prop :=
  x.p = 2 ∧ x.fields.length = x.Q.t ∧ (∀ j, 1 ≤ x.Q.a j) ∧ (∀ j, (x.Q.field x.p j).Valid) ∧
    (∀ z : x.Target, ∃ c : Fin x.gens.length → ℕ, ∑ l, c l • x.decT (x.gens.getD l []) = z) ∧
    ∃ τ, x.InvOK τ ∧ IsUnit (x.decT x.h) ∧ τ (x.decT x.h) = x.decT x.h

/-- The specification, for the involution `τ` (determined by the data): (1) a unit `x̄` with
`τ(x̄) x̄ = h̄`, or `none` when there is none; (2) units generating the unitary group
`{u : τ(u) u = 1}`. -/
def Spec (out : StarQOut) : Prop :=
  ∀ τ, x.InvOK τ →
    (match out.1 with
      | none => ¬∃ y : x.Targetˣ, τ y * y = x.decT x.h
      | some w => IsUnit (x.decT w) ∧ τ (x.decT w) * x.decT w = x.decT x.h) ∧
    ∃ us : List x.Targetˣ,
      List.Forall₂ (fun (l : List FMat) (u : x.Targetˣ) => x.decT l = u) out.2 us ∧
      (∀ u ∈ us, τ u * u = 1) ∧
      ∀ u : x.Targetˣ, τ u * u = 1 → u ∈ Subgroup.closure {v | v ∈ us}

end StarQInst

end GroupIso.MTC.Leaves
