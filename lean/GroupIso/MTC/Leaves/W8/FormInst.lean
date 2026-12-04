import GroupIso.Prelim.QTMT
import GroupIso.MTC.Leaves.W8.FormMath

/-!
# Isometry problems for `σ`-Hermitian forms over `F_{2^k}`: instances and normal forms

For `GroupIso.W7MTC.starq_fixed` (`lem:semisimple-quotient`).

* `HermInst`: the field `K = F_p[X]/(poly)` (`p = 2`), the size `r`, the images
  `sig[l] = σ(θ^l)` of the power basis under an involutive automorphism `σ` of `K`, and two
  invertible `σt`-symmetric matrices `B`, `B'`; `HermInst.Valid`, `HermInst.Spec` (the
  specification of `GroupIso.W8MTC.form_isom`). Moved unchanged from `FormIsom.lean`.
* `IsAltF σ B`: `σ = 1` and `B` has zero diagonal, i.e. `B` is alternating (`lem:semisimple-quotient`).
* `hypMat r`: the orthogonal sum of hyperbolic planes `[[0, 1], [1, 0]]`; `nfMat σ B`: the normal
  form of `B`, `hypMat r` in the alternating case and `I_r` otherwise (`lem:semisimple-quotient`: "Split
  an alternating form into hyperbolic planes", "A nonalternating symmetric form reduces to `I_r`",
  and a Hermitian form is split into lines of norm `1`).
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM

/-- An instance of the isometry problem for `σ`-Hermitian forms over `F_q`, `q = 2^k`. -/
structure HermInst where
  /-- The prime `p` (`p = 2`). -/
  p : ℕ
  /-- The defining polynomial of `K` over `F_p`. -/
  poly : List ℕ
  /-- The size of the matrices. -/
  r : ℕ
  /-- The images `σ(θ^l)`, `l < deg K`. -/
  sig : FVec
  /-- The first form. -/
  B : FMat
  /-- The second form. -/
  B' : FMat

/-- Outputs: an isometry or `none`, and generators of the isometry group. -/
abbrev HermOut := Option FMat × List FMat

namespace HermInst

/-- Instances as tuples. -/
abbrev Tuple : Type := ℕ × List ℕ × ℕ × FVec × FMat × FMat

/-- Instances as tuples. -/
def equivTuple : HermInst ≃ Tuple where
  toFun x := (x.p, x.poly, x.r, x.sig, x.B, x.B')
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples. -/
abbrev encTuple : Tuple ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair QTMTInst.encFVec
    (encPair QTMTInst.encFMat QTMTInst.encFMat))))

/-- The encoding of instances. -/
noncomputable def enc : HermInst ↪ List Bool := encOfEquiv equivTuple encTuple

/-- The encoding of outputs. -/
abbrev encOut : HermOut ↪ List Bool :=
  encPair (encOption QTMTInst.encFMat) (encList QTMTInst.encFMat)

variable (x : HermInst)

/-- The field `K`. -/
def F : FieldPres := ⟨x.p, x.poly⟩

/-- A list read as an `r × r` matrix over `K`. -/
noncomputable def dM (A : FMat) : Matrix (Fin x.r) (Fin x.r) x.F.K := decMat x.F.dec x.r x.r A

/-- `σ` is an involutive ring endomorphism of `K` with the listed values `σ(θ^l)`. -/
def SigOK (σ : x.F.K →+* x.F.K) : Prop :=
  (∀ a, σ (σ a) = a) ∧
    ∀ l < x.F.deg, x.F.dec (x.sig.getD l []) = σ (AdjoinRoot.root x.F.toPoly ^ l)

/-- Validity: `p = 2`, a valid field, and an involution `σ` with the listed values for which
`B` and `B'` are invertible and `σt`-symmetric. -/
def Valid : Prop :=
  x.p = 2 ∧ x.F.Valid ∧ ∃ σ, x.SigOK σ ∧ IsUnit (x.dM x.B) ∧ IsUnit (x.dM x.B') ∧
    conjT σ (x.dM x.B) = x.dM x.B ∧ conjT σ (x.dM x.B') = x.dM x.B'

/-- The specification: an isometry `P` from `B` to `B'` (`P^{σt} B P = B'`), or `none` when
there is none, and invertible matrices generating the isometry group `{g : g^{σt} B g = B}`. -/
def Spec (out : HermOut) : Prop :=
  ∀ σ, x.SigOK σ →
    (match out.1 with
      | none => ¬∃ P : Matrix (Fin x.r) (Fin x.r) x.F.K, conjT σ P * x.dM x.B * P = x.dM x.B'
      | some P => conjT σ (x.dM P) * x.dM x.B * x.dM P = x.dM x.B') ∧
    ∃ gs : List (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
      List.Forall₂
        (fun (A : FMat) (g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) => x.dM A = g) out.2 gs ∧
      (∀ g ∈ gs, conjT σ (g : Matrix _ _ _) * x.dM x.B * (g : Matrix _ _ _) = x.dM x.B) ∧
      ∀ g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
        conjT σ (g : Matrix _ _ _) * x.dM x.B * (g : Matrix _ _ _) = x.dM x.B → g ∈ Subgroup.closure {v | v ∈ gs}

end HermInst

section Normal

variable {K : Type*} [CommRing K] {r : ℕ}

/-- `B` is alternating: `σ = 1` and `B` has zero diagonal (`lem:semisimple-quotient`). -/
def IsAltF (σ : K →+* K) (B : Matrix (Fin r) (Fin r) K) : Prop :=
  σ = RingHom.id K ∧ ∀ i, B i i = 0

/-- The orthogonal sum of hyperbolic planes: the entry `(i, j)` is `1` when `i ≠ j` and
`⌊i/2⌋ = ⌊j/2⌋`. -/
def hypMat (r : ℕ) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j then 1 else 0

open Classical in
/-- The normal form of a nonsingular `σt`-symmetric matrix over `F_{2^k}` (`lem:semisimple-quotient`):
`hypMat r` when `B` is alternating, `I_r` when `B` is symmetric and nonalternating (`σ = 1`) or
Hermitian (`σ ≠ 1`). -/
noncomputable def nfMat (σ : K →+* K) (B : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  if IsAltF σ B then hypMat r else 1

end Normal

end GroupIso.W8MTC
