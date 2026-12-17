import GroupIso.Prelim.QTMT

/-!
# Ivanyos–Qiao–Subrahmanyam: a maximum-deficiency subspace of a matrix space

**Citation.** [IQS18] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Constructive non-commutative rank
computation is in deterministic polynomial time*, Comput. Complexity 27(4) (2018), 561–593
(arXiv:1512.03531), Theorem 1.5 and Corollary 1.7(2).

For `𝓑 = ⟨B_1, …, B_k⟩ ≤ M(n, F)` given by a linear basis, a subspace `U ≤ F^n` is
`c`-shrunk if some `W` with `dim W ≤ dim U - c` contains `B(U)` for all `B ∈ 𝓑`
[IQS18, Definition 1.1]. By Fortin–Reutenauer, `ncrk 𝓑 = n - max c`, so an `(n - ncrk 𝓑)`-shrunk
subspace `U` maximizes `dim U - dim 𝓑(U)`, where `𝓑(U) = Σ_i B_i(U)`. Theorem 1.5 constructs
one deterministically with `n^{O(1)}` field operations when `|F| = n^{Ω(1)}`; Corollary 1.7(2)
does so in deterministic polynomial time over finite fields of size `n^{O(1)}`, by computing over
an extension field and returning to `F` with the second Wong sequence (Section 5.2). In both
cases the subspace is a subspace of `F^n` over the original field.

**Use in the paper.** The running-time part of the proof of `tensor:g7-canonical-boundary`
(`tensor:g7-canonical-boundary`): one call on an amplified space, padded to square size, gives the
smallest maximizer of `d(U) = dim U - dim 𝓑(U)`. The lemma claims
`q^{O(1)} poly(dim V, dim W, dim 𝓑, log q)` over every finite field `F_q` (`tensor:g7-canonical-boundary`). Its Lean form is `GroupIso.ThreeTensor.tensor_g7_canonical_boundary`
(`ThreeTensor/ZeroBlock.lean`), whose deficiency is `bnum 𝓑 U = dim V - d(U)`.

**Statement.** `iqs18_maxDeficiency`: given a finite field `F_q` (`FieldPres`), `n`, a linearly
independent list of `n × n` matrices over `F_q`, and a unary budget `≥ q`, a list of vectors
spanning a subspace `U ≤ F_q^n` with `dim U - dim 𝓑(U)` maximal. The budget makes the axiom
weaker than the source: it allows time polynomial in `q`, which is all that the manuscript uses,
and it covers fields of every size, between the two regimes of the source, without relying on
how the source handles field arithmetic. The matrices are square, as in the source; the
manuscript pads its amplified matrices to square size.

**Formalization status.** Axiom; to be formalized. Checked against the arXiv version
(v6, 5 Feb 2018): Definition 1.1, Theorem 1.5, Corollary 1.7 and Section 5.2.
-/

namespace GroupIso

open Turing.MultiTapeTM

/-- A square matrix space over `F_q` given by a basis, with a unary budget. -/
structure MatSpaceInst where
  /-- The field `F_q`: `p` and the defining polynomial over `F_p`. -/
  field : FieldPres
  /-- The matrix size `n`. -/
  n : ℕ
  /-- A basis `B_1, …, B_k` of `𝓑 ≤ M(n, F_q)`. -/
  basis : List FMat
  /-- A unary budget of at least `q`. -/
  budget : ℕ

namespace MatSpaceInst

/-- Instances as tuples. -/
def equivTuple : MatSpaceInst ≃ (ℕ × List ℕ) × ℕ × List FMat × ℕ where
  toFun I := ((I.field.p, I.field.poly), I.n, I.basis, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : MatSpaceInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary)))

/-- The encoding of answers: a list of vectors. -/
abbrev encOut : List FVec ↪ List Bool := encList QTMTInst.encFVec

variable (I : MatSpaceInst)

/-- The decoded basis matrices. -/
noncomputable def mats : List (Matrix (Fin I.n) (Fin I.n) I.field.K) :=
  I.basis.map (decMat I.field.dec I.n I.n)

/-- `𝓑(U) = Σ_i B_i(U)`. -/
noncomputable def img (U : Submodule I.field.K (Fin I.n → I.field.K)) :
    Submodule I.field.K (Fin I.n → I.field.K) :=
  Submodule.span I.field.K {w | ∃ B ∈ I.mats, ∃ u ∈ U, B.mulVec u = w}

/-- The deficiency `dim U - dim 𝓑(U)`. -/
noncomputable def deficiency (U : Submodule I.field.K (Fin I.n → I.field.K)) : ℤ :=
  (Module.finrank I.field.K U : ℤ) - Module.finrank I.field.K (I.img U)

/-- Validity: a valid field, well-formed `n × n` matrices that are linearly independent, and
`q ≤ budget`. -/
def Valid : Prop :=
  I.field.Valid ∧ (∀ B ∈ I.basis, WellFormedMat I.field.p I.field.deg I.n I.n B) ∧
    LinearIndependent I.field.K (fun i : Fin I.basis.length => decMat I.field.dec I.n I.n
      I.basis[i]) ∧ I.field.q ≤ I.budget

/-- The specification: well-formed vectors spanning a subspace of maximum deficiency. -/
def Spec (out : List FVec) : Prop :=
  (∀ v ∈ out, WellFormedVec I.field.p I.field.deg I.n v) ∧
    ∀ U' : Submodule I.field.K (Fin I.n → I.field.K),
      I.deficiency U' ≤ I.deficiency (spanVecs I.field.dec I.n out)

end MatSpaceInst

namespace Cited

/-- [IQS18, Theorem 1.5 and Corollary 1.7(2)]: for a square matrix space `𝓑 ≤ M(n, F_q)` given
by a basis, a subspace `U ≤ F_q^n` maximizing `dim U - dim 𝓑(U)` (an `(n - ncrk 𝓑)`-shrunk
subspace), deterministically; here in time polynomial in the input length and `q`. -/
axiom iqs18_maxDeficiency : ∃ alg : MatSpaceInst → List FVec,
  ComputableInPolyTime alg MatSpaceInst.enc MatSpaceInst.encOut ∧
    ∀ I : MatSpaceInst, I.Valid → I.Spec (alg I)

end Cited

end GroupIso
