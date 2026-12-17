import GroupIso.Prelim.QTMT

/-!
# Structure of matrix algebras over `F_p`: radical and unit group

**Citation.** The manuscript cites, jointly for `struct:algebra` (`prelim:algebra-structures`):
[Ron90] L. Rónyai, *Computing the structure of finite algebras*; [Iva00] G. Ivanyos, *Fast
randomized algorithms for the structure of matrix algebras*; [CIW97] A. M. Cohen, G. Ivanyos,
D. B. Wales, *Finding the radical of an algebra of linear transformations*, Section 4,
Algorithm 1 and Section 4.1; [IQ19] G. Ivanyos, Y. Qiao, *Algorithms based on *-algebras, and
their applications to isomorphism of polynomials with one secret, group isomorphism, and
polynomial identity testing*, Theorem 18; [GIKR97, Theorem 3.1]; [Shoup92, Theorem 1].

**Use in the paper.** The proof of `lem:semisimple-quotient` uses the radical basis, unit-group
generators and quotient map. The tensor appendix uses the radical basis in the proofs of
`tensor:field-quotient-alternative` and `thm:deg3`. The quotient map `π` is also used in
`struct:corner-isomorphism` (whose algorithmic part is `GroupIso.struct_corner_isomorphism_alg`,
with instances of type `CornerInst`), `lem:obstruction-space-structure`,
`tensor:field-quotient-alternative` and `tensor:scalar-pairing-extraction`. The module
computations in the proof of `group:module-transport` use linear equations.

**Statement.** An algebra `E ≤ End(F_p^m)` is given by a matrix basis, with a unary budget of at
least `p` (the deterministic bounds are `poly(insize, m, p)`). Three parts are axiomatized, all
deterministic:

* `ron90_radical`: a basis of `J = rad E`, in `poly(insize, m, log p)`. The radical is specified
  by `x ∈ J ↔ x ∈ E ∧ ∀ y ∈ E, x y nilpotent`, which characterizes the Jacobson radical of a
  finite-dimensional algebra.
* `ron90_quotient`: positive integers `a_1, …, a_t`, finite fields `K_j` given by irreducible
  monic polynomials over `F_p` (as in `FieldPres`), and the images `π(b)` of the basis matrices
  under a quotient map `π : E → ∏_j Mat(a_j, K_j)`, a surjective ring homomorphism with kernel
  `J`, in `poly(insize, m, p)`. `π` is specified as the restriction to `E` of an additive
  (hence `F_p`-linear) map with the listed values on the basis. The output format is that of
  `CornerInst` (`sizes`, `fields`, `images`), and `QuotSpec` repeats the quotient conditions of
  `CornerInst.Valid`, adding `a_j ≥ 1`.
* `ron90_unitGenerators`: generators of `E^×`, in `poly(insize, m, p)`.

The Las Vegas bounds `poly(insize, m, log p)` for the quotient are not formalized.

**Algebras over `F_q`.** The axioms are stated over `F_p`, as in the lemma. The remark after the
lemma (`prelim:algebra-structures`), which covers algebras over `F_q`, is not an axiom: consumers over
`F_q` restrict scalars, since an `F_q`-algebra of `m × m` matrices is an `F_p`-algebra of
`mf × mf` matrices with the same radical and the same ring quotient. For
`lem_semisimple_quotient` (`q = 2^f`) this is proved in `MTC/Leaves/Restrict.lean`
(`GroupIso.MTC.Leaves.toAlgInst`, `quotOK_of_quotSpec`).

**Theorem numbers.** main.tex cites [Ron90] and [Iva00] without theorem numbers. The
deterministic `poly(insize, m, p)` quotient (`ron90_quotient`) therefore has no theorem number
here. A secondary source attributes the decomposition of semisimple algebras over finite fields
to Friedl–Rónyai 1985 (Theorem 7.8) and Rónyai 1987 (Theorem 6.2). Neither is in main.tex's
bibliography, and the attribution was not checked. [IQ19, Theorem 18] (arXiv v3, the SIAM
revision; Theorem 19 in v1–v2), which main.tex cites jointly in `struct:algebra`, states exactly
the radical and the epimorphism onto `⊕ M(n_i, F_{q_i})` with kernel `Rad`, Las Vegas in
`poly(n, log q)` and "derandomized at the price of running in time poly(n, log q, p)"; it is the
theorem number for `ron90_quotient` (checked 2026-11-27).
The revised `struct:algebra` no longer provides a Wedderburn–Malcev complement.

**Formalization status.** Axioms; to be formalized.
-/

namespace GroupIso

open Turing.MultiTapeTM

/-- A matrix algebra over `F_p` given by a basis, with a unary budget. -/
structure AlgInst where
  p : ℕ
  m : ℕ
  basis : List FMat
  budget : ℕ

namespace AlgInst

/-- Instances as tuples. -/
def equivTuple : AlgInst ≃ ℕ × ℕ × List FMat × ℕ where
  toFun I := (I.p, I.m, I.basis, I.budget)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : AlgInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary)))

/-- The encoding of a list of matrices. -/
abbrev encMats : List FMat ↪ List Bool := encList QTMTInst.encFMat

variable (I : AlgInst)

/-- The decoding of a matrix. -/
def dec (A : FMat) : Matrix (Fin I.m) (Fin I.m) (ZMod I.p) := decMat (decFp I.p) I.m I.m A

/-- The algebra `E`, as the span of the basis. -/
def E : Submodule (ZMod I.p) (Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) :=
  Submodule.span (ZMod I.p) {x | ∃ A ∈ I.basis, I.dec A = x}

/-- Validity: well-formed matrices spanning a unital subalgebra, and `p ≤ budget`. -/
def Valid : Prop :=
  I.p.Prime ∧ (∀ A ∈ I.basis, WellFormedMat I.p 1 I.m I.m A) ∧ (1 : Matrix _ _ _) ∈ I.E ∧
    (∀ x ∈ I.E, ∀ y ∈ I.E, x * y ∈ I.E) ∧ I.p ≤ I.budget

/-- The Jacobson radical of `E`: the elements `x` with `x y` nilpotent for all `y ∈ E`. -/
def radSet : Set (Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) :=
  {x | x ∈ I.E ∧ ∀ y ∈ I.E, IsNilpotent (x * y)}

/-- The radical output: a linearly independent list spanning `rad E`. -/
def RadSpec (out : List FMat) : Prop :=
  LinearIndependent (ZMod I.p) (fun i : Fin out.length => I.dec out[i]) ∧
    (Submodule.span (ZMod I.p) {x | ∃ A ∈ out, I.dec A = x} : Set _) = I.radSet

/-- The unit-group output: invertible elements of `E` generating `E^×`. -/
def UnitsSpec (out : List FMat) : Prop :=
  ∃ us : List (Matrix (Fin I.m) (Fin I.m) (ZMod I.p))ˣ,
    List.Forall₂ (fun A u => I.dec A = (u : Matrix _ _ _)) out us ∧
    ∀ u : (Matrix (Fin I.m) (Fin I.m) (ZMod I.p))ˣ,
      u ∈ Subgroup.closure {v | v ∈ us} ↔ ((u : Matrix _ _ _) ∈ I.E ∧ (↑u⁻¹ : Matrix _ _ _) ∈ I.E)

/-- The output of the quotient part: the sizes `a_j`, the defining polynomials of the fields
`K_j` over `F_p`, and `images[b][j]`, the `j`-th component of `π(basis[b])` (the format of
`CornerInst`). -/
abbrev QuotOut := List ℕ × List (List ℕ) × List (List FMat)

/-- The encoding of quotient outputs (as in `CornerInst.enc`). -/
abbrev encQuotOut : QuotOut ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encList (encList QTMTInst.encFMat)))

namespace QuotOut

variable (out : QuotOut)

/-- The number `t` of matrix factors. -/
def t : ℕ := out.1.length

/-- The size `a_j` of the `j`-th factor. -/
def a (j : Fin out.t) : ℕ := out.1.getD j 0

/-- The presentation of `K_j` over `F_p`. -/
def field (p : ℕ) (j : Fin out.t) : FieldPres := ⟨p, out.2.1.getD j []⟩

/-- The product `∏_j Mat(a_j, K_j)`. -/
abbrev Target (p : ℕ) : Type :=
  (j : Fin out.t) → Matrix (Fin (out.a j)) (Fin (out.a j)) (out.field p j).K

/-- The listed image of the `b`-th basis matrix. -/
noncomputable def image (p : ℕ) (b : ℕ) : out.Target p := fun j =>
  decMat (out.field p j).dec (out.a j) (out.a j) ((out.2.2.getD b []).getD j [])

end QuotOut

/-- The quotient specification: valid field presentations over `F_p`, positive sizes,
well-formed images, and an additive map `π` with the listed values on the basis whose
restriction to `E` is a surjective ring homomorphism onto `∏_j Mat(a_j, K_j)` with kernel
`rad E`. -/
def QuotSpec (out : QuotOut) : Prop :=
  out.2.1.length = out.t ∧ (∀ j, 1 ≤ out.a j) ∧ (∀ j, (out.field I.p j).Valid) ∧
    out.2.2.length = I.basis.length ∧
    (∀ b < out.2.2.length, ∀ j : Fin out.t, WellFormedMat I.p (out.field I.p j).deg (out.a j)
      (out.a j) ((out.2.2.getD b []).getD j [])) ∧
    ∃ π : Matrix (Fin I.m) (Fin I.m) (ZMod I.p) →+ out.Target I.p,
      (∀ b < I.basis.length, π (I.dec (I.basis.getD b [])) = out.image I.p b) ∧
      π 1 = 1 ∧ (∀ x ∈ I.E, ∀ y ∈ I.E, π (x * y) = π x * π y) ∧
      (∀ z : out.Target I.p, ∃ x ∈ I.E, π x = z) ∧
      ∀ x ∈ I.E, (π x = 0 ↔ x ∈ I.radSet)

end AlgInst

namespace Cited

/-- [Ron90], [CIW97, Section 4, Algorithm 1]: a basis of the radical of a matrix algebra over
`F_p`, deterministically in polynomial time (`struct:algebra`, first claim). -/
axiom ron90_radical : ∃ alg : AlgInst → List FMat,
  ComputableInPolyTime alg AlgInst.enc AlgInst.encMats ∧
    ∀ I : AlgInst, I.Valid → I.RadSpec (alg I)

/-- [Ron90], with the joint citation of `struct:algebra` (`prelim:algebra-structures`): the matrix
factors of `E / rad E`, with the images of the basis under a quotient map
`π : E → ∏_j Mat(a_j, K_j)` with kernel `rad E`, deterministically in time `poly(insize, m, p)`
(`struct:algebra`, second claim, deterministic bound). main.tex gives no theorem number. -/
axiom ron90_quotient : ∃ alg : AlgInst → AlgInst.QuotOut,
  ComputableInPolyTime alg AlgInst.enc AlgInst.encQuotOut ∧
    ∀ I : AlgInst, I.Valid → I.QuotSpec (alg I)

/-- Generators of the unit group `E^×`, deterministically in time `poly(insize, m, p)`
(`struct:algebra`, last claim; derived form of algorithms cited jointly there). Justification:
[IQ19, Theorem 18] (Theorem 19 in arXiv v1–v2), run deterministically in `poly(n, log q, p)`, gives
`J = rad E` and `π : E → ∏ Mat(a_j, K_j)`; the kernel of `E^× → (E/J)^×` is generated by the
elements `1 + u` for a basis `u` of `J` adapted to the powers of `J` ([BO08, Lemma 2.1(iii) and
(4)], read in the authors' version); `GL(a_j, K_j)` is generated by the elementary matrices and the
diagonal matrices `diag(s, 1, …, 1)` for `s` in a set containing a primitive element of `K_j`,
which [Shoup92, Theorem 1] constructs deterministically in `poly(p, [K_j : F_p])`. [GQ2015Arxiv,
Theorem 6] states the result as cited here ("Given a linear basis of a matrix algebra L in
M(d, p), a generating set of the unit group of L can be computed deterministically in time
poly(d, p)"), attributing it to [BO08]; note that [BO08, Theorem 2.3] itself is Las Vegas and
assumes a known primitive element (its Remark 2.2), so [BO08] alone does not give the
deterministic bound (checked 2026-11-27). -/
axiom ron90_unitGenerators : ∃ alg : AlgInst → List FMat,
  ComputableInPolyTime alg AlgInst.enc AlgInst.encMats ∧
    ∀ I : AlgInst, I.Valid → I.UnitsSpec (alg I)

end Cited

end GroupIso
