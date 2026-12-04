import GroupIso.Cited.Algorithmic.Ron90

/-!
# The instance format of `struct:corner-isomorphism`, algorithmic part

`prelim:algebra-structures`. The definitions below were moved unchanged from `Prelim/Corner.lean`, so that
the algorithm (`MTC/Leaves/CornerAlg.lean`) can use them while `Prelim/Corner.lean` imports the
algorithm.

* `CornerInst`: an algebra `E ≤ M(m, F_p)` given by a matrix basis, the quotient map of
  `struct:algebra` in the format of `GroupIso.Cited.ron90_quotient`, and an idempotent `e ∈ E`;
  with `CornerInst.Valid` and `CornerInst.Spec`.
-/

namespace GroupIso

open Turing.MultiTapeTM

/-- An instance of the algorithmic part of `struct:corner-isomorphism`: an algebra
`E ≤ M(m, F_p)` given by a matrix basis (`AlgInst`); the quotient of `struct:algebra`, namely the
sizes `a_j`, the fields `K_j` (defining polynomials over `F_p`, as in `FieldPres`), and the images
`π(b)` of the basis matrices, with `images[b][j]` the `j`-th component of `π(basis[b])`; and an
idempotent `e ∈ E`. -/
structure CornerInst where
  alg : AlgInst
  sizes : List ℕ
  fields : List (List ℕ)
  images : List (List FMat)
  e : FMat

namespace CornerInst

/-- Instances as tuples. -/
def equivTuple : CornerInst ≃ AlgInst × List ℕ × List (List ℕ) × List (List FMat) × FMat where
  toFun I := (I.alg, I.sizes, I.fields, I.images, I.e)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : CornerInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair AlgInst.enc (encPair (encList encUnary) (encPair (encList (encList encUnary))
      (encPair (encList (encList QTMTInst.encFMat)) QTMTInst.encFMat))))

/-- The encoding of outputs: `none`, or a pair `(u, v)`. -/
abbrev encOut : Option (FMat × FMat) ↪ List Bool :=
  encOption (encPair QTMTInst.encFMat QTMTInst.encFMat)

variable (I : CornerInst)

/-- The number `t` of matrix factors. -/
def t : ℕ := I.sizes.length

/-- The size `a_j` of the `j`-th factor. -/
def a (j : Fin I.t) : ℕ := I.sizes.getD j 0

/-- The presentation of `K_j` over `F_p`. -/
def field (j : Fin I.t) : FieldPres := ⟨I.alg.p, I.fields.getD j []⟩

/-- The product `∏_j Mat(a_j, K_j)`. -/
abbrev Target : Type := (j : Fin I.t) → Matrix (Fin (I.a j)) (Fin (I.a j)) (I.field j).K

/-- The listed image of the `b`-th basis matrix. -/
noncomputable def image (b : ℕ) : I.Target := fun j =>
  decMat (I.field j).dec (I.a j) (I.a j) ((I.images.getD b []).getD j [])

/-- The decoded idempotent `e`. -/
def eM : Matrix (Fin I.alg.m) (Fin I.alg.m) (ZMod I.alg.p) := I.alg.dec I.e

/-- `u ∈ e E e'` and `v ∈ e' E e` with `u v = e` and `v u = e'`, for `e' = 1 - e`. -/
def IsPair (u v : Matrix (Fin I.alg.m) (Fin I.alg.m) (ZMod I.alg.p)) : Prop :=
  u ∈ I.alg.E ∧ v ∈ I.alg.E ∧ I.eM * u * (1 - I.eM) = u ∧ (1 - I.eM) * v * I.eM = v ∧
    u * v = I.eM ∧ v * u = 1 - I.eM

/-- Validity: a valid algebra; valid field presentations over the same `F_p`; well-formed images
that are the values on the basis of an additive (hence `F_p`-linear) map `π` whose restriction
to `E` is a surjective ring homomorphism onto `∏_j Mat(a_j, K_j)` with kernel `rad E`; and an
idempotent `e ∈ E`. -/
def Valid : Prop :=
  I.alg.Valid ∧ I.fields.length = I.t ∧ (∀ j, (I.field j).Valid) ∧
    I.images.length = I.alg.basis.length ∧
    (∀ b < I.images.length, ∀ j : Fin I.t, WellFormedMat I.alg.p (I.field j).deg (I.a j) (I.a j)
      ((I.images.getD b []).getD j [])) ∧
    WellFormedMat I.alg.p 1 I.alg.m I.alg.m I.e ∧ I.eM ∈ I.alg.E ∧ I.eM * I.eM = I.eM ∧
    ∃ π : Matrix (Fin I.alg.m) (Fin I.alg.m) (ZMod I.alg.p) →+ I.Target,
      (∀ b < I.alg.basis.length, π (I.alg.dec (I.alg.basis.getD b [])) = I.image b) ∧
      π 1 = 1 ∧ (∀ x ∈ I.alg.E, ∀ y ∈ I.alg.E, π (x * y) = π x * π y) ∧
      (∀ z : I.Target, ∃ x ∈ I.alg.E, π x = z) ∧
      ∀ x ∈ I.alg.E, (π x = 0 ↔ x ∈ I.alg.radSet)

/-- The specification: `none` when no pair `u, v` exists in `E`, and otherwise such a pair. -/
def Spec : Option (FMat × FMat) → Prop
  | none => ¬∃ u v, I.IsPair u v
  | some (u, v) => I.IsPair (I.alg.dec u) (I.alg.dec v)

end CornerInst

end GroupIso
