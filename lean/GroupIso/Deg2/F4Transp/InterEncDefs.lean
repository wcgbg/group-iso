import GroupIso.Deg2.IntersectDefs

/-!
# The instance format of `transport:intersection` for images of originally encoded groups

`transport:intersection`, clause (ii) "two groups `G₁, G₂ ≤ GL(W)`, given by
generators, together with any original comparison representations included in the input under
the original-group encoding convention above", and the sentence "When the displayed groups are
images of originally encoded groups, the algorithm also computes the full kernels and lifts of
the comparison actions" (`transport:intersection`), with the proof of `transport:intersection` ("If original groups map
onto the displayed `G_i`, carry out the construction in their original product encoding and
project the answer only at the end. The full preimage of `H_I`, including all elements invisible
in the displayed actions, is computed as the full source stabilizer in the original product
group").

An instance (`IntersectEncInst`) consists of a presented field `F_q`, the dimension `n` of
`W = F_q^n`, two original groups `H_i = ⟨S_i⟩ ≤ Sym(Ω_i)` given by generators (the original
encoding in the permutation-group form of `conventions.md`; the permutation degrees `|Ω_i|` count
in the input length, `prelim:group-encoding`), the comparison representations `φ_i : H_i → GL(W)` given
by their matrices on the generators (`φ_i(S_i)` generates the displayed group `G_i = φ_i(H_i)`),
two matrices `u, v ∈ GL(W)`, and a unary budget `≥ q^{2n}` (the dimension parameter counts the
two displayed copies of `W`).

The answer (`IntersectEncInst.Spec`) is emptiness of `uG₁ ∩ vG₂`, or
* a pair `h⁰ = (h₁⁰, h₂⁰) ∈ H₁ × H₂` with `u φ₁(h₁⁰) = v φ₂(h₂⁰)`, such that the complete
  transporter in the original product group is `h⁰ S`, where
  `S = {(h₁, h₂) ∈ H₁ × H₂ : φ₁(h₁) = φ₂(h₂)}` is the full preimage of the diagonal of
  `G₁ ∩ G₂` (`IntersectEncInst.preim`);
* generators of `S`, in the original encoding (the lifts of `G₁ ∩ G₂`, including all elements
  invisible in the displayed actions);
* the matrix `w = u φ₁(h₁⁰) ∈ uG₁ ∩ vG₂` and generators of `G₁ ∩ G₂`, so that
  `uG₁ ∩ vG₂ = w (G₁ ∩ G₂)`;
* generators of the full kernels `ker φ₁ ≤ H₁` and `ker φ₂ ≤ H₂`, in the original encoding.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- An instance of `transport:intersection` for images of originally encoded groups: a presented
field `F_q`, the dimension `n` of `W = F_q^n`, for `i = 1, 2` the degree `m_i = |Ω_i|`, generators
of `H_i ≤ Sym(Ω_i)` and the matrices of the comparison representation `φ_i : H_i → GL(W)` on
them, two matrices `u, v`, and a unary budget. -/
structure IntersectEncInst where
  field : FieldPres
  n : ℕ
  m1 : ℕ
  gens1 : List (List ℕ)
  comp1 : List FMat
  m2 : ℕ
  gens2 : List (List ℕ)
  comp2 : List FMat
  u : FMat
  v : FMat
  /-- A unary budget of at least `q^{2n}`. -/
  budget : ℕ

noncomputable section

namespace IntersectEncInst

/-- The flat tuple form of an instance. -/
abbrev Tuple : Type := (ℕ × List ℕ) × ℕ × ℕ × List (List ℕ) × List FMat × ℕ × List (List ℕ) ×
  List FMat × FMat × FMat × ℕ

/-- Instances as flat tuples. -/
def equivTuple : IntersectEncInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.m1, I.gens1, I.comp1, I.m2, I.gens2, I.comp2,
    I.u, I.v, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2⟩
  left_inv I := by rcases I with ⟨⟨p, poly⟩, n, m1, g1, c1, m2, g2, c2, u, v, b⟩; rfl
  right_inv t := by rcases t with ⟨⟨p, poly⟩, n, m1, g1, c1, m2, g2, c2, u, v, b⟩; rfl

/-- The encoding of the tuple form. -/
abbrev encT : Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
    (encPair (encList (encList encUnary)) (encPair (encList QTMTInst.encFMat) (encPair encUnary
      (encPair (encList (encList encUnary)) (encPair (encList QTMTInst.encFMat)
        (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat encUnary)))))))))

/-- The encoding of instances. -/
noncomputable def enc : IntersectEncInst ↪ List Bool := encOfEquiv equivTuple encT

/-- An element of `H₁ × H₂` in the original encoding: its two image lists. -/
abbrev PairL : Type := List ℕ × List ℕ

/-- The encoding of elements of `H₁ × H₂`. -/
noncomputable abbrev encPairL : PairL ↪ List Bool := encPair (encList encUnary) (encList encUnary)

/-- Answers: emptiness, or the witness `h⁰`, generators of `S`, the matrix `w`, generators of
`G₁ ∩ G₂`, and generators of `ker φ₁` and `ker φ₂`. -/
abbrev Out : Type :=
  Option (PairL × List PairL × FMat × List FMat × List (List ℕ) × List (List ℕ))

/-- The encoding of answers. -/
noncomputable abbrev encOut : Out ↪ List Bool :=
  encOption (encPair encPairL (encPair (encList encPairL) (encPair QTMTInst.encFMat
    (encPair (encList QTMTInst.encFMat) (encPair (encList (encList encUnary))
      (encList (encList encUnary)))))))

variable (I : IntersectEncInst)

/-- The original group `H₁ = ⟨S₁⟩ ≤ Sym(Ω₁)`. -/
abbrev H1 : Subgroup (Equiv.Perm (Fin I.m1)) := genGroup I.m1 I.gens1

/-- The original group `H₂ = ⟨S₂⟩ ≤ Sym(Ω₂)`. -/
abbrev H2 : Subgroup (Equiv.Perm (Fin I.m2)) := genGroup I.m2 I.gens2

/-- A comparison representation `φ : ⟨gens⟩ → GL(W)` with the listed matrices on the
generators. -/
def CompOK (m : ℕ) (gens : List (List ℕ)) (comp : List FMat)
    (φ : genGroup m gens →* GL (Fin I.n) I.field.K) : Prop :=
  ∀ (j : ℕ) (hj : j < gens.length) (σ : Equiv.Perm (Fin m)) (hσ : PermRep m gens[j] σ),
    (φ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ :
      Matrix (Fin I.n) (Fin I.n) I.field.K) = decMat I.field.dec I.n I.n (comp.getD j [])

/-- Validity: a valid field presentation, permutation generators, one well-formed invertible
matrix per generator, comparison representations with the listed matrices (these are promises:
the matrices must define homomorphisms `H_i → GL(W)`), well-formed invertible `u, v`, and the
budget `q^{2n}`. -/
structure Valid : Prop where
  field : I.field.Valid
  perms1 : PermsOK I.m1 I.gens1
  perms2 : PermsOK I.m2 I.gens2
  len1 : I.comp1.length = I.gens1.length
  len2 : I.comp2.length = I.gens2.length
  wf : ∀ A ∈ I.comp1 ++ I.comp2 ++ [I.u, I.v],
    WellFormedMat I.field.p I.field.deg I.n I.n A ∧ IsUnit (decMat I.field.dec I.n I.n A).det
  hom1 : ∃ φ, I.CompOK I.m1 I.gens1 I.comp1 φ
  hom2 : ∃ φ, I.CompOK I.m2 I.gens2 I.comp2 φ
  budget : I.field.p ^ (I.field.deg * (2 * I.n)) ≤ I.budget

/-- **The full preimage** `S = {(h₁, h₂) ∈ H₁ × H₂ : φ₁(h₁) = φ₂(h₂)}` of the diagonal of
`G₁ ∩ G₂`, as a subgroup of `Sym(Ω₁) × Sym(Ω₂)`. -/
def preim (φ₁ : I.H1 →* GL (Fin I.n) I.field.K) (φ₂ : I.H2 →* GL (Fin I.n) I.field.K) :
    Subgroup (Equiv.Perm (Fin I.m1) × Equiv.Perm (Fin I.m2)) :=
  (MonoidHom.eqLocus (φ₁.comp (MonoidHom.fst _ _)) (φ₂.comp (MonoidHom.snd _ _))).map
    (I.H1.subtype.prodMap I.H2.subtype)

/-- The listed pair `e` encodes `x ∈ Sym(Ω₁) × Sym(Ω₂)`. -/
def PairRep (e : PairL) (x : Equiv.Perm (Fin I.m1) × Equiv.Perm (Fin I.m2)) : Prop :=
  PermRep I.m1 e.1 x.1 ∧ PermRep I.m2 e.2 x.2

/-- **The specification.** For all comparison representations with the listed matrices and the
decoded `u, v`: `out = none` exactly describes `uG₁ ∩ vG₂ = ∅`; otherwise `out` lists
`h⁰ = (a, b) ∈ H₁ × H₂` with `u φ₁(a) = v φ₂(b)` whose coset `h⁰ S` is the complete transporter
`{(h₁, h₂) ∈ H₁ × H₂ : u φ₁(h₁) = v φ₂(h₂)}`, generators of the full preimage `S`, the matrix
`w = u φ₁(a)`, generators of `G₁ ∩ G₂ = φ₁(H₁) ∩ φ₂(H₂)`, and generators of `ker φ₁` and
`ker φ₂`. -/
def Spec : Out → Prop
  | none => ∀ φ₁ φ₂, I.CompOK I.m1 I.gens1 I.comp1 φ₁ → I.CompOK I.m2 I.gens2 I.comp2 φ₂ →
      ∀ u v : GL (Fin I.n) I.field.K,
      decMat I.field.dec I.n I.n I.u = (u : Matrix _ _ _) →
      decMat I.field.dec I.n I.n I.v = (v : Matrix _ _ _) →
      ∀ (a : I.H1) (b : I.H2), u * φ₁ a ≠ v * φ₂ b
  | some (h0, sg, w, gs, k1, k2) => ∀ φ₁ φ₂, I.CompOK I.m1 I.gens1 I.comp1 φ₁ →
      I.CompOK I.m2 I.gens2 I.comp2 φ₂ → ∀ u v : GL (Fin I.n) I.field.K,
      decMat I.field.dec I.n I.n I.u = (u : Matrix _ _ _) →
      decMat I.field.dec I.n I.n I.v = (v : Matrix _ _ _) →
      ∃ (a : I.H1) (b : I.H2), I.PairRep h0 (a.1, b.1) ∧ u * φ₁ a = v * φ₂ b ∧
        (∀ (x : I.H1) (y : I.H2),
          u * φ₁ x = v * φ₂ y ↔ (a.1, b.1)⁻¹ * (x.1, y.1) ∈ I.preim φ₁ φ₂) ∧
        (∃ sg' : List (Equiv.Perm (Fin I.m1) × Equiv.Perm (Fin I.m2)),
          List.Forall₂ I.PairRep sg sg' ∧ Subgroup.closure {x | x ∈ sg'} = I.preim φ₁ φ₂) ∧
        decMat I.field.dec I.n I.n w = ((u * φ₁ a : GL (Fin I.n) I.field.K) : Matrix _ _ _) ∧
        (∃ gs' : List (GL (Fin I.n) I.field.K),
          List.Forall₂ (fun (A : FMat) (g : GL (Fin I.n) I.field.K) =>
            decMat I.field.dec I.n I.n A = (g : Matrix _ _ _)) gs gs' ∧
          Subgroup.closure {g | g ∈ gs'} = φ₁.range ⊓ φ₂.range) ∧
        (∃ k1' : List (Equiv.Perm (Fin I.m1)), List.Forall₂ (PermRep I.m1) k1 k1' ∧
          Subgroup.closure {g | g ∈ k1'} = φ₁.ker.map I.H1.subtype) ∧
        (∃ k2' : List (Equiv.Perm (Fin I.m2)), List.Forall₂ (PermRep I.m2) k2 k2' ∧
          Subgroup.closure {g | g ∈ k2'} = φ₂.ker.map I.H2.subtype)

end IntersectEncInst

end

end GroupIso.Deg2
