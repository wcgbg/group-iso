import GroupIso.Prelim.QTMT
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Nat.Log

/-!
# Local operations and additive kernels: the instance format

Definitions for `transport_local_size` (`Deg2/LocalOps.lean`), moved here unchanged so that the
algorithm of its proof (`GroupIso/W4DMisc/LocalSize*.lean`) can use them.

`transport:local-size`, proof in Appendix D, `transport:cost-one-operation`.

The first part of the lemma (all presentations and local operations of
`rewrite:common-algorithm` have a common bound) is bookkeeping about the algorithm, a proof step
of `thm:deg2`. The "in particular" interface is a family of sub-procedures with their own input
and output, stated here as `transport_local_size`:

for a permutation group `G = ⟨gens⟩ ≤ Sym(m)`, an explicit `F_pG`-module `M = F_p^n`, and
subgroups `S ≤ E ≤ M⁺ ⋊ G` given by generator pairs `(v, g)`, compute

1. generators of `π(S)` with lifts in `S`, and a basis of `S ∩ M`;
2. membership in `S`, a compressed generating set of `S` (of length at most `log₂ |S|`), and
   generators of `S ∩ π⁻¹(J)` for a given `J ≤ π(S)`;
3. a solution of a linear correction equation `A u = b` with `(u, 1) ∈ S ∩ M`.

Groups are permutation groups (`Repr/PermGroup.lean`), so for these groups the bound
`p^{O(d)} poly(ℓ, log p)` is polynomial in the encoded length; the translation space `M` is never
enumerated.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

noncomputable section

/-- The action of `G` on `M = K^n` through matrices, as automorphisms of the additive group
written multiplicatively (the input of `SemidirectProduct`). -/
def matAut {G K : Type*} [Group G] [CommRing K] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) K) :
    G →* MulAut (Multiplicative (Fin n → K)) where
  toFun g := AddEquiv.toMultiplicative
    { toFun := fun v => (ρ g).mulVec v
      invFun := fun v => (ρ g⁻¹).mulVec v
      left_inv := fun v => by
        simp only [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
      right_inv := fun v => by
        simp only [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
      map_add' := fun v w => Matrix.mulVec_add _ _ _ }
  map_one' := by ext v; simp [AddEquiv.toMultiplicative]
  map_mul' g h := by ext v; simp [AddEquiv.toMultiplicative, Matrix.mulVec_mulVec]

/-- An instance of the interface of `transport:local-size`. -/
structure AffGroupInst where
  p : ℕ
  m : ℕ
  /-- Generators of `G ≤ Sym(m)`. -/
  gGens : List (List ℕ)
  /-- `dim M`. -/
  n : ℕ
  /-- `act[j]` is the matrix of `gGens[j]` on `M`. -/
  act : List FMat
  /-- Generator pairs `(v, g)` of `E` and of `S`. -/
  eGens : List (FVec × List ℕ)
  sGens : List (FVec × List ℕ)
  /-- A membership query. -/
  query : FVec × List ℕ
  /-- Generators of `J ≤ π(S)`. -/
  jGens : List (List ℕ)
  /-- A linear correction equation `A u = b`. -/
  corrA : FMat
  corrB : FVec

namespace AffGroupInst

/-- The flat tuple form. -/
abbrev Tuple : Type :=
  ℕ × ℕ × List (List ℕ) × ℕ × List FMat × List (FVec × List ℕ) × List (FVec × List ℕ) ×
    (FVec × List ℕ) × List (List ℕ) × FMat × FVec

/-- Instances as tuples. -/
def equivTuple : AffGroupInst ≃ Tuple where
  toFun I := (I.p, I.m, I.gGens, I.n, I.act, I.eGens, I.sGens, I.query, I.jGens, I.corrA, I.corrB)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of pairs. -/
abbrev encPairElt : FVec × List ℕ ↪ List Bool := encPair QTMTInst.encFVec (encList encUnary)

/-- The encoding of instances. -/
def enc : AffGroupInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encUnary (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
      (encPair (encList QTMTInst.encFMat) (encPair (encList encPairElt)
        (encPair (encList encPairElt) (encPair encPairElt (encPair (encList (encList encUnary))
          (encPair QTMTInst.encFMat QTMTInst.encFVec))))))))))

/-- Outputs: lifts generating `π(S)`; a basis of `S ∩ M`; the membership answer; a compressed
generating set of `S`; generators of `S ∩ π⁻¹(J)`; a solution of the correction equation. -/
abbrev Out : Type :=
  List (FVec × List ℕ) × List FVec × Bool × List (FVec × List ℕ) × List (FVec × List ℕ) ×
    Option FVec

/-- The encoding of outputs. -/
abbrev encOut : Out ↪ List Bool :=
  encPair (encList encPairElt) (encPair (encList QTMTInst.encFVec) (encPair encBool
    (encPair (encList encPairElt) (encPair (encList encPairElt) (encOption QTMTInst.encFVec)))))

variable (I : AffGroupInst)

/-- The group `G`. -/
abbrev G : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.gGens

/-- The `F_pG`-module structure on `M`, given on the generators. -/
def RepOK (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)) : Prop :=
  HomOnGens I.gGens (I.act.map (decMat (decFp I.p) I.n I.n)) ρ

/-- The semidirect product `M⁺ ⋊ G`. -/
abbrev SD (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)) : Type :=
  Multiplicative (Fin I.n → ZMod I.p) ⋊[matAut ρ] I.G

variable {I}

/-- A listed pair `(v, g)` represents the element `x` of `M⁺ ⋊ G`. -/
def PairRep {ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)} (q : FVec × List ℕ)
    (x : I.SD ρ) : Prop :=
  Multiplicative.toAdd x.left = decVec (decFp I.p) I.n q.1 ∧ PermRep I.m q.2 x.right.1

variable (I)

/-- The subgroup generated by listed pairs. -/
def pairGroup (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)) (qs : List (FVec × List ℕ)) :
    Subgroup (I.SD ρ) :=
  Subgroup.closure {x | ∃ q ∈ qs, PairRep q x}

/-- Validity: `p` prime, well-formed data, the listed matrices define a representation, every
listed pair or permutation represents an element of `G`, `S ≤ E`, and `J ≤ π(S)`. -/
structure Valid : Prop where
  prime : I.p.Prime
  perms : PermsOK I.m I.gGens
  act_len : I.act.length = I.gGens.length
  act_wf : ∀ A ∈ I.act, WellFormedMat I.p 1 I.n I.n A
  rep : ∃ ρ, I.RepOK ρ
  pairs : ∀ q ∈ I.eGens ++ I.sGens ++ [I.query], WellFormedVec I.p 1 I.n q.1 ∧
    ∃ σ, PermRep I.m q.2 σ ∧ σ ∈ I.G
  jgens : ∀ l ∈ I.jGens, ∃ σ, PermRep I.m l σ ∧ σ ∈ I.G
  corr_wf : WellFormedMat I.p 1 I.corrA.length I.n I.corrA ∧
    WellFormedVec I.p 1 I.corrA.length I.corrB
  S_le_E : ∀ ρ, I.RepOK ρ → I.pairGroup ρ I.sGens ≤ I.pairGroup ρ I.eGens
  J_le : ∀ ρ, I.RepOK ρ → ∀ l ∈ I.jGens, ∀ σ : I.G, PermRep I.m l σ.1 →
    σ ∈ (I.pairGroup ρ I.sGens).map (SemidirectProduct.rightHom)

/-- The specification of the outputs (items (i)–(iii) of `transport:local-size`). -/
def Spec (out : Out) : Prop :=
  ∀ ρ, I.RepOK ρ →
    let S := I.pairGroup ρ I.sGens
    let SM : Set (Fin I.n → ZMod I.p) := {v | SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ S}
    -- (i) lifts in `S` generating `π(S)`
    (∃ xs : List (I.SD ρ), List.Forall₂ PairRep out.1 xs ∧ (∀ x ∈ xs, x ∈ S) ∧
      Subgroup.closure {g | ∃ x ∈ xs, x.right = g} = S.map SemidirectProduct.rightHom) ∧
    -- (i) a basis of `S ∩ M`
    (LinearIndependent (ZMod I.p) (fun k : Fin out.2.1.length => decVec (decFp I.p) I.n out.2.1[k]) ∧
      ((Submodule.span (ZMod I.p) {v | ∃ u ∈ out.2.1, decVec (decFp I.p) I.n u = v} :
        Submodule (ZMod I.p) (Fin I.n → ZMod I.p)) : Set (Fin I.n → ZMod I.p)) = SM) ∧
    -- (ii) membership
    (out.2.2.1 = true ↔ ∃ x, PairRep I.query x ∧ x ∈ S) ∧
    -- (ii) compression
    (∃ xs : List (I.SD ρ), List.Forall₂ PairRep out.2.2.2.1 xs ∧
      Subgroup.closure {x | x ∈ xs} = S ∧ xs.length ≤ Nat.log 2 (Nat.card S)) ∧
    -- (ii) generators of `S ∩ π⁻¹(J)`
    (∃ xs : List (I.SD ρ), List.Forall₂ PairRep out.2.2.2.2.1 xs ∧
      Subgroup.closure {x | x ∈ xs} =
        S ⊓ (Subgroup.closure {σ : I.G | ∃ l ∈ I.jGens, PermRep I.m l σ.1}).comap
          SemidirectProduct.rightHom) ∧
    -- (iii) the correction equation in the additive kernel
    (match out.2.2.2.2.2 with
      | none => ∀ u ∈ SM, (decMat (decFp I.p) I.corrA.length I.n I.corrA).mulVec u ≠
          decVec (decFp I.p) I.corrA.length I.corrB
      | some u => decVec (decFp I.p) I.n u ∈ SM ∧
          (decMat (decFp I.p) I.corrA.length I.n I.corrA).mulVec (decVec (decFp I.p) I.n u) =
            decVec (decFp I.p) I.corrA.length I.corrB)

end AffGroupInst

end

end GroupIso.Deg2
