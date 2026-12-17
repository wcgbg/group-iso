import GroupIso.Prelim.QTMT
import GroupIso.Repr.PermGroup

/-!
# The instance format of `struct:additive-kernel`. The definitions below were moved unchanged from `Prelim/PrelimRest.lean`, so
that the algorithm (`GroupIsoSec/AddKer/`) can use them while `Prelim/PrelimRest.lean`
imports the algorithm.

* `AddKerInst`: `H = ⟨S⟩ ≤ Sym(m)` and the values `η(s) ∈ F_p^{mB}` on the generators, with
  `AddKerInst.Valid` and `AddKerInst.Spec`.
-/

namespace GroupIso.GroupIsoSec

open Turing.MultiTapeTM

/-- An instance of `struct:additive-kernel`: `H = ⟨S⟩ ≤ Sym(m)` and the values `η(s) ∈ F_p^{mB}`
on the generators. -/
structure AddKerInst where
  m : ℕ
  gens : List (List ℕ)
  p : ℕ
  mB : ℕ
  eta : List FVec

namespace AddKerInst

/-- Instances as tuples. -/
def equivTuple : AddKerInst ≃ ℕ × List (List ℕ) × ℕ × ℕ × List FVec where
  toFun I := (I.m, I.gens, I.p, I.mB, I.eta)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : AddKerInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
      (encPair encUnary (encList QTMTInst.encFVec)))))

/-- Answers: a basis of `η(H)`, lifts of its vectors, and generators of `ker η`. -/
abbrev Out := List FVec × List (List ℕ) × List (List ℕ)

/-- The encoding of answers. -/
abbrev encOut : Out ↪ List Bool :=
  encPair (encList QTMTInst.encFVec) (encPair (encList (encList encUnary))
    (encList (encList encUnary)))

variable (I : AddKerInst)

/-- Homomorphisms `η : H → (F_p^{mB}, +)` with the listed generator values. -/
def EtaOK (η : genGroup I.m I.gens →* Multiplicative (Fin I.mB → ZMod I.p)) : Prop :=
  HomOnGens I.gens (I.eta.map fun v => Multiplicative.ofAdd (decVec (decFp I.p) I.mB v)) η

/-- Validity: listed permutations and vectors, and the values extend to a homomorphism. -/
def Valid : Prop :=
  I.p.Prime ∧ PermsOK I.m I.gens ∧ I.eta.length = I.gens.length ∧
    (∀ v ∈ I.eta, WellFormedVec I.p 1 I.mB v) ∧ ∃ η, I.EtaOK η

/-- The specification: a basis `b_i` of `η(H)`, lifts `h_i` with `η(h_i) = b_i`, and generators
of `ker η`. -/
def Spec (out : Out) : Prop :=
  ∀ η, I.EtaOK η →
    LinearIndependent (ZMod I.p)
      (fun i : Fin out.1.length => decVec (decFp I.p) I.mB out.1[i]) ∧
    Submodule.span (ZMod I.p) {v | ∃ w ∈ out.1, decVec (decFp I.p) I.mB w = v} =
      Submodule.span (ZMod I.p) (Set.range fun h => (η h).toAdd) ∧
    (∃ hs : List (genGroup I.m I.gens), List.Forall₂ (fun l h => PermRep I.m l h.1) out.2.1 hs ∧
      List.Forall₂ (fun w h => decVec (decFp I.p) I.mB w = (η h).toAdd) out.1 hs) ∧
    ∃ ks : List (Equiv.Perm (Fin I.m)), List.Forall₂ (PermRep I.m) out.2.2 ks ∧
      ∀ g, g ∈ Subgroup.closure {x | x ∈ ks} ↔ ∃ h : genGroup I.m I.gens, h.1 = g ∧ η h = 1

end AddKerInst

end GroupIso.GroupIsoSec
