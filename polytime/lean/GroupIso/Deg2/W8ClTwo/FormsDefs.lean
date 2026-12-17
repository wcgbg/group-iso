import GroupIso.Deg2.W8ClTwo.Defs

/-!
# One branch in characteristic two: the answer format of the form step

The answer format and the specification of the form step `W8ClTwo.two_forms` (`W8ClTwo/Forms.lean`,
`family:projected-equation-construction`), moved unchanged from `W8ClTwo/Forms.lean` so that the files proving
`two_forms` (`Deg2/W9Forms/`) can import them:

* `FormsOut`, `encFormsOut`: the answer, `none` or a witness tuple, generator tuples, the number
  `m_B` of `F_p`-coordinates of the additive data, the values on the generators and the target;
* `FormsSpec R Q out`: the answer describes the set of elements of `D` satisfying `Q`, as the
  elements `a h` (`h ∈ ⟨S⟩`) with `δ(h) = t`, for a homomorphism `δ : ⟨S⟩ → F_p^{m_B}` with the
  listed values on the generators; `a` and `S` lie in the ambient group `qInv`.
-/

namespace GroupIso.W8ClTwo

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl
  GroupIso.Deg2.W3Cl GroupIso.W5Cl GroupIso.W7ClTwo

/-- Answers of the form step: `none`, or a witness tuple, generator tuples, the dimension `m_B` of
the additive data, its values on the generators, and the target. -/
abbrev FormsOut : Type := Option (List FMat × List (List FMat) × ℕ × List FVec × FVec)

/-- The encoding of answers of the form step. -/
abbrev encFormsOut : FormsOut ↪ List Bool :=
  encOption (encPair (encList QTMTInst.encFMat) (encPair (encList (encList QTMTInst.encFMat))
    (encPair encUnary (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec))))

/-- **The answer of the form step describes `Q`**: it is `none` and no element of `D` satisfies
`Q`, or it lists a witness `a` and generators `S` (in `qInv`) and additive data `(η_k)`, `t` of
dimension `m_B`, and there is a homomorphism `δ : ⟨S⟩ → (F_p^{m_B}, +)` with `δ(S_k) = η_k` such
that the elements of `D` satisfying `Q` are exactly the `a h` with `h ∈ ⟨S⟩` and `δ(h) = t`. -/
def FormsSpec (R : ReprRedInst) (Q : R.grp → Prop) : FormsOut → Prop
  | none => ∀ g, ¬ Q g
  | some (w, gs, mB, es, t) =>
    ∃ (a : R.Amb) (S : List R.Amb), TupRep R w a ∧ List.Forall₂ (TupRep R) gs S ∧
      a ∈ qInv R ∧ (∀ s ∈ S, s ∈ qInv R) ∧ es.length = gs.length ∧
      (∀ e ∈ es, WellFormedVec R.p 1 mB e) ∧ WellFormedVec R.p 1 mB t ∧
      ∃ δ : Subgroup.closure {h | h ∈ S} →* Multiplicative (Fin mB → ZMod R.p),
        (∀ (k : ℕ) (hk : k < S.length),
          δ ⟨S[k], Subgroup.subset_closure (List.getElem_mem hk)⟩ =
            Multiplicative.ofAdd (decVec (decFp R.p) mB (es.getD k []))) ∧
        ∀ g : R.grp, Q g ↔ ∃ (h : R.Amb) (hh : h ∈ Subgroup.closure {h | h ∈ S}),
          (g : R.Amb) = a * h ∧ δ ⟨h, hh⟩ = Multiplicative.ofAdd (decVec (decFp R.p) mB t)

end GroupIso.W8ClTwo
