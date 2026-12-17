import GroupIso.Classical.F3ReprRed.TensorI
import GroupIso.Classical.F3ReprRed.Model
import GroupIso.Classical.F3ReprRed.Ident

/-!
# `family:representation-reduction` with clauses (i) and (iii) in full

`family_representation_reduction_full`: the specification of `family_representation_reduction`
(`ReprRedInst.Spec`), the tensor quotient presentation of `I` for `p = 2` (clause (i),
`ReprRedInst.TensorQuotPres`), and the actions of the containing full classical groups on the
binary target model (clause (iii), `F3ReprRed.FullActOK`).
-/

namespace GroupIso.Classical

open Matrix Turing.MultiTapeTM

/-- **`family:representation-reduction`, clauses (i) and (iii) in full** (`family:representation-reduction`;
clause (i) at `family:representation-reduction`, clause (iii) at `family:representation-reduction` with Definition `family:binary-target-models`). An algorithm running in polynomial time (with the unary budget `≥ p^{Σ d_i}`, so in
time `p^{O(d)} poly(ℓ)`) computes an answer such that

* the answer satisfies the specification of `family_representation_reduction`
  (`ReprRedInst.Spec`: `Q ↪ I → E`, `H^1(D, E) = 0`, the odd and binary target models of `E` in
  explicit coordinates, and the degree-one presentation of `ker π`);
* for `p = 2`, `I` is given by an explicit tensor quotient presentation `N^{⊕s}/P^{⊕s}` inside
  `M^{⊕s}` (`ReprRedInst.TensorQuotPres`);
* for `p = 2`, the containing full classical groups act on the listed target model
  (`F3ReprRed.FullActOK`): the product `∏_i FullFp I i` of the full groups of the factors, in the
  input coordinates of the natural modules (the `K_i`-linear maps preserving every `D`-invariant
  `F_p`-bilinear form; it contains the transported full classical group `GL`, `Sp`, `U`, `O`, and
  even the polar `Sp(b_Q)` of an orthogonal factor, of every classical witness,
  `F3ReprRed.fullPolar_le_fullFp`), acts on every
  summand by the same natural, dual and twisted tensor formulas as `D`, through the listed
  coordinates of the basic modules; this action preserves the numerator, the summand denominators
  and the scalar relations `C`, so it is an action on `E ≅ num / den`, and it restricts to the
  action of `D`. These are the coordinate formulas required at `family:binary-target-models`. -/
theorem family_representation_reduction_full :
    ∃ alg : ReprRedInst → ReprRedOut,
      ComputableInPolyTime alg ReprRedInst.enc ReprRedOut.enc ∧
        ∀ I : ReprRedInst, ∀ hI : I.Valid, haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          I.Spec (alg I) ∧ (I.p = 2 → I.TensorQuotPres (alg I).modI) ∧
            (I.p = 2 → F3ReprRed.FullActOK I (alg I)) := by
  obtain ⟨alg, halg, hS⟩ := family_representation_reduction_presI
  refine ⟨alg, halg, fun I hI => ?_⟩
  have : Fact I.p.Prime := ⟨hI.prime⟩
  obtain ⟨h1, h2⟩ := hS I hI
  exact ⟨h1, h2, fun hp => F3ReprRed.fullActOK_of_spec I hI (alg I) hp h1⟩

end GroupIso.Classical
