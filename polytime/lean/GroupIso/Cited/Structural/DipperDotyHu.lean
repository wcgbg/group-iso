import GroupIso.Cited.Structural.SteinbergLectures
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Dipper–Doty–Hu: the symplectic group on tensor space, degree two

**Citation.** [DipperDotyHu] R. Dipper, S. Doty and J. Hu, *Brauer algebras, symplectic Schur
algebras and Schur–Weyl duality*, Trans. Amer. Math. Soc. 360 (2008) (arXiv:math/0503545).

* **Proposition 1.3**: for any infinite field `K` and a `2m`-dimensional space `V` with a
  nondegenerate alternating form, `ψ(K GSp(V)) = End_{B_n(-2m)}(V^{⊗n})`: the span of the
  similitude group on `V^{⊗n}` is the commutant of the Brauer algebra `B_n(-2m)`.
* **Equation (1.1)**: `ψ(K Sp(V)) = ψ(K GSp(V))` when every element of `K` has a square root in
  `K` (every similitude is a scalar times an isometry).
* `B_n(-2m)` acts on the right through generators `s_j` (the signed place swap,
  `-(… ⊗ v ⊗ w ⊗ …) ↦ … ⊗ w ⊗ v ⊗ …`) and `e_j` (contraction of positions `j, j+1` by the form,
  followed by insertion of the invariant tensor `Σ_k (v_{k'} ⊗ v_k - v_k ⊗ v_{k'})`).

**Statement.** The case used is `n = 2` over an algebraically closed field (infinite, and closed
under square roots, so (1.1) applies): `Span_F {g ⊗ g : g ∈ Sp(V)}` on `V ⊗ V` is the commutant of
`s_1` and `e_1`. In the tensor basis `V ⊗ V ≅ Mat(2m, F)`, `v ⊗ w ↦ v wᵀ`, with Gram matrix `J`:
`g ⊗ g` is `X ↦ g X gᵀ`; `s_1 = -τ`, `τ(X) = Xᵀ`; and `e_1` is `X ↦ tr(Jᵀ X) · J⁻¹` (the contraction
`v ⊗ w ↦ vᵀ J w` followed by the invariant tensor `J⁻¹`; for the basis of [DipperDotyHu, §1],
`J⁻¹ = Σ_k (v_{k'} ⊗ v_k - v_k ⊗ v_{k'})` exactly). Commutants do not see the nonzero scalars `-1`.
Any nondegenerate alternating Gram matrix is congruent to the one of the source, so the statement
is the source's own, in coordinates (no derived form): it is a statement about the abstract group
`Sp(V)` over an infinite field.

In characteristic 2, `τ = 1 + x` and `e_1` is the operator `y(t) = ℓ(x t) ω` of `family:sp-square`
(`ℓ(t + tᵀ) = tr(Jᵀ t)` and `ω = J⁻¹`), so the commutant is `End_C(T)`,
`C = K[x, y]/(x², y², xy)`, as used in `family:sp-square`.

**Use in the paper.** `family:sp-square` (`family:general-linear-symplectic-unitary-tensor-squares`: "over an algebraic closure, the
enveloping-algebra identity is the degree-two case of [DipperDotyHu, Prop 1.3]"; proof of `family:sp-square`,
including (1.1) at `family:sp-square`). Theorem 1.4 of the same paper is mentioned at `app:classical-pairing-proof`
(proof of `tensor:insertion-support`) only as background ("Here the acting groups are finite and
the fields may be small. We obtain the required containment by restricting to finite tori"); the
argument does not use it, so it is not an axiom.

**Formalization status.** Axiom; to be formalized.
-/

namespace GroupIso.Cited

open GroupIso.Classical Matrix

/-- The Brauer generator `e_1` on `V ⊗ V = Mat(n, F)` for the form with Gram matrix `J`:
`X ↦ tr(Jᵀ X) · J⁻¹`, the contraction `v ⊗ w ↦ vᵀ J w` followed by insertion of the invariant
tensor `J⁻¹`. -/
noncomputable def brauerContraction {F : Type*} [Field F] {n : ℕ} (J : Matrix (Fin n) (Fin n) F) :
    Module.End F (Matrix (Fin n) (Fin n) F) where
  toFun X := (Jᵀ * X).trace • J⁻¹
  map_add' X Y := by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, smul_smul]

/-- [DipperDotyHu, Prop 1.3 with Eq. (1.1)], tensor degree two: over an algebraically closed field,
for a nondegenerate alternating Gram matrix `J` of size `2m`, the `F`-span of
`{X ↦ g X gᵀ : g ∈ Sp(J)}` on `V ⊗ V = Mat(2m, F)` is the commutant of the swap `X ↦ Xᵀ` and of
the Brauer contraction `X ↦ tr(Jᵀ X) · J⁻¹`.

*Used at* `family:general-linear-symplectic-unitary-tensor-squares`, `family:sp-square`. -/
axiom dipperDotyHu_sp_schurWeyl_two {F : Type} [Field F] [IsAlgClosed F] {m : ℕ}
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (hJ : (ClForm.symplectic J).Valid)
    (a : Module.End F (Matrix (Fin (2 * m)) (Fin (2 * m)) F)) :
    a ∈ envAlg (matPairRep (spG J).subtype (spG J).subtype) ↔
      a * transposeEnd = transposeEnd * a ∧ a * brauerContraction J = brauerContraction J * a

end GroupIso.Cited
