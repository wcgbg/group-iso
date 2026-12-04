import GroupIso.Cited.Structural.SteinbergLectures

/-!
# Benson–Doty: Schur–Weyl duality over finite fields, degree two

**Citation.** [BensonDoty09] D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, Arch.
Math. 93 (2009), 425–435 (arXiv:0805.1235), **Corollary 4.4**: if the field `k` has strictly more
than `r` elements, the natural maps `φ : k GL(V_k) → End_{𝔖_r}(V_k^{⊗r})` and
`ρ : k𝔖_r → End_{GL(V_k)}(V_k^{⊗r})` are surjective; the same holds with `GL(V_k)` replaced by
`SL(V_k)`. The field is arbitrary (finite or infinite) and `dim V` is arbitrary.

**Statement.** The case used is `r = 2` and the surjectivity of `φ`: for `|K| > 2` and `G = GL_n(K)`
or `SL_n(K)`, `Span_K {g ⊗ g : g ∈ G} = End_{𝔖_2}(V ⊗ V)`. In the tensor basis
`V ⊗ V ≅ Mat(n, K)`, `v ⊗ w ↦ v wᵀ`, the operator `g ⊗ g` is `X ↦ g X gᵀ` and the place
permutation is the transpose `X ↦ Xᵀ`. This is the source's own statement in coordinates (no
derived form): the source is about the finite (or abstract) group `GL(V_k)`.

**Use in the paper.**

* `family:gl-square` (`family:general-linear-symplectic-unitary-tensor-squares`: "degree-two Schur–Weyl duality: [BensonDoty09, Cor 4.4]
  proves it for `|K| > 2`"; proof of `family:gl-square`). In characteristic 2, `End_{𝔖_2}(T)` is
  `End_{K[x]}(T)`, `x = 1 + τ`.
* `family:su-square`: over the algebraic closure, the enveloping algebra of
  `SL_{2m}` on the tensor square is the swap centralizer ("the latter also follows by scalar
  extension of Lemma `family:gl-square`"); the `SL` clause covers this directly.

**Formalization status.** Axiom; to be formalized.
-/

namespace GroupIso.Cited

open GroupIso.Classical Matrix

/-- [BensonDoty09, Cor 4.4], tensor degree `r = 2`: over a field with more than two elements, the
`K`-span of `{X ↦ g X gᵀ : g ∈ G}` on `V ⊗ V = Mat(n, K)`, for `G = GL_n(K)` or `G = SL_n(K)`, is
the commutant of the swap `X ↦ Xᵀ`.

*Used at* `family:general-linear-symplectic-unitary-tensor-squares`, `family:gl-square`, `family:su-square`, and,
through `family:gl-square`, `family:binary-images` (the injectives `T`, `T/A` of the
square block of a special linear factor; `W15Cogen.sl_square_envAlg`, `W20CogenSL.exists_lift`, on
the path of `GroupIso.headline` since wave 20). -/
axiom bensonDoty09_schurWeyl_two {K : Type} [Field K] (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (n : ℕ)
    (G : Subgroup (GL (Fin n) K)) (hG : G = ⊤ ∨ G = slG K n)
    (a : Module.End K (Matrix (Fin n) (Fin n) K)) :
    a ∈ envAlg (matPairRep G.subtype G.subtype) ↔
      a * transposeEnd = transposeEnd * a

end GroupIso.Cited
