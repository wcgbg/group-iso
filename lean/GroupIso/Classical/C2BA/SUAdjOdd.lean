import GroupIso.Classical.W4AdjR.SUOddMain

/-!
# The adjoint module of the special unitary group of odd dimension in characteristic two

The odd-dimensional case of `GroupIso.Classical.su_adjoint_h1` (`family:binary-acyclic`), namespace `GroupIso.Classical.P6bC2BA`: proved (wave 4, helpers in
`Classical/W4AdjR/SUOdd*.lean`, namespace `GroupIso.W4AdjR`). The even-dimensional case is
`su_adjoint_h1_even` (`SUAdjEven.lean`).
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical Matrix

/-- **The adjoint module of the special unitary group, odd dimension** (`family:binary-acyclic`):
for a nondegenerate Hermitian form `H` of odd dimension `n` in the stable range,
`H^1(SU_n(K/K₀), End_K(V)) = 0`, with `g` acting by conjugation, given `family:finite-gl` (i) for
the intermediate groups `SL_m(K) ≤ G ≤ GL_m(K)` (the hypothesis `hGL` of `su_adjoint_h1`).

Proved (`W4AdjR.su_adjoint_h1_odd'`), following the paper's argument (`family:binary-acyclic`) in the
coordinates `V = (E ⊕ E^{\bar *}) ⊕ K t` with Gram matrix `diag([[0, 1], [1, 0]], 1)` (reached from
an orthonormal basis, `unitary_frame`), `dim E = m = (n - 1)/2 ≥ 32`:

* the parabolic `parO` stabilizing `E` has odd index (its center `u(0, Z)` is a `2`-group fixing
  only the trivial coset); we restrict further to `parO0 = levO(detK0) · u(X, Z)`, of odd index
  in `parO` (a kernel of a homomorphism to `K^×`), whose Levi `diag(A, A^{-†}, 1)`, `det A ∈ K₀`,
  is the part of the paper's Levi on which `χ = det^{q₀ - 1}` is trivial;
* Levi normalization (`levi_suO`): every block of `End_K(V)` is a twisted tensor product of
  length at most two for `SL_m(K) ≤ detK0 ≤ GL_m(K)`, so `hGL` applies (the block `End_K(K t)` is
  the empty tensor product);
* the center (`center_suO`): the block `End_K(E ⊕ E^{\bar *})` is the even-dimensional
  `radical_su` (`Z ↦ a Z`, the first-half projector), the vector blocks and `End_K(K t)` vanish
  by Hom matching;
* the non-central radical (`noncentral_suO`): the value at `u(X, Z)` depends only on `X`, the
  blocks give `a X`, `b X^†`, the cocycle identity gives `(a + b)(X Y^† + Y X^†) = 0`, so
  `a = b`, and the projector onto `K t` removes these values; the remaining top block is additive
  and vanishes;
* odd-index restriction is injective in characteristic `2` (`affCoboundary_of_restrict`). -/
theorem su_adjoint_h1_odd {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} (σ : K ≃+* K)
    (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (hS : (ClForm.unitary σ H).Stable) (hn : Odd n)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype)) :
    H1Zero (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 true) := by
  obtain ⟨k, rfl⟩ := hn
  have h64 := hS.1
  exact W4AdjR.su_adjoint_h1_odd' (m := k) σ H hV (by ring) (by omega) hGL

end GroupIso.Classical.P6bC2BA
