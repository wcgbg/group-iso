import GroupIso.ThreeTensor.Alg3.W6Cubic.Frob

/-!
# Additive maps between vector spaces over a finite field split into semilinear parts

A helper for `W20CogenSU.su_fqOut_injective_models` (prime-field restriction of scalars in
`family:binary-images`, `family:combined-characteristic-two-action`: "scalar restriction preserves semisimplicity since
the field extension is separable"), namespace `GroupIso.W20CogenSU`.

Let `K` be a finite field with `|K| = p^f`. Every additive (`F_p`-linear) map `φ : X → Y` between
`K`-vector spaces is uniquely a sum `φ = Σ_{i < f} φ_i` of maps `φ_i` that are semilinear for the
Frobenius powers, `φ_i(λ x) = λ^{p^i} φ_i(x)` (this is `K ⊗_{F_p} K ≅ K^f`). The parts are
`φ_i(x) = Σ_k c_{ik} φ(b_k x)` for an `F_p`-basis `b` of `K` and the inverse `c` of its Moore
matrix `(b_k^{p^j})_{k, j}`, so they inherit every equivariance of `φ` for `K`-linear actions.

* `moore`, `exists_semilinData`: the basis, its Moore matrix (invertible by Dedekind's
  independence of the distinct Frobenius powers) and its inverse.
* `semi`, `semi_add`, `semi_smul`, `sum_semi`, `semi_comm`: the parts and their properties.
* `exists_semi_ne_zero`: a nonzero map has a nonzero part.

All proved; no citation.
-/

namespace GroupIso.W20CogenSU

open GroupIso.W6Cubic Matrix

section Data

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]

/-- The Moore matrix of `b`: entry `(k, j)` is `b_k^{p^j}`. -/
noncomputable def moore {f : ℕ} (b : Fin f → K) : Matrix (Fin f) (Fin f) K :=
  fun k j => fr p j (b k)

/-- The data of the semilinear decomposition: an `F_p`-basis `b` of `K` (the coefficients `β` of
`1` and `a(λ)` of `λ b_k` are natural numbers, read in `F_p`), and the inverse `c` of the Moore
matrix of `b`, which is injective on row vectors. -/
structure SemilinData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (f : ℕ) where
  b : Fin f → K
  c : Fin f → Fin f → K
  β : Fin f → ℕ
  hc : ∀ i j : Fin f, ∑ k, c i k * fr p j (b k) = if i = j then 1 else 0
  hβ : ∑ k, (β k : K) * b k = 1
  ha : ∀ l : K, ∃ a : Fin f → Fin f → ℕ, ∀ k, l * b k = ∑ m, (a k m : K) * b m
  huniq : ∀ u : Fin f → K, (∀ j : Fin f, ∑ m, u m * fr p j (b m) = 0) → u = 0

omit [Fintype K] in
theorem fr_natCast (j n : ℕ) : fr (K := K) p j (n : K) = n := map_natCast _ n

/-- **The data of the semilinear decomposition exist** (Dedekind's independence of the Frobenius
powers `x ↦ x^{p^j}`, `j < f`, which are distinct for `|K| = p^f`). -/
theorem exists_semilinData {f : ℕ} (hK : Fintype.card K = p ^ f) :
    Nonempty (SemilinData p K f) := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hf : Module.finrank (ZMod p) K = f := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hK] at this
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le this).symm
  let bs : Module.Basis (Fin f) (ZMod p) K := Module.finBasisOfFinrankEq (ZMod p) K hf
  have hsmul : ∀ (a : ZMod p) (x : K), a • x = ((a.val : ℕ) : K) * x := by
    intro a x
    rw [Algebra.smul_def]
    congr 1
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ _
  have hrepr : ∀ x : K, x = ∑ k, ((bs.repr x k).val : K) * bs k := by
    intro x
    conv_lhs => rw [← bs.sum_repr x]
    exact Finset.sum_congr rfl fun k _ => hsmul _ _
  set M : Matrix (Fin f) (Fin f) K := moore (p := p) fun k => bs k with hM
  -- the Moore matrix is invertible
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    -- `x ↦ Σ_j v_j x^{p^j}` vanishes on the basis, hence everywhere
    have hzero : ∀ x : K, ∑ j : Fin f, v j * fr p j x = 0 := by
      intro x
      rw [hrepr x]
      simp only [map_sum, map_mul, fr_natCast, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have := congrFun hv k
      simp only [Matrix.mulVec, dotProduct, hM, moore, Pi.zero_apply] at this
      calc ∑ j : Fin f, v j * (((bs.repr x k).val : K) * fr p j (bs k))
          = ((bs.repr x k).val : K) * ∑ j : Fin f, fr p j (bs k) * v j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [this, mul_zero]
    -- Dedekind
    let χ : Fin f → (K →* K) := fun j => (fr (K := K) p j).toMonoidHom
    have hχ : Function.Injective χ := by
      intro i j hij
      by_contra hne
      obtain ⟨x, hx⟩ := fr_separates (K := K) hK hne
      exact hx (DFunLike.congr_fun hij x)
    have hli := (linearIndependent_monoidHom K K).comp χ hχ
    have hsum : ∑ j, v j • ((χ j : K →* K) : K → K) = 0 := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hzero x
    exact hv0 (funext fun j => Fintype.linearIndependent_iff.1 hli v hsum j)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨⟨fun k => bs k, fun i k => M⁻¹ i k, fun k => (bs.repr 1 k).val, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    have := congrFun (congrFun (Matrix.nonsing_inv_mul M hunit) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    rfl
  · exact (hrepr 1).symm
  · intro l
    exact ⟨fun k m => (bs.repr (l * bs k) m).val, fun k => hrepr _⟩
  · intro u hu
    by_contra hne
    exact hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨u, hne, funext fun j => by
      simp only [Matrix.vecMul, dotProduct, hM, moore, Pi.zero_apply]
      exact hu j⟩)

end Data

section Decomp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {f : ℕ}
  {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem natCast_smul_map (φ : X →+ Y) (n : ℕ) (x : X) : φ ((n : K) • x) = (n : K) • φ x := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- **The `i`-th semilinear part** `φ_i(x) = Σ_k c_{ik} φ(b_k x)`. -/
def semi (S : SemilinData p K f) (i : Fin f) (φ : X →+ Y) : X →+ Y where
  toFun x := ∑ k, S.c i k • φ (S.b k • x)
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

theorem semi_apply (S : SemilinData p K f) (i : Fin f) (φ : X →+ Y) (x : X) :
    semi S i φ x = ∑ k, S.c i k • φ (S.b k • x) := rfl

/-- **The `i`-th part is `λ ↦ λ^{p^i}`-semilinear.** -/
theorem semi_smul (S : SemilinData p K f) (i : Fin f) (φ : X →+ Y) (l : K) (x : X) :
    semi S i φ (l • x) = fr p i l • semi S i φ x := by
  obtain ⟨a, ha⟩ := S.ha l
  have hcoef : ∀ m, ∑ k, S.c i k * (a k m : K) = fr p i l * S.c i m := by
    have h := S.huniq (fun m => ∑ k, S.c i k * (a k m : K) - fr p i l * S.c i m) fun j => by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e1 : ∀ k, ∑ m, S.c i k * (a k m : K) * fr p j (S.b m) =
          S.c i k * (fr p j l * fr p j (S.b k)) := by
        intro k
        rw [← map_mul, ha k, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, fr_natCast]; ring
      simp only [e1]
      have e2 : ∑ k, S.c i k * (fr p j l * fr p j (S.b k)) =
          fr p j l * ∑ k, S.c i k * fr p j (S.b k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have e3 : ∑ m, fr p i l * S.c i m * fr p j (S.b m) =
          fr p i l * ∑ m, S.c i m * fr p j (S.b m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      rw [e2, e3, S.hc]
      split_ifs with hij
      · subst hij; ring
      · ring
    intro m
    exact sub_eq_zero.1 (congrFun h m)
  rw [semi_apply, semi_apply]
  have e : ∀ k, φ (S.b k • l • x) = ∑ m, (a k m : K) • φ (S.b m • x) := by
    intro k
    rw [smul_smul, mul_comm, ha k, Finset.sum_smul, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mul_smul, natCast_smul_map]
  simp only [e]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul, hcoef m, mul_smul]

/-- **The parts sum to the map.** -/
theorem sum_semi (S : SemilinData p K f) (φ : X →+ Y) (x : X) :
    ∑ i, semi S i φ x = φ x := by
  have hγ : ∀ k, ∑ i, S.c i k = (S.β k : K) := by
    have h := S.huniq (fun k => ∑ i, S.c i k - (S.β k : K)) fun j => by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [S.hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : ∑ m, (S.β m : K) * fr p j (S.b m) = fr p j 1 := by
        rw [← S.hβ, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, fr_natCast]
      rw [this, map_one]
      simp
    intro k
    exact sub_eq_zero.1 (congrFun h k)
  simp only [semi_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hγ]
  simp only [← natCast_smul_map, ← map_sum, smul_smul, ← Finset.sum_smul, S.hβ, one_smul]

/-- **The parts inherit equivariance** for `K`-linear operators `A` on `X` and `B` on `Y` with
`φ ∘ A = B ∘ φ` (in the form `φ(A x) - B(φ x) ∈ Z` for a `K`-subspace `Z` and `x` in a
`K`-subspace `Z₁` stable under `A`). -/
theorem semi_comm (S : SemilinData p K f) (i : Fin f) (φ : X →+ Y) (A : X →ₗ[K] X)
    (B : Y →ₗ[K] Y) (Z₁ : Submodule K X) (Z : Submodule K Y)
    (h : ∀ x ∈ Z₁, φ (A x) - B (φ x) ∈ Z) (x : X) (hx : x ∈ Z₁) :
    semi S i φ (A x) - B (semi S i φ x) ∈ Z := by
  rw [semi_apply, semi_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Z.sum_mem fun k _ => ?_
  rw [← LinearMap.map_smul A, LinearMap.map_smul B, ← smul_sub]
  exact Z.smul_mem _ (h _ (Z₁.smul_mem _ hx))

/-- The parts map a `K`-subspace into a `K`-subspace when `φ` does. -/
theorem semi_mem (S : SemilinData p K f) (i : Fin f) (φ : X →+ Y) (Z₁ : Submodule K X)
    (Z : Submodule K Y) (h : ∀ x ∈ Z₁, φ x ∈ Z) (x : X) (hx : x ∈ Z₁) :
    semi S i φ x ∈ Z := by
  rw [semi_apply]
  exact Z.sum_mem fun k _ => Z.smul_mem _ (h _ (Z₁.smul_mem _ hx))

/-- **A map that is nonzero modulo a `K`-subspace has a part that is nonzero modulo it.** -/
theorem exists_semi_not_mem (S : SemilinData p K f) (φ : X →+ Y) (Z : Submodule K Y) (x : X)
    (hx : φ x ∉ Z) : ∃ i, semi S i φ x ∉ Z := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hx (sum_semi S φ x ▸ Z.sum_mem fun i _ => h i)

end Decomp

end GroupIso.W20CogenSU
