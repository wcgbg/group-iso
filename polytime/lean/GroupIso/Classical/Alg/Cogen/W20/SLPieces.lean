import GroupIso.Classical.Alg.Cogen.W20.KLevel
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.FieldTheory.Finite.Basic

/-!
# The twisted tensor products of `SL_n(K)` in characteristic two are composition-disjoint

A helper for `W17Cogen.envCoverK_fqOut_linear` (`family:binary-images`), namespace
`GroupIso.W20CogenSL`. Let `K` be a finite field of characteristic two, `|K| = 2^e`, and `n ≥ 64`.
On `Mat(n, K)`, the group `SL_n(K)` acts by the twisted products
`P(i, δ₁, j, δ₂) = V_{δ₁}^{[i]} ⊗ V_{δ₂}^{[j]}` (`X ↦ A X Bᵀ`, `V_false = V`, `V_true = V^*`;
`Classical.clPairRep`). "The distinct-twist [...] cases follow from [SteinbergLectures, Theorems 41
and 43]" and "distinct Frobenius conjugates share no nontrivial simple type" (`family:binary-images`): for `i, j, i', j' < e` and `(δ₁, δ₂) ≠ (δ, δ)`, the square `P(i, δ, j, δ)` is
composition-disjoint from `P(i', δ₁, j', δ₂)` (`sq_compDisjoint`). The cases:

* both equal-twist (`i = j`, `i' = j'`): `Cited.steinberg_eqTwist_disjoint` (they are not linked);
  a trivial simple subquotient of a square is excluded by `Cited.steinberg_leviSquare_disjoint`
  (the square and the adjoint module, which has the trivial submodule of scalars, are
  composition-disjoint);
* one distinct-twist product (absolutely irreducible, `Cited.steinberg_twistProduct_absIrred`,
  of dimension `n²`) against an equal-twist product (of dimension `n²`, with the invariant
  symmetric matrices or scalars): `compDisjoint_of_full_le`;
* two distinct-twist products: their traces differ at an element `g ∈ SL_n(K)` with
  `tr g = 1`, `tr g⁻¹ = 0` (or the inverse), a product of three transvections
  (`compDisjoint_of_full_trace`).

All proved, from the cited Steinberg axioms already used by the project.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Cited Matrix

/-! ### The trace of `X ↦ A X Bᵀ` -/

section Trace

variable {k G : Type*} [Field k] [Group G] {n : ℕ}

theorem stdBasis_repr_apply (X : Matrix (Fin n) (Fin n) k) (ij : Fin n × Fin n) :
    (Matrix.stdBasis k (Fin n) (Fin n)).repr X ij = X ij.1 ij.2 := by
  classical
  refine Module.Basis.repr_apply_eq _ (fun X ij => X ij.1 ij.2) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun kl => ?_) X ij
  funext ij'
  rw [stdBasis_eq_single]
  simp only [single_apply, Finsupp.single_apply, Prod.ext_iff]

/-- **The trace of `X ↦ A X Bᵀ` is `tr A · tr B`.** -/
theorem trace_matPairRep (A B : G →* GL (Fin n) k) (g : G) :
    LinearMap.trace k _ (matPairRep A B g) =
      (A g : Matrix (Fin n) (Fin n) k).trace * (B g : Matrix (Fin n) (Fin n) k).trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (Matrix.stdBasis k (Fin n) (Fin n)), ← trace_kronecker]
  congr 1
  ext ⟨i, j⟩ ⟨k', l⟩
  rw [LinearMap.toMatrix_apply, stdBasis_repr_apply, stdBasis_eq_single, matPairRep_apply,
    kroneckerMap_apply]
  have e1 : ∀ x, ((A g : Matrix (Fin n) (Fin n) k) * single k' l (1 : k)) i x =
      if x = l then (A g : Matrix (Fin n) (Fin n) k) i k' else 0 := by
    intro x
    split_ifs with hx
    · subst hx; rw [mul_single_apply_same, mul_one]
    · simp [mul_single_apply_of_ne, hx]
  simp only [Matrix.mul_apply (M := (A g : Matrix (Fin n) (Fin n) k) * single k' l (1 : k)), e1,
    Matrix.transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Trace

/-! ### Frobenius twists and duals -/

section Twist

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem trace_twistHom (r : ℕ) (g : GL (Fin n) K) :
    (twistHom p n r g : Matrix (Fin n) (Fin n) K).trace =
      (g : Matrix (Fin n) (Fin n) K).trace ^ p ^ r := by
  have : (twistHom p n r g : Matrix (Fin n) (Fin n) K) = (g : Matrix _ _ K).map
      (iterateFrobenius K p r) := rfl
  rw [this, ← iterateFrobenius_def, Matrix.trace, Matrix.trace, map_sum]
  rfl

theorem twistHom_inv (r : ℕ) (g : GL (Fin n) K) :
    ((twistHom p n r g)⁻¹ : GL (Fin n) K) = twistHom p n r g⁻¹ := (map_inv _ _).symm

/-- The trace of a basic module: `tr(g)^{p^r}` for `V^{[r]}`, `tr(g⁻¹)^{p^r}` for its dual. -/
theorem trace_twistDualHom (r : ℕ) (d : Bool) (g : GL (Fin n) K) :
    (twistDualHom p n r d g : Matrix (Fin n) (Fin n) K).trace =
      ((if d then g⁻¹ else g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).trace ^ p ^ r := by
  cases d
  · simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte]
    exact trace_twistHom r g
  · simp only [twistDualHom, ↓reduceIte, MonoidHom.comp_apply]
    change (((twistHom p n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ.trace = _
    rw [Matrix.trace_transpose, twistHom_inv, trace_twistHom]

end Twist

/-! ### An element with `tr g = 1` and `tr g⁻¹ = 0` -/

section Elem

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

theorem single_sq {i j : Fin n} (hij : i ≠ j) :
    (1 + single i j (1 : K)) * (1 + single i j 1) = 1 := by
  have h0 : single i j (1 : K) * single i j 1 = 0 := by simp [hij.symm]
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, h0, add_zero, add_assoc,
    ← single_add, CharTwo.add_self_eq_zero, single_zero, add_zero]

/-- **An element of `SL_n(K)` with `tr g = 1` and `tr g⁻¹ = 0`** (characteristic two, `n ≥ 3`):
`g` or `g⁻¹` for `g = t₀₁ t₁₂ t₂₀`, a product of transvections, with `tr g = n + 1` and
`tr g⁻¹ = n`. -/
theorem exists_trace_one_zero (hn : 3 ≤ n) :
    ∃ g : GL (Fin n) K, g ∈ slG K n ∧ (g : Matrix (Fin n) (Fin n) K).trace = 1 ∧
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).trace = 0 := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  let A : Matrix (Fin n) (Fin n) K := 1 + single i₀ i₁ 1
  let B : Matrix (Fin n) (Fin n) K := 1 + single i₁ i₂ 1
  let C : Matrix (Fin n) (Fin n) K := 1 + single i₂ i₀ 1
  have hA : A * A = 1 := single_sq h01
  have hB : B * B = 1 := single_sq h12
  have hC : C * C = 1 := single_sq h02.symm
  have hM : (A * B * C) * (C * B * A) = 1 := by
    rw [show A * B * C * (C * B * A) = A * (B * (C * C) * B) * A by noncomm_ring, hC, mul_one,
      hB, mul_one, hA]
  have hM' : (C * B * A) * (A * B * C) = 1 := by
    rw [show C * B * A * (A * B * C) = C * (B * (A * A) * B) * C by noncomm_ring, hA, mul_one,
      hB, mul_one, hC]
  let g₀ : GL (Fin n) K := ⟨A * B * C, C * B * A, hM, hM'⟩
  have hdet : g₀ ∈ slG K n := by
    show (Matrix.GeneralLinearGroup.det g₀) = 1
    apply Units.ext
    change (A * B * C).det = 1
    rw [det_mul, det_mul]
    simp only [A, B, C]
    rw [show (1 : Matrix (Fin n) (Fin n) K) + single i₀ i₁ 1 = transvection i₀ i₁ 1 from rfl,
      show (1 : Matrix (Fin n) (Fin n) K) + single i₁ i₂ 1 = transvection i₁ i₂ 1 from rfl,
      show (1 : Matrix (Fin n) (Fin n) K) + single i₂ i₀ 1 = transvection i₂ i₀ 1 from rfl,
      det_transvection_of_ne _ _ h01, det_transvection_of_ne _ _ h12,
      det_transvection_of_ne _ _ h02.symm, one_mul, one_mul]
  -- the traces
  have htr : (A * B * C).trace = (n : K) + 1 := by
    simp only [A, B, C, add_mul, mul_add, one_mul, mul_one]
    simp [single_mul_single_of_ne, h01, h12, h02, h01.symm, h02.symm, trace_add,
      trace_single_eq_of_ne, trace_single_eq_same]
  have htr' : (C * B * A).trace = (n : K) := by
    simp only [A, B, C, add_mul, mul_add, one_mul, mul_one]
    simp [single_mul_single_of_ne, h01, h12, h12.symm, h02.symm, trace_add,
      trace_single_eq_of_ne]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn0 : (n : K) = 0 := by
      rw [hm, Nat.cast_add, CharTwo.add_self_eq_zero]
    refine ⟨g₀, hdet, ?_, ?_⟩
    · change (A * B * C).trace = 1
      rw [htr, hn0, zero_add]
    · change (C * B * A).trace = 0
      rw [htr', hn0]
  · have hn1 : (n : K) = 1 := by
      rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul, zero_add,
        Nat.cast_one]
    refine ⟨g₀⁻¹, (slG K n).inv_mem hdet, ?_, ?_⟩
    · change (C * B * A).trace = 1
      rw [htr', hn1]
    · rw [inv_inv]
      change (A * B * C).trace = 0
      rw [htr, hn1, CharTwo.add_self_eq_zero]

end Elem

/-! ### Invariant subspaces of the equal-twist products -/

section EqTwist

variable {k G : Type*} [Field k] [Group G] {n : ℕ}

/-- The symmetric matrices are invariant under `X ↦ A X Aᵀ`. -/
def symSub (k : Type*) [Field k] (n : ℕ) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X | Xᵀ = X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_add, hX, hY]
  zero_mem' := transpose_zero
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_smul, hX]

/-- The scalar matrices. -/
def scalSub (k : Type*) [Field k] (n : ℕ) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k {1}

theorem symSub_ne_bot : symSub k n ≠ ⊥ ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact Or.inr h
  left
  intro hb
  have : (1 : Matrix (Fin n) (Fin n) k) ∈ symSub k n := transpose_one
  rw [hb, Submodule.mem_bot] at this
  have := congrFun (congrFun this ⟨0, h⟩) ⟨0, h⟩
  simp at this

theorem symSub_ne_top (hn : 2 ≤ n) : symSub k n ≠ ⊤ := by
  classical
  intro ht
  have : (single (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (1 : k)) ∈ symSub k n := by rw [ht]; trivial
  have := congrFun (congrFun this ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [Matrix.transpose_apply, Fin.ext_iff] at this

theorem scalSub_ne_bot (hn : 1 ≤ n) : scalSub k n ≠ ⊥ := by
  intro hb
  have : (1 : Matrix (Fin n) (Fin n) k) ∈ scalSub k n := Submodule.subset_span rfl
  rw [hb, Submodule.mem_bot] at this
  have := congrFun (congrFun this ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at this

theorem scalSub_ne_top (hn : 2 ≤ n) : scalSub k n ≠ ⊤ := by
  classical
  intro ht
  have : (single (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (1 : k)) ∈ scalSub k n := by
    rw [ht]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
  have := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [Fin.ext_iff] at this

end EqTwist

/-! ### The pieces of `SL_n(K)` -/

section Pieces

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

local notation "SLF" => (ClForm.linear : ClForm K n)

/-- The piece `V_{δ₁}^{[i]} ⊗ V_{δ₂}^{[j]}` of `SL_n(K)` on `Mat(n, K)`. -/
noncomputable abbrev slPair (i : ℕ) (δ₁ : Bool) (j : ℕ) (δ₂ : Bool) :
    Representation K (SLF).derived (Matrix (Fin n) (Fin n) K) :=
  clPairRep 2 SLF i δ₁ j δ₂

omit [Fintype K] in
theorem slPair_apply (i : ℕ) (δ₁ : Bool) (j : ℕ) (δ₂ : Bool) (g : (SLF).derived)
    (X : Matrix (Fin n) (Fin n) K) :
    slPair i δ₁ j δ₂ g X =
      (twistDualHom 2 n i δ₁ (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      (twistDualHom 2 n j δ₂ (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl

omit [Fintype K] in
/-- The equal-twist squares are invariant on the symmetric matrices. -/
theorem slPair_sym (i : ℕ) (δ : Bool) (g : (SLF).derived) :
    ∀ X ∈ symSub K n, slPair i δ i δ g X ∈ symSub K n := by
  intro X hX
  rw [slPair_apply]
  change (_ * X * _)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, show Xᵀ = X from hX, Matrix.mul_assoc]

omit [Fintype K] in
/-- The equal-twist adjoint products are invariant on the scalars. -/
theorem slPair_scal (i : ℕ) (δ₁ δ₂ : Bool) (h : δ₁ ≠ δ₂) (g : (SLF).derived) :
    ∀ X ∈ scalSub K n, slPair i δ₁ i δ₂ g X ∈ scalSub K n := by
  intro X hX
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hX
  rw [map_smul]
  refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
  show slPair i δ₁ i δ₂ g 1 = 1
  rw [slPair_apply, mul_one]
  set u := twistHom 2 n i (g : GL (Fin n) K)
  cases δ₁ <;> cases δ₂ <;> simp only [ne_eq, not_true_eq_false] at h
  · show (u : Matrix (Fin n) (Fin n) K) * ((u⁻¹ : GL (Fin n) K) : Matrix _ _ K)ᵀᵀ = 1
    rw [transpose_transpose, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · show ((u⁻¹ : GL (Fin n) K) : Matrix _ _ K)ᵀ * (u : Matrix (Fin n) (Fin n) K)ᵀ = 1
    rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]

omit [Fintype K] in
theorem twistHom_mem_slG (i : ℕ) {g : GL (Fin n) K} (hg : g ∈ slG K n) :
    twistHom 2 n i g ∈ slG K n := by
  have hg' : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.1 hg)
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  change (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K 2 i)).det = 1
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hg', map_one]

/-- The Frobenius twist `g ↦ g^{[i]}` of `SL_n(K)`. -/
noncomputable def frobSL (i : ℕ) : (SLF).derived →* (SLF).derived :=
  ((twistHom 2 n i).comp (SLF).derived.subtype).codRestrict _ fun g =>
    twistHom_mem_slG i g.2

omit [Fintype K] in
theorem frobSL_val (i : ℕ) (g : (SLF).derived) :
    ((frobSL i g : (SLF).derived) : GL (Fin n) K) = twistHom 2 n i (g : GL (Fin n) K) := rfl

omit [Fintype K] in
theorem twistHom_zero (g : GL (Fin n) K) : twistHom 2 n 0 g = g := by
  ext i j
  simp [twistHom]

omit [Fintype K] in
theorem twistHom_twistHom (i r : ℕ) (g : GL (Fin n) K) :
    twistHom 2 n i (twistHom 2 n r g) = twistHom 2 n (i + r) g := by
  ext a b
  simp only [twistHom, Matrix.GeneralLinearGroup.map_apply, iterateFrobenius_def]
  rw [← pow_mul, ← pow_add, add_comm]

theorem frobSL_surj {e : ℕ} (he : Fintype.card K = 2 ^ e) (i : ℕ) :
    Function.Surjective (frobSL (K := K) (n := n) i) := by
  intro h
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, pow_zero] at he
      exact absurd he (Fintype.one_lt_card).ne'
    · exact h0
  refine ⟨frobSL (e * i - i) h, Subtype.ext ?_⟩
  rw [frobSL_val, frobSL_val, twistHom_twistHom, show i + (e * i - i) = e * i by
    have : i ≤ e * i := Nat.le_mul_of_pos_left i he1
    omega]
  ext a b
  simp only [twistHom, Matrix.GeneralLinearGroup.map_apply, iterateFrobenius_def]
  rw [pow_mul, ← he, FiniteField.pow_card_pow]

omit [Fintype K] in
/-- **Untwisting**: `V_δ^{[i]} ⊗ V_δ^{[i]}` is the square `V_δ ⊗ V_δ` composed with the Frobenius
twist of the group. -/
theorem slPair_twist (i : ℕ) (δ₁ δ₂ : Bool) :
    slPair (K := K) (n := n) i δ₁ i δ₂ = (slPair (K := K) (n := n) 0 δ₁ 0 δ₂).comp (frobSL i) := by
  have key : ∀ (d : Bool) (g : (SLF).derived), twistDualHom 2 n i d (g : GL (Fin n) K) =
      twistDualHom 2 n 0 d ((frobSL i g : (SLF).derived) : GL (Fin n) K) := by
    intro d g
    rw [frobSL_val]
    cases d <;> simp [twistDualHom, twistHom_zero]
  ext g X : 2
  rw [MonoidHom.comp_apply, slPair_apply, slPair_apply, key δ₁, key δ₂]

/-- A trivial simple subquotient is isomorphic to the trivial line. -/
theorem subquotIso_trivial {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
    {ρ : Representation k G W} {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P)
    (htriv : ∀ g, ∀ x ∈ N, ρ g x - x ∈ P) :
    SubquotIso ρ N P (Representation.trivial k G k) ⊤ ⊥ := by
  obtain ⟨v, hvN, hvP⟩ := IsConcreteLE.exists_of_lt hs.le
  obtain ⟨ℓ, hℓP, hℓv⟩ : ∃ ℓ : Module.Dual k W, (∀ x ∈ P, ℓ x = 0) ∧ ℓ v = 1 := by
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := Submodule.exists_le_ker_of_notMem hvP
    refine ⟨(ℓ v)⁻¹ • ℓ, fun x hx => ?_, ?_⟩
    · rw [LinearMap.smul_apply, show ℓ x = 0 from hℓ2 hx, smul_zero]
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓ1]
  -- `N = P + K v`
  have hN : ∀ x ∈ N, x - ℓ x • v ∈ P := by
    set X : Submodule k W := P ⊔ Submodule.span k {v}
    have hXinv : ∀ g, ∀ x ∈ X, ρ g x ∈ X := by
      intro g x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_add, map_smul]
      refine X.add_mem (Submodule.mem_sup_left (hs.invP g y hy)) ?_
      have h1 : ρ g v = (ρ g v - v) + v := by abel
      rw [h1, smul_add]
      exact X.add_mem (Submodule.mem_sup_left (P.smul_mem c (htriv g v hvN)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)))
    have hXN : X ≤ N := sup_le hs.le.le (Submodule.span_le.2 (by simpa using hvN))
    rcases hs.simple X le_sup_left hXN hXinv with h | h
    · exact absurd (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)) hvP
    · intro x hx
      rw [← h] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_add, map_smul, hℓP y hy, hℓv, zero_add, smul_eq_mul, mul_one, add_sub_cancel_right]
      exact hy
  refine ⟨ℓ, fun _ _ => trivial, fun x hx => ?_, fun y _ => ⟨y • v, N.smul_mem y hvN, ?_⟩,
    fun g x hx => ?_⟩
  · rw [Submodule.mem_bot]
    constructor
    · intro h0
      have := hN x hx
      rwa [h0, zero_smul, sub_zero] at this
    · exact hℓP x
  · rw [map_smul, hℓv, smul_eq_mul, mul_one, sub_self]
    exact zero_mem _
  · rw [Submodule.mem_bot, Representation.trivial_apply, ← map_sub]
    exact hℓP _ (htriv g x hx)

/-- The trivial line is a simple subquotient of itself. -/
theorem isSimpleSubquot_trivial {k G : Type*} [Field k] [Group G] :
    IsSimpleSubquot (Representation.trivial k G k) ⊤ ⊥ where
  le := bot_lt_top
  invN _ _ _ := trivial
  invP g x hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  simple X _ _ _ := by
    rcases eq_bot_or_eq_top (X : Ideal k) with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- **The square has no trivial simple subquotient**: it is composition-disjoint from the adjoint
module (`Cited.steinberg_leviSquare_disjoint`, twist `0`), whose scalars are a trivial submodule;
twisted squares are squares composed with the Frobenius twist of the group. -/
theorem slSquare_nontriv (hn : 64 ≤ n) {e : ℕ} (he : Fintype.card K = 2 ^ e) (i : ℕ) (δ : Bool)
    {N P : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hs : IsSimpleSubquot (slPair (K := K) (n := n) i δ i δ) N P) :
    IsNontrivSubquot (slPair (K := K) (n := n) i δ i δ) N P := by
  by_contra hnt
  have htriv : ∀ g, ∀ x ∈ N, slPair (K := K) (n := n) i δ i δ g x - x ∈ P := by
    intro g x hx
    by_contra h
    exact hnt ⟨g, x, hx, h⟩
  rw [slPair_twist] at hs htriv
  have hs0 := isSimpleSubquot_of_comp _ (frobSL_surj he i) hs
  have htriv0 : ∀ g, ∀ x ∈ N, slPair (K := K) (n := n) 0 δ 0 δ g x - x ∈ P := by
    intro g x hx
    obtain ⟨h, rfl⟩ := frobSL_surj he i g
    exact htriv h x hx
  -- the square at twist `0` is composition-disjoint from the trivial line
  obtain ⟨d1, d2, d3, d4⟩ := Cited.steinberg_leviSquare_disjoint (K := K) (m := n) (by omega) 0
    (SLF).derived le_rfl
  have hadj : ∀ g : (SLF).derived, (matPairRep ((SLF).derived.subtype)
      ((twistDualHom 2 n 0 true).comp (SLF).derived.subtype)) g 1 = 1 := by
    intro g
    rw [matPairRep_apply, mul_one]
    change (g : GL (Fin n) K).val * (((twistHom 2 n 0 (g : GL (Fin n) K))⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K)ᵀᵀ = 1
    rw [transpose_transpose, twistHom_zero, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsq : CompDisjoint (slPair (K := K) (n := n) 0 δ 0 δ) ⊤
      (matPairRep ((SLF).derived.subtype)
        ((twistDualHom 2 n 0 true).comp (SLF).derived.subtype)) ⊤ := by
    have e0 : ∀ g : (SLF).derived, twistDualHom 2 n 0 false (g : GL (Fin n) K) =
        (SLF).derived.subtype g := fun g => twistHom_zero _
    cases δ
    · have : slPair (K := K) (n := n) 0 false 0 false = matPairRep ((SLF).derived.subtype)
          ((SLF).derived.subtype) := by
        ext g X : 2
        rw [slPair_apply, matPairRep_apply, e0]
      rw [this]
      exact d2
    · have : slPair (K := K) (n := n) 0 true 0 true = matPairRep
          ((twistDualHom 2 n 0 true).comp (SLF).derived.subtype)
          ((twistDualHom 2 n 0 true).comp (SLF).derived.subtype) := by
        ext g X : 2
        rw [slPair_apply, matPairRep_apply]
        rfl
      rw [this]
      exact W4SqR.compDisjoint_symm d4
  have htr := W4SqR.compDisjoint_trivial_right (ρ' := Representation.trivial K (SLF).derived K)
    (U' := ⊤) (1 : Matrix (Fin n) (Fin n) K) (by
      intro h0
      have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this) trivial hadj (fun _ _ _ => rfl) hsq
  exact htr N P ⊤ ⊥ le_top le_rfl hs0 isSimpleSubquot_trivial (subquotIso_trivial hs0 htriv0)

theorem not_modEq_of_lt {e i j : ℕ} (hi : i < e) (hj : j < e) (hij : i ≠ j) : ¬i ≡ j [MOD e] := by
  intro h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact hij h

omit [CharP K 2] in
theorem twistPeriod_eq {e : ℕ} (he : Fintype.card K = 2 ^ e) :
    twistPeriod 2 (SLF) = e := by
  simp only [twistPeriod, he]
  exact Nat.log_pow (by norm_num) e

theorem slPair_full (hn : 64 ≤ n) {e : ℕ} (he : Fintype.card K = 2 ^ e) {i j : ℕ} (hi : i < e)
    (hj : j < e) (hij : i ≠ j) (δ₁ δ₂ : Bool) :
    envAlg (slPair (K := K) (n := n) i δ₁ j δ₂) = ⊤ :=
  Cited.steinberg_twistProduct_absIrred (p := 2) (SLF) trivial ⟨hn, trivial⟩ i j δ₁ δ₂
    (by rw [twistPeriod_eq he]; exact not_modEq_of_lt hi hj hij)

omit [Fintype K] in
/-- An equal-twist product has a proper nonzero invariant subspace. -/
theorem slPair_eq_sub (hn : 64 ≤ n) (i : ℕ) (δ₁ δ₂ : Bool) :
    ∃ S : Submodule K (Matrix (Fin n) (Fin n) K),
      (∀ g, ∀ x ∈ S, slPair (K := K) (n := n) i δ₁ i δ₂ g x ∈ S) ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
  by_cases h : δ₁ = δ₂
  · subst h
    refine ⟨symSub K n, slPair_sym i δ₁, ?_, symSub_ne_top (by omega)⟩
    rcases symSub_ne_bot (k := K) (n := n) with h | h
    · exact h
    · omega
  · exact ⟨scalSub K n, slPair_scal i δ₁ δ₂ h, scalSub_ne_bot (by omega),
      scalSub_ne_top (by omega)⟩

omit [Fintype K] in
/-- The trace of a piece. -/
theorem trace_slPair (i : ℕ) (δ₁ : Bool) (j : ℕ) (δ₂ : Bool) (g : (SLF).derived) :
    LinearMap.trace K _ (slPair (K := K) (n := n) i δ₁ j δ₂ g) =
      ((if δ₁ then (g : GL (Fin n) K)⁻¹ else (g : GL (Fin n) K) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K).trace ^ 2 ^ i *
      ((if δ₂ then (g : GL (Fin n) K)⁻¹ else (g : GL (Fin n) K) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K).trace ^ 2 ^ j := by
  rw [show slPair (K := K) (n := n) i δ₁ j δ₂ = matPairRep (clBasicHom 2 (SLF) i δ₁)
    (clBasicHom 2 (SLF) j δ₂) from rfl, trace_matPairRep]
  simp only [clBasicHom, MonoidHom.comp_apply, Subgroup.coe_subtype]
  rw [trace_twistDualHom, trace_twistDualHom]

/-- **The squares are composition-disjoint from the other twisted products** (`family:binary-images`). For `i, j, i', j' < e` (`|K| = 2^e`) and `(δ₁, δ₂) ≠ (δ, δ)`, the twisted square
`V_δ^{[i]} ⊗ V_δ^{[j]}` and `V_{δ₁}^{[i']} ⊗ V_{δ₂}^{[j']}` share no simple subquotient. -/
theorem sq_compDisjoint (hn : 64 ≤ n) {e : ℕ} (he : Fintype.card K = 2 ^ e) (δ : Bool)
    {i j i' j' : ℕ} (hi : i < e) (hj : j < e) (hi' : i' < e) (hj' : j' < e) (δ₁ δ₂ : Bool)
    (hne : ¬(δ₁ = δ ∧ δ₂ = δ)) :
    CompDisjoint (slPair (K := K) (n := n) i δ j δ) ⊤ (slPair (K := K) (n := n) i' δ₁ j' δ₂) ⊤ := by
  by_cases hij : i = j <;> by_cases hij' : i' = j'
  · -- two equal-twist products: not linked
    subst hij hij'
    intro N P N' P' _ _ hs hs' hiso
    refine Cited.steinberg_eqTwist_disjoint (p := 2) (SLF) trivial ⟨hn, trivial⟩ i δ δ i' δ₁ δ₂
      ?_ N P N' P' hs (slSquare_nontriv hn he i δ hs) hs' hiso
    rintro ⟨h1, -, h3⟩
    exact hne ⟨(h3 rfl).symm, ((h1.1 rfl).symm.trans (h3 rfl).symm)⟩
  · -- a square against a distinct-twist product
    subst hij
    obtain ⟨S, hS, hS0, hS1⟩ := slPair_eq_sub (K := K) hn i δ δ
    exact W4SqR.compDisjoint_symm (compDisjoint_of_full_le (slPair_full hn he hi' hj' hij' δ₁ δ₂)
      le_rfl S hS hS0 hS1)
  · -- a distinct-twist square against an equal-twist product
    subst hij'
    obtain ⟨S, hS, hS0, hS1⟩ := slPair_eq_sub (K := K) hn i' δ₁ δ₂
    exact compDisjoint_of_full_le (slPair_full hn he hi hj hij δ δ) le_rfl S hS hS0 hS1
  · -- two distinct-twist products: traces
    obtain ⟨g, hg, hg1, hg0⟩ := exists_trace_one_zero (K := K) (n := n) (by omega)
    let h : GL (Fin n) K := if δ then g⁻¹ else g
    have hh : h ∈ (SLF).derived := by
      simp only [h]; split_ifs
      · exact (slG K n).inv_mem hg
      · exact hg
    have htr : ∀ d : Bool, ((if d then h⁻¹ else h : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K).trace = if d = δ then 1 else 0 := by
      intro d
      cases d <;> cases δ
      · simpa [h] using hg1
      · simpa [h] using hg0
      · simpa [h] using hg0
      · simp only [h, ↓reduceIte, inv_inv]
        simpa using hg1
    refine compDisjoint_of_full_trace (slPair_full hn he hi hj hij δ δ)
      (slPair_full hn he hi' hj' hij' δ₁ δ₂) ⟨h, hh⟩ ?_
    rw [trace_slPair, trace_slPair]
    simp only [htr]
    by_cases h1 : δ₁ = δ
    · have h2 : δ₂ ≠ δ := fun h2 => hne ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

end Pieces

end GroupIso.W20CogenSL
