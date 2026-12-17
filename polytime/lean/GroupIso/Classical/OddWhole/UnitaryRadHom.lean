import GroupIso.Classical.OddWhole.UnitaryDefs
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Trace.Basic

/-!
# `family:odd-whole-hom`, special unitary factors: additive equivariant maps

Helpers for the radical steps `unitary_radical_center` and `unitary_radical_odd`
(`UnitaryRadical.lean`), namespace `GroupIso.Classical.P6Unit`. The first radical grade of a
cocycle is only additive (`F_p`-linear), while `family:parabolic-hom` and
`family:finite-tensor-maps` (`family:parabolic-hom`) classify `K`-linear maps. As in the paper
(`family:parabolic-hom`, "by taking the direct sum over `s`", and `family:odd-whole-hom`, "For even unitary groups
the parameter is antihermitian and its prime-field components are `E^{[s]} ⊗_K E^{[s+f]}`"):

* `exists_semilinear_decomp`: an additive map between `K`-spaces is the sum of its
  `p^s`-semilinear components, each equivariant when the map is (a trace-dual basis of `K/F_p`).
  This is a copy of `P6Sym.exists_semilinear_decomp` (step P6, key `Sym`), which lives on another
  branch.
* `antiherm_components`: an additive map from the antihermitian matrices, equivariant for
  `B ↦ A B Aᴴ`, is `B ↦ Σ_s χ_s(B^{[s]})` with `χ_s` `K`-linear from `E^{[s]} ⊗ E^{[s+f]}`
  (`σ = Frob^f`); the antihermitian matrices span `Mat_m(K)` over `K`.
* the `K`-linear inputs: `mat_triv_hom_zero` (no invariant linear forms), `mat_dual_hom_zero`
  (dual targets, from `dual_any_hom_zero`), `mat_hom_classify2` and `vec_hom_classify` (matching
  twists, from `family_finite_tensor_maps`);
* their additive consequences: `antiherm_triv_zero`, `antiherm_dual_zero`, `antiherm_nat` (the
  matching calculation of `family:odd-whole-hom`: only `B ↦ κ B^{[a]}`, and only when `b ≡ a + f`),
  and `vec_nat` (`family:odd-whole-hom`: an additive map `E → E^{[r]}` is `κ x^{[r]}`).
-/

namespace GroupIso.Classical.P6Unit

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-! ## Frobenius powers -/

section Frob

/-- `|K| = p ^ e` with `e = log_p |K| = [K : F_p]`. -/
theorem card_eq_pow_log : Fintype.card K = p ^ Nat.log p (Fintype.card K) := by
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  rw [hn, Nat.log_pow hp.out.one_lt]

/-- `x ^ (p ^ e) = x` on `K`. -/
theorem pow_pow_log (x : K) : x ^ p ^ Nat.log p (Fintype.card K) = x := by
  rw [← card_eq_pow_log (p := p)]
  exact FiniteField.pow_card x

/-- The `e`-th iterated Frobenius is the identity of `K`. -/
theorem iterateFrobenius_log (x : K) :
    iterateFrobenius K p (Nat.log p (Fintype.card K)) x = x := by
  rw [iterateFrobenius_def]
  exact pow_pow_log x

omit [Fintype K] in
/-- Iterated Frobenius maps compose by adding exponents. -/
theorem iterateFrobenius_comp_apply (r s : ℕ) (x : K) :
    iterateFrobenius K p r (iterateFrobenius K p s x) = iterateFrobenius K p (s + r) x := by
  simp only [iterateFrobenius_def, ← pow_mul, ← pow_add]

/-- Iterated Frobenius exponents may be reduced modulo `e`. -/
theorem iterateFrobenius_mod (r : ℕ) (x : K) :
    iterateFrobenius K p (r % Nat.log p (Fintype.card K)) x = iterateFrobenius K p r x := by
  set e := Nat.log p (Fintype.card K)
  conv_rhs => rw [← Nat.mod_add_div r e]
  induction r / e with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, ← iterateFrobenius_comp_apply, ih, iterateFrobenius_log]

/-- Twists that agree modulo `e` agree. -/
theorem iterateFrobenius_eq_of_mod {a b : ℕ}
    (h : a % Nat.log p (Fintype.card K) = b % Nat.log p (Fintype.card K)) (x : K) :
    iterateFrobenius K p a x = iterateFrobenius K p b x := by
  rw [← iterateFrobenius_mod a, h, iterateFrobenius_mod]

omit [Fintype K] in
/-- Entries of `glTwistF` over `F = K`. -/
theorem glTwistF_self (m a : ℕ) (g : GL (Fin m) K) :
    glTwistF (K := K) (F := K) p m a g =
      (g : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a) := by
  ext i j
  rw [glTwistF_apply]
  rfl

end Frob

/-! ## The semilinear decomposition -/

section Semilinear

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [Fintype K] hp [CharP K p] in
/-- Additive maps commute with scalars of the prime field. -/
theorem map_natCast_smul (φ : V →+ W) (n : ℕ) (v : V) : φ ((n : K) • v) = (n : K) • φ v := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- **Semilinear decomposition** (`family:parabolic-hom`, "by taking the direct sum over `s`"). An
additive map `φ : V → W` between `K`-vector spaces is the sum over `s < e = [K : F_p]` of additive
maps `ψ s` that are `p^s`-semilinear; if `φ` intertwines two `K`-linear maps `T`, `T'`, so does
every `ψ s`. The components are `ψ s v = Σ_j b_j^{p^s} φ(b'_j v)` for an `F_p`-basis `b` of `K`
and its trace-dual basis `b'`. (A copy of `P6Sym.exists_semilinear_decomp`.) -/
theorem exists_semilinear_decomp (φ : V →+ W) :
    ∃ ψ : ℕ → V →+ W,
      (∀ v, φ v = ∑ s ∈ Finset.range (Nat.log p (Fintype.card K)), ψ s v) ∧
      (∀ s (c : K) v, ψ s (c • v) = c ^ p ^ s • ψ s v) ∧
      ∀ (T : V →ₗ[K] V) (T' : W →ₗ[K] W), (∀ v, φ (T v) = T' (φ v)) →
        ∀ s v, ψ s (T v) = T' (ψ s v) := by
  classical
  let _ := ZMod.algebra K p
  set b := Module.finBasis (ZMod p) K with hb
  set b' := b.traceDual with hb'
  have halg : ∀ t : ZMod p, algebraMap (ZMod p) K t = ((t.val : ℕ) : K) := fun t => by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    exact map_natCast _ _
  have hφt : ∀ (t : ZMod p) (w : V),
      φ (algebraMap (ZMod p) K t • w) = algebraMap (ZMod p) K t • φ w :=
    fun t w => by rw [halg]; exact map_natCast_smul φ _ w
  have hfrob : ∀ (t : ZMod p) (s : ℕ),
      (algebraMap (ZMod p) K t) ^ p ^ s = algebraMap (ZMod p) K t := by
    intro t s
    rw [← map_pow]
    congr 1
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have hexp' : ∀ x : K,
      ∑ j, algebraMap (ZMod p) K (Algebra.trace (ZMod p) K (x * b j)) * b' j = x := by
    intro x
    conv_rhs => rw [← b'.sum_repr x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.Basis.traceDual_repr_apply, Algebra.smul_def]
    rfl
  have hexp : ∀ x : K,
      ∑ j, algebraMap (ZMod p) K (Algebra.trace (ZMod p) K (x * b' j)) * b j = x := by
    intro x
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : b.repr x j = Algebra.trace (ZMod p) K (x * b' j) := by
      conv_lhs => rw [← Module.Basis.traceDual_traceDual b]
      rw [Module.Basis.traceDual_repr_apply]
      rfl
    rw [this, Algebra.smul_def]
  let ψ : ℕ → V →+ W := fun s =>
    { toFun := fun v => ∑ j, (b j) ^ p ^ s • φ (b' j • v)
      map_zero' := by simp
      map_add' := fun v w => by simp [smul_add, Finset.sum_add_distrib] }
  have hψ : ∀ s v, ψ s v = ∑ j, (b j) ^ p ^ s • φ (b' j • v) := fun _ _ => rfl
  have hφx : ∀ (x : K) (v : V), φ (x • v) =
      ∑ k, algebraMap (ZMod p) K (Algebra.trace (ZMod p) K (x * b k)) • φ (b' k • v) := by
    intro x v
    conv_lhs => rw [← hexp' x]
    rw [Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul, hφt]
  refine ⟨ψ, fun v => ?_, fun s c v => ?_, fun T T' hT s v => ?_⟩
  · have he : Module.finrank (ZMod p) K = Nat.log p (Fintype.card K) := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
      rw [ZMod.card] at h1
      rw [h1, Nat.log_pow hp.out.one_lt]
    have htr : ∀ j, ∑ s ∈ Finset.range (Nat.log p (Fintype.card K)), (b j) ^ p ^ s =
        algebraMap (ZMod p) K (Algebra.trace (ZMod p) K (b j)) := by
      intro j
      rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, ← he]
    simp only [hψ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, htr]
    have := hφx 1 v
    rw [one_smul] at this
    rw [this]
    simp only [one_mul]
  · simp only [hψ]
    have h1 : ∀ j, φ (b' j • c • v) = ∑ k, algebraMap (ZMod p) K
        (Algebra.trace (ZMod p) K (b' j * c * b k)) • φ (b' k • v) := fun j => by
      rw [smul_smul, hφx]
    simp_rw [h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have key := congrArg (iterateFrobenius K p s) (hexp (c * b k))
    rw [map_sum] at key
    simp only [map_mul, iterateFrobenius_def, hfrob] at key
    rw [← key]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 3
    ring
  · simp only [hψ, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← LinearMap.map_smul T (b' j) v, hT]

end Semilinear

/-! ## Additive maps from antihermitian matrices -/

section Antiherm

variable {m : ℕ}

omit [Fintype K] hp [CharP K p] in
/-- A nonzero `ε` with `σ ε = -ε`. -/
theorem exists_skew (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K) :
    ∃ ε : K, ε ≠ 0 ∧ σ ε = -ε := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra h
    push Not at h
    exact hσ1 (RingEquiv.ext h)
  refine ⟨x - σ x, sub_ne_zero.2 (Ne.symm hx), ?_⟩
  rw [map_sub, hσ, neg_sub]

omit [Fintype K] hp [CharP K p] in
theorem cT_sandwich (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (A Y : Matrix (Fin m) (Fin m) K) :
    cT σ (A * Y * cT σ A) = A * cT σ Y * cT σ A := by
  rw [cT_mul, cT_mul, cT_cT hσ, Matrix.mul_assoc]

omit [Fintype K] in
/-- `(A Y (A^{[f]})ᵀ)^{[t]} = A^{[t]} Y^{[t]} (A^{[t+f]})ᵀ`. -/
theorem map_sandwich (A Y : Matrix (Fin m) (Fin m) K) (s t r : ℕ) :
    (A.map (iterateFrobenius K p s) * Y * (A.map (iterateFrobenius K p t))ᵀ).map
        (iterateFrobenius K p r) =
      A.map (iterateFrobenius K p (s + r)) * Y.map (iterateFrobenius K p r) *
        (A.map (iterateFrobenius K p (t + r)))ᵀ := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_map, Matrix.map_map]
  congr 3 <;> funext x <;> exact iterateFrobenius_comp_apply _ _ x

/-- **The prime-field components of the antihermitian parameter** (`family:odd-whole-hom`: "For even
unitary groups the parameter is antihermitian and its prime-field components are
`E^{[s]} ⊗_K E^{[s+f]}`"). Let `σ = Frob^f` be an involution of `K`, `σ ≠ 1`, `p` odd, and let
`φ` be an additive function of the antihermitian matrices with `φ(A B Aᴴ) = L(A) φ(B)` for
`A ∈ G`, `L(A)` linear. Then `φ(B) = Σ_{s < e} χ_s(B^{[s]})` with `χ_s` linear and
`χ_s(A^{[s]} Y (A^{[s+f]})ᵀ) = L(A) χ_s(Y)`. Proof: extend `φ` additively and equivariantly to
`Mat_m(K) = Antiherm ⊕ ε Antiherm` (`σ ε = -ε`), decompose into semilinear components and untwist
them. -/
theorem antiherm_components (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) (h2 : (2 : K) ≠ 0) {f : ℕ}
    (hf : ∀ x, σ x = iterateFrobenius K p f x)
    {W : Type*} [AddCommGroup W] [Module K W] (G : Set (GL (Fin m) K))
    (L : GL (Fin m) K → W →ₗ[K] W) (φ : Matrix (Fin m) (Fin m) K → W)
    (hadd : ∀ B B', cT σ B = -B → cT σ B' = -B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ G, ∀ B, cT σ B = -B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        L A (φ B)) :
    ∃ χ : ℕ → Matrix (Fin m) (Fin m) K →ₗ[K] W,
      (∀ B, cT σ B = -B → φ B = ∑ s ∈ Finset.range (Nat.log p (Fintype.card K)),
        χ s (B.map (iterateFrobenius K p s))) ∧
      ∀ s, s < Nat.log p (Fintype.card K) → ∀ A ∈ G, ∀ Y,
        χ s ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p s) * Y *
          ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p (s + f)))ᵀ) =
          L A (χ s Y) := by
  classical
  obtain ⟨ε, hε0, hσε⟩ := exists_skew σ hσ hσ1
  set e := Nat.log p (Fintype.card K) with he
  have h0 : φ 0 = 0 := by
    have := hadd 0 0 (by simp) (by simp)
    rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hhalf : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
  let aP : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun Y => (2 : K)⁻¹ • (Y - cT σ Y)
  let hP : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun Y => ε⁻¹ • ((2 : K)⁻¹ • (Y + cT σ Y))
  have haP : ∀ Y, cT σ (aP Y) = -aP Y := fun Y => by
    simp only [aP, cT_smul, cT_sub, cT_cT hσ, hσ2, smul_sub, neg_sub]
  have hhP : ∀ Y, cT σ (hP Y) = -hP Y := fun Y => by
    simp only [hP, cT_smul, cT_add, cT_cT hσ, hσ2, map_inv₀, hσε, inv_neg, neg_smul, add_comm]
  have haP_add : ∀ Y Y', aP (Y + Y') = aP Y + aP Y' := fun Y Y' => by
    simp only [aP, cT_add, ← smul_add]
    congr 1
    abel
  have hhP_add : ∀ Y Y', hP (Y + Y') = hP Y + hP Y' := fun Y Y' => by
    simp only [hP, cT_add, ← smul_add]
    congr 2
    abel
  let Φ : Matrix (Fin m) (Fin m) K →+ W :=
    { toFun := fun Y => φ (aP Y) + ε • φ (hP Y)
      map_zero' := by simp [aP, hP, h0]
      map_add' := fun Y Y' => by
        show φ (aP (Y + Y')) + ε • φ (hP (Y + Y')) = (φ (aP Y) + ε • φ (hP Y)) + (φ (aP Y') + ε • φ (hP Y'))
        rw [haP_add, hhP_add, hadd _ _ (haP Y) (haP Y'), hadd _ _ (hhP Y) (hhP Y'), smul_add]
        abel }
  have hΦ : ∀ B, cT σ B = -B → Φ B = φ B := fun B hB => by
    show φ (aP B) + ε • φ (hP B) = φ B
    have e1 : aP B = B := by
      simp only [aP, hB, sub_neg_eq_add, smul_add, hhalf, ← add_smul, one_smul]
    have e2 : hP B = 0 := by simp [hP, hB]
    rw [e1, e2, h0, smul_zero, add_zero]
  -- equivariance of the extension
  let T : GL (Fin m) K → Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K := fun A =>
    { toFun := fun Y => (A : Matrix (Fin m) (Fin m) K) * Y * cT σ (A : Matrix (Fin m) (Fin m) K)
      map_add' := fun Y Y' => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y => by simp }
  have hT : ∀ A Y, T A Y = (A : Matrix (Fin m) (Fin m) K) * Y * cT σ (A : Matrix (Fin m) (Fin m) K) :=
    fun _ _ => rfl
  have hΦeq : ∀ A ∈ G, ∀ Y, Φ (T A Y) = L A (Φ Y) := by
    intro A hA Y
    have e1 : aP (T A Y) = T A (aP Y) := by
      simp only [aP, hT, cT_sandwich σ hσ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul]
    have e2 : hP (T A Y) = T A (hP Y) := by
      simp only [hP, hT, cT_sandwich σ hσ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
        Matrix.add_mul]
    show φ (aP (T A Y)) + ε • φ (hP (T A Y)) = L A (φ (aP Y) + ε • φ (hP Y))
    rw [e1, e2, hT, hT, heq A hA _ (haP Y), heq A hA _ (hhP Y), map_add, map_smul]
  obtain ⟨ψ, hsum, hsemi, heqv⟩ := exists_semilinear_decomp (K := K) (p := p) Φ
  have hlin : ∀ s, s ≤ e → ∀ (c : K) (Y : Matrix (Fin m) (Fin m) K),
      ψ s ((c • Y).map (iterateFrobenius K p (e - s))) =
        c • ψ s (Y.map (iterateFrobenius K p (e - s))) := by
    intro s hs c Y
    have : (c • Y).map (iterateFrobenius K p (e - s)) =
        iterateFrobenius K p (e - s) c • Y.map (iterateFrobenius K p (e - s)) := by
      ext i j
      simp
    rw [this, hsemi, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs,
      pow_pow_log]
  let χ : ℕ → Matrix (Fin m) (Fin m) K →ₗ[K] W := fun s =>
    if hs : s ≤ e then
      { toFun := fun Y => ψ s (Y.map (iterateFrobenius K p (e - s)))
        map_add' := fun Y Y' => by
          rw [Matrix.map_add _ (map_add _), map_add]
        map_smul' := fun c Y => hlin s hs c Y }
    else 0
  have hχ : ∀ s, s ≤ e → ∀ Y, χ s Y = ψ s (Y.map (iterateFrobenius K p (e - s))) := by
    intro s hs Y
    simp only [χ, hs, ↓reduceDIte]
    rfl
  have hid : ∀ (s : ℕ), s ≤ e → ∀ x : K,
      iterateFrobenius K p (s + (e - s)) x = x := by
    intro s hs x
    rw [Nat.add_sub_cancel' hs]
    exact iterateFrobenius_log x
  refine ⟨χ, fun B hB => ?_, fun s hs A hA Y => ?_⟩
  · rw [← hΦ B hB, hsum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ e := (Finset.mem_range.1 hs).le
    rw [hχ s hs', Matrix.map_map]
    congr 1
    ext i j
    simp only [Function.comp_apply, Matrix.map_apply]
    rw [iterateFrobenius_comp_apply, hid s hs']
  · have hs' : s ≤ e := hs.le
    rw [hχ s hs', hχ s hs', map_sandwich]
    have e1 : (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p (s + (e - s))) = A := by
      ext i j
      exact hid s hs' _
    have e2 : ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p (s + f + (e - s))))ᵀ =
        cT σ (A : Matrix (Fin m) (Fin m) K) := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.map_apply, cT_apply, hf]
      rw [show s + f + (e - s) = (s + (e - s)) + f by omega, ← iterateFrobenius_comp_apply,
        hid s hs']
    rw [e1, e2, ← hT, heqv (T A) (L A) (hΦeq A hA)]

end Antiherm

/-! ## `K`-linear maps from short tensor products -/

section KLinear

variable {m : ℕ}

/-- `E^{[s₁]} ⊗ E^{[s₂]}` has no nonzero invariant linear form (`family:finite-tensor-maps`, the
lengths `2` and `0` differ). -/
theorem mat_triv_hom_zero (hm : 4 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s₁ s₂ : ℕ) (χ : Matrix (Fin m) (Fin m) K →ₗ[K] K)
    (hχ : ∀ g ∈ G, ∀ Y, χ (glTwistF (K := K) (F := K) p m s₁ g * Y *
      (glTwistF (K := K) (F := K) p m s₂ g)ᵀ) = χ Y) : χ = 0 := by
  classical
  let e0 := PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Fin 0 => Fin m → K) (Fin 0)
  set Ψ := e0.symm.toLinearMap ∘ₗ χ ∘ₗ (matTensor (F := K) m).symm.toLinearMap with hΨ
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (K := K) (F := K) (p := p) (by omega) (by omega)
    ![s₁, s₂] Fin.elim0 G hG Ψ (fun g hg => LinearMap.ext fun z => by
      obtain ⟨Y, rfl⟩ := (matTensor (F := K) m).surjective z
      simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        ← matTensor_act, hχ g hg, twistTensorAct_zero])
  refine LinearMap.ext fun Y => ?_
  have := LinearMap.congr_fun hΨ0 (matTensor m Y)
  simpa [hΨ] using this

/-- `G`-maps from `E^{[s₁]} ⊗ E^{[s₂]}` to a target with a dual factor vanish
(`dual_any_hom_zero`; `family:parabolic-hom`, "With dual target positions, move them to the source
by tensor duality"). -/
theorem mat_dual_hom_zero (hm : 6 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s₁ s₂ a b : ℕ) (χ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K)
    (L R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hLR : (L = (fun g => ((glTwistF (K := K) (F := K) p m a g)⁻¹)ᵀ) ∧
        R = fun g => glTwistF (K := K) (F := K) p m b g) ∨
      (L = (fun g => glTwistF (K := K) (F := K) p m a g) ∧
        R = fun g => ((glTwistF (K := K) (F := K) p m b g)⁻¹)ᵀ) ∨
      (L = (fun g => ((glTwistF (K := K) (F := K) p m a g)⁻¹)ᵀ) ∧
        R = fun g => ((glTwistF (K := K) (F := K) p m b g)⁻¹)ᵀ))
    (hχ : ∀ g ∈ G, ∀ Y, χ (glTwistF (K := K) (F := K) p m s₁ g * Y *
      (glTwistF (K := K) (F := K) p m s₂ g)ᵀ) = L g * χ Y * (R g)ᵀ) : χ = 0 := by
  have h0 := dual_any_hom_zero (K := K) (F := K) (p := p) (by norm_num : 1 ≤ 2)
      (by omega : 2 + 4 ≤ m) ![s₁, s₂] a b G hG
      (χ ∘ₗ (matTensor (F := K) m).symm.toLinearMap) L R hLR fun g hg z => by
        obtain ⟨Y, rfl⟩ := (matTensor (F := K) m).surjective z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← matTensor_act,
          LinearEquiv.symm_apply_apply, hχ g hg]
  refine LinearMap.ext fun Y => ?_
  have := LinearMap.congr_fun h0 (matTensor m Y)
  simpa using this

/-- `G`-maps `E^{[s₁]} ⊗ E^{[s₂]} → E^{[a]} ⊗ E^{[b]}` in the matrix model (`m ≥ 6`): they are
`X ↦ c₁ X + c₂ Xᵀ`, where `c₁ = 0` unless `(a, b) ≡ (s₁, s₂)` and `c₂ = 0` unless
`(a, b) ≡ (s₂, s₁)` modulo `[K : F_p]` (`family:finite-tensor-maps`, `r = t = 2`). -/
theorem mat_hom_classify2 (hm : 6 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s₁ s₂ a b : ℕ) (Φ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K)
    (hΦ : ∀ g ∈ G, ∀ X, Φ (glTwistF (K := K) (F := K) p m s₁ g * X *
      (glTwistF (K := K) (F := K) p m s₂ g)ᵀ) =
        glTwistF (K := K) (F := K) p m a g * Φ X * (glTwistF (K := K) (F := K) p m b g)ᵀ) :
    ∃ c₁ c₂ : K, (∀ X, Φ X = c₁ • X + c₂ • Xᵀ) ∧
      (c₁ ≠ 0 → a % Nat.log p (Fintype.card K) = s₁ % Nat.log p (Fintype.card K) ∧
        b % Nat.log p (Fintype.card K) = s₂ % Nat.log p (Fintype.card K)) ∧
      (c₂ ≠ 0 → a % Nat.log p (Fintype.card K) = s₂ % Nat.log p (Fintype.card K) ∧
        b % Nat.log p (Fintype.card K) = s₁ % Nat.log p (Fintype.card K)) := by
  classical
  set Ψ := (matTensor (F := K) m).toLinearMap ∘ₗ Φ ∘ₗ (matTensor (F := K) m).symm.toLinearMap
    with hΨ
  have hΨeq : ∀ g ∈ G, Ψ ∘ₗ twistTensorAct (K := K) p m 2 ![s₁, s₂] g =
      twistTensorAct (K := K) p m 2 ![a, b] g ∘ₗ Ψ := by
    intro g hg
    refine LinearMap.ext fun z => ?_
    obtain ⟨X, rfl⟩ := (matTensor (F := K) m).surjective z
    simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      ← matTensor_act, hΦ g hg]
  have hspan := (family_finite_tensor_maps (K := K) (F := K) m 2 2 (by omega) ![s₁, s₂] ![a, b]
    G hG).2 Ψ |>.1 hΨeq
  have hΦΨ : ∀ X, Φ X = (matTensor (F := K) m).symm (Ψ (matTensor m X)) := fun X => by
    simp [hΨ]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hspan
  have hperm : ∀ π : Fin 2 ≃ Fin 2, π 0 ≠ π 1 := fun π h => by simpa using π.injective h
  refine ⟨∑ π, if (π.1 0 = 0) then c π else 0, ∑ π, if (π.1 0 = 0) then 0 else c π,
    fun X => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hΦΨ, ← hc]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      map_sum, map_smul, matTensor_symm_reindex, Finset.sum_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs <;> simp
  · obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases h0 : π.1 0 = 0
    · have h1 : π.1 1 = 1 := by
        rcases Fin.exists_fin_two.1 ⟨π.1 1, rfl⟩ with h | h
        · exact absurd (h0.trans h.symm) (hperm π.1)
        · exact h
      have e0 := π.2 0
      have e1 := π.2 1
      simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      exact ⟨e0.symm, e1.symm⟩
    · simp [h0] at hπ
  · obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases h0 : π.1 0 = 0
    · simp [h0] at hπ
    · have h0' : π.1 0 = 1 := by
        rcases Fin.exists_fin_two.1 ⟨π.1 0, rfl⟩ with h | h
        · exact absurd h h0
        · exact h
      have h1 : π.1 1 = 0 := by
        rcases Fin.exists_fin_two.1 ⟨π.1 1, rfl⟩ with h | h
        · exact h
        · exact absurd (h0'.trans h.symm) (hperm π.1)
      have e0 := π.2 0
      have e1 := π.2 1
      simp only [h0', h1, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      exact ⟨e1.symm, e0.symm⟩

/-- `G`-maps `E^{[s]} → E^{[a]}` (`m ≥ 4`) are scalars, zero unless `a ≡ s` modulo `[K : F_p]`
(`family:finite-tensor-maps`, `r = t = 1`). -/
theorem vec_hom_classify (hm : 4 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s a : ℕ) (Φ : (Fin m → K) →ₗ[K] (Fin m → K))
    (hΦ : ∀ g ∈ G, ∀ v, Φ (glTwistF (K := K) (F := K) p m s g *ᵥ v) =
      glTwistF (K := K) (F := K) p m a g *ᵥ Φ v) :
    ∃ c : K, (∀ v, Φ v = c • v) ∧
      (c ≠ 0 → a % Nat.log p (Fintype.card K) = s % Nat.log p (Fintype.card K)) := by
  classical
  set Ψ := (vecTensor (F := K) m).toLinearMap ∘ₗ Φ ∘ₗ (vecTensor (F := K) m).symm.toLinearMap
    with hΨ
  have hΨeq : ∀ g ∈ G, Ψ ∘ₗ twistTensorAct (K := K) p m 1 ![s] g =
      twistTensorAct (K := K) p m 1 ![a] g ∘ₗ Ψ := by
    intro g hg
    refine LinearMap.ext fun z => ?_
    obtain ⟨v, rfl⟩ := (vecTensor (F := K) m).surjective z
    simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      ← vecTensor_act, hΦ g hg]
  have hspan := (family_finite_tensor_maps (K := K) (F := K) m 1 1 (by omega) ![s] ![a]
    G hG).2 Ψ |>.1 hΨeq
  have hΦΨ : ∀ v, Φ v = (vecTensor (F := K) m).symm (Ψ (vecTensor m v)) := fun v => by
    simp [hΨ]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hspan
  have hre : ∀ (π : Fin 1 ≃ Fin 1) (z : ⨂[K] _ : Fin 1, Fin m → K),
      PiTensorProduct.reindex K (fun _ : Fin 1 => Fin m → K) π z = z := by
    intro π z
    rw [Subsingleton.elim π (Equiv.refl _), PiTensorProduct.reindex_refl]
    rfl
  refine ⟨∑ π, c π, fun v => ?_, fun h => ?_⟩
  · rw [hΦΨ, ← hc]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, hre, map_sum,
      map_smul, LinearEquiv.symm_apply_apply, Finset.sum_smul]
  · obtain ⟨π, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have e0 := π.2 0
    have h0 : π.1 0 = 0 := Subsingleton.elim _ _
    simp only [h0, Matrix.cons_val_zero] at e0
    exact e0.symm

end KLinear

/-! ## Additive equivariant maps -/

section Additive

variable {m : ℕ}

/-- The linear map `Y ↦ L Y Rᵀ`. -/
noncomputable def sandLin (L R : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun Y := L * Y * Rᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

omit [Fintype K] hp [CharP K p] in
@[simp] theorem sandLin_apply (L R Y : Matrix (Fin m) (Fin m) K) : sandLin L R Y = L * Y * Rᵀ :=
  rfl

/-- An additive `SL_m(K)`-invariant function of the antihermitian matrices vanishes
(`m ≥ 4`). -/
theorem antiherm_triv_zero (hm : 4 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) (h2 : (2 : K) ≠ 0) {f : ℕ}
    (hf : ∀ x, σ x = iterateFrobenius K p f x) (φ : Matrix (Fin m) (Fin m) K → K)
    (hadd : ∀ B B', cT σ B = -B → cT σ B' = -B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ slG K m, ∀ B, cT σ B = -B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) = φ B) :
    ∀ B, cT σ B = -B → φ B = 0 := by
  obtain ⟨χ, hsum, hχ⟩ := antiherm_components (p := p) σ hσ hσ1 h2 hf
    (slG K m : Set (GL (Fin m) K)) (fun _ => LinearMap.id) φ hadd
    (fun A hA B hB => heq A hA B hB)
  intro B hB
  rw [hsum B hB]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [mat_triv_hom_zero hm (slG K m) le_rfl s (s + f) (χ s) fun g hg Y => by
    rw [glTwistF_self, glTwistF_self]
    exact hχ s hs' g hg Y]
  rfl

/-- **Dual targets** (`family:odd-whole-hom`, "Lemma family:parabolic-hom leaves ... none
otherwise"): an additive map `φ` of the antihermitian matrices with
`φ(A B Aᴴ) = L(A) φ(B) R(A)ᵀ` for `A ∈ SL_m(K)`, where one or both of `L, R` are contragredient
twists, vanishes (`m ≥ 6`). -/
theorem antiherm_dual_zero (hm : 6 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) (h2 : (2 : K) ≠ 0) {f : ℕ}
    (hf : ∀ x, σ x = iterateFrobenius K p f x) (a b : ℕ)
    (L R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hLR : (L = (fun g => ((glTwistF (K := K) (F := K) p m a g)⁻¹)ᵀ) ∧
        R = fun g => glTwistF (K := K) (F := K) p m b g) ∨
      (L = (fun g => glTwistF (K := K) (F := K) p m a g) ∧
        R = fun g => ((glTwistF (K := K) (F := K) p m b g)⁻¹)ᵀ) ∨
      (L = (fun g => ((glTwistF (K := K) (F := K) p m a g)⁻¹)ᵀ) ∧
        R = fun g => ((glTwistF (K := K) (F := K) p m b g)⁻¹)ᵀ))
    (φ : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ B B', cT σ B = -B → cT σ B' = -B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ slG K m, ∀ B, cT σ B = -B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        L A * φ B * (R A)ᵀ) :
    ∀ B, cT σ B = -B → φ B = 0 := by
  obtain ⟨χ, hsum, hχ⟩ := antiherm_components (p := p) σ hσ hσ1 h2 hf
    (slG K m : Set (GL (Fin m) K)) (fun A => sandLin (L A) (R A)) φ hadd
    (fun A hA B hB => heq A hA B hB)
  intro B hB
  rw [hsum B hB]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [mat_dual_hom_zero hm (slG K m) le_rfl s (s + f) a b (χ s) L R hLR fun g hg Y => by
    rw [glTwistF_self, glTwistF_self]
    exact hχ s hs' g hg Y]
  rfl

/-- **The matching calculation for the antihermitian parameter** (`family:odd-whole-hom`:
"Lemma family:parabolic-hom leaves only the top map `Z ↦ aZ^{[i]}` when the two twists match ...
For even unitary groups the parameter is antihermitian and its prime-field components are
`E^{[s]} ⊗_K E^{[s+f]}`; the identical matching calculation gives the same conclusion"). An
additive map `φ` of the antihermitian matrices with `φ(A B Aᴴ) = A^{[a]} φ(B) (A^{[b]})ᵀ` for
`A ∈ SL_m(K)` (`m ≥ 6`, `σ = Frob^f` an involution) is `B ↦ κ B^{[a]}`, and `κ = 0` unless
`b ≡ a + f`. -/
theorem antiherm_nat (hm : 6 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) (h2 : (2 : K) ≠ 0) {f : ℕ}
    (hf : ∀ x, σ x = iterateFrobenius K p f x) (a b : ℕ)
    (φ : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ B B', cT σ B = -B → cT σ B' = -B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ slG K m, ∀ B, cT σ B = -B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a) * φ B *
          ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p b))ᵀ) :
    ∃ κ : K, (∀ B, cT σ B = -B → φ B = κ • B.map (iterateFrobenius K p a)) ∧
      (κ ≠ 0 → ∀ x, iterateFrobenius K p b x = iterateFrobenius K p (a + f) x) := by
  classical
  set e := Nat.log p (Fintype.card K) with he
  obtain ⟨χ, hsum, hχ⟩ := antiherm_components (p := p) σ hσ hσ1 h2 hf
    (slG K m : Set (GL (Fin m) K))
    (fun A => sandLin ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a))
      ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p b))) φ hadd
    (fun A hA B hB => heq A hA B hB)
  have hcl : ∀ s ∈ Finset.range e, ∃ c₁ c₂ : K, (∀ X, χ s X = c₁ • X + c₂ • Xᵀ) ∧
      (c₁ ≠ 0 → a % e = s % e ∧ b % e = (s + f) % e) ∧
      (c₂ ≠ 0 → a % e = (s + f) % e ∧ b % e = s % e) := by
    intro s hs
    exact mat_hom_classify2 hm (slG K m) le_rfl s (s + f) a b (χ s) fun g hg Y => by
      rw [glTwistF_self, glTwistF_self, glTwistF_self, glTwistF_self]
      exact hχ s (Finset.mem_range.1 hs) g hg Y
  choose! c₁ c₂ hc hc₁ hc₂ using hcl
  -- `Bᵀ = -B^σ` for antihermitian `B`
  have htr : ∀ B : Matrix (Fin m) (Fin m) K, cT σ B = -B → ∀ s,
      (B.map (iterateFrobenius K p s))ᵀ = -B.map (iterateFrobenius K p (s + f)) := by
    intro B hB s
    ext i j
    have := congrFun (congrFun hB j) i
    simp only [cT_apply, Matrix.neg_apply, hf] at this
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply]
    rw [show s + f = f + s from add_comm s f, ← iterateFrobenius_comp_apply, this, map_neg,
      neg_neg]
  have hmap : ∀ (B : Matrix (Fin m) (Fin m) K) (u v : ℕ), u % e = v % e →
      B.map (iterateFrobenius K p u) = B.map (iterateFrobenius K p v) := by
    intro B u v h
    ext i j
    exact iterateFrobenius_eq_of_mod h _
  refine ⟨∑ s ∈ Finset.range e, (c₁ s - c₂ s), fun B hB => ?_, fun hκ x => ?_⟩
  · rw [hsum B hB, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hc s hs, htr B hB, sub_smul, smul_neg, ← sub_eq_add_neg]
    congr 1
    · by_cases h : c₁ s = 0
      · simp [h]
      · rw [hmap B s a ((hc₁ s hs h).1.symm)]
    · by_cases h : c₂ s = 0
      · simp [h]
      · rw [hmap B (s + f) a ((hc₂ s hs h).1.symm)]
  · obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hκ
    by_cases h : c₁ s = 0
    · have h' : c₂ s ≠ 0 := by
        intro h'
        rw [h, h', sub_zero] at hne
        exact hne rfl
      obtain ⟨ha, hb⟩ := hc₂ s hs h'
      rw [iterateFrobenius_eq_of_mod hb, ← iterateFrobenius_comp_apply,
        iterateFrobenius_eq_of_mod ha, ← iterateFrobenius_comp_apply, ← hf, ← hf, hσ]
    · obtain ⟨ha, hb⟩ := hc₁ s hs h
      rw [iterateFrobenius_eq_of_mod hb, ← iterateFrobenius_comp_apply,
        ← iterateFrobenius_comp_apply, iterateFrobenius_eq_of_mod ha]

/-- **Natural intertwiner matching for vectors** (`family:odd-whole-hom`). An additive map
`φ : K^m → K^m` with `φ(A v) = A^{[r]} φ(v)` for `A ∈ SL_m(K)` (`m ≥ 4`) is `v ↦ κ v^{[r]}`. -/
theorem vec_nat (hm : 4 ≤ m) (r : ℕ) (φ : (Fin m → K) → (Fin m → K))
    (hadd : ∀ v w, φ (v + w) = φ v + φ w)
    (heq : ∀ A ∈ slG K m, ∀ v, φ ((A : Matrix (Fin m) (Fin m) K) *ᵥ v) =
      (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r) *ᵥ φ v) :
    ∃ κ : K, ∀ v, φ v = κ • fun i => iterateFrobenius K p r (v i) := by
  classical
  set e := Nat.log p (Fintype.card K) with he
  obtain ⟨ψ, hsum, hsemi, heqv⟩ :=
    exists_semilinear_decomp (K := K) (p := p) (AddMonoidHom.mk' φ hadd)
  have hfv : ∀ (t : ℕ) (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K),
      (fun i => iterateFrobenius K p t ((M *ᵥ v) i)) =
        M.map (iterateFrobenius K p t) *ᵥ fun i => iterateFrobenius K p t (v i) := by
    intro t M v
    funext i
    exact RingHom.map_mulVec (iterateFrobenius K p t) M v i
  have hlin : ∀ s, s ≤ e → ∀ (c : K) (v : Fin m → K),
      ψ s (fun i => iterateFrobenius K p (e - s) ((c • v) i)) =
        c • ψ s (fun i => iterateFrobenius K p (e - s) (v i)) := by
    intro s hs c v
    have : (fun i => iterateFrobenius K p (e - s) ((c • v) i)) =
        iterateFrobenius K p (e - s) c • fun i => iterateFrobenius K p (e - s) (v i) := by
      funext i
      simp
    rw [this, hsemi, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs,
      pow_pow_log]
  let χ : ℕ → (Fin m → K) →ₗ[K] (Fin m → K) := fun s =>
    if hs : s ≤ e then
      { toFun := fun v => ψ s (fun i => iterateFrobenius K p (e - s) (v i))
        map_add' := fun v w => by
          rw [← map_add]
          congr 1
          funext i
          simp
        map_smul' := fun c v => hlin s hs c v }
    else 0
  have hχ : ∀ s, s ≤ e → ∀ v, χ s v = ψ s (fun i => iterateFrobenius K p (e - s) (v i)) := by
    intro s hs v
    simp only [χ, hs, ↓reduceDIte]
    rfl
  have hid : ∀ (s : ℕ), s ≤ e → ∀ x : K, iterateFrobenius K p (s + (e - s)) x = x := by
    intro s hs x
    rw [Nat.add_sub_cancel' hs]
    exact iterateFrobenius_log x
  have hcl : ∀ s ∈ Finset.range e, ∃ c : K, (∀ v, χ s v = c • v) ∧ (c ≠ 0 → r % e = s % e) := by
    intro s hs
    have hs' : s ≤ e := (Finset.mem_range.1 hs).le
    refine vec_hom_classify hm (slG K m) le_rfl s r (χ s) fun g hg v => ?_
    rw [glTwistF_self, glTwistF_self, hχ s hs', hχ s hs', hfv, Matrix.map_map]
    have e1 : (g : Matrix (Fin m) (Fin m) K).map
        (iterateFrobenius K p (e - s) ∘ iterateFrobenius K p s) = g := by
      ext i j
      simp only [Matrix.map_apply, Function.comp_apply, iterateFrobenius_comp_apply]
      exact hid s hs' _
    rw [e1]
    exact heqv (Matrix.toLin' (g : Matrix (Fin m) (Fin m) K))
      (Matrix.toLin' ((g : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r)))
      (fun v => heq g hg v) s _
  choose! c hc hcr using hcl
  refine ⟨∑ s ∈ Finset.range e, c s, fun v => ?_⟩
  have hv : φ v = ∑ s ∈ Finset.range e, ψ s v := hsum v
  rw [hv, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ e := (Finset.mem_range.1 hs).le
  have hvv : v = fun i => iterateFrobenius K p (e - s) (iterateFrobenius K p s (v i)) := by
    funext i
    rw [iterateFrobenius_comp_apply, hid s hs']
  have h1 : ψ s v = χ s (fun i => iterateFrobenius K p s (v i)) := by
    rw [hχ s hs']
    exact congrArg (ψ s) hvv
  rw [h1, hc s hs]
  by_cases h : c s = 0
  · simp [h]
  · congr 1
    funext i
    exact iterateFrobenius_eq_of_mod (hcr s hs h).symm _

end Additive

end GroupIso.Classical.P6Unit
