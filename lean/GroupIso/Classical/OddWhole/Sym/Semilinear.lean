import GroupIso.Classical.TensorMaps
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Additive equivariant maps from symmetric matrices (symplectic step of `family:odd-whole-hom`)

Helpers for `odd_whole_hom_symplectic` (`family:odd-whole-hom`). The first radical grade of a cocycle
on the Siegel parabolic is only additive (`F_p`-linear), while `family:parabolic-hom`
(`family_parabolic_hom`, `family:parabolic-hom`) classifies `K`-linear maps. The paper bridges the two by
"summing over `s`" (`family:parabolic-hom`): an `F_p`-linear map between `K`-spaces is the sum of its
`p^s`-semilinear components (`exists_semilinear_decomp`, via a trace-dual basis of `K/F_p`), each
of them equivariant, and a `p^s`-semilinear map is a `K`-linear map from the `s`-th Frobenius twist.

* `exists_semilinear_decomp`: the decomposition, with equivariance of the components.
* `sym_addHom_dual_zero`: additive `GL_m(K)`-maps `Γ²(E) → E^{[a]} ⊗ E^{[b]}` with one or both
  target factors dualized vanish (part (2) of `family:parabolic-hom`, in odd characteristic).
* `sym_addHom_eq`: additive `GL_m(K)`-maps `Γ²(E) → E^{[a]} ⊗ E^{[b]}` (`a, b < [K : F_p]`) are
  `X ↦ κ X^{[a]}`, and `κ = 0` unless `a = b` (part (1)).

The `K`-linear inputs are `parabolic_gamma_iff` and `dual_any_hom_zero` (proved, used with
`F = K` and `G = GL_m(K)`), as in the proof of `family_parabolic_hom`.
-/

namespace GroupIso.Classical.P6Sym

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- `|K| = p ^ e` with `e = log_p |K| = [K : F_p]`. -/
theorem card_eq_pow_log : Fintype.card K = p ^ Nat.log p (Fintype.card K) := by
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  rw [hn, Nat.log_pow hp.out.one_lt]

/-- `e = [K : F_p] ≥ 1`. -/
theorem log_card_pos : 0 < Nat.log p (Fintype.card K) := by
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  rw [hn, Nat.log_pow hp.out.one_lt]
  exact n.pos

/-- `x ^ (p ^ e) = x` on `K`. -/
theorem pow_pow_log (x : K) : x ^ p ^ Nat.log p (Fintype.card K) = x := by
  rw [← card_eq_pow_log (p := p)]
  exact FiniteField.pow_card x

/-- The `e`-th iterated Frobenius is the identity of `K`. -/
theorem iterateFrobenius_log (x : K) : iterateFrobenius K p (Nat.log p (Fintype.card K)) x = x := by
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

section Semilinear

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [Fintype K] hp [CharP K p] in
/-- Additive maps commute with scalars of the prime field. -/
theorem map_natCast_smul (φ : V →+ W) (n : ℕ) (v : V) : φ ((n : K) • v) = (n : K) • φ v := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- **Semilinear decomposition** (`family:parabolic-hom`, "by taking the direct sum over `s`"). An additive map
`φ : V → W` between `K`-vector spaces is the sum over `s < e = [K : F_p]` of additive maps `ψ s`
that are `p^s`-semilinear; if `φ` intertwines two `K`-linear maps `T`, `T'`, so does every `ψ s`.
The components are `ψ s v = Σ_j b_j^{p^s} φ(b'_j v)` for an `F_p`-basis `b` of `K` and its
trace-dual basis `b'`. -/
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

/-! ## Additive maps from symmetric matrices -/

section SymMaps

/-- The iterated Frobenius `X ↦ X^{[k]}` on symmetric matrices. -/
noncomputable def symFrob (m k : ℕ) : gammaSq (F := K) m →+ gammaSq (F := K) m where
  toFun X := ⟨(X : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p k), by
    change ((X : Matrix (Fin m) (Fin m) K).map _)ᵀ = _
    rw [← Matrix.transpose_map, show (X : Matrix (Fin m) (Fin m) K)ᵀ = X from X.2]⟩
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp

omit [Fintype K] in
@[simp] theorem symFrob_coe (m k : ℕ) (X : gammaSq (F := K) m) :
    ((symFrob (p := p) m k X : gammaSq (F := K) m) : Matrix (Fin m) (Fin m) K) =
      (X : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p k) := rfl

omit [Fintype K] in
theorem symFrob_symFrob (m r s : ℕ) (X : gammaSq (F := K) m) :
    symFrob (p := p) m r (symFrob (p := p) m s X) = symFrob (p := p) m (s + r) X := by
  ext i j
  simp [iterateFrobenius_comp_apply]

theorem symFrob_log (m : ℕ) (X : gammaSq (F := K) m) :
    symFrob (p := p) m (Nat.log p (Fintype.card K)) X = X := by
  ext i j
  simp [iterateFrobenius_log]

omit [Fintype K] in
theorem symFrob_smul (m k : ℕ) (c : K) (X : gammaSq (F := K) m) :
    symFrob (p := p) m k (c • X) = (c ^ p ^ k) • symFrob (p := p) m k X := by
  ext i j
  simp [iterateFrobenius_def, mul_pow]

omit [Fintype K] in
/-- Entries of `glTwistF` over `F = K`. -/
theorem glTwistF_self (m a : ℕ) (g : GL (Fin m) K) :
    glTwistF (K := K) (F := K) p m a g = (g : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a) := by
  ext i j
  rw [glTwistF_apply]
  rfl

/-- The linear map `X ↦ g X gᵀ` on symmetric matrices. -/
noncomputable def symConj (m : ℕ) (g : Matrix (Fin m) (Fin m) K) :
    gammaSq (F := K) m →ₗ[K] gammaSq (F := K) m where
  toFun X := ⟨g * X * gᵀ, mem_gammaSq_sandwich _ _ X.2⟩
  map_add' X Y := by ext1; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by ext1; simp

omit [Fintype K] in
@[simp] theorem symConj_coe (m : ℕ) (g : Matrix (Fin m) (Fin m) K) (X : gammaSq (F := K) m) :
    ((symConj m g X : gammaSq (F := K) m) : Matrix (Fin m) (Fin m) K) = g * X * gᵀ := rfl

/-- The linear map `Y ↦ L Y Rᵀ` on matrices. -/
noncomputable def sandLin (m : ℕ) (L R : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun Y := L * Y * Rᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

/-- The `p^s`-semilinear components of an additive equivariant map, untwisted to `K`-linear
equivariant maps on `Γ²(E^{[s]})`. -/
theorem semilinear_components {m : ℕ} (L R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (φ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K)
    (hφ : ∀ (g : GL (Fin m) K) (X : gammaSq (F := K) m),
      φ (symConj m g X) = L g * φ X * (R g)ᵀ) :
    ∃ ψ : ℕ → gammaSq (F := K) m →ₗ[K] Matrix (Fin m) (Fin m) K,
      (∀ X, φ X = ∑ s ∈ Finset.range (Nat.log p (Fintype.card K)),
        ψ s (symFrob (p := p) m s X)) ∧
      ∀ s, s < Nat.log p (Fintype.card K) →
        TwoSidedEquivariant (gammaSq m)
          (fun g : (⊤ : Subgroup (GL (Fin m) K)) => glTwistF (F := K) p m s (g : GL (Fin m) K))
          (fun g => L g) (fun g => R g) (ψ s) := by
  set e := Nat.log p (Fintype.card K) with he
  obtain ⟨χ, hsum, hsemi, heq⟩ := exists_semilinear_decomp (K := K) (p := p) φ
  have heqg : ∀ (g : GL (Fin m) K) s X, χ s (symConj m g X) = L g * χ s X * (R g)ᵀ := by
    intro g s X
    exact heq (symConj m g) (sandLin m (L g) (R g)) (fun X => hφ g X) s X
  have hlin : ∀ s, s ≤ e → ∀ (c : K) (X : gammaSq (F := K) m),
      χ s (symFrob (p := p) m (e - s) (c • X)) = c • χ s (symFrob (p := p) m (e - s) X) := by
    intro s hs c X
    rw [symFrob_smul, hsemi, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs, pow_pow_log]
  let ψ : ℕ → gammaSq (F := K) m →ₗ[K] Matrix (Fin m) (Fin m) K := fun s =>
    if hs : s ≤ e then
      { toFun := fun X => χ s (symFrob (p := p) m (e - s) X)
        map_add' := fun X Y => by simp
        map_smul' := fun c X => hlin s hs c X }
    else 0
  have hψ : ∀ s, s ≤ e → ∀ X, ψ s X = χ s (symFrob (p := p) m (e - s) X) := by
    intro s hs X
    simp only [ψ, hs, ↓reduceDIte]
    rfl
  refine ⟨ψ, fun X => ?_, fun s hs g X hX => ?_⟩
  · rw [hsum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ e := (Finset.mem_range.1 hs).le
    rw [hψ s hs', symFrob_symFrob, Nat.add_sub_cancel' hs', symFrob_log]
  · have hX' : (⟨glTwistF (F := K) p m s (g : GL (Fin m) K) * (X : Matrix (Fin m) (Fin m) K) *
        (glTwistF (F := K) p m s (g : GL (Fin m) K))ᵀ, hX⟩ : gammaSq (F := K) m) =
        symConj m (glTwistF (F := K) p m s (g : GL (Fin m) K)) X := rfl
    rw [hX', hψ s hs.le, hψ s hs.le]
    have hse : s + (e - s) = e := Nat.add_sub_cancel' hs.le
    have hid : ∀ M : Matrix (Fin m) (Fin m) K,
        (M.map (iterateFrobenius K p s)).map (iterateFrobenius K p (e - s)) = M := by
      intro M
      ext k l
      simp only [Matrix.map_apply, iterateFrobenius_comp_apply, hse]
      exact iterateFrobenius_log _
    have : symFrob (p := p) m (e - s) (symConj m (glTwistF (F := K) p m s (g : GL (Fin m) K)) X) =
        symConj m (g : GL (Fin m) K) (symFrob (p := p) m (e - s) X) := by
      apply Subtype.ext
      simp only [symFrob_coe, symConj_coe, glTwistF_self, Matrix.map_mul]
      rw [Matrix.transpose_map, hid]
    rw [this, heqg]

/-- Part (2) of `family:parabolic-hom` for additive maps, in odd characteristic: an additive map
`φ : Γ²(E) → Mat(m, K)` intertwining `X ↦ g X gᵀ` with `Y ↦ L(g) Y R(g)ᵀ`, where one or both of
`L, R` are the contragredients `g ↦ (g^{[a]})^{-t}`, `g ↦ (g^{[b]})^{-t}`, vanishes. Each
semilinear component (`semilinear_components`) is `K`-linear on `Γ²(E^{[s]})`; it is zero by
`dual_any_hom_zero`, precomposed with the surjection `T → Γ²`, `X ↦ X + Xᵀ`, as in the proof of
`parabolic_hom_dual_targets` (part (2), `family:parabolic-hom`). -/
theorem sym_addHom_dual_zero (hp2 : p ≠ 2) {m : ℕ} (hm : 6 ≤ m) (a b : ℕ)
    (L R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hLR : (L = (fun g => ((glTwistF (F := K) p m a g)⁻¹)ᵀ) ∧
        R = fun g => glTwistF (F := K) p m b g) ∨
      (L = (fun g => glTwistF (F := K) p m a g) ∧
        R = fun g => ((glTwistF (F := K) p m b g)⁻¹)ᵀ) ∨
      (L = (fun g => ((glTwistF (F := K) p m a g)⁻¹)ᵀ) ∧
        R = fun g => ((glTwistF (F := K) p m b g)⁻¹)ᵀ))
    (φ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K)
    (hφ : ∀ (g : GL (Fin m) K) (X : gammaSq (F := K) m),
      φ (symConj m g X) = L g * φ X * (R g)ᵀ) :
    ∀ X, φ X = 0 := by
  obtain ⟨ψ, hsum, heq⟩ := semilinear_components (p := p) L R φ hφ
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  have hqs : Function.Surjective (qSym (F := K) m) := fun Y => by
    refine ⟨(2 : K)⁻¹ • (Y : Matrix (Fin m) (Fin m) K), Subtype.ext ?_⟩
    rw [qSym_coe, Matrix.transpose_smul, show (Y : Matrix (Fin m) (Fin m) K)ᵀ = Y from Y.2,
      ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  have hz : ∀ s, s < Nat.log p (Fintype.card K) → ψ s = 0 := by
    intro s hs
    have h0 := dual_any_hom_zero (K := K) (F := K) (p := p) (by norm_num : 1 ≤ 2)
      (by omega : 2 + 4 ≤ m) ![s, s] a b ⊤ le_top
      (ψ s ∘ₗ qSym m ∘ₗ (matTensor (F := K) m).symm.toLinearMap) L R hLR fun g hg z => by
        obtain ⟨X, rfl⟩ := (matTensor (F := K) m).surjective z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← matTensor_act,
          LinearEquiv.symm_apply_apply]
        have := heq s hs ⟨g, hg⟩ (qSym m X) (mem_gammaSq_sandwich _ _ (qSym m X).2)
        rw [← this]
        congr 1
        apply Subtype.ext
        simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    refine LinearMap.ext fun Y => ?_
    obtain ⟨X, rfl⟩ := hqs Y
    have := LinearMap.congr_fun h0 (matTensor m X)
    simpa using this
  intro X
  rw [hsum]
  exact Finset.sum_eq_zero fun s hs => by rw [hz s (Finset.mem_range.1 hs)]; rfl

/-- Part (1) of `family:parabolic-hom` for additive maps: an additive map `φ : Γ²(E) → Mat(m, K)`
intertwining `X ↦ g X gᵀ` with `Y ↦ g^{[a]} Y (g^{[b]})ᵀ` (`a, b < [K : F_p]`) is
`X ↦ κ X^{[a]}`, with `κ = 0` unless `a = b`. Each semilinear component is classified by
`parabolic_gamma_iff` (part (1), `family:parabolic-hom`). -/
theorem sym_addHom_eq {m : ℕ} (hm : 6 ≤ m) {a b : ℕ} (ha : a < Nat.log p (Fintype.card K))
    (hb : b < Nat.log p (Fintype.card K)) (φ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K)
    (hφ : ∀ (g : GL (Fin m) K) (X : gammaSq (F := K) m),
      φ (symConj m g X) = glTwistF (F := K) p m a g * φ X * (glTwistF (F := K) p m b g)ᵀ) :
    ∃ κ : K, (a ≠ b → κ = 0) ∧ ∀ X : gammaSq (F := K) m,
      φ X = κ • (X : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a) := by
  obtain ⟨ψ, hsum, heq⟩ := semilinear_components (p := p) (fun g => glTwistF (F := K) p m a g)
    (fun g => glTwistF (F := K) p m b g) φ hφ
  have hc : ∀ s, s < Nat.log p (Fintype.card K) →
      if a = s ∧ b = s then ∃ c : K, ψ s = c • (gammaSq (F := K) m).subtype else ψ s = 0 := by
    intro s hs
    have := (parabolic_gamma_iff (K := K) (F := K) (p := p) hm ⊤ le_top s a b (ψ s)).1 (heq s hs)
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hs] at this
  by_cases hab : a = b
  · subst hab
    have hca := hc a ha
    rw [ite_eq_left ⟨rfl, rfl⟩] at hca
    obtain ⟨κ, hκ⟩ := hca
    refine ⟨κ, fun h => absurd rfl h, fun X => ?_⟩
    rw [hsum, Finset.sum_eq_single a]
    · rw [hκ]
      rfl
    · intro s hs hsa
      have := hc s (Finset.mem_range.1 hs)
      rw [ite_eq_right (fun h => hsa h.1.symm)] at this
      rw [this]
      rfl
    · intro h
      exact absurd (Finset.mem_range.2 ha) h
  · refine ⟨0, fun _ => rfl, fun X => ?_⟩
    rw [hsum, zero_smul]
    refine Finset.sum_eq_zero fun s hs => ?_
    have := hc s (Finset.mem_range.1 hs)
    rw [ite_eq_right (fun h => hab (h.1.trans h.2.symm))] at this
    rw [this]
    rfl

end SymMaps

end GroupIso.Classical.P6Sym
