import GroupIso.Classical.CharTwo.H1

/-!
# Central norm-one scalars of the unitary group in characteristic two

Helpers for `GroupIso.Classical.u_twist_pair_h1` (`family:binary-acyclic`),
namespace `GroupIso.Classical.P6bC2BA`:

* `two_pow_modEq_of_dvd`: if `2^k + 1` divides `2^a + 2^b` (`k ≥ 1`), then `b ≡ a + k (mod 2k)`
  ("the exponent `2^a + 2^b` is zero modulo `q₀ + 1` exactly when `b - a = f` modulo `2f`"; only
  this direction is used): `2` has order `2k` modulo `2^k + 1`;
* `unitary_frob`: for a nontrivial involution `σ` of a finite field `K` of characteristic `2`,
  `[K : F_2] = 2f` with `f ≥ 1` and `σ(x) = x^{2^f}`;
* `exists_norm_one_twist`: a norm-one scalar `λ` (`λ σ(λ) = 1`) with `λ^{2^a + 2^b} ≠ 1` unless
  `b ≡ a + f (mod 2f)` (an element of order `2^f + 1` of the cyclic group `K^×`);
* `tprod_twist_scalar`: the scalar matrix `λ I` acts on `V^{[a]} ⊗ V^{[b]}` by `λ^{2^a + 2^b}`;
* `exists_central_scalar`: a norm-one scalar `λ I` is a central element of `U(σ, H)`.
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical Matrix
open scoped TensorProduct

/-! ## The order of `2` modulo `2^k + 1` -/

/-- `2^d ≠ 1` modulo `2^k + 1` for `0 < d < 2k`. -/
theorem two_pow_ne_one {k d : ℕ} (hd0 : 0 < d) (hd : d < 2 * k) :
    (2 : ZMod (2 ^ k + 1)) ^ d ≠ 1 := by
  have hk : (2 : ZMod (2 ^ k + 1)) ^ k = -1 := by
    have h0 : ((2 ^ k + 1 : ℕ) : ZMod (2 ^ k + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  intro h
  rcases le_or_gt d k with hdk | hdk
  · have h' : ((2 ^ d : ℕ) : ZMod (2 ^ k + 1)) = ((1 : ℕ) : ZMod (2 ^ k + 1)) := by
      push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    have hlt : 2 ^ d < 2 ^ k + 1 := Nat.lt_succ_of_le (Nat.pow_le_pow_right (by norm_num) hdk)
    have hlt1 : 1 < 2 ^ k + 1 := by have := Nat.one_le_two_pow (n := k); omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt1] at h'
    have : 1 < 2 ^ d := Nat.one_lt_two_pow hd0.ne'
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, d = k + j := ⟨d - k, by omega⟩
    rw [pow_add, hk, neg_one_mul, neg_eq_iff_eq_neg] at h
    have h' : ((2 ^ j + 1 : ℕ) : ZMod (2 ^ k + 1)) = 0 := by
      push_cast; rw [h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hlt : 2 ^ j + 1 < 2 ^ k + 1 := by
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (show j < k by omega)
      omega
    exact absurd (Nat.le_of_dvd (by positivity) h') (by omega)

/-- `2` has order `2k` modulo `2^k + 1`, `k ≥ 1`. -/
theorem orderOf_two {k : ℕ} (hk : 0 < k) : orderOf (2 : ZMod (2 ^ k + 1)) = 2 * k := by
  have hk' : (2 : ZMod (2 ^ k + 1)) ^ k = -1 := by
    have h0 : ((2 ^ k + 1 : ℕ) : ZMod (2 ^ k + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by rw [mul_comm, pow_mul, hk']; norm_num, fun d hd hd0 => two_pow_ne_one hd0 hd⟩

/-- If `2^k + 1` divides `2^a + 2^b`, `k ≥ 1`, then `b ≡ a + k (mod 2k)` (`family:binary-acyclic`). -/
theorem two_pow_modEq_of_dvd {k a b : ℕ} (hk : 0 < k) (h : 2 ^ k + 1 ∣ 2 ^ a + 2 ^ b) :
    a + k ≡ b [MOD 2 * k] := by
  have hk' : (2 : ZMod (2 ^ k + 1)) ^ k = -1 := by
    have h0 : ((2 ^ k + 1 : ℕ) : ZMod (2 ^ k + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h0 : ((2 ^ a + 2 ^ b : ℕ) : ZMod (2 ^ k + 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  have : (2 : ZMod (2 ^ k + 1)) ^ (a + k) = 2 ^ b := by
    rw [pow_add, hk', mul_neg_one]
    exact (eq_neg_of_add_eq_zero_right h0).symm
  have hcop : Nat.Coprime 2 (2 ^ k + 1) := by
    rw [Nat.coprime_two_left]
    exact (Nat.even_pow.2 ⟨even_two, hk.ne'⟩).add_one
  set u := ZMod.unitOfCoprime 2 hcop
  have hu : ((u : ZMod (2 ^ k + 1))) = 2 := by
    rw [ZMod.coe_unitOfCoprime]; norm_num
  have h' : u ^ (a + k) = u ^ b := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu, this])
  rw [pow_eq_pow_iff_modEq, ← orderOf_units, hu, orderOf_two hk] at h'
  exact h'

/-! ## The involution of a finite field of characteristic two -/

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- A nontrivial involution `σ` of a finite field of characteristic `2`: `[K : F_2] = 2f`, `f ≥ 1`,
`|K| = 2^{2f}` and `σ(x) = x^{2^f}`. -/
theorem unitary_frob (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) (hσσ : ∀ x, σ (σ x) = x) :
    ∃ f : ℕ, 0 < f ∧ Nat.log 2 (Fintype.card K) = 2 * f ∧ Fintype.card K = 2 ^ (2 * f) ∧
      ∀ x : K, σ x = x ^ 2 ^ f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h2 : σ.trans σ = RingEquiv.refl K := RingEquiv.ext fun x => hσσ x
  obtain ⟨heven, hσr⟩ := GroupIso.MatrixGroup.LCSel.involution_eq_of_finite (p := 2) σ hσ h2
  set e := Module.finrank (ZMod 2) K
  have hK : Fintype.card K = 2 ^ e := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  obtain ⟨f, hf⟩ := heven
  have he : e = 2 * f := by omega
  have hf2 : e / 2 = f := by omega
  rw [hf2] at hσr
  refine ⟨f, Nat.pos_of_ne_zero fun h0 => hσ (RingEquiv.ext fun x => ?_), ?_, by rw [hK, he],
    hσr⟩
  · rw [hσr, h0, pow_zero, pow_one]; rfl
  · rw [hK, he, Nat.log_pow (by norm_num)]

/-- **A norm-one scalar acting nontrivially on `V^{[a]} ⊗ V^{[b]}`** (`family:binary-acyclic`): unless
`b ≡ a + f (mod 2f)`, `2f = [K : F_2]`, some `λ` with `λ σ(λ) = 1` has `λ^{2^a + 2^b} ≠ 1`; take
`λ` of order `2^f + 1` in the cyclic group `K^×` (of order `2^{2f} - 1`). -/
theorem exists_norm_one_twist (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) (a b : ℕ)
    (hab : ¬a + Nat.log 2 (Fintype.card K) / 2 ≡ b [MOD Nat.log 2 (Fintype.card K)]) :
    ∃ c : K, c ≠ 0 ∧ c * σ c = 1 ∧ c ^ (2 ^ a + 2 ^ b) ≠ 1 := by
  obtain ⟨f, hf0, hlog, hcard, hσf⟩ := unitary_frob σ hσ hσσ
  rw [hlog, show 2 * f / 2 = f by omega] at hab
  have hdvd : 2 ^ f + 1 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hcard]
    refine ⟨2 ^ f - 1, ?_⟩
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    zify [h1, Nat.one_le_two_pow (n := 2 * f)]
    rw [mul_comm 2 f, pow_mul]
    ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hg0 : orderOf g ≠ 0 := by rw [hg]; exact Nat.card_pos.ne'
  have hord : orderOf (g ^ (orderOf g / (2 ^ f + 1))) = 2 ^ f + 1 :=
    orderOf_pow_orderOf_div hg0 (hg ▸ hdvd)
  set u := g ^ (orderOf g / (2 ^ f + 1))
  refine ⟨(u : K), u.ne_zero, ?_, fun h => hab ?_⟩
  · rw [hσf, ← pow_succ', ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  · have h' : u ^ (2 ^ a + 2 ^ b) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h]; rfl)
    have := orderOf_dvd_of_pow_eq_one h'
    rw [hord] at this
    exact two_pow_modEq_of_dvd hf0 this

/-! ## Scalars on twisted tensor products -/

omit [Fintype K] in
/-- The scalar matrix `c I` acts on `V^{[a]} ⊗ V^{[b]}` by `c^{2^a + 2^b}`. -/
theorem tprod_twist_scalar {n : ℕ} (g : GL (Fin n) K) (c : K)
    (hs : (g : Matrix (Fin n) (Fin n) K) = c • 1) (a b : ℕ)
    (x : (Fin n → K) ⊗[K] (Fin n → K)) :
    Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b)) g x =
      c ^ (2 ^ a + 2 ^ b) • x := by
  have htw : ∀ r (v : Fin n → K), matRep (twistHom 2 n r) g v = c ^ 2 ^ r • v := by
    intro r v
    rw [matRep_apply]
    have : ((twistHom 2 n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c ^ 2 ^ r • 1 := by
      ext i j
      simp only [twistHom, Matrix.GeneralLinearGroup.map_apply, hs, Matrix.smul_apply, smul_eq_mul, iterateFrobenius_def]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    rw [this, Matrix.smul_mulVec, Matrix.one_mulVec]
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, htw, htw, TensorProduct.smul_tmul_smul,
      pow_add]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

omit [Fintype K] [CharP K 2] in
/-- A norm-one scalar `c I` (`c σ(c) = 1`) is a central element of `U(σ, H)`. -/
theorem exists_central_scalar {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (c : K)
    (hc0 : c ≠ 0) (hcσ : c * σ c = 1) :
    ∃ s : uG σ H, ((s : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c • 1 ∧ ∀ g, s * g = g * s := by
  let u : GL (Fin n) K := Units.map (algebraMap K (Matrix (Fin n) (Fin n) K)).toMonoidHom
    (Units.mk0 c hc0)
  have hu : (u : Matrix (Fin n) (Fin n) K) = c • 1 := by
    simp [u, Algebra.algebraMap_eq_smul_one]
  have hmem : u ∈ uG σ H := by
    show ((u : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * u = H
    rw [hu]
    have : ((c • (1 : Matrix (Fin n) (Fin n) K)).map σ) = σ c • 1 := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, hcσ, one_smul]
  refine ⟨⟨u, hmem⟩, hu, fun g => ?_⟩
  apply Subtype.ext; apply Units.ext
  show (u : Matrix (Fin n) (Fin n) K) * _ = _ * (u : Matrix (Fin n) (Fin n) K)
  rw [hu, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end GroupIso.Classical.P6bC2BA
