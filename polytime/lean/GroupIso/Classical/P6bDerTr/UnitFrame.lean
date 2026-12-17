import GroupIso.Classical.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An orthonormal basis for a Hermitian form over a finite field

Helper for `GroupIso.Classical.unitary_frame` ([Taylor92, Ch. 10], `family:derived-and-full-groups`, `family:derived-transfer`), step P6
(key `DerTr`). Let `σ ≠ 1` be an involutive automorphism of a finite field `K` and
`h(x, y) = σ(x)ᵀ H y` a nondegenerate `σ`-Hermitian form on `K^n`.

* `invol_eq_pow`, `exists_norm_eq`: `σ(x) = x^r` with `|K| = r²`, and the norm `l ↦ l σ(l)` maps
  `K^×` onto the nonzero fixed points of `σ` (the arguments of
  `GroupIso.MatrixGroup.LCSel.involution_eq_of_finite` and `GroupIso.Deg2.R2b.norm_surj`, repeated
  here to keep the imports of `Classical/DerivedTransfer.lean` small).
* `exists_anisotropic`: a vector `y ≠ 0` orthogonal to an orthonormal family `e` and a vector `z'`
  orthogonal to `e` with `h(y, z') ≠ 0` give an anisotropic vector orthogonal to `e`: `y`, `z'`, or
  `y + c z'`, whose value is the trace `d + σ(d)` of `d = c h(y, z')` (the trace is not identically
  zero since `σ ≠ 1`).
* `exists_orthonormal`: an orthonormal family of every length `k ≤ n`, one vector at a time
  (rescaled by the surjectivity of the norm).
* `unit_frame`: the statement of `unitary_frame`.
-/

namespace GroupIso.Classical.P6bDerTr

open Matrix Module

/-! ## The involution and its norm -/

section Norm

variable {K : Type} [Field K] [Fintype K]

/-- **The involutive automorphism of `F_{p^f}`** (as `GroupIso.MatrixGroup.LCSel.
involution_eq_of_finite`): `f` is even and `σ x = x^{p^{f/2}}`. -/
theorem invol_eq_pow {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (σ : K ≃+* K)
    (h1 : σ ≠ RingEquiv.refl K) (h2 : ∀ x, σ (σ x) = x) :
    Even (Module.finrank (ZMod p) K) ∧
      ∀ x : K, σ x = x ^ (p ^ (Module.finrank (ZMod p) K / 2)) := by
  have hcomm : ∀ r : ZMod p, σ (algebraMap (ZMod p) K r) = algebraMap (ZMod p) K r := by
    intro r
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast]
  let τ : K ≃ₐ[ZMod p] K := AlgEquiv.ofRingEquiv (f := σ) hcomm
  have hτσ : ∀ x, τ x = σ x := fun _ => rfl
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).2 τ
  set Fr := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  replace hn : Fr ^ n.1 = τ := hn
  have hpow : ∀ x : K, τ x = x ^ (p ^ n.1) := by
    intro x
    rw [← hn, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  have hn0 : n.1 ≠ 0 := by
    intro h0
    apply h1
    ext x
    rw [← hτσ, hpow, h0, pow_zero, pow_one]
    rfl
  have hord : orderOf Fr = Module.finrank (ZMod p) K :=
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hsq : Fr ^ (n.1 * 2) = 1 := by
    rw [pow_mul, hn]
    ext x
    show τ (τ x) = x
    rw [hτσ, hτσ]
    exact h2 x
  have hdvd : Module.finrank (ZMod p) K ∣ n.1 * 2 := by
    have := orderOf_dvd_of_pow_eq_one hsq
    rwa [hord] at this
  have hlt : n.1 < Module.finrank (ZMod p) K := n.2
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  subst hc1
  refine ⟨⟨n.1, by omega⟩, fun x => ?_⟩
  rw [← hτσ, hpow, show Module.finrank (ZMod p) K / 2 = n.1 by omega]

/-- **Norms are onto** for `F_{r²}/F_r` (as `GroupIso.Deg2.R2b.norm_surj`): if `c ≠ 0` and
`c^r = c`, then `c = l^{r + 1}`. -/
theorem norm_surj' {r : ℕ} (hr : 2 ≤ r) (hq : Fintype.card K = r * r) {c : K}
    (hc : c ≠ 0) (hcr : c ^ r = c) : ∃ l : K, l ^ (r + 1) = c := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = r * r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hq]
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1
    (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 c hc)))
  have hc1 : (Units.mk0 c hc) ^ (r - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    have h1 : c ^ (r - 1) * c = 1 * c := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hcr, one_mul]
    exact mul_right_cancel₀ hc h1
  have hdvd : r * r - 1 ∣ k * (r - 1) := by
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hk, hc1]
  have hrr : r * r - 1 = (r - 1) * (r + 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf; omega
  rw [hrr, mul_comm k] at hdvd
  have hk' : r + 1 ∣ k := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
  obtain ⟨m, rfl⟩ := hk'
  refine ⟨((g ^ m : Kˣ) : K), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m, hk, Units.val_mk0]

/-- **The norm `l ↦ l σ(l)` is onto the nonzero fixed points of `σ`**. -/
theorem exists_norm_eq (σ : K ≃+* K) (h1 : σ ≠ RingEquiv.refl K) (h2 : ∀ x, σ (σ x) = x)
    {c : K} (hc : c ≠ 0) (hcσ : σ c = c) : ∃ l : K, l * σ l = c := by
  obtain ⟨p, hpc⟩ := CharP.exists K
  obtain ⟨-, hp, -⟩ := FiniteField.card K p
  have : Fact p.Prime := ⟨hp⟩
  let _ := ZMod.algebra K p
  obtain ⟨⟨m, hm⟩, hσp⟩ := invol_eq_pow (p := p) σ h1 h2
  set f := Module.finrank (ZMod p) K
  have hf0 : 0 < f := Module.finrank_pos
  have hm1 : f / 2 = m := by omega
  rw [hm1] at hσp
  set r := p ^ m
  have hcard : Fintype.card K = r * r := by
    rw [@Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    show p ^ f = p ^ m * p ^ m
    rw [hm, pow_add]
  have hr : 2 ≤ r := by
    have : 1 ≤ m := by omega
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos this
  obtain ⟨l, hl⟩ := norm_surj' hr hcard hc (by rw [← hσp]; exact hcσ)
  exact ⟨l, by rw [hσp, ← pow_succ']; exact hl⟩

end Norm

/-! ## Hermitian forms -/

section Herm

variable {K : Type} [Field K] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- The `σ`-sesquilinear form `h(x, y) = σ(x)ᵀ H y`. -/
def hf (x y : Fin n → K) : K := (fun i => σ (x i)) ⬝ᵥ H *ᵥ y

/-- `h(x, ·)` as a linear map. -/
def hfL (x : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun := hf σ H x
  map_add' y z := by simp [hf, Matrix.mulVec_add, dotProduct_add]
  map_smul' c y := by simp [hf, Matrix.mulVec_smul, dotProduct_smul]

theorem hfL_apply (x y : Fin n → K) : hfL σ H x y = hf σ H x y := rfl

theorem hf_add_left (x y z : Fin n → K) : hf σ H (x + y) z = hf σ H x z + hf σ H y z := by
  have : (fun i => σ ((x + y) i)) = (fun i => σ (x i)) + fun i => σ (y i) := by
    funext i; simp
  rw [hf, hf, hf, this, add_dotProduct]

theorem hf_smul_left (c : K) (x y : Fin n → K) : hf σ H (c • x) y = σ c * hf σ H x y := by
  have : (fun i => σ ((c • x) i)) = σ c • fun i => σ (x i) := by
    funext i; simp
  rw [hf, hf, this, smul_dotProduct, smul_eq_mul]

variable {σ H}

/-- Hermitian symmetry `h(y, x) = σ(h(x, y))`. -/
theorem hf_symm (hσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H) (x y : Fin n → K) :
    hf σ H y x = σ (hf σ H x y) := by
  have hH' : ∀ r s, H s r = σ (H r s) := fun r s => by
    have := congrFun (congrFun hH s) r
    simp only [Matrix.transpose_apply, Matrix.map_apply] at this
    exact this.symm
  simp only [hf, dotProduct, mulVec, map_sum, map_mul, hσ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hH' r s]; ring

/-- Nondegeneracy: a vector with `h(y, ·) = 0` is zero. -/
theorem eq_zero_of_hf (hdet : IsUnit H.det) {y : Fin n → K} (hy : ∀ z, hf σ H y z = 0) :
    y = 0 := by
  have hv : Matrix.vecMul (fun i => σ (y i)) H = 0 := by
    ext j
    have := hy (Pi.single j 1)
    rw [hf, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this
  have hσy : (fun i => σ (y i)) = 0 := by
    have := congrArg (fun v => Matrix.vecMul v H⁻¹) hv
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
      Matrix.zero_vecMul] at this
    exact this
  funext i
  have := congrFun hσy i
  simpa using this

end Herm

section Frame

variable {K : Type} [Field K] {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- The trace `d + σ(d)` is not identically zero when `σ ≠ 1`. -/
theorem exists_trace_ne (h1 : σ ≠ RingEquiv.refl K) : ∃ d : K, d + σ d ≠ 0 := by
  by_contra hall
  push Not at hall
  have h2 : (1 : K) + 1 = 0 := by simpa using hall 1
  apply h1
  ext d
  have hd := hall d
  have : d = -d := by
    calc d = d * (1 + 1) - d := by ring
      _ = -d := by rw [h2]; ring
  show σ d = d
  rw [eq_neg_of_add_eq_zero_right hd, ← this]

/-- **An anisotropic vector orthogonal to a family** (`family:unitary-coordinate-generators`: "an anisotropic vector from
the trace identity"). -/
theorem exists_anisotropic (h1 : σ ≠ RingEquiv.refl K) (hσ : ∀ x, σ (σ x) = x)
    (hH : (H.map σ)ᵀ = H) {k : ℕ} (e : Fin k → Fin n → K) {y z : Fin n → K}
    (hy : ∀ i, hf σ H (e i) y = 0) (hz : ∀ i, hf σ H (e i) z = 0) (hyz : hf σ H y z ≠ 0) :
    ∃ x, (∀ i, hf σ H (e i) x = 0) ∧ hf σ H x x ≠ 0 := by
  by_cases hyy : hf σ H y y ≠ 0
  · exact ⟨y, hy, hyy⟩
  by_cases hzz : hf σ H z z ≠ 0
  · exact ⟨z, hz, hzz⟩
  push Not at hyy hzz
  obtain ⟨d, hd⟩ := exists_trace_ne h1
  set b := hf σ H y z
  set c := d / b
  refine ⟨y + c • z, fun i => ?_, ?_⟩
  · rw [← hfL_apply, map_add, map_smul, hfL_apply, hfL_apply, hy, hz, smul_zero, add_zero]
  · have hzy : hf σ H z y = σ b := hf_symm hσ hH y z
    rw [hf_add_left, hf_smul_left, ← hfL_apply, ← hfL_apply, map_add, map_add, map_smul,
      map_smul, hfL_apply, hfL_apply, hfL_apply, hfL_apply, hyy, hzz, hzy]
    have hcb : c * b = d := by
      have hb : b ≠ 0 := hyz
      simp only [c]; field_simp
    have : 0 + c • b + σ c * (σ b + c • (0 : K)) = d + σ d := by
      rw [smul_eq_mul, smul_zero, add_zero, zero_add, ← map_mul, hcb]
    rw [this]; exact hd

/-- **One more orthonormal vector** (`family:unitary-coordinate-generators`): if `e` is an orthonormal family of length
`k < n`, there is `x` orthogonal to `e` with `h(x, x) = 1`. -/
theorem exists_next [Fintype K] (hV : (ClForm.unitary σ H).Valid) {k : ℕ} (hk : k < n)
    (e : Fin k → Fin n → K) (he : ∀ i j, hf σ H (e i) (e j) = if i = j then 1 else 0) :
    ∃ x, (∀ i, hf σ H (e i) x = 0) ∧ hf σ H x x = 1 := by
  classical
  obtain ⟨h1, hσ, hH, hdet⟩ := hV
  -- a nonzero `y` orthogonal to `e`
  let f : (Fin n → K) →ₗ[K] (Fin k → K) := LinearMap.pi fun i => hfL σ H (e i)
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨y, hyk, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hy : ∀ i, hf σ H (e i) y = 0 := fun i => congrFun (LinearMap.mem_ker.1 hyk) i
  -- `z` with `h(y, z) ≠ 0`, projected orthogonally to `e`
  obtain ⟨z, hz⟩ : ∃ z, hf σ H y z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy0 (eq_zero_of_hf hdet hall)
  set z' := z - ∑ i, hf σ H (e i) z • e i
  have hz' : ∀ j, hf σ H (e j) z' = 0 := fun j => by
    rw [← hfL_apply, map_sub, map_sum]
    simp only [map_smul, hfL_apply, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact sub_self _
  have hyz' : hf σ H y z' ≠ 0 := by
    have hye : ∀ i, hf σ H y (e i) = 0 := fun i => by rw [hf_symm hσ hH, hy, map_zero]
    rw [← hfL_apply, map_sub, map_sum]
    simp only [map_smul, hfL_apply, hye, smul_zero, Finset.sum_const_zero, sub_zero]
    exact hz
  obtain ⟨x, hxe, hxx⟩ := exists_anisotropic h1 hσ hH e hy hz' hyz'
  -- rescale by the norm
  have hfix : σ (hf σ H x x)⁻¹ = (hf σ H x x)⁻¹ := by
    rw [map_inv₀, ← hf_symm hσ hH]
  obtain ⟨l, hl⟩ := exists_norm_eq σ h1 hσ (inv_ne_zero hxx) hfix
  refine ⟨l • x, fun i => ?_, ?_⟩
  · rw [← hfL_apply, map_smul, hfL_apply, hxe, smul_zero]
  · rw [hf_smul_left, ← hfL_apply, map_smul, hfL_apply, smul_eq_mul, ← mul_assoc, mul_comm (σ l),
      hl, inv_mul_cancel₀ hxx]

/-- **An orthonormal family of every length `k ≤ n`**. -/
theorem exists_orthonormal [Fintype K] (hV : (ClForm.unitary σ H).Valid) :
    ∀ k ≤ n, ∃ e : Fin k → Fin n → K, ∀ i j, hf σ H (e i) (e j) = if i = j then 1 else 0 := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨e, he⟩ := ih (by omega)
    obtain ⟨x, hxe, hxx⟩ := exists_next hV (by omega) e he
    have hxe' : ∀ i, hf σ H x (e i) = 0 := fun i => by
      rw [hf_symm hV.2.1 hV.2.2.1, hxe, map_zero]
    refine ⟨Fin.snoc e x, fun i j => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [hxx]
      | cast j =>
        rw [Fin.snoc_last, Fin.snoc_castSucc, hxe']
        simp [(Fin.castSucc_ne_last j).symm]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc, hxe]
        simp [Fin.castSucc_ne_last i]
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, he]
        simp [Fin.castSucc_inj]

/-- The statement of `GroupIso.Classical.unitary_frame` (`family:derived-and-full-groups`, `family:derived-transfer`): a nondegenerate
`σ`-Hermitian form over a finite field has an orthonormal basis, `(P^σ)ᵀ H P = I`. -/
theorem unit_frame [Fintype K] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hH : (ClForm.unitary σ H).Valid) :
    ∃ P : GL (Fin n) K, ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1 := by
  obtain ⟨e, he⟩ := exists_orthonormal hH n le_rfl
  set P : Matrix (Fin n) (Fin n) K := Matrix.of fun r i => e i r
  have hP : (P.map σ)ᵀ * H * P = 1 := by
    ext i j
    have := he i j
    simp only [hf, dotProduct, mulVec] at this
    rw [Matrix.one_apply, ← this]
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hP' : P * ((P.map σ)ᵀ * H) = 1 := mul_eq_one_comm.1 hP
  exact ⟨⟨P, (P.map σ)ᵀ * H, hP', hP⟩, hP⟩

end Frame

end GroupIso.Classical.P6bDerTr
