import GroupIso.ThreeTensor.Alg3.W13Ax.USpan

/-!
# Invariant subspaces of the cubic products of `SU_n` and `SL_n` agree (`|K₀| ≥ 4`)

`sl_pres_of_su_fix`: let `K` be a field with an involution `σ` whose fixed field `K₀` has at least
four elements, `H` a nondegenerate `σ`-Hermitian Gram matrix on `K^n` with hyperbolic coordinates
`V = E ⊕ E' ⊕ Z` (`W4SqR.UCoords`, `dim E ≥ 2`), and `Y` a subspace of the pure cube
`V ⊗ V ⊗ V` (`d = false`) or of the mixed product `V ⊗ V ⊗ V^*` (`d = true`) of `V = K^n`, in
coordinates. If `Y` is invariant under the special unitary group `SU(σ, H)`, it is invariant under
`SL_n(K)`, in every characteristic (`GroupIso.W13Ax.sl_pres_of_su` needs `6 ≠ 0`).

Proof, with root elements instead of root vectors:

* for a square-zero `N`, `actG d (1 + t N) = 1 + t s₁ + t² s₂ + t³ s₃` with fixed `s₁, s₂, s₃`;
  if this preserves `Y` for three distinct nonzero `t`, then so do `s₁, s₂, s₃` (a Vandermonde
  system, `mem_of_three`), hence `actG d (1 + c N)` for every `c ∈ K` (`pres_root_all`);
* for a skew-Hermitian `B` and `t ∈ K₀`, `1 + t Q_a B P_b ∈ SU`; skew-Hermitian matrices span all
  matrices over `K` (`B = S₁ + λ S₂`, `σ λ ≠ λ`, in every characteristic), and the elements
  `1 + Q_a B P_b` multiply additively, so `1 + Q_a B P_b` preserves `Y` for every `B`
  (`pres_qa`), and likewise `1 + Q_b B P_a`;
* commutators of these give the elementary matrices inside `E` and `E'` (`levi_mem`); conjugating
  `1 + Q_b E_{kl} P_a` and `1 + Q_b E_{lk} P_a` by the root elements
  `1 + nm(a E_{kk}, -σ(t) E_{ks}, t E_{sk})` of `SU` through `Z` (`a + σ(a) + σ(t) t = 0`, from an
  element of trace one) and cancelling the known factors gives `1 + Q_z (t E_{sl}) P_a` and
  `1 + Q_b (σ(t) E_{ls}) P_z` (`z_mem`);
* these generate `SL_n(K)` (`W4SqR.UCoords.sl_mem`).

This is the step "a single connected classical group" of `cubic:highest-weight-setup` for the unitary
groups over a field whose fixed field has at least four elements, the twisted form of Steinberg's
restriction theorem used at `cubic:finite-restriction` for these modules. All proved.
-/

namespace GroupIso.W19Ax

open GroupIso.Classical GroupIso.W4SqR GroupIso.W11Ax GroupIso.W13Ax Matrix

/-! ## A Vandermonde system -/

section Vandermonde

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- **Three values determine a cubic without constant term**: if `t a + t² b + t³ c` lies in a
subspace `P` for three distinct nonzero `t`, then `a, b, c ∈ P`. -/
theorem mem_of_three {P : Submodule K M} {a b c : M} {t₁ t₂ t₃ : K} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (h₃ : t₃ ≠ 0) (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃)
    (hv : ∀ t, t = t₁ ∨ t = t₂ ∨ t = t₃ → t • a + t ^ 2 • b + t ^ 3 • c ∈ P) :
    a ∈ P ∧ b ∈ P ∧ c ∈ P := by
  have hw : ∀ t, t = t₁ ∨ t = t₂ ∨ t = t₃ → a + t • b + t ^ 2 • c ∈ P := by
    intro t ht
    have h0 : t ≠ 0 := by rcases ht with rfl | rfl | rfl <;> assumption
    rw [← Submodule.smul_mem_iff P h0]
    convert hv t ht using 1
    module
  have hu : ∀ s t, (s = t₁ ∨ s = t₂ ∨ s = t₃) → (t = t₁ ∨ t = t₂ ∨ t = t₃) → s ≠ t →
      b + (s + t) • c ∈ P := by
    intro s t hs ht hst
    rw [← Submodule.smul_mem_iff P (sub_ne_zero.2 (Ne.symm hst))]
    convert P.sub_mem (hw t ht) (hw s hs) using 1
    module
  have hu₂ := hu t₁ t₂ (Or.inl rfl) (Or.inr (Or.inl rfl)) h₁₂
  have hu₃ := hu t₁ t₃ (Or.inl rfl) (Or.inr (Or.inr rfl)) h₁₃
  have hc : c ∈ P := by
    rw [← Submodule.smul_mem_iff P (sub_ne_zero.2 (Ne.symm h₂₃))]
    convert P.sub_mem hu₃ hu₂ using 1
    module
  have hb : b ∈ P := by
    convert P.sub_mem hu₂ (P.smul_mem (t₁ + t₂) hc) using 1
    module
  refine ⟨?_, hb, hc⟩
  convert P.sub_mem (P.sub_mem (hw t₁ (Or.inl rfl)) (P.smul_mem t₁ hb)) (P.smul_mem (t₁ ^ 2) hc)
    using 1
  module

end Vandermonde

/-! ## Root elements on the cubic product -/

section Root

variable {K : Type} [Field K] {n : ℕ}

/-- The matrices preserving `Y`, a subspace. -/
def presSub (Y : Submodule K (Idx n → K)) : Submodule K (Matrix (Idx n) (Idx n) K) where
  carrier := {T | Pres Y T}
  add_mem' := pres_add
  zero_mem' := fun y _ => by simp
  smul_mem' := fun c _ h => pres_smul c h

/-- The matrices whose action `actG d` preserves `Y`, a monoid. -/
def presMon (d : Bool) (Y : Submodule K (Idx n → K)) : Submonoid (Matrix (Fin n) (Fin n) K) where
  carrier := {g | Pres Y (actG d g)}
  mul_mem' := fun {a b} ha hb => by
    show Pres Y (actG d (a * b))
    rw [actG_mul]; exact pres_mul ha hb
  one_mem' := by show Pres Y (actG d 1); rw [actG_one]; exact pres_one

theorem mem_presMon {d : Bool} {Y : Submodule K (Idx n → K)} {g : Matrix (Fin n) (Fin n) K} :
    g ∈ presMon d Y ↔ Pres Y (actG d g) := Iff.rfl

/-- **Root elements for all scalars from three**: if `actG d (1 + t N)` (`N² = 0`) preserves `Y`
for three distinct nonzero `t`, then it does for every `t`. -/
theorem pres_root_all {d : Bool} {Y : Submodule K (Idx n → K)} {N : Matrix (Fin n) (Fin n) K}
    (hN : N * N = 0) {t₁ t₂ t₃ : K} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₃ : t₃ ≠ 0) (h₁₂ : t₁ ≠ t₂)
    (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃)
    (h : ∀ t, t = t₁ ∨ t = t₂ ∨ t = t₃ → Pres Y (actG d (1 + t • N))) (c : K) :
    Pres Y (actG d (1 + c • N)) := by
  have key : ∀ t : K, actG d (1 + t • N) - 1 = t • s1 N N (ta d N) + t ^ 2 • s2 N N (ta d N) +
      t ^ 3 • kr N N (ta d N) := by
    intro t
    rw [actG_one_add hN, kr_one_add]
    abel
  obtain ⟨ha, hb, hc⟩ := mem_of_three (P := presSub Y) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (fun t ht => by
    show Pres Y _
    rw [← key]
    exact pres_sub (h t ht) pres_one)
  rw [actG_one_add hN, kr_one_add]
  exact pres_add (pres_add (pres_add pres_one (pres_smul _ ha)) (pres_smul _ hb)) (pres_smul _ hc)

end Root

/-! ## Ring identities -/

section Ring

variable {R : Type*} [Ring R]

/-- The commutator of two square-zero elements with `v u = 0`. -/
theorem comm_one_add {u v : R} (hu : u * u = 0) (hv : v * v = 0) (hvu : v * u = 0) :
    (1 + u) * (1 + v) * (1 - u) * (1 - v) = 1 + u * v := by
  have h1 : u * v * u = 0 := by rw [mul_assoc, hvu, mul_zero]
  have h2 : u * v * v = 0 := by rw [mul_assoc, hv, mul_zero]
  have e1 : (1 + u) * (1 + v) = 1 + u + v + u * v := by noncomm_ring
  have e2 : (1 + u + v + u * v) * (1 - u) = 1 + v + u * v := by
    have : (1 + u + v + u * v) * (1 - u) = 1 + v + u * v - u * u - v * u - u * v * u := by
      noncomm_ring
    rw [this, hu, hvu, h1]; abel
  have e3 : (1 + v + u * v) * (1 - v) = 1 + u * v := by
    have : (1 + v + u * v) * (1 - v) = 1 + u * v - v * v - u * v * v := by noncomm_ring
    rw [this, hv, h2]; abel
  rw [e1, e2, e3]

/-- Cancelling a square-zero factor. -/
theorem one_sub_mul_cancel {A B : R} (hA : A * A = 0) (hAB : A * B = 0) :
    (1 - A) * (1 + A + B) = 1 + B := by
  have : (1 - A) * (1 + A + B) = 1 + B - A * A - A * B := by noncomm_ring
  rw [this, hA, hAB]; abel

theorem conj_one_add {g g' Z : R} (h : g * g' = 1) : g * (1 + Z) * g' = 1 + g * Z * g' := by
  rw [mul_add, add_mul, mul_one, h]

end Ring

/-! ## The comparison -/

section Span

variable {K : Type} [Field K] {n m r : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- Three distinct nonzero elements of the fixed field of `σ`. -/
def Fix3 (σ : K ≃+* K) : Prop :=
  ∃ t₁ t₂ t₃ : K, σ t₁ = t₁ ∧ σ t₂ = t₂ ∧ σ t₃ = t₃ ∧ t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₃ ≠ 0 ∧ t₁ ≠ t₂ ∧
    t₁ ≠ t₃ ∧ t₂ ≠ t₃

theorem qa_mul (X : UCoords σ H m r) (A B : Matrix (Fin m) (Fin m) K) :
    (1 + X.Qa * A * X.Pb) * (1 + X.Qa * B * X.Pb) = 1 + X.Qa * (A + B) * X.Pb := by
  have h0 : X.Qa * A * X.Pb * (X.Qa * B * X.Pb) = 0 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pb X.Qa, X.hba, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, h0, add_zero, Matrix.mul_add, Matrix.add_mul]
  abel

theorem one_sub_qa (X : UCoords σ H m r) (A : Matrix (Fin m) (Fin m) K) :
    1 - X.Qa * A * X.Pb = 1 + X.Qa * (-A) * X.Pb := by
  rw [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]

variable (d : Bool) {Y : Submodule K (Idx n → K)}
  (hY : ∀ k : Matrix (Fin n) (Fin n) K, ct σ k * H * k = H → k.det = 1 → Pres Y (actG d k))
include hY

/-- **Step 1**: `1 + Q_a B P_b` preserves `Y` for every `B`. -/
theorem pres_qa (hfix : Fix3 σ) (hσ1 : σ ≠ RingEquiv.refl K) (hσ2 : ∀ a, σ (σ a) = a)
    (X : UCoords σ H m r) (B : Matrix (Fin m) (Fin m) K) :
    1 + X.Qa * B * X.Pb ∈ presMon d Y := by
  obtain ⟨t₁, t₂, t₃, f₁, f₂, f₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hfix
  -- skew-Hermitian `B`, all scalars
  have skew : ∀ S : Matrix (Fin m) (Fin m) K, ct σ S = -S → ∀ c : K,
      1 + c • (X.Qa * S * X.Pb) ∈ presMon d Y := by
    intro S hS c
    obtain ⟨u1, u2⟩ := uc_qa_unitary_aux X hS
    refine pres_root_all (uc_qa_sq X S) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (fun t ht => ?_) c
    refine hY _ (unitary_one_add u1 u2 ?_) (uc_qa_det X S t)
    rcases ht with rfl | rfl | rfl <;> assumption
  -- an element of `K` outside `K₀`
  obtain ⟨μ, hμ⟩ : ∃ μ : K, σ μ ≠ μ := by
    by_contra h
    push Not at h
    exact hσ1 (RingEquiv.ext h)
  have hθ0 : μ - σ μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
  obtain ⟨S2, hS2d⟩ : ∃ S : Matrix (Fin m) (Fin m) K, S = (μ - σ μ)⁻¹ • (B + ct σ B) :=
    ⟨_, rfl⟩
  obtain ⟨S1, hS1d⟩ : ∃ S : Matrix (Fin m) (Fin m) K, S = B - μ • S2 := ⟨_, rfl⟩
  have hctct : ct σ (ct σ B) = B := ct_ct σ hσ2 B
  have hσθ : σ (μ - σ μ)⁻¹ = -(μ - σ μ)⁻¹ := by
    rw [map_inv₀, map_sub, hσ2, ← neg_sub, inv_neg]
  have hS2 : ct σ S2 = -S2 := by
    rw [hS2d, ct_smul, ct_add, hctct, hσθ, neg_smul, add_comm]
  have hS1 : ct σ S1 = -S1 := by
    have e1 : (μ - σ μ) • S2 = B + ct σ B := by
      rw [hS2d, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
    have hct : ct σ S1 = ct σ B - σ μ • ct σ S2 := by
      rw [hS1d]; ext i j; simp
    have : ct σ B = (μ - σ μ) • S2 - B := by rw [e1]; abel
    rw [hct, hS2, this, hS1d]
    module
  have hB : B = S1 + μ • S2 := by rw [hS1d]; abel
  rw [hB, ← qa_mul]
  refine (presMon d Y).mul_mem ?_ ?_
  · have := skew S1 hS1 1
    rwa [one_smul] at this
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    exact skew S2 hS2 μ

omit hY in
/-- **Step 2**: the elementary matrices inside `E`, from the commutators of the two families. -/
theorem levi_mem (X : UCoords σ H m r) (hU : ∀ B, 1 + X.Qa * B * X.Pb ∈ presMon d Y)
    (hL : ∀ B, 1 + X.Qb * B * X.Pa ∈ presMon d Y) {k l : Fin m} (hkl : k ≠ l) (c : K) :
    1 + X.Qa * Matrix.single k l c * X.Pa ∈ presMon d Y := by
  set u := X.Qa * Matrix.single k k (1 : K) * X.Pb
  set v := X.Qb * Matrix.single k l c * X.Pa
  have hu : u * u = 0 := by
    simp only [u, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pb X.Qa, X.hba, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  have hv : v * v = 0 := by
    simp only [v, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pa X.Qb, X.hab, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  have hvu : v * u = 0 := by
    simp only [u, v, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pa X.Qa, X.haa, Matrix.one_mul, ← Matrix.mul_assoc
      (Matrix.single k l c), Matrix.single_mul_single_of_ne _ _ _ _ hkl.symm]
    simp
  have huv : u * v = X.Qa * Matrix.single k l c * X.Pa := by
    simp only [u, v, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.Pb X.Qb, X.hbb, Matrix.one_mul, ← Matrix.mul_assoc
      (Matrix.single k k 1), Matrix.single_mul_single_same, one_mul]
  rw [← huv, ← comm_one_add hu hv hvu]
  refine (presMon d Y).mul_mem ((presMon d Y).mul_mem ((presMon d Y).mul_mem (hU _) (hL _)) ?_) ?_
  · rw [one_sub_qa]; exact hU _
  · rw [show 1 - v = 1 + X.Qb * (-Matrix.single k l c) * X.Pa by
      rw [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]]
    exact hL _

/-- `SU` is contained in the monoid. -/
theorem su_mem {g : Matrix (Fin n) (Fin n) K} (hg : ct σ g * H * g = H) (hd : g.det = 1) :
    g ∈ presMon d Y := hY g hg hd

/-- Conjugation by `SU` preserves the monoid. -/
theorem conj_mem {g g' M : Matrix (Fin n) (Fin n) K} (hg : ct σ g * H * g = H) (hd : g.det = 1)
    (h : g * g' = 1) (hM : M ∈ presMon d Y) : g * M * g' ∈ presMon d Y := by
  obtain ⟨hg', hd'⟩ := su_right_inv hg hd h
  exact (presMon d Y).mul_mem ((presMon d Y).mul_mem (hY g hg hd) hM) (hY g' hg' hd')

/-- **Step 3**: elementary matrices through `Z`. -/
theorem z_mem (hσ1 : σ ≠ RingEquiv.refl K) (hσ2 : ∀ a, σ (σ a) = a) (X : UCoords σ H m r)
    (hU : ∀ B, 1 + X.Qa * B * X.Pb ∈ presMon d Y) (hL : ∀ B, 1 + X.Qb * B * X.Pa ∈ presMon d Y)
    (s : Fin r) {k l : Fin m} (hkl : k ≠ l) (t : K) :
    1 + X.Qz * Matrix.single s l t * X.Pa ∈ presMon d Y ∧
      1 + X.Qb * Matrix.single l s (σ t) * X.Pz ∈ presMon d Y := by
  -- a scalar `a` with `a + σ a + σ t t = 0`
  obtain ⟨a, ha⟩ : ∃ a : K, a + σ a + σ t * t = 0 := by
    obtain ⟨d₀, hd₀⟩ := P6bDerTr.exists_trace_ne hσ1
    obtain ⟨θ, hθ⟩ : ∃ θ : K, θ + σ θ = 1 := by
      refine ⟨d₀ / (d₀ + σ d₀), ?_⟩
      rw [map_div₀, map_add, hσ2, add_comm (σ d₀), ← add_div, div_self hd₀]
    refine ⟨-(σ t * t * θ), ?_⟩
    rw [map_neg, map_mul, map_mul, hσ2, mul_comm (σ t) t]
    linear_combination (-(σ t * t)) * hθ
  set N := X.nm (Matrix.single k k a) (Matrix.single k s (-σ t)) (Matrix.single s k t) with hNdef
  have hunit : ct σ (1 + N) * H * (1 + N) = H := by
    refine uc_nm_unitary' X ?_ ?_ hσ2
    · rw [ct_single, ← Matrix.single_neg]
    · rw [ct_single, ct_single, Matrix.single_mul_single_same, ← Matrix.single_add,
        ← Matrix.single_add, ha, Matrix.single_zero]
  have hdet : (1 + N).det = 1 := uc_nm_det X _ _ _
  have hinv : (1 + N) * (1 - N + N * N) = 1 := uc_nm_inv X _ _ _
  have hPaN : X.Pa * N = Matrix.single k k a * X.Pb + Matrix.single k s (-σ t) * X.Pz := by
    simp only [hNdef, UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.haa, X.haz,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hPbN : X.Pb * N = 0 := by
    simp only [hNdef, UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hba, X.hbz,
      Matrix.zero_mul, add_zero]
  have hPzN : X.Pz * N = Matrix.single s k t * X.Pb := by
    simp only [hNdef, UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hza, X.hzz,
      Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hNQb : ∀ B : Matrix (Fin m) (Fin m) K, N * (X.Qb * B * X.Pa) =
      X.Qa * (Matrix.single k k a * B) * X.Pa + X.Qz * (Matrix.single s k t * B) * X.Pa := by
    intro B
    simp only [hNdef, UCoords.nm, Matrix.add_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc X.Pb X.Qb, ← Matrix.mul_assoc X.Pz X.Qb, X.hbb, X.hzb,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  -- products of matrices `Q_x A P_y` vanish when `P_y Q_x' = 0`
  refine ⟨?_, ?_⟩
  · -- `Y' = Q_b E_{kl} P_a`: `Y' N = 0`
    set Yp := X.Qb * Matrix.single k l (1 : K) * X.Pa
    set Z1 := X.Qa * Matrix.single k l a * X.Pa
    set Z2 := X.Qz * Matrix.single s l t * X.Pa
    have hYN : Yp * N = 0 := by
      simp only [Yp]
      rw [Matrix.mul_assoc, hPaN]
      simp only [Matrix.mul_add, Matrix.mul_assoc, sms_ne k hkl.symm, Matrix.mul_zero, add_zero]
    have hNY : N * Yp = Z1 + Z2 := by
      simp only [Yp, Z1, Z2]
      rw [hNQb, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, mul_one]
    have hconj : 1 + Yp + (Z1 + Z2) ∈ presMon d Y := by
      have := conj_mem d hY hunit hdet hinv (hL (Matrix.single k l 1))
      rw [conj_one_add hinv, Matrix.mul_assoc, show Yp * (1 - N + N * N) = Yp by
        rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hYN,
          Matrix.zero_mul, sub_zero, add_zero], Matrix.add_mul, Matrix.one_mul, hNY] at this
      rwa [← add_assoc] at this
    have hYY : Yp * Yp = 0 := by
      simp only [Yp, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Pa X.Qb, X.hab, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    have hYZ : Yp * (Z1 + Z2) = 0 := by
      simp only [Yp, Z1, Z2, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Pa X.Qa, X.haa, Matrix.one_mul, ← Matrix.mul_assoc X.Pa X.Qz, X.haz,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc
        (Matrix.single k l 1), Matrix.single_mul_single_of_ne _ _ _ _ hkl.symm]
      simp
    have hZZ : Z1 * Z1 = 0 := by
      simp only [Z1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Pa X.Qa, X.haa, Matrix.one_mul, ← Matrix.mul_assoc
        (Matrix.single k l a), Matrix.single_mul_single_of_ne _ _ _ _ hkl.symm]
      simp
    have hZZ' : Z1 * Z2 = 0 := by
      simp only [Z1, Z2, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Pa X.Qz, X.haz, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    have h1 : 1 - Yp ∈ presMon d Y := by
      rw [show 1 - Yp = 1 + X.Qb * (-Matrix.single k l (1 : K)) * X.Pa by
        simp only [Yp]; rw [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]]
      exact hL _
    have h2 : 1 - Z1 ∈ presMon d Y := by
      rw [show 1 - Z1 = 1 + X.Qa * Matrix.single k l (-a) * X.Pa by
        simp only [Z1]; rw [← Matrix.single_neg, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]]
      exact levi_mem d X hU hL hkl _
    have := (presMon d Y).mul_mem h2 ((presMon d Y).mul_mem h1 hconj)
    rwa [one_sub_mul_cancel hYY hYZ, ← add_assoc, one_sub_mul_cancel hZZ hZZ'] at this
  · -- `Y'' = Q_b E_{lk} P_a`: `N Y'' = 0`
    set Yp := X.Qb * Matrix.single l k (1 : K) * X.Pa
    set A2 := X.Qb * Matrix.single l k (-(a + σ t * t)) * X.Pb
    set A3 := X.Qb * Matrix.single l s (σ t) * X.Pz
    have hNY : N * Yp = 0 := by
      simp only [Yp]
      rw [hNQb, Matrix.single_mul_single_of_ne _ _ _ _ hkl,
        Matrix.single_mul_single_of_ne _ _ _ _ hkl]
      simp
    have hYN : Yp * N = X.Qb * Matrix.single l k a * X.Pb +
        X.Qb * Matrix.single l s (-σ t) * X.Pz := by
      simp only [Yp]
      rw [Matrix.mul_assoc _ X.Pa, hPaN]
      simp only [Matrix.mul_add, Matrix.mul_assoc, sms_same, one_mul]
    have hYNN : Yp * N * N = X.Qb * Matrix.single l k (-(σ t * t)) * X.Pb := by
      rw [hYN, Matrix.add_mul]
      simp only [Matrix.mul_assoc, hPbN, hPzN, Matrix.mul_zero, zero_add, sms_same, neg_mul]
    have hW : -(Yp * N) + Yp * N * N = A2 + A3 := by
      rw [hYNN, hYN]
      simp only [A2, A3, ← Matrix.single_neg, Matrix.single_add, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_add, Matrix.add_mul]
      abel
    have hconj : 1 + Yp + (A2 + A3) ∈ presMon d Y := by
      have := conj_mem d hY hunit hdet hinv (hL (Matrix.single l k 1))
      rw [conj_one_add hinv] at this
      have e : (1 + N) * Yp * (1 - N + N * N) = Yp + (-(Yp * N) + Yp * N * N) := by
        rw [← conj_left_zero hNY]; abel
      rwa [e, hW, ← add_assoc] at this
    have hYY : Yp * Yp = 0 := by
      simp only [Yp, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Pa X.Qb, X.hab, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    have hYA : Yp * (A2 + A3) = 0 := by
      simp only [Yp, A2, A3, Matrix.mul_add, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc X.Pa X.Qb, X.hab, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    have hAA : A2 * A2 = 0 := by
      simp only [A2, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Pb X.Qb, X.hbb, Matrix.one_mul, ← Matrix.mul_assoc
        (Matrix.single l k _), Matrix.single_mul_single_of_ne _ _ _ _ hkl]
      simp
    have hAA' : A2 * A3 = 0 := by
      simp only [A2, A3, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Pb X.Qb, X.hbb, Matrix.one_mul, ← Matrix.mul_assoc
        (Matrix.single l k _), Matrix.single_mul_single_of_ne _ _ _ _ hkl]
      simp
    have h1 : 1 - Yp ∈ presMon d Y := by
      rw [show 1 - Yp = 1 + X.Qb * (-Matrix.single l k (1 : K)) * X.Pa by
        simp only [Yp]; rw [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]]
      exact hL _
    have h2 : 1 - A2 ∈ presMon d Y := by
      rw [show 1 - A2 = 1 + X.swap.Qa * Matrix.single l k (a + σ t * t) * X.swap.Pa by
        simp only [A2, UCoords.swap]
        rw [← Matrix.single_neg, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]]
      exact levi_mem d X.swap hL hU hkl.symm _
    have := (presMon d Y).mul_mem h2 ((presMon d Y).mul_mem h1 hconj)
    rwa [one_sub_mul_cancel hYY hYA, ← add_assoc, one_sub_mul_cancel hAA hAA'] at this

/-- **The comparison** (`cubic:highest-weight-setup`, `cubic:finite-restriction`, for `SU_n` with `|K₀| ≥ 4`): a subspace
of the pure cube (`d = false`) or of the mixed product (`d = true`) that is invariant under
`SU(σ, H)` is invariant under `SL_n(K)`, given hyperbolic coordinates with `dim E ≥ 2`. -/
theorem sl_pres_of_su_fix (hfix : Fix3 σ) (hσ1 : σ ≠ RingEquiv.refl K) (hσ2 : ∀ a, σ (σ a) = a)
    (X : UCoords σ H m r) (hmr : 2 * m + r = n) (hm : 2 ≤ m) (h : Matrix (Fin n) (Fin n) K)
    (hh : h.det = 1) : Pres Y (actG d h) := by
  obtain ⟨k₀, k₁, hk⟩ : ∃ a b : Fin m, b ≠ a :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hU : ∀ B, 1 + X.Qa * B * X.Pb ∈ presMon d Y := pres_qa d hY hfix hσ1 hσ2 X
  have hL : ∀ B, 1 + X.Qb * B * X.Pa ∈ presMon d Y := pres_qa d hY hfix hσ1 hσ2 X.swap
  refine X.sl_mem hmr (presMon d Y) k₀ (fun B => ?_) (fun B => ?_) (fun s c => ?_)
    (fun s c => ?_) h hh
  · simpa [UCoords.nm] using hU B
  · simpa [UCoords.nm, UCoords.swap] using hL B
  · have := (z_mem d hY hσ1 hσ2 X.swap hL hU s hk c).1
    simpa [UCoords.nm, UCoords.swap, Matrix.smul_single] using this
  · have := (z_mem d hY hσ1 hσ2 X.swap hL hU s hk (σ c)).2
    rw [hσ2] at this
    simpa [UCoords.nm, UCoords.swap, Matrix.smul_single] using this

end Span

end GroupIso.W19Ax
