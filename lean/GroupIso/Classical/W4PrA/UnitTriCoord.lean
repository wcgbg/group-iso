import GroupIso.Classical.W4PrA.UnitTriVan

/-!
# One special unitary factor: the coordinate calculation

Helpers for `GroupIso.Classical.binary_same_unitary_tri` (`tensor:binary-insertion-support`), in the
namespace `GroupIso.W4PrA`, characteristic 2. A `UForm` is an additive form `F(x, y, z)` that
vanishes on every `HTriple` (independent mutually orthogonal triples for the Hermitian form `h`).
In an orthonormal family `p` (`h(p_a, p_b) = δ_ab`):

* `u_dist`: three distinct basis indices give zero;
* `u_rep12`: the coefficient `F(p_a, p_a, p_c)` does not depend on `a ≠ c` ("if a repetition
  occurs, its repeated vector must be isotropic … subtract the values on `(x, x + w, z)` and
  `(x, w, z)`", `tensor:binary-insertion-support`, applied to `x = p_a + p_k`, `w = p_m`, `z = p_c`; this is
  the step "the orthogonal triple `(e_i + e_k, e_i + e_k, e_j)`" of the dot-product part of
  `tensor:isotropic-trilinear`);
* `u_coord`: the dot-product part of `tensor:isotropic-trilinear`:
  `F(p_a, p_b, p_c) = ℓ₁(a) δ_bc + ℓ₂(b) δ_ac + ℓ₃(c) δ_ab`; the diagonal remainder is killed
  directly by the three zero-one vectors with common support of size one (`tensor:isotropic-trilinear`),
  placed with their common index at `a`;
* `u_twist12`: for semilinear `F`, a nonzero pairing coefficient between the first two positions
  forces `ψ₁ = ψ₂ ∘ σ`: the vanishing on `(p_j + s p_k, p_j + σ(s)⁻¹ p_k, p_c)` (an isotropic
  orthogonal pair) compares the two twists coefficientwise; this is the Hermitian dual-twist
  condition of `tensor:binary-insertion-support`, obtained without the norm-one diagonal elements.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA

section UForm

variable {K : Type} [Field K] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- An additive form of three vectors vanishing on every `HTriple`. -/
structure UForm (F : (Fin n → K) → (Fin n → K) → (Fin n → K) → K) : Prop where
  add₁ : ∀ x x' y z, F (x + x') y z = F x y z + F x' y z
  add₂ : ∀ x y y' z, F x (y + y') z = F x y z + F x y' z
  add₃ : ∀ x y z z', F x y (z + z') = F x y z + F x y z'
  van : ∀ x y z w₁ w₂ w₃, HTriple σ H x y z w₁ w₂ w₃ → F x y z = 0

variable {σ H} {F : (Fin n → K) → (Fin n → K) → (Fin n → K) → K}

theorem UForm.swap12 (hF : UForm σ H F) : UForm σ H (fun x y z => F y x z) where
  add₁ x x' y z := hF.add₂ y x x' z
  add₂ x y y' z := hF.add₁ y y' x z
  add₃ x y z z' := hF.add₃ y x z z'
  van x y z w₁ w₂ w₃ h := hF.van y x z w₂ w₁ w₃ h.swap12

theorem UForm.swap23 (hF : UForm σ H F) : UForm σ H (fun x y z => F x z y) where
  add₁ x x' y z := hF.add₁ x x' z y
  add₂ x y y' z := hF.add₃ x z y y'
  add₃ x y z z' := hF.add₂ x z z' y
  van x y z w₁ w₂ w₃ h := hF.van x z y w₁ w₃ w₂ h.swap23

end UForm

section Coord

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
  {F : (Fin n → K) → (Fin n → K) → (Fin n → K) → K} {p : Fin n → Fin n → K}

/-- An index outside a small set. -/
theorem fin_avoid (S : Finset (Fin n)) (hS : S.card < n) : ∃ x, x ∉ S := by
  have : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hS
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  exact ⟨x, hx⟩

omit [CharP K 2] in
/-- Three distinct basis indices give zero. -/
theorem u_dist (hF : UForm σ H F) (hpp : ∀ a b, hf σ H (p a) (p b) = if a = b then 1 else 0)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : F (p a) (p b) (p c) = 0 :=
  hF.van _ _ _ (p a) (p b) (p c) (by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [hpp, hab, hac, hbc, hab.symm, hac.symm, hbc.symm])

/-- **Repeated arguments**: `F(p_a, p_a, p_c) = F(p_k, p_k, p_c)` for distinct `a, k, c` (with a
spare index `m`). -/
theorem u_rep12 (hF : UForm σ H F) (hpp : ∀ a b, hf σ H (p a) (p b) = if a = b then 1 else 0)
    {a k c m : Fin n} (hak : a ≠ k) (hac : a ≠ c) (ham : a ≠ m) (hkc : k ≠ c) (hkm : k ≠ m)
    (hcm : c ≠ m) : F (p a) (p a) (p c) = F (p k) (p k) (p c) := by
  have v1 := hF.van (p a + p k) (p a + p k + p m) (p c) (p a + p m) (p m) (p c) (by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [hf_add_left, hf_add_right, hpp, hak, hac, ham, hkc, hkm, hcm, hak.symm, hac.symm,
        ham.symm, hkc.symm, hkm.symm, hcm.symm, CharTwo.add_self_eq_zero])
  have v2 := hF.van (p a + p k) (p m) (p c) (p a) (p m) (p c) (by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [hf_add_left, hf_add_right, hpp, hak, hac, ham, hkc, hkm, hcm, hac.symm,
        ham.symm, hkc.symm, hkm.symm, hcm.symm])
  rw [hF.add₂ _ (p a + p k), v2, add_zero] at v1
  simp only [hF.add₁, hF.add₂, u_dist hF hpp hak hac hkc, u_dist hF hpp hak.symm hkc hac,
    add_zero, zero_add] at v1
  exact eq_of_add_eq_zero' v1

/-- The pairing coefficient between the first two positions. -/
theorem u_ell3 (hn : 4 ≤ n) (hF : UForm σ H F)
    (hpp : ∀ a b, hf σ H (p a) (p b) = if a = b then 1 else 0) :
    ∃ ℓ : Fin n → K, ∀ a c, a ≠ c → F (p a) (p a) (p c) = ℓ c := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set k0 : Fin n → Fin n := fun c => if c = i0 then i1 else i0
  have hk0 : ∀ c, k0 c ≠ c := fun c => by
    by_cases h : c = i0
    · simp only [k0, h, ite_true]; exact h01.symm
    · simp only [k0, h, ite_false]; exact Ne.symm h
  refine ⟨fun c => F (p (k0 c)) (p (k0 c)) (p c), fun a c hac => ?_⟩
  by_cases ha : a = k0 c
  · rw [ha]
  · obtain ⟨m, hm⟩ := fin_avoid {a, k0 c, c}
      (lt_of_le_of_lt Finset.card_le_three (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact u_rep12 hF hpp ha hac (Ne.symm hm.1) (hk0 c) (Ne.symm hm.2.1) (Ne.symm hm.2.2)

/-- **The coordinate calculation** (the dot-product part of `tensor:isotropic-trilinear`): in an orthonormal family, `F(p_a, p_b, p_c)` is a sum of three pairing
terms. -/
theorem u_coord (hn : 6 ≤ n) (hF : UForm σ H F)
    (hpp : ∀ a b, hf σ H (p a) (p b) = if a = b then 1 else 0) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Fin n → K, ∀ a b c, F (p a) (p b) (p c) =
      ℓ₁ a * kd b c + ℓ₂ b * kd a c + ℓ₃ c * kd a b := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨ℓ₃, hℓ₃⟩ := u_ell3 (by omega) hF hpp
  obtain ⟨ℓ₂, hℓ₂⟩ := u_ell3 (F := fun x y z => F x z y) (by omega) hF.swap23 hpp
  obtain ⟨ℓ₁, hℓ₁⟩ := u_ell3 (F := fun x y z => F z x y) (by omega) hF.swap12.swap23 hpp
  obtain ⟨D, hD⟩ : ∃ D : Fin n → K, ∀ a, F (p a) (p a) (p a) = ℓ₁ a + ℓ₂ a + ℓ₃ a + D a :=
    ⟨fun a => F (p a) (p a) (p a) - ℓ₁ a - ℓ₂ a - ℓ₃ a, fun a => by ring⟩
  have hgen : ∀ i j k, F (p i) (p j) (p k) =
      ℓ₁ i * kd j k + ℓ₂ j * kd i k + ℓ₃ k * kd i j + D i * kd i j * kd j k := by
    intro i j k
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp [kd, hD]
      · simp [kd, hik, hℓ₃ i k hik]
    · by_cases hjk : j = k
      · subst hjk; simp [kd, hij, hℓ₁ j i (Ne.symm hij)]
      · by_cases hik : i = k
        · subst hik; simp [kd, hij, hjk, hℓ₂ i j hij]
        · simp [kd, hij, hjk, hik, u_dist hF hpp hij hik hjk]
  have hD0 : ∀ a, D a = 0 := by
    intro a
    obtain ⟨b₁, h1⟩ := fin_avoid {a} (lt_of_le_of_lt (Finset.card_le_one.2 (by simp))
      (by omega))
    obtain ⟨b₂, h2'⟩ := fin_avoid {a, b₁} (lt_of_le_of_lt Finset.card_le_two (by omega))
    obtain ⟨b₃, h3⟩ := fin_avoid {a, b₁, b₂} (lt_of_le_of_lt Finset.card_le_three (by omega))
    obtain ⟨b₄, h4⟩ := fin_avoid {a, b₁, b₂, b₃}
      (lt_of_le_of_lt Finset.card_le_four (by omega))
    obtain ⟨b₅, h5⟩ := fin_avoid {a, b₁, b₂, b₃, b₄}
      (lt_of_le_of_lt Finset.card_le_five (by omega))
    have e1 : b₁ ≠ a := by simpa using h1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2' h3 h4 h5
    obtain ⟨e2, e3⟩ := h2'
    obtain ⟨e4, e5, e6⟩ := h3
    obtain ⟨e7, e8, e9, e10⟩ := h4
    obtain ⟨e11, e12, e13, e14, e15⟩ := h5
    have E := hF.van (p a + p b₁ + p b₂ + p b₃) (p a + p b₁ + p b₄ + p b₅) (p a + p b₂ + p b₄)
      (p b₃) (p b₅) (p a + p b₂ + p b₄) (by
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp [hf_add_left, hf_add_right, hpp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
            e12, e13, e14, e15, Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4, Ne.symm e5,
            Ne.symm e6, Ne.symm e7, Ne.symm e8, Ne.symm e9, Ne.symm e10, Ne.symm e11,
            Ne.symm e12, Ne.symm e13, Ne.symm e14, Ne.symm e15, CharTwo.add_self_eq_zero])
    simp only [hF.add₁, hF.add₂, hF.add₃, hgen] at E
    simp only [kd, e1, e2, e3, e4, e5, e6, e7, e9, e11, e13, e15, Ne.symm e1,
      Ne.symm e2, Ne.symm e3, Ne.symm e7, Ne.symm e8,
      Ne.symm e9, Ne.symm e10, Ne.symm e11, Ne.symm e12, Ne.symm e13, Ne.symm e14,
      ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add] at E
    linear_combination E - (ℓ₁ a + ℓ₁ b₁ + ℓ₁ b₂ + ℓ₁ b₃ + ℓ₂ a + ℓ₂ b₁ + ℓ₂ b₄ + ℓ₂ b₅ +
      ℓ₃ a + ℓ₃ b₂ + ℓ₃ b₄) * h2
  refine ⟨ℓ₁, ℓ₂, ℓ₃, fun a b c => ?_⟩
  rw [hgen, hD0, zero_mul, zero_mul, add_zero]

/-- **The twist condition** for a pairing between the first two positions. -/
theorem u_twist12 (hF : UForm σ H F) (hpp : ∀ a b, hf σ H (p a) (p b) = if a = b then 1 else 0)
    (hσ : ∀ x, σ (σ x) = x) (ψ₁ ψ₂ : K →+* K)
    (hsm₁ : ∀ (s : K) x y z, F (s • x) y z = ψ₁ s * F x y z)
    (hsm₂ : ∀ (s : K) x y z, F x (s • y) z = ψ₂ s * F x y z)
    {j k m c : Fin n} (hjk : j ≠ k) (hjm : j ≠ m) (hjc : j ≠ c) (hkm : k ≠ m) (hkc : k ≠ c)
    (hmc : m ≠ c) (hne : F (p j) (p j) (p c) ≠ 0) (s : K) : ψ₁ s = ψ₂ (σ s) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  by_cases hs : s = 0
  · simp [hs]
  have hss : σ s ≠ 0 := (map_ne_zero σ).2 hs
  set v := (σ s)⁻¹
  have hσv : σ v = s⁻¹ := by simp only [v, map_inv₀, hσ]
  have v1 := hF.van (p j + s • p k) (p m) (p c) (p j) (p m) (p c) (by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hpp, hjk, hjm, hjc, hkm,
        hkc, hmc, hjm.symm, hjc.symm, hkm.symm, hkc.symm, hmc.symm])
  have v2 := hF.van (p j + s • p k) (p j + v • p k + p m) (p c) (p j + p m) (p m) (p c) (by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hpp, hjk, hjm, hjc, hkm,
        hkc, hmc, hjk.symm, hjm.symm, hjc.symm, hkm.symm, hkc.symm, hmc.symm, hσv, v,
        inv_mul_cancel₀ hss, mul_inv_cancel₀ hs, CharTwo.add_self_eq_zero])
  rw [hF.add₂ _ (p j + v • p k), v1, add_zero] at v2
  have hrep : F (p k) (p k) (p c) = F (p j) (p j) (p c) := by
    obtain ⟨m', hm'⟩ := fin_avoid {j, k, c}
      (lt_of_le_of_lt Finset.card_le_three (by
        have : 4 ≤ n := by
          have := Finset.card_le_univ ({j, k, m, c} : Finset (Fin n))
          rw [Fintype.card_fin] at this
          refine le_trans (le_of_eq ?_) this
          rw [Finset.card_insert_of_notMem (by simp [hjk, hjm, hjc]),
            Finset.card_insert_of_notMem (by simp [hkm, hkc]),
            Finset.card_insert_of_notMem (by simp [hmc]), Finset.card_singleton]
        omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
    exact u_rep12 hF hpp hjk.symm hkc (Ne.symm hm'.2.1) hjc (Ne.symm hm'.1) (Ne.symm hm'.2.2)
  simp only [hF.add₁, hF.add₂, hsm₁, hsm₂, u_dist hF hpp hjk hjc hkc,
    u_dist hF hpp hjk.symm hkc hjc, hrep, mul_zero, add_zero, zero_add] at v2
  have h1 : F (p j) (p j) (p c) * (1 + ψ₁ s * ψ₂ v) = 0 := by linear_combination v2
  have h3 : ψ₁ s * ψ₂ v = 1 := by
    have := (mul_eq_zero.1 h1).resolve_left hne
    linear_combination this - h2
  have hu : ψ₂ v * ψ₂ (σ s) = 1 := by
    rw [← map_mul, show v * σ s = 1 from inv_mul_cancel₀ hss, map_one]
  calc ψ₁ s = ψ₁ s * (ψ₂ v * ψ₂ (σ s)) := by rw [hu, mul_one]
    _ = ψ₂ (σ s) := by rw [← mul_assoc, h3, one_mul]

end Coord

end GroupIso.W4PrA
