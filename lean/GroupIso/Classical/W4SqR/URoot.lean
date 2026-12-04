import GroupIso.Classical.W4SqR.ULevi

/-!
# Root elements of the unitary group in hyperbolic coordinates

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.su_square_contains_sl` (`family:su-square`).
In hyperbolic coordinates `V = E ⊕ E' ⊕ Z` (`UCoords`), let `𝓔 = Span_K{g ⊗ g : g ∈ U(σ, H)}` and
`S = {g : g ⊗ g ∈ 𝓔}`, a monoid (`uMon`). Given the Levi torus in `𝓔` (`u_torus_mem`):

* `nm x y w = Q_a x P_b + Q_a y P_z + Q_z w P_b` (the radical of the parabolic of `E`); the
  products and torus conjugates of the elements `1 + nm x y w` (`one_nm_mul`, `blk_nm_blk`); and
  `1 + nm x y w ∈ U(σ, H)` when `y = w^{\bar *}` and `x + x^{\bar *} = w^{\bar *} w` (`nm_unitary`).
* `up_mem`: `1 + Q_a B P_b ∈ S` for every `B ∈ Mat(m, K)` (Hermitian `B` give elements of `U`;
  the torus `diag(t, 1, 1)` scales `B` by `t`; Hermitian matrices span `Mat(m, K)`: `family:su-square`).
* `zr_mem`, `zc_mem`: `1 + Q_z (c e_{s k}) P_b ∈ S` and `1 + Q_a (c e_{k s}) P_z ∈ S` (from the root
  element `1 + nm (θ e_{kk}) e_{ks} e_{sk}` of `U`, `θ + σ(θ) = 1`, and its torus conjugates: the
  odd-dimensional root elements of `family:su-square`).

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix

section Alg

variable {K : Type} [Field K] {n m r : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
  (X : UCoords σ H m r)

/-- The swap `E ↔ E'` of hyperbolic coordinates. -/
def UCoords.swap : UCoords σ H m r where
  Qa := X.Qb
  Pa := X.Pb
  Qb := X.Qa
  Pb := X.Pa
  Qz := X.Qz
  Pz := X.Pz
  haa := X.hbb
  hbb := X.haa
  hzz := X.hzz
  hab := X.hba
  hba := X.hab
  haz := X.hbz
  hza := X.hzb
  hbz := X.haz
  hzb := X.hza
  hsum := by rw [add_comm (X.Qb * X.Pb)]; exact X.hsum
  hH := by rw [add_comm (ct σ X.Pb * X.Pa)]; exact X.hH

/-- The radical element `Q_a x P_b + Q_a y P_z + Q_z w P_b`. -/
def UCoords.nm (x : Matrix (Fin m) (Fin m) K) (y : Matrix (Fin m) (Fin r) K)
    (w : Matrix (Fin r) (Fin m) K) : Matrix (Fin n) (Fin n) K :=
  X.Qa * x * X.Pb + X.Qa * y * X.Pz + X.Qz * w * X.Pb

theorem UCoords.one_nm_mul (x x' : Matrix (Fin m) (Fin m) K) (y y' : Matrix (Fin m) (Fin r) K)
    (w w' : Matrix (Fin r) (Fin m) K) :
    (1 + X.nm x y w) * (1 + X.nm x' y' w') = 1 + X.nm (x + x' + y * w') (y + y') (w + w') := by
  have hNN : X.nm x y w * X.nm x' y' w' = X.Qa * (y * w') * X.Pb := by
    simp only [UCoords.nm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc X.Pb, ← Matrix.mul_assoc X.Pz, X.hba, X.hbz, X.hza, X.hzz,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hNN]
  simp only [UCoords.nm, Matrix.mul_add, Matrix.add_mul]
  abel

theorem UCoords.blk_nm_blk {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (x : Matrix (Fin m) (Fin m) K) (y : Matrix (Fin m) (Fin r) K) (w : Matrix (Fin r) (Fin m) K) :
    X.blk (α • 1) (β • 1) (γ • 1) * (1 + X.nm x y w) * X.blk (α⁻¹ • 1) (β⁻¹ • 1) (γ⁻¹ • 1) =
      1 + X.nm ((α * β⁻¹) • x) ((α * γ⁻¹) • y) ((γ * β⁻¹) • w) := by
  have h1 : X.blk (α • 1) (β • 1) (γ • 1) * X.blk (α⁻¹ • 1) (β⁻¹ • 1) (γ⁻¹ • 1) = 1 := by
    rw [X.blk_mul]
    simp only [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hα, mul_inv_cancel₀ hβ,
      mul_inv_cancel₀ hγ, one_smul, X.blk_one]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1]
  congr 1
  simp only [UCoords.nm, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, X.blk_Qa, X.blk_Qz]
  simp only [Matrix.mul_assoc, X.Pb_blk, X.Pz_blk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  congr 1
  · congr 1 <;> congr 1 <;> ring
  · congr 1; ring

theorem UCoords.nm_unitary [CharP K 2] {x : Matrix (Fin m) (Fin m) K}
    {y : Matrix (Fin m) (Fin r) K} {w : Matrix (Fin r) (Fin m) K} (hy : y = ct σ w)
    (hx : x + ct σ x + ct σ w * w = 0) (hσ2 : ∀ a, σ (σ a) = a) :
    ct σ (1 + X.nm x y w) * H * (1 + X.nm x y w) = H := by
  have hHN : H * X.nm x y w =
      ct σ X.Pb * x * X.Pb + ct σ X.Pb * y * X.Pz + ct σ X.Pz * w * X.Pb := by
    simp only [UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.H_Qa, X.H_Qz]
  have hNH : ct σ (X.nm x y w) * H =
      ct σ X.Pb * ct σ x * X.Pb + ct σ X.Pz * ct σ y * X.Pb + ct σ X.Pb * ct σ w * X.Pz := by
    simp only [UCoords.nm, ct_add, ct_mul, Matrix.add_mul, Matrix.mul_assoc, X.ctQa_H, X.ctQz_H]
  have hPbN : X.Pb * X.nm x y w = 0 := by
    simp only [UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hba, X.hbz, Matrix.zero_mul,
      add_zero]
  have hPzN : X.Pz * X.nm x y w = w * X.Pb := by
    simp only [UCoords.nm, Matrix.mul_add, ← Matrix.mul_assoc, X.hza, X.hzz, Matrix.zero_mul,
      Matrix.one_mul, zero_add]
  have hNHN : ct σ (X.nm x y w) * H * X.nm x y w = ct σ X.Pb * (ct σ w * w) * X.Pb := by
    rw [hNH]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hPbN, hPzN, Matrix.mul_zero, zero_add, add_zero]
  have hcty : ct σ y = w := by rw [hy, ct_ct σ hσ2]
  have h2 : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) K), M + M = 0 := fun M => by
    ext i j; simp [CharTwo.add_self_eq_zero]
  calc ct σ (1 + X.nm x y w) * H * (1 + X.nm x y w)
      = H + H * X.nm x y w + ct σ (X.nm x y w) * H + ct σ (X.nm x y w) * H * X.nm x y w := by
        simp only [ct_add, ct_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
    _ = H + (ct σ X.Pb * (x + ct σ x + ct σ w * w) * X.Pb + ct σ X.Pb * (y + ct σ w) * X.Pz +
          ct σ X.Pz * (w + ct σ y) * X.Pb) := by
        rw [hNHN, hHN, hNH]
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
    _ = H := by rw [hx, ← hy, hcty, h2, h2]; simp

end Alg

section Mon

variable {K : Type} [Field K] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- `S = {g : g ⊗ g ∈ Span_K{u ⊗ u : u ∈ U(σ, H)}}`, a monoid. -/
def uMon : Submonoid (Matrix (Fin n) (Fin n) K) where
  carrier := {g | biMap g g ∈ envAlg (sqRep (uG σ H))}
  one_mem' := by
    show biMap (1 : Matrix (Fin n) (Fin n) K) 1 ∈ envAlg (sqRep (uG σ H))
    rw [show (biMap (1 : Matrix (Fin n) (Fin n) K) 1) = 1 from LinearMap.ext fun Y => by simp]
    exact one_mem_envAlg _
  mul_mem' {g h} hg hh := by
    show biMap (g * h) (g * h) ∈ envAlg (sqRep (uG σ H))
    rw [← biMap_mul]
    exact envAlg_mul_mem _ hg hh

variable {σ H}

theorem mem_uMon_of_unitary (hdet : IsUnit H.det) {g : Matrix (Fin n) (Fin n) K}
    (hg : ct σ g * H * g = H) : g ∈ uMon σ H :=
  Submodule.subset_span ⟨mkU hdet g hg, LinearMap.ext fun _ => rfl⟩

end Mon

section Base

variable {K : Type} [Field K] [CharP K 2] {n m r : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
  (X : UCoords σ H m r)

omit [CharP K 2] in
theorem ct_single {a b : Type*} [DecidableEq a] [DecidableEq b] (i : a) (j : b) (c : K) :
    ct σ (Matrix.single i j c) = Matrix.single j i (σ c) := by
  ext x y
  simp only [ct_apply, Matrix.single_apply]
  by_cases h1 : i = y <;> by_cases h2 : j = x <;> simp [h1, h2]

theorem mat_add_self' {a b : ℕ} (M : Matrix (Fin a) (Fin b) K) : M + M = 0 := by
  ext i j; simp [CharTwo.add_self_eq_zero]

omit [CharP K 2] in
theorem UCoords.swap_blk (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) :
    X.swap.blk a b z = X.blk b a z := by
  simp only [UCoords.blk, UCoords.swap]; abel

/-- **All upper block unipotents lie in `S`** (`family:su-square`): `1 + Q_a B P_b ∈ S` for every
`B ∈ Mat(m, K)`, given the Levi torus in the enveloping algebra. -/
theorem UCoords.up_mem (hdet : IsUnit H.det) (hσ2 : ∀ a, σ (σ a) = a) {θ : K} (hθ : θ + σ θ = 1)
    (hT : ∀ α β γ : K, biMap (X.blk (α • 1) (β • 1) (γ • 1)) (X.blk (α • 1) (β • 1) (γ • 1)) ∈
      envAlg (sqRep (uG σ H)))
    (B : Matrix (Fin m) (Fin m) K) : 1 + X.nm B 0 0 ∈ uMon σ H := by
  have hD : ∀ α β γ : K, X.blk (α • 1) (β • 1) (γ • 1) ∈ uMon σ H := hT
  have hHerm : ∀ B : Matrix (Fin m) (Fin m) K, ct σ B = B → 1 + X.nm B 0 0 ∈ uMon σ H := by
    intro B hB
    refine mem_uMon_of_unitary hdet (X.nm_unitary (by simp) ?_ hσ2)
    rw [hB, mat_add_self', ct_zero, Matrix.zero_mul, add_zero]
  have hscale : ∀ (t : K) (B : Matrix (Fin m) (Fin m) K), 1 + X.nm B 0 0 ∈ uMon σ H →
      1 + X.nm (t • B) 0 0 ∈ uMon σ H := by
    intro t B hB
    by_cases ht : t = 0
    · subst ht
      rw [show X.nm ((0 : K) • B) 0 0 = 0 by simp [UCoords.nm]]
      simp
    · have := (uMon σ H).mul_mem ((uMon σ H).mul_mem (hD t 1 1) hB) (hD t⁻¹ 1⁻¹ 1⁻¹)
      rwa [X.blk_nm_blk ht one_ne_zero one_ne_zero, inv_one, mul_one, smul_zero, smul_zero]
        at this
  have hadd : ∀ B B' : Matrix (Fin m) (Fin m) K, 1 + X.nm B 0 0 ∈ uMon σ H →
      1 + X.nm B' 0 0 ∈ uMon σ H → 1 + X.nm (B + B') 0 0 ∈ uMon σ H := by
    intro B B' hB hB'
    have := (uMon σ H).mul_mem hB hB'
    rwa [X.one_nm_mul, Matrix.zero_mul, add_zero, add_zero, add_zero] at this
  -- `B = B₁ + θ B₂` with `B₁ = σ(θ) B + θ B^{\bar *}`, `B₂ = B + B^{\bar *}` Hermitian
  have hB1 : ct σ (σ θ • B + θ • ct σ B) = σ θ • B + θ • ct σ B := by
    rw [ct_add, ct_smul, ct_smul, ct_ct σ hσ2, hσ2, add_comm]
  have hB2 : ct σ (B + ct σ B) = B + ct σ B := by
    rw [ct_add, ct_ct σ hσ2, add_comm]
  have hdec : B = (σ θ • B + θ • ct σ B) + θ • (B + ct σ B) := by
    rw [smul_add, add_add_add_comm, ← add_smul, add_comm (σ θ), hθ, one_smul, mat_add_self',
      add_zero]
  rw [hdec]
  exact hadd _ _ (hHerm _ hB1) (hscale θ _ (hHerm _ hB2))

/-- **The odd-dimensional root elements** (`family:su-square`): `1 + Q_z (c e_{s k}) P_b ∈ S` and
`1 + Q_a (c e_{k s}) P_z ∈ S` for all `c`, from the root element
`1 + nm (θ e_{kk}) e_{ks} e_{sk}` of `U(σ, H)` and its conjugates under the Levi torus. -/
theorem UCoords.z_mem (hdet : IsUnit H.det) (hσ2 : ∀ a, σ (σ a) = a) {θ : K} (hθ : θ + σ θ = 1)
    {a₀ : K} (ha₀ : a₀ ≠ 0) (ha₁ : a₀ ≠ 1)
    (hT : ∀ α β γ : K, biMap (X.blk (α • 1) (β • 1) (γ • 1)) (X.blk (α • 1) (β • 1) (γ • 1)) ∈
      envAlg (sqRep (uG σ H)))
    (k : Fin m) (s : Fin r) (c : K) :
    1 + X.nm 0 0 (c • Matrix.single s k 1) ∈ uMon σ H ∧
      1 + X.nm 0 (c • Matrix.single k s 1) 0 ∈ uMon σ H := by
  have hD : ∀ α β γ : K, X.blk (α • 1) (β • 1) (γ • 1) ∈ uMon σ H := hT
  have hup := X.up_mem hdet hσ2 hθ hT
  set Eks : Matrix (Fin m) (Fin r) K := Matrix.single k s 1
  set Esk : Matrix (Fin r) (Fin m) K := Matrix.single s k 1
  set Ekk : Matrix (Fin m) (Fin m) K := Matrix.single k k 1
  have hEE : Eks * Esk = Ekk := by simp [Eks, Esk, Ekk]
  -- the root element of `U`
  have ha : 1 + X.nm (θ • Ekk) Eks Esk ∈ uMon σ H := by
    refine mem_uMon_of_unitary hdet (X.nm_unitary ?_ ?_ hσ2)
    · simp [Eks, Esk, ct_single]
    · rw [ct_smul, show ct σ Ekk = Ekk by simp [Ekk, ct_single],
        show ct σ Esk = Eks by simp [Eks, Esk, ct_single], hEE, ← add_smul, hθ, one_smul,
        mat_add_self']
  -- `Y(p, q) = 1 + nm 0 (p e_{ks}) (q e_{sk}) ∈ S` for `p, q ≠ 0`
  have hY : ∀ p q : K, p ≠ 0 → q ≠ 0 → 1 + X.nm 0 (p • Eks) (q • Esk) ∈ uMon σ H := by
    intro p q hp hq
    have h1 := (uMon σ H).mul_mem ((uMon σ H).mul_mem (hD (p * q) 1 q) ha)
      (hD (p * q)⁻¹ 1⁻¹ q⁻¹)
    rw [X.blk_nm_blk (mul_ne_zero hp hq) one_ne_zero hq] at h1
    have h2 := (uMon σ H).mul_mem (hup ((p * q * 1⁻¹) • θ • Ekk)) h1
    have e : (1 + X.nm ((p * q * 1⁻¹) • θ • Ekk) 0 0) *
        (1 + X.nm ((p * q * 1⁻¹) • θ • Ekk) ((p * q * q⁻¹) • Eks) ((q * 1⁻¹) • Esk)) =
        1 + X.nm 0 (p • Eks) (q • Esk) := by
      rw [X.one_nm_mul]
      congr 2
      · rw [mat_add_self', Matrix.zero_mul, add_zero]
      · rw [zero_add, mul_assoc, mul_inv_cancel₀ hq, mul_one]
      · rw [zero_add, inv_one, mul_one]
    rwa [e] at h2
  have ha1 : a₀ + 1 ≠ 0 := fun h => ha₁ (by linear_combination h - CharTwo.two_eq_zero (R := K))
  refine ⟨?_, ?_⟩
  · by_cases hc : c = 0
    · subst hc; simp [UCoords.nm]
    · have hq : c * a₀ ≠ 0 := mul_ne_zero hc ha₀
      have hq' : c * (a₀ + 1) ≠ 0 := mul_ne_zero hc ha1
      have h1 := (uMon σ H).mul_mem (hY 1 _ one_ne_zero hq) (hY 1 _ one_ne_zero hq')
      have h2 := (uMon σ H).mul_mem (hup ((c * (a₀ + 1)) • Ekk)) h1
      have e : (1 + X.nm ((c * (a₀ + 1)) • Ekk) 0 0) * ((1 + X.nm 0 ((1 : K) • Eks)
          ((c * a₀) • Esk)) * (1 + X.nm 0 ((1 : K) • Eks) ((c * (a₀ + 1)) • Esk))) =
          1 + X.nm 0 0 (c • Esk) := by
        rw [X.one_nm_mul, X.one_nm_mul]
        congr 2
        · rw [one_smul, Matrix.mul_smul, hEE, zero_add, zero_add, Matrix.zero_mul, add_zero,
            mat_add_self']
        · rw [mat_add_self', zero_add]
        · rw [zero_add, ← add_smul]
          congr 1
          linear_combination (c * a₀) * CharTwo.two_eq_zero (R := K)
      rwa [e] at h2
  · by_cases hc : c = 0
    · subst hc; simp [UCoords.nm]
    · have hq : c * a₀ ≠ 0 := mul_ne_zero hc ha₀
      have hq' : c * (a₀ + 1) ≠ 0 := mul_ne_zero hc ha1
      have h1 := (uMon σ H).mul_mem (hY _ 1 hq one_ne_zero) (hY _ 1 hq' one_ne_zero)
      have h2 := (uMon σ H).mul_mem (hup ((c * a₀) • Ekk)) h1
      have e : (1 + X.nm ((c * a₀) • Ekk) 0 0) * ((1 + X.nm 0 ((c * a₀) • Eks)
          ((1 : K) • Esk)) * (1 + X.nm 0 ((c * (a₀ + 1)) • Eks) ((1 : K) • Esk))) =
          1 + X.nm 0 (c • Eks) 0 := by
        rw [X.one_nm_mul, X.one_nm_mul]
        congr 2
        · rw [one_smul, Matrix.smul_mul, hEE, zero_add, zero_add, Matrix.zero_mul, add_zero,
            mat_add_self']
        · rw [zero_add, ← add_smul]
          congr 1
          linear_combination (c * a₀) * CharTwo.two_eq_zero (R := K)
        · rw [mat_add_self', zero_add]
      rwa [e] at h2

end Base

end GroupIso.W4SqR
