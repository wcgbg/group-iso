import GroupIso.Classical.OddWhole.ExtBase
import Mathlib.FieldTheory.Finite.Trace

/-!
# Restriction of scalars: semilinear parts and averaging

Helpers for the restriction-of-scalars step of `family:odd-whole-hom`
(`GroupIso.Classical.odd_whole_hom_restrictScalars`, `family:odd-whole-hom`: the modules are "viewed
over `F_p` by restriction of scalars"). The paper splits `Hom_L(X|_L, Y|_L)` along
`K ⊗_L K ≅ ∏_τ K`. We make the splitting explicit for `|K| = p^e`:

* **Semilinear parts.** Every additive map `B : K^n → K^m` is the sum
  `B(v) = Σ_{s<e} N_s v^{[s]}` of its `p^s`-semilinear parts (`recon_semiMat`), with
  `N_s v^{[s]} = -Σ_{μ ∈ K^×} μ^{-p^s} B(μ v)` (`semiPart`, `semiPart_eq`). The proof uses only the
  power sums `Σ_{μ ∈ K^×} μ^i` (`FiniteField.sum_pow_units`) and that the absolute trace
  `Σ_{s<e} y^{p^s}` lies in the prime field (`FiniteField.algebraMap_trace_eq_sum_pow`), so that
  `B` commutes with it. The parts are equivariant: for `B' = M ∘ B ∘ N`,
  `N'_s = M N_s N^{[s]}` (`semiMat_actHom`), and conversely (`recon_act`).
* **Averaging.** For field embeddings `e_X, e_V : L → K` of a finite field `L` of characteristic
  `p`, `avg B (v) = -Σ_{l ∈ L^×} e_V(l)^{-1} B(e_X(l) v)` is `L`-semilinear (`avg_smul`), fixes the
  `L`-semilinear maps (`avg_eq_self`, since `|L^×| = -1` in `K`), and commutes with `K`-linear maps
  on both sides (`avg_actHom`).

All proved.
-/

namespace GroupIso.Classical.P6Ext

open Matrix GroupIso.Classical

/-! ## The degree and the absolute trace -/

section Trace

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p]

/-- The degree `e = [K : F_p]`. -/
noncomputable def fdeg : ℕ :=
  letI := ZMod.algebra K p
  Module.finrank (ZMod p) K

theorem card_eq_pow_fdeg : Fintype.card K = p ^ fdeg p K := by
  let _ := ZMod.algebra K p
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card]
  rfl

theorem fdeg_pos : 0 < fdeg p K := by
  have h := card_eq_pow_fdeg p K
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, pow_zero] at h
  have := Fintype.one_lt_card (α := K)
  omega

variable {K} [DecidableEq K]

omit [DecidableEq K] in
/-- The absolute trace `Σ_{s<e} y^{p^s}` lies in the prime field. -/
theorem sum_frob_natCast (y : K) :
    ∃ k : ℕ, ∑ s : Fin (fdeg p K), y ^ (p ^ (s : ℕ)) = (k : K) := by
  let _ := ZMod.algebra K p
  have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) K y
  rw [Nat.card_zmod] at h
  refine ⟨(Algebra.trace (ZMod p) K y).val, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun s => y ^ p ^ s), fdeg, ← h, ZMod.natCast_val]
  rfl

/-- `Σ_{μ ∈ K^×} (Σ_{s<e} μ^{-p^s}) μ = -1`: the term `s` is the power sum of `μ^{q - p^s}`, which
is `-1` for `s = 0` and `0` for `0 < s < e`, since then `0 < q - p^s < q - 1`. -/
theorem sum_units_frob_mul :
    ∑ μ : Kˣ, (∑ s : Fin (fdeg p K), ((μ⁻¹ : Kˣ) : K) ^ (p ^ (s : ℕ))) * (μ : K) = -1 := by
  classical
  have hp : p.Prime := Fact.out
  have hqe := card_eq_pow_fdeg p K
  have he := fdeg_pos p K
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ s : Fin (fdeg p K),
      ∑ μ : Kˣ, ((μ⁻¹ : Kˣ) : K) ^ (p ^ (s : ℕ)) * (μ : K) = if (s : ℕ) = 0 then -1 else 0 := by
    intro s
    have hlt : p ^ (s : ℕ) < Fintype.card K := by
      rw [hqe]; exact Nat.pow_lt_pow_right hp.one_lt s.2
    have hterm : ∀ μ : Kˣ, ((μ⁻¹ : Kˣ) : K) ^ (p ^ (s : ℕ)) * (μ : K) =
        ((μ : K)) ^ (Fintype.card K - p ^ (s : ℕ)) := by
      intro μ
      have hμ : (μ : K) ≠ 0 := μ.ne_zero
      have h1 : (μ : K) ^ (Fintype.card K - p ^ (s : ℕ)) * (μ : K) ^ (p ^ (s : ℕ)) = μ := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le, FiniteField.pow_card]
      rw [Units.val_inv_eq_inv_val]
      calc ((μ : K)⁻¹) ^ (p ^ (s : ℕ)) * (μ : K)
          = ((μ : K)⁻¹) ^ (p ^ (s : ℕ)) * ((μ : K) ^ (Fintype.card K - p ^ (s : ℕ)) *
              (μ : K) ^ (p ^ (s : ℕ))) := by rw [h1]
        _ = (μ : K) ^ (Fintype.card K - p ^ (s : ℕ)) * (((μ : K)⁻¹) ^ (p ^ (s : ℕ)) *
              (μ : K) ^ (p ^ (s : ℕ))) := by ring
        _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hμ, one_pow, mul_one]
    simp_rw [hterm]
    have hsum := FiniteField.sum_pow_units K (Fintype.card K - p ^ (s : ℕ))
    rw [hsum]
    by_cases hs : (s : ℕ) = 0
    · simp [hs]
    · simp only [hs, ↓reduceIte, ite_eq_right_iff]
      intro hdvd
      have h2 : p ≤ p ^ (s : ℕ) := Nat.le_self_pow hs p
      have h3 := hp.two_le
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  simp_rw [key]
  rw [Finset.sum_eq_single (⟨0, he⟩ : Fin (fdeg p K))]
  · simp
  · intro s _ hs
    have : (s : ℕ) ≠ 0 := fun h0 => hs (Fin.ext h0)
    simp [this]
  · simp

end Trace

/-! ## Semilinear parts of additive maps -/

section Semilinear

variable {K : Type} [Field K] {n m : ℕ}

/-- The coordinatewise Frobenius twist `v ↦ v^{[s]}`. -/
def frobV (p s : ℕ) (v : Fin n → K) : Fin n → K := fun j => v j ^ (p ^ s)

theorem frobV_eq {p : ℕ} [Fact p.Prime] [CharP K p] (s : ℕ) (v : Fin n → K) :
    frobV p s v = fun j => iterateFrobenius K p s (v j) :=
  rfl

theorem frobV_mulVec {p : ℕ} [Fact p.Prime] [CharP K p] (s : ℕ) (N : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) : frobV p s (N *ᵥ v) = N.map (iterateFrobenius K p s) *ᵥ frobV p s v := by
  funext i
  simp only [frobV_eq]
  exact RingHom.map_mulVec _ _ _ _

theorem frobV_single {p : ℕ} [Fact p.Prime] (s : ℕ) (j : Fin n) :
    frobV p s (Pi.single j (1 : K)) = Pi.single j 1 := by
  have hp : p.Prime := Fact.out
  funext k
  by_cases hk : k = j
  · subst hk; simp [frobV]
  · simp [frobV, hk, hp.ne_zero]

theorem frobV_add {p : ℕ} [Fact p.Prime] [CharP K p] (s : ℕ) (v w : Fin n → K) :
    frobV p s (v + w) = frobV p s v + frobV p s w := by
  simp only [frobV_eq]
  funext j
  simp

theorem frobV_zero {p : ℕ} [Fact p.Prime] (s : ℕ) : frobV p s (0 : Fin n → K) = 0 := by
  have hp : p.Prime := Fact.out
  funext j
  simp [frobV, hp.ne_zero]

variable [Fintype K] [DecidableEq K]

/-- The `p^s`-semilinear part of an additive map `B : K^n → K^m`:
`v ↦ -Σ_{μ ∈ K^×} μ^{-p^s} B(μ v)`. -/
noncomputable def semiPart (p s : ℕ) (B : (Fin n → K) →+ (Fin m → K)) (v : Fin n → K) :
    Fin m → K :=
  -∑ μ : Kˣ, ((μ⁻¹ : Kˣ) : K) ^ (p ^ s) • B ((μ : K) • v)

theorem semiPart_add (p s : ℕ) (B : (Fin n → K) →+ (Fin m → K)) (v w : Fin n → K) :
    semiPart p s B (v + w) = semiPart p s B v + semiPart p s B w := by
  simp only [semiPart, smul_add, map_add, Finset.sum_add_distrib, neg_add]

/-- The semilinear part is `p^s`-semilinear. -/
theorem semiPart_smul {p : ℕ} [Fact p.Prime] (s : ℕ) (B : (Fin n → K) →+ (Fin m → K)) (c : K)
    (v : Fin n → K) : semiPart p s B (c • v) = c ^ (p ^ s) • semiPart p s B v := by
  have hp : p.Prime := Fact.out
  by_cases hc : c = 0
  · subst hc
    simp [semiPart, hp.ne_zero]
  · let u : Kˣ := Units.mk0 c hc
    have hu : (u : K) = c := rfl
    let G : Kˣ → Fin m → K := fun ν => (((ν * u⁻¹)⁻¹ : Kˣ) : K) ^ (p ^ s) • B ((ν : K) • v)
    have hF : ∀ μ : Kˣ, ((μ⁻¹ : Kˣ) : K) ^ (p ^ s) • B ((μ : K) • c • v) = G (μ * u) := by
      intro μ
      simp only [G, mul_inv_cancel_right, Units.val_mul, hu, smul_smul]
    simp only [semiPart]
    simp_rw [hF]
    rw [show (∑ x : Kˣ, G (x * u)) = ∑ x, G x from Equiv.sum_comp (Equiv.mulRight u) G]
    simp only [G, _root_.mul_inv_rev, inv_inv, Units.val_mul, hu, mul_pow, mul_smul,
      ← Finset.smul_sum, smul_neg]

/-- The matrix of the semilinear part: `N_s = (semiPart_s B (e_j))_j`. -/
noncomputable def semiMat (p s : ℕ) (B : (Fin n → K) →+ (Fin m → K)) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => semiPart p s B (Pi.single j 1) i

/-- `semiPart_s B (v) = N_s v^{[s]}`. -/
theorem semiPart_eq {p : ℕ} [Fact p.Prime] (s : ℕ) (B : (Fin n → K) →+ (Fin m → K))
    (v : Fin n → K) : semiPart p s B v = semiMat p s B *ᵥ frobV p s v := by
  let S : (Fin n → K) →+ (Fin m → K) :=
    { toFun := semiPart p s B
      map_zero' := by simp [semiPart]
      map_add' := semiPart_add p s B }
  have hv : v = ∑ j, v j • (Pi.single j (1 : K) : Fin n → K) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : semiPart p s B v = ∑ j, v j ^ (p ^ s) • semiPart p s B (Pi.single j 1) := by
    change S v = _
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => semiPart_smul s B _ _
  rw [h1]
  funext i
  simp [semiMat, frobV, mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- `Σ_{s<e} N_s v^{[s]}`. -/
noncomputable def recon (p : ℕ) [Fact p.Prime] [CharP K p]
    (N : Fin (fdeg p K) → Matrix (Fin m) (Fin n) K) (v : Fin n → K) : Fin m → K :=
  ∑ s, N s *ᵥ frobV p s v

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] [DecidableEq K] in
theorem recon_add (N : Fin (fdeg p K) → Matrix (Fin m) (Fin n) K) (v w : Fin n → K) :
    recon p N (v + w) = recon p N v + recon p N w := by
  simp only [recon, frobV_add, mulVec_add, Finset.sum_add_distrib]

omit [Fintype K] [DecidableEq K] in
theorem recon_zero (N : Fin (fdeg p K) → Matrix (Fin m) (Fin n) K) : recon p N 0 = 0 := by
  simp [recon, frobV_zero]

omit [Fintype K] [DecidableEq K] in
theorem recon_add_left (N N' : Fin (fdeg p K) → Matrix (Fin m) (Fin n) K) (v : Fin n → K) :
    recon p (N + N') v = recon p N v + recon p N' v := by
  simp [recon, add_mulVec, Finset.sum_add_distrib]

omit [Fintype K] [DecidableEq K] in
theorem recon_zero_left (v : Fin n → K) :
    recon p (0 : Fin (fdeg p K) → Matrix (Fin m) (Fin n) K) v = 0 := by
  simp [recon]

/-- **Every additive map is the sum of its semilinear parts**: `B(v) = Σ_{s<e} N_s v^{[s]}`.
Summing the parts gives `-Σ_μ t(μ^{-1}) B(μ v)` with `t` the absolute trace, which lies in the
prime field, so `B` commutes with it, and `-Σ_μ t(μ^{-1}) μ = 1` (`sum_units_frob_mul`). -/
theorem recon_semiMat (B : (Fin n → K) →+ (Fin m → K)) (v : Fin n → K) :
    recon p (fun s => semiMat p s B) v = B v := by
  choose k hk using fun μ : Kˣ => sum_frob_natCast p ((μ⁻¹ : Kˣ) : K)
  have h1 : recon p (fun s => semiMat p s B) v =
      -∑ μ : Kˣ, (∑ s : Fin (fdeg p K), ((μ⁻¹ : Kˣ) : K) ^ (p ^ (s : ℕ))) • B ((μ : K) • v) := by
    simp only [recon, ← semiPart_eq, semiPart, Finset.sum_neg_distrib, Finset.sum_smul]
    rw [Finset.sum_comm]
  have h2 : ∀ μ : Kˣ,
      (∑ s : Fin (fdeg p K), ((μ⁻¹ : Kˣ) : K) ^ (p ^ (s : ℕ))) • B ((μ : K) • v) =
        B (((k μ : K) * μ) • v) := by
    intro μ
    rw [hk μ, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have h3 := sum_units_frob_mul p (K := K)
  simp_rw [hk] at h3
  rw [h1]
  simp_rw [h2]
  rw [← map_sum, ← map_neg, ← Finset.sum_smul, ← neg_smul, h3, neg_neg, one_smul]

/-! ### Equivariance -/

omit [Fintype K] [DecidableEq K] [Fact p.Prime] [CharP K p] in
/-- `v ↦ M B(N v)`. -/
def actHom (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (B : (Fin n → K) →+ (Fin m → K)) : (Fin n → K) →+ (Fin m → K) where
  toFun v := M *ᵥ B (N *ᵥ v)
  map_zero' := by simp
  map_add' v w := by simp [mulVec_add]

omit [Fintype K] [DecidableEq K] [Fact p.Prime] [CharP K p] in
@[simp] theorem actHom_apply (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (B : (Fin n → K) →+ (Fin m → K)) (v : Fin n → K) : actHom M N B v = M *ᵥ B (N *ᵥ v) := rfl

omit [Fact p.Prime] [CharP K p] in
theorem semiPart_actHom (s : ℕ) (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (B : (Fin n → K) →+ (Fin m → K)) (v : Fin n → K) :
    semiPart p s (actHom M N B) v = M *ᵥ semiPart p s B (N *ᵥ v) := by
  simp only [semiPart, actHom_apply, mulVec_smul, mulVec_neg, mulVec_sum]

/-- **The semilinear parts are equivariant**: the parts of `v ↦ M B(N v)` are `M N_s N^{[s]}`. -/
theorem semiMat_actHom (s : ℕ) (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (B : (Fin n → K) →+ (Fin m → K)) :
    semiMat p s (actHom M N B) = M * semiMat p s B * N.map (iterateFrobenius K p s) := by
  refine ext_of_mulVec_single fun j => ?_
  rw [← frobV_single (p := p) s j, ← semiPart_eq, semiPart_actHom, semiPart_eq, frobV_mulVec,
    mulVec_mulVec, mulVec_mulVec]

omit [Fintype K] [DecidableEq K] in
/-- **The sum of semilinear parts is equivariant.** -/
theorem recon_act (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (N' : Fin (fdeg p K) → Matrix (Fin m) (Fin n) K) (v : Fin n → K) :
    recon p (fun s => M * N' s * N.map (iterateFrobenius K p s)) v =
      M *ᵥ recon p N' (N *ᵥ v) := by
  simp only [recon, mulVec_sum, ← mulVec_mulVec, frobV_mulVec]

end Semilinear

/-! ## Averaging over `L^×` -/

section Average

variable {K L : Type} [Field K] [Field L] [Fintype L] [DecidableEq L] {n m : ℕ}

/-- `avg B (v) = -Σ_{l ∈ L^×} e_V(l)^{-1} B(e_X(l) v)`: the projection onto the maps that are
semilinear for `e_X` and `e_V`. -/
noncomputable def avg (eX eV : L →+* K) (B : (Fin n → K) →+ (Fin m → K)) :
    (Fin n → K) →+ (Fin m → K) where
  toFun v := -∑ l : Lˣ, eV ((l⁻¹ : Lˣ) : L) • B (eX (l : L) • v)
  map_zero' := by simp
  map_add' v w := by simp only [smul_add, map_add, Finset.sum_add_distrib, neg_add]

theorem avg_apply (eX eV : L →+* K) (B : (Fin n → K) →+ (Fin m → K)) (v : Fin n → K) :
    avg eX eV B v = -∑ l : Lˣ, eV ((l⁻¹ : Lˣ) : L) • B (eX (l : L) • v) := rfl

theorem avg_add (eX eV : L →+* K) (B B' : (Fin n → K) →+ (Fin m → K)) :
    avg eX eV (B + B') = avg eX eV B + avg eX eV B' := by
  refine AddMonoidHom.ext fun v => ?_
  simp only [avg_apply, AddMonoidHom.add_apply, smul_add, Finset.sum_add_distrib, neg_add]

theorem avg_zero (eX eV : L →+* K) : avg eX eV (0 : (Fin n → K) →+ (Fin m → K)) = 0 := by
  refine AddMonoidHom.ext fun v => ?_
  simp [avg_apply]

/-- `avg B` is semilinear: `avg B (e_X(c) v) = e_V(c) avg B (v)`. -/
theorem avg_smul (eX eV : L →+* K) (B : (Fin n → K) →+ (Fin m → K)) (c : L) (v : Fin n → K) :
    avg eX eV B (eX c • v) = eV c • avg eX eV B v := by
  by_cases hc : c = 0
  · subst hc
    simp [avg_apply]
  · let u : Lˣ := Units.mk0 c hc
    have hu : (u : L) = c := rfl
    let G : Lˣ → Fin m → K := fun ν => eV (((ν * u⁻¹)⁻¹ : Lˣ) : L) • B (eX (ν : L) • v)
    have hF : ∀ l : Lˣ, eV ((l⁻¹ : Lˣ) : L) • B (eX (l : L) • eX c • v) = G (l * u) := by
      intro l
      simp only [G, mul_inv_cancel_right, Units.val_mul, hu, smul_smul, map_mul]
    simp only [avg_apply]
    simp_rw [hF]
    rw [show (∑ x : Lˣ, G (x * u)) = ∑ x, G x from Equiv.sum_comp (Equiv.mulRight u) G]
    simp only [G, _root_.mul_inv_rev, inv_inv, Units.val_mul, hu, map_mul, mul_smul,
      ← Finset.smul_sum, smul_neg]

/-- `avg` fixes the semilinear maps: there `avg B = -|L^×| B = B`, since `|L| = 0` in `K`. -/
theorem avg_eq_self {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p] (eX eV : L →+* K)
    (B : (Fin n → K) →+ (Fin m → K)) (hB : ∀ (c : L) v, B (eX c • v) = eV c • B v) :
    avg eX eV B = B := by
  have hp : p.Prime := Fact.out
  refine AddMonoidHom.ext fun v => ?_
  have hL : ((Fintype.card L : ℕ) : K) = 0 := by
    obtain ⟨k, -, hk⟩ := FiniteField.card L p
    rw [hk, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (PNat.ne_zero k)]
  have hterm : ∀ l : Lˣ, eV ((l⁻¹ : Lˣ) : L) • B (eX (l : L) • v) = B v := by
    intro l
    rw [hB, smul_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
      one_smul]
  rw [avg_apply]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, ← Nat.cast_smul_eq_nsmul K,
    Nat.cast_sub Fintype.card_pos, hL, Nat.cast_one, zero_sub, neg_one_smul, neg_neg]

/-- `avg` commutes with `K`-linear maps on both sides. -/
theorem avg_actHom (eX eV : L →+* K) (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin n) (Fin n) K)
    (B : (Fin n → K) →+ (Fin m → K)) :
    avg eX eV (actHom M N B) = actHom M N (avg eX eV B) := by
  refine AddMonoidHom.ext fun v => ?_
  simp only [avg_apply, actHom_apply, mulVec_smul, mulVec_neg, mulVec_sum]

end Average

/-! ## Frobenius twists of basic modules, and perfect groups -/

section Twist

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem twistHom_twistHom (r s : ℕ) (g : GL (Fin n) K) :
    twistHom p n s (twistHom p n r g) = twistHom p n (r + s) g := by
  ext i j
  simp only [twistHom, Matrix.GeneralLinearGroup.map_apply, iterateFrobenius_def, ← pow_mul,
    ← pow_add]

theorem twistHom_dualHom (s : ℕ) (g : GL (Fin n) K) :
    twistHom p n s (dualHom n g) = dualHom n (twistHom p n s g) := by
  ext i j
  simp only [twistHom, dualHom, Matrix.GeneralLinearGroup.map_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, Units.val_mk, transpose_apply, ← map_inv]

/-- The contragredient of the `s`-th twist of `V^{[r]}_d` is `V^{[r+s]}_{¬d}`. -/
theorem dualHom_twistHom_twistDualHom (r s : ℕ) (d : Bool) (g : GL (Fin n) K) :
    dualHom n (twistHom p n s (twistDualHom p n r d g)) = twistDualHom p n (r + s) (!d) g := by
  cases d
  · simp [twistDualHom, twistHom_twistHom]
  · simp [twistDualHom, twistHom_dualHom, twistHom_twistHom,
      GroupIso.Classical.W3Cogen.dualHom_dualHom]

end Twist

/-- **A perfect group acting trivially has no first cohomology**: a cocycle is then a homomorphism
to the additive group, which vanishes on commutators (`family:odd-whole-hom`: "A further perfect factor
acting trivially contributes only the zero homomorphism"). -/
theorem h1Zero_of_trivial_perfect {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W]
    [Module k W] (ρ : Representation k G W) (hρ : ∀ g, ρ g = 1)
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) : H1Zero ρ := by
  rw [h1Zero_iff]
  intro c hc
  let f : G →* Multiplicative W :=
    { toFun := fun g => Multiplicative.ofAdd (c g)
      map_one' := by rw [hc.map_one]; rfl
      map_mul' := fun g h => by
        rw [hc g h, hρ, one_apply_eq_self]
        rfl }
  have h0 : ∀ g, c g = 0 := fun g => by
    have hG' : commutator G = ⊤ := by rw [commutator_def, hG]
    have hg : g ∈ f.ker := Group.Abelianization.commutator_le_ker f (hG' ▸ Subgroup.mem_top g)
    exact Multiplicative.ofAdd.injective hg
  exact ⟨0, fun g => by simp [h0 g]⟩

/-! ## Restriction of scalars of `Hom(X, Y)` -/

section Glue

theorem dualHom_twistHom_transpose {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {n : ℕ} (s : ℕ) (h : GL (Fin n) K) :
    ((dualHom n (twistHom p n s h) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
      ((h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p s) := by
  simp only [dualHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, transpose_transpose,
    ← map_inv]
  rfl

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
  {L : Type} [Field L] [Fintype L] [DecidableEq L] [CharP L p] {D : Type*} [Group D] {n a b : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem semiMat_add_left (s : ℕ) (B B' : (Fin n → K) →+ (Fin n → K)) :
    semiMat p s (B + B') = semiMat p s B + semiMat p s B' := by
  ext i j
  simp only [semiMat, semiPart, AddMonoidHom.add_apply, smul_add, Finset.sum_add_distrib,
    neg_add, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]

omit [Fact p.Prime] [CharP K p] in
theorem semiMat_zero_left (s : ℕ) : semiMat p s (0 : (Fin n → K) →+ (Fin n → K)) = 0 := by
  ext i j
  simp [semiMat, semiPart]

/-- **Restriction of scalars of `Hom(X, Y)`** (`family:odd-whole-hom`). Let `X`, `Y` be `K^n` with
actions `τ_X`, `τ_Y`, viewed over `L` along `e_X`, `e_Y : L → K` and written in `L`-coordinates
`ξ_X`, `ξ_Y` in which they act by `ρ_X`, `ρ_Y`. If `H^1` vanishes on every
`Hom_K(X^{[s]}, Y) = Mat(n, K)`, `A ↦ τ_Y A (τ_X^{[s]})^{-1}`, then it vanishes on
`Hom_L(X|_L, Y|_L) = Mat(a × b, L)`, `A ↦ ρ_Y A ρ_X^{-1}`: the latter is an equivariant retract of
`⊕_{s<e} Mat(n, K)`, by the semilinear parts (`semiMat`, `recon_semiMat`) of the additive map
`ξ_Y^{-1} A ξ_X` and the average over `L^×` (`avg`). -/
theorem h1Zero_restrictScalars_hom
    (τY τX : D →* GL (Fin n) K) (ρY : D →* GL (Fin a) L) (ρX : D →* GL (Fin b) L)
    (eY eX : L →+* K) (ξY : (Fin n → K) ≃+ (Fin a → L)) (ξX : (Fin n → K) ≃+ (Fin b → L))
    (hsY : ∀ (c : L) x, ξY (eY c • x) = c • ξY x) (hsX : ∀ (c : L) x, ξX (eX c • x) = c • ξX x)
    (heY : ∀ g x, ξY ((τY g : Matrix (Fin n) (Fin n) K) *ᵥ x) =
      (ρY g : Matrix (Fin a) (Fin a) L) *ᵥ ξY x)
    (heX : ∀ g x, ξX ((τX g : Matrix (Fin n) (Fin n) K) *ᵥ x) =
      (ρX g : Matrix (Fin b) (Fin b) L) *ᵥ ξX x)
    (h : ∀ s : ℕ, H1Zero (sideRep τY ((dualHom n).comp ((twistHom p n s).comp τX)))) :
    H1Zero (sideRep ρY ((dualHom b).comp ρX)) := by
  -- coordinates
  have hsY' : ∀ (c : L) y, ξY.symm (c • y) = eY c • ξY.symm y := fun c y => by
    apply ξY.injective
    rw [hsY, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hsX' : ∀ (c : L) y, ξX.symm (c • y) = eX c • ξX.symm y := fun c y => by
    apply ξX.injective
    rw [hsX, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have heY' : ∀ g y, ξY.symm ((ρY g : Matrix (Fin a) (Fin a) L) *ᵥ y) =
      (τY g : Matrix (Fin n) (Fin n) K) *ᵥ ξY.symm y := fun g y => by
    apply ξY.injective
    rw [heY, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have heX' : ∀ g y, ξX.symm ((ρX g : Matrix (Fin b) (Fin b) L) *ᵥ y) =
      (τX g : Matrix (Fin n) (Fin n) K) *ᵥ ξX.symm y := fun g y => by
    apply ξX.injective
    rw [heX, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hdX : ∀ g, (((dualHom b).comp ρX) g : Matrix (Fin b) (Fin b) L)ᵀ =
      (ρX g⁻¹ : Matrix (Fin b) (Fin b) L) := fun g => by
    simp [dualHom, map_inv]
  -- `A ↦ ξ_Y^{-1} A ξ_X`
  let i₁ : Matrix (Fin a) (Fin b) L → ((Fin n → K) →+ (Fin n → K)) := fun A =>
    { toFun := fun x => ξY.symm (A *ᵥ ξX x)
      map_zero' := by simp
      map_add' := fun x y => by simp [mulVec_add] }
  have hi₁ : ∀ A x, i₁ A x = ξY.symm (A *ᵥ ξX x) := fun _ _ => rfl
  have hi₁sl : ∀ A (c : L) x, i₁ A (eX c • x) = eY c • i₁ A x := fun A c x => by
    rw [hi₁, hi₁, hsX, mulVec_smul, hsY']
  have hi₁eq : ∀ g A, i₁ ((ρY g : Matrix (Fin a) (Fin a) L) * A *
      (((dualHom b).comp ρX) g : Matrix (Fin b) (Fin b) L)ᵀ) =
      actHom (τY g : Matrix (Fin n) (Fin n) K) (τX g⁻¹ : Matrix (Fin n) (Fin n) K) (i₁ A) := by
    intro g A
    refine AddMonoidHom.ext fun x => ?_
    rw [hi₁, actHom_apply, hi₁, hdX, ← mulVec_mulVec, ← mulVec_mulVec, heY', heX]
  -- the semilinear parts
  let ρV := twoSidedRep (s := fdeg p K) (L := fun _ => K) (a := fun _ => n) (b := fun _ => n)
    (fun _ => τY) (fun s => (dualHom n).comp ((twistHom p n s).comp τX))
  have hV : H1Zero ρV := h1Zero_twoSided_of_forall _ _ fun s => h s
  let ι : Matrix (Fin a) (Fin b) L →+ (Fin (fdeg p K) → Matrix (Fin n) (Fin n) K) :=
    { toFun := fun A s => semiMat p s (i₁ A)
      map_zero' := by
        funext s
        have : i₁ 0 = 0 := by refine AddMonoidHom.ext fun x => ?_; simp [hi₁]
        simp [this, semiMat_zero_left]
      map_add' := fun A A' => by
        funext s
        have : i₁ (A + A') = i₁ A + i₁ A' := by refine AddMonoidHom.ext fun x => ?_; simp [hi₁, add_mulVec]
        simp [this, semiMat_add_left] }
  -- the inverse: sum of parts, average, coordinates
  let rc : (Fin (fdeg p K) → Matrix (Fin n) (Fin n) K) → ((Fin n → K) →+ (Fin n → K)) := fun N =>
    { toFun := recon p N
      map_zero' := recon_zero N
      map_add' := recon_add N }
  have hrc : ∀ N v, rc N v = recon p N v := fun _ _ => rfl
  let r₁ : ((Fin n → K) →+ (Fin n → K)) → Matrix (Fin a) (Fin b) L := fun B =>
    Matrix.of fun k l => ξY (avg eX eY B (ξX.symm (Pi.single l 1))) k
  have hr₁ : ∀ B y, r₁ B *ᵥ y = ξY (avg eX eY B (ξX.symm y)) := by
    intro B y
    let f : (Fin b → L) →ₗ[L] (Fin a → L) :=
      { toFun := fun y => ξY (avg eX eY B (ξX.symm y))
        map_add' := fun y y' => by simp
        map_smul' := fun c y => by
          simp only [RingHom.id_apply]
          rw [hsX', avg_smul, hsY] }
    have : r₁ B = LinearMap.toMatrix' f := by
      ext k l
      rfl
    rw [this, LinearMap.toMatrix'_mulVec]
    rfl
  let r : (Fin (fdeg p K) → Matrix (Fin n) (Fin n) K) →+ Matrix (Fin a) (Fin b) L :=
    { toFun := fun N => r₁ (rc N)
      map_zero' := by
        have : rc 0 = 0 := by refine AddMonoidHom.ext fun v => ?_; simp [hrc, recon_zero_left]
        ext k l
        simp [r₁, this, avg_zero]
      map_add' := fun N N' => by
        have : rc (N + N') = rc N + rc N' := by refine AddMonoidHom.ext fun v => ?_; simp [hrc, recon_add_left]
        ext k l
        simp [r₁, this, avg_add] }
  refine h1Zero_of_retract _ ρV ι r (fun g A => ?_) (fun g N => ?_) (fun A => ?_) hV
  · -- `ι` is equivariant
    funext s
    change semiMat p s (i₁ (sideRep ρY ((dualHom b).comp ρX) g A)) = _
    rw [sideRep_apply, hi₁eq, semiMat_actHom, twoSidedRep_apply]
    simp only [MonoidHom.coe_comp, Function.comp_apply, dualHom_twistHom_transpose, map_inv]
    rfl
  · -- `r` is equivariant
    have hrcg : rc (ρV g N) = actHom (τY g : Matrix (Fin n) (Fin n) K)
        (τX g⁻¹ : Matrix (Fin n) (Fin n) K) (rc N) := by
      refine AddMonoidHom.ext fun v => ?_
      rw [hrc, actHom_apply, hrc, ← recon_act]
      congr 1
      funext s
      rw [twoSidedRep_apply]
      simp only [MonoidHom.coe_comp, Function.comp_apply, dualHom_twistHom_transpose, map_inv]
    change r₁ (rc (ρV g N)) = sideRep ρY ((dualHom b).comp ρX) g (r₁ (rc N))
    rw [sideRep_apply, hrcg, hdX]
    refine Matrix.ext_iff_mulVec.2 fun y => ?_
    rw [hr₁, avg_actHom, actHom_apply, heY, ← heX', ← mulVec_mulVec, ← mulVec_mulVec, hr₁]
  · -- `r ∘ ι = id`
    change r₁ (rc fun s => semiMat p s (i₁ A)) = A
    have hrcι : rc (fun s => semiMat p s (i₁ A)) = i₁ A := by
      refine AddMonoidHom.ext fun v => ?_
      rw [hrc, recon_semiMat]
    rw [hrcι]
    refine Matrix.ext_iff_mulVec.2 fun y => ?_
    rw [hr₁, avg_eq_self (p := p) eX eY (i₁ A) (hi₁sl A), hi₁, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]

end Glue

end GroupIso.Classical.P6Ext
