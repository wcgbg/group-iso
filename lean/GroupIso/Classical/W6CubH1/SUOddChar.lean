import GroupIso.Classical.W6CubH1.SUOddAct

/-!
# The characters of the odd unitary Levi (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`),
namespace `GroupIso.W6CubH1`: `χ(g) = (det g)^{2^f - 1} = σ(det g)/det g` (`chiG`), the
nontriviality of `χ^{±2^r}` on `GL(m, K)` (`dch_ne_one`: `2^{2f} - 1` does not divide
`±(2^f - 1) 2^r`), and the trivial central character `χ^{Σ ±2^{r_i}} = 1` from the hypothesis on
norm-one scalars (`tensor:su-cubic-cohomology`: "Such maps occur only if `χ^{2^{r₁}+2^{r₂}+2^{r₃}} = 1`").

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix

variable {K : Type} [Field K] {m : ℕ}

/-- `χ(g) = σ(det g)/det g`. -/
noncomputable def chiG (σ : K ≃+* K) : GL (Fin m) K →* Kˣ :=
  (Units.map (σ : K →* K)).comp Matrix.GeneralLinearGroup.det * Matrix.GeneralLinearGroup.det⁻¹

theorem chiG_val (σ : K ≃+* K) (A : GL (Fin m) K) :
    ((chiG σ A : Kˣ) : K) = σ (A : Matrix (Fin m) (Fin m) K).det *
      ((A : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
  simp [chiG, Units.val_inv_eq_inv_val]

theorem chiG_norm (σ : K ≃+* K) (hσσ : ∀ x, σ (σ x) = x) (A : GL (Fin m) K) :
    ((chiG σ A : Kˣ) : K) * σ (chiG σ A : K) = 1 := by
  have hd : (A : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit A) |>.ne_zero
  have hσd : σ (A : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
    rwa [Ne, map_eq_zero_iff σ σ.injective]
  rw [chiG_val, map_mul, map_inv₀, hσσ]
  field_simp

theorem chiG_det (σ : K ≃+* K) (A : GL (Fin m) K) :
    (A : Matrix (Fin m) (Fin m) K).det * (σ (A : Matrix (Fin m) (Fin m) K).det)⁻¹ *
      (chiG σ A : K) = 1 := by
  have hd : (A : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit A) |>.ne_zero
  have hσd : σ (A : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
    rwa [Ne, map_eq_zero_iff σ σ.injective]
  rw [chiG_val]
  field_simp

theorem chiG_eq_dch [Fintype K] (σ : K ≃+* K) {f : ℕ} (hσ : ∀ x, σ x = x ^ 2 ^ f)
    (A : (⊤ : Subgroup (GL (Fin m) K))) :
    chiG σ (A : GL (Fin m) K) = dch K m ((2 : ℤ) ^ f - 1) A := by
  apply Units.ext
  rw [chiG_val, dch_apply, hσ]
  set d := Matrix.GeneralLinearGroup.det (A : GL (Fin m) K)
  have : ((d ^ ((2 : ℤ) ^ f - 1) : Kˣ) : K) = (d : K) ^ 2 ^ f * (d : K)⁻¹ := by
    rw [_root_.zpow_sub, zpow_one, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [show ((2 : ℤ) ^ f) = ((2 ^ f : ℕ) : ℤ) by push_cast; rfl, _root_.zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [this]
  rfl

/-- **A nontrivial determinant power**: `det^N` is nontrivial on `GL(m, K)` (`m ≥ 1`) unless
`|K^×|` divides `N`. -/
theorem dch_ne_one [Fintype K] (hm : 1 ≤ m) (N : ℤ)
    (hN : ¬ ((Fintype.card K : ℤ) - 1) ∣ N) : dch K m N ≠ 1 := by
  classical
  intro h1
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x => ?_), Nat.card_eq_fintype_card,
      Fintype.card_units]
    obtain ⟨j, hj⟩ := hg x
    exact ⟨j, by simp [← hj]⟩
  set i₀ : Fin m := ⟨0, by omega⟩
  set dg : Fin m → K := Function.update 1 i₀ (g : K)
  have hdg : (Matrix.diagonal dg).det = g := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single i₀]
    · simp [dg]
    · intro j _ hj
      simp [dg, Function.update_of_ne hj]
    · simp
  set A : GL (Fin m) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal dg)
    (by rw [hdg]; exact Units.ne_zero g)
  have hA := DFunLike.congr_fun h1 ⟨A, trivial⟩
  rw [dch_apply, MonoidHom.one_apply] at hA
  have hdetA : Matrix.GeneralLinearGroup.det A = g := Units.ext hdg
  rw [hdetA] at hA
  have := orderOf_dvd_iff_zpow_eq_one.2 hA
  rw [hord] at this
  apply hN
  have hc : 1 ≤ Fintype.card K := Fintype.card_pos
  have e : (((Fintype.card K - 1 : ℕ) : ℤ)) = (Fintype.card K : ℤ) - 1 := by push_cast [hc]; ring
  rw [← e]
  exact this

/-- `2^{2f} - 1` does not divide `±(2^f - 1) 2^r` (`2^f + 1` is odd and larger than one). -/
theorem not_dvd_twist (f r : ℕ) (hf : 1 ≤ f) (sgn : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    ¬ ((2 : ℤ) ^ (2 * f) - 1) ∣ sgn * (((2 : ℤ) ^ f - 1) * 2 ^ r) := by
  intro h
  have hs' : ((2 : ℤ) ^ (2 * f) - 1) ∣ ((2 : ℤ) ^ f - 1) * 2 ^ r := by
    rcases hs with rfl | rfl
    · simpa using h
    · simpa using (dvd_neg.1 (by simpa using h))
  have hfac : (2 : ℤ) ^ (2 * f) - 1 = ((2 : ℤ) ^ f - 1) * ((2 : ℤ) ^ f + 1) := by ring
  rw [hfac] at hs'
  have hpos : (2 : ℤ) ^ f - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ 2 ^ f := by
      calc (2 : ℤ) = 2 ^ 1 := rfl
        _ ≤ 2 ^ f := pow_le_pow_right₀ (by norm_num) hf
    omega
  have h2 := (mul_dvd_mul_iff_left hpos).1 hs'
  -- `2^f + 1` is odd
  have hn : ((2 ^ f + 1 : ℕ) : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by push_cast; exact h2
  have hn' := Int.natCast_dvd_natCast.1 hn
  have hcop : Nat.Coprime (2 ^ f + 1) (2 ^ r) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    have : Even (2 ^ f) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
    exact this.add_one
  have h1 := Nat.Coprime.eq_one_of_dvd hcop hn'
  have : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ f := Nat.pow_le_pow_right two_pos hf
  omega

/-- The exponent of the middle character of `V^{[r]}` (`χ^{2^r}`) or `V^{[r]*}` (`χ^{-2^r}`). -/
def Nof (f : ℕ) (s : ℕ × Bool) : ℤ := (if s.2 then -1 else 1) * (((2 : ℤ) ^ f - 1) * 2 ^ s.1)

theorem dch_Nof (f : ℕ) (s : ℕ × Bool) (A : (⊤ : Subgroup (GL (Fin m) K))) :
    ((dch K m (Nof f s) A : Kˣ) : K) =
      if s.2 then (((dch K m ((2 : ℤ) ^ f - 1) A : Kˣ) : K) ^ 2 ^ s.1)⁻¹
      else ((dch K m ((2 : ℤ) ^ f - 1) A : Kˣ) : K) ^ 2 ^ s.1 := by
  obtain ⟨r, d⟩ := s
  simp only [Nof, dch_apply]
  have e : ∀ (u : Kˣ) (k : ℤ), u ^ (k * 2 ^ r) = (u ^ k) ^ (2 ^ r) := fun u k => by
    rw [_root_.zpow_mul]
    norm_cast
  cases d
  · simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [e, Units.val_pow_eq_pow_val]
  · simp only [ite_true, neg_one_mul]
    rw [_root_.zpow_neg, e, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]

/-- **The trivial central character** (`tensor:su-cubic-cohomology`): if every norm-one scalar acts trivially
on `T`, then `χ^{Σ ±2^{r_i}} = 1` on the Levi. -/
theorem dch_sum_trivial [Fintype K] (σ : K ≃+* K) (hσσ : ∀ x, σ (σ x) = x) {f : ℕ}
    (hσ : ∀ x, σ x = x ^ 2 ^ f) (sl : Fin 3 → ℕ × Bool)
    (hμ : ∀ c : K, c * σ c = 1 →
      (if (sl 0).2 then (c ^ 2 ^ (sl 0).1)⁻¹ else c ^ 2 ^ (sl 0).1) *
        (if (sl 1).2 then (c ^ 2 ^ (sl 1).1)⁻¹ else c ^ 2 ^ (sl 1).1) *
        (if (sl 2).2 then (c ^ 2 ^ (sl 2).1)⁻¹ else c ^ 2 ^ (sl 2).1) = 1) :
    dch K m (Nof f (sl 0) + Nof f (sl 1) + Nof f (sl 2)) = 1 := by
  refine MonoidHom.ext fun A => Units.ext ?_
  rw [dch_add, dch_add, MonoidHom.mul_apply, MonoidHom.mul_apply, Units.val_mul, Units.val_mul,
    dch_Nof, dch_Nof, dch_Nof, MonoidHom.one_apply, Units.val_one]
  have hc := chiG_norm σ hσσ (A : GL (Fin m) K)
  rw [chiG_eq_dch σ hσ A] at hc
  exact hμ _ hc

end GroupIso.W6CubH1
