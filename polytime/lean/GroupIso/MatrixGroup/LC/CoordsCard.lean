import GroupIso.MatrixGroup.LC.SelNonalt

/-!
# A large elementary abelian `p`-subgroup of a classical group

`matrix:local-structural-input-its-construction` (the order test of `W3Coords.coordAlg`), with the constructions of
`classical_nonalternating` (`transport:structural-guarantees-recursive-data`). A classical group `T ≤ GL(a, K)` in natural
coordinates, `a ≥ 64`, `|K| = p^f`, contains an elementary abelian unipotent subgroup `K^P` with
`10 |P| ≥ a² + 2`: the matrices `1 + N` with `N` supported on the upper right block (`SL`), and
the unipotent radicals `radX` of a totally isotropic family with a totally isotropic dual family
(`Sp`, `SU`, `Ω`). So `p^{f a + 2}` divides `|T|` (`card_dvd_of_classical`).
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix Module GroupIso.Deg2.R2b

variable {K : Type*} [Field K] {a : ℕ}

/-- An injective homomorphism from `K^P`, `|P| ≥ a + 2`, gives `p^{f a + 2} ∣ |T|`. -/
theorem card_dvd_of_embedding [Fintype K] {p f : ℕ} (hK : Fintype.card K = p ^ f)
    (T : Subgroup (GL (Fin a) K)) {P : Type} [Fintype P] (ι : Multiplicative (P → K) →* T)
    (hι : Function.Injective ι) (hP : a + 2 ≤ Fintype.card P) (hf1 : 1 ≤ f) :
    p ^ (f * a + 2) ∣ Nat.card T := by
  have h1 := Subgroup.card_dvd_of_injective ι hι
  have h2 : Nat.card (Multiplicative (P → K)) = p ^ (f * Fintype.card P) := by
    change Nat.card (P → K) = _
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := K), hK, Nat.card_eq_fintype_card (α := P),
      ← pow_mul]
  rw [h2] at h1
  refine (pow_dvd_pow p ?_).trans h1
  nlinarith

/-- The embedding of `K^{Pairs w}` through the unipotent radical of a family `e` with a dual
family, as in `nonalt_of_family`. -/
theorem card_dvd_of_family [Fintype K] {p f : ℕ} (hK : Fintype.card K = p ^ f) (hf1 : 1 ≤ f)
    {σ : K →+* K} {G : Matrix (Fin a) (Fin a) K} {ε : K} (hε : ε * ε = 1) (hσε : σ ε = ε)
    (hσ : ∀ c, σ (σ c) = c) {w : ℕ} {e f' : Fin w → Fin a → K} (he : IsoFam σ G e)
    (hd : IsDual σ G e f') (T : Subgroup (GL (Fin a) K))
    (hmemE : ∀ S, IsSkew σ ε S → (∀ i, S i i = 0) → radX σ G e he S ∈ T)
    (hwa : a ^ 2 + 2 ≤ 10 * Fintype.card (Pairs w)) (ha : 64 ≤ a) :
    p ^ (f * a + 2) ∣ Nat.card T := by
  classical
  let ι : Multiplicative (Pairs w → K) →* T :=
    { toFun := fun U => ⟨radX σ G e he (skewS σ ε (Multiplicative.toAdd U)),
        hmemE _ (skewS_isSkew hσε hε hσ _) (skewS_diag _)⟩
      map_one' := by
        apply Subtype.ext
        simp only [toAdd_one, skewS_zero, radX_zero, OneMemClass.coe_one]
      map_mul' := fun U V => by
        apply Subtype.ext
        simp only [toAdd_mul, skewS_add, Subgroup.coe_mul, radX_mul] }
  have hι : Function.Injective ι := by
    intro U V h
    have h1 := congrArg Subtype.val h
    have h2 := radX_injective he hd h1
    have h3 := skewS_injective h2
    exact Multiplicative.toAdd.injective h3
  exact card_dvd_of_embedding hK T ι hι (by nlinarith) hf1

/-- **`SL`.** -/
theorem card_dvd_sl [Fintype K] {p f : ℕ} (hK : Fintype.card K = p ^ f) (hf1 : 1 ≤ f)
    (ha : 64 ≤ a) (T : Subgroup (GL (Fin a) K))
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1}) :
    p ^ (f * a + 2) ∣ Nat.card T := by
  classical
  set s := a / 2 with hs
  have hmem : ∀ g : GL (Fin a) K, (g : Matrix (Fin a) (Fin a) K).det = 1 → g ∈ T := fun g hg => by
    rw [← SetLike.mem_coe, hT]; exact hg
  let ι : Multiplicative (Fin s × Fin (a - s) → K) →* T :=
    { toFun := fun U => ⟨slX s (Multiplicative.toAdd U), hmem _ (det_slX s _)⟩
      map_one' := by apply Subtype.ext; simp only [toAdd_one, slX_zero, OneMemClass.coe_one]
      map_mul' := fun U V => by
        apply Subtype.ext; simp only [toAdd_mul, Subgroup.coe_mul, slX_mul] }
  have hι : Function.Injective ι := by
    intro U V h
    have h1 := congrArg (fun g : T => ((g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) h
    simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, slX] at h1
    have h2 : slN s (Multiplicative.toAdd U) = slN s (Multiplicative.toAdd V) := add_left_cancel h1
    apply Multiplicative.toAdd.injective
    funext ⟨i, j⟩
    have := congrFun (congrFun h2 ⟨i, by omega⟩) ⟨s + j, by omega⟩
    have hrc : (i : ℕ) < s ∧ s ≤ s + (j : ℕ) := ⟨i.2, by omega⟩
    simp only [slN, hrc, and_self, dite_true] at this
    convert this using 2 <;> exact Prod.ext rfl (Fin.ext (by simp))
  have hcard : Fintype.card (Fin s × Fin (a - s)) = s * (a - s) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hb2 : a ^ 2 + 2 ≤ 10 * (s * (a - s)) := sl_bound a ha
  exact card_dvd_of_embedding hK T ι hι (by rw [hcard]; nlinarith) hf1

/-- **`Sp`.** -/
theorem card_dvd_sp [Fintype K] {p f : ℕ} (hK : Fintype.card K = p ^ f) (hf1 : 1 ≤ f)
    (ha : 64 ≤ a) (B : Matrix (Fin a) (Fin a) K) (hBu : IsUnit B.det)
    (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) (T : Subgroup (GL (Fin a) K))
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B}) :
    p ^ (f * a + 2) ∣ Nat.card T := by
  have hε : (-1 : K) * -1 = 1 := by ring
  have hσε : (RingHom.id K) (-1) = -1 := rfl
  have hσ : ∀ c : K, (RingHom.id K) ((RingHom.id K) c) = c := fun _ => rfl
  have hsym := sp_hsym hskew
  have halt : ∀ v, hf (RingHom.id K) B v v = 0 := fun v => by
    rw [hf_id]; exact dot_self_alt hskew hdiag v
  obtain ⟨W, hW, hWa⟩ := exists_witt_hf hsym 1 fun U hU => by
    have : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU; exact zero_ne_one hU
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨u, huU, hu0, halt u⟩
  obtain ⟨e, f', he, -, hd⟩ := exists_hyp_family hσ hBu hε hσε hsym
    (fun v => ⟨0, by rw [halt v]; simp⟩) W hW
  have hmem : ∀ S, IsSkew (RingHom.id K) (-1) S → radX (RingHom.id K) B e he S ∈ T :=
    fun S hS => by
      rw [← SetLike.mem_coe, hT]
      have := radX_isometry_mat hε hsym he hS
      rwa [map_id_eq] at this
  obtain ⟨-, hw2⟩ := pairs_bounds ha (w := finrank K W) (by omega)
  exact card_dvd_of_family hK hf1 hε hσε hσ he hd T (fun S hS _ => hmem S hS) hw2 ha

/-- **`SU`.** -/
theorem card_dvd_su [Fintype K] {p f : ℕ} (hK : Fintype.card K = p ^ f) (hf1 : 1 ≤ f)
    (ha : 64 ≤ a) {r : ℕ} (hr : 2 ≤ r) (hq : Fintype.card K = r * r)
    (σ : K ≃+* K) (hσ1 : σ ≠ RingEquiv.refl K) (hσ2 : σ.trans σ = RingEquiv.refl K)
    (hσr : ∀ x, σ x = x ^ r) (B : Matrix (Fin a) (Fin a) K) (hBu : IsUnit B.det)
    (hBh : (B.map σ)ᵀ = B) (T : Subgroup (GL (Fin a) K))
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B}) :
    p ^ (f * a + 2) ∣ Nat.card T := by
  set τ : K →+* K := σ.toRingHom with hτ
  have hτσ : ∀ x, τ x = σ x := fun _ => rfl
  have hσσ : ∀ c, τ (τ c) = c := fun c => congrArg (fun e : K ≃+* K => e c) hσ2
  have hε : (1 : K) * 1 = 1 := mul_one 1
  have hσε : τ 1 = 1 := map_one τ
  have hBh' : (B.map τ)ᵀ = B := hBh
  have hsym := su_hsym hσσ hBh'
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ + τ θ ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · obtain ⟨θ, hθ⟩ : ∃ θ, τ θ ≠ θ := by
        by_contra h
        push Not at h
        exact hσ1 (RingEquiv.ext fun x => h x)
      refine ⟨θ, fun h => hθ ?_⟩
      have h' : τ θ = -θ := eq_neg_of_add_eq_zero_right h
      rw [h']
      have : (2 : K) * θ = 0 := by rw [h2, zero_mul]
      linear_combination -this
    · exact ⟨1, by rw [map_one]; norm_num; exact h2⟩
  have hdiag : ∀ v, ∃ c, hf τ B v v = 1 * c + τ c := fun v => by
    have hfix : τ (hf τ B v v) = hf τ B v v := by
      have h := hsym v v
      rw [one_mul] at h
      exact h.symm
    refine ⟨θ * hf τ B v v / (θ + τ θ), ?_⟩
    have hτc : τ (θ * hf τ B v v / (θ + τ θ)) = τ θ * hf τ B v v / (θ + τ θ) := by
      rw [map_div₀, map_mul, map_add, hσσ, hfix, add_comm (τ θ) θ]
    rw [one_mul, hτc, ← add_div, ← add_mul, mul_div_cancel_left₀ _ hθ]
  obtain ⟨W, hW, hWa⟩ := exists_witt_hf hsym 2 fun U hU =>
    su_isotropic hr hq (fun x => by rw [hτσ, hσr]) hsym U hU
  obtain ⟨e, f', he, -, hd⟩ := exists_hyp_family hσσ hBu hε hσε hsym hdiag W hW
  have hmem : ∀ S, IsSkew τ 1 S → radX τ B e he S ∈ T := fun S hS => by
    rw [← SetLike.mem_coe, hT]
    exact ⟨det_radX he S, radX_isometry_mat hε hsym he hS⟩
  obtain ⟨-, hw2⟩ := pairs_bounds ha (w := finrank K W) (by omega)
  exact card_dvd_of_family hK hf1 hε hσε hσσ he hd T (fun S hS _ => hmem S hS) hw2 ha

/-- **`Ω`.** -/
theorem card_dvd_omega [Fintype K] {p f : ℕ} (hK : Fintype.card K = p ^ f) (hf1 : 1 ≤ f)
    (ha : 64 ≤ a) (Q : Matrix (Fin a) (Fin a) K) (hQu : IsUnit (Q + Qᵀ).det)
    (T : Subgroup (GL (Fin a) K)) (hT : T = ⁅orthSub Q, orthSub Q⁆) :
    p ^ (f * a + 2) ∣ Nat.card T := by
  obtain ⟨W, hW, hWa⟩ := omega_witt Q
  obtain ⟨e, f', he, hfi, hd, hQe, hQf⟩ := omega_family Q hQu W hW
  have hsym : ∀ x y, hf (RingHom.id K) (Q + Qᵀ) y x =
      1 * (RingHom.id K) (hf (RingHom.id K) (Q + Qᵀ) x y) := pol_comm
  have hw3 : 3 ≤ finrank K W := by omega
  obtain ⟨-, hw2⟩ := pairs_bounds ha (w := finrank K W) (by omega)
  subst hT
  exact card_dvd_of_family hK hf1 (mul_one 1) rfl (fun _ => rfl) he hd _
    (fun S hS hS0 => omega_rad_mem hw3 he hd hQe hQf hS hS0) hw2 ha

end GroupIso.MatrixGroup.W3Coords
