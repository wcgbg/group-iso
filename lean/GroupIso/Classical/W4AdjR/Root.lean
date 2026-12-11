import GroupIso.Classical.W4AdjR.Avg
import GroupIso.Classical.DerivedTransfer

/-!
# Root data in characteristic two (helper for `family:binary-adjoint`)

`family:binary-adjoint`. For a special linear factor in characteristic `2`: the root matrix
`N = E₀₁`, the root elements `1 + s N`, and `v = E₁₀ ∈ M₀` with `tr(v N v N) = 1`
(`sl_rootData2`); when `|K| > 2`, every `K`-multiple of the sandwich `X ↦ N X N` is attained by
the augmentation ideal (`sandwich_mem_aug`, from the torus average `avg_conj` with the torus
`diag(α, α⁻¹, μ_2, …)`, all `μ_i ≠ 1`, `∏ μ_i = 1`, `prodOne_tuple`). This replaces the trace
computation of the coefficient field (`family:binary-adjoint`) by a torus element of the group, as
`P6bOddImg.rootData` does in odd characteristic.

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6bOddImg

variable {K : Type} [Field K] {n : ℕ}

/-! ## Tuples with product one -/

/-- For `μ ≠ 1` with `μ² ≠ 1` in a commutative group, every length `m ≥ 2` has a tuple of powers
of `μ`, none trivial, with product one: `(μ, μ⁻¹)`, `(μ, μ, μ⁻²)`, then add pairs. -/
theorem prodOne_tuple {G : Type*} [CommGroup G] {μ : G} (h1 : μ ≠ 1) (h2 : μ * μ ≠ 1) :
    ∀ m, ∃ f : Fin (m + 2) → G, (∀ j, f j ∈ Subgroup.zpowers μ) ∧ (∀ j, f j ≠ 1) ∧
      ∏ j, f j = 1 := by
  have hinv : μ⁻¹ ≠ 1 := inv_ne_one.2 h1
  have hm2 : μ⁻¹ * μ⁻¹ ≠ 1 := by rw [← mul_inv]; exact inv_ne_one.2 h2
  have z1 : μ ∈ Subgroup.zpowers μ := Subgroup.mem_zpowers μ
  have z2 : μ⁻¹ ∈ Subgroup.zpowers μ := (Subgroup.zpowers μ).inv_mem z1
  have z3 : μ⁻¹ * μ⁻¹ ∈ Subgroup.zpowers μ := (Subgroup.zpowers μ).mul_mem z2 z2
  have step : ∀ m, (∃ f : Fin (m + 2) → G, (∀ j, f j ∈ Subgroup.zpowers μ) ∧ (∀ j, f j ≠ 1) ∧
      ∏ j, f j = 1) → ∃ f : Fin (m + 2 + 2) → G, (∀ j, f j ∈ Subgroup.zpowers μ) ∧
      (∀ j, f j ≠ 1) ∧ ∏ j, f j = 1 := by
    rintro m ⟨f, hf, hf1, hfp⟩
    refine ⟨Fin.cons μ (Fin.cons μ⁻¹ f), fun j => ?_, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · simp
      · simp
      · simpa using hf j
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · simpa using h1
      · simpa using hinv
      · simpa using hf1 j
    · rw [Fin.prod_cons, Fin.prod_cons, hfp, mul_one, mul_inv_cancel]
  have base : ∀ m, (∃ f : Fin (m + 2) → G, (∀ j, f j ∈ Subgroup.zpowers μ) ∧
      (∀ j, f j ≠ 1) ∧ ∏ j, f j = 1) ∧ ∃ f : Fin (m + 1 + 2) → G,
      (∀ j, f j ∈ Subgroup.zpowers μ) ∧ (∀ j, f j ≠ 1) ∧ ∏ j, f j = 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨![μ, μ⁻¹], fun j => ?_, fun j => ?_, ?_⟩, ⟨![μ, μ, μ⁻¹ * μ⁻¹], fun j => ?_,
        fun j => ?_, ?_⟩⟩
      · fin_cases j
        · exact z1
        · exact z2
      · fin_cases j
        · exact h1
        · exact hinv
      · simp [Fin.prod_univ_two]
      · fin_cases j
        · exact z1
        · exact z1
        · exact z3
      · fin_cases j
        · exact h1
        · exact h1
        · exact hm2
      · rw [Fin.prod_univ_three]
        show μ * μ * (μ⁻¹ * μ⁻¹) = 1
        group
    | succ m ih => exact ⟨ih.2, step m ih.1⟩
  exact fun m => (base m).1

/-! ## Conjugated diagonal matrices -/

section ConjDiag

variable (Pm Pinv : Matrix (Fin n) (Fin n) K) (hPP : Pm * Pinv = 1) (hPP' : Pinv * Pm = 1)

omit [Field K] in
theorem conj_mul_conj {R : Type*} [CommRing R] {Pm Pinv : Matrix (Fin n) (Fin n) R}
    (hPP' : Pinv * Pm = 1) (A B : Matrix (Fin n) (Fin n) R) :
    Pm * A * Pinv * (Pm * B * Pinv) = Pm * (A * B) * Pinv := by
  calc Pm * A * Pinv * (Pm * B * Pinv) = Pm * A * (Pinv * Pm) * B * Pinv := by
        simp only [Matrix.mul_assoc]
    _ = Pm * (A * B) * Pinv := by rw [hPP', Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The torus `d ↦ P diag(d) P⁻¹`, for matrices `P`, `Pinv` inverse to each other. -/
noncomputable def conjDiagHom : (Fin n → Kˣ) →* GL (Fin n) K where
  toFun d := ⟨Pm * diagonal (fun i => (d i : K)) * Pinv,
    Pm * diagonal (fun i => (((d i)⁻¹ : Kˣ) : K)) * Pinv,
    by rw [conj_mul_conj hPP', diagonal_mul_diagonal]; simp [hPP],
    by rw [conj_mul_conj hPP', diagonal_mul_diagonal]; simp [hPP]⟩
  map_one' := by ext : 1; simp [hPP]
  map_mul' a b := by
    ext : 1
    show Pm * diagonal (fun i => (((a * b) i : Kˣ) : K)) * Pinv =
      Pm * diagonal (fun i => (a i : K)) * Pinv * (Pm * diagonal (fun i => (b i : K)) * Pinv)
    rw [conj_mul_conj hPP', diagonal_mul_diagonal]
    rfl

theorem conjDiagHom_val (d : Fin n → Kˣ) :
    ((conjDiagHom Pm Pinv hPP hPP' d : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Pm * diagonal (fun i => (d i : K)) * Pinv := rfl

theorem conjDiagHom_inv_val (d : Fin n → Kˣ) :
    (((conjDiagHom Pm Pinv hPP hPP' d)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Pm * diagonal (fun i => (((d i)⁻¹ : Kˣ) : K)) * Pinv := rfl

theorem det_conjDiagHom (d : Fin n → Kˣ) :
    Matrix.GeneralLinearGroup.det (conjDiagHom Pm Pinv hPP hPP' d) = ∏ i, d i := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, conjDiagHom_val, det_mul, det_mul, det_diagonal,
    mul_comm, ← mul_assoc, ← det_mul, hPP', det_one, one_mul]
  simp

end ConjDiag

/-! ## The augmentation ideal and the sandwich -/

theorem aug_le_envFp (F : ClForm K n) : conjAugIdeal F ≤ envFp (conjRep F) := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨g, rfl⟩
  have h1 : (1 : Module.End ℤ (Matrix (Fin n) (Fin n) K)) ∈ envFp (conjRep F) := by
    rw [← map_one (conjRep F)]; exact AddSubgroup.subset_closure ⟨1, rfl⟩
  exact sub_mem (AddSubgroup.subset_closure ⟨g, rfl⟩) h1

/-- Square roots in the defining field (characteristic `2`). -/
theorem exists_sqrt_defField [Fintype K] [CharP K 2] (F : ClForm K n) {c : K}
    (hc : c ∈ defField F) : ∃ s ∈ defField F, s * s = c := by
  obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) c
  refine ⟨s, ?_, hs.symm⟩
  cases F with
  | unitary σ H =>
    change σ s = s
    have hc' : σ c = c := hc
    have h : (σ s - s) * (σ s - s) = 0 := by
      have e : (σ s - s) * (σ s - s) = σ s * σ s - s * s - (2 : K) * (s * (σ s - s)) := by ring
      rw [e, ← map_mul, ← hs, hc', CharTwo.two_eq_zero, zero_mul, sub_zero, sub_self]
    exact sub_eq_zero.1 (mul_self_eq_zero.1 h)
  | _ => trivial

/-- **The sandwich from a torus average** (`family:binary-adjoint`, with a torus element in place of
the trace computation): if the torus element `P diag(d) P⁻¹` and the root elements
`1 + s P E_{i₀ i₁} P⁻¹` (`s` in the defining field) lie in the derived group, and
`d_m² ≠ d_{i₀} d_{i₁}` for all `m`, then every `X ↦ c N X N` (`c` in the defining field,
`N = P E_{i₀ i₁} P⁻¹`) is attained by the augmentation ideal: it is
`Σ_{k < q - 1} ρ(t^k) (ρ(1 + s N) - 1) ρ(t^k)` with `s² = c` (`avg_conj`). -/
theorem sandwich_mem_aug [Fintype K] [CharP K 2] (F : ClForm K n)
    (Pm Pinv : Matrix (Fin n) (Fin n) K) (hPP : Pm * Pinv = 1) (hPP' : Pinv * Pm = 1)
    (d : Fin n → Kˣ) {i0 i1 : Fin n} (h01 : i0 ≠ i1) (hsq : ∀ m, d m * d m ≠ d i0 * d i1)
    (htor : conjDiagHom Pm Pinv hPP hPP' d ∈ F.derived) (Nm : Matrix (Fin n) (Fin n) K)
    (hNm : Nm = Pm * single i0 i1 1 * Pinv) (hN : Nm * Nm = 0)
    (hroot : ∀ s ∈ defField F, rootUnit Nm hN s ∈ F.derived)
    {c : K} (hc : c ∈ defField F) :
    ∃ A ∈ conjAugIdeal F, ∀ X, A X = c • (Nm * X * Nm) := by
  subst hNm
  obtain ⟨s, hs, rfl⟩ := exists_sqrt_defField F hc
  set t : F.derived := ⟨_, htor⟩
  set x : F.derived := ⟨_, hroot s hs⟩
  refine ⟨∑ k ∈ Finset.range (Fintype.card K - 1),
      conjRep F (t ^ k) * (conjRep F x - 1) * conjRep F (t ^ k), sum_mem fun k _ =>
        aug_mul_right F _ (aug_mul_left F _ (sub_one_mem_aug F x)), fun X => ?_⟩
  rw [← avg_conj Pm Pinv hPP hPP' d h01 hsq s X, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ((t ^ k : F.derived) : GL (Fin n) K) = conjDiagHom Pm Pinv hPP hPP' (d ^ k) := by
    rw [map_pow]; rfl
  have hpow' : (((t ^ k)⁻¹ : F.derived) : GL (Fin n) K) =
      (conjDiagHom Pm Pinv hPP hPP' (d ^ k))⁻¹ := by
    rw [Subgroup.coe_inv, hpow]
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, conjRep_apply', ←
    Subgroup.coe_inv, hpow, conjDiagHom_val, conjDiagHom_inv_val]
  rw [show ((x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + s • (Pm * single i0 i1 1 * Pinv)
    from rfl, show (((x⁻¹ : F.derived) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 + (-s) • (Pm * single i0 i1 1 * Pinv) from rfl]
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]

/-! ## Special linear factors -/

section SL

theorem single01_sq (h01 : (0 : Fin (n + 2)) ≠ 1) :
    single (0 : Fin (n + 2)) (1 : Fin (n + 2)) (1 : K) * single (0 : Fin (n + 2)) 1 1 = 0 :=
  single_mul_single_of_ne (1 : K) (0 : Fin (n + 2)) (1 : Fin (n + 2)) (0 : Fin (n + 2)) h01.symm 1

theorem rootUnit_mem_slG (hN : single (0 : Fin (n + 2)) 1 (1 : K) * single 0 1 1 = 0) (s : K) :
    rootUnit (single (0 : Fin (n + 2)) 1 (1 : K)) hN s ∈ slG K (n + 2) := by
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  rw [Matrix.GeneralLinearGroup.val_det_apply, rootUnit_val, Units.val_one,
    smul_single, smul_eq_mul, mul_one, ← transvection,
    det_transvection_of_ne _ _ (by simp : (0 : Fin (n + 2)) ≠ 1)]

/-- In characteristic `2`, `x² = 1` forces `x = 1`. -/
theorem units_eq_one_of_sq [CharP K 2] {x : Kˣ} (h : x * x = 1) : x = 1 := by
  have : ((x : K) - 1) * (x - 1) = 0 := by
    have e : ((x : K) - 1) * (x - 1) = (x : K) * x - 1 - 2 * (x - 1) := by ring
    rw [e, CharTwo.two_eq_zero, zero_mul, sub_zero, ← Units.val_mul, h, Units.val_one, sub_self]
  exact Units.ext (sub_eq_zero.1 (mul_self_eq_zero.1 this))

/-- The torus `diag(a, a⁻¹, f)` with `f ≠ 1` entrywise, `∏ f = 1`: product one and
`d_m² ≠ d₀ d₁ = 1`. -/
theorem torus_tuple [CharP K 2] {a : Kˣ} (ha1 : a ≠ 1) {m : ℕ} (f : Fin m → Kˣ)
    (hf1 : ∀ j, f j ≠ 1) (hfp : ∏ j, f j = 1) :
    (∏ i, (Fin.cons a (Fin.cons a⁻¹ f) : Fin (m + 2) → Kˣ) i = 1) ∧
      ∀ i, (Fin.cons a (Fin.cons a⁻¹ f) : Fin (m + 2) → Kˣ) i *
          (Fin.cons a (Fin.cons a⁻¹ f) : Fin (m + 2) → Kˣ) i ≠
        (Fin.cons a (Fin.cons a⁻¹ f) : Fin (m + 2) → Kˣ) 0 *
          (Fin.cons a (Fin.cons a⁻¹ f) : Fin (m + 2) → Kˣ) 1 := by
  refine ⟨by rw [Fin.prod_cons, Fin.prod_cons, hfp, mul_one, mul_inv_cancel], fun i h => ?_⟩
  have h' := h
  simp only [Fin.cons_zero, Fin.cons_one, mul_inv_cancel] at h'
  have := units_eq_one_of_sq h'
  revert this
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
  · simpa using ha1
  · simpa using ha1
  · simpa using hf1 j

/-- **Root data of `SL`** in characteristic `2`, `n ≥ 4`: `N = E₀₁` with root elements in the
derived group, `v = E₁₀ ∈ M₀` with `tr(v N v N) ≠ 0`, and, when `|K| > 2`, every `K`-multiple
of `X ↦ N X N` in the augmentation ideal (the torus `diag(α, α⁻¹, μ_2, …)`). -/
theorem sl_rootData2 [Fintype K] [CharP K 2] (m : ℕ) :
    ∃ Nm : Matrix (Fin (m + 2 + 2)) (Fin (m + 2 + 2)) K, ∃ hN : Nm * Nm = 0,
      (∀ s ∈ defField (.linear : ClForm K (m + 2 + 2)),
        rootUnit Nm hN s ∈ (ClForm.linear : ClForm K (m + 2 + 2)).derived) ∧
      (∃ v ∈ adjM0 (.linear : ClForm K (m + 2 + 2)), trace (v * (Nm * v * Nm)) ≠ 0) ∧
      ((∃ α : K, α ≠ 0 ∧ α ≠ 1) → ∀ c ∈ defField (.linear : ClForm K (m + 2 + 2)),
        ∃ A ∈ conjAugIdeal (.linear : ClForm K (m + 2 + 2)), ∀ X, A X = c • (Nm * X * Nm)) := by
  have h01 : (0 : Fin (m + 2 + 2)) ≠ 1 := by simp
  have hN := single01_sq (K := K) h01
  refine ⟨single 0 1 1, hN, fun s _ => rootUnit_mem_slG hN s,
    ⟨single 1 0 1, ⟨AddSubgroup.mem_top _, ?_⟩, ?_⟩, ?_⟩
  · exact trace_single_eq_of_ne _ _ _ h01.symm
  · rw [single_mul_single_same, single_mul_single_same, single_mul_single_same,
      trace_single_eq_same]
    simp
  · rintro ⟨α, hα0, hα1⟩ c hc
    set a : Kˣ := Units.mk0 α hα0
    have ha1 : a ≠ 1 := fun h => hα1 (by simpa [a] using congrArg Units.val h)
    have ha2 : a * a ≠ 1 := fun h => ha1 (units_eq_one_of_sq h)
    obtain ⟨f, -, hf1, hfp⟩ := prodOne_tuple ha1 ha2 m
    obtain ⟨hdet, hsq⟩ := torus_tuple ha1 f hf1 hfp
    obtain ⟨A, hA, hAX⟩ := sandwich_mem_aug (.linear : ClForm K (m + 2 + 2)) 1 1 (mul_one 1)
      (mul_one 1) _ h01 hsq (MonoidHom.mem_ker.2 (by rw [det_conjDiagHom, hdet])) _
      (by simp) hN (fun s _ => rootUnit_mem_slG hN s) hc
    exact ⟨A, hA, hAX⟩

end SL

end GroupIso.W4AdjR
