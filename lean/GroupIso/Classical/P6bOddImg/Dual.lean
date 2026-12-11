import GroupIso.Classical.P6bOddImg.Card

/-!
# Representing functionals by the trace form (helper for `family:odd-image`)

`family:odd-image` (the trace pairing on `M`). For `p ∣ n` and a `K`-subspace `Y'` of the
trace-zero matrices complementary to `K I`, some `z₁` is orthogonal to `Y'` with `tr z₁ = 1`
(`exists_dual_scalar`). For a form adjoint `X ↦ X*` (a `σ`-semilinear involutive
anti-automorphism with `tr X* = σ(tr X)`) and a complement `Y` of the scalars inside the
trace-zero self-adjoint matrices, the symmetrization `(z₁ + z₁*)/2` of such a `z₁` is
self-adjoint, orthogonal to `Y`, of trace `1` (`exists_dual_adj`; `Y'` is `Y` plus the
skew-adjoint matrices when `σ = id`, and `Y + θ Y` when `σ θ = -θ`).

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **Representing a scalar coordinate by the trace form on `Mat(n, K)`**: if `Y'` is a
`K`-subspace of the trace-zero matrices complementary to `K I` (`p ∣ n`), some `z₁` has
`tr(z₁ y) = 0` on `Y'` and `tr z₁ = 1` (the `I`-coordinate `κ` of `m - tr(m) E₀₀` is `K`-linear,
and `z₁ = (κ(E_{ji}))_{ij}`). -/
theorem exists_dual_scalar {p : ℕ} [CharP K p] (hdiv : p ∣ n) (hn : 0 < n)
    (Y' : AddSubgroup (Matrix (Fin n) (Fin n) K)) (hK : ∀ (c : K), ∀ y ∈ Y', c • y ∈ Y')
    (h0 : ∀ y ∈ Y', trace y = 0) (hdisj : ∀ c, Matrix.scalar (Fin n) c ∈ Y' → c = 0)
    (hspan : ∀ m, trace m = 0 → ∃ c, m - Matrix.scalar (Fin n) c ∈ Y') :
    ∃ z₁ : Matrix (Fin n) (Fin n) K, (∀ y ∈ Y', trace (z₁ * y) = 0) ∧ trace z₁ = 1 := by
  have hn0 : (n : K) = 0 := (CharP.cast_eq_zero_iff K p n).2 hdiv
  set i₀ : Fin n := ⟨0, hn⟩
  set E : Matrix (Fin n) (Fin n) K := Matrix.single i₀ i₀ 1
  have hE : trace E = 1 := trace_single_eq_same _ _
  have hex : ∀ m : Matrix (Fin n) (Fin n) K, ∃ c, (m - trace m • E) - Matrix.scalar (Fin n) c ∈ Y' :=
    fun m => hspan _ (by rw [trace_sub, trace_smul, hE, smul_eq_mul, mul_one, sub_self])
  choose κ hκ using hex
  have huniq : ∀ m c, (m - trace m • E) - Matrix.scalar (Fin n) c ∈ Y' → κ m = c := by
    intro m c h
    have h1 := sub_mem h (hκ m)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h1
    exact sub_eq_zero.1 (hdisj _ h1)
  have hadd : ∀ m m', κ (m + m') = κ m + κ m' := fun m m' => huniq _ _ (by
    have := add_mem (hκ m) (hκ m')
    convert this using 1
    rw [trace_add, add_smul, map_add]; abel)
  have hsc : ∀ a b : K, Matrix.scalar (Fin n) (a * b) = a • Matrix.scalar (Fin n) b := by
    intro a b
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have hsmul : ∀ (a : K) m, κ (a • m) = a * κ m := fun a m => huniq _ _ (by
    have := hK a _ (hκ m)
    convert this using 1
    rw [trace_smul, smul_eq_mul, smul_sub, smul_sub, smul_smul, hsc])
  have hY : ∀ y ∈ Y', κ y = 0 := fun y hy => huniq _ _ (by
    rw [h0 y hy, zero_smul, sub_zero, map_zero, sub_zero]; exact hy)
  have h1 : κ 1 = 1 := huniq _ _ (by
    rw [trace_one, Fintype.card_fin, hn0, zero_smul, sub_zero, map_one, sub_self]
    exact zero_mem _)
  let κh : Matrix (Fin n) (Fin n) K →+ K := AddMonoidHom.mk' κ hadd
  let z₁ : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => κ (Matrix.single j i 1)
  have hrep : ∀ m, trace (z₁ * m) = κ m := fun m => by
    have hs : ∀ i j, κ (Matrix.single i j (m i j)) = m i j * κ (Matrix.single i j 1) :=
      fun i j => by rw [← hsmul, Matrix.smul_single, smul_eq_mul, mul_one]
    calc trace (z₁ * m) = ∑ i, ∑ j, κ (Matrix.single j i 1) * m j i := by
          simp [trace, Matrix.mul_apply, z₁]
      _ = ∑ j, ∑ i, m j i * κ (Matrix.single j i 1) := by
          rw [Finset.sum_comm]; simp [mul_comm]
      _ = κh (∑ j, ∑ i, Matrix.single j i (m j i)) := by simp [map_sum, κh, hs]
      _ = κ m := by rw [← Matrix.matrix_eq_sum_single m]; rfl
  exact ⟨z₁, fun y hy => by rw [hrep, hY y hy], by rw [← Matrix.mul_one z₁, hrep, h1]⟩

theorem scalar_mul_eq_smul (a b : K) :
    Matrix.scalar (Fin n) (a * b) = a • Matrix.scalar (Fin n) b := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

/-- The symmetrized `z₁`: `tr(z₁* y) = σ(tr(z₁ y))` for self-adjoint `y`. -/
theorem trace_adj_mul (σ : K →+* K) (adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K)
    (hmul : ∀ X Y, adj (X * Y) = adj Y * adj X) (htr : ∀ X, trace (adj X) = σ (trace X))
    (z y : Matrix (Fin n) (Fin n) K) (hy : adj y = y) :
    trace (adj z * y) = σ (trace (z * y)) := by
  conv_lhs => rw [← hy]
  rw [← hmul, htr, trace_mul_comm]

/-- **The dual element for a bilinear form adjoint** (`σ = id`, the cases `Sp` and `O`). -/
theorem exists_dual_symm {p : ℕ} [CharP K p] (hdiv : p ∣ n) (hn : 0 < n) (h2 : (2 : K) ≠ 0)
    (adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K)
    (hsmul : ∀ (c : K) X, adj (c • X) = c • adj X) (hinv : ∀ X, adj (adj X) = X)
    (hmul : ∀ X Y, adj (X * Y) = adj Y * adj X) (htr : ∀ X, trace (adj X) = trace X)
    (hsc : ∀ c, adj (Matrix.scalar (Fin n) c) = Matrix.scalar (Fin n) c)
    (Y : AddSubgroup (Matrix (Fin n) (Fin n) K)) (hYsa : ∀ y ∈ Y, adj y = y)
    (hY0 : ∀ y ∈ Y, trace y = 0) (hYK : ∀ (c : K), ∀ y ∈ Y, c • y ∈ Y)
    (hYP : ∀ c, Matrix.scalar (Fin n) c ∈ Y → c = 0)
    (hYspan : ∀ m, adj m = m → trace m = 0 → ∃ c, m - Matrix.scalar (Fin n) c ∈ Y) :
    ∃ z, adj z = z ∧ (∀ y ∈ Y, trace (z * y) = 0) ∧ trace z = 1 := by
  let Sk : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
    { carrier := {X | adj X = -X}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; rw [ha, hb, neg_add]
      neg_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq, map_neg] at *; rw [ha] }
  have hSk : ∀ s ∈ Sk, adj s = -s := fun s hs => hs
  have hSk0 : ∀ s ∈ Sk, trace s = 0 := fun s hs => by
    have h := htr s
    rw [hSk s hs, trace_neg] at h
    have : (2 : K) * trace s = 0 := by linear_combination -h
    exact (mul_eq_zero.1 this).resolve_left h2
  obtain ⟨z₁, hz₁Y, hz₁t⟩ := exists_dual_scalar hdiv hn (Y ⊔ Sk) (fun c x hx => by
      obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hx
      rw [smul_add]
      exact AddSubgroup.add_mem_sup (hYK c y hy) (show adj (c • s) = -(c • s) by
        rw [hsmul, hSk s hs, smul_neg]))
    (fun x hx => by
      obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hx
      rw [trace_add, hY0 y hy, hSk0 s hs, add_zero])
    (fun c hc => by
      obtain ⟨y, hy, s, hs, hys⟩ := AddSubgroup.mem_sup.1 hc
      have h1 := congrArg adj hys
      rw [map_add, hYsa y hy, hSk s hs, hsc] at h1
      have hs0 : s = 0 := by
        have h' : s = -s := add_left_cancel (hys.trans h1.symm)
        have : (2 : K) • s = 0 := by
          rw [two_smul]; nth_rewrite 2 [h']; exact add_neg_cancel s
        exact (smul_eq_zero.1 this).resolve_left h2
      rw [hs0, add_zero] at hys
      exact hYP c (hys ▸ hy))
    (fun m hm => by
      set P := (2 : K)⁻¹ • (m + adj m)
      have hP : adj P = P := by simp only [P, hsmul, map_add, hinv, add_comm]
      have hPt : trace P = 0 := by
        simp only [P, trace_smul, trace_add, htr, hm, add_zero, smul_zero]
      obtain ⟨c, hc⟩ := hYspan P hP hPt
      refine ⟨c, ?_⟩
      have e : m - Matrix.scalar (Fin n) c = (P - Matrix.scalar (Fin n) c) +
          (2 : K)⁻¹ • (m - adj m) := by
        have hm2 : (2 : K)⁻¹ • (m + adj m) + (2 : K)⁻¹ • (m - adj m) = m := by
          rw [← smul_add, add_add_sub_cancel, ← two_smul K m, smul_smul, inv_mul_cancel₀ h2,
            one_smul]
        calc m - Matrix.scalar (Fin n) c
            = ((2 : K)⁻¹ • (m + adj m) + (2 : K)⁻¹ • (m - adj m)) - Matrix.scalar (Fin n) c := by
              rw [hm2]
          _ = _ := by simp only [P]; abel
      rw [e]
      refine AddSubgroup.add_mem_sup hc (show adj ((2 : K)⁻¹ • (m - adj m)) =
        -((2 : K)⁻¹ • (m - adj m)) by rw [hsmul, map_sub, hinv, ← smul_neg, neg_sub]))
  refine ⟨(2 : K)⁻¹ • (z₁ + adj z₁), ?_, fun y hy => ?_, ?_⟩
  · rw [hsmul, map_add, hinv, add_comm]
  · have h1 : trace (z₁ * y) = 0 := hz₁Y y (AddSubgroup.mem_sup_left hy)
    rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add,
      trace_adj_mul (RingHom.id K) adj hmul htr z₁ y (hYsa y hy), h1, RingHom.id_apply, add_zero,
      smul_zero]
  · rw [trace_smul, trace_add, htr, hz₁t, smul_eq_mul]
    field_simp
    norm_num

/-- **The dual element for a Hermitian form adjoint** (`σ θ = -θ ≠ 0`, the case `SU`): `Y + θ Y`
is a `K`-subspace complementary to `K I` in the trace-zero matrices. -/
theorem exists_dual_herm {p : ℕ} [CharP K p] (hdiv : p ∣ n) (hn : 0 < n) (h2 : (2 : K) ≠ 0)
    (σ : K ≃+* K) (hσσ : ∀ c, σ (σ c) = c) (θ : K) (hθ : θ ≠ 0) (hσθ : σ θ = -θ)
    (adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K)
    (hsmul : ∀ (c : K) X, adj (c • X) = σ c • adj X) (hinv : ∀ X, adj (adj X) = X)
    (hmul : ∀ X Y, adj (X * Y) = adj Y * adj X) (htr : ∀ X, trace (adj X) = σ (trace X))
    (hsc : ∀ c, adj (Matrix.scalar (Fin n) c) = Matrix.scalar (Fin n) (σ c))
    (Y : AddSubgroup (Matrix (Fin n) (Fin n) K)) (hYsa : ∀ y ∈ Y, adj y = y)
    (hY0 : ∀ y ∈ Y, trace y = 0) (hYK : ∀ (c : K), σ c = c → ∀ y ∈ Y, c • y ∈ Y)
    (hYP : ∀ c, Matrix.scalar (Fin n) c ∈ Y → c = 0)
    (hYspan : ∀ m, adj m = m → trace m = 0 → ∃ c, m - Matrix.scalar (Fin n) c ∈ Y) :
    ∃ z, adj z = z ∧ (∀ y ∈ Y, trace (z * y) = 0) ∧ trace z = 1 := by
  have h2θ : (2 : K) * θ ≠ 0 := mul_ne_zero h2 hθ
  have hσ2 : σ 2 = 2 := map_ofNat σ 2
  let Tθ : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => θ • X, map_zero' := smul_zero _, map_add' := smul_add _ }
  set Y' := Y ⊔ Y.map Tθ
  have hmem : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ + θ • y₂ ∈ Y' := fun y₁ h₁ y₂ h₂ =>
    AddSubgroup.add_mem_sup h₁ (AddSubgroup.mem_map_of_mem Tθ h₂)
  have hdec : ∀ x ∈ Y', ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, x = y₁ + θ • y₂ := fun x hx => by
    obtain ⟨y₁, h₁, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨y₂, h₂, rfl⟩ := AddSubgroup.mem_map.1 hw
    exact ⟨y₁, h₁, y₂, h₂, rfl⟩
  -- `c = α + θ β` with `α, β` fixed by `σ`
  have hsplit : ∀ c : K, ∃ α β : K, σ α = α ∧ σ β = β ∧ c = α + θ * β := fun c => by
    refine ⟨(2 : K)⁻¹ * (c + σ c), ((2 : K) * θ)⁻¹ * (c - σ c), ?_, ?_, ?_⟩
    · rw [map_mul, map_inv₀, hσ2, map_add, hσσ, add_comm]
    · rw [map_mul, map_inv₀, map_mul, hσ2, hσθ, map_sub, hσσ]
      field_simp
      ring
    · field_simp
      ring
  obtain ⟨z₁, hz₁Y, hz₁t⟩ := exists_dual_scalar hdiv hn Y' (fun c x hx => by
      obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := hdec x hx
      obtain ⟨α, β, hα, hβ, rfl⟩ := hsplit c
      have hθθ : σ (θ * θ) = θ * θ := by rw [map_mul, hσθ, neg_mul_neg]
      have e : (α + θ * β) • (y₁ + θ • y₂) =
          (α • y₁ + (θ * θ * β) • y₂) + θ • (β • y₁ + α • y₂) := by module
      rw [e]
      refine hmem _ (add_mem (hYK α hα y₁ h₁) (hYK _ ?_ y₂ h₂)) _
        (add_mem (hYK β hβ y₁ h₁) (hYK α hα y₂ h₂))
      rw [map_mul, hθθ, hβ])
    (fun x hx => by
      obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := hdec x hx
      rw [trace_add, trace_smul, hY0 y₁ h₁, hY0 y₂ h₂, smul_zero, add_zero])
    (fun c hc => by
      obtain ⟨y₁, h₁, y₂, h₂, hys⟩ := hdec _ hc
      have h1 := congrArg adj hys
      rw [hsc, map_add, hsmul, hYsa y₁ h₁, hYsa y₂ h₂, hσθ] at h1
      -- `y₁ = ((c + σ c)/2) I`, `y₂ = ((c - σ c)/(2θ)) I`
      have e₁ : y₁ = Matrix.scalar (Fin n) ((2 : K)⁻¹ * (c + σ c)) := by
        rw [scalar_mul_eq_smul, map_add, hys, h1,
          show y₁ + θ • y₂ + (y₁ + -θ • y₂) = (2 : K) • y₁ by module, smul_smul,
          inv_mul_cancel₀ h2, one_smul]
      have e₂ : y₂ = Matrix.scalar (Fin n) (((2 : K) * θ)⁻¹ * (c - σ c)) := by
        rw [scalar_mul_eq_smul, map_sub, hys, h1,
          show y₁ + θ • y₂ - (y₁ + -θ • y₂) = ((2 : K) * θ) • y₂ by module, smul_smul,
          inv_mul_cancel₀ h2θ, one_smul]
      have ha := hYP _ (e₁ ▸ h₁)
      have hb := hYP _ (e₂ ▸ h₂)
      have hc' : c = (2 : K)⁻¹ * (c + σ c) + θ * (((2 : K) * θ)⁻¹ * (c - σ c)) := by
        field_simp
        ring
      rw [hc', ha, hb, mul_zero, add_zero])
    (fun m hm => by
      set R := (2 : K)⁻¹ • (m + adj m)
      set I := ((2 : K) * θ)⁻¹ • (m - adj m)
      have hR : adj R = R := by
        simp only [R]; rw [hsmul, map_add, hinv, map_inv₀, hσ2, add_comm]
      have hI : adj I = I := by
        simp only [I]
        rw [hsmul, map_sub, hinv, map_inv₀, map_mul, hσ2, hσθ,
          show ((2 : K) * -θ)⁻¹ = -((2 : K) * θ)⁻¹ by rw [mul_neg, inv_neg], neg_smul,
          ← smul_neg, neg_sub]
      have hRt : trace R = 0 := by
        simp only [R, trace_smul, trace_add, htr, hm, map_zero, add_zero, smul_zero]
      have hIt : trace I = 0 := by
        simp only [I, trace_smul, trace_sub, htr, hm, map_zero, sub_zero, smul_zero]
      obtain ⟨a, ha⟩ := hYspan R hR hRt
      obtain ⟨b, hb⟩ := hYspan I hI hIt
      refine ⟨a + θ * b, ?_⟩
      have hm2 : R + θ • I = m := by
        simp only [R, I]
        rw [smul_smul, show θ * ((2 : K) * θ)⁻¹ = (2 : K)⁻¹ by field_simp, ← smul_add,
          add_add_sub_cancel, ← two_smul K m, smul_smul, inv_mul_cancel₀ h2, one_smul]
      have e : m - Matrix.scalar (Fin n) (a + θ * b) =
          (R - Matrix.scalar (Fin n) a) + θ • (I - Matrix.scalar (Fin n) b) := by
        rw [map_add, scalar_mul_eq_smul, ← hm2]
        module
      rw [e]
      exact hmem _ ha _ hb)
  refine ⟨(2 : K)⁻¹ • (z₁ + adj z₁), ?_, fun y hy => ?_, ?_⟩
  · rw [hsmul, map_add, hinv, map_inv₀, hσ2, add_comm]
  · have h1 : trace (z₁ * y) = 0 := hz₁Y y (AddSubgroup.mem_sup_left hy)
    rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add,
      trace_adj_mul (σ : K →+* K) adj hmul htr z₁ y (hYsa y hy), h1, map_zero, add_zero,
      smul_zero]
  · rw [trace_smul, trace_add, htr, hz₁t, map_one, smul_eq_mul]
    field_simp
    norm_num

/-! ### The form adjoints -/

/-- The adjoint `X ↦ B⁻¹ (X^σ)ᵀ B` of a sesquilinear form with Gram matrix `B`. -/
noncomputable def formAdjHom (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K where
  toFun X := B⁻¹ * (X.map σ)ᵀ * B
  map_zero' := by simp
  map_add' X Y := by
    simp [Matrix.map_add _ (map_add σ), Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

theorem formAdjHom_apply (σ : K →+* K) (B X : Matrix (Fin n) (Fin n) K) :
    formAdjHom σ B X = B⁻¹ * (X.map σ)ᵀ * B := rfl

theorem formAdjHom_smul (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (c : K)
    (X : Matrix (Fin n) (Fin n) K) : formAdjHom σ B (c • X) = σ c • formAdjHom σ B X := by
  rw [formAdjHom_apply, formAdjHom_apply, show (c • X).map σ = σ c • X.map σ by ext; simp,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem formAdjHom_mul (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (X Y : Matrix (Fin n) (Fin n) K) :
    formAdjHom σ B (X * Y) = formAdjHom σ B Y * formAdjHom σ B X := by
  simp only [formAdjHom_apply]
  rw [Matrix.map_mul, Matrix.transpose_mul]
  calc B⁻¹ * ((Y.map σ)ᵀ * (X.map σ)ᵀ) * B
      = B⁻¹ * (Y.map σ)ᵀ * (B * B⁻¹) * (X.map σ)ᵀ * B := by
        rw [Matrix.mul_nonsing_inv _ hB]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem formAdjHom_trace (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (X : Matrix (Fin n) (Fin n) K) : trace (formAdjHom σ B X) = σ (trace X) := by
  rw [formAdjHom_apply, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hB, Matrix.one_mul,
    Matrix.trace_transpose]
  exact (AddMonoidHom.map_trace (σ : K →+ K) X).symm

theorem formAdjHom_scalar (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (c : K) : formAdjHom σ B (Matrix.scalar (Fin n) c) = Matrix.scalar (Fin n) (σ c) := by
  rw [formAdjHom_apply, show (Matrix.scalar (Fin n) c).map σ = Matrix.scalar (Fin n) (σ c) by
    ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h],
    show (Matrix.scalar (Fin n) (σ c))ᵀ = Matrix.scalar (Fin n) (σ c) by
      simp [Matrix.scalar_apply], Matrix.mul_assoc,
    (Matrix.scalar_commute _ (fun r => Commute.all _ r) B).eq, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]

/-- The form adjoint is an involution when `(B^σ)ᵀ = ε B` with `ε² = 1` and `σ² = id`. -/
theorem formAdjHom_inv (σ : K →+* K) (hσσ : ∀ c, σ (σ c) = c) (B : Matrix (Fin n) (Fin n) K)
    (hB : IsUnit B.det) (ε : K) (hε : ε * ε = 1) (hBT : (B.map σ)ᵀ = ε • B)
    (X : Matrix (Fin n) (Fin n) K) : formAdjHom σ B (formAdjHom σ B X) = X := by
  have hct : ∀ A C : Matrix (Fin n) (Fin n) K, ((A * C).map σ)ᵀ = (C.map σ)ᵀ * (A.map σ)ᵀ :=
    fun A C => by rw [Matrix.map_mul, Matrix.transpose_mul]
  have hcc : ∀ A : Matrix (Fin n) (Fin n) K, (((A.map σ)ᵀ).map σ)ᵀ = A := fun A => by
    ext i j; simp [hσσ]
  have hBi : ((B⁻¹).map σ)ᵀ * B = ε • 1 := by
    have h1 := hct B B⁻¹
    rw [Matrix.mul_nonsing_inv _ hB, Matrix.map_one _ (map_zero σ) (map_one σ),
      Matrix.transpose_one, hBT] at h1
    -- `1 = (B⁻¹^σ)ᵀ (ε B)`
    have h2 : ((B⁻¹).map σ)ᵀ * B = ε • (((B⁻¹).map σ)ᵀ * (ε • B)) := by
      rw [Matrix.mul_smul, smul_smul, hε, one_smul]
    rw [h2, ← h1]
  simp only [formAdjHom_apply]
  rw [hct, hct, hcc, hBT, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hBi,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hB, Matrix.one_mul, smul_smul, hε, one_smul]

end GroupIso.Classical.P6bOddImg
