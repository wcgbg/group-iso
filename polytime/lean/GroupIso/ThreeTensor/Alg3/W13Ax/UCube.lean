import GroupIso.ThreeTensor.Alg3.W13Ax.UTransfer
import GroupIso.ThreeTensor.Alg3.W13Ax.USpan
import GroupIso.ThreeTensor.Alg3.W12Ax.MLinear

/-!
# Cubes of `SU_n(K)` in one twist class, characteristic `p > 3`

`cubic_witness_unitary`: for `D = SU(σ, H)` (`n ≥ 64`) over a finite field `K` of characteristic
`p > 3`, as the one-factor product `KProd K ns Fm`, and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent modulo the twist period
`f = [K : F_p] / 2`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

This is the unitary case of the highest-weight construction of `cubic:detection`, for `p > 3`, with the finite restriction of `cubic:finite-restriction`. Proof:

* normalization of the exponents (`cubic:finite-restriction`): with `σ = Frob^f` and
  `V^{[a+f]} ≅ (V^{[a]})^*` through the Hermitian form (`slot_conj`), each slot is, up to a fixed
  change of coordinates, `V^{[b]}` or its dual for one base exponent `b`, which is chosen so that at
  most one slot is dual (`exists_base`);
* in the tensor basis, after the change of coordinates and a permutation of the positions, `T` is
  the pure cube or the mixed product `V ⊗ V ⊗ V^*` of the matrices `g^{[b]}`, `g ∈ SU(σ, H)`, which
  run over `SU(σ, H^{[b]})` (`exists_twist_eq`);
* these have the invariant subspaces of `SL_n(K)` (`sl_pres_of_su`, `USpan.lean`), so the
  witnesses for `SL_n(K)` apply (`witness_of_coords`, `UTransfer.lean`: the pure cube is
  semisimple; the mixed product has the contraction kernels of its symmetric and alternating
  halves as witnesses, `cubic:mixed-powers`).

All proved.
-/

namespace GroupIso.W13Ax

open GroupIso.Classical GroupIso.W4SqR GroupIso.W11Ax GroupIso.W12Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-! ## The involution and the twist period -/

/-- For a unitary form, `[K : F_p] = 2 f` and `σ = Frob^f`, `f = [K : F_p] / 2`. -/
theorem unitary_frob {σ : K ≃+* K} (h1 : σ ≠ RingEquiv.refl K) (h2 : ∀ x, σ (σ x) = x) :
    Nat.log p (Fintype.card K) = 2 * (Nat.log p (Fintype.card K) / 2) ∧
      ∀ x, σ x = iterateFrobenius K p (Nat.log p (Fintype.card K) / 2) x := by
  let _ := ZMod.algebra K p
  obtain ⟨⟨m, hm⟩, hσp⟩ := P6bDerTr.invol_eq_pow (p := p) σ h1 h2
  have hcard : Fintype.card K = p ^ Module.finrank (ZMod p) K := by
    rw [@Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hlog : Nat.log p (Fintype.card K) = Module.finrank (ZMod p) K := by
    rw [hcard, Nat.log_pow (Fact.out : p.Prime).one_lt]
  refine ⟨by rw [hlog]; omega, fun x => ?_⟩
  rw [hσp, iterateFrobenius_def, hlog]

/-- Exponents congruent modulo `f` are congruent to `b` or to `b + f` modulo `2 f`. -/
theorem modEq_two_cases {a b f : ℕ} (h : a ≡ b [MOD f]) :
    a ≡ b [MOD 2 * f] ∨ a ≡ b + f [MOD 2 * f] := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 h)
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · left
    refine Nat.modEq_iff_dvd.2 ⟨j, ?_⟩
    push_cast
    linarith
  · right
    refine Nat.modEq_iff_dvd.2 ⟨j + 1, ?_⟩
    push_cast
    linarith

theorem not_modEq_add_half {b f : ℕ} (hf : 0 < f) : ¬(b ≡ b + f [MOD 2 * f]) := by
  intro h
  have := Nat.ModEq.add_left_cancel' b (show b + 0 ≡ b + f [MOD 2 * f] by simpa using h)
  have h4 := Nat.modEq_zero_iff_dvd.1 this.symm
  have := Nat.le_of_dvd hf h4
  omega

/-! ## Frobenius twists of unitary matrices -/

/-- The twist `M ↦ M^{[b]}` of a matrix. -/
noncomputable def twM (b : ℕ) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  M.map (iterateFrobenius K p b)

omit [Fintype K] in
theorem twM_mul (b : ℕ) (M M' : Matrix (Fin n) (Fin n) K) :
    twM (p := p) b (M * M') = twM (p := p) b M * twM (p := p) b M' :=
  (iterateFrobenius K p b).mapMatrix.map_mul M M'

omit [Fintype K] in
theorem twM_ct (σ : K ≃+* K) (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    twM (p := p) b (ct σ M) = ct σ (twM (p := p) b M) := by
  ext i j
  simp only [twM, ct_apply, Matrix.map_apply, iterateFrobenius_def, map_pow]

omit [Fintype K] in
theorem twM_det (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    (twM (p := p) b M).det = iterateFrobenius K p b M.det := by
  change ((iterateFrobenius K p b).mapMatrix M).det = _
  rw [← RingHom.map_det]

omit [Fintype K] in
theorem twistHom_coe (b : ℕ) (g : GL (Fin n) K) :
    ((twistHom p n b g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = twM (p := p) b g := rfl

omit [Fintype K] in
/-- A twisted unitary form is a unitary form. -/
theorem valid_twM {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} (hV : (ClForm.unitary σ H).Valid)
    (b : ℕ) : (ClForm.unitary σ (twM (p := p) b H)).Valid := by
  obtain ⟨h1, h2, h3, h4⟩ := hV
  refine ⟨h1, h2, ?_, ?_⟩
  · change ct σ (twM (p := p) b H) = twM (p := p) b H
    rw [← twM_ct]
    exact congrArg (twM (p := p) b) h3
  · rw [twM_det]
    exact h4.map _

omit [Fintype K] in
/-- Twisted unitary matrices are unitary for the twisted form. -/
theorem unitary_twM {σ : K ≃+* K} {H g : Matrix (Fin n) (Fin n) K} (hg : ct σ g * H * g = H)
    (b : ℕ) : ct σ (twM (p := p) b g) * twM (p := p) b H * twM (p := p) b g = twM (p := p) b H := by
  rw [← twM_ct, ← twM_mul, ← twM_mul, hg]

/-- **Every element of `SU(σ, H^{[b]})` is the twist of an element of `SU(σ, H)`.** -/
theorem exists_twist_eq {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} (b : ℕ)
    {k : Matrix (Fin n) (Fin n) K} (hk : ct σ k * twM (p := p) b H * k = twM (p := p) b H)
    (hd : k.det = 1) : ∃ g : GL (Fin n) K, g ∈ suG σ H ∧ twM (p := p) b g = k := by
  set c := Nat.log p (Fintype.card K) * b - b
  have hinv1 : ∀ x : K, iterateFrobenius K p b (iterateFrobenius K p c x) = x :=
    fun x => frob_inverse b x
  have hinv2 : ∀ x : K, iterateFrobenius K p c (iterateFrobenius K p b x) = x := by
    intro x
    have he := one_le_log (p := p) (K := K)
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
      Nat.add_sub_cancel' (Nat.le_mul_of_pos_left b he), frob_period]
  have hc1 : ∀ M : Matrix (Fin n) (Fin n) K, twM (p := p) b (twM (p := p) c M) = M := by
    intro M; ext i j; simp [twM, hinv1]
  have hc2 : ∀ M : Matrix (Fin n) (Fin n) K, twM (p := p) c (twM (p := p) b M) = M := by
    intro M; ext i j; simp [twM, hinv2]
  have hdet : (twM (p := p) c k).det = 1 := by rw [twM_det, hd, map_one]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (twM (p := p) c k)
    (by rw [hdet]; exact one_ne_zero), ⟨?_, mem_slG_iff.2 hdet⟩, hc1 k⟩
  change ct σ (twM (p := p) c k) * H * twM (p := p) c k = H
  have := congrArg (twM (p := p) c) hk
  rwa [twM_mul, twM_mul, twM_ct, hc2] at this

/-! ## Normalizing a slot -/

omit [Fact p.Prime] [Fintype K] [CharP K p] in
theorem thT_conj {A A' M : Matrix (Fin n) (Fin n) K} (h : A * A' = 1) :
    th true (A * M * A') = A'ᵀ * th true M * Aᵀ := by
  simp only [th, ite_true, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h,
    Matrix.inv_eq_right_inv h, Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fact p.Prime] [Fintype K] [CharP K p] in
theorem th_th {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M.det) (ε : Bool) :
    th true (th ε M) = th (!ε) M := by
  cases ε
  · rfl
  · simp only [th, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
      Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hM, Matrix.transpose_transpose]

omit [Fact p.Prime] [Fintype K] [CharP K p] in
/-- `σ(X) = H^{-t} X^{-t} H^{t}` for `X` unitary for `H`. -/
theorem map_sigma_eq {σ : K ≃+* K} {H X : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det)
    (hX : IsUnit X.det) (hu : ct σ X * H * X = H) :
    X.map σ = (H⁻¹)ᵀ * (X⁻¹)ᵀ * Hᵀ := by
  have hY : ct σ X = H * X⁻¹ * H⁻¹ := by
    calc ct σ X = ct σ X * H * X * X⁻¹ * H⁻¹ := by
          rw [Matrix.mul_assoc (ct σ X * H), Matrix.mul_nonsing_inv _ hX, Matrix.mul_one,
            Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH, Matrix.mul_one]
      _ = H * X⁻¹ * H⁻¹ := by rw [hu]
  have := congrArg Matrix.transpose hY
  rw [ct, Matrix.transpose_transpose] at this
  rw [this, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **A slot in normal form** (`cubic:finite-restriction`). For `g ∈ SU(σ, H)` and an exponent
`r ≡ b (mod f)`, the matrix of `g` on `V^{[r]}` (`d = false`) or its dual (`d = true`) is
`A · θ_ε(g^{[b]}) · A'` for fixed `A A' = 1`, with `ε = d` when `r ≡ b (mod 2f)` and `ε = ¬d`
when `r ≡ b + f (mod 2f)` (as `V^{[b+f]} ≅ (V^{[b]})^*`). -/
theorem slot_conj {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} (hV : (ClForm.unitary σ H).Valid)
    (b r : ℕ) (d : Bool) (hr : r ≡ b [MOD Nat.log p (Fintype.card K) / 2]) :
    ∃ A A' : Matrix (Fin n) (Fin n) K, A * A' = 1 ∧ ∀ g : GL (Fin n) K, g ∈ suG σ H →
      ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        A * th (xor d (decide ¬(r ≡ b [MOD Nat.log p (Fintype.card K)]))) (twM (p := p) b g) *
          A' := by
  obtain ⟨hσ1, hσ2, -, hHdet⟩ := hV
  obtain ⟨he2, hσf⟩ := unitary_frob (p := p) hσ1 hσ2
  set e := Nat.log p (Fintype.card K)
  set f := e / 2
  have hX : ∀ g : GL (Fin n) K, IsUnit (twM (p := p) b (g : Matrix (Fin n) (Fin n) K)).det :=
    fun g => (Matrix.isUnit_iff_isUnit_det _).1 (twistHom p n b g).isUnit
  -- the natural slot (`d = false`)
  have hnat : ∃ A A' : Matrix (Fin n) (Fin n) K, A * A' = 1 ∧ ∀ g : GL (Fin n) K, g ∈ suG σ H →
      ((twistDualHom p n r false g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        A * th (decide ¬(r ≡ b [MOD e])) (twM (p := p) b g) * A' := by
    rcases modEq_two_cases hr with h | h <;> rw [← he2] at h
    · refine ⟨1, 1, Matrix.one_mul 1, fun g _ => ?_⟩
      rw [twistDualHom_eq_of_modEq h, decide_eq_false (not_not.2 h)]
      simp only [Matrix.one_mul, Matrix.mul_one]
      rfl
    · have hne : ¬(r ≡ b [MOD e]) := by
        intro h'
        have hf : 0 < f := by have := one_le_log (p := p) (K := K); omega
        rw [he2] at h h'
        exact not_modEq_add_half hf (h'.symm.trans h)
      set H₀ := twM (p := p) b H
      have hH₀ : IsUnit H₀.det := by rw [twM_det]; exact hHdet.map _
      refine ⟨(H₀⁻¹)ᵀ, H₀ᵀ, ?_, fun g hg => ?_⟩
      · rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hH₀, Matrix.transpose_one]
      rw [twistDualHom_eq_of_modEq h, decide_eq_true hne]
      change twM (p := p) (b + f) (g : Matrix (Fin n) (Fin n) K) = _
      have htw : twM (p := p) (b + f) (g : Matrix (Fin n) (Fin n) K) =
          (twM (p := p) b (g : Matrix (Fin n) (Fin n) K)).map σ := by
        ext i j
        simp only [twM, Matrix.map_apply, hσf, iterateFrobenius_def, ← pow_mul, ← pow_add]
      rw [htw, map_sigma_eq hH₀ (hX g) (unitary_twM hg.1 b)]
      rfl
  obtain ⟨A, A', hAA, hA⟩ := hnat
  cases d with
  | false => exact ⟨A, A', hAA, fun g hg => by simpa using hA g hg⟩
  | true =>
    refine ⟨A'ᵀ, Aᵀ, by rw [← Matrix.transpose_mul, hAA, Matrix.transpose_one],
      fun g hg => ?_⟩
    have h1 := twistDualHom_not (p := p) (K := K) (n := n) r false g
    simp only [Bool.not_false] at h1
    rw [h1, hA g hg]
    change th true _ = _
    rw [thT_conj hAA, th_th (hX g)]
    simp

/-! ## Positions -/

/-- At most one of three booleans holds. -/
def AtMostOne (a b c : Bool) : Prop := (a && b) = false ∧ (a && c) = false ∧ (b && c) = false

theorem atMostOne_or_not : ∀ a b c : Bool, AtMostOne a b c ∨ AtMostOne (!a) (!b) (!c) := by
  unfold AtMostOne; decide

omit [Fact p.Prime] [Fintype K] [CharP K p] in
/-- **Moving the odd position last**: with at most one dual position, a permutation of the
positions turns `θ_{ε₁} X ⊗ θ_{ε₂} X ⊗ θ_{ε₃} X` into the pure cube or the mixed product. -/
theorem exists_perm_form (ε₁ ε₂ ε₃ : Bool) (h : AtMostOne ε₁ ε₂ ε₃) :
    ∃ (π : Idx n ≃ Idx n) (d : Bool), ∀ (X : Matrix (Fin n) (Fin n) K) (f : Idx n → K),
      (kr (th ε₁ X) (th ε₂ X) (th ε₃ X) *ᵥ f) ∘ π = actG d X *ᵥ (f ∘ π) := by
  cases ε₁ <;> cases ε₂ <;> cases ε₃ <;> simp [AtMostOne] at h
  · exact ⟨Equiv.refl _, false, fun X f => rfl⟩
  · exact ⟨Equiv.refl _, true, fun X f => rfl⟩
  · exact ⟨r23 n, true, fun X f => act3_r23 _ _ _ f⟩
  · exact ⟨r1 n, true, fun X f => act3_r1 _ _ _ f⟩

/-! ## The cube in coordinates -/

section Coords

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

omit [Fintype K] in
theorem sRep_unitary (s : Slot 1)
    (g : KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.unitary σ H : ClForm K n))) :
    sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s g =
      Matrix.mulVecLin ((twistDualHom p n s.2.1 s.2.2 (g 0).1 : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
  obtain ⟨i, r, d⟩ := s
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply LinearMap.ext
  intro v
  simp only [sRep, basicRep, matRep_apply, Matrix.mulVecLin_apply, MonoidHom.comp_apply]
  rfl

/-- **The witness from normalized slots.** If the three slots are `A_i θ_{ε_i}(g^{[b]}) A_i'` with
at most one dual position, the conclusion of the socle argument holds for `SU(σ, H)`. -/
theorem witness_of_slots (hp : 3 < p) (hV : (ClForm.unitary σ H).Valid) (hn : 64 ≤ n)
    (s₁ s₂ s₃ : Slot 1) (b : ℕ) (A₁ A₁' A₂ A₂' A₃ A₃' : Matrix (Fin n) (Fin n) K)
    (ε₁ ε₂ ε₃ : Bool) (h₁ : A₁ * A₁' = 1) (h₂ : A₂ * A₂' = 1) (h₃ : A₃ * A₃' = 1)
    (hA₁ : ∀ g : GL (Fin n) K, g ∈ suG σ H → ((twistDualHom p n s₁.2.1 s₁.2.2 g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = A₁ * th ε₁ (twM (p := p) b g) * A₁')
    (hA₂ : ∀ g : GL (Fin n) K, g ∈ suG σ H → ((twistDualHom p n s₂.2.1 s₂.2.2 g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = A₂ * th ε₂ (twM (p := p) b g) * A₂')
    (hA₃ : ∀ g : GL (Fin n) K, g ∈ suG σ H → ((twistDualHom p n s₃.2.1 s₃.2.2 g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = A₃ * th ε₃ (twM (p := p) b g) * A₃')
    (hmost : AtMostOne ε₁ ε₂ ε₃) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  classical
  intro ρT N P hs hnd
  let D := KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.unitary σ H : ClForm K n))
  let φ : D → Matrix (Fin n) (Fin n) K := fun g =>
    twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)
  have h2 : (2 : K) ≠ 0 := by
    have := natCast_ne_zero_of_lt (K := K) (p := p) (k := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have h3 : (3 : K) ≠ 0 := by
    have := natCast_ne_zero_of_lt (K := K) (p := p) (k := 3) (by norm_num) hp
    exact_mod_cast this
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  obtain ⟨π, d, hπ⟩ := exists_perm_form (n := n) (K := K) ε₁ ε₂ ε₃ hmost
  -- the change of coordinates
  have hk1 : kr A₁ A₂ A₃ * kr A₁' A₂' A₃' = 1 := by rw [kr_mul, h₁, h₂, h₃, kr_one]
  have hk2 : kr A₁' A₂' A₃' * kr A₁ A₂ A₃ = 1 := mul_eq_one_comm.1 hk1
  let c : (Idx n → K) ≃ₗ[K] (Idx n → K) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin (kr A₁' A₂' A₃')) (Matrix.mulVecLin (kr A₁ A₂ A₃))
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hk2])
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hk1])
  let e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K] (Idx n → K) :=
    ((basisT n K).equivFun.trans c).trans (LinearEquiv.funCongrLeft K K π)
  have he : ∀ g x, e (ρT g x) = actG d (φ g) *ᵥ e x := by
    intro g x
    have hρ : ρT g = TensorProduct.map (Matrix.mulVecLin (A₁ * th ε₁ (φ g) * A₁'))
        (TensorProduct.map (Matrix.mulVecLin (A₂ * th ε₂ (φ g) * A₂'))
          (Matrix.mulVecLin (A₃ * th ε₃ (φ g) * A₃'))) := by
      simp only [ρT, cubeRep, Representation.tprod_apply, sRep_unitary, φ,
        hA₁ _ (g 0).2, hA₂ _ (g 0).2, hA₃ _ (g 0).2]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply]
    rw [hρ, basisT_equivariant3, act3_eq_kr, ← kr_mul, ← kr_mul]
    change (kr A₁' A₂' A₃' *ᵥ ((kr A₁ A₂ A₃ * kr (th ε₁ (φ g)) (th ε₂ (φ g)) (th ε₃ (φ g)) *
      kr A₁' A₂' A₃') *ᵥ (basisT n K).equivFun x)) ∘ π = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk2, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, hπ]
    rfl
  have hdet : ∀ g : D, (φ g).det = 1 := fun g => det_phi (p := p) b false (g 0).2.2
  have hspan : ∀ Y : Submodule K (Idx n → K), (∀ g, Pres Y (actG d (φ g))) →
      ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → Pres Y (actG d h) := by
    intro Y hY h hh
    refine sl_pres_of_su d (Y := Y) (fun k hk hkd => ?_) h6 (valid_twM hV b) (by omega) h hh
    obtain ⟨g₀, hg₀, rfl⟩ := exists_twist_eq b hk hkd
    exact hY (fun _ => ⟨g₀, hg₀⟩)
  refine witness_of_coords (by omega) (card_ge_five hp) h2 h3 d ρT
    (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p
      ((0 : Fin 1), b, false)) e φ he hdet hspan (fun g v => ?_) (OccursDeg2 (p := p) ρT)
    (fun N P hs h => occursDeg2_of_slot ρT ((0 : Fin 1), b, false) hs h) hs hnd
  rw [sRep_unitary]
  rfl

end Coords

/-- **Cubes of `SU_n(K)` in one twist class, characteristic `p > 3`** (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`, for the unitary groups and `p > 3`). Let `D = SU(σ, H)` (`n ≥ 64`)
over a finite field `K` of characteristic `p > 3`, as the one-factor product `KProd K ns Fm`, and
let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual modules whose exponents
are congruent modulo the twist period `f = [K : F_p] / 2`. If a simple subquotient `N/P` of `T`
does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple
subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at most two
or is isomorphic to `N/P`. -/
theorem cubic_witness_unitary (hp : 3 < p) {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.unitary σ H : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.unitary σ H : ClForm K n)]) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  have hper : Cited.twistPeriod p (ClForm.unitary σ H : ClForm K n) =
      Nat.log p (Fintype.card K) / 2 := rfl
  rw [hper] at h₁₂ h₁₃
  obtain ⟨he2, -⟩ := unitary_frob (p := p) hV.1 hV.2.1
  have hf : 0 < Nat.log p (Fintype.card K) / 2 := by
    have := one_le_log (p := p) (K := K); omega
  have h₁₁ : s₁.2.1 ≡ s₁.2.1 [MOD Nat.log p (Fintype.card K) / 2] := Nat.ModEq.refl _
  rcases atMostOne_or_not
      (xor s₁.2.2 (decide ¬(s₁.2.1 ≡ s₁.2.1 [MOD Nat.log p (Fintype.card K)])))
      (xor s₂.2.2 (decide ¬(s₂.2.1 ≡ s₁.2.1 [MOD Nat.log p (Fintype.card K)])))
      (xor s₃.2.2 (decide ¬(s₃.2.1 ≡ s₁.2.1 [MOD Nat.log p (Fintype.card K)]))) with h | h
  · -- base exponent `s₁.2.1`
    obtain ⟨A₁, A₁', hA₁, hg₁⟩ := slot_conj hV s₁.2.1 s₁.2.1 s₁.2.2 h₁₁
    obtain ⟨A₂, A₂', hA₂, hg₂⟩ := slot_conj hV s₁.2.1 s₂.2.1 s₂.2.2 h₁₂.symm
    obtain ⟨A₃, A₃', hA₃, hg₃⟩ := slot_conj hV s₁.2.1 s₃.2.1 s₃.2.2 h₁₃.symm
    exact witness_of_slots hp hV hS.1 s₁ s₂ s₃ s₁.2.1 A₁ A₁' A₂ A₂' A₃ A₃' _ _ _ hA₁ hA₂ hA₃
      hg₁ hg₂ hg₃ h
  · -- base exponent `s₁.2.1 + f`
    set f := Nat.log p (Fintype.card K) / 2
    have hb : ∀ a, a ≡ s₁.2.1 [MOD f] → a ≡ s₁.2.1 + f [MOD f] := fun a ha =>
      ha.trans (Nat.add_modEq_right).symm
    have hflip : ∀ a (d : Bool), a ≡ s₁.2.1 [MOD f] →
        xor d (decide ¬(a ≡ s₁.2.1 + f [MOD Nat.log p (Fintype.card K)])) =
          !xor d (decide ¬(a ≡ s₁.2.1 [MOD Nat.log p (Fintype.card K)])) := by
      intro a d ha
      rw [he2]
      rcases modEq_two_cases ha with h' | h'
      · have : ¬(a ≡ s₁.2.1 + f [MOD 2 * f]) := fun h'' =>
          not_modEq_add_half hf (h'.symm.trans h'')
        simp [this, h']
      · have : ¬(a ≡ s₁.2.1 [MOD 2 * f]) := fun h'' => not_modEq_add_half hf (h''.symm.trans h')
        simp [this, h']
    obtain ⟨A₁, A₁', hA₁, hg₁⟩ := slot_conj hV (s₁.2.1 + f) s₁.2.1 s₁.2.2 (hb _ h₁₁)
    obtain ⟨A₂, A₂', hA₂, hg₂⟩ := slot_conj hV (s₁.2.1 + f) s₂.2.1 s₂.2.2 (hb _ h₁₂.symm)
    obtain ⟨A₃, A₃', hA₃, hg₃⟩ := slot_conj hV (s₁.2.1 + f) s₃.2.1 s₃.2.2 (hb _ h₁₃.symm)
    rw [hflip _ _ h₁₁] at hg₁
    rw [hflip _ _ h₁₂.symm] at hg₂
    rw [hflip _ _ h₁₃.symm] at hg₃
    exact witness_of_slots hp hV hS.1 s₁ s₂ s₃ (s₁.2.1 + f) A₁ A₁' A₂ A₂' A₃ A₃' _ _ _ hA₁ hA₂
      hA₃ hg₁ hg₂ hg₃ h

end GroupIso.W13Ax
