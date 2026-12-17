import GroupIso.ThreeTensor.Alg3.W15Ax.OCoords

/-!
# Cubes of `Ω(Q)` in one twist class, characteristic `p > 3`

`cubic_witness_orthogonal`: for `D = Ω(Q)` (`n ≥ 64`, Witt index `≥ 32`) over a finite field `K`
of characteristic `p > 3`, as the one-factor product `KProd K ns Fm`, and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

This is the orthogonal case of the highest-weight construction of `cubic:detection` for `p > 3`. Proof:

* each slot is, up to a fixed change of coordinates, the twist `g^{[b]}` of the natural module
  (`slot_om`; the dual slots through the twisted polar form, `cubic:highest-weight-setup`);
* in a standard basis of the twisted polar form (`exists_stdCoordsO`: `32` hyperbolic pairs and
  an orthogonal anisotropic part) and the tensor basis, `T` is the pure cube of matrices `φ(g)`
  that are isometries of the standard form, and every commutator of standard isometries is some
  `φ(g)` (`exists_oG_untwist`: commutators of elements of `O(Q)` lie in `Ω(Q) = [O(Q), O(Q)]`);
* `witness_om` (`OWitness.lean`): the contraction kernels of the four position summands are the
  witnesses.

All proved.
-/

namespace GroupIso.W15Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax GroupIso.W11Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fintype K] in
theorem sRep_orthogonal {Q : QuadraticForm K (Fin n → K)} (s : Slot 1)
    (g : KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.orthogonal Q : ClForm K n))) :
    sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n)) p s g =
      Matrix.mulVecLin ((twistDualHom p n s.2.1 s.2.2 (g 0).1 : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
  obtain ⟨i, r, d⟩ := s
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply LinearMap.ext
  intro v
  simp only [sRep, basicRep, matRep_apply, Matrix.mulVecLin_apply, MonoidHom.comp_apply]
  rfl

/-- **Cubes of `Ω(Q)` in one twist class, characteristic `p > 3`** (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`, for the orthogonal groups and `p > 3`). Let `D = Ω(Q)` (`n ≥ 64`,
Witt index `≥ 32`) over a finite field `K` of characteristic `p > 3`, as the one-factor product
`KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual
modules whose exponents are congruent modulo the twist period `[K : F_p]`. If a simple subquotient
`N/P` of `T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a
simple subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at
most two or is isomorphic to `N/P`. -/
theorem cubic_witness_orthogonal (hp : 3 < p) {Q : QuadraticForm K (Fin n → K)}
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.orthogonal Q : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.orthogonal Q : ClForm K n)]) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  intro ρT N P hs hnd
  classical
  have hpr := (Fact.out : p.Prime)
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hper : Cited.twistPeriod p (ClForm.orthogonal Q : ClForm K n) =
      Nat.log p (Fintype.card K) := rfl
  rw [hper] at h₁₂ h₁₃
  set b := s₁.2.1
  let D := KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.orthogonal Q : ClForm K n))
  have hΩ : ∀ g : D, ((g 0).1 : GL (Fin n) K) ∈ oG Q := fun g =>
    ClForm.derived_le_full (ClForm.orthogonal Q) (g 0).2
  obtain ⟨A₁, A₁', hA₁, hA₁', hg₁⟩ := slot_om (p := p) hV b s₁.2.1 s₁.2.2 (Nat.ModEq.refl _)
  obtain ⟨A₂, A₂', hA₂, hA₂', hg₂⟩ := slot_om (p := p) hV b s₂.2.1 s₂.2.2 h₁₂.symm
  obtain ⟨A₃, A₃', hA₃, hA₃', hg₃⟩ := slot_om (p := p) hV b s₃.2.1 s₃.2.2 h₁₃.symm
  obtain ⟨k, d₀, R₀, R₀', hd₀, hR₀R₀', hR₀'R₀, hR₀G⟩ := exists_stdCoordsO h2 Q hV hS
  -- the twisted coordinates
  set d : Fin k → K := fun z => iterateFrobenius K p b (d₀ z) with hd_def
  have hd : ∀ z, d z ≠ 0 := fun z => (map_ne_zero _).2 (hd₀ z)
  obtain ⟨R, hRdef⟩ : ∃ R, R = twR (p := p) b R₀ := ⟨_, rfl⟩
  obtain ⟨R', hR'def⟩ : ∃ R', R' = twR (p := p) b R₀' := ⟨_, rfl⟩
  obtain ⟨Bb, hBbdef⟩ : ∃ Bb, Bb = W13Ax.twM (p := p) b (polarMat Q) := ⟨_, rfl⟩
  have hRR' : R * R' = 1 := by rw [hRdef, hR'def, ← twR_mul, hR₀R₀', twR_one]
  have hR'R : R' * R = 1 := by rw [hRdef, hR'def, ← twR_mul, hR₀'R₀, twR_one]
  have hRB : Rᵀ * Bb * R = Go d := by
    rw [hRdef, hBbdef, ← twR_eq_twM, ← twR_transpose, ← twR_mul, ← twR_mul, hR₀G, twR_Go]
  let φ : D → Matrix (OL 32 k) (OL 32 k) K := fun g =>
    R' * W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * R
  have htw : ∀ g : D, W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) = R * φ g * R' := by
    intro g
    calc W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) =
        (R * R') * W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * (R * R') := by
          rw [hRR', Matrix.one_mul, Matrix.mul_one]
      _ = R * φ g * R' := by simp only [φ, Matrix.mul_assoc]
  have hB' : R'ᵀ * Go d * R' = Bb := by
    calc R'ᵀ * Go d * R' = (R * R')ᵀ * Bb * (R * R') := by
          rw [← hRB]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Bb := by rw [hRR', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hisom : ∀ g : GL (Fin n) K, g ∈ oG Q →
      (W13Ax.twM (p := p) b (g : Matrix (Fin n) (Fin n) K))ᵀ * Bb *
        W13Ax.twM (p := p) b g = Bb := by
    intro g hg
    rw [hBbdef, ← twR_eq_twM, ← twR_eq_twM, ← twR_transpose, ← twR_mul, ← twR_mul,
      polarMat_isometry Q g hg]
  have hO : ∀ g : D, IsO d (φ g) := by
    intro g
    set kk := W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)
    have hk : kkᵀ * Bb * kk = Bb := hisom _ (hΩ g)
    change (R' * kk * R)ᵀ * Go d * (R' * kk * R) = Go d
    calc (R' * kk * R)ᵀ * Go d * (R' * kk * R) = Rᵀ * (kkᵀ * (R'ᵀ * Go d * R') * kk) * R := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * Bb * R := by rw [hB', hk]
      _ = Go d := hRB
  -- standard isometries come from `O(Q)`
  have hlift : ∀ h h' : Matrix (OL 32 k) (OL 32 k) K, IsO d h → h * h' = 1 →
      ∃ g : GL (Fin n) K, g ∈ oG Q ∧ W13Ax.twM (p := p) b (g : Matrix (Fin n) (Fin n) K) =
        R * h * R' ∧
        W13Ax.twM (p := p) b ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = R * h' * R' := by
    intro h h' hh hhh'
    have hRt : Rᵀ * R'ᵀ = 1 := by rw [← Matrix.transpose_mul, hR'R, Matrix.transpose_one]
    have hk : (R * h * R')ᵀ * Bb * (R * h * R') = Bb := by
      calc (R * h * R')ᵀ * Bb * (R * h * R') =
          (R'ᵀ * hᵀ * (Rᵀ * R'ᵀ)) * Go d * ((R' * R) * h * R') := by
            rw [← hB']; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = R'ᵀ * (hᵀ * Go d * h) * R' := by
            rw [hRt, hR'R]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = Bb := by rw [show hᵀ * Go d * h = Go d from hh, hB']
    obtain ⟨g₀, hg₀, htw₀⟩ := exists_oG_untwist h2 hV b (hBbdef ▸ hk)
    refine ⟨g₀, hg₀, htw₀, ?_⟩
    have e1 : W13Ax.twM (p := p) b (g₀ : Matrix (Fin n) (Fin n) K) *
        W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← W13Ax.twM_mul, ← Units.val_mul, mul_inv_cancel]
      exact (iterateFrobenius K p b).mapMatrix.map_one
    have e2 : (R * h * R') * (R * h' * R') = 1 := by
      calc (R * h * R') * (R * h' * R') = R * (h * ((R' * R) * (h' * R'))) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR'R, Matrix.one_mul, ← Matrix.mul_assoc h h', hhh', Matrix.one_mul, hRR']
    rw [htw₀] at e1
    have e3 := mul_eq_one_comm.1 e1
    calc W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((R * h * R') * (R * h' * R')) := by rw [e2, Matrix.mul_one]
      _ = (W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (R * h * R')) * (R * h' * R') := (Matrix.mul_assoc _ _ _).symm
      _ = R * h' * R' := by rw [e3, Matrix.one_mul]
  have hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (OL 32 k) (OL 32 k) K, IsO d g₁ → IsO d g₂ →
      g₁ * g₁' = 1 → g₂ * g₂' = 1 → ∃ g : D, φ g = g₁ * g₂ * g₁' * g₂' := by
    intro g₁ g₂ g₁' g₂' h₁ h₂ e₁ e₂
    obtain ⟨x₁, hx₁, t₁, t₁'⟩ := hlift g₁ g₁' h₁ e₁
    obtain ⟨x₂, hx₂, t₂, t₂'⟩ := hlift g₂ g₂' h₂ e₂
    have hmem : x₁ * x₂ * x₁⁻¹ * x₂⁻¹ ∈ omegaG Q :=
      Subgroup.commutator_mem_commutator hx₁ hx₂
    refine ⟨fun _ => ⟨x₁ * x₂ * x₁⁻¹ * x₂⁻¹, hmem⟩, ?_⟩
    change R' * W13Ax.twM (p := p) b ((x₁ * x₂ * x₁⁻¹ * x₂⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * R = _
    simp only [Units.val_mul, W13Ax.twM_mul, t₁, t₂, t₁', t₂']
    calc R' * (R * g₁ * R' * (R * g₂ * R') * (R * g₁' * R') * (R * g₂' * R')) * R =
        (R' * R) * g₁ * (R' * R) * g₂ * (R' * R) * g₁' * (R' * R) * g₂' * (R' * R) := by
          simp only [Matrix.mul_assoc]
      _ = g₁ * g₂ * g₁' * g₂' := by
          rw [hR'R]; simp only [Matrix.mul_one, Matrix.one_mul]
  -- the slots in standard coordinates
  have hslot : ∀ (A A' : Matrix (Fin n) (Fin n) K) (r : ℕ) (dd : Bool), A * A' = 1 → A' * A = 1 →
      (∀ g : GL (Fin n) K, g ∈ oG Q → ((twistDualHom p n r dd g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = A * W13Ax.twM (p := p) b g * A') →
      (R' * A') * (A * R) = 1 ∧ (A * R) * (R' * A') = 1 ∧ ∀ g : D,
        ((twistDualHom p n r dd (g 0).1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (A * R) * φ g * (R' * A') := by
    intro A A' r dd hAA hA'A hg
    refine ⟨?_, ?_, fun g => ?_⟩
    · calc (R' * A') * (A * R) = R' * (A' * A) * R := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hA'A, Matrix.mul_one, hR'R]
    · calc (A * R) * (R' * A') = A * (R * R') * A' := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRR', Matrix.mul_one, hAA]
    · rw [hg _ (hΩ g), htw]; simp only [Matrix.mul_assoc]
  obtain ⟨hB₁, hB₁', hM₁⟩ := hslot A₁ A₁' _ _ hA₁ hA₁' hg₁
  obtain ⟨hB₂, hB₂', hM₂⟩ := hslot A₂ A₂' _ _ hA₂ hA₂' hg₂
  obtain ⟨hB₃, hB₃', hM₃⟩ := hslot A₃ A₃' _ _ hA₃ hA₃' hg₃
  set B₁ := A₁ * R
  set B₂ := A₂ * R
  set B₃ := A₃ * R
  set C₁ := R' * A₁'
  set C₂ := R' * A₂'
  set C₃ := R' * A₃'
  have hCM : ∀ (B : Matrix (Fin n) (OL 32 k) K) (C : Matrix (OL 32 k) (Fin n) K), C * B = 1 →
      ∀ g : D, C * (B * φ g * C) = φ g * C := by
    intro B C hCB g
    calc C * (B * φ g * C) = (C * B) * φ g * C := by simp only [Matrix.mul_assoc]
      _ = φ g * C := by rw [hCB, Matrix.one_mul]
  -- the coordinates of the cube
  set Kb : Matrix (W14Ax.I3 (OL 32 k)) (Fin n × Fin n × Fin n) K := C₁ ⊗ₖ (C₂ ⊗ₖ C₃)
  set Kb' : Matrix (Fin n × Fin n × Fin n) (W14Ax.I3 (OL 32 k)) K := B₁ ⊗ₖ (B₂ ⊗ₖ B₃)
  have hKK' : Kb * Kb' = 1 := by
    simp only [Kb, Kb', ← Matrix.mul_kronecker_mul, hB₁, hB₂, hB₃, Matrix.one_kronecker_one]
  have hK'K : Kb' * Kb = 1 := by
    simp only [Kb, Kb', ← Matrix.mul_kronecker_mul, hB₁', hB₂', hB₃', Matrix.one_kronecker_one]
  let c : (Fin n × Fin n × Fin n → K) ≃ₗ[K] (W14Ax.I3 (OL 32 k) → K) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin Kb) (Matrix.mulVecLin Kb')
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hKK'])
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hK'K])
  let e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K] (W14Ax.I3 (OL 32 k) → K) :=
    (basisT n K).equivFun.trans c
  have he : ∀ g x, e (ρT g x) = W14Ax.kr (φ g) (φ g) (φ g) *ᵥ e x := by
    intro g x
    have hρ : ρT g = TensorProduct.map (Matrix.mulVecLin (B₁ * φ g * C₁))
        (TensorProduct.map (Matrix.mulVecLin (B₂ * φ g * C₂))
          (Matrix.mulVecLin (B₃ * φ g * C₃))) := by
      simp only [ρT, cubeRep, Representation.tprod_apply, sRep_orthogonal, hM₁, hM₂, hM₃]
    change Kb *ᵥ ((basisT n K).equivFun (ρT g x)) =
      W14Ax.kr (φ g) (φ g) (φ g) *ᵥ (Kb *ᵥ (basisT n K).equivFun x)
    have hmat : Kb * ((B₁ * φ g * C₁) ⊗ₖ ((B₂ * φ g * C₂) ⊗ₖ (B₃ * φ g * C₃))) =
        (φ g ⊗ₖ (φ g ⊗ₖ φ g)) * Kb := by
      simp only [Kb, ← Matrix.mul_kronecker_mul, hCM B₁ C₁ hB₁, hCM B₂ C₂ hB₂, hCM B₃ C₃ hB₃]
    rw [hρ, basisT_equivariant3]
    simp only [act3, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, W14Ax.kr, hmat]
  -- the natural module in standard coordinates
  let σ : Representation K D (OL 32 k → K) :=
    { toFun := fun g => Matrix.mulVecLin (φ g)
      map_one' := by
        have : φ 1 = 1 := by
          change R' * W13Ax.twM (p := p) b (((1 : D) 0).1 : Matrix (Fin n) (Fin n) K) * R = 1
          have h1 : (((1 : D) 0).1 : Matrix (Fin n) (Fin n) K) = 1 := rfl
          rw [h1, show W13Ax.twM (p := p) b (1 : Matrix (Fin n) (Fin n) K) = 1 from
            (iterateFrobenius K p b).mapMatrix.map_one, Matrix.mul_one, hR'R]
        simp only [this, Matrix.mulVecLin_one]
        rfl
      map_mul' := fun g h => by
        have : φ (g * h) = φ g * φ h := by
          change R' * W13Ax.twM (p := p) b (((g * h) 0).1 : Matrix (Fin n) (Fin n) K) * R =
            (R' * W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * R) *
              (R' * W13Ax.twM (p := p) b ((h 0).1 : Matrix (Fin n) (Fin n) K) * R)
          have h1 : (((g * h) 0).1 : Matrix (Fin n) (Fin n) K) =
              ((g 0).1 : Matrix (Fin n) (Fin n) K) * (h 0).1 := rfl
          rw [h1, W13Ax.twM_mul]
          calc R' * (W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) *
                W13Ax.twM (p := p) b ((h 0).1 : Matrix (Fin n) (Fin n) K)) * R =
              R' * W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * (R * R') *
                W13Ax.twM (p := p) b ((h 0).1 : Matrix (Fin n) (Fin n) K) * R := by
                rw [hRR', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        simp only [this, Matrix.mulVecLin_mul]
        rfl }
  have hDeg : ∀ N P, IsSimpleSubquot ρT N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρT N P σ N' P') →
        OccursDeg2 (p := p) ρT N P := by
    rintro N P hs ⟨N', P', hs', hi'⟩
    apply occursDeg2_of_slot ρT ((0 : Fin 1), b, false) hs
    let f : (OL 32 k → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin R
    have hf : ∀ g, ∀ v ∈ N', f (σ g v) =
        sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n)) p
          ((0 : Fin 1), b, false) g (f v) := by
      intro g v _
      rw [sRep_orthogonal]
      change R *ᵥ (φ g *ᵥ v) = ((twistHom p n b (g 0).1 : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ (R *ᵥ v)
      rw [W13Ax.twistHom_coe, htw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc R * φ g = R * φ g * (R' * R) := by rw [hR'R, Matrix.mul_one]
        _ = R * φ g * R' * R := by simp only [Matrix.mul_assoc]
    have hker : ∀ v ∈ N', f v = 0 → v ∈ P' := fun v _ h0 => by
      have : v = R' *ᵥ (R *ᵥ v) := by rw [Matrix.mulVec_mulVec, hR'R, Matrix.one_mulVec]
      have h0' : R *ᵥ v = 0 := h0
      rw [this, h0', Matrix.mulVec_zero]; exact P'.zero_mem
    obtain ⟨hs2, hi2⟩ := sq_map f hs' hf hker
    exact ⟨_, _, hs2, subquotIso_trans hs.invN hs'.invN hi' hi2⟩
  exact witness_om hp (by norm_num) hd ρT σ e φ he hO hsurj (fun g v => rfl)
    (OccursDeg2 (p := p) ρT) hDeg hs hnd

end GroupIso.W15Ax
