import GroupIso.ThreeTensor.Alg3.W20Ax.OWit3
import GroupIso.ThreeTensor.Alg3.W15Ax.OCube
import GroupIso.ThreeTensor.Alg3.W18Ax.SpSetup

/-!
# Cubes of `Ω(Q)` in one twist class, characteristic three

`cubic_witness_orthogonal_three`: for `D = Ω(Q)` (`n ≥ 64`, Witt index `≥ 32`) over a finite field
`K` of characteristic `3`, as the one-factor product `KProd K ns Fm`, and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

This is the orthogonal case of `cubic:ternary-pure-powers` ("For `p = 3` ... Use the actual
invariant-tensor submodule `Γ³V = (V^{⊗3})^{S_3}` and the image of the alternating insertion
`Λ³V ↪ V^{⊗3}` ... These submodules again give both required embeddings"). Proof: the standard
coordinates of `GroupIso.W15Ax.cubic_witness_orthogonal` (`exists_stdCoordsO`, `slot_om`,
`exists_oG_untwist`) need only `2 ≠ 0`, so in characteristic three as well `T` is the pure cube of
matrices `φ(g)` that are isometries of the standard symmetric form and run over the commutators of
isometries; the natural module is the slot `V^{[b]}` and its Frobenius twist (entrywise cubes) the
slot `V^{[b+1]}`; `witness_om3` gives the witness (`Γ³V` for the type `ω₁ + ω₂`, the alternating
tensors for the type `ω₃`). No weights are used, so this holds over `F_3` as well. All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax GroupIso.W11Ax
  GroupIso.W15Ax GroupIso.W18Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

section Reps

variable {G : Type*} [Group G] {m k : ℕ}

/-- The representation `v ↦ φ(g) v` of a multiplicative `φ` on the orthogonal letters. -/
def natRepO (φ : G → Matrix (OL m k) (OL m k) K) (h1 : φ 1 = 1)
    (hmul : ∀ g h, φ (g * h) = φ g * φ h) : Representation K G (OL m k → K) where
  toFun g := Matrix.mulVecLin (φ g)
  map_one' := by rw [h1, Matrix.mulVecLin_one]; rfl
  map_mul' g h := by rw [hmul, Matrix.mulVecLin_mul]; rfl

omit [Fintype K] [CharP K p] in
theorem frob_map_oneO {L : Type*} [DecidableEq L] : (1 : Matrix L L K).map (· ^ p) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, (Fact.out : p.Prime).ne_zero]

end Reps

/-- **Cubes of `Ω(Q)` in one twist class, characteristic three** (`cubic:socle-witness`, `cubic:ternary-pure-powers`, `cubic:finite-restriction`, for the orthogonal groups and `p = 3`). Let `D = Ω(Q)` (`n ≥ 64`,
Witt index `≥ 32`) over a finite field `K` of characteristic `3`, as the one-factor product
`KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual
modules whose exponents are congruent modulo the twist period `[K : F_p]`. If a simple subquotient
`N/P` of `T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a
simple subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at
most two or is isomorphic to `N/P`. -/
theorem cubic_witness_orthogonal_three (hp : p = 3) {Q : QuadraticForm K (Fin n → K)}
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
    rw [hp] at this
    norm_num at this
  have h3 : (3 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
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
  -- the Frobenius twist of the natural module
  have hφ1 : φ 1 = 1 := by
    change R' * W13Ax.twM (p := p) b (((1 : D) 0).1 : Matrix (Fin n) (Fin n) K) * R = 1
    have h1 : (((1 : D) 0).1 : Matrix (Fin n) (Fin n) K) = 1 := rfl
    rw [h1, show W13Ax.twM (p := p) b (1 : Matrix (Fin n) (Fin n) K) = 1 from
      (iterateFrobenius K p b).mapMatrix.map_one, Matrix.mul_one, hR'R]
  have hφmul : ∀ g h : D, φ (g * h) = φ g * φ h := by
    intro g h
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
  let σ₁ : Representation K D (OL 32 k → K) :=
    natRepO (fun g => (φ g).map (· ^ p)) (by rw [hφ1]; exact frob_map_oneO)
      (fun g h => by simp only [hφmul, frob_map_mul])
  have hDeg₁ : ∀ N P, IsSimpleSubquot ρT N P → TypD ρT σ₁ N P → OccursDeg2 (p := p) ρT N P := by
    rintro N P hs ⟨N', P', hs', hi'⟩
    apply occursDeg2_of_slot ρT ((0 : Fin 1), b + 1, false) hs
    let f : (OL 32 k → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin (R.map (· ^ p))
    have hf : ∀ g, ∀ v ∈ N', f (σ₁ g v) =
        sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n)) p
          ((0 : Fin 1), b + 1, false) g (f v) := by
      intro g v _
      rw [sRep_orthogonal]
      change R.map (· ^ p) *ᵥ ((φ g).map (· ^ p) *ᵥ v) =
        ((twistDualHom p n (b + 1) false (g 0).1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          (R.map (· ^ p) *ᵥ v)
      rw [W16Ax.twistDualHom_succ]
      change R.map (· ^ p) *ᵥ ((φ g).map (· ^ p) *ᵥ v) =
        (W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)).map (· ^ p) *ᵥ
          (R.map (· ^ p) *ᵥ v)
      have key : R.map (· ^ p) * (φ g).map (· ^ p) =
          (W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)).map (· ^ p) *
            R.map (· ^ p) := by
        change R.map (· ^ p) * (R' * W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) *
          R).map (· ^ p) = _
        rw [frob_map_mul, frob_map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← frob_map_mul R R', hRR', frob_map_oneO, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key]
    have hker : ∀ v ∈ N', f v = 0 → v ∈ P' := fun v _ h0 => by
      have : v = R'.map (· ^ p) *ᵥ (R.map (· ^ p) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← frob_map_mul, hR'R, frob_map_oneO, Matrix.one_mulVec]
      have h0' : R.map (· ^ p) *ᵥ v = 0 := h0
      rw [this, h0', Matrix.mulVec_zero]; exact P'.zero_mem
    obtain ⟨hs2, hi2⟩ := sq_map f hs' hf hker
    exact ⟨_, _, hs2, subquotIso_trans hs.invN hs'.invN hi' hi2⟩
  exact witness_om3 h3 (by norm_num) hd ρT σ σ₁ e φ he hO hsurj (fun g v => rfl)
    (fun g v => by
      show (φ g).map (· ^ p) *ᵥ v = (φ g).map (· ^ 3) *ᵥ v
      rw [hp])
    (OccursDeg2 (p := p) ρT) hDeg hDeg₁ hs hnd

end GroupIso.W20Ax
