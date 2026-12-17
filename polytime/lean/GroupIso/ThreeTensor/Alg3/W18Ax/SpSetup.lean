import GroupIso.ThreeTensor.Alg3.W14Ax.SpCube
import GroupIso.ThreeTensor.Alg3.W16Ax.Linear3
import GroupIso.ThreeTensor.Alg3.W18Ax.Cls

/-!
# Standard coordinates for the cubes of `Sp(J)` in one twist class

`sp_setup`: for `D = Sp(J)` (`n ≥ 64`) over a finite field `K` and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent
modulo `[K : F_p]`, there are a symplectic basis `R` of `J^{[b]}` (`b` the exponent of the first
slot) and coordinates `e` of `T` in which `T` is the pure cube `φ(g) ⊗ φ(g) ⊗ φ(g)` of matrices
`φ(g) = R⁻¹ g^{[b]} R` running over the standard `Sp_{2m}(K)`. This is the argument of
`GroupIso.W14Ax.cubic_witness_symplectic` (`W14Ax/SpCube.lean`, the dual slots identified with the
natural ones through the twisted form, `cubic:highest-weight-setup`), which needs no hypothesis on the
characteristic; it is restated here so that the cases `p = 2, 3` can use it. The file also gives
the natural module and its Frobenius twist through `φ` (`natRepL`), and their simple
subquotients occur in degree at most two (`occurs_nat`, `occurs_frob`).
-/

namespace GroupIso.W18Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W13Ax GroupIso.W12Ax GroupIso.W11Ax
  GroupIso.W14Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- The one-factor symplectic group. -/
abbrev SpD (K : Type) [Field K] [Fintype K] (n : ℕ) (J : Matrix (Fin n) (Fin n) K) :=
  KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.symplectic J : ClForm K n))

/-- **Standard coordinates for the symplectic cube.** -/
theorem sp_setup {J : Matrix (Fin n) (Fin n) K} (hV : (ClForm.symplectic J).Valid)
    (hS : (ClForm.symplectic J).Stable) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.symplectic J : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.symplectic J : ClForm K n)]) :
    ∃ (m : ℕ) (R : Matrix (Fin n) (Lt m) K) (R' : Matrix (Lt m) (Fin n) K)
      (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K] (I3 (Lt m) → K))
      (φ : SpD K n J → Matrix (Lt m) (Lt m) K),
      32 ≤ m ∧ R * R' = 1 ∧ R' * R = 1 ∧
      (∀ g : SpD K n J, twM (p := p) s₁.2.1 ((g 0).1 : Matrix (Fin n) (Fin n) K) =
        R * φ g * R') ∧
      (∀ g : SpD K n J, φ g = R' * twM (p := p) s₁.2.1 ((g 0).1 : Matrix (Fin n) (Fin n) K) * R) ∧
      (∀ g, IsSp (φ g)) ∧ (∀ h, IsSp h → ∃ g, φ g = h) ∧
      ∀ g x, e (cubeRep
        (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₁)
        (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₂)
        (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₃)
        g x) = kr (φ g) (φ g) (φ g) *ᵥ e x := by
  classical
  have hper : Cited.twistPeriod p (ClForm.symplectic J : ClForm K n) =
      Nat.log p (Fintype.card K) := rfl
  rw [hper] at h₁₂ h₁₃
  set b := s₁.2.1
  let D := SpD K n J
  obtain ⟨A₁, A₁', hA₁, hA₁', hg₁⟩ := slot_sp (p := p) hV b s₁.2.1 s₁.2.2 (Nat.ModEq.refl _)
  obtain ⟨A₂, A₂', hA₂, hA₂', hg₂⟩ := slot_sp (p := p) hV b s₂.2.1 s₂.2.2 h₁₂.symm
  obtain ⟨A₃, A₃', hA₃, hA₃', hg₃⟩ := slot_sp (p := p) hV b s₃.2.1 s₃.2.2 h₁₃.symm
  obtain ⟨hJbT, hJbd, hJbu⟩ := twJ_valid (p := p) hV b
  obtain ⟨m, R, R', hn, hRR', hR'R, hRJ⟩ := exists_stdCoords hJbT hJbd hJbu
  have hm : 32 ≤ m := by have := hS.1; omega
  set Jb := twM (p := p) b J with hJb
  let φ : D → Matrix (Lt m) (Lt m) K := fun g => R' * twM (p := p) b ((g 0).1 :
    Matrix (Fin n) (Fin n) K) * R
  have htw : ∀ g : D, twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) = R * φ g * R' := by
    intro g
    calc twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) =
        (R * R') * twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * (R * R') := by
          rw [hRR', Matrix.one_mul, Matrix.mul_one]
      _ = R * φ g * R' := by simp only [φ, Matrix.mul_assoc]
  have hJb' : R'ᵀ * Jm * R' = Jb := by
    calc R'ᵀ * Jm * R' = (R * R')ᵀ * Jb * (R * R') := by
          rw [← hRJ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jb := by rw [hRR', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hsp : ∀ g : D, IsSp (φ g) := by
    intro g
    set k := twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)
    have hk : kᵀ * Jb * k = Jb := twM_sp (p := p) (spG_iff.1 (g 0).2) b
    change (R' * k * R)ᵀ * Jm * (R' * k * R) = Jm
    calc (R' * k * R)ᵀ * Jm * (R' * k * R) = Rᵀ * (kᵀ * (R'ᵀ * Jm * R') * k) * R := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * Jb * R := by rw [hJb', hk]
      _ = Jm := hRJ
  have hsurj : ∀ h, IsSp h → ∃ g : D, φ g = h := by
    intro h hh
    have hh' : hᵀ * Jm * h = Jm := hh
    have hRt : Rᵀ * R'ᵀ = 1 := by rw [← Matrix.transpose_mul, hR'R, Matrix.transpose_one]
    have hk : (R * h * R')ᵀ * Jb * (R * h * R') = Jb := by
      calc (R * h * R')ᵀ * Jb * (R * h * R') =
          (R'ᵀ * hᵀ * (Rᵀ * R'ᵀ)) * Jm * ((R' * R) * h * R') := by
            rw [← hJb']; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = R'ᵀ * (hᵀ * Jm * h) * R' := by
            rw [hRt, hR'R]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = Jb := by rw [hh', hJb']
    obtain ⟨g₀, hg₀, htw₀⟩ := exists_sp_untwist (p := p) hV b hk
    refine ⟨fun _ => ⟨g₀, hg₀⟩, ?_⟩
    change R' * twM (p := p) b (g₀ : Matrix (Fin n) (Fin n) K) * R = h
    rw [htw₀]
    calc R' * (R * h * R') * R = (R' * R) * h * (R' * R) := by simp only [Matrix.mul_assoc]
      _ = h := by rw [hR'R, Matrix.one_mul, Matrix.mul_one]
  have hslot : ∀ (A A' : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool), A * A' = 1 → A' * A = 1 →
      (∀ g : GL (Fin n) K, g ∈ spG J → ((twistDualHom p n r d g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = A * twM (p := p) b g * A') →
      (R' * A') * (A * R) = 1 ∧ (A * R) * (R' * A') = 1 ∧ ∀ g : D,
        ((twistDualHom p n r d (g 0).1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (A * R) * φ g * (R' * A') := by
    intro A A' r d hAA hA'A hg
    refine ⟨?_, ?_, fun g => ?_⟩
    · calc (R' * A') * (A * R) = R' * (A' * A) * R := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hA'A, Matrix.mul_one, hR'R]
    · calc (A * R) * (R' * A') = A * (R * R') * A' := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRR', Matrix.mul_one, hAA]
    · rw [hg _ (g 0).2, htw]; simp only [Matrix.mul_assoc]
  obtain ⟨hB₁, hB₁', hM₁⟩ := hslot A₁ A₁' _ _ hA₁ hA₁' hg₁
  obtain ⟨hB₂, hB₂', hM₂⟩ := hslot A₂ A₂' _ _ hA₂ hA₂' hg₂
  obtain ⟨hB₃, hB₃', hM₃⟩ := hslot A₃ A₃' _ _ hA₃ hA₃' hg₃
  set B₁ := A₁ * R
  set B₂ := A₂ * R
  set B₃ := A₃ * R
  set C₁ := R' * A₁'
  set C₂ := R' * A₂'
  set C₃ := R' * A₃'
  have hCM : ∀ (B : Matrix (Fin n) (Lt m) K) (C : Matrix (Lt m) (Fin n) K), C * B = 1 →
      ∀ g : D, C * (B * φ g * C) = φ g * C := by
    intro B C hCB g
    calc C * (B * φ g * C) = (C * B) * φ g * C := by simp only [Matrix.mul_assoc]
      _ = φ g * C := by rw [hCB, Matrix.one_mul]
  set Kb : Matrix (I3 (Lt m)) (Fin n × Fin n × Fin n) K := C₁ ⊗ₖ (C₂ ⊗ₖ C₃)
  set Kb' : Matrix (Fin n × Fin n × Fin n) (I3 (Lt m)) K := B₁ ⊗ₖ (B₂ ⊗ₖ B₃)
  have hKK' : Kb * Kb' = 1 := by
    simp only [Kb, Kb', ← Matrix.mul_kronecker_mul, hB₁, hB₂, hB₃, Matrix.one_kronecker_one]
  have hK'K : Kb' * Kb = 1 := by
    simp only [Kb, Kb', ← Matrix.mul_kronecker_mul, hB₁', hB₂', hB₃', Matrix.one_kronecker_one]
  let c : (Fin n × Fin n × Fin n → K) ≃ₗ[K] (I3 (Lt m) → K) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin Kb) (Matrix.mulVecLin Kb')
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hKK'])
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hK'K])
  let e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K] (I3 (Lt m) → K) :=
    (basisT n K).equivFun.trans c
  refine ⟨m, R, R', e, φ, hm, hRR', hR'R, htw, fun g => rfl, hsp, hsurj, fun g x => ?_⟩
  have hρ : cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₃)
      g = TensorProduct.map (Matrix.mulVecLin (B₁ * φ g * C₁))
        (TensorProduct.map (Matrix.mulVecLin (B₂ * φ g * C₂))
          (Matrix.mulVecLin (B₃ * φ g * C₃))) := by
    simp only [cubeRep, Representation.tprod_apply, sRep_symplectic, hM₁, hM₂, hM₃]
  change Kb *ᵥ ((basisT n K).equivFun (_)) =
    kr (φ g) (φ g) (φ g) *ᵥ (Kb *ᵥ (basisT n K).equivFun x)
  rw [hρ, basisT_equivariant3]
  simp only [act3, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, W14Ax.kr]
  congr 1
  simp only [Kb, ← Matrix.mul_kronecker_mul, hCM B₁ C₁ hB₁, hCM B₂ C₂ hB₂, hCM B₃ C₃ hB₃]

/-! ## The natural module and its Frobenius twist in standard coordinates -/

section Reps

variable {G : Type*} [Group G] {m : ℕ}

/-- The representation `v ↦ φ(g) v` of a multiplicative `φ`. -/
def natRepL (φ : G → Matrix (Lt m) (Lt m) K) (h1 : φ 1 = 1) (hmul : ∀ g h, φ (g * h) = φ g * φ h) :
    Representation K G (Lt m → K) where
  toFun g := Matrix.mulVecLin (φ g)
  map_one' := by rw [h1, Matrix.mulVecLin_one]; rfl
  map_mul' g h := by rw [hmul, Matrix.mulVecLin_mul]; rfl

omit [Fintype K] in
theorem natRepL_apply (φ : G → Matrix (Lt m) (Lt m) K) (h1 : φ 1 = 1)
    (hmul : ∀ g h, φ (g * h) = φ g * φ h) (g : G) (v : Lt m → K) :
    natRepL φ h1 hmul g v = φ g *ᵥ v := rfl

omit [Fintype K] [CharP K p] in
theorem frob_map_one : (1 : Matrix (Lt m) (Lt m) K).map (· ^ p) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, (Fact.out : p.Prime).ne_zero]

omit [Fintype K] in
theorem frob_map_mul {L₁ L₂ L₃ : Type*} [Fintype L₂] (A : Matrix L₁ L₂ K) (B : Matrix L₂ L₃ K) :
    (A * B).map (· ^ p) = A.map (· ^ p) * B.map (· ^ p) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  have := map_sum (frobenius K p) (fun k => A i k * B k j) Finset.univ
  rw [frobenius_def] at this
  rw [this]
  simp only [frobenius_def, mul_pow]

/-- **A simple subquotient of a module with an injective intertwiner into a slot occurs in degree
at most two.** -/
theorem occurs_of_intertwiner {J : Matrix (Fin n) (Fin n) K} {W : Type} [AddCommGroup W]
    [Module K W] (ρ : Representation K (SpD K n J) W) (σ : Representation K (SpD K n J) (Lt m → K))
    (s : Slot 1) (f : (Lt m → K) →ₗ[K] (Fin n → K)) (finv : (Fin n → K) →ₗ[K] (Lt m → K))
    (hinv : ∀ v, finv (f v) = v)
    (hf : ∀ g v, f (σ g v) =
      sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s g
        (f v))
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (h : TypD ρ σ N P) :
    OccursDeg2 (p := p) ρ N P := by
  obtain ⟨N', P', hs', hi'⟩ := h
  apply occursDeg2_of_slot ρ s hs
  have hker : ∀ v ∈ N', f v = 0 → v ∈ P' := fun v _ h0 => by
    rw [← hinv v, h0, map_zero]; exact P'.zero_mem
  obtain ⟨hs2, hi2⟩ := sq_map f hs' (fun g v _ => hf g v) hker
  exact ⟨_, _, hs2, subquotIso_trans hs.invN hs'.invN hi' hi2⟩

end Reps

end GroupIso.W18Ax
