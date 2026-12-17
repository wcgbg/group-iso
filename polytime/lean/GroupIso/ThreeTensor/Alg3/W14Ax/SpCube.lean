import GroupIso.ThreeTensor.Alg3.W14Ax.SpCoords

/-!
# Cubes of `Sp(J)` in one twist class, characteristic `p > 3`

`cubic_witness_symplectic`: for `D = Sp(J)` (`n ≥ 64`) over a finite field `K` of characteristic
`p > 3`, as the one-factor product `KProd K ns Fm`, and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

This is the symplectic case of the highest-weight construction of `cubic:detection` for `p > 3`. Proof:

* each slot is, up to a fixed change of coordinates, the twist `g^{[b]}` of the natural module
  (`slot_sp`; the dual slots through the twisted form `J^{[b]}`, `cubic:highest-weight-setup`), and the
  twists run over `Sp(J^{[b]})` (`exists_sp_untwist`);
* in a symplectic basis of `J^{[b]}` (`exists_stdCoords`) and the tensor basis, `T` is the pure cube
  of the standard `Sp_{2m}`, and the natural module of `Sp_{2m}` is the slot `V^{[b]}`;
* `witness_sp` (`Witness.lean`): the contraction kernels of the four position summands are the
  witnesses.

All proved.
-/

namespace GroupIso.W14Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W13Ax GroupIso.W12Ax GroupIso.W11Ax
  Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fintype K] in
theorem sRep_symplectic {J : Matrix (Fin n) (Fin n) K} (s : Slot 1)
    (g : KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.symplectic J : ClForm K n))) :
    sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s g =
      Matrix.mulVecLin ((twistDualHom p n s.2.1 s.2.2 (g 0).1 : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
  obtain ⟨i, r, d⟩ := s
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply LinearMap.ext
  intro v
  simp only [sRep, basicRep, matRep_apply, Matrix.mulVecLin_apply, MonoidHom.comp_apply]
  rfl

/-- **Cubes of `Sp(J)` in one twist class, characteristic `p > 3`** (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`, for the symplectic groups and `p > 3`). Let `D = Sp(J)` (`n ≥ 64`)
over a finite field `K` of characteristic `p > 3`, as the one-factor product `KProd K ns Fm`, and
let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual modules whose exponents
are congruent modulo the twist period `[K : F_p]`. If a simple subquotient `N/P` of `T` does not
occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple subquotient
isomorphic to `N/P` and every simple subquotient of which occurs in degree at most two or is
isomorphic to `N/P`. -/
theorem cubic_witness_symplectic (hp : 3 < p) {J : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.symplectic J).Valid) (hS : (ClForm.symplectic J).Stable) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.symplectic J : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.symplectic J : ClForm K n)]) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  intro ρT N P hs hnd
  classical
  have hper : Cited.twistPeriod p (ClForm.symplectic J : ClForm K n) =
      Nat.log p (Fintype.card K) := rfl
  rw [hper] at h₁₂ h₁₃
  set b := s₁.2.1
  let D := KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.symplectic J : ClForm K n))
  obtain ⟨A₁, A₁', hA₁, hA₁', hg₁⟩ := slot_sp (p := p) hV b s₁.2.1 s₁.2.2 (Nat.ModEq.refl _)
  obtain ⟨A₂, A₂', hA₂, hA₂', hg₂⟩ := slot_sp (p := p) hV b s₂.2.1 s₂.2.2 h₁₂.symm
  obtain ⟨A₃, A₃', hA₃, hA₃', hg₃⟩ := slot_sp (p := p) hV b s₃.2.1 s₃.2.2 h₁₃.symm
  obtain ⟨hJbT, hJbd, hJbu⟩ := twJ_valid (p := p) hV b
  obtain ⟨m, R, R', hn, hRR', hR'R, hRJ⟩ := exists_stdCoords hJbT hJbd hJbu
  have hm : 4 ≤ m := by have := hS.1; omega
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
  -- the slots in standard coordinates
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
  -- the coordinates of the cube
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
  have he : ∀ g x, e (ρT g x) = kr (φ g) (φ g) (φ g) *ᵥ e x := by
    intro g x
    have hρ : ρT g = TensorProduct.map (Matrix.mulVecLin (B₁ * φ g * C₁))
        (TensorProduct.map (Matrix.mulVecLin (B₂ * φ g * C₂))
          (Matrix.mulVecLin (B₃ * φ g * C₃))) := by
      simp only [ρT, cubeRep, Representation.tprod_apply, sRep_symplectic, hM₁, hM₂, hM₃]
    change Kb *ᵥ ((basisT n K).equivFun (ρT g x)) =
      kr (φ g) (φ g) (φ g) *ᵥ (Kb *ᵥ (basisT n K).equivFun x)
    rw [hρ, basisT_equivariant3]
    simp only [act3, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, kr]
    congr 1
    simp only [Kb, ← Matrix.mul_kronecker_mul, hCM B₁ C₁ hB₁, hCM B₂ C₂ hB₂, hCM B₃ C₃ hB₃]
  -- the natural module in standard coordinates
  let σ : Representation K D (Lt m → K) :=
    { toFun := fun g => Matrix.mulVecLin (φ g)
      map_one' := by
        have : φ 1 = 1 := by
          change R' * twM (p := p) b (((1 : D) 0).1 : Matrix (Fin n) (Fin n) K) * R = 1
          have h1 : (((1 : D) 0).1 : Matrix (Fin n) (Fin n) K) = 1 := rfl
          rw [h1, show twM (p := p) b (1 : Matrix (Fin n) (Fin n) K) = 1 from
            (iterateFrobenius K p b).mapMatrix.map_one, Matrix.mul_one, hR'R]
        simp only [this, Matrix.mulVecLin_one]
        rfl
      map_mul' := fun g h => by
        have : φ (g * h) = φ g * φ h := by
          change R' * twM (p := p) b (((g * h) 0).1 : Matrix (Fin n) (Fin n) K) * R =
            (R' * twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * R) *
              (R' * twM (p := p) b ((h 0).1 : Matrix (Fin n) (Fin n) K) * R)
          have h1 : (((g * h) 0).1 : Matrix (Fin n) (Fin n) K) =
              ((g 0).1 : Matrix (Fin n) (Fin n) K) * (h 0).1 := rfl
          rw [h1, twM_mul]
          calc R' * (twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) *
                twM (p := p) b ((h 0).1 : Matrix (Fin n) (Fin n) K)) * R =
              R' * twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * (R * R') *
                twM (p := p) b ((h 0).1 : Matrix (Fin n) (Fin n) K) * R := by
                rw [hRR', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        simp only [this, Matrix.mulVecLin_mul]
        rfl }
  have hDeg : ∀ N P, IsSimpleSubquot ρT N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρT N P σ N' P') →
        OccursDeg2 (p := p) ρT N P := by
    rintro N P hs ⟨N', P', hs', hi'⟩
    apply occursDeg2_of_slot ρT ((0 : Fin 1), b, false) hs
    let f : (Lt m → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin R
    have hf : ∀ g, ∀ v ∈ N', f (σ g v) =
        sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p
          ((0 : Fin 1), b, false) g (f v) := by
      intro g v _
      rw [sRep_symplectic]
      change R *ᵥ (φ g *ᵥ v) = ((twistHom p n b (g 0).1 : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ (R *ᵥ v)
      rw [twistHom_coe, htw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc R * φ g = R * φ g * (R' * R) := by rw [hR'R, Matrix.mul_one]
        _ = R * φ g * R' * R := by simp only [Matrix.mul_assoc]
    have hker : ∀ v ∈ N', f v = 0 → v ∈ P' := fun v _ h0 => by
      have : v = R' *ᵥ (R *ᵥ v) := by rw [Matrix.mulVec_mulVec, hR'R, Matrix.one_mulVec]
      have h0' : R *ᵥ v = 0 := h0
      rw [this, h0', Matrix.mulVec_zero]; exact P'.zero_mem
    obtain ⟨hs2, hi2⟩ := sq_map f hs' hf hker
    exact ⟨_, _, hs2, subquotIso_trans hs.invN hs'.invN hi' hi2⟩
  exact witness_sp hp hm ρT σ e φ he hsp hsurj (fun g v => rfl) (OccursDeg2 (p := p) ρT) hDeg
    hs hnd

end GroupIso.W14Ax
