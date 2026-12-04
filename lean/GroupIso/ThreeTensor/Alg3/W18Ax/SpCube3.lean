import GroupIso.ThreeTensor.Alg3.W18Ax.SpSetup
import GroupIso.ThreeTensor.Alg3.W18Ax.SpWit3

/-!
# Cubes of `Sp(J)` in one twist class, characteristic three

`cubic_witness_symplectic_three`: for `D = Sp(J)` (`n ≥ 64`) over a finite field `K` of
characteristic `3`, as the one-factor product `KProd K ns Fm`, and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

This is the symplectic case of `cubic:ternary-pure-powers` ("For `p = 3` ... Use the actual
invariant-tensor submodule `Γ³V = (V^{⊗3})^{S_3}` and the image of the alternating insertion
`Λ³V ↪ V^{⊗3}` ... These submodules again give both required embeddings"). Proof: in standard
coordinates (`sp_setup`) `T` is the pure cube of the standard `Sp_{2m}`; the natural module is the
slot `V^{[b]}` and its Frobenius twist the slot `V^{[b+1]}`; `witness_sp3` gives the witness
(`Γ³V` for the type `ω₁ + ω₂`, the alternating tensors for the type `ω₃`). No weights are used,
so this holds over `F_3` as well.
-/

namespace GroupIso.W18Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W13Ax GroupIso.W12Ax GroupIso.W11Ax
  GroupIso.W14Ax Matrix
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fintype K] in
theorem twM_one (b : ℕ) : twM (p := p) b (1 : Matrix (Fin n) (Fin n) K) = 1 :=
  (iterateFrobenius K p b).mapMatrix.map_one

/-- The natural module and its Frobenius twist through `φ`, and their degree-one occurrence. -/
theorem sp_reps {J : Matrix (Fin n) (Fin n) K} {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K (SpD K n J) W) {m : ℕ} (b : ℕ) (R : Matrix (Fin n) (Lt m) K)
    (R' : Matrix (Lt m) (Fin n) K) (φ : SpD K n J → Matrix (Lt m) (Lt m) K) (hR'R : R' * R = 1)
    (htw : ∀ g : SpD K n J, twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) = R * φ g * R')
    (hφ : ∀ g : SpD K n J, φ g = R' * twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * R) :
    ∃ σ σ₁ : Representation K (SpD K n J) (Lt m → K),
      (∀ g v, σ g v = φ g *ᵥ v) ∧ (∀ g v, σ₁ g v = (φ g).map (· ^ p) *ᵥ v) ∧
      (∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ N P → OccursDeg2 (p := p) ρ N P) ∧
      (∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ₁ N P → OccursDeg2 (p := p) ρ N P) := by
  have h1 : φ 1 = 1 := by
    rw [hφ]
    have : (((1 : SpD K n J) 0).1 : Matrix (Fin n) (Fin n) K) = 1 := rfl
    rw [this, twM_one, Matrix.mul_one, hR'R]
  have hmul : ∀ g h, φ (g * h) = φ g * φ h := by
    intro g h
    have e : (((g * h) 0).1 : Matrix (Fin n) (Fin n) K) =
        ((g 0).1 : Matrix (Fin n) (Fin n) K) * ((h 0).1 : Matrix (Fin n) (Fin n) K) := rfl
    rw [hφ, e, twM_mul, htw, htw]
    calc R' * (R * φ g * R' * (R * φ h * R')) * R =
        (R' * R) * φ g * (R' * R) * φ h * (R' * R) := by simp only [Matrix.mul_assoc]
      _ = φ g * φ h := by rw [hR'R, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  have h1' : (φ 1).map (· ^ p) = 1 := by rw [h1]; exact frob_map_one
  have hmul' : ∀ g h, (φ (g * h)).map (· ^ p) = (φ g).map (· ^ p) * (φ h).map (· ^ p) := by
    intro g h; rw [hmul, frob_map_mul]
  refine ⟨natRepL φ h1 hmul, natRepL (fun g => (φ g).map (· ^ p)) h1' hmul', fun _ _ => rfl,
    fun _ _ => rfl, fun N P hs h => ?_, fun N P hs h => ?_⟩
  · refine occurs_of_intertwiner ρ _ ((0 : Fin 1), b, false) (Matrix.mulVecLin R)
      (Matrix.mulVecLin R') (fun v => by simp [Matrix.mulVec_mulVec, hR'R]) (fun g v => ?_) hs h
    rw [sRep_symplectic]
    change R *ᵥ (φ g *ᵥ v) = ((twistHom p n b (g 0).1 : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ (R *ᵥ v)
    rw [twistHom_coe, htw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc R * φ g = R * φ g * (R' * R) := by rw [hR'R, Matrix.mul_one]
      _ = R * φ g * R' * R := by simp only [Matrix.mul_assoc]
  · refine occurs_of_intertwiner ρ _ ((0 : Fin 1), b + 1, false)
      (Matrix.mulVecLin (R.map (· ^ p))) (Matrix.mulVecLin (R'.map (· ^ p)))
      (fun v => by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← frob_map_mul, hR'R,
          frob_map_one, Matrix.one_mulVec]) (fun g v => ?_) hs h
    rw [sRep_symplectic]
    change R.map (· ^ p) *ᵥ ((φ g).map (· ^ p) *ᵥ v) =
      ((twistDualHom p n (b + 1) false (g 0).1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (R.map (· ^ p) *ᵥ v)
    rw [W16Ax.twistDualHom_succ]
    change R.map (· ^ p) *ᵥ ((φ g).map (· ^ p) *ᵥ v) =
      (twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)).map (· ^ p) *ᵥ (R.map (· ^ p) *ᵥ v)
    rw [htw, frob_map_mul, frob_map_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_assoc _ (R'.map (· ^ p)), ← frob_map_mul R' R, hR'R, frob_map_one,
      Matrix.mul_one]

/-- **Cubes of `Sp(J)` in one twist class, characteristic three** (`cubic:socle-witness`, `cubic:ternary-pure-powers`, `cubic:finite-restriction`, for the symplectic groups and `p = 3`). Let `D = Sp(J)` (`n ≥ 64`)
over a finite field `K` of characteristic `3`, as the one-factor product `KProd K ns Fm`, and let
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual modules whose exponents are
congruent modulo the twist period `[K : F_p]`. If a simple subquotient `N/P` of `T` does not occur
in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple subquotient isomorphic
to `N/P` and every simple subquotient of which occurs in degree at most two or is isomorphic to
`N/P`. -/
theorem cubic_witness_symplectic_three (hp : p = 3) {J : Matrix (Fin n) (Fin n) K}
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
  obtain ⟨m, R, R', e, φ, hm, -, hR'R, htw, hφ, hsp, hsurj, he⟩ := sp_setup hV hS s₁ s₂ s₃ h₁₂ h₁₃
  obtain ⟨σ, σ₁, hσ, hσ₁, hD, hD₁⟩ := sp_reps ρT s₁.2.1 R R' φ hR'R htw hφ
  have h3 : (3 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
  exact witness_sp3 h3 (by omega) ρT σ σ₁ e φ he hsp hsurj hσ (fun g v => by rw [hσ₁, hp])
    (OccursDeg2 (p := p) ρT) hD hD₁ hs hnd

end GroupIso.W18Ax
