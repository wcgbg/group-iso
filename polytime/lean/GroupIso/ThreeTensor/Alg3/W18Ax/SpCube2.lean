import GroupIso.ThreeTensor.Alg3.W18Ax.SpCube3
import GroupIso.ThreeTensor.Alg3.W18Ax.SpWit2
import GroupIso.ThreeTensor.Alg3.W16Ax.Frob2

/-!
# Cubes of `Sp(J)` in one twist class, characteristic two

`cubic_witness_symplectic_two`: for `D = Sp(J)` (`n ≥ 64`) over a finite field `K` of
characteristic `2`, as the one-factor product `KProd K ns Fm`, and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

This is the symplectic case of `cubic:binary-pure-powers` (`e = (123) + (132)`; "This argument applies
to type `A`, symplectic type, and even orthogonal type alike"). Proof: in standard coordinates
(`sp_setup`) `T` is the pure cube of the standard `Sp_{2m}`; the natural module is the slot
`V^{[b]}` and the module `V^{[1]} ⊗ V` of the layer `Γ³V / Alt` is the product of the slots
`V^{[b+1]}` and `V^{[b]}`; `witness_sp2` gives the witnesses `e V^{⊗3}` and `(1 - e) V^{⊗3}`. No
weights are used, so this holds over `F_2` as well.
-/

namespace GroupIso.W18Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W13Ax GroupIso.W12Ax GroupIso.W11Ax
  GroupIso.W14Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- The representation `v ↦ M(g) v` on `L × L → K`. -/
def repL2 {G : Type*} [Group G] {m : ℕ} (M : G → Matrix (Lt m × Lt m) (Lt m × Lt m) K)
    (h1 : M 1 = 1) (hmul : ∀ g h, M (g * h) = M g * M h) :
    Representation K G (Lt m × Lt m → K) where
  toFun g := Matrix.mulVecLin (M g)
  map_one' := by rw [h1, Matrix.mulVecLin_one]; rfl
  map_mul' g h := by rw [hmul, Matrix.mulVecLin_mul]; rfl

/-- The module `V^{[1]} ⊗ V` through `φ`, and the degree-two occurrence of its simple
subquotients (as subquotients of the product of the slots `V^{[b+1]}` and `V^{[b]}`). -/
theorem sp_rep2 {J : Matrix (Fin n) (Fin n) K} {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K (SpD K n J) W) {m : ℕ} (b : ℕ) (R : Matrix (Fin n) (Lt m) K)
    (R' : Matrix (Lt m) (Fin n) K) (φ : SpD K n J → Matrix (Lt m) (Lt m) K) (hR'R : R' * R = 1)
    (htw : ∀ g : SpD K n J, twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) = R * φ g * R')
    (h1 : φ 1 = 1) (hmul : ∀ g h, φ (g * h) = φ g * φ h) :
    ∃ σ₂ : Representation K (SpD K n J) (Lt m × Lt m → K),
      (∀ g v, σ₂ g v = ((φ g).map (· ^ p) ⊗ₖ φ g) *ᵥ v) ∧
      (∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ₂ N P → OccursDeg2 (p := p) ρ N P) := by
  have h1' : (φ 1).map (· ^ p) ⊗ₖ φ 1 = 1 := by
    rw [h1, frob_map_one, Matrix.one_kronecker_one]
  have hmul' : ∀ g h, (φ (g * h)).map (· ^ p) ⊗ₖ φ (g * h) =
      ((φ g).map (· ^ p) ⊗ₖ φ g) * ((φ h).map (· ^ p) ⊗ₖ φ h) := by
    intro g h; rw [hmul, frob_map_mul, Matrix.mul_kronecker_mul]
  refine ⟨repL2 (fun g => (φ g).map (· ^ p) ⊗ₖ φ g) h1' hmul', fun _ _ => rfl, ?_⟩
  rintro N P hs ⟨N', P', hs', hi'⟩
  let s₁ : Slot 1 := ((0 : Fin 1), b + 1, false)
  let s₀ : Slot 1 := ((0 : Fin 1), b, false)
  let τ := (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.symplectic J : ClForm K n))
    p s₁).tprod (sRep (ns := fun _ : Fin 1 => n)
      (Fm := fun _ => (ClForm.symplectic J : ClForm K n)) p s₀)
  set B := R.map (· ^ p) ⊗ₖ R with hB
  set B' := R'.map (· ^ p) ⊗ₖ R' with hB'
  have hBB : B' * B = 1 := by
    rw [hB, hB', ← Matrix.mul_kronecker_mul, ← frob_map_mul, hR'R, frob_map_one,
      Matrix.one_kronecker_one]
  let f : (Lt m × Lt m → K) →ₗ[K] (Fin n → K) ⊗[K] (Fin n → K) :=
    ((W16Ax.basis2 n K).equivFun.symm : (Fin n × Fin n → K) →ₗ[K] _) ∘ₗ Matrix.mulVecLin B
  have hf : ∀ g v, f (repL2 (fun g => (φ g).map (· ^ p) ⊗ₖ φ g) h1' hmul' g v) = τ g (f v) := by
    intro g v
    apply (W16Ax.basis2 n K).equivFun.injective
    have hτ : τ g = TensorProduct.map
        (Matrix.mulVecLin ((twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)).map (· ^ p)))
        (Matrix.mulVecLin (twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K))) := by
      simp only [τ, Representation.tprod_apply, sRep_symplectic, s₁, s₀]
      congr 2
      · rw [W16Ax.twistDualHom_succ]; rfl
    rw [hτ, W16Ax.basis2_equivariant]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Matrix.mulVecLin_apply]
    change B *ᵥ (((φ g).map (· ^ p) ⊗ₖ φ g) *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, htw]
    congr 1
    rw [hB, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frob_map_mul, frob_map_mul,
      Matrix.mul_assoc (R.map (· ^ p) * (φ g).map (· ^ p)), ← frob_map_mul R' R, hR'R,
      frob_map_one, Matrix.mul_one, Matrix.mul_assoc (R * φ g), hR'R, Matrix.mul_one]
  have hker : ∀ v ∈ N', f v = 0 → v ∈ P' := fun v _ h0 => by
    have : B *ᵥ v = 0 := (LinearEquiv.map_eq_zero_iff (W16Ax.basis2 n K).equivFun.symm).1 h0
    have hv : v = B' *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
    rw [hv, this, Matrix.mulVec_zero]; exact P'.zero_mem
  obtain ⟨hs2, hi2⟩ := sq_map f hs' (fun g v _ => hf g v) hker
  exact ⟨some s₁, some s₀, _, _, hs2, subquotIso_trans hs.invN hs'.invN hi' hi2⟩

/-- **Cubes of `Sp(J)` in one twist class, characteristic two** (`cubic:socle-witness`, `cubic:binary-pure-powers`, `cubic:finite-restriction`, for the symplectic groups and `p = 2`). Let `D = Sp(J)` (`n ≥ 64`)
over a finite field `K` of characteristic `2`, as the one-factor product `KProd K ns Fm`, and let
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual modules whose exponents are
congruent modulo the twist period `[K : F_p]`. If a simple subquotient `N/P` of `T` does not occur
in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple subquotient isomorphic
to `N/P` and every simple subquotient of which occurs in degree at most two or is isomorphic to
`N/P`. -/
theorem cubic_witness_symplectic_two (hp : p = 2) {J : Matrix (Fin n) (Fin n) K}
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
  obtain ⟨σ, -, hσ, -, hD, -⟩ := sp_reps ρT s₁.2.1 R R' φ hR'R htw hφ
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
  obtain ⟨σ₂, hσ₂, hD₂⟩ := sp_rep2 ρT s₁.2.1 R R' φ hR'R htw h1 hmul
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
  exact witness_sp2 h2 (by omega) ρT σ σ₂ e φ he hsp hsurj hσ (fun g v => by rw [hσ₂, hp])
    (OccursDeg2 (p := p) ρT) hD hD₂ hs hnd

end GroupIso.W18Ax
