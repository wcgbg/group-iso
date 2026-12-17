import GroupIso.ThreeTensor.Alg3.W21Ax.Wit2
import GroupIso.ThreeTensor.Alg3.W21Ax.Coords2
import GroupIso.ThreeTensor.Alg3.W15Ax.OCube
import GroupIso.ThreeTensor.Alg3.W18Ax.SpCube2
import GroupIso.ThreeTensor.Alg3.W16Ax.Frob2

/-!
# Cubes of `Ω(Q)` in one twist class, characteristic two

`cubic_witness_orthogonal_two`: for `D = Ω(Q)` (`n ≥ 64`, Witt index `≥ 32`) over a finite field
`K` of characteristic `2`, as the one-factor product `KProd K ns Fm`, and a cubic product
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural or dual modules whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

This is the orthogonal case of `cubic:binary-pure-powers` (`e = (123) + (132)`; "This argument applies
to type `A`, symplectic type, and even orthogonal type alike"). Proof:

* each slot is, up to a fixed change of coordinates, the twist `g^{[b]}` of the natural module
  (`GroupIso.W15Ax.slot_om`: the dual slots are identified with the natural ones through the
  twisted polar form, `cubic:highest-weight-setup`);
* in standard coordinates of the twisted quadratic form (`GroupIso.W21Ax.exists_coordsQ2`: a
  symplectic basis of the twisted polar form in which the twisted form is `Qs q`, `q` vanishing
  off one class) `T` is the pure cube of matrices `φ(g)` that are symplectic for `Jm`, and every
  commutator of isometries of `Qs q` is some `φ(g)` (`exists_oG_untwist2`: the isometries of the
  twisted form are the twists of the elements of `O(Q)`, and commutators of elements of `O(Q)` lie
  in `Ω(Q) = [O(Q), O(Q)]`);
* the natural module is the slot `V^{[b]}` and the module `V^{[1]} ⊗ V` of the layer
  `Γ³V / Alt` is the product of the slots `V^{[b+1]}` and `V^{[b]}`;
* `GroupIso.W21Ax.witness_om2` gives the witnesses `e V^{⊗3}` and `(1 - e) V^{⊗3}`.

No weights are used, so this holds over `F_2` as well. All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax GroupIso.W11Ax GroupIso.W14Ax
  GroupIso.W15Ax GroupIso.W18Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- The one-factor orthogonal group. -/
abbrev OmD (K : Type) [Field K] [Fintype K] (n : ℕ) (Q : QuadraticForm K (Fin n → K)) :=
  KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.orthogonal Q : ClForm K n))

/-- **Untwisting in characteristic two**: an invertible matrix preserving the twisted quadratic
form `v ↦ vᵀ U^{[b]} v` (`U = qMat Q`) is the twist of an element of `O(Q)`. -/
theorem exists_oG_untwist2 {Q : QuadraticForm K (Fin n → K)} (b : ℕ)
    {k k' : Matrix (Fin n) (Fin n) K} (hkk : k * k' = 1)
    (hk : ∀ v, (k *ᵥ v) ⬝ᵥ (W13Ax.twM (p := p) b (qMat Q) *ᵥ (k *ᵥ v)) =
      v ⬝ᵥ (W13Ax.twM (p := p) b (qMat Q) *ᵥ v)) :
    ∃ g : GL (Fin n) K, g ∈ oG Q ∧ W13Ax.twM (p := p) b (g : Matrix (Fin n) (Fin n) K) = k := by
  set c := Nat.log p (Fintype.card K) * b - b
  have hdk : k.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hkk
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdet : (W13Ax.twM (p := p) c k).det ≠ 0 := by
    rw [W13Ax.twM_det]; exact (map_ne_zero _).2 hdk
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (W13Ax.twM (p := p) c k) hdet, ?_,
    twM_inv_twM' b k⟩
  intro v
  set F := iterateFrobenius K p b
  have hFinj : Function.Injective F := F.injective
  apply hFinj
  have hg : (W13Ax.twM (p := p) c k).map F = k := twM_inv_twM' b k
  change F (Q ((W13Ax.twM (p := p) c k) *ᵥ v)) = F (Q v)
  rw [quad_eq_dot, quad_eq_dot, RingHom.map_dotProduct, RingHom.map_dotProduct]
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K), F ∘ (M *ᵥ x) = M.map F *ᵥ (F ∘ x) :=
    fun M x => funext fun i => RingHom.map_mulVec F M x i
  simp only [e1, hg]
  exact hk _

/-- The module `V^{[1]} ⊗ V` through `φ`, and the degree-two occurrence of its simple
subquotients (as subquotients of the product of the slots `V^{[b+1]}` and `V^{[b]}`). -/
theorem om_rep2 {Q : QuadraticForm K (Fin n → K)} {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K (OmD K n Q) W) {m : ℕ} (b : ℕ) (R : Matrix (Fin n) (Lt m) K)
    (R' : Matrix (Lt m) (Fin n) K) (φ : OmD K n Q → Matrix (Lt m) (Lt m) K) (hR'R : R' * R = 1)
    (htw : ∀ g : OmD K n Q, W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) =
      R * φ g * R')
    (h1 : φ 1 = 1) (hmul : ∀ g h, φ (g * h) = φ g * φ h) :
    ∃ σ₂ : Representation K (OmD K n Q) (Lt m × Lt m → K),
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
  let τ := (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n))
    p s₁).tprod (sRep (ns := fun _ : Fin 1 => n)
      (Fm := fun _ => (ClForm.orthogonal Q : ClForm K n)) p s₀)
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
        (Matrix.mulVecLin ((W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)).map
          (· ^ p)))
        (Matrix.mulVecLin (W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K))) := by
      simp only [τ, Representation.tprod_apply, sRep_orthogonal, s₁, s₀]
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

/-- **Cubes of `Ω(Q)` in one twist class, characteristic two** (`cubic:socle-witness`, `cubic:binary-pure-powers`, `cubic:finite-restriction`, for the orthogonal groups and `p = 2`). Let `D = Ω(Q)` (`n ≥ 64`,
Witt index `≥ 32`) over a finite field `K` of characteristic `2`, as the one-factor product
`KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual
modules whose exponents are congruent modulo the twist period `[K : F_p]`. If a simple subquotient
`N/P` of `T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a
simple subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at
most two or is isomorphic to `N/P`. -/
theorem cubic_witness_orthogonal_two (hp : p = 2) {Q : QuadraticForm K (Fin n → K)}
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
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
  have hper : Cited.twistPeriod p (ClForm.orthogonal Q : ClForm K n) =
      Nat.log p (Fintype.card K) := rfl
  rw [hper] at h₁₂ h₁₃
  set b := s₁.2.1
  let D := OmD K n Q
  have hΩ : ∀ g : D, ((g 0).1 : GL (Fin n) K) ∈ oG Q := fun g =>
    ClForm.derived_le_full (ClForm.orthogonal Q) (g 0).2
  obtain ⟨A₁, A₁', hA₁, hA₁', hg₁⟩ := slot_om (p := p) hV b s₁.2.1 s₁.2.2 (Nat.ModEq.refl _)
  obtain ⟨A₂, A₂', hA₂, hA₂', hg₂⟩ := slot_om (p := p) hV b s₂.2.1 s₂.2.2 h₁₂.symm
  obtain ⟨A₃, A₃', hA₃, hA₃', hg₃⟩ := slot_om (p := p) hV b s₃.2.1 s₃.2.2 h₁₃.symm
  have hn : 0 < n := by have := hS.1; omega
  obtain ⟨m, s, q, R, R', hn2, hRR', hR'R, hRB, hq, hQR⟩ := exists_coordsQ2 hp Q hV hn b
  have hm : 10 ≤ m := by have := hS.1; omega
  set Bb := W13Ax.twM (p := p) b (polarMat Q) with hBbdef
  set Ub := W13Ax.twM (p := p) b (qMat Q) with hUbdef
  let φ : D → Matrix (Lt m) (Lt m) K := fun g =>
    R' * W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * R
  have htw : ∀ g : D, W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) = R * φ g * R' := by
    intro g
    calc W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) =
        (R * R') * W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K) * (R * R') := by
          rw [hRR', Matrix.one_mul, Matrix.mul_one]
      _ = R * φ g * R' := by simp only [φ, Matrix.mul_assoc]
  have hB' : R'ᵀ * Jm * R' = Bb := by
    calc R'ᵀ * Jm * R' = (R * R')ᵀ * Bb * (R * R') := by
          rw [← hRB]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Bb := by rw [hRR', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hisom : ∀ g : GL (Fin n) K, g ∈ oG Q →
      (W13Ax.twM (p := p) b (g : Matrix (Fin n) (Fin n) K))ᵀ * Bb *
        W13Ax.twM (p := p) b g = Bb := by
    intro g hg
    rw [hBbdef, ← twR_eq_twM, ← twR_eq_twM, ← twR_transpose, ← twR_mul, ← twR_mul,
      polarMat_isometry Q g hg]
  have hsp : ∀ g : D, IsSp (φ g) := by
    intro g
    set kk := W13Ax.twM (p := p) b ((g 0).1 : Matrix (Fin n) (Fin n) K)
    have hk : kkᵀ * Bb * kk = Bb := hisom _ (hΩ g)
    change (R' * kk * R)ᵀ * Jm * (R' * kk * R) = Jm
    calc (R' * kk * R)ᵀ * Jm * (R' * kk * R) = Rᵀ * (kkᵀ * (R'ᵀ * Jm * R') * kk) * R := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * Bb * R := by rw [hB', hk]
      _ = Jm := hRB
  -- isometries of the standard form come from `O(Q)`
  have hlift : ∀ h h' : Matrix (Lt m) (Lt m) K, IsOq q h → h * h' = 1 →
      ∃ g : GL (Fin n) K, g ∈ oG Q ∧ W13Ax.twM (p := p) b (g : Matrix (Fin n) (Fin n) K) =
        R * h * R' ∧
        W13Ax.twM (p := p) b ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = R * h' * R' := by
    intro h h' hh hhh'
    have e2 : (R * h * R') * (R * h' * R') = 1 := by
      calc (R * h * R') * (R * h' * R') = R * (h * ((R' * R) * (h' * R'))) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR'R, Matrix.one_mul, ← Matrix.mul_assoc h h', hhh', Matrix.one_mul, hRR']
    have hk : ∀ v, ((R * h * R') *ᵥ v) ⬝ᵥ (Ub *ᵥ ((R * h * R') *ᵥ v)) = v ⬝ᵥ (Ub *ᵥ v) := by
      intro v
      have ev : v = R *ᵥ (R' *ᵥ v) := by rw [Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQR, hh.2, ← hQR, ← ev]
    obtain ⟨g₀, hg₀, htw₀⟩ := exists_oG_untwist2 (p := p) (Q := Q) b e2 hk
    refine ⟨g₀, hg₀, htw₀, ?_⟩
    have e1 : W13Ax.twM (p := p) b (g₀ : Matrix (Fin n) (Fin n) K) *
        W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← W13Ax.twM_mul, ← Units.val_mul, mul_inv_cancel]
      exact (iterateFrobenius K p b).mapMatrix.map_one
    rw [htw₀] at e1
    have e3 := mul_eq_one_comm.1 e1
    calc W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((R * h * R') * (R * h' * R')) := by rw [e2, Matrix.mul_one]
      _ = (W13Ax.twM (p := p) b ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (R * h * R')) * (R * h' * R') := (Matrix.mul_assoc _ _ _).symm
      _ = R * h' * R' := by rw [e3, Matrix.one_mul]
  have hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (Lt m) (Lt m) K, IsOq q g₁ → IsOq q g₂ →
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
  have hCM : ∀ (B : Matrix (Fin n) (Lt m) K) (C : Matrix (Lt m) (Fin n) K), C * B = 1 →
      ∀ g : D, C * (B * φ g * C) = φ g * C := by
    intro B C hCB g
    calc C * (B * φ g * C) = (C * B) * φ g * C := by simp only [Matrix.mul_assoc]
      _ = φ g * C := by rw [hCB, Matrix.one_mul]
  -- the coordinates of the cube
  set Kb : Matrix (W14Ax.I3 (Lt m)) (Fin n × Fin n × Fin n) K := C₁ ⊗ₖ (C₂ ⊗ₖ C₃)
  set Kb' : Matrix (Fin n × Fin n × Fin n) (W14Ax.I3 (Lt m)) K := B₁ ⊗ₖ (B₂ ⊗ₖ B₃)
  have hKK' : Kb * Kb' = 1 := by
    simp only [Kb, Kb', ← Matrix.mul_kronecker_mul, hB₁, hB₂, hB₃, Matrix.one_kronecker_one]
  have hK'K : Kb' * Kb = 1 := by
    simp only [Kb, Kb', ← Matrix.mul_kronecker_mul, hB₁', hB₂', hB₃', Matrix.one_kronecker_one]
  let c : (Fin n × Fin n × Fin n → K) ≃ₗ[K] (W14Ax.I3 (Lt m) → K) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin Kb) (Matrix.mulVecLin Kb')
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hKK'])
      (LinearMap.ext fun f => by simp [Matrix.mulVec_mulVec, hK'K])
  let e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K] (W14Ax.I3 (Lt m) → K) :=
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
  let σ : Representation K D (Lt m → K) := natRepL φ hφ1 hφmul
  have hDeg : ∀ N P, IsSimpleSubquot ρT N P → TypD ρT σ N P → OccursDeg2 (p := p) ρT N P := by
    rintro N P hs ⟨N', P', hs', hi'⟩
    apply occursDeg2_of_slot ρT ((0 : Fin 1), b, false) hs
    let f : (Lt m → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin R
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
  obtain ⟨σ₂, hσ₂, hDeg₂⟩ := om_rep2 ρT b R R' φ hR'R htw hφ1 hφmul
  exact witness_om2 h2 hm hq ρT σ σ₂ e φ he hsp hsurj (fun g v => rfl)
    (fun g v => by rw [hσ₂, hp]) (OccursDeg2 (p := p) ρT) hDeg hDeg₂ hs hnd

end GroupIso.W21Ax
