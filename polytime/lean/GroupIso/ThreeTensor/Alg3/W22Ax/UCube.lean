import GroupIso.ThreeTensor.Alg3.W22Ax.Layers
import GroupIso.ThreeTensor.Alg3.W22Ax.Coords
import GroupIso.ThreeTensor.Alg3.W19Ax.UCubeLow

/-!
# Cubes of `SU(σ, H)` in characteristic two and three from the simple layers

`cubic_witness_unitary_std`: for `D = SU(σ, H)` (`n ≥ 64`) over a finite field of characteristic
`p ≤ 3` (every fixed field, in particular `K = F_4` and `F_9`), the conclusion of the socle
argument of `cubic:socle-witness` holds for a cubic product of twisted natural or dual modules in
one twist class, provided the layers of the cube are simple for the special unitary groups in the
standard coordinates of `W22Ax/Std.lean` (`StdSimp`; the alternating tensors are simple by
`alt_simple`, for `Λ³V` in both characteristics). The proof is that of
`GroupIso.W19Ax.cubic_witness_unitary_low` (the normalization of `cubic:finite-restriction` and the
filtrations of the type-`A` cubes, `cubic:detection`), with the simplicity of each layer for
`SU(σ, H^{[b]})` transported from the standard coordinates (`free_pure`, `free_mixed`, through the
hyperbolic coordinates `W4SqR.UCoords` and `exists_std`) instead of the comparison with `SL_n(K)`,
which fails over `F_4`. All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.Classical GroupIso.W4SqR GroupIso.W11Ax GroupIso.W12Ax GroupIso.W13Ax
  GroupIso.W16Ax GroupIso.W17Ax GroupIso.W19Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The simple layers in standard coordinates**: `E1` (`p = 2`), `GamP3` (`p = 3`), `KA / AA`,
and `Kp / Ap` (`2 ≠ 0`) are simple for `SU(σ, Hs ι)` for every involution `ι` of `Fin n` with at
most one fixed point. -/
def StdSimp {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) : Prop :=
  ∀ ι : Fin n → Fin n, Function.Involutive ι → (∀ z w, ι z = z → ι w = w → z = w) →
    ((2 : K) = 0 → ∀ Y, SUInv σ ι Y → Y ≤ W16Ax.E1 → Y = ⊥ ∨ Y = W16Ax.E1) ∧
    ((3 : K) = 0 → ∀ Y, SUInv σ ι Y → Y ≤ W16Ax.GamP3 → Y = ⊥ ∨ Y = W16Ax.GamP3) ∧
    (∀ Y, SUInvM σ ι Y → W17Ax.AA ≤ Y → Y ≤ W17Ax.KA → Y = W17Ax.AA ∨ Y = W17Ax.KA) ∧
    ((2 : K) ≠ 0 → ∀ Y, SUInvM σ ι Y → W12Ax.Ap ≤ Y → Y ≤ W12Ax.Kp →
      Y = W12Ax.Ap ∨ Y = W12Ax.Kp)

section Free

variable {σ : K ≃+* K} {Hb : Matrix (Fin n) (Fin n) K} {m r : ℕ}

omit [Fintype K] in
theorem conj_mem_su {R R' : Matrix (Fin n) (Fin n) K} (hRR : R * R' = 1) {ι : Fin n → Fin n}
    (hH : ct σ R * Hb * R = Hs ι) {h : Matrix (Fin n) (Fin n) K} (hh : UG σ ι h) :
    ct σ (R * h * R') * Hb * (R * h * R') = Hb ∧ (R * h * R').det = 1 := by
  have hHb : ct σ R' * Hs ι * R' = Hb := by
    rw [← hH]
    calc ct σ R' * (ct σ R * Hb * R) * R' = ct σ (R * R') * Hb * (R * R') := by
          simp only [ct_mul, Matrix.mul_assoc]
      _ = Hb := by rw [hRR, ct_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · calc ct σ (R * h * R') * Hb * (R * h * R') =
        ct σ R' * (ct σ h * (ct σ R * Hb * R) * h) * R' := by
          simp only [ct_mul, Matrix.mul_assoc]
      _ = Hb := by rw [hH, hh.1, hHb]
  · rw [Matrix.det_mul, Matrix.det_mul, hh.2, mul_one, ← Matrix.det_mul, hRR, Matrix.det_one]

omit [Fintype K] in
/-- **Simplicity of a layer of the pure cube for `SU(σ, H)`** from the standard coordinates. -/
theorem free_pure (X : UCoords σ Hb m r) (hmr : 2 * m + r = n) (hr : r ≤ 1)
    {M : Submodule K (Idx n → K)} (hM : W16Ax.AllInv M)
    (hS : ∀ ι : Fin n → Fin n, Function.Involutive ι → (∀ z w, ι z = z → ι w = w → z = w) →
      ∀ Y, SUInv σ ι Y → Y ≤ M → Y = ⊥ ∨ Y = M)
    {Y : Submodule K (Idx n → K)}
    (hY : ∀ k, ct σ k * Hb * k = Hb → k.det = 1 → Pres Y (actG false k)) (hYM : Y ≤ M) :
    Y = ⊥ ∨ Y = M := by
  obtain ⟨R, R', ι, hι, hfix, hRR, hR'R, hH⟩ := exists_std X hmr hr
  exact transport (fun h => act h) (fun g h v => act_mul g h v) (fun v => act_one v) hRR hR'R
    (A := ⊥) (fun v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero])
    (fun v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero])
    (fun v hv => hM R v hv) (fun v hv => hM R' v hv) (UG σ ι)
    (fun k => ct σ k * Hb * k = Hb ∧ k.det = 1) (fun h hh => conj_mem_su hRR hH hh)
    (fun Y' hY' _ hY'M => hS ι hι hfix Y' (fun h hh y hy => hY' h hh y hy) hY'M)
    (fun k hk y hy => hY k hk.1 hk.2 y hy) bot_le hYM

omit [Fintype K] in
/-- **Simplicity of a layer of the mixed product for `SU(σ, H)`** from the standard
coordinates. -/
theorem free_mixed (X : UCoords σ Hb m r) (hmr : 2 * m + r = n) (hr : r ≤ 1)
    {A M : Submodule K (Idx n → K)} (hA : UInvM A) (hM : UInvM M)
    (hS : ∀ ι : Fin n → Fin n, Function.Involutive ι → (∀ z w, ι z = z → ι w = w → z = w) →
      ∀ Y, SUInvM σ ι Y → A ≤ Y → Y ≤ M → Y = A ∨ Y = M)
    {Y : Submodule K (Idx n → K)}
    (hY : ∀ k, ct σ k * Hb * k = Hb → k.det = 1 → Pres Y (actG true k)) (hAY : A ≤ Y)
    (hYM : Y ≤ M) : Y = A ∨ Y = M := by
  obtain ⟨R, R', ι, hι, hfix, hRR, hR'R, hH⟩ := exists_std X hmr hr
  have hu : IsUnit R.det := Matrix.isUnit_det_of_right_inverse hRR
  have hu' : IsUnit R'.det := Matrix.isUnit_det_of_right_inverse hR'R
  exact transport (fun h => actM h) (fun g h v => actM_mul g h v) (fun v => actM_one v) hRR hR'R
    (fun v hv => hA R hu v hv) (fun v hv => hA R' hu' v hv)
    (fun v hv => hM R hu v hv) (fun v hv => hM R' hu' v hv) (UG σ ι)
    (fun k => ct σ k * Hb * k = Hb ∧ k.det = 1) (fun h hh => conj_mem_su hRR hH hh)
    (fun Y' hY' hAY' hY'M => hS ι hι hfix Y' (fun h hh y hy => hY' h hh y hy) hAY' hY'M)
    (fun k hk y hy => hY k hk.1 hk.2 y hy) hAY hYM

end Free

section Coords

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- **The witness from normalized slots**, characteristic two or three, every finite field (as
`GroupIso.W19Ax.witness_of_slots_low`, with the simplicity of the layers for `SU` in standard
coordinates, `StdSimp`, in place of the comparison with `SL_n(K)`). -/
theorem witness_of_slots_su (hp : p ≤ 3) (hstd : StdSimp σ n) (hV : (ClForm.unitary σ H).Valid)
    (hn : 64 ≤ n)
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
  have hσ1 := hV.1
  have hσ2 := hV.2.1
  have hG : ∀ Y : Submodule K (Idx n → K), (∀ g, Pres Y (actG d (φ g))) →
      ∀ k : Matrix (Fin n) (Fin n) K, ct σ k * twM (p := p) b H * k = twM (p := p) b H →
        k.det = 1 → Pres Y (actG d k) := by
    intro Y hY k hk hkd
    obtain ⟨g₀, hg₀, rfl⟩ := exists_twist_eq b hk hkd
    exact hY (fun _ => ⟨g₀, hg₀⟩)
  obtain ⟨X⟩ := exists_uCoords_le3 (m := n / 2) (r := n % 2) hp (valid_twM hV b) (by omega)
  have hmr : 2 * (n / 2) + n % 2 = n := by omega
  have hr : n % 2 ≤ 1 := by omega
  have hp2 := (Fact.out : p.Prime).two_le
  have hpow : p = 2 ∨ p = 3 := by omega
  have hsucc : ∀ g : D, ((twistDualHom p n (b + 1) false (g 0).1 : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (φ g).map (· ^ p) := fun g => by
    rw [W16Ax.twistDualHom_succ]; rfl
  have hnat : ∀ g v, sRep (ns := fun _ : Fin 1 => n)
      (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p ((0 : Fin 1), b, false) g v =
      φ g *ᵥ v := fun g v => by rw [sRep_unitary]; rfl
  cases d with
  | false =>
    have he' : ∀ g x, e (ρT g x) = act (φ g) (e x) := fun g x => he g x
    have hsimp : ∀ M : Submodule K (Idx n → K), W16Ax.AllInv M →
        (∀ ι : Fin n → Fin n, Function.Involutive ι → (∀ z w, ι z = z → ι w = w → z = w) →
          ∀ Y, SUInv σ ι Y → Y ≤ M → Y = ⊥ ∨ Y = M) →
        ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (φ g) y ∈ Y) → Y ≤ M →
          Y = ⊥ ∨ Y = M := fun M hM hS Y hY hYM =>
      free_pure X hmr hr hM hS (fun k hk hkd => hG Y (fun g y hy => hY g y hy) k hk hkd) hYM
    have hsAlt : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (φ g) y ∈ Y) →
        Y ≤ W18Ax.Alt → Y = ⊥ ∨ Y = W18Ax.Alt :=
      hsimp _ (fun h f hf => W18Ax.allInvL_Alt h f hf)
        fun ι hι hfix Y hY hYA => alt_simple hσ2 hσ1 hι hfix hn hY hYA
    rcases hpow with hp2 | hp3
    · -- characteristic two: the position summands `e V^{⊗3}` and `(1 - e) V^{⊗3}`
      have h2 : (2 : K) = 0 := by
        have := CharP.cast_eq_zero K p
        rw [hp2] at this
        exact_mod_cast this
      let σ2 := (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n))
        p ((0 : Fin 1), b + 1, false)).tprod
        (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p
          ((0 : Fin 1), b, false))
      have hσ2 : ∀ g y, (W16Ax.basis2 n K).equivFun (σ2 g y) =
          ((φ g).map (· ^ 2) ⊗ₖ φ g) *ᵥ (W16Ax.basis2 n K).equivFun y := by
        intro g y
        simp only [σ2, Representation.tprod_apply]
        have hpw : (fun x : K => x ^ p) = fun x => x ^ 2 := by funext x; rw [hp2]
        rw [sRep_unitary, sRep_unitary, hsucc, hpw]
        exact W16Ax.basis2_equivariant _ _ y
      have HF := filt2_of_coords' h2 (by omega) ρT σ2 e φ he'
        (hsimp _ W16Ax.allInv_E1 fun ι hι hfix => (hstd ι hι hfix).1 h2)
        (fun Y hY hYS => by
          rw [lam2_eq_alt h2] at hYS ⊢
          exact hsAlt Y hY hYS) hσ2
      exact witness2 HF (OccursDeg2 (p := p) ρT)
        (fun N P _ h => by
          obtain ⟨N', P', hs', hi⟩ := h
          exact ⟨some ((0 : Fin 1), b + 1, false), some ((0 : Fin 1), b, false), N', P', hs',
            hi⟩) hs hnd
    · -- characteristic three: `Γ³V` and the image of `Λ³V`
      have h3 : (3 : K) = 0 := by
        have := CharP.cast_eq_zero K p
        rw [hp3] at this
        exact_mod_cast this
      let σ3 := sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n))
        p ((0 : Fin 1), b + 1, false)
      have hσ3 : ∀ g v, σ3 g v = (φ g).map (· ^ 3) *ᵥ v := by
        intro g v
        simp only [σ3]
        have hpw : (fun x : K => x ^ p) = fun x => x ^ 3 := by funext x; rw [hp3]
        rw [sRep_unitary, Matrix.mulVecLin_apply, hsucc, hpw]
      have HF := filt3_of_coords' h3 (by omega) ρT σ3 e φ he'
        (hsimp _ W16Ax.allInv_GamP3 fun ι hι hfix => (hstd ι hι hfix).2.1 h3)
        (fun Y hY hYS => by
          rw [lam3_eq_alt h3] at hYS ⊢
          exact hsAlt Y hY hYS) hσ3
      exact witness3 HF (OccursDeg2 (p := p) ρT)
        (fun N P hs h => occursDeg2_of_slot ρT ((0 : Fin 1), b + 1, false) hs h) hs hnd
  | true =>
    have he' : ∀ g x, e (ρT g x) = actM (φ g) (e x) := fun g x => he g x
    have hsimpM : ∀ A M : Submodule K (Idx n → K), UInvM A → UInvM M →
        (∀ ι : Fin n → Fin n, Function.Involutive ι → (∀ z w, ι z = z → ι w = w → z = w) →
          ∀ Y, SUInvM σ ι Y → A ≤ Y → Y ≤ M → Y = A ∨ Y = M) →
        ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (φ g) y ∈ Y) → A ≤ Y → Y ≤ M →
          Y = A ∨ Y = M := fun A M hA hM hS Y hY hAY hYM =>
      free_mixed X hmr hr hA hM hS (fun k hk hkd => hG Y (fun g y hy => hY g y hy) k hk hkd)
        hAY hYM
    have hsKA := hsimpM _ _ uInvM_AA uInvM_KA fun ι hι hfix => (hstd ι hι hfix).2.2.1
    rcases hpow with hp2 | hp3
    · -- characteristic two: the contraction kernel on the alternating tensors
      have h2 : (2 : K) = 0 := by
        have := CharP.cast_eq_zero K p
        rw [hp2] at this
        exact_mod_cast this
      let σ' := (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n))
        p ((0 : Fin 1), b + 1, false)).tprod
        (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p
          ((0 : Fin 1), b, true))
      have hσ' : ∀ g y, (W16Ax.basis2 n K).equivFun (σ' g y) =
          ((φ g).map (· ^ 2) ⊗ₖ ((φ g)⁻¹)ᵀ) *ᵥ (W16Ax.basis2 n K).equivFun y := by
        intro g y
        have hdual : ((twistDualHom p n b true (g 0).1 : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) = ((φ g)⁻¹)ᵀ :=
          W12Ax.twistDualHom_not (p := p) b false (g 0).1
        simp only [σ', Representation.tprod_apply]
        have hpw : (fun x : K => x ^ p) = fun x => x ^ 2 := by funext x; rw [hp2]
        rw [sRep_unitary, sRep_unitary, hsucc, hpw, hdual]
        exact W16Ax.basis2_equivariant _ _ y
      exact witness_mixed2' h2 hn ρT
        (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p
          ((0 : Fin 1), b, false)) σ' e φ he' hdet hsKA hnat hσ' (OccursDeg2 (p := p) ρT)
        (fun N P hs h => occursDeg2_of_slot ρT ((0 : Fin 1), b, false) hs h)
        (fun N P _ h => by
          obtain ⟨N', P', hs', hi⟩ := h
          exact ⟨some ((0 : Fin 1), b + 1, false), some ((0 : Fin 1), b, true), N', P', hs',
            hi⟩) hs hnd
    · -- characteristic three: the contraction kernels of the two halves
      have h2 : (2 : K) ≠ 0 := W16Ax.two_ne_zero_of (by
        have := CharP.cast_eq_zero K p
        rw [hp3] at this
        exact_mod_cast this)
      exact witness_coords_any' (by omega) h2 ρT
        (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p
          ((0 : Fin 1), b, false)) e φ he' hdet
        (hsimpM _ _ uInvM_Ap uInvM_Kp fun ι hι hfix => (hstd ι hι hfix).2.2.2 h2)
        (fun Y hY h1 h3 => by
          rw [← AA_eq_Am h2] at h1 ⊢
          rw [← KA_eq_Km h2] at h3 ⊢
          exact hsKA Y hY h1 h3) hnat (OccursDeg2 (p := p) ρT)
        (fun N P hs h => occursDeg2_of_slot ρT ((0 : Fin 1), b, false) hs h) hs hnd

end Coords

/-- **Cubes of `SU_n(K)` in one twist class, characteristic two and three, from the simple
layers** (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`, for the unitary groups). Let
`D = SU(σ, H)` (`n ≥ 64`) over a finite field `K` of characteristic `p ≤ 3` such that the layers
`E1` (`p = 2`), `GamP3` (`p = 3`), `KA / AA` and `Kp / Ap` (`p = 3`) are simple for the special
unitary groups in standard coordinates (`StdSimp σ n`), as the one-factor product
`KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual
modules whose exponents are congruent modulo the twist period `f = [K : F_p] / 2`. If a simple
subquotient `N/P` of `T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T`
that has a simple subquotient isomorphic to `N/P` and every simple subquotient of which occurs in
degree at most two or is isomorphic to `N/P`. -/
theorem cubic_witness_unitary_std (hp : p ≤ 3) {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (hstd : StdSimp σ n)
    (s₁ s₂ s₃ : Slot 1)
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
    exact witness_of_slots_su hp hstd hV hS.1 s₁ s₂ s₃ s₁.2.1 A₁ A₁' A₂ A₂' A₃ A₃' _ _ _ hA₁ hA₂
      hA₃ hg₁ hg₂ hg₃ h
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
    exact witness_of_slots_su hp hstd hV hS.1 s₁ s₂ s₃ (s₁.2.1 + f) A₁ A₁' A₂ A₂' A₃ A₃' _ _ _
      hA₁ hA₂ hA₃ hg₁ hg₂ hg₃ h


end GroupIso.W22Ax
