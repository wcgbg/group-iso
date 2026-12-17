import GroupIso.ThreeTensor.Alg3.W19Ax.USpanLow
import GroupIso.ThreeTensor.Alg3.W19Ax.LowCoords
import GroupIso.ThreeTensor.Alg3.W13Ax.UCube

/-!
# Cubes of `SU_n(K)` in one twist class, characteristic two and three, `|K₀| ≥ 4`

`cubic_witness_unitary_low`: for `D = SU(σ, H)` (`n ≥ 64`) over a finite field `K` of
characteristic `p ≤ 3` whose fixed field `K₀ = K^σ` has at least four elements (`|K| ≥ 16`), as
the one-factor product `KProd K ns Fm`, and a cubic product `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of
twisted natural or dual modules whose exponents are congruent modulo the twist period
`f = [K : F_p] / 2`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`.

Proof, as for `p > 3` (`GroupIso.W13Ax.cubic_witness_unitary`):

* the exponents are normalized (`cubic:finite-restriction`, `W13Ax.slot_conj`), and in the tensor basis,
  after a change of coordinates and a permutation of the positions, `T` is the pure cube or the
  mixed product `V ⊗ V ⊗ V^*` of the twisted matrices `g^{[b]}`, which run over
  `SU(σ, H^{[b]})`;
* these have the invariant subspaces of `SL_n(K)` (`sl_pres_of_su_fix`, `USpanLow.lean`: root
  elements with three distinct nonzero scalars of `K₀` determine the root elements for all scalars
  of `K`);
* so the witnesses for `SL_n(K)` in characteristic `2` and `3` apply (`LowCoords.lean`): for the
  pure cube `Γ³V` and the image of `Λ³V` when `p = 3` (`cubic:ternary-pure-powers`) and the position
  summands `e V^{⊗3}`, `(1 - e) V^{⊗3}` when `p = 2` (`cubic:binary-pure-powers`); for the mixed product
  the contraction kernels of the symmetric and alternating summands when `p = 3` (`cubic:mixed-powers`) and the contraction kernel on the alternating tensors when `p = 2` (`cubic:mixed-powers`). The degree-two modules of these filtrations (`V^{[b+1]}`, `V^{[b+1]} ⊗ V^{[b]}`,
  `V^{[b+1]} ⊗ (V^{[b]})^*`) are twisted natural and dual modules of `SU(σ, H)`.

When `|K₀| ≤ 3` (`K = F_4` or `F_9`) the extraction of the root elements needs more than the
available scalars, and for `K = F_4` the comparison itself fails: `σ` is the squaring map, so
`V^{[1]} ⊗ V ≅ V^* ⊗ V` as `SU`-modules, and the preimage in `Γ³V` of the `SU`-fixed line under
the surjection `Γ³V → V^{[1]} ⊗ V`, `f ↦ (f(i, i, j))`, is invariant under `SU` but not under
`SL_n(4)`, for which `V^{[1]} ⊗ V` is simple and nontrivial. These two fields were left to
the residual axiom `steinberg_cubic_witness_eqTwist_rest` until wave 21 and are treated in
`W22Ax/UCubeTwo.lean` and `W22Ax/UCubeThree.lean` by root elements of `SU`; the lemmas of
`LowCoords.lean` take the simplicity of the layers as hypotheses, supplied here from `SL_n(K)`.
All proved.
-/

namespace GroupIso.W19Ax

open GroupIso.Classical GroupIso.W4SqR GroupIso.W11Ax GroupIso.W12Ax GroupIso.W13Ax
  GroupIso.W16Ax GroupIso.W17Ax Matrix
open scoped TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- Hyperbolic coordinates for a Hermitian form in characteristic two or three. -/
theorem exists_uCoords_le3 {m r : ℕ} (hp : p ≤ 3) {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.unitary σ H).Valid) (hmr : 2 * m + r = n) : Nonempty (UCoords σ H m r) := by
  have h2 := (Fact.out : p.Prime).two_le
  by_cases hp2 : p = 2
  · subst hp2
    exact exists_uCoords hV hmr
  · have hp3 : p = 3 := by omega
    have h2' : (2 : K) ≠ 0 := W16Ax.two_ne_zero_of (by
      have := CharP.cast_eq_zero K p
      rw [hp3] at this
      exact_mod_cast this)
    exact exists_uCoords_odd h2' hV hmr

/-- Three distinct nonzero elements of `K₀ = K^σ` when `|K₀| ≥ 4`. -/
theorem fix3_of_card {K : Type} [Field K] [Finite K] {σ : K ≃+* K}
    (h : 3 < Nat.card {x : K // σ x = x}) : Fix3 σ := by
  classical
  have := Fintype.ofFinite K
  have h0 : (0 : K) ∈ Finset.univ.filter fun x : K => σ x = x := by simp
  have hS : 2 < ((Finset.univ.filter fun x : K => σ x = x).erase 0).card := by
    have hc : Nat.card {x : K // σ x = x} = (Finset.univ.filter fun x : K => σ x = x).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_erase_of_mem h0]
    omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hS
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  exact ⟨a, b, c, ha.2, hb.2, hc.2, ha.1, hb.1, hc.1, hab, hac, hbc⟩

section Coords

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- **The witness from normalized slots**, characteristic two or three, `|K₀| ≥ 4`. If the three
slots are `A_i θ_{ε_i}(g^{[b]}) A_i'` with at most one dual position, the conclusion of the socle
argument holds for `SU(σ, H)`. -/
theorem witness_of_slots_low (hp : p ≤ 3) (hfix : Fix3 σ) (hV : (ClForm.unitary σ H).Valid)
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
  have hspan : ∀ Y : Submodule K (Idx n → K), (∀ g, Pres Y (actG d (φ g))) →
      ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → Pres Y (actG d h) := by
    intro Y hY h hh
    obtain ⟨X⟩ := exists_uCoords_le3 (m := n / 2) (r := n % 2) hp (valid_twM hV b) (by omega)
    obtain ⟨hσ1, hσ2, -, -⟩ := hV
    refine sl_pres_of_su_fix d (Y := Y) (fun k hk hkd => ?_) hfix hσ1 hσ2 X (by omega)
      (by omega) h hh
    obtain ⟨g₀, hg₀, rfl⟩ := exists_twist_eq b hk hkd
    exact hY (fun _ => ⟨g₀, hg₀⟩)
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
    have hsp : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (φ g) y ∈ Y) → SLInv Y :=
      fun Y hY h hh f hf => hspan Y (fun g y hy => hY g y hy) h hh f hf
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
        (fun Y hY hYS => e1_simple h2 (by omega) (hsp Y hY) hYS)
        (fun Y hY hYS => lam2_simple h2 (by omega) (hsp Y hY) hYS) hσ2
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
        (fun Y hY hYS => gamP3_simple (by omega) h3 (hsp Y hY) hYS)
        (fun Y hY hYS => lam3_simple (by omega) (two_ne_zero_of h3) (hsp Y hY) hYS) hσ3
      exact witness3 HF (OccursDeg2 (p := p) ρT)
        (fun N P hs h => occursDeg2_of_slot ρT ((0 : Fin 1), b + 1, false) hs h) hs hnd
  | true =>
    have he' : ∀ g x, e (ρT g x) = actM (φ g) (e x) := fun g x => he g x
    have hsp : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (φ g) y ∈ Y) → SLInvM Y :=
      fun Y hY h hh f hf => hspan Y (fun g y hy => hY g y hy) h hh f hf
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
          ((0 : Fin 1), b, false)) σ' e φ he' hdet
        (fun Y hY h1 h3 => simpleA (by omega) (hsp Y hY) h1 h3) hnat hσ' (OccursDeg2 (p := p) ρT)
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
        (fun Y hY h1 h3 => simpleP h2 (by omega) (hsp Y hY) h1 h3)
        (fun Y hY h1 h3 => by
          rw [← AA_eq_Am h2] at h1 ⊢
          rw [← KA_eq_Km h2] at h3 ⊢
          exact simpleA (by omega) (hsp Y hY) h1 h3) hnat (OccursDeg2 (p := p) ρT)
        (fun N P hs h => occursDeg2_of_slot ρT ((0 : Fin 1), b, false) hs h) hs hnd

end Coords

/-- **Cubes of `SU_n(K)` in one twist class, characteristic two and three, `|K₀| ≥ 4`**
(`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`, for the unitary groups). Let `D = SU(σ, H)`
(`n ≥ 64`) over a finite field `K` of characteristic `p ≤ 3` such that the fixed field of `σ` has
three distinct nonzero elements (`Fix3 σ`, i.e. `|K₀| ≥ 4`), as the one-factor product
`KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural or dual
modules whose exponents are congruent modulo the twist period `f = [K : F_p] / 2`. If a simple
subquotient `N/P` of `T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T`
that has a simple subquotient isomorphic to `N/P` and every simple subquotient of which occurs in
degree at most two or is isomorphic to `N/P`. -/
theorem cubic_witness_unitary_low (hp : p ≤ 3) {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (hfix : Fix3 σ)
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
    exact witness_of_slots_low hp hfix hV hS.1 s₁ s₂ s₃ s₁.2.1 A₁ A₁' A₂ A₂' A₃ A₃' _ _ _ hA₁ hA₂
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
    exact witness_of_slots_low hp hfix hV hS.1 s₁ s₂ s₃ (s₁.2.1 + f) A₁ A₁' A₂ A₂' A₃ A₃' _ _ _
      hA₁ hA₂ hA₃ hg₁ hg₂ hg₃ h


end GroupIso.W19Ax
