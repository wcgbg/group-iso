import GroupIso.ThreeTensor.Alg3.W16Ax.Linear3
import GroupIso.ThreeTensor.Alg3.W16Ax.Lower2
import GroupIso.ThreeTensor.Alg3.W16Ax.Frob2
import GroupIso.ThreeTensor.Alg3.W16Ax.Classify2

/-!
# The pure cube of `SL_n(K)` in characteristic two

`cubic_witness_linear_char2`: for `D = SL_n(K)` (`n ≥ 64`) over a finite field `K` of
characteristic `2` (any size, `F_2` included) and a cubic product `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of
three twisted natural modules, or of three twisted dual modules, whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`. This is
the case `p = 2` of the type-`A` pure cube, `cubic:binary-pure-powers` ("For `p = 2`, put
`e = (123)+(132)` in the position algebra ... The socle argument gives the embeddings in
characteristic two without a semisimplicity assumption on either position summand"). Proof:

* in the tensor basis the cube is `h ↦ h ⊗ h ⊗ h` with `h` running over `SL_n(K)`;
* `e V^{⊗3} = ker cyc` has the simple layer `E1`, and `(1 + sw)` embeds the quotient into `E1`;
  `(1 - e) V^{⊗3} = im cyc` contains `Γ³V`, which contains the image `Lam2` of `Λ³V`; `(1 + sw)`
  embeds the quotient by `Γ³V` into `Lam2`, and `f ↦ (f(i, i, j))` embeds `Γ³V / Lam2` into
  `V^{[r+1]} ⊗ V^{[r]}`, a product of two twisted natural (or dual) modules (`W16Ax/Pos2.lean`,
  `W16Ax/Frob2.lean`); this is `L(3ω₁) = V^{[1]} ⊗ V` of `cubic:binary-pure-powers`, the two-position
  module of Steinberg's tensor-product theorem, here obtained as an explicit quotient;
* `E1` and `Lam2` are simple (`W16Ax/Lower2.lean`, by root elements and permutation matrices);
* hence every simple subquotient of `T` is of degree two, isomorphic to `E1` (the type
  `ω₁ + ω₂`) or to `Lam2` (the type `ω₃`), and `e V^{⊗3}` or `(1 - e) V^{⊗3}` is the actual
  submodule (`witness2`).
-/

namespace GroupIso.W16Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax GroupIso.W12Ax Matrix
open scoped TensorProduct Kronecker

/-! ## The filtration of the cube -/

section Filt

variable {K : Type} [Field K] {n : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- **The filtration data of the cube in characteristic two**, transferred from the coordinates:
`ρ` is, in coordinates `e`, the cube `h ⊗ h ⊗ h` of `SL_n(K)` through a map `H` onto `SL_n(K)`,
and `σ` is, in the tensor basis of `V ⊗ V`, `H(g)^{[1]} ⊗ H(g)` with entrywise squared matrices
in the first factor. -/
theorem filt2_of_coords (h2 : (2 : K) = 0) (hn : 8 ≤ n) (ρ : Representation K G W)
    (σ : Representation K G ((Fin n → K) ⊗[K] (Fin n → K))) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    (hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, H g = h)
    (hσ : ∀ g y, (basis2 n K).equivFun (σ g y) =
      ((H g).map (· ^ 2) ⊗ₖ H g) *ᵥ (basis2 n K).equivFun y) :
    let c : Submodule K (Idx n → K) → Submodule K W := fun M => M.comap (e : W →ₗ[K] Idx n → K)
    let t : ((Idx n → K) →ₗ[K] (Idx n → K)) → (W →ₗ[K] W) := fun F =>
      (e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ F ∘ₗ (e : W →ₗ[K] Idx n → K)
    Filt2 ρ σ (c E2) (c E1) (c R2) (c Gam3) (c Lam2) (t cyc) (t ps2)
      (((basis2 n K).equivFun.symm : (Fin n × Fin n → K) →ₗ[K] _) ∘ₗ phi2 ∘ₗ
        (e : W →ₗ[K] Idx n → K)) := by
  intro c t
  have he' : ∀ g y, ρ g (e.symm y) = e.symm (act (H g) y) := fun g y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have teq : ∀ F : (Idx n → K) →ₗ[K] (Idx n → K), (∀ h f, F (act h f) = act h (F f)) →
      ∀ g x, t F (ρ g x) = ρ g (t F x) := fun F hF g x => by
    simp only [t, LinearMap.comp_apply, LinearEquiv.coe_coe, he, hF, he']
  have tmem : ∀ (F : (Idx n → K) →ₗ[K] (Idx n → K)) (M : Submodule K (Idx n → K)) (x : W),
      t F x ∈ c M ↔ F (e x) ∈ M := fun F M x => by
    simp only [c, t, Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  have tzero : ∀ (F : (Idx n → K) →ₗ[K] (Idx n → K)) (x : W), t F x = 0 ↔ F (e x) = 0 :=
    fun F x => by
      simp only [t, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  have cmono : ∀ {M M' : Submodule K (Idx n → K)}, M ≤ M' → c M ≤ c M' :=
    fun h => Submodule.comap_mono h
  refine
    { invE := inv_comap3 e he allInv_E2
      invE1 := inv_comap3 e he allInv_E1
      invR := inv_comap3 e he allInv_R2
      invGam := inv_comap3 e he allInv_Gam3
      invLam := inv_comap3 e he allInv_Lam2
      eqcs := teq cyc cyc_act
      eqψ := teq ps2 ps2_act
      eqd := fun g x hx => ?_
      csker := fun x h0 => (tzero cyc x).1 h0
      csR := fun x => (tmem cyc R2 x).2 ⟨e x, rfl⟩
      E1E := cmono ((e1_le h2).trans inf_le_left)
      ψE_ker := fun x hx h0 => e2tp_le_e1 h2 hx (tp3_of_ps2 h2 ((tzero ps2 x).1 h0))
      ψE := fun x hx => (tmem ps2 E1 x).2 (ps2_mem_E1 hx)
      GamR := cmono (gam3_le_R2 h2)
      ψR_ker := fun x hx h0 => gam3_of_R2 h2 hx ((tzero ps2 x).1 h0)
      ψR := fun x hx => (tmem ps2 Lam2 x).2 (ps2_mem_Lam2 hx)
      LamGam := cmono lam2_le_gam3
      dker := fun x hx h0 => ?_
      simpE1 := simp_comap3 e he hsurj fun Y hY hYS => e1_simple h2 hn hY hYS
      simpLam := simp_comap3 e he hsurj fun Y hY hYS => lam2_simple h2 hn hY hYS }
  · apply (basis2 n K).equivFun.injective
    have hG := mem_Gam3.1 (show e x ∈ Gam3 from hx)
    have hf : ∀ a b c', e x (b, a, c') = e x (a, b, c') := fun a b c' => by
      rw [hG.1 b c' a, ← hG.2 b c' a]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he, hσ,
      phi2_act h2 hf]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h0
    exact gamZero_le_lam2 hx fun i j => congrFun h0 (i, j)

end Filt

/-! ## The pure cube of `SL_n(K)`, `p = 2` -/

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The pure cube of `SL_n(K)` in characteristic two** (`cubic:binary-pure-powers`, the case `p = 2`
of the type-`A` pure cube, with the socle argument of `cubic:socle-witness`). Let `D = SL_n(K)`
(`n ≥ 64`) over a finite field `K` of characteristic `2`, as the one-factor product
`KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of three twisted natural
modules, or of three twisted dual modules, whose exponents are congruent modulo `[K : F_p]`. If a
simple subquotient `N/P` of `T` does not occur in degree at most two, there is a `D`-submodule
`Q ≤ T` that has a simple subquotient isomorphic to `N/P` and every simple subquotient of which
occurs in degree at most two or is isomorphic to `N/P`. -/
theorem cubic_witness_linear_char2 (hp : p = 2) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (hd₁₂ : s₁.2.2 = s₂.2.2) (hd₁₃ : s₁.2.2 = s₃.2.2) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  classical
  intro ρT N P hs hnd
  set r := s₁.2.1
  set d := s₁.2.2
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
  have hρ : ∀ g, ρT g = TensorProduct.map (Matrix.mulVecLin (Hm p r d g))
      (TensorProduct.map (Matrix.mulVecLin (Hm p r d g)) (Matrix.mulVecLin (Hm p r d g))) := by
    intro g
    simp only [ρT, cubeRep, Representation.tprod_apply]
    rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₁₂, sRep_eq_Hm h₁₃, ← hd₁₂, ← hd₁₃]
  set e := (basisT n K).equivFun with he_def
  have he : ∀ g x, e (ρT g x) = act (Hm p r d g) (e x) :=
    fun g x => by rw [hρ]; exact basisT_equivariant _ x
  have hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, Hm p r d g = h := by
    intro h hh
    obtain ⟨g₀, hg₀, hφ⟩ := exists_phi_eq (p := p) r d hh
    exact ⟨fun _ => ⟨g₀, hg₀⟩, hφ⟩
  let σ := (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p
    ((0 : Fin 1), r + 1, d)).tprod
    (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p
      ((0 : Fin 1), r, d))
  have hσ : ∀ g y, (basis2 n K).equivFun (σ g y) =
      ((Hm p r d g).map (· ^ 2) ⊗ₖ Hm p r d g) *ᵥ (basis2 n K).equivFun y := by
    intro g y
    have hpow : (fun x : K => x ^ p) = fun x => x ^ 2 := by funext x; rw [hp]
    have h1 : Hm p (r + 1) d g = (Hm p r d g).map (· ^ 2) := by
      simp only [Hm]
      rw [twistDualHom_succ, hpow]
    simp only [σ, Representation.tprod_apply]
    rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm (Nat.ModEq.refl _)]
    simp only
    rw [h1]
    exact basis2_equivariant _ _ y
  have H := filt2_of_coords h2 (by omega) ρT σ e (Hm p r d) he hsurj hσ
  exact witness2 H (OccursDeg2 (p := p) ρT)
    (fun N P _ h => by
      obtain ⟨N', P', hs', hi⟩ := h
      exact ⟨some ((0 : Fin 1), r + 1, d), some ((0 : Fin 1), r, d), N', P', hs', hi⟩) hs hnd

end Main

end GroupIso.W16Ax
