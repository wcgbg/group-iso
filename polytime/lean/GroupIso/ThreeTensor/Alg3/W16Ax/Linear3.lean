import GroupIso.ThreeTensor.Alg3.W12Ax.MLinear
import GroupIso.ThreeTensor.Alg3.W16Ax.Lower
import GroupIso.ThreeTensor.Alg3.W16Ax.Frob
import GroupIso.ThreeTensor.Alg3.W16Ax.Classify

/-!
# The pure cube of `SL_n(K)` in characteristic three

`cubic_witness_linear_char3`: for `D = SL_n(K)` (`n ≥ 64`) over a finite field `K` of
characteristic `3` (any size, `F_3` included) and a cubic product `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of
three twisted natural modules, or of three twisted dual modules, whose exponents are congruent
modulo `[K : F_p]`, every simple subquotient `N/P` of `T` that does not occur in degree at most two
has an actual submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`. This is
the case `p = 3` of the type-`A` pure cube, `cubic:ternary-pure-powers` ("For `p = 3`, `L(3ω₁) = V^{[1]}`
is already on the lower-degree list. Use the actual invariant-tensor submodule
`Γ³V = (V^{⊗3})^{S_3}` and the image of the alternating insertion `Λ³V ↪ V^{⊗3}` ... These
submodules again give both required embeddings"). Proof:

* in the tensor basis the cube is `h ↦ h ⊗ h ⊗ h` with `h` running over `SL_n(K)` (as for
  `GroupIso.W11Ax.cubic_witness_linear`);
* the position operators give the filtration of `W16Ax/Classify.lean`: `Γ³V` (`Gam3`), the
  invariant tensors with zero diagonal (`GamP3`), the image of `Λ³V` (`Lam3`) and the kernels of
  the cyclic sum on the two halves (`W16Ax/Pos.lean`);
* `GamP3` and `Lam3` are simple (`W16Ax/Lower.lean`, by root elements and permutation matrices,
  without weights), and `Γ³V / GamP3 ↪ V^{[r+1]}` by the diagonal (`W16Ax/Frob.lean`), a module of
  degree one;
* hence every simple subquotient of `T` is of degree one, isomorphic to `GamP3` or to `Lam3`, and
  `Γ³V` or `Lam3` is the actual submodule (`witness3`).

Instead of the highest weights of main.tex (`ω₁ + ω₂` with its one-dimensional Levi middle weight,
`ω₃`), the proof shows directly that the two layers are simple; their weight multiplicities are
not needed.
-/

namespace GroupIso.W16Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax GroupIso.W12Ax Matrix
open scoped TensorProduct Kronecker

/-! ## Frobenius twist of the matrices of a basic module -/

section Twist

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem twistHom_succ (r : ℕ) (X : GL (Fin n) K) :
    ((twistHom p n (r + 1) X : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((twistHom p n r X : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (· ^ p) := by
  ext i j
  simp only [twistHom, Matrix.map_apply]
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply,
    iterateFrobenius_def, iterateFrobenius_def, pow_succ, pow_mul]

/-- The matrices of `V^{[r+1]}` (or its dual) are the entrywise `p`-th powers of those of
`V^{[r]}` (or its dual). -/
theorem twistDualHom_succ (r : ℕ) (d : Bool) (X : GL (Fin n) K) :
    ((twistDualHom p n (r + 1) d X : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((twistDualHom p n r d X : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (· ^ p) := by
  cases d with
  | false => exact twistHom_succ r X
  | true =>
    simp only [twistDualHom, ite_true, MonoidHom.comp_apply]
    change ((((twistHom p n (r + 1) X)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ =
      (((((twistHom p n r X)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ).map (· ^ p)
    rw [← map_inv, ← map_inv, twistHom_succ, Matrix.transpose_map]

end Twist

/-! ## Transfer of simplicity from the coordinates -/

section Transfer

variable {K : Type} [Field K] {n : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

theorem inv_comap3 {ρ : Representation K G W} (e : W ≃ₗ[K] (Idx n → K))
    {H : G → Matrix (Fin n) (Fin n) K} (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    {M : Submodule K (Idx n → K)} (hM : AllInv M) :
    Inv ρ (M.comap (e : W →ₗ[K] Idx n → K)) := fun g x hx => by
  change e (ρ g x) ∈ M
  rw [he]
  exact hM _ _ hx

theorem simp_comap3 {ρ : Representation K G W} (e : W ≃ₗ[K] (Idx n → K))
    {H : G → Matrix (Fin n) (Fin n) K} (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    (hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, H g = h)
    {S : Submodule K (Idx n → K)} (hS : ∀ Y : Submodule K (Idx n → K), SLInv Y → Y ≤ S →
      Y = ⊥ ∨ Y = S) :
    ∀ X : Submodule K W, X ≤ S.comap (e : W →ₗ[K] Idx n → K) → Inv ρ X →
      X = ⊥ ∨ X = S.comap (e : W →ₗ[K] Idx n → K) := by
  intro X hXS hX
  set Y := X.map (e : W →ₗ[K] Idx n → K) with hY
  have hYinv : SLInv Y := by
    intro h hh y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hsurj h hh
    exact ⟨ρ g x, hX g x hx, he g x⟩
  have hYS : Y ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hXS hx
  have hXY : X = Y.comap (e : W →ₗ[K] Idx n → K) :=
    (Submodule.comap_map_eq_of_injective e.injective X).symm
  rcases hS Y hYinv hYS with h | h
  · left
    rw [hXY, h, Submodule.comap_bot, LinearMap.ker_eq_bot.2 e.injective]
  · right; rw [hXY, h]

end Transfer

/-! ## The filtration of the cube -/

section Filt

variable {K : Type} [Field K] {n : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- **The filtration data of the cube in characteristic three**, transferred from the coordinates:
`ρ` is, in coordinates `e`, the cube `h ⊗ h ⊗ h` of `SL_n(K)` through a map `H` onto `SL_n(K)`,
and `σ` is `V` with the entrywise cubed matrices `H(g)^{[1]}`. -/
theorem filt3_of_coords (h3 : (3 : K) = 0) (hn : 8 ≤ n) (ρ : Representation K G W)
    (σ : Representation K G (Fin n → K)) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    (hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, H g = h)
    (hσ : ∀ g v, σ g v = (H g).map (· ^ 3) *ᵥ v) :
    let c : Submodule K (Idx n → K) → Submodule K W := fun M => M.comap (e : W →ₗ[K] Idx n → K)
    let t : ((Idx n → K) →ₗ[K] (Idx n → K)) → (W →ₗ[K] W) := fun F =>
      (e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ F ∘ₗ (e : W →ₗ[K] Idx n → K)
    Filt3 ρ σ (c Tp3) (c Tm3) (c Zp3) (c Zm3) (c Gam3) (c GamP3) (c Lam3) (t pi3) (t cyc) (t psi)
      (diag3 ∘ₗ (e : W →ₗ[K] Idx n → K)) := by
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
  have cmem : ∀ (M : Submodule K (Idx n → K)) (x : W), x ∈ c M ↔ e x ∈ M := fun M x => Iff.rfl
  have cmono : ∀ {M M' : Submodule K (Idx n → K)}, M ≤ M' → c M ≤ c M' :=
    fun h => Submodule.comap_mono h
  refine
    { invTp := inv_comap3 e he allInv_Tp3
      invZp := inv_comap3 e he allInv_Zp3
      invZm := inv_comap3 e he allInv_Zm3
      invGam := inv_comap3 e he allInv_Gam3
      invGamP := inv_comap3 e he allInv_GamP3
      invLam := inv_comap3 e he allInv_Lam3
      eqπ := teq pi3 pi3_act
      eqcs := teq cyc cyc_act
      eqψ := teq psi psi_act
      eqd := fun g x hx => ?_
      πker := fun x h0 => ?_
      πT := fun x => ?_
      csTp_ker := fun x hx h0 => ?_
      csTp := fun x hx => ?_
      ZpTp := cmono inf_le_left
      ψZp_ker := fun x hx h0 => ?_
      ψZp := fun x hx => ?_
      GamZp := cmono (gam3_le_zp3 h3)
      dker := fun x hx h0 => diag3_ker hx h0
      GamPGam := cmono gamP3_le_gam3
      csTm_ker := fun x hx h0 => ?_
      csTm := fun x hx => ?_
      ZmTm := cmono inf_le_left
      ψZm_ker := fun x hx h0 => ?_
      ψZm := fun x hx => ?_
      LamZm := cmono (lam3_le_zm3 h3)
      simpGamP := simp_comap3 e he hsurj fun Y hY hYS => gamP3_simple hn h3 hY hYS
      simpLam := simp_comap3 e he hsurj fun Y hY hYS =>
        lam3_simple hn (two_ne_zero_of h3) hY hYS }
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hσ]
    exact diag3_act h3 hx _
  · exact (tzero pi3 x).1 h0
  · rw [tmem]
    simp only [Tm3, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, pi3,
      LinearMap.sub_apply, map_sub]
    have : sw (sw (e x)) = e x := rfl
    rw [this]
    abel
  · exact ⟨hx, LinearMap.mem_ker.2 ((tzero cyc x).1 h0)⟩
  · rw [tmem]; exact ⟨e x, hx, rfl⟩
  · exact ⟨hx.1, mem_rotKer.2 (rot_of_psi ((tzero psi x).1 h0))⟩
  · rw [tmem]; exact alt3_le_lam3 h3 (psi_mem_Alt3 h3 hx)
  · exact ⟨hx, LinearMap.mem_ker.2 ((tzero cyc x).1 h0)⟩
  · rw [tmem]; exact ⟨e x, hx, rfl⟩
  · exact alt3_le_lam3 h3 ⟨hx.1, mem_rotKer.2 (rot_of_psi ((tzero psi x).1 h0))⟩
  · rw [tmem]; exact symZero_le_gamP3 (psi_mem_Gam3 h3 hx) (psi_diag _)

end Filt

/-! ## The pure cube of `SL_n(K)`, `p = 3` -/

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The pure cube of `SL_n(K)` in characteristic three** (`cubic:ternary-pure-powers`, the case `p = 3`
of the type-`A` pure cube, with the socle argument of `cubic:socle-witness`). Let `D = SL_n(K)`
(`n ≥ 64`) over a finite field `K` of characteristic `3`, as the one-factor product
`KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of three twisted natural
modules, or of three twisted dual modules, whose exponents are congruent modulo `[K : F_p]`. If a
simple subquotient `N/P` of `T` does not occur in degree at most two, there is a `D`-submodule
`Q ≤ T` that has a simple subquotient isomorphic to `N/P` and every simple subquotient of which
occurs in degree at most two or is isomorphic to `N/P`. -/
theorem cubic_witness_linear_char3 (hp : p = 3) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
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
  have h3 : (3 : K) = 0 := by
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
  let σ := sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p
    ((0 : Fin 1), r + 1, d)
  have hσ : ∀ g v, σ g v = (Hm p r d g).map (· ^ 3) *ᵥ v := by
    intro g v
    simp only [σ]
    rw [sRep_eq_Hm (Nat.ModEq.refl _)]
    simp only [Matrix.mulVecLin_apply, Hm]
    have hpow : (fun x : K => x ^ p) = fun x => x ^ 3 := by funext x; rw [hp]
    rw [twistDualHom_succ, hpow]
  have H := filt3_of_coords h3 (by omega) ρT σ e (Hm p r d) he hsurj hσ
  exact witness3 H (OccursDeg2 (p := p) ρT)
    (fun N P hs h => occursDeg2_of_slot ρT ((0 : Fin 1), r + 1, d) hs h) hs hnd

end Main

end GroupIso.W16Ax
