import GroupIso.ThreeTensor.Alg3.W16Ax.Linear2
import GroupIso.ThreeTensor.Alg3.W17Ax.Char2
import GroupIso.ThreeTensor.Alg3.W13Ax.UTransfer

/-!
# Witnesses in coordinates for groups with the invariant subspaces of `SL_n(K)`, `p = 2, 3`

The proofs for `SL_n(K)` in characteristic `2` and `3` (`W16Ax/Linear2.lean`,
`W16Ax/Linear3.lean`, `W17Ax/Odd.lean`, `W17Ax/Char2.lean`) use the surjection onto `SL_n(K)` only
to see that a subspace invariant under the group is invariant under `SL_n(K)`. This file restates
their coordinate steps for a representation `ρ` of any group `G` which is, in coordinates, the pure
cube (`act`) or the mixed product (`actM`) of matrices `H g` of determinant one whose invariant
subspaces on the cube are those of `SL_n(K)` (`hspan`), as `W13Ax/UTransfer.lean` does for
`p > 3`:

* `filt3_of_coords'`, `filt2_of_coords'`: the filtrations of the pure cube in characteristic `3`
  (`cubic:ternary-pure-powers`: `Γ³V` and the image of `Λ³V`) and `2` (`cubic:binary-pure-powers`: the position
  summands `e V^{⊗3}` and `(1 - e) V^{⊗3}`);
* `witness_coords_any'`: the mixed product in odd characteristic (`cubic:mixed-powers`, the
  contraction kernels of the symmetric and alternating summands);
* `witness_mixed2'`: the mixed product in characteristic `2` (`cubic:mixed-powers`, the contraction
  kernel on the alternating tensors).

They are applied to the special unitary groups over fields whose fixed field has at least four
elements (`USpanLow.lean`, `UCubeLow.lean`). All proved.
-/

namespace GroupIso.W19Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax GroupIso.W12Ax GroupIso.W13Ax
  GroupIso.W16Ax GroupIso.W17Ax Matrix
open scoped TensorProduct Kronecker

section Transfer

variable {K : Type} [Field K] {n : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- `W16Ax.simp_comap3` for a subspace `S` of the cube that is simple for the matrices `H g`
(wave 22: the hypothesis is the simplicity for the group, not the comparison with `SL_n(K)`). -/
theorem simp_comap3' {ρ : Representation K G W} (e : W ≃ₗ[K] (Idx n → K))
    {H : G → Matrix (Fin n) (Fin n) K} (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    {S : Submodule K (Idx n → K)} (hS : ∀ Y : Submodule K (Idx n → K),
      (∀ g, ∀ y ∈ Y, act (H g) y ∈ Y) → Y ≤ S → Y = ⊥ ∨ Y = S) :
    ∀ X : Submodule K W, X ≤ S.comap (e : W →ₗ[K] Idx n → K) → Inv ρ X →
      X = ⊥ ∨ X = S.comap (e : W →ₗ[K] Idx n → K) := by
  intro X hXS hX
  set Y := X.map (e : W →ₗ[K] Idx n → K) with hY
  have hYinv : ∀ g, ∀ y ∈ Y, act (H g) y ∈ Y := by
    intro g y hy
    obtain ⟨x, hx, rfl⟩ := hy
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

section Filt

variable {K : Type} [Field K] {n : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- **The filtration data of the cube in characteristic three** (`W16Ax.filt3_of_coords` with the
simplicity of `GamP3` and `Lam3` for the matrices `H g` in place of a surjection onto
`SL_n(K)`). -/
theorem filt3_of_coords' (h3 : (3 : K) = 0) (_hn : 8 ≤ n) (ρ : Representation K G W)
    (σ : Representation K G (Fin n → K)) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    (hsG : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (H g) y ∈ Y) → Y ≤ GamP3 →
      Y = ⊥ ∨ Y = GamP3)
    (hsL : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (H g) y ∈ Y) → Y ≤ Lam3 →
      Y = ⊥ ∨ Y = Lam3)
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
      simpGamP := simp_comap3' e he hsG
      simpLam := simp_comap3' e he hsL }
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

/-- **The filtration data of the cube in characteristic two** (`W16Ax.filt2_of_coords` with the
simplicity of `E1` and `Lam2` for the matrices `H g` in place of a surjection onto
`SL_n(K)`). -/
theorem filt2_of_coords' (h2 : (2 : K) = 0) (_hn : 8 ≤ n) (ρ : Representation K G W)
    (σ : Representation K G ((Fin n → K) ⊗[K] (Fin n → K))) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    (hsE : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (H g) y ∈ Y) → Y ≤ E1 →
      Y = ⊥ ∨ Y = E1)
    (hsL : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (H g) y ∈ Y) → Y ≤ Lam2 →
      Y = ⊥ ∨ Y = Lam2)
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
      simpE1 := simp_comap3' e he hsE
      simpLam := simp_comap3' e he hsL }
  · apply (basis2 n K).equivFun.injective
    have hG := mem_Gam3.1 (show e x ∈ Gam3 from hx)
    have hf : ∀ a b c', e x (b, a, c') = e x (a, b, c') := fun a b c' => by
      rw [hG.1 b c' a, ← hG.2 b c' a]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he, hσ,
      phi2_act h2 hf]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h0
    exact gamZero_le_lam2 hx fun i j => congrFun h0 (i, j)

end Filt

section Mixed

variable {K : Type} [Field K] {n : ℕ} {G W : Type*} [Group G]
  [AddCommGroup W] [Module K W]

/-- `W13Ax.simple_comap'` for a layer `B / A` that is simple for the matrices `H g` (wave 22). -/
theorem simple_comapG {ρ : Representation K G W} (e : W ≃ₗ[K] (Idx n → K))
    {H : G → Matrix (Fin n) (Fin n) K} (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    {A B : Submodule K (Idx n → K)}
    (hsimp : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (H g) y ∈ Y) → A ≤ Y → Y ≤ B →
      Y = A ∨ Y = B)
    (X : Submodule K W) (hA : A.comap (e : W →ₗ[K] Idx n → K) ≤ X)
    (hB : X ≤ B.comap (e : W →ₗ[K] Idx n → K)) (hX : Inv ρ X) :
    X = A.comap (e : W →ₗ[K] Idx n → K) ∨ X = B.comap (e : W →ₗ[K] Idx n → K) := by
  set Y := X.map (e : W →ₗ[K] Idx n → K) with hY
  have hYinv : ∀ g, ∀ y ∈ Y, actM (H g) y ∈ Y := by
    intro g y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨ρ g x, hX g x hx, he g x⟩
  have hAY : A ≤ Y := fun y hy => ⟨e.symm y, hA (by simpa using hy), by simp⟩
  have hYB : Y ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hB hx
  have hXY : X = Y.comap (e : W →ₗ[K] Idx n → K) :=
    (Submodule.comap_map_eq_of_injective e.injective X).symm
  rcases hsimp Y hYinv hAY hYB with h | h
  · left; rw [hXY, h]
  · right; rw [hXY, h]

/-- **The mixed product in coordinates, odd characteristic** (`W17Ax.witness_coords_any` with
the simplicity of `Kp / Ap` and `Km / Am` for the matrices `H g` in place of a surjection onto
`SL_n(K)`). -/
theorem witness_coords_any' (hn : 8 ≤ n) (h2 : (2 : K) ≠ 0)
    (ρ : Representation K G W) (σ : Representation K G (Fin n → K)) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    (hdet : ∀ g, (H g).det = 1)
    (hsP : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (H g) y ∈ Y) → Ap ≤ Y → Y ≤ Kp →
      Y = Ap ∨ Y = Kp)
    (hsM : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (H g) y ∈ Y) → Am ≤ Y → Y ≤ Km →
      Y = Am ∨ Y = Km)
    (hσ : ∀ g v, σ g v = H g *ᵥ v) (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have he' : ∀ g y, ρ g (e.symm y) = e.symm (actM (H g) y) := fun g y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let c : W →ₗ[K] (Fin n → K) := con ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hc : ∀ g x, c (ρ g x) = σ g (c x) := fun g x => by
    simp only [c, LinearMap.comp_apply, LinearEquiv.coe_coe, he, con_actM (hdet g), hσ]
  let π : W →ₗ[K] W := (e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ pm ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hπ : ∀ g x, π (ρ g x) = ρ g (π x) := fun g x => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, he, pm_actM, he']
  have hπker : ∀ x, π x = 0 → x ∈ Tp.comap (e : W →ₗ[K] Idx n → K) := fun x h0 => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h0
    exact mem_Tp_of_pm h2 h0
  have hπT : ∀ x, π x ∈ Tm.comap (e : W →ₗ[K] Idx n → K) := fun x => by
    change e (e.symm (pm (e x))) ∈ Tm
    rw [LinearEquiv.apply_symm_apply]
    exact pm_mem_Tm _
  have hins : ∀ s : K, ∀ g v, (e.symm : (Idx n → K) →ₗ[K] W) (insS s (σ g v)) =
      ρ g ((e.symm : (Idx n → K) →ₗ[K] W) (insS s v)) := fun s g v => by
    simp only [LinearEquiv.coe_coe, he', hσ, insS_actM (hdet g)]
  have hinj : ∀ s : K, Function.Injective
      ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insS s) := fun s =>
    e.symm.injective.comp (insS_injective (by omega) s)
  have hrange : ∀ (s : K) (A : Submodule K (Idx n → K)), A ≤ LinearMap.range (insS s) →
      A.comap (e : W →ₗ[K] Idx n → K) ≤
        LinearMap.range ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insS s) := by
    intro s A hA x hx
    obtain ⟨v, hv⟩ := hA hx
    refine ⟨v, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, LinearEquiv.symm_apply_apply]
  have Hp : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insP)
      (Tp.comap (e : W →ₗ[K] Idx n → K)) (Kp.comap (e : W →ₗ[K] Idx n → K))
      (Ap.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Kp, inv_comap e he hdet slInv_Ap,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj 1, hins 1, hrange 1 Ap inf_le_right, ?_⟩
    exact simple_comapG e he hsP
  have Hm : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insM)
      (Tm.comap (e : W →ₗ[K] Idx n → K)) (Km.comap (e : W →ₗ[K] Idx n → K))
      (Am.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Km, inv_comap e he hdet slInv_Am,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj (-1), hins (-1), hrange (-1) Am inf_le_right, ?_⟩
    exact simple_comapG e he hsM
  exact witness_two Deg hDeg hc (inv_comap e he hdet slInv_Tp) π hπ hπker hπT Hp Hm hs hnd


/-- **The mixed product in coordinates, characteristic two** (the coordinate part of
`W17Ax.witness_cube_char2`, `cubic:mixed-powers`, for a group whose matrices make `KA / AA`
simple): `σ` is the natural module and `σ'` is `V^{[1]} ⊗ V^*` through `H`. -/
theorem witness_mixed2' (h2 : (2 : K) = 0) (hn : 64 ≤ n) (ρT : Representation K G W)
    (σ : Representation K G (Fin n → K))
    (σ' : Representation K G ((Fin n → K) ⊗[K] (Fin n → K))) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρT g x) = actM (H g) (e x))
    (hdet : ∀ g, (H g).det = 1)
    (hsA : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (H g) y ∈ Y) → AA ≤ Y → Y ≤ KA →
      Y = AA ∨ Y = KA)
    (hσ : ∀ g v, σ g v = H g *ᵥ v)
    (hσ' : ∀ g y, (W16Ax.basis2 n K).equivFun (σ' g y) =
      ((H g).map (· ^ 2) ⊗ₖ ((H g)⁻¹)ᵀ) *ᵥ (W16Ax.basis2 n K).equivFun y)
    (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρT N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρT N P σ N' P') → Deg N P)
    (hDeg' : ∀ N P, IsSimpleSubquot ρT N P →
      (∃ N' P', IsSimpleSubquot σ' N' P' ∧ SubquotIso ρT N P σ' N' P') → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρT N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρT Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' → Deg N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  have he' : ∀ g y, ρT g (e.symm y) = e.symm (actM (H g) y) := fun g y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  -- the maps
  let c : W →ₗ[K] (Fin n → K) := con ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hc : ∀ g x, c (ρT g x) = σ g (c x) := fun g x => by
    simp only [c, LinearMap.comp_apply, LinearEquiv.coe_coe, he, con_actM (hdet g), hσ]
  let u : W →ₗ[K] W := (e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ (LinearMap.id - swp) ∘ₗ
    (e : W →ₗ[K] Idx n → K)
  have hu : ∀ g x, u (ρT g x) = ρT g (u x) := fun g x => by
    simp only [u, LinearMap.comp_apply, LinearEquiv.coe_coe, he, he', LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, swp_actM]
  have huker : ∀ x, u x = 0 → x ∈ Tp.comap (e : W →ₗ[K] Idx n → K) := fun x h0 => by
    simp only [u, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h0
    exact mem_Tp.2 h0.symm
  have huA : ∀ x, u x ∈ Alt.comap (e : W →ₗ[K] Idx n → K) := fun x => by
    change e (e.symm _) ∈ Alt
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨e x, rfl⟩
  let dd : W →ₗ[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
    ((W16Ax.basis2 n K).equivFun.symm : (Fin n × Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] (Fin n → K))) ∘ₗ
    W16Ax.phi2 ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hdd : ∀ g, ∀ x ∈ Tp.comap (e : W →ₗ[K] Idx n → K), dd (ρT g x) = σ' g (dd x) := by
    intro g x hx
    apply (W16Ax.basis2 n K).equivFun.injective
    have hf : ∀ a b c', e x (b, a, c') = e x (a, b, c') := mem_Tp'.1 hx
    simp only [dd, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he,
      hσ', actM, phi2_act3 h2 hf]
  have hddker : ∀ x ∈ Tp.comap (e : W →ₗ[K] Idx n → K), dd x = 0 →
      x ∈ Alt.comap (e : W →ₗ[K] Idx n → K) := by
    intro x hx h0
    simp only [dd, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h0
    exact mem_Alt_of_Tp h2 hx fun i j => congrFun h0 (i, j)
  have hins : ∀ g v, (e.symm : (Idx n → K) →ₗ[K] W) (insM (σ g v)) =
      ρT g ((e.symm : (Idx n → K) →ₗ[K] W) (insM v)) := fun g v => by
    simp only [LinearEquiv.coe_coe, he', hσ, insS_actM (hdet g)]
  have HA : Half ρT σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insM)
      (Alt.comap (e : W →ₗ[K] Idx n → K)) (KA.comap (e : W →ₗ[K] Idx n → K))
      (AA.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_KA, inv_comap e he hdet slInv_AA,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, e.symm.injective.comp (insS_injective (by omega) _), hins, ?_,
      simple_comapG e he hsA⟩
    intro x hx
    obtain ⟨v, hv⟩ := (show e x ∈ AA from hx).2
    refine ⟨v, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, LinearEquiv.symm_apply_apply]
  exact witness_m2 u dd (inv_comap e he hdet slInv_Tp) (inv_comap e he hdet slInv_Alt) hu huker
    huA hdd hddker (Submodule.comap_mono (alt_le_Tp h2)) hc HA Deg hDeg hDeg' hs hnd

end Mixed

end GroupIso.W19Ax
