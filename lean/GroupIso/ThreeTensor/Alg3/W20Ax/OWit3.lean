import GroupIso.ThreeTensor.Alg3.W20Ax.OGam
import GroupIso.ThreeTensor.Alg3.W18Ax.Cls

/-!
# Witnesses for the orthogonal cube in characteristic three, in coordinates

`witness_om3`: let a representation `ρ` of a group `G` be, in coordinates `e`, the cube
`V ⊗ V ⊗ V` of matrices `φ(g)`, isometries of the standard symmetric form `Go d` (`GroupIso.W15Ax`,
at least nine hyperbolic classes) that run over the commutators of isometries (the derived group
`Ω`), over a field with `3 = 0`; let `σ` be the natural module and `σ₁` its Frobenius twist
(entrywise cubes) through `φ`. Then every simple subquotient of `ρ` that is not of degree type has
an actual submodule witness for the socle argument of `cubic:socle-witness`. This is the
orthogonal case of `cubic:ternary-pure-powers` ("For `p = 3`, `L(3ω₁) = V^{[1]}` is already on the
lower-degree list. Use the actual invariant-tensor submodule `Γ³V` and the image of the
alternating insertion `Λ³V ↪ V^{⊗3}` ... These submodules again give both required embeddings").
Proof, with the position operators of `W18Ax/Pos.lean` (over any letter type):

* `T = Tp ⊕ Tm`; `Tp ⊇ Zp ⊇ Γ³V ⊇ GamP` with `Tp / Zp ↪ GamP` (by `cyc`), `Zp / Γ³V ↪ Alt` (by
  `psi`) and `Γ³V / GamP ↪ V^{[1]}` (by the diagonal); `Tm ⊇ Zm ⊇ Alt` with `Tm / Zm ↪ Alt` and
  `Zm / Alt ↪ GamP` (as for the symplectic groups, `GroupIso.W18Ax.witness_sp3`);
* for the orthogonal groups the roles are exchanged: `GamP` is a half (the contraction `c₁₂` onto
  `V`, the insertion `insG` of `V` and the simple layer `KG / AG`, `gamO_simple`, the type
  `ω₁ + ω₂`), and `Alt` is simple (`altO_simple`, the type `ω₃`);
* hence every simple subquotient is of degree one or isomorphic to `KG / AG` or to `Alt`, and
  `Γ³V`, resp. `Alt` (the image of `Λ³V`), is the witness.

All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax GroupIso.W14Ax GroupIso.W15Ax
  GroupIso.W18Ax Matrix

section Transfer

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K} {G W : Type*} [Group G]
  [AddCommGroup W] [Module K W] {ρ : Representation K G W} (e : W ≃ₗ[K] (I3 (OL m k) → K))
  {φ : G → Matrix (OL m k) (OL m k) K} (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)

include he

theorem inv_comapO {M : Submodule K (I3 (OL m k) → K)}
    (hM : ∀ g, ∀ f ∈ M, kr (φ g) (φ g) (φ g) *ᵥ f ∈ M) :
    Inv ρ (M.comap (e : W →ₗ[K] I3 (OL m k) → K)) := fun g x hx => by
  change e (ρ g x) ∈ M
  rw [he]
  exact hM g _ hx

theorem simple_transferO
    (hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (OL m k) (OL m k) K, IsO d g₁ → IsO d g₂ → g₁ * g₁' = 1 →
      g₂ * g₂' = 1 → ∃ g, φ g = g₁ * g₂ * g₁' * g₂')
    {A B : Submodule K (I3 (OL m k) → K)}
    (hAB : ∀ Y : Submodule K (I3 (OL m k) → K), OmInv d Y → A ≤ Y → Y ≤ B → Y = A ∨ Y = B) :
    ∀ X : Submodule K W, A.comap (e : W →ₗ[K] I3 (OL m k) → K) ≤ X →
      X ≤ B.comap (e : W →ₗ[K] I3 (OL m k) → K) → Inv ρ X →
      X = A.comap (e : W →ₗ[K] I3 (OL m k) → K) ∨ X = B.comap (e : W →ₗ[K] I3 (OL m k) → K) := by
  intro X hAX hXB hX
  set Y := X.map (e : W →ₗ[K] I3 (OL m k) → K) with hY
  have hYinv : OmInv d Y := by
    intro g₁ g₂ g₁' g₂' h₁ h₂ e₁ e₂ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, hg⟩ := hsurj g₁ g₂ g₁' g₂' h₁ h₂ e₁ e₂
    rw [← hg]
    exact ⟨ρ g x, hX g x hx, he g x⟩
  have hAY : A ≤ Y := fun a ha => ⟨e.symm a, hAX (by simpa using ha), by simp⟩
  have hYB : Y ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hXB hx
  have hXY : X = Y.comap (e : W →ₗ[K] I3 (OL m k) → K) :=
    (Submodule.comap_map_eq_of_injective e.injective X).symm
  rcases hAB Y hYinv hAY hYB with h | h
  · left; rw [hXY, h]
  · right; rw [hXY, h]

omit he in
theorem comap_bot_eO :
    (⊥ : Submodule K (I3 (OL m k) → K)).comap (e : W →ₗ[K] I3 (OL m k) → K) = ⊥ := by
  rw [Submodule.comap_bot, LinearMap.ker_eq_bot.2 e.injective]

/-- **The half of the invariant tensors with zero diagonal.** -/
theorem half_gam (hd : ∀ z, d z ≠ 0) (h3 : (3 : K) = 0) (hm : 9 ≤ m) (hO : ∀ g, IsO d (φ g))
    (hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (OL m k) (OL m k) K, IsO d g₁ → IsO d g₂ → g₁ * g₁' = 1 →
      g₂ * g₂' = 1 → ∃ g, φ g = g₁ * g₂ * g₁' * g₂')
    {σ : Representation K G (OL m k → K)} (hσ : ∀ g v, σ g v = φ g *ᵥ v) :
    Half ρ σ (W15Ax.c12 d ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K))
      ((e.symm : (I3 (OL m k) → K) →ₗ[K] W) ∘ₗ insG d)
      ((GamP : Submodule K (I3 (OL m k) → K)).comap (e : W →ₗ[K] I3 (OL m k) → K))
      ((KG d : Submodule K (I3 (OL m k) → K)).comap (e : W →ₗ[K] I3 (OL m k) → K))
      ((AG d : Submodule K (I3 (OL m k) → K)).comap (e : W →ₗ[K] I3 (OL m k) → K)) where
  invK := inv_comapO e he fun g => kG_pres h3 (hO g)
  invA := inv_comapO e he fun g => aG_pres hd h3 (hO g)
  KT := Submodule.comap_mono inf_le_left
  AK := Submodule.comap_mono inf_le_left
  hc := fun x hx h0 => ⟨hx, h0⟩
  inj := e.symm.injective.comp (insG_inj (by omega))
  equiv := fun g v => by
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply, hσ,
      insG_kr hd (hO g)]
  Arange := fun x hx => by
    obtain ⟨v, hv⟩ := hx.2
    exact ⟨v, by simp [hv]⟩
  simple := simple_transferO e he hsurj fun Y hY hAY hYK => gamO_simple hd hY h3 hm hAY hYK

theorem c12_eqO (hO : ∀ g, IsO d (φ g)) {σ : Representation K G (OL m k → K)}
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) :
    ∀ g, ∀ x ∈ (GamP : Submodule K (I3 (OL m k) → K)).comap (e : W →ₗ[K] I3 (OL m k) → K),
      (W15Ax.c12 d ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)) (ρ g x) =
        σ g ((W15Ax.c12 d ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)) x) := fun g x _ => by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hσ]
  exact c12_kr (hO g) _

/-- Conjugating a map of the coordinates. -/
def tLO (F : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)) : W →ₗ[K] W :=
  (e.symm : (I3 (OL m k) → K) →ₗ[K] W) ∘ₗ F ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)

omit he in
theorem tLO_mem (F : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K))
    (M : Submodule K (I3 (OL m k) → K)) (x : W) :
    tLO e F x ∈ M.comap (e : W →ₗ[K] I3 (OL m k) → K) ↔ F (e x) ∈ M := by
  simp only [tLO, Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

omit he in
theorem tLO_zero (F : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)) (x : W) :
    tLO e F x = 0 ↔ F (e x) = 0 := by
  simp only [tLO, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]

theorem tLO_eq {F : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)}
    (hF : ∀ A f, F (kr A A A *ᵥ f) = kr A A A *ᵥ F f) :
    ∀ g x, tLO e F (ρ g x) = ρ g (tLO e F x) := fun g x => by
  have he' : ∀ y, ρ g (e.symm y) = e.symm (kr (φ g) (φ g) (φ g) *ᵥ y) := fun y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [tLO, LinearMap.comp_apply, LinearEquiv.coe_coe, he, hF, he']

end Transfer

/-! ## The witness in characteristic three -/

section Three

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K} {G W : Type*} [Group G]
  [AddCommGroup W] [Module K W]

/-- **Witnesses for the orthogonal cube in coordinates, characteristic three** (`cubic:socle-witness`, `cubic:ternary-pure-powers`, orthogonal case). -/
theorem witness_om3 (h3 : (3 : K) = 0) (hm : 9 ≤ m) (hd : ∀ z, d z ≠ 0)
    (ρ : Representation K G W) (σ σ₁ : Representation K G (OL m k → K))
    (e : W ≃ₗ[K] (I3 (OL m k) → K)) (φ : G → Matrix (OL m k) (OL m k) K)
    (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x) (hO : ∀ g, IsO d (φ g))
    (hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (OL m k) (OL m k) K, IsO d g₁ → IsO d g₂ → g₁ * g₁' = 1 →
      g₂ * g₂' = 1 → ∃ g, φ g = g₁ * g₂ * g₁' * g₂')
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) (hσ₁ : ∀ g v, σ₁ g v = (φ g).map (· ^ 3) *ᵥ v)
    (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ N P → Deg N P)
    (hDeg₁ : ∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ₁ N P → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  set c : Submodule K (I3 (OL m k) → K) → Submodule K W :=
    fun M => M.comap (e : W →ₗ[K] I3 (OL m k) → K) with hc
  have invAll : ∀ {M : Submodule K (I3 (OL m k) → K)}, AllInvL M → Inv ρ (c M) := by
    intro M hM g x hx
    show e (ρ g x) ∈ M
    rw [he]; exact hM _ _ hx
  have h2 := two_ne_zero_of3 h3
  -- the types
  let TD := TypD ρ σ
  let TD₁ := TypD ρ σ₁
  let TG := TypX ρ (c (KG d)) (c (AG d))
  let TA := TypX ρ (c Alt) ⊥
  let T : Submodule K W → Submodule K W → Prop := fun N P => TD N P ∨ TD₁ N P ∨ TG N P ∨ TA N P
  have hT : IsoClosed ρ T := (isoClosed_typD ρ σ).or ((isoClosed_typD ρ σ₁).or
    ((isoClosed_typX ρ _ _).or (isoClosed_typX ρ _ _)))
  -- the simple pieces
  have clA : Cls ρ (c Alt) TA := by
    refine cls_simple fun X hX hXinv => ?_
    have := simple_transferO e he hsurj (A := ⊥) (B := Alt) (fun Y hY _ hYB =>
      altO_simple hd hY h2 hm hYB) X (by rw [comap_bot_eO e]; exact bot_le) hX hXinv
    rwa [comap_bot_eO e] at this
  have clG : Cls ρ (c GamP) (fun N P => TD N P ∨ TG N P) :=
    cls_halfT (c12_eqO e he hO hσ) (half_gam e he hd h3 hm hO hsurj hσ)
  -- `Γ³V`
  have clGam : Cls ρ (c Gam) (fun N P => (TD₁ N P ∨ TD N P) ∨ TG N P) := by
    refine cls_ext_rep (((isoClosed_typD ρ σ₁).or (isoClosed_typD ρ σ)).or (isoClosed_typX ρ _ _))
      (fun N P _ h => Or.inl (Or.inl h)) (invAll (allInvL_GamP h3))
      (Submodule.comap_mono inf_le_left)
      (clG.mono le_rfl fun N P h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
      (diagL ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)) (fun g x hx => ?_) (fun x hx h0 => ⟨hx, h0⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hσ₁]
    exact diagL_kr h3 hx _
  have clAT : Cls ρ (c Alt) T := clA.mono le_rfl fun N P h => Or.inr (Or.inr (Or.inr h))
  have clGT : Cls ρ (c GamP) T := clG.mono le_rfl fun N P h => h.elim Or.inl
    (fun h => Or.inr (Or.inr (Or.inl h)))
  have clGamT : Cls ρ (c Gam) T := clGam.mono le_rfl fun N P h => h.elim
    (fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl) (fun h => Or.inr (Or.inr (Or.inl h)))
  -- `Zp`, `Tp`
  have clZp : Cls ρ (c Zp) T :=
    cls_ext hT (invAll allInvL_Gam) (Submodule.comap_mono (gam_le_zp h3)) clGamT (tLO e psi)
      (tLO_eq e he psi_kr)
      (fun x hx h0 => ⟨hx.1, mem_RotK.2 (rot_of_psi ((tLO_zero e psi x).1 h0))⟩)
      (fun x hx => (tLO_mem e psi _ x).2 (psi_mem_Alt h3 hx)) clAT
  have clTp : Cls ρ (c Tp) T :=
    cls_ext hT (invAll allInvL_Zp) (Submodule.comap_mono inf_le_left) clZp (tLO e cyc)
      (tLO_eq e he cyc_kr)
      (fun x hx h0 => ⟨hx, LinearMap.mem_ker.2 ((tLO_zero e cyc x).1 h0)⟩)
      (fun x hx => (tLO_mem e cyc _ x).2 (cyc_mem_GamP h3 hx)) clGT
  -- `Zm`, `Tm`
  have clZm : Cls ρ (c Zm) T :=
    cls_ext hT (invAll allInvL_Alt) (Submodule.comap_mono (alt_le_zm h3)) clAT (tLO e psi)
      (tLO_eq e he psi_kr)
      (fun x hx h0 => by
        have hr : e x ∈ Tm ⊓ RotK := ⟨hx.1, mem_RotK.2 (rot_of_psi ((tLO_zero e psi x).1 h0))⟩
        exact ⟨hr, mem_ker_repL.2 fun i j => tm_rep h3 hr.1 i j⟩)
      (fun x hx => (tLO_mem e psi _ x).2 (psi_mem_GamP h3 hx)) clGT
  have clTm : Cls ρ (c Tm) T :=
    cls_ext hT (invAll allInvL_Zm) (Submodule.comap_mono inf_le_left) clZm (tLO e cyc)
      (tLO_eq e he cyc_kr)
      (fun x hx h0 => ⟨hx, LinearMap.mem_ker.2 ((tLO_zero e cyc x).1 h0)⟩)
      (fun x hx => (tLO_mem e cyc _ x).2 (cyc_mem_Alt h3 hx)) clAT
  -- everything
  have clTop : Cls ρ ⊤ T :=
    cls_ext hT (invAll allInvL_Tp) le_top clTp (tLO e pim) (tLO_eq e he pim_kr)
      (fun x _ h0 => pim_ker ((tLO_zero e pim x).1 h0))
      (fun x _ => (tLO_mem e pim _ x).2 (pim_mem_Tm _)) clTm
  have hbot : Inv ρ (⊥ : Submodule K W) := fun g x hx => by
    rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  have invKG : Inv ρ (c (KG d)) := inv_comapO e he fun g => kG_pres h3 (hO g)
  have invAG : Inv ρ (c (AG d)) := inv_comapO e he fun g => aG_pres hd h3 (hO g)
  rcases clTop N P hs le_top with h | h | h | h
  · exact absurd (hDeg N P hs h) hnd
  · exact absurd (hDeg₁ N P hs h) hnd
  · refine cls_witness (invAll allInvL_Gam)
      (Submodule.comap_mono (inf_le_left.trans inf_le_left)) invKG invAG
      (Submodule.comap_mono inf_le_left) Deg (D := fun N P => TD₁ N P ∨ TD N P) ?_ clGam hs h
    intro N P hs' h'
    exact h'.elim (hDeg₁ N P hs') (hDeg N P hs')
  · exact cls_witness (invAll allInvL_Alt) le_rfl (invAll allInvL_Alt) hbot bot_le Deg
      (D := TD) hDeg (clA.mono le_rfl fun N P h => Or.inr h) hs h

end Three

end GroupIso.W20Ax
