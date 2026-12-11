import GroupIso.ThreeTensor.Alg3.W18Ax.GamPSimple
import GroupIso.ThreeTensor.Alg3.W18Ax.Cls

/-!
# Witnesses for the symplectic cube in characteristic three, in coordinates

`witness_sp3`: let a representation `ρ` of a group `G` be, in coordinates `e`, the cube
`V ⊗ V ⊗ V` of matrices `φ(g)` running over all of `Sp_{2m}(K)` (`m ≥ 3`, `3 = 0`), let `σ` be the
natural module and `σ₁` its Frobenius twist (entrywise cubes) through `φ`. Then every simple
subquotient of `ρ` that is not of degree type has an actual submodule witness for the socle
argument of `cubic:socle-witness`. This is the symplectic case of `cubic:ternary-pure-powers` ("For
`p = 3`, `L(3ω₁) = V^{[1]}` is already on the lower-degree list. Use the actual invariant-tensor
submodule `Γ³V` and the image of the alternating insertion `Λ³V ↪ V^{⊗3}` ... These submodules
again give both required embeddings"). Proof, with the position operators of `W18Ax/Pos.lean`:

* `T = Tp ⊕ Tm` (by `1 - sw`); `Tp ⊇ Zp ⊇ Γ³V ⊇ GamP` with `Tp / Zp ↪ GamP` (by `cyc`),
  `Zp / Γ³V ↪ Alt` (by `psi`) and `Γ³V / GamP ↪ V^{[1]}` (by the diagonal); `Tm ⊇ Zm ⊇ Alt` with
  `Tm / Zm ↪ Alt` and `Zm / Alt ↪ GamP`;
* `GamP` is simple (`gamP_simple`, the type `ω₁ + ω₂`) and `Alt` is a half: the contraction `chA`
  onto `V`, the insertion of `V` and the simple layer `KA / AA` (`alt_layer_simple`, the type
  `ω₃`);
* hence every simple subquotient is of degree one or isomorphic to `GamP` or to `KA / AA`, and
  `Γ³V`, resp. `Alt` (the image of `Λ³V`), is the witness.
-/

namespace GroupIso.W18Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax GroupIso.W14Ax Matrix

section Transfer

variable {K : Type*} [Field K] {m : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
  {ρ : Representation K G W} (e : W ≃ₗ[K] (I3 (Lt m) → K)) {φ : G → Matrix (Lt m) (Lt m) K}
  (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)

include he

theorem inv_comapSp (hsp : ∀ g, IsSp (φ g)) {M : Submodule K (I3 (Lt m) → K)} (hM : SpInv M) :
    Inv ρ (M.comap (e : W →ₗ[K] I3 (Lt m) → K)) := fun g x hx => by
  change e (ρ g x) ∈ M
  rw [he]
  exact hM _ (hsp g) _ hx

theorem simple_transfer (hsurj : ∀ h, IsSp h → ∃ g, φ g = h) {A B : Submodule K (I3 (Lt m) → K)}
    (hAB : ∀ Y : Submodule K (I3 (Lt m) → K), SpInv Y → A ≤ Y → Y ≤ B → Y = A ∨ Y = B) :
    ∀ X : Submodule K W, A.comap (e : W →ₗ[K] I3 (Lt m) → K) ≤ X →
      X ≤ B.comap (e : W →ₗ[K] I3 (Lt m) → K) → Inv ρ X →
      X = A.comap (e : W →ₗ[K] I3 (Lt m) → K) ∨ X = B.comap (e : W →ₗ[K] I3 (Lt m) → K) := by
  intro X hAX hXB hX
  set Y := X.map (e : W →ₗ[K] I3 (Lt m) → K) with hY
  have hYinv : SpInv Y := by
    intro h hh y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hsurj h hh
    exact ⟨ρ g x, hX g x hx, he g x⟩
  have hAY : A ≤ Y := fun a ha => ⟨e.symm a, hAX (by simpa using ha), by simp⟩
  have hYB : Y ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hXB hx
  have hXY : X = Y.comap (e : W →ₗ[K] I3 (Lt m) → K) :=
    (Submodule.comap_map_eq_of_injective e.injective X).symm
  rcases hAB Y hYinv hAY hYB with h | h
  · left; rw [hXY, h]
  · right; rw [hXY, h]

omit he in
theorem comap_bot_e : (⊥ : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K) = ⊥ := by
  rw [Submodule.comap_bot, LinearMap.ker_eq_bot.2 e.injective]

/-- **The alternating half on `W`.** -/
theorem half_alt (hm : 3 ≤ m) (hsp : ∀ g, IsSp (φ g)) (hsurj : ∀ h, IsSp h → ∃ g, φ g = h)
    {σ : Representation K G (Lt m → K)} (hσ : ∀ g v, σ g v = φ g *ᵥ v) :
    Half ρ σ (chA ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K))
      ((e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ insA)
      ((Alt : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K))
      ((KA : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K))
      ((AA : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K)) where
  invK := inv_comapSp e he hsp spInv_KA
  invA := inv_comapSp e he hsp spInv_AA
  KT := Submodule.comap_mono inf_le_left
  AK := Submodule.comap_mono inf_le_left
  hc := fun x hx h0 => ⟨hx, h0⟩
  inj := e.symm.injective.comp (insA_inj (by omega))
  equiv := fun g v => by
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply, hσ,
      insA_kr (hsp g)]
  Arange := fun x hx => by
    obtain ⟨v, hv⟩ := hx.2
    exact ⟨v, by simp [hv]⟩
  simple := simple_transfer e he hsurj fun Y hY hAY hYK => alt_layer_simple hm hY hAY hYK

theorem chA_eq (hsp : ∀ g, IsSp (φ g)) {σ : Representation K G (Lt m → K)}
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) :
    ∀ g, ∀ x ∈ (Alt : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K),
      (chA ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) (ρ g x) =
        σ g ((chA ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) x) := fun g x hx => by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hσ]
  exact chA_kr (hsp g) hx

/-- Conjugating a map of the coordinates. -/
def tL (F : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) : W →ₗ[K] W :=
  (e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ F ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)

omit he in
theorem tL_mem (F : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) (M : Submodule K (I3 (Lt m) → K))
    (x : W) : tL e F x ∈ M.comap (e : W →ₗ[K] I3 (Lt m) → K) ↔ F (e x) ∈ M := by
  simp only [tL, Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

omit he in
theorem tL_zero (F : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) (x : W) :
    tL e F x = 0 ↔ F (e x) = 0 := by
  simp only [tL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]

theorem tL_eq {F : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)}
    (hF : ∀ A f, F (kr A A A *ᵥ f) = kr A A A *ᵥ F f) :
    ∀ g x, tL e F (ρ g x) = ρ g (tL e F x) := fun g x => by
  have he' : ∀ y, ρ g (e.symm y) = e.symm (kr (φ g) (φ g) (φ g) *ᵥ y) := fun y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [tL, LinearMap.comp_apply, LinearEquiv.coe_coe, he, hF, he']

end Transfer

/-! ## The witness in characteristic three -/

section Three

variable {K : Type*} [Field K] {m : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- **Witnesses for the symplectic cube in coordinates, characteristic three** (`cubic:socle-witness`, `cubic:ternary-pure-powers`, symplectic case). -/
theorem witness_sp3 (h3 : (3 : K) = 0) (hm : 3 ≤ m) (ρ : Representation K G W)
    (σ σ₁ : Representation K G (Lt m → K)) (e : W ≃ₗ[K] (I3 (Lt m) → K))
    (φ : G → Matrix (Lt m) (Lt m) K) (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)
    (hsp : ∀ g, IsSp (φ g)) (hsurj : ∀ h, IsSp h → ∃ g, φ g = h)
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) (hσ₁ : ∀ g v, σ₁ g v = (φ g).map (· ^ 3) *ᵥ v)
    (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ N P → Deg N P)
    (hDeg₁ : ∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ₁ N P → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  set c : Submodule K (I3 (Lt m) → K) → Submodule K W :=
    fun M => M.comap (e : W →ₗ[K] I3 (Lt m) → K) with hc
  have cmem : ∀ (M : Submodule K (I3 (Lt m) → K)) (x : W), x ∈ c M ↔ e x ∈ M := fun _ _ => Iff.rfl
  have invAll : ∀ {M : Submodule K (I3 (Lt m) → K)}, AllInvL M → Inv ρ (c M) := by
    intro M hM g x hx
    show e (ρ g x) ∈ M
    rw [he]; exact hM _ _ hx
  have h2 := two_ne_zero_of3 h3
  -- the types
  let TD := TypD ρ σ
  let TD₁ := TypD ρ σ₁
  let TG := TypX ρ (c GamP) ⊥
  let TA := TypX ρ (c KA) (c AA)
  let T : Submodule K W → Submodule K W → Prop := fun N P => TD N P ∨ TD₁ N P ∨ TG N P ∨ TA N P
  have hT : IsoClosed ρ T := (isoClosed_typD ρ σ).or ((isoClosed_typD ρ σ₁).or
    ((isoClosed_typX ρ _ _).or (isoClosed_typX ρ _ _)))
  -- the simple pieces
  have clG : Cls ρ (c GamP) TG := by
    refine cls_simple fun X hX hXinv => ?_
    have := simple_transfer e he hsurj (A := ⊥) (B := GamP) (fun Y hY _ hYB =>
      gamP_simple hm h3 hY hYB) X (by rw [comap_bot_e e]; exact bot_le) hX hXinv
    rwa [comap_bot_e e] at this
  have clA : Cls ρ (c Alt) (fun N P => TD N P ∨ TA N P) :=
    cls_halfT (chA_eq e he hsp hσ) (half_alt e he hm hsp hsurj hσ)
  -- `Γ³V`
  have clGam : Cls ρ (c Gam) (fun N P => TD₁ N P ∨ TG N P) := by
    refine cls_ext_rep ((isoClosed_typD ρ σ₁).or (isoClosed_typX ρ _ _))
      (fun N P _ h => Or.inl h) (invAll (allInvL_GamP h3)) (Submodule.comap_mono inf_le_left)
      (clG.mono le_rfl fun N P h => Or.inr h) (diagL ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K))
      (fun g x hx => ?_) (fun x hx h0 => ⟨hx, h0⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hσ₁]
    exact diagL_kr h3 hx _
  have clAT : Cls ρ (c Alt) T := clA.mono le_rfl fun N P h => h.elim Or.inl
    (fun h => Or.inr (Or.inr (Or.inr h)))
  have clGT : Cls ρ (c GamP) T := clG.mono le_rfl fun N P h => Or.inr (Or.inr (Or.inl h))
  have clGamT : Cls ρ (c Gam) T := clGam.mono le_rfl fun N P h => h.elim
    (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
  -- `Zp`, `Tp`
  have clZp : Cls ρ (c Zp) T :=
    cls_ext hT (invAll allInvL_Gam) (Submodule.comap_mono (gam_le_zp h3)) clGamT (tL e psi)
      (tL_eq e he psi_kr)
      (fun x hx h0 => ⟨hx.1, mem_RotK.2 (rot_of_psi ((tL_zero e psi x).1 h0))⟩)
      (fun x hx => (tL_mem e psi _ x).2 (psi_mem_Alt h3 hx)) clAT
  have clTp : Cls ρ (c Tp) T :=
    cls_ext hT (invAll allInvL_Zp) (Submodule.comap_mono inf_le_left) clZp (tL e cyc)
      (tL_eq e he cyc_kr)
      (fun x hx h0 => ⟨hx, LinearMap.mem_ker.2 ((tL_zero e cyc x).1 h0)⟩)
      (fun x hx => (tL_mem e cyc _ x).2 (cyc_mem_GamP h3 hx)) clGT
  -- `Zm`, `Tm`
  have clZm : Cls ρ (c Zm) T :=
    cls_ext hT (invAll allInvL_Alt) (Submodule.comap_mono (alt_le_zm h3)) clAT (tL e psi)
      (tL_eq e he psi_kr)
      (fun x hx h0 => by
        have hr : e x ∈ Tm ⊓ RotK := ⟨hx.1, mem_RotK.2 (rot_of_psi ((tL_zero e psi x).1 h0))⟩
        exact ⟨hr, mem_ker_repL.2 fun i j => tm_rep h3 hr.1 i j⟩)
      (fun x hx => (tL_mem e psi _ x).2 (psi_mem_GamP h3 hx)) clGT
  have clTm : Cls ρ (c Tm) T :=
    cls_ext hT (invAll allInvL_Zm) (Submodule.comap_mono inf_le_left) clZm (tL e cyc)
      (tL_eq e he cyc_kr)
      (fun x hx h0 => ⟨hx, LinearMap.mem_ker.2 ((tL_zero e cyc x).1 h0)⟩)
      (fun x hx => (tL_mem e cyc _ x).2 (cyc_mem_Alt h3 hx)) clAT
  -- everything
  have clTop : Cls ρ ⊤ T :=
    cls_ext hT (invAll allInvL_Tp) le_top clTp (tL e pim) (tL_eq e he pim_kr)
      (fun x _ h0 => pim_ker ((tL_zero e pim x).1 h0))
      (fun x _ => (tL_mem e pim _ x).2 (pim_mem_Tm _)) clTm
  have hbot : Inv ρ (⊥ : Submodule K W) := fun g x hx => by
    rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  rcases clTop N P hs le_top with h | h | h | h
  · exact absurd (hDeg N P hs h) hnd
  · exact absurd (hDeg₁ N P hs h) hnd
  · exact cls_witness (invAll allInvL_Gam) (Submodule.comap_mono inf_le_left)
      (invAll (allInvL_GamP h3)) hbot bot_le Deg hDeg₁ clGam hs h
  · exact cls_witness (invAll allInvL_Alt) (Submodule.comap_mono inf_le_left)
      (inv_comapSp e he hsp spInv_KA) (inv_comapSp e he hsp spInv_AA)
      (Submodule.comap_mono inf_le_left) Deg hDeg clA hs h

end Three

end GroupIso.W18Ax
