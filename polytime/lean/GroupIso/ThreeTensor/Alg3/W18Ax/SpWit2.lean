import GroupIso.ThreeTensor.Alg3.W18Ax.E1Gen
import GroupIso.ThreeTensor.Alg3.W18Ax.SpWit3

/-!
# Witnesses for the symplectic cube in characteristic two, in coordinates

`witness_sp2`: let a representation `ρ` of a group `G` be, in coordinates `e`, the cube of matrices
`φ(g)` running over all of `Sp_{2m}(K)` (`m ≥ 3`, `2 = 0`), `σ` the natural module and `σ₂` the
module `V^{[1]} ⊗ V` (matrices `φ(g)^{[1]} ⊗ φ(g)`) through `φ`. Then every simple subquotient of
`ρ` that is not of degree type has an actual submodule witness for the socle argument of `cubic:socle-witness`. This is the symplectic case of `cubic:binary-pure-powers` ("This argument applies to type
`A`, symplectic type, and even orthogonal type alike; any additional natural constituents have none
of the three displayed weights. The socle argument gives the embeddings in characteristic two
without a semisimplicity assumption on either position summand"). Proof:

* `T ⊇ E = ker cyc = e V^{⊗3}` and `cyc` maps `T` onto the rotation invariant tensors
  `R = (1 - e) V^{⊗3}` with kernel `E`;
* `E ⊇ E1 = Zp` with `E / E1 ↪ E1` (by `1 + sw`), and `E1` is a half: the contraction `c₁₂` onto
  `V`, the insertion `insE` and the simple layer `K1 / A1` (`e1_layer_simple`, the type
  `ω₁ + ω₂`);
* `R ⊇ Γ³V ⊇ Alt` with `R / Γ³V ↪ Alt` (by `1 + sw`), `Γ³V / Alt ↪ V^{[1]} ⊗ V` (by
  `f ↦ (f(i, i, j))`, the module `L(3ω₁) = V^{[1]} ⊗ V` of `cubic:binary-pure-powers`), and `Alt` is the
  alternating half with the simple layer `KA / AA` (the type `ω₃`);
* hence `E` is the witness for the type `ω₁ + ω₂` and `R` for the type `ω₃`.
-/

namespace GroupIso.W18Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax GroupIso.W14Ax Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {m : ℕ}

theorem alt_le_gam2 (h2 : (2 : K) = 0) : (Alt : Submodule K (I3 (Lt m) → K)) ≤ Gam := by
  intro f hf
  obtain ⟨hm, hr, -⟩ := mem_Alt.1 hf
  exact mem_Gam.2 ⟨fun i j k => by rw [hm, neg_two h2], hr⟩

theorem phiL_ker2 (h2 : (2 : K) = 0) {f : I3 (Lt m) → K} (hf : f ∈ (Gam : Submodule K _))
    (h0 : phiL f = 0) : f ∈ (Alt : Submodule K _) := by
  obtain ⟨hp, hr⟩ := mem_Gam.1 hf
  refine mem_Alt.2 ⟨fun i j k => by rw [hp, neg_two h2], hr, fun i j => ?_⟩
  rw [hr j j i]
  exact congrFun h0 (j, i)

section Wit

variable {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- **The half `E1` on `W`.** -/
theorem half_E1 (h2 : (2 : K) = 0) (hm : 3 ≤ m) {ρ : Representation K G W}
    (e : W ≃ₗ[K] (I3 (Lt m) → K)) {φ : G → Matrix (Lt m) (Lt m) K}
    (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x) (hsp : ∀ g, IsSp (φ g))
    (hsurj : ∀ h, IsSp h → ∃ g, φ g = h) {σ : Representation K G (Lt m → K)}
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) :
    Half ρ σ (c12 ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K))
      ((e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ insE)
      ((Zp : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K))
      ((K1 : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K))
      ((A1 : Submodule K (I3 (Lt m) → K)).comap (e : W →ₗ[K] I3 (Lt m) → K)) where
  invK := inv_comapSp e he hsp spInv_K1
  invA := inv_comapSp e he hsp spInv_A1
  KT := Submodule.comap_mono inf_le_left
  AK := Submodule.comap_mono inf_le_left
  hc := fun x hx h0 => ⟨hx, h0⟩
  inj := e.symm.injective.comp (insE_inj (by omega))
  equiv := fun g v => by
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply, hσ,
      insE_kr (hsp g)]
  Arange := fun x hx => by
    obtain ⟨v, hv⟩ := hx.2
    exact ⟨v, by simp [hv]⟩
  simple := simple_transfer e he hsurj fun Y hY hAY hYK => e1_layer_simple h2 hm hY hAY hYK

/-- **Witnesses for the symplectic cube in coordinates, characteristic two** (`cubic:socle-witness`, `cubic:binary-pure-powers`, symplectic case). -/
theorem witness_sp2 (h2 : (2 : K) = 0) (hm : 3 ≤ m) (ρ : Representation K G W)
    (σ : Representation K G (Lt m → K)) (σ₂ : Representation K G (Lt m × Lt m → K))
    (e : W ≃ₗ[K] (I3 (Lt m) → K))
    (φ : G → Matrix (Lt m) (Lt m) K) (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)
    (hsp : ∀ g, IsSp (φ g)) (hsurj : ∀ h, IsSp h → ∃ g, φ g = h)
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) (hσ₂ : ∀ g v, σ₂ g v = ((φ g).map (· ^ 2) ⊗ₖ φ g) *ᵥ v)
    (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ N P → Deg N P)
    (hDeg₂ : ∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ₂ N P → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  set c : Submodule K (I3 (Lt m) → K) → Submodule K W :=
    fun M => M.comap (e : W →ₗ[K] I3 (Lt m) → K) with hc
  have invAll : ∀ {M : Submodule K (I3 (Lt m) → K)}, AllInvL M → Inv ρ (c M) := by
    intro M hM g x hx
    show e (ρ g x) ∈ M
    rw [he]; exact hM _ _ hx
  let TD := TypD ρ σ
  let TD₂ := TypD ρ σ₂
  let TE := TypX ρ (c K1) (c A1)
  let TA := TypX ρ (c KA) (c AA)
  have iD := isoClosed_typD ρ σ
  have iD₂ := isoClosed_typD ρ σ₂
  have iE := isoClosed_typX ρ (c K1) (c A1)
  have iA := isoClosed_typX ρ (c KA) (c AA)
  -- `e V^{⊗3}`
  have clE1 : Cls ρ (c Zp) (fun N P => TD N P ∨ TE N P) :=
    cls_halfT (fun g x _ => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hσ]; exact c12_kr (hsp g) _)
      (half_E1 h2 hm e he hsp hsurj hσ)
  have clE : Cls ρ (c (LinearMap.ker cyc)) (fun N P => TD N P ∨ TE N P) :=
    cls_ext (iD.or iE) (invAll allInvL_Zp) (Submodule.comap_mono inf_le_right) clE1 (tL e om2)
      (tL_eq e he om2_kr)
      (fun x hx h0 => ⟨om2_ker h2 ((tL_zero e om2 x).1 h0), hx⟩)
      (fun x hx => (tL_mem e om2 _ x).2 (om2_mem_Zp hx)) clE1
  -- `(1 - e) V^{⊗3}`
  have clA : Cls ρ (c Alt) (fun N P => TD N P ∨ TA N P) :=
    cls_halfT (chA_eq e he hsp hσ) (half_alt e he hm hsp hsurj hσ)
  have clGam : Cls ρ (c Gam) (fun N P => TD N P ∨ TD₂ N P ∨ TA N P) := by
    refine cls_ext_rep (iD.or (iD₂.or iA)) (fun N P _ h => Or.inr (Or.inl h))
      (invAll allInvL_Alt) (Submodule.comap_mono (alt_le_gam2 h2))
      (clA.mono le_rfl fun N P h => h.elim Or.inl fun h => Or.inr (Or.inr h))
      (phiL ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) (fun g x hx => ?_)
      (fun x hx h0 => phiL_ker2 h2 hx h0)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hσ₂]
    exact phiL_kr h2 (fun a b c => (gam_vals hx a b c).2.1) _
  have clR : Cls ρ (c RotK) (fun N P => TD N P ∨ TD₂ N P ∨ TA N P) :=
    cls_ext (iD.or (iD₂.or iA)) (invAll allInvL_Gam) (Submodule.comap_mono inf_le_right) clGam
      (tL e om2) (tL_eq e he om2_kr)
      (fun x hx h0 => ⟨om2_ker h2 ((tL_zero e om2 x).1 h0), hx⟩)
      (fun x hx => (tL_mem e om2 _ x).2 (om2_mem_Alt h2 hx))
      (clA.mono le_rfl fun N P h => h.elim Or.inl fun h => Or.inr (Or.inr h))
  -- everything
  let T : Submodule K W → Submodule K W → Prop := fun N P => TD N P ∨ TD₂ N P ∨ TA N P ∨ TE N P
  have hT : IsoClosed ρ T := iD.or (iD₂.or (iA.or iE))
  have clTop : Cls ρ ⊤ T :=
    cls_ext hT (invAll allInvL_cyc) le_top
      (clE.mono le_rfl fun N P h => h.elim Or.inl fun h => Or.inr (Or.inr (Or.inr h)))
      (tL e cyc) (tL_eq e he cyc_kr)
      (fun x _ h0 => LinearMap.mem_ker.2 ((tL_zero e cyc x).1 h0))
      (fun x _ => (tL_mem e cyc _ x).2 (cyc_mem_RotK _))
      (clR.mono le_rfl fun N P h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h))
        fun h => Or.inr (Or.inr (Or.inl h)))
  rcases clTop N P hs le_top with h | h | h | h
  · exact absurd (hDeg N P hs h) hnd
  · exact absurd (hDeg₂ N P hs h) hnd
  · exact cls_witness (invAll allInvL_RotK)
      (Submodule.comap_mono (inf_le_left.trans ((alt_le_gam2 h2).trans inf_le_right)))
      (inv_comapSp e he hsp spInv_KA) (inv_comapSp e he hsp spInv_AA)
      (Submodule.comap_mono inf_le_left) Deg
      (D := fun N P => TD N P ∨ TD₂ N P)
      (fun N P hs' h' => h'.elim (hDeg N P hs') (hDeg₂ N P hs'))
      (clR.mono le_rfl fun N P h => h.elim (fun h => Or.inl (Or.inl h))
        fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr) hs h
  · exact cls_witness (invAll allInvL_cyc)
      (Submodule.comap_mono (inf_le_left.trans inf_le_right))
      (inv_comapSp e he hsp spInv_K1) (inv_comapSp e he hsp spInv_A1)
      (Submodule.comap_mono inf_le_left) Deg hDeg clE hs h

end Wit

end GroupIso.W18Ax
