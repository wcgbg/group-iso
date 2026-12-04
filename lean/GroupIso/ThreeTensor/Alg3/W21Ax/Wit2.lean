import GroupIso.ThreeTensor.Alg3.W21Ax.AltOm
import GroupIso.ThreeTensor.Alg3.W18Ax.SpWit2

/-!
# Witnesses for the orthogonal cube in characteristic two, in coordinates

`witness_om2`: let a representation `ρ` of a group `G` be, in coordinates `e`, the cube of
matrices `φ(g)` that are symplectic for the standard form `Jm` (`m ≥ 10`, `2 = 0`) and such that
every commutator of isometries of the standard quadratic form `Qs q` (`q` vanishing off one
class) is some `φ(g)` (the derived group `Ω = [O, O]`); let `σ` be the natural module and `σ₂`
the module `V^{[1]} ⊗ V` through `φ`. Then every simple subquotient of `ρ` that is not of degree
type has an actual submodule witness for the socle argument of `cubic:socle-witness`.

This is the orthogonal case of `cubic:binary-pure-powers` ("This argument applies to type `A`,
symplectic type, and even orthogonal type alike; any additional natural constituents have none of
the three displayed weights. The socle argument gives the embeddings in characteristic two
without a semisimplicity assumption on either position summand"). The filtration of
`GroupIso.W18Ax.witness_sp2` uses only the symplectic invariance of the position operators, the
contractions and the insertions; its two simple layers `K1 / A1` (the type `ω₁ + ω₂`) and
`KA / AA` (the type `ω₃`) stay simple for `Ω` (`GroupIso.W21Ax.k1_simpleO`,
`GroupIso.W21Ax.alt_simpleO`, through the root elements of `Ω`, `GroupIso.W21Ax.gInv_of_omInv`).
So `e V^{⊗3}` and `(1 - e) V^{⊗3}` are the witnesses. All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax GroupIso.W14Ax GroupIso.W18Ax
  Matrix
open scoped Kronecker

section Transfer

variable {K : Type*} [Field K] {m : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
  {ρ : Representation K G W} (e : W ≃ₗ[K] (I3 (Lt m) → K)) {φ : G → Matrix (Lt m) (Lt m) K}
  (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x) {q : Lt m → K}
  (hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (Lt m) (Lt m) K, IsOq q g₁ → IsOq q g₂ → g₁ * g₁' = 1 →
    g₂ * g₂' = 1 → ∃ g, φ g = g₁ * g₂ * g₁' * g₂')

include he hsurj

theorem simple_transferQ {A B : Submodule K (I3 (Lt m) → K)}
    (hAB : ∀ Y : Submodule K (I3 (Lt m) → K), OmInvQ q Y → A ≤ Y → Y ≤ B → Y = A ∨ Y = B) :
    ∀ X : Submodule K W, A.comap (e : W →ₗ[K] I3 (Lt m) → K) ≤ X →
      X ≤ B.comap (e : W →ₗ[K] I3 (Lt m) → K) → Inv ρ X →
      X = A.comap (e : W →ₗ[K] I3 (Lt m) → K) ∨ X = B.comap (e : W →ₗ[K] I3 (Lt m) → K) := by
  intro X hAX hXB hX
  set Y := X.map (e : W →ₗ[K] I3 (Lt m) → K) with hY
  have hYinv : OmInvQ q Y := by
    intro g₁ g₂ g₁' g₂' h₁ h₂ e₁ e₂ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, hg⟩ := hsurj g₁ g₂ g₁' g₂' h₁ h₂ e₁ e₂
    rw [← hg]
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

variable (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0)
  (hsp : ∀ g, IsSp (φ g)) {σ : Representation K G (Lt m → K)} (hσ : ∀ g v, σ g v = φ g *ᵥ v)
include h2 hm hq hsp hσ

/-- **The half `E1` on `W`, for `Ω`.** -/
theorem half_E1Q :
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
  simple := simple_transferQ e he hsurj fun Y hY hAY hYK =>
    k1_simpleO h2 hm hq (gInv_of_omInv h2 (by omega) hq hY) hAY hYK

/-- **The alternating half on `W`, for `Ω`.** -/
theorem half_altQ :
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
  simple := simple_transferQ e he hsurj fun Y hY hAY hYK =>
    alt_simpleO h2 hm hq (gInv_of_omInv h2 (by omega) hq hY) hAY hYK

end Transfer

section Wit

variable {K : Type*} [Field K] {m : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]

/-- **Witnesses for the orthogonal cube in coordinates, characteristic two** (`cubic:socle-witness`, `cubic:binary-pure-powers`, orthogonal case). -/
theorem witness_om2 (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
    (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) (ρ : Representation K G W)
    (σ : Representation K G (Lt m → K)) (σ₂ : Representation K G (Lt m × Lt m → K))
    (e : W ≃ₗ[K] (I3 (Lt m) → K))
    (φ : G → Matrix (Lt m) (Lt m) K) (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)
    (hsp : ∀ g, IsSp (φ g))
    (hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (Lt m) (Lt m) K, IsOq q g₁ → IsOq q g₂ → g₁ * g₁' = 1 →
      g₂ * g₂' = 1 → ∃ g, φ g = g₁ * g₂ * g₁' * g₂')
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
      (half_E1Q e he hsurj h2 hm hq hsp hσ)
  have clE : Cls ρ (c (LinearMap.ker cyc)) (fun N P => TD N P ∨ TE N P) :=
    cls_ext (iD.or iE) (invAll allInvL_Zp) (Submodule.comap_mono inf_le_right) clE1 (tL e om2)
      (tL_eq e he om2_kr)
      (fun x hx h0 => ⟨om2_ker h2 ((tL_zero e om2 x).1 h0), hx⟩)
      (fun x hx => (tL_mem e om2 _ x).2 (om2_mem_Zp hx)) clE1
  -- `(1 - e) V^{⊗3}`
  have clA : Cls ρ (c Alt) (fun N P => TD N P ∨ TA N P) :=
    cls_halfT (chA_eq e he hsp hσ) (half_altQ e he hsurj h2 hm hq hsp hσ)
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

end GroupIso.W21Ax
