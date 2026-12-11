import GroupIso.ThreeTensor.Alg3.W15Ax.OLayers
import GroupIso.ThreeTensor.Alg3.W12Ax.MSub

/-!
# Witnesses for the orthogonal cube in coordinates

`witness_om`: let a representation `ρ` of a group `G` be, in coordinates `e`, the cube
`V ⊗ V ⊗ V` of matrices `φ(g)`, isometries of the standard symmetric form, which run over the
commutators of isometries (the derived group `Ω`) (`p > 3`, at least eight hyperbolic classes),
and let `σ` be the natural module through `φ`. Then every simple subquotient of `ρ` that is not of
degree type (`Deg`, implied by an isomorphism with a simple subquotient of `σ`) has an actual
submodule witness for the socle argument of `cubic:socle-witness`.

Proof: the four position summands (`classify_fourO`) each carry the data of a `Half` (`MSub.lean`:
a contraction to `V`, an injective equivariant insertion of `V`, and a simple layer
`K_X / A_X`, `OLayers.lean`); a simple subquotient not of degree type is isomorphic to one of the
layers `K_X / A_X`, and `K_X` is the witness (`witness_of_halfO`). This is the orthogonal case of
`cubic:odd-pure-powers` ("The preceding socle argument now applies to these three actual
submodules"), with the standard summand split into two copies. The abstract splitting lemmas are
those of `W14Ax/Witness.lean`. All proved.
-/

namespace GroupIso.W15Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax Matrix GroupIso.W14Ax

/-! ## Splitting simple subquotients along idempotents -/

section Abstract

variable {k G W V : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V]

theorem classify_idemO {ρ : Representation k G W} (E : W →ₗ[k] W)
    (hE : ∀ g x, E (ρ g x) = ρ g (E x)) (hEE : ∀ x, E (E x) = E x) {M : Submodule k W}
    (hEM : ∀ x ∈ M, E x ∈ M) {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hN : N ≤ M) :
    ∃ N' P', IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N P ρ N' P' ∧
      (N' ≤ M ⊓ LinearMap.range E ∨ N' ≤ M ⊓ LinearMap.ker E) := by
  have hF : Inv ρ (LinearMap.range E) := fun g x hx => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨ρ g y, hE g y⟩
  rcases sq_split hs hF with ⟨hs1, hi1⟩ | ⟨hs1, hi1⟩
  · exact ⟨_, _, hs1, hi1, Or.inl (le_inf (inf_le_left.trans hN) inf_le_right)⟩
  · let f : W →ₗ[k] W := LinearMap.id - E
    have hf : ∀ g, ∀ x ∈ N ⊔ LinearMap.range E, f (ρ g x) = ρ g (f x) := fun g x _ => by
      simp [f, hE]
    have hker : ∀ x ∈ N ⊔ LinearMap.range E, f x = 0 → x ∈ P ⊔ LinearMap.range E :=
      fun x _ h0 => Submodule.mem_sup_right ⟨x, by
        have : x - E x = 0 := h0
        rw [sub_eq_zero] at this; exact this.symm⟩
    obtain ⟨hs2, hi2⟩ := sq_map f hs1 hf hker
    refine ⟨_, _, hs2, subquotIso_trans hs.invN hs1.invN hi1 hi2, Or.inr ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn, y, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    have e : f (n + E z) = n - E n := by simp [f, hEE]
    rw [e]
    refine ⟨M.sub_mem (hN hn) (hEM n (hN hn)), ?_⟩
    change E (n - E n) = 0
    rw [map_sub, hEE, sub_self]

/-- **The four position summands**: a simple subquotient is isomorphic to one inside the image
of one of four orthogonal equivariant idempotents with sum one. -/
theorem classify_fourO {ρ : Representation k G W} (Es' Ea' E1' E2' : W →ₗ[k] W)
    (hs' : ∀ g x, Es' (ρ g x) = ρ g (Es' x)) (ha' : ∀ g x, Ea' (ρ g x) = ρ g (Ea' x))
    (h1' : ∀ g x, E1' (ρ g x) = ρ g (E1' x))
    (iS : ∀ x, Es' (Es' x) = Es' x) (iA : ∀ x, Ea' (Ea' x) = Ea' x)
    (i1 : ∀ x, E1' (E1' x) = E1' x)
    (oSA : ∀ x, Es' (Ea' x) = 0) (oS1 : ∀ x, Es' (E1' x) = 0) (oA1 : ∀ x, Ea' (E1' x) = 0)
    (hsum : ∀ x, Es' x + Ea' x + E1' x + E2' x = x)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) :
    ∃ N' P', IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N P ρ N' P' ∧
      (N' ≤ LinearMap.range Es' ∨ N' ≤ LinearMap.range Ea' ∨ N' ≤ LinearMap.range E1' ∨
        N' ≤ LinearMap.range E2') := by
  obtain ⟨N₁, P₁, hs₁, hi₁, h₁⟩ := classify_idemO Es' hs' iS (M := ⊤) (fun _ _ => trivial) hs le_top
  rcases h₁ with h₁ | h₁
  · exact ⟨N₁, P₁, hs₁, hi₁, Or.inl (h₁.trans inf_le_right)⟩
  have hM₁ : ∀ x ∈ ⊤ ⊓ LinearMap.ker Es', Ea' x ∈ ⊤ ⊓ LinearMap.ker Es' :=
    fun x _ => ⟨trivial, oSA x⟩
  obtain ⟨N₂, P₂, hs₂, hi₂, h₂⟩ := classify_idemO Ea' ha' iA hM₁ hs₁ h₁
  have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
  rcases h₂ with h₂ | h₂
  · exact ⟨N₂, P₂, hs₂, hi₁₂, Or.inr (Or.inl (h₂.trans inf_le_right))⟩
  have hM₂ : ∀ x ∈ (⊤ ⊓ LinearMap.ker Es') ⊓ LinearMap.ker Ea',
      E1' x ∈ (⊤ ⊓ LinearMap.ker Es') ⊓ LinearMap.ker Ea' :=
    fun x _ => ⟨⟨trivial, oS1 x⟩, oA1 x⟩
  obtain ⟨N₃, P₃, hs₃, hi₃, h₃⟩ := classify_idemO E1' h1' i1 hM₂ hs₂ h₂
  have hi₁₃ := subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃
  rcases h₃ with h₃ | h₃
  · exact ⟨N₃, P₃, hs₃, hi₁₃, Or.inr (Or.inr (Or.inl (h₃.trans inf_le_right)))⟩
  · refine ⟨N₃, P₃, hs₃, hi₁₃, Or.inr (Or.inr (Or.inr fun x hx => ?_))⟩
    obtain ⟨⟨⟨-, hx₁⟩, hx₂⟩, hx₃⟩ := h₃ hx
    refine ⟨x, ?_⟩
    have := hsum x
    rw [show Es' x = 0 from hx₁, show Ea' x = 0 from hx₂, show E1' x = 0 from hx₃] at this
    simpa using this

/-- **The witness from a half** (the argument of `W12Ax.witness_two`): if a simple subquotient is
isomorphic to the layer `Kx / Ax` of a half, `Kx` is an actual submodule witness. -/
theorem witness_of_halfO {ρ : Representation k G W} {σ : Representation k G V} {c : W →ₗ[k] V}
    {ι : V →ₗ[k] W} {T Kx Ax : Submodule k W} (H : Half ρ σ c ι T Kx Ax)
    (hc : ∀ g x, c (ρ g x) = σ g (c x)) (Deg : Submodule k W → Submodule k W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hi : SubquotIso ρ N P ρ Kx Ax) :
    ∃ Q : Submodule k W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have hsK : IsSimpleSubquot ρ Kx Ax := isSimpleSubquot_of_iso hs H.invK H.invA H.AK hi
  have hi' := subquotIso_symm hs.invN H.invK H.invA hi
  refine ⟨Kx, H.invK, ⟨Kx, Ax, le_rfl, hsK, hi'⟩, fun N' P' hN' hs' => ?_⟩
  rcases classify_half hc H hs' (hN'.trans H.KT) with h | h
  · exact Or.inl (hDeg N' P' hs' h)
  · exact Or.inr (subquotIso_trans hs'.invN H.invK h hi')

end Abstract


/-! ## Injectivity of the insertions -/

section Inj

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

theorem inj_of_evalO {ι : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)}
    (h : ∀ v : OL m k → K, ι v = 0 → ∀ a, v a = 0) : Function.Injective ι := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext a
  exact h v hv a

theorem exists_hyp_ne (hm : 2 ≤ m) (x : OL m k) : ∃ b : Lt m, clO (.inl b : OL m k) ≠ clO x := by
  rcases x with a | z
  · obtain ⟨j, hj⟩ := exists_other hm a.1
    exact ⟨(j, false), by simpa using hj⟩
  · exact ⟨(⟨0, by omega⟩, false), by simp⟩

theorem inj_facts {b : Lt m} {x : OL m k} (hb : clO (.inl b : OL m k) ≠ clO x) :
    (Sum.inl b : OL m k) ≠ ptO x ∧ x ≠ ptO (Sum.inl b : OL m k) ∧
    (Sum.inl (pt b) : OL m k) ≠ ptO x ∧ x ≠ ptO (Sum.inl (pt b) : OL m k) ∧
    x ≠ Sum.inl b ∧ x ≠ Sum.inl (pt b) := by
  have hb' : clO (Sum.inl (pt b) : OL m k) ≠ clO x := by simpa [pt] using hb
  exact ⟨npc hb, npw hb, npc hb', npw hb', nec hb, nec hb'⟩

theorem inj_symO (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hm : 2 ≤ m) :
    Function.Injective (Es ∘ₗ ins12 d : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)) := by
  refine inj_of_evalO fun v hv x => ?_
  obtain ⟨b, hb⟩ := exists_hyp_ne (k := k) hm x
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := inj_facts hb
  have := congrFun hv (.inl b, .inl (pt b), x)
  simp only [LinearMap.comp_apply, Es_apply, ins12_apply, Pi.zero_apply] at this
  simp only [ptO_inl, pt_pt] at e1 e2 e3 e4
  simp [e1, e2, e3, e4] at this
  have h6 := six_ne_zero' h2 h3
  rcases this with h | h
  · exact absurd h h6
  · have : (2 : K) * v x = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2

theorem inj_E1O (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hm : 2 ≤ m) :
    Function.Injective (E1 ∘ₗ ins13 d : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)) := by
  refine inj_of_evalO fun v hv x => ?_
  obtain ⟨b, hb⟩ := exists_hyp_ne (k := k) hm x
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := inj_facts hb
  have := congrFun hv (.inl b, x, .inl (pt b))
  simp only [LinearMap.comp_apply, E1_apply, Es_apply, ins13_apply, Pi.zero_apply] at this
  simp only [ptO_inl, pt_pt] at e1 e2 e3 e4
  simp [e1, e2, e3, e4] at this
  have h6 := six_ne_zero' h2 h3
  field_simp at this
  have : (2 : K) * v x = 0 := by linear_combination this
  exact (mul_eq_zero.1 this).resolve_left h2

theorem inj_E2O (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) :
    Function.Injective (E2 ∘ₗ ins13 d : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)) := by
  refine inj_of_evalO fun v hv x => ?_
  obtain ⟨b, hb⟩ := exists_hyp_ne (k := k) hm x
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := inj_facts hb
  have := congrFun hv (.inl b, x, .inl (pt b))
  simp only [LinearMap.comp_apply, E2, LinearMap.sub_apply, LinearMap.smul_apply,
    Ea_ins13 h2, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply,
    sub_zero, Pi.zero_apply, P12_apply, ins13_apply, smul_eq_mul] at this
  simp only [ptO_inl, pt_pt] at e1 e2 e3 e4
  simp [e3] at this
  rcases this with h | h
  · exact absurd h h2
  · exact h

end Inj

/-! ## The halves in coordinates and the witness -/

section Coords

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K} {G W : Type*} [Group G] [AddCommGroup W]
  [Module K W] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **A layer gives a half** of a representation that is the orthogonal cube in coordinates. -/
theorem half_of_layerO {E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)}
    {c : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)} {ι : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)}
    (L : LayerO d E c ι) (hinj : Function.Injective ι) (hd : ∀ z, d z ≠ 0) (hp5 : 5 ≤ p)
    (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m) {ρ : Representation K G W}
    {σ : Representation K G (OL m k → K)} (e : W ≃ₗ[K] (I3 (OL m k) → K))
    (φ : G → Matrix (OL m k) (OL m k) K)
    (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x) (hO : ∀ g, IsO d (φ g))
    (hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (OL m k) (OL m k) K, IsO d g₁ → IsO d g₂ → g₁ * g₁' = 1 →
      g₂ * g₂' = 1 → ∃ g, φ g = g₁ * g₂ * g₁' * g₂')
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) :
    Half ρ σ (c ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)) ((e.symm : (I3 (OL m k) → K) →ₗ[K] W) ∘ₗ ι)
      ((LinearMap.range E).comap (e : W →ₗ[K] I3 (OL m k) → K))
      ((KXO E c).comap (e : W →ₗ[K] I3 (OL m k) → K))
      ((AXO E c ι).comap (e : W →ₗ[K] I3 (OL m k) → K)) where
  invK := fun g x hx => by
    change e (ρ g x) ∈ KXO E c
    rw [he]; exact L.KX_pres (hO g) _ hx
  invA := fun g x hx => by
    change e (ρ g x) ∈ AXO E c ι
    rw [he]; exact L.AX_pres (hO g) _ hx
  KT := Submodule.comap_mono inf_le_left
  AK := Submodule.comap_mono inf_le_left
  hc := fun x hx h0 => ⟨hx, h0⟩
  inj := e.symm.injective.comp hinj
  equiv := fun g v => by
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply, hσ,
      L.ι_kr _ (hO g)]
  Arange := fun x hx => by
    obtain ⟨v, hv⟩ := hx.2
    exact ⟨v, by simp [hv]⟩
  simple := fun X hA hK hX => by
    set Y := X.map (e : W →ₗ[K] I3 (OL m k) → K) with hY
    have hYinv : OmInv d Y := by
      intro g₁ g₂ g₁' g₂' h₁ h₂ e₁ e₂ y hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨g, hg⟩ := hsurj g₁ g₂ g₁' g₂' h₁ h₂ e₁ e₂
      rw [← hg]
      exact ⟨ρ g x, hX g x hx, he g x⟩
    have hAY : AXO E c ι ≤ Y := fun y hy => ⟨e.symm y, hA (by simpa using hy), by simp⟩
    have hYK : Y ≤ KXO E c := by
      rintro _ ⟨x, hx, rfl⟩
      exact hK hx
    have hXY : X = Y.comap (e : W →ₗ[K] I3 (OL m k) → K) :=
      (Submodule.comap_map_eq_of_injective e.injective X).symm
    rcases L.simple hd hp5 h12 hm hYinv hAY hYK with h | h
    · left; rw [hXY, h]
    · right; rw [hXY, h]

theorem conj_commO {ρ : Representation K G W} (e : W ≃ₗ[K] (I3 (OL m k) → K))
    (φ : G → Matrix (OL m k) (OL m k) K) (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)
    {E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)}
    (hE : ∀ (A : Matrix (OL m k) (OL m k) K) w, E (kr A A A *ᵥ w) = kr A A A *ᵥ E w) (g : G)
    (x : W) :
    ((e.symm : (I3 (OL m k) → K) →ₗ[K] W) ∘ₗ E ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)) (ρ g x) =
      ρ g (((e.symm : (I3 (OL m k) → K) →ₗ[K] W) ∘ₗ E ∘ₗ
        (e : W →ₗ[K] I3 (OL m k) → K)) x) := by
  apply e.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he, hE]

theorem range_conjO {e : W ≃ₗ[K] (I3 (OL m k) → K)}
    {E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)} :
    LinearMap.range ((e.symm : (I3 (OL m k) → K) →ₗ[K] W) ∘ₗ E ∘ₗ
      (e : W →ₗ[K] I3 (OL m k) → K)) ≤
      (LinearMap.range E).comap (e : W →ₗ[K] I3 (OL m k) → K) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨e x, by simp⟩

/-- **Witnesses for the orthogonal cube in coordinates** (`cubic:socle-witness`, `cubic:odd-pure-powers`,
orthogonal case, `p > 3`). -/
theorem witness_om (hp : 3 < p) (hm : 8 ≤ m) (hd : ∀ z, d z ≠ 0) (ρ : Representation K G W)
    (σ : Representation K G (OL m k → K)) (e : W ≃ₗ[K] (I3 (OL m k) → K))
    (φ : G → Matrix (OL m k) (OL m k) K) (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)
    (hO : ∀ g, IsO d (φ g))
    (hsurj : ∀ g₁ g₂ g₁' g₂' : Matrix (OL m k) (OL m k) K, IsO d g₁ → IsO d g₂ → g₁ * g₁' = 1 →
      g₂ * g₂' = 1 → ∃ g, φ g = g₁ * g₂ * g₁' * g₂')
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have hpr := (Fact.out : p.Prime)
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
    omega
  have hne : ∀ k : ℕ, 0 < k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := (CharP.cast_eq_zero_iff K p k).1 h
    exact absurd (Nat.le_of_dvd hk this) (not_le.2 hkp)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by omega)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) hp
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 * 2 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have hm4 : 4 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let conj : ((I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)) → (W →ₗ[K] W) := fun E =>
    (e.symm : (I3 (OL m k) → K) →ₗ[K] W) ∘ₗ E ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)
  have hconj : ∀ (E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)) x,
      conj E x = e.symm (E (e x)) := fun _ _ => rfl
  obtain ⟨N', P', hs', hi', hX⟩ := classify_fourO (conj Es) (conj Ea) (conj E1) (conj E2)
    (conj_commO e φ he Es_kr) (conj_commO e φ he Ea_kr) (conj_commO e φ he E1_kr)
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Es_idem h2 h3])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Ea_idem h2 h3])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, E1_idem h2 h3])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Es_Ea, map_zero])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Es_E1 h2 h3, map_zero])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Ea_E1 h2 h3, map_zero])
    (fun x => by
      simp only [hconj, ← map_add, E_sum h2 h3, LinearEquiv.symm_apply_apply]) hs
  have hc : ∀ {c : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)},
      (∀ g, IsO d g → ∀ f, c (kr g g g *ᵥ f) = g *ᵥ c f) →
      ∀ g x, (c ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)) (ρ g x) =
        σ g ((c ∘ₗ (e : W →ₗ[K] I3 (OL m k) → K)) x) := fun hc g x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hc _ (hO g), hσ]
  have finish : ∀ {E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)}
      {c : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)} {ι : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)},
      LayerO d E c ι → Function.Injective ι → N' ≤ LinearMap.range (conj E) →
      ∃ Q : Submodule K W, Inv ρ Q ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
    intro E c ι L hinj hN'
    have H := half_of_layerO L hinj hd hp5 h12 hm4 e φ he hO hsurj hσ (ρ := ρ) (σ := σ)
    rcases classify_half (hc L.c_kr) H hs' (hN'.trans range_conjO) with h | h
    · obtain ⟨N'', P'', hs'', hi''⟩ := h
      exact absurd (hDeg N P hs ⟨N'', P'', hs'', subquotIso_trans hs.invN hs'.invN hi' hi''⟩) hnd
    · exact witness_of_halfO H (hc L.c_kr) Deg hDeg hs (subquotIso_trans hs.invN hs'.invN hi' h)
  rcases hX with hX | hX | hX | hX
  · exact finish (layerO_sym hd h2 h3 h12 hm) (inj_symO h2 h3 hm2) hX
  · exact finish (layerO_alt hd h2 h3 h12 hm) (inj_symO h2 h3 hm2) hX
  · exact finish (layerO_E1 hd h2 h3 h12 hm) (inj_E1O h2 h3 hm2) hX
  · exact finish (layerO_E2 hd h2 h3 h12 hm) (inj_E2O h2 hm2) hX

end Coords

end GroupIso.W15Ax
