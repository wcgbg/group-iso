import GroupIso.ThreeTensor.Alg3.W16Ax.Classify

/-!
# Simple subquotients along the filtration of the cube in characteristic two

Generic part of the type-`A` pure cube in characteristic `2` (`cubic:socle-witness`, `cubic:binary-pure-powers`). The tensor cube `W` has invariant subspaces

* `E ⊇ E1` (`e V^{⊗3}` and its simple layer) with `E / E1 ↪ E1` (by `ψ = 1 + sw`),
* `R ⊇ Gam ⊇ Lam` (`(1 - e) V^{⊗3}`, the invariant tensors `Γ³V` and the image of `Λ³V`) with
  `R / Gam ↪ Lam` (by `ψ`) and `Gam / Lam ↪ V'` (by `d`, into a module of degree two),

a map `cs` of `W` onto `R` with kernel `E`, and simple `E1` and `Lam` (`Filt2`). Then every simple
subquotient of `W` is isomorphic to a simple subquotient of `V'`, to `E1` or to `Lam`
(`classify2`), and one not of the first kind has the actual submodule `E` or `R` as witness for
the socle argument (`witness2`): "The socle argument gives the embeddings in characteristic two
without a semisimplicity assumption on either position summand" (`cubic:mixed-powers`).
-/

namespace GroupIso.W16Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax

variable {k G W V : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V]

/-- The filtration data of the cube in characteristic two. -/
structure Filt2 (ρ : Representation k G W) (σ : Representation k G V)
    (E E1 R Gam Lam : Submodule k W) (cs ψ : W →ₗ[k] W) (d : W →ₗ[k] V) : Prop where
  invE : Inv ρ E
  invE1 : Inv ρ E1
  invR : Inv ρ R
  invGam : Inv ρ Gam
  invLam : Inv ρ Lam
  eqcs : ∀ g x, cs (ρ g x) = ρ g (cs x)
  eqψ : ∀ g x, ψ (ρ g x) = ρ g (ψ x)
  eqd : ∀ g, ∀ x ∈ Gam, d (ρ g x) = σ g (d x)
  csker : ∀ x, cs x = 0 → x ∈ E
  csR : ∀ x, cs x ∈ R
  E1E : E1 ≤ E
  ψE_ker : ∀ x ∈ E, ψ x = 0 → x ∈ E1
  ψE : ∀ x ∈ E, ψ x ∈ E1
  GamR : Gam ≤ R
  ψR_ker : ∀ x ∈ R, ψ x = 0 → x ∈ Gam
  ψR : ∀ x ∈ R, ψ x ∈ Lam
  LamGam : Lam ≤ Gam
  dker : ∀ x ∈ Gam, d x = 0 → x ∈ Lam
  simpE1 : ∀ X : Submodule k W, X ≤ E1 → Inv ρ X → X = ⊥ ∨ X = E1
  simpLam : ∀ X : Submodule k W, X ≤ Lam → Inv ρ X → X = ⊥ ∨ X = Lam

section

variable {ρ : Representation k G W} {σ : Representation k G V}
  {E E1 R Gam Lam : Submodule k W} {cs ψ : W →ₗ[k] W} {d : W →ₗ[k] V}

/-- Simple subquotients inside `E`. -/
theorem e_layer (H : Filt2 ρ σ E E1 R Gam Lam cs ψ d) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (hN : N ≤ E) : SubquotIso ρ N P ρ E1 ⊥ := by
  rcases sq_split hs H.invE1 with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · obtain ⟨h1, h2⟩ := sq_layer (simp_bot H.simpE1) hs₁ bot_le inf_le_right
    rw [h1, h2] at hi₁
    exact hi₁
  · have hi₂ := to_simple ψ H.eqψ hs₁ (sup_le hN H.E1E)
      (fun x hx h0 => Submodule.mem_sup_right (H.ψE_ker x hx h0)) H.ψE H.simpE1
    exact subquotIso_trans hs.invN hs₁.invN hi₁ hi₂

/-- Simple subquotients inside `Gam`. -/
theorem gam_layer2 (H : Filt2 ρ σ E E1 R Gam Lam cs ψ d) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (hN : N ≤ Gam) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      SubquotIso ρ N P ρ Lam ⊥ := by
  rcases sq_split hs H.invLam with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · obtain ⟨h1, h2⟩ := sq_layer (simp_bot H.simpLam) hs₁ bot_le inf_le_right
    rw [h1, h2] at hi₁
    exact Or.inr hi₁
  · have hNG : N ⊔ Lam ≤ Gam := sup_le hN H.LamGam
    obtain ⟨hs₂, hi₂⟩ := sq_map d hs₁ (fun g x hx => H.eqd g x (hNG hx))
      (fun x hx h0 => Submodule.mem_sup_right (H.dker x (hNG hx) h0))
    exact Or.inl ⟨_, _, hs₂, subquotIso_trans hs.invN hs₁.invN hi₁ hi₂⟩

/-- Simple subquotients inside `R`. -/
theorem r_layer (H : Filt2 ρ σ E E1 R Gam Lam cs ψ d) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (hN : N ≤ R) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      SubquotIso ρ N P ρ Lam ⊥ := by
  rcases sq_split hs H.invGam with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · rcases gam_layer2 H hs₁ inf_le_right with ⟨N', P', hs₂, hi₂⟩ | hi₂
    · exact Or.inl ⟨N', P', hs₂, subquotIso_trans hs.invN hs₁.invN hi₁ hi₂⟩
    · exact Or.inr (subquotIso_trans hs.invN hs₁.invN hi₁ hi₂)
  · have hi₂ := to_simple ψ H.eqψ hs₁ (sup_le hN H.GamR)
      (fun x hx h0 => Submodule.mem_sup_right (H.ψR_ker x hx h0)) H.ψR H.simpLam
    exact Or.inr (subquotIso_trans hs.invN hs₁.invN hi₁ hi₂)

/-- **Classification of the simple subquotients of the cube in characteristic two.** -/
theorem classify2 (H : Filt2 ρ σ E E1 R Gam Lam cs ψ d) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      SubquotIso ρ N P ρ E1 ⊥ ∨ SubquotIso ρ N P ρ Lam ⊥ := by
  rcases sq_split hs H.invE with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · exact Or.inr (Or.inl (subquotIso_trans hs.invN hs₁.invN hi₁ (e_layer H hs₁ inf_le_right)))
  · obtain ⟨hs₂, hi₂⟩ := sq_map cs hs₁ (fun g x _ => H.eqcs g x)
      (fun x _ h0 => Submodule.mem_sup_right (H.csker x h0))
    have hle : (N ⊔ E).map cs ≤ R := by
      rintro _ ⟨x, -, rfl⟩
      exact H.csR x
    have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
    rcases r_layer H hs₂ hle with ⟨N', P', hs₃, hi₃⟩ | hi₃
    · exact Or.inl ⟨N', P', hs₃, subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃⟩
    · exact Or.inr (Or.inr (subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃))

/-- **The witness for the socle argument in characteristic two** (`cubic:socle-witness`, `cubic:binary-pure-powers`). If a simple subquotient `N/P` of the cube is not of degree type, then `E`
(`= e V^{⊗3}`) or `R` (`= (1 - e) V^{⊗3}`) is an actual submodule containing a copy of `N/P` all of
whose simple subquotients are of degree type or isomorphic to `N/P`. -/
theorem witness2 (H : Filt2 ρ σ E E1 R Gam Lam cs ψ d)
    (Deg : Submodule k W → Submodule k W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule k W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have hbot : Inv ρ (⊥ : Submodule k W) := fun g x hx => by
    rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  rcases classify2 H hs with h | hi | hi
  · exact absurd (hDeg N P hs h) hnd
  · -- the type of `E1`: the witness is `E`
    have hsE : IsSimpleSubquot ρ E1 ⊥ := isSimpleSubquot_of_iso hs H.invE1 hbot bot_le hi
    have hi' := subquotIso_symm hs.invN H.invE1 hbot hi
    refine ⟨E, H.invE, ⟨E1, ⊥, H.E1E, hsE, hi'⟩, fun N' P' hN' hs' => Or.inr ?_⟩
    exact subquotIso_trans hs'.invN H.invE1 (e_layer H hs' hN') hi'
  · -- the type of `Lam`: the witness is `R`
    have hsL : IsSimpleSubquot ρ Lam ⊥ := isSimpleSubquot_of_iso hs H.invLam hbot bot_le hi
    have hi' := subquotIso_symm hs.invN H.invLam hbot hi
    refine ⟨R, H.invR, ⟨Lam, ⊥, H.LamGam.trans H.GamR, hsL, hi'⟩, fun N' P' hN' hs' => ?_⟩
    rcases r_layer H hs' hN' with h | h
    · exact Or.inl (hDeg N' P' hs' h)
    · exact Or.inr (subquotIso_trans hs'.invN H.invLam h hi')

end

end GroupIso.W16Ax
