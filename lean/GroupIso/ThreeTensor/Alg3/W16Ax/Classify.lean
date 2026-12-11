import GroupIso.ThreeTensor.Alg3.W12Ax.MSub

/-!
# Simple subquotients along the filtration of the cube in characteristic three

Generic part of the type-`A` pure cube in characteristic `3` (`cubic:socle-witness`, `cubic:detection`). The tensor cube `W` has invariant subspaces

* `Tp ⊇ Zp ⊇ Gam ⊇ GamP` with layers `Tp / Zp ≅ GamP` (by `cs`), `Zp / Gam ↪ Lam` (by `ψ`) and
  `Gam / GamP ↪ V` (by `d`, a degree-one module),
* `Tm ⊇ Zm ⊇ Lam` with layers `Tm / Zm ↪ Lam` (by `cs`) and `Zm / Lam ↪ GamP` (by `ψ`),

a projection `π` of `W` onto `Tm` with kernel `Tp`, and simple `GamP` and `Lam` (`Filt3`). Then
every simple subquotient of `W` is isomorphic to a simple subquotient of `V`, to `GamP` or to
`Lam` (`classify3`), and a simple subquotient not of the first kind has the actual submodule
`Gam` (the invariant tensors `Γ³V`) or `Lam` (the image of `Λ³V`) as witness for the socle argument
(`witness3`), as in `cubic:binary-pure-powers` ("These submodules again give both required
embeddings").
-/

namespace GroupIso.W16Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax

variable {k G W V : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V]

/-- The filtration data of the cube in characteristic three. -/
structure Filt3 (ρ : Representation k G W) (σ : Representation k G V)
    (Tp Tm Zp Zm Gam GamP Lam : Submodule k W) (π cs ψ : W →ₗ[k] W) (d : W →ₗ[k] V) : Prop where
  invTp : Inv ρ Tp
  invZp : Inv ρ Zp
  invZm : Inv ρ Zm
  invGam : Inv ρ Gam
  invGamP : Inv ρ GamP
  invLam : Inv ρ Lam
  eqπ : ∀ g x, π (ρ g x) = ρ g (π x)
  eqcs : ∀ g x, cs (ρ g x) = ρ g (cs x)
  eqψ : ∀ g x, ψ (ρ g x) = ρ g (ψ x)
  eqd : ∀ g, ∀ x ∈ Gam, d (ρ g x) = σ g (d x)
  πker : ∀ x, π x = 0 → x ∈ Tp
  πT : ∀ x, π x ∈ Tm
  csTp_ker : ∀ x ∈ Tp, cs x = 0 → x ∈ Zp
  csTp : ∀ x ∈ Tp, cs x ∈ GamP
  ZpTp : Zp ≤ Tp
  ψZp_ker : ∀ x ∈ Zp, ψ x = 0 → x ∈ Gam
  ψZp : ∀ x ∈ Zp, ψ x ∈ Lam
  GamZp : Gam ≤ Zp
  dker : ∀ x ∈ Gam, d x = 0 → x ∈ GamP
  GamPGam : GamP ≤ Gam
  csTm_ker : ∀ x ∈ Tm, cs x = 0 → x ∈ Zm
  csTm : ∀ x ∈ Tm, cs x ∈ Lam
  ZmTm : Zm ≤ Tm
  ψZm_ker : ∀ x ∈ Zm, ψ x = 0 → x ∈ Lam
  ψZm : ∀ x ∈ Zm, ψ x ∈ GamP
  LamZm : Lam ≤ Zm
  simpGamP : ∀ X : Submodule k W, X ≤ GamP → Inv ρ X → X = ⊥ ∨ X = GamP
  simpLam : ∀ X : Submodule k W, X ≤ Lam → Inv ρ X → X = ⊥ ∨ X = Lam

theorem simp_bot {ρ : Representation k G W} {S : Submodule k W}
    (h : ∀ X : Submodule k W, X ≤ S → Inv ρ X → X = ⊥ ∨ X = S) :
    ∀ X : Submodule k W, ⊥ ≤ X → X ≤ S → Inv ρ X → X = ⊥ ∨ X = S :=
  fun X _ hX hinv => h X hX hinv

/-- **A simple subquotient inside a layer mapped into a simple submodule** is that submodule. -/
theorem to_simple {ρ : Representation k G W} (f : W →ₗ[k] W) (hf : ∀ g x, f (ρ g x) = ρ g (f x))
    {N P B S : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hNB : N ≤ B)
    (hker : ∀ x ∈ B, f x = 0 → x ∈ P) (himg : ∀ x ∈ B, f x ∈ S)
    (hS : ∀ X : Submodule k W, X ≤ S → Inv ρ X → X = ⊥ ∨ X = S) :
    SubquotIso ρ N P ρ S ⊥ := by
  obtain ⟨hs', hi⟩ := sq_map f hs (fun g x _ => hf g x) (fun x hx h0 => hker x (hNB hx) h0)
  have hle : N.map f ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact himg x (hNB hx)
  obtain ⟨h1, h2⟩ := sq_layer (simp_bot hS) hs' bot_le hle
  rw [h1, h2] at hi
  exact hi

section

variable {ρ : Representation k G W} {σ : Representation k G V}
  {Tp Tm Zp Zm Gam GamP Lam : Submodule k W} {π cs ψ : W →ₗ[k] W} {d : W →ₗ[k] V}

/-- Simple subquotients inside `Gam`. -/
theorem gam_layer (H : Filt3 ρ σ Tp Tm Zp Zm Gam GamP Lam π cs ψ d) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (hN : N ≤ Gam) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      SubquotIso ρ N P ρ GamP ⊥ := by
  rcases sq_split hs H.invGamP with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · obtain ⟨h1, h2⟩ := sq_layer (simp_bot H.simpGamP) hs₁ bot_le inf_le_right
    rw [h1, h2] at hi₁
    exact Or.inr hi₁
  · have hNG : N ⊔ GamP ≤ Gam := sup_le hN H.GamPGam
    obtain ⟨hs₂, hi₂⟩ := sq_map d hs₁ (fun g x hx => H.eqd g x (hNG hx))
      (fun x hx h0 => Submodule.mem_sup_right (H.dker x (hNG hx) h0))
    exact Or.inl ⟨_, _, hs₂, subquotIso_trans hs.invN hs₁.invN hi₁ hi₂⟩

/-- Simple subquotients inside `Tm`. -/
theorem tm_layer (H : Filt3 ρ σ Tp Tm Zp Zm Gam GamP Lam π cs ψ d) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (hN : N ≤ Tm) :
    SubquotIso ρ N P ρ GamP ⊥ ∨ SubquotIso ρ N P ρ Lam ⊥ := by
  rcases sq_split hs H.invZm with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · rcases sq_split hs₁ H.invLam with ⟨hs₂, hi₂⟩ | ⟨hs₂, hi₂⟩
    · obtain ⟨h1, h2⟩ := sq_layer (simp_bot H.simpLam) hs₂ bot_le inf_le_right
      rw [h1, h2] at hi₂
      exact Or.inr (subquotIso_trans hs.invN hs₁.invN hi₁ hi₂)
    · have hi₃ := to_simple ψ H.eqψ hs₂ (sup_le inf_le_right H.LamZm)
        (fun x hx h0 => Submodule.mem_sup_right (H.ψZm_ker x hx h0))
        H.ψZm H.simpGamP
      exact Or.inl (subquotIso_trans hs.invN hs₁.invN hi₁
        (subquotIso_trans hs₁.invN hs₂.invN hi₂ hi₃))
  · have hi₂ := to_simple cs H.eqcs hs₁ (sup_le hN H.ZmTm)
      (fun x hx h0 => Submodule.mem_sup_right (H.csTm_ker x hx h0)) H.csTm H.simpLam
    exact Or.inr (subquotIso_trans hs.invN hs₁.invN hi₁ hi₂)

/-- **Classification of the simple subquotients of the cube in characteristic three.** -/
theorem classify3 (H : Filt3 ρ σ Tp Tm Zp Zm Gam GamP Lam π cs ψ d) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      SubquotIso ρ N P ρ GamP ⊥ ∨ SubquotIso ρ N P ρ Lam ⊥ := by
  rcases sq_split hs H.invTp with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · rcases sq_split hs₁ H.invZp with ⟨hs₂, hi₂⟩ | ⟨hs₂, hi₂⟩
    · have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
      rcases sq_split hs₂ H.invGam with ⟨hs₃, hi₃⟩ | ⟨hs₃, hi₃⟩
      · have hi₁₃ := subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃
        rcases gam_layer H hs₃ inf_le_right with ⟨N', P', hs₄, hi₄⟩ | hi₄
        · exact Or.inl ⟨N', P', hs₄, subquotIso_trans hs.invN hs₃.invN hi₁₃ hi₄⟩
        · exact Or.inr (Or.inl (subquotIso_trans hs.invN hs₃.invN hi₁₃ hi₄))
      · have hi₄ := to_simple ψ H.eqψ hs₃ (sup_le inf_le_right H.GamZp)
          (fun x hx h0 => Submodule.mem_sup_right (H.ψZp_ker x hx h0)) H.ψZp H.simpLam
        exact Or.inr (Or.inr (subquotIso_trans hs.invN hs₂.invN hi₁₂
          (subquotIso_trans hs₂.invN hs₃.invN hi₃ hi₄)))
    · have hi₃ := to_simple cs H.eqcs hs₂ (sup_le inf_le_right H.ZpTp)
        (fun x hx h0 => Submodule.mem_sup_right (H.csTp_ker x hx h0)) H.csTp H.simpGamP
      exact Or.inr (Or.inl (subquotIso_trans hs.invN hs₁.invN hi₁
        (subquotIso_trans hs₁.invN hs₂.invN hi₂ hi₃)))
  · obtain ⟨hs₂, hi₂⟩ := sq_map π hs₁ (fun g x _ => H.eqπ g x)
      (fun x _ h0 => Submodule.mem_sup_right (H.πker x h0))
    have hle : (N ⊔ Tp).map π ≤ Tm := by
      rintro _ ⟨x, -, rfl⟩
      exact H.πT x
    have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
    rcases tm_layer H hs₂ hle with hi₃ | hi₃
    · exact Or.inr (Or.inl (subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃))
    · exact Or.inr (Or.inr (subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃))

/-- **The witness for the socle argument** (`cubic:socle-witness`, `cubic:detection`). If a simple
subquotient `N/P` of the cube is not of degree type (`Deg`, which holds for every simple
subquotient isomorphic to a simple subquotient of `V`), then `Gam` or `Lam` is an actual
submodule containing a copy of `N/P` all of whose simple subquotients are of degree type or
isomorphic to `N/P`. -/
theorem witness3 (H : Filt3 ρ σ Tp Tm Zp Zm Gam GamP Lam π cs ψ d)
    (Deg : Submodule k W → Submodule k W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule k W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have hbot : Inv ρ (⊥ : Submodule k W) := fun g x hx => by
    rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  rcases classify3 H hs with h | hi | hi
  · exact absurd (hDeg N P hs h) hnd
  · -- the type of `GamP`: the witness is `Gam`
    have hsG : IsSimpleSubquot ρ GamP ⊥ := isSimpleSubquot_of_iso hs H.invGamP hbot bot_le hi
    have hi' := subquotIso_symm hs.invN H.invGamP hbot hi
    refine ⟨Gam, H.invGam, ⟨GamP, ⊥, H.GamPGam, hsG, hi'⟩, fun N' P' hN' hs' => ?_⟩
    rcases gam_layer H hs' hN' with h | h
    · exact Or.inl (hDeg N' P' hs' h)
    · exact Or.inr (subquotIso_trans hs'.invN H.invGamP h hi')
  · -- the type of `Lam`: the witness is `Lam`
    have hsL : IsSimpleSubquot ρ Lam ⊥ := isSimpleSubquot_of_iso hs H.invLam hbot bot_le hi
    have hi' := subquotIso_symm hs.invN H.invLam hbot hi
    refine ⟨Lam, H.invLam, ⟨Lam, ⊥, le_rfl, hsL, hi'⟩, fun N' P' hN' hs' => Or.inr ?_⟩
    obtain ⟨h1, h2⟩ := sq_layer (simp_bot H.simpLam) hs' bot_le hN'
    subst h1; subst h2
    exact hi'

end

end GroupIso.W16Ax
