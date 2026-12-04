import GroupIso.ThreeTensor.Alg3.W12Ax.MSub

/-!
# Classifying simple subquotients along a filtration

Generic bookkeeping for the socle argument of `cubic:detection` (`cubic:socle-witness`), used for
the symplectic cube in characteristic `2` and `3`. `Cls ρ S T` says that every simple subquotient
`N/P` of `ρ` with `N ≤ S` has the property `T`. The lemmas:

* `cls_half`: inside the top `T` of a `Half` (`GroupIso.W12Ax.Half`: a contraction to `V`, an
  injective insertion of `V` and a simple layer `K / A`), every simple subquotient is a simple
  subquotient of `V` or isomorphic to `K / A`;
* `cls_ext`: if an invariant `F ≤ S` is classified and an equivariant `f` maps `S` into a
  classified `S'` with kernel inside `F`, then `S` is classified (for an iso-closed property);
  `cls_ext_rep` is the variant where `f` goes to another representation;
* `cls_witness`: if a classified `Q` contains a simple subquotient `K / A` isomorphic to `N/P`,
  and `N/P` is not of degree type, then `Q` is an actual submodule witness.
-/

namespace GroupIso.W18Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax

variable {k G W V : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V]

/-- Every simple subquotient `N/P` with `N ≤ S` has the property `T`. -/
def Cls (ρ : Representation k G W) (S : Submodule k W)
    (T : Submodule k W → Submodule k W → Prop) : Prop :=
  ∀ N P, IsSimpleSubquot ρ N P → N ≤ S → T N P

/-- The property `T` is invariant under isomorphisms of simple subquotients. -/
def IsoClosed (ρ : Representation k G W) (T : Submodule k W → Submodule k W → Prop) : Prop :=
  ∀ N P N' P', IsSimpleSubquot ρ N P → IsSimpleSubquot ρ N' P' → SubquotIso ρ N P ρ N' P' →
    T N' P' → T N P

/-- Isomorphic to a simple subquotient of `σ`. -/
def TypD (ρ : Representation k G W) (σ : Representation k G V) (N P : Submodule k W) : Prop :=
  ∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P'

/-- Isomorphic to the subquotient `K / A`. -/
def TypX (ρ : Representation k G W) (K A : Submodule k W) (N P : Submodule k W) : Prop :=
  SubquotIso ρ N P ρ K A

theorem isoClosed_typD (ρ : Representation k G W) (σ : Representation k G V) :
    IsoClosed ρ (TypD ρ σ) := by
  rintro N P N' P' hs hs' hi ⟨N'', P'', hs'', hi'⟩
  exact ⟨N'', P'', hs'', subquotIso_trans hs.invN hs'.invN hi hi'⟩

theorem isoClosed_typX (ρ : Representation k G W) (K A : Submodule k W) :
    IsoClosed ρ (TypX ρ K A) := by
  intro N P N' P' hs hs' hi h
  exact subquotIso_trans hs.invN hs'.invN hi h

theorem IsoClosed.or {ρ : Representation k G W} {T T' : Submodule k W → Submodule k W → Prop}
    (h : IsoClosed ρ T) (h' : IsoClosed ρ T') : IsoClosed ρ (fun N P => T N P ∨ T' N P) := by
  intro N P N' P' hs hs' hi hT
  rcases hT with hT | hT
  · exact Or.inl (h N P N' P' hs hs' hi hT)
  · exact Or.inr (h' N P N' P' hs hs' hi hT)

theorem Cls.mono {ρ : Representation k G W} {S S' : Submodule k W}
    {T T' : Submodule k W → Submodule k W → Prop} (h : Cls ρ S T) (hS : S' ≤ S)
    (hT : ∀ N P, T N P → T' N P) : Cls ρ S' T' :=
  fun N P hs hN => hT N P (h N P hs (hN.trans hS))

/-- **Inside a half.** -/
theorem cls_half {σ : Representation k G V} {ρ : Representation k G W} {c : W →ₗ[k] V}
    {ι : V →ₗ[k] W} (hc : ∀ g x, c (ρ g x) = σ g (c x)) {T Kx Ax : Submodule k W}
    (H : Half ρ σ c ι T Kx Ax) :
    Cls ρ T (fun N P => TypD ρ σ N P ∨ TypX ρ Kx Ax N P) :=
  fun _ _ hs hN => classify_half hc H hs hN


/-- **Inside a half whose contraction is equivariant only on its top.** -/
theorem cls_halfT {σ : Representation k G V} {ρ : Representation k G W} {c : W →ₗ[k] V}
    {ι : V →ₗ[k] W} {T Kx Ax : Submodule k W} (hc : ∀ g, ∀ x ∈ T, c (ρ g x) = σ g (c x))
    (H : Half ρ σ c ι T Kx Ax) :
    Cls ρ T (fun N P => TypD ρ σ N P ∨ TypX ρ Kx Ax N P) := by
  intro N P hs hNT
  rcases sq_split hs H.invK with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · rcases sq_split hs₁ H.invA with ⟨hs₂, hi₂⟩ | ⟨hs₂, hi₂⟩
    · obtain ⟨N', P', hs₃, hi₃⟩ := sq_comap ι H.inj H.equiv hs₂
        (inf_le_right.trans H.Arange)
      left
      exact ⟨N', P', hs₃, subquotIso_trans hs.invN hs₁.invN hi₁
        (subquotIso_trans hs₁.invN hs₂.invN hi₂ hi₃)⟩
    · obtain ⟨h1, h2⟩ := sq_layer H.simple hs₂ le_sup_right (sup_le inf_le_right H.AK)
      right
      rw [h1, h2] at hi₂
      exact subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
  · have hNT' : N ⊔ Kx ≤ T := sup_le hNT H.KT
    obtain ⟨hs₃, hi₃⟩ := sq_map c hs₁ (fun g x hx => hc g x (hNT' hx)) (fun x hx h0 =>
      Submodule.mem_sup_right (H.hc x (hNT' hx) h0))
    left
    exact ⟨_, _, hs₃, subquotIso_trans hs.invN hs₁.invN hi₁ hi₃⟩

/-- **A simple layer.** -/
theorem cls_simple {ρ : Representation k G W} {S : Submodule k W}
    (hS : ∀ X : Submodule k W, X ≤ S → Inv ρ X → X = ⊥ ∨ X = S) :
    Cls ρ S (TypX ρ S ⊥) := by
  intro N P hs hN
  obtain ⟨h1, h2⟩ := sq_layer (fun X _ hX hinv => hS X hX hinv) hs bot_le hN
  subst h1; subst h2
  exact ⟨LinearMap.id, fun x hx => hx, fun x _ => Iff.rfl, fun y hy => ⟨y, hy, by simp⟩,
    fun g x _ => by simp⟩

/-- **Extension along an invariant subspace and an equivariant map.** -/
theorem cls_ext {ρ : Representation k G W} {T : Submodule k W → Submodule k W → Prop}
    (hT : IsoClosed ρ T) {S F S' : Submodule k W} (hF : Inv ρ F) (hFS : F ≤ S)
    (hclF : Cls ρ F T) (f : W →ₗ[k] W) (hf : ∀ g x, f (ρ g x) = ρ g (f x))
    (hker : ∀ x ∈ S, f x = 0 → x ∈ F) (himg : ∀ x ∈ S, f x ∈ S') (hclS' : Cls ρ S' T) :
    Cls ρ S T := by
  intro N P hs hN
  rcases sq_split hs hF with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · exact hT N P _ _ hs hs₁ hi₁ (hclF _ _ hs₁ inf_le_right)
  · have hNS : N ⊔ F ≤ S := sup_le hN hFS
    obtain ⟨hs₂, hi₂⟩ := sq_map f hs₁ (fun g x _ => hf g x)
      (fun x hx h0 => Submodule.mem_sup_right (hker x (hNS hx) h0))
    have hle : (N ⊔ F).map f ≤ S' := by
      rintro _ ⟨x, hx, rfl⟩
      exact himg x (hNS hx)
    exact hT N P _ _ hs hs₂ (subquotIso_trans hs.invN hs₁.invN hi₁ hi₂) (hclS' _ _ hs₂ hle)

/-- **Extension along an invariant subspace and an equivariant map to another representation**
(the layer above `F` is a simple subquotient of `σ`). -/
theorem cls_ext_rep {ρ : Representation k G W} {σ : Representation k G V}
    {T : Submodule k W → Submodule k W → Prop} (hT : IsoClosed ρ T)
    (hTD : ∀ N P, IsSimpleSubquot ρ N P → TypD ρ σ N P → T N P) {S F : Submodule k W}
    (hF : Inv ρ F) (hFS : F ≤ S) (hclF : Cls ρ F T) (f : W →ₗ[k] V)
    (hf : ∀ g, ∀ x ∈ S, f (ρ g x) = σ g (f x)) (hker : ∀ x ∈ S, f x = 0 → x ∈ F) :
    Cls ρ S T := by
  intro N P hs hN
  rcases sq_split hs hF with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · exact hT N P _ _ hs hs₁ hi₁ (hclF _ _ hs₁ inf_le_right)
  · have hNS : N ⊔ F ≤ S := sup_le hN hFS
    obtain ⟨hs₂, hi₂⟩ := sq_map f hs₁ (fun g x hx => hf g x (hNS hx))
      (fun x hx h0 => Submodule.mem_sup_right (hker x (hNS hx) h0))
    exact hTD N P hs ⟨_, _, hs₂, subquotIso_trans hs.invN hs₁.invN hi₁ hi₂⟩

/-- **The witness for the socle argument** (`cubic:socle-witness`). -/
theorem cls_witness {ρ : Representation k G W} {Q Kx Ax : Submodule k W} (hQ : Inv ρ Q)
    (hKQ : Kx ≤ Q) (hK : Inv ρ Kx) (hA : Inv ρ Ax) (hAK : Ax ≤ Kx)
    (Deg : Submodule k W → Submodule k W → Prop) {D : Submodule k W → Submodule k W → Prop}
    (hD : ∀ N P, IsSimpleSubquot ρ N P → D N P → Deg N P)
    (hcl : Cls ρ Q (fun N P => D N P ∨ TypX ρ Kx Ax N P))
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hi : SubquotIso ρ N P ρ Kx Ax) :
    ∃ Q : Submodule k W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have hsK : IsSimpleSubquot ρ Kx Ax := isSimpleSubquot_of_iso hs hK hA hAK hi
  have hi' := subquotIso_symm hs.invN hK hA hi
  refine ⟨Q, hQ, ⟨Kx, Ax, hKQ, hsK, hi'⟩, fun N' P' hN' hs' => ?_⟩
  rcases hcl N' P' hs' hN' with h | h
  · exact Or.inl (hD N' P' hs' h)
  · exact Or.inr (subquotIso_trans hs'.invN hK h hi')

end GroupIso.W18Ax
