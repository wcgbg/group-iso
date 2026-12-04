import GroupIso.Classical.P6bDerTr.Subquot

/-!
# Simple subquotients along a filtration with simple or natural layers

Generic helpers (Jordan–Hölder in the form used by the socle argument of `cubic:socle-witness`)
for the mixed type-`A` product of `cubic:detection` (`cubic:mixed-powers`):

* `sq_split`: a simple subquotient `N/P` is isomorphic to a simple subquotient below an invariant
  `F` (namely `(N ⊓ F)/(P ⊓ F)`) or above it (`(N ⊔ F)/(P ⊔ F)`);
* `sq_map`, `sq_comap`: simple subquotients move along equivariant maps that are injective on
  them;
* `sq_layer`: a simple subquotient between the two ends of a simple layer is that layer;
* `classify_two`, `witness_two`: if `W` has invariant subspaces `Tp`, `Tm`, `Kx ≤ Tx`, `Ax ≤ Kx`,
  a projection onto `Tm` killing only `Tp`, a map `c` to `V` whose kernel on `Tx` is `Kx`,
  injections `ιx : V → W` whose images contain `Ax`, and simple layers `Kx / Ax`, then every
  simple subquotient of `W` is isomorphic to a simple subquotient of `V`, to `Kp / Ap` or to
  `Km / Am`; so a simple subquotient that is not of the first kind has the actual submodule
  `Kp` or `Km` as a witness for the socle argument.
-/

namespace GroupIso.W12Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr

variable {k G W V : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V]

/-- Invariance of a subspace. -/
abbrev Inv (ρ : Representation k G W) (M : Submodule k W) : Prop := ∀ g, ∀ x ∈ M, ρ g x ∈ M

theorem inv_inf {ρ : Representation k G W} {M M' : Submodule k W} (h : Inv ρ M) (h' : Inv ρ M') :
    Inv ρ (M ⊓ M') := fun g x hx => ⟨h g x hx.1, h' g x hx.2⟩

theorem inv_sup {ρ : Representation k G W} {M M' : Submodule k W} (h : Inv ρ M) (h' : Inv ρ M') :
    Inv ρ (M ⊔ M') := fun g x hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (h g a ha) (h' g b hb)

/-- **Splitting a simple subquotient at an invariant subspace.** -/
theorem sq_split {ρ : Representation k G W} {N P F : Submodule k W} (hs : IsSimpleSubquot ρ N P)
    (hF : Inv ρ F) :
    (IsSimpleSubquot ρ (N ⊓ F) (P ⊓ F) ∧ SubquotIso ρ N P ρ (N ⊓ F) (P ⊓ F)) ∨
      (IsSimpleSubquot ρ (N ⊔ F) (P ⊔ F) ∧ SubquotIso ρ N P ρ (N ⊔ F) (P ⊔ F)) := by
  have hPN : P ≤ N := hs.le.le
  rcases hs.simple ((N ⊓ F) ⊔ P) le_sup_right (sup_le inf_le_left hPN)
      (inv_sup (inv_inf hs.invN hF) hs.invP) with h | h
  · -- `N ⊓ F ≤ P`: the subquotient lies above `F`
    right
    have hNF : ∀ x ∈ N, x ∈ F → x ∈ P := fun x hx hxF =>
      h ▸ Submodule.mem_sup_left ⟨hx, hxF⟩
    have hiso : SubquotIso ρ N P ρ (N ⊔ F) (P ⊔ F) := by
      refine ⟨LinearMap.id, fun x hx => Submodule.mem_sup_left hx, fun x hx => ⟨fun h' => ?_,
        fun h' => Submodule.mem_sup_left h'⟩, fun y hy => ?_, fun g x _ => by simp⟩
      · rw [LinearMap.id_apply] at h'
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h'
        have hbN : b ∈ N := by
          have : b = x - a := by rw [← hab]; abel
          rw [this]; exact N.sub_mem hx (hPN ha)
        have := P.add_mem ha (hNF b hbN hb)
        simpa [hab] using this
      · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
        exact ⟨a, ha, by simp [(P ⊔ F).neg_mem (Submodule.mem_sup_right hb)]⟩
    exact ⟨isSimpleSubquot_of_iso hs (inv_sup hs.invN hF) (inv_sup hs.invP hF)
      (sup_le_sup_right hPN _) hiso, hiso⟩
  · -- `N ≤ (N ⊓ F) ⊔ P`: the subquotient lies below `F`
    left
    have hinc : SubquotIso ρ (N ⊓ F) (P ⊓ F) ρ N P := by
      refine ⟨LinearMap.id, fun x hx => hx.1, fun x hx => ⟨fun h' => ⟨h', hx.2⟩, fun h' => h'.1⟩,
        fun y hy => ?_, fun g x _ => by simp⟩
      have hy' : y ∈ (N ⊓ F) ⊔ P := by rw [h]; exact hy
      obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hy'
      exact ⟨b, hb, by simp [P.neg_mem ha]⟩
    have hiso := subquotIso_symm (inv_inf hs.invN hF) hs.invN hs.invP hinc
    exact ⟨isSimpleSubquot_of_iso hs (inv_inf hs.invN hF) (inv_inf hs.invP hF)
      (inf_le_inf_right _ hPN) hiso, hiso⟩

/-- **Simple subquotients along an equivariant map** injective on them. -/
theorem sq_map {ρ : Representation k G W} {σ : Representation k G V} (f : W →ₗ[k] V)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P)
    (hf : ∀ g, ∀ x ∈ N, f (ρ g x) = σ g (f x)) (hker : ∀ x ∈ N, f x = 0 → x ∈ P) :
    IsSimpleSubquot σ (N.map f) (P.map f) ∧ SubquotIso ρ N P σ (N.map f) (P.map f) := by
  have hPN : P ≤ N := hs.le.le
  have hiso : SubquotIso ρ N P σ (N.map f) (P.map f) := by
    refine ⟨f, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨fun ⟨y, hy, hxy⟩ => ?_,
      fun h => ⟨x, h, rfl⟩⟩, fun y hy => ?_, fun g x hx => by rw [hf g x hx, sub_self]; exact
        (P.map f).zero_mem⟩
    · have h1 : x - y ∈ P := hker _ (N.sub_mem hx (hPN hy)) (by rw [map_sub, hxy, sub_self])
      have := P.add_mem h1 hy
      rwa [sub_add_cancel] at this
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by rw [sub_self]; exact (P.map f).zero_mem⟩
  have hinvN : Inv σ (N.map f) := fun g y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨ρ g x, hs.invN g x hx, hf g x hx⟩
  have hinvP : Inv σ (P.map f) := fun g y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨ρ g x, hs.invP g x hx, hf g x (hPN hx)⟩
  exact ⟨isSimpleSubquot_of_iso hs hinvN hinvP (Submodule.map_mono hPN) hiso, hiso⟩

/-- **Simple subquotients inside the image of an equivariant injection.** -/
theorem sq_comap {ρ : Representation k G W} {σ : Representation k G V} (ι : V →ₗ[k] W)
    (hinj : Function.Injective ι) (hι : ∀ g v, ι (σ g v) = ρ g (ι v)) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (hN : N ≤ LinearMap.range ι) :
    ∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P' := by
  obtain ⟨r, hr⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hr' : ∀ v, r (ι v) = v := fun v => LinearMap.congr_fun hr v
  refine ⟨_, _, sq_map r hs (fun g x hx => ?_) (fun x hx h0 => ?_)⟩
  · obtain ⟨v, rfl⟩ := hN hx
    rw [← hι, hr', hr']
  · obtain ⟨v, rfl⟩ := hN hx
    rw [hr'] at h0
    rw [h0, map_zero]
    exact P.zero_mem

/-- **A simple subquotient inside a simple layer is the layer.** -/
theorem sq_layer {ρ : Representation k G W} {A B N P : Submodule k W}
    (hsimp : ∀ X : Submodule k W, A ≤ X → X ≤ B → Inv ρ X → X = A ∨ X = B)
    (hs : IsSimpleSubquot ρ N P) (hA : A ≤ P) (hB : N ≤ B) : N = B ∧ P = A := by
  have hN : N = B := by
    rcases hsimp N (hA.trans hs.le.le) hB hs.invN with h | h
    · exact absurd (h ▸ hs.le) (not_lt_of_ge hA)
    · exact h
  refine ⟨hN, ?_⟩
  rcases hsimp P hA (hs.le.le.trans hB) hs.invP with h | h
  · exact h
  · exact absurd (hN ▸ h ▸ hs.le) (lt_irrefl _)

/-! ## Two halves with natural and simple layers -/

/-- The data of one half `T ⊇ Kx ⊇ Ax`: the map `c` to `V` has kernel `Kx` on `T`, the injection
`ι` covers `Ax`, and `Kx / Ax` is a simple layer. -/
structure Half (ρ : Representation k G W) (σ : Representation k G V) (c : W →ₗ[k] V)
    (ι : V →ₗ[k] W) (T Kx Ax : Submodule k W) : Prop where
  invK : Inv ρ Kx
  invA : Inv ρ Ax
  KT : Kx ≤ T
  AK : Ax ≤ Kx
  hc : ∀ x ∈ T, c x = 0 → x ∈ Kx
  inj : Function.Injective ι
  equiv : ∀ g v, ι (σ g v) = ρ g (ι v)
  Arange : Ax ≤ LinearMap.range ι
  simple : ∀ X : Submodule k W, Ax ≤ X → X ≤ Kx → Inv ρ X → X = Ax ∨ X = Kx

theorem classify_half {ρ : Representation k G W} {σ : Representation k G V} {c : W →ₗ[k] V}
    {ι : V →ₗ[k] W}
    (hc : ∀ g x, c (ρ g x) = σ g (c x)) {T Kx Ax : Submodule k W} (H : Half ρ σ c ι T Kx Ax)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hNT : N ≤ T) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      SubquotIso ρ N P ρ Kx Ax := by
  rcases sq_split hs H.invK with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · rcases sq_split hs₁ H.invA with ⟨hs₂, hi₂⟩ | ⟨hs₂, hi₂⟩
    · obtain ⟨N', P', hs₃, hi₃⟩ := sq_comap ι H.inj H.equiv hs₂
        (inf_le_right.trans H.Arange)
      left
      exact ⟨N', P', hs₃, subquotIso_trans hs.invN hs₁.invN hi₁
        (subquotIso_trans hs₁.invN hs₂.invN hi₂ hi₃)⟩
    · obtain ⟨h1, h2⟩ := sq_layer H.simple hs₂ le_sup_right
        (sup_le (inf_le_right) H.AK)
      right
      rw [h1, h2] at hi₂
      exact subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
  · obtain ⟨hs₃, hi₃⟩ := sq_map c hs₁ (fun g x _ => hc g x) (fun x hx h0 =>
      Submodule.mem_sup_right (H.hc x (sup_le hNT H.KT hx) h0))
    left
    exact ⟨_, _, hs₃, subquotIso_trans hs.invN hs₁.invN hi₁ hi₃⟩

/-- **Classification of the simple subquotients** of `W = Tp ⊕ Tm` with two halves. -/
theorem classify_two {ρ : Representation k G W} {σ : Representation k G V} {c : W →ₗ[k] V}
    (hc : ∀ g x, c (ρ g x) = σ g (c x)) {Tp Tm Kp Km Ap Am : Submodule k W} (hTp : Inv ρ Tp)
    (π : W →ₗ[k] W) (hπ : ∀ g x, π (ρ g x) = ρ g (π x)) (hπker : ∀ x, π x = 0 → x ∈ Tp)
    (hπT : ∀ x, π x ∈ Tm) {ιp ιm : V →ₗ[k] W} (Hp : Half ρ σ c ιp Tp Kp Ap)
    (Hm : Half ρ σ c ιm Tm Km Am)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      SubquotIso ρ N P ρ Kp Ap ∨ SubquotIso ρ N P ρ Km Am := by
  rcases sq_split hs hTp with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · rcases classify_half hc Hp hs₁ inf_le_right with ⟨N', P', hs₂, hi₂⟩ | hi₂
    · exact Or.inl ⟨N', P', hs₂, subquotIso_trans hs.invN hs₁.invN hi₁ hi₂⟩
    · exact Or.inr (Or.inl (subquotIso_trans hs.invN hs₁.invN hi₁ hi₂))
  · obtain ⟨hs₂, hi₂⟩ := sq_map π hs₁ (fun g x _ => hπ g x) (fun x _ h0 =>
      Submodule.mem_sup_right (hπker x h0))
    have hle : (N ⊔ Tp).map π ≤ Tm := by
      rintro _ ⟨x, -, rfl⟩
      exact hπT x
    have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
    rcases classify_half hc Hm hs₂ hle with ⟨N', P', hs₃, hi₃⟩ | hi₃
    · exact Or.inl ⟨N', P', hs₃, subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃⟩
    · exact Or.inr (Or.inr (subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃))

/-- **The witness for the socle argument** (`cubic:socle-witness`, `cubic:mixed-powers`). If a simple
subquotient `N/P` of `W` is not of degree type (`Deg`, which holds for every simple subquotient
isomorphic to a simple subquotient of `V`), then `Kp` or `Km` is an actual submodule containing a
copy of `N/P` all of whose other simple subquotients are of degree type or isomorphic to `N/P`. -/
theorem witness_two {ρ : Representation k G W} {σ : Representation k G V} {c : W →ₗ[k] V}
    (Deg : Submodule k W → Submodule k W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    (hc : ∀ g x, c (ρ g x) = σ g (c x)) {Tp Tm Kp Km Ap Am : Submodule k W} (hTp : Inv ρ Tp)
    (π : W →ₗ[k] W) (hπ : ∀ g x, π (ρ g x) = ρ g (π x)) (hπker : ∀ x, π x = 0 → x ∈ Tp)
    (hπT : ∀ x, π x ∈ Tm) {ιp ιm : V →ₗ[k] W} (Hp : Half ρ σ c ιp Tp Kp Ap)
    (Hm : Half ρ σ c ιm Tm Km Am)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule k W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have key : ∀ {ι : V →ₗ[k] W} {T Kx Ax : Submodule k W}, Half ρ σ c ι T Kx Ax → SubquotIso ρ N P ρ Kx Ax →
      ∃ Q : Submodule k W, Inv ρ Q ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
    intro ι T Kx Ax H hi
    have hsK : IsSimpleSubquot ρ Kx Ax := isSimpleSubquot_of_iso hs H.invK H.invA H.AK hi
    have hi' := subquotIso_symm hs.invN H.invK H.invA hi
    refine ⟨Kx, H.invK, ⟨Kx, Ax, le_rfl, hsK, hi'⟩, fun N' P' hN' hs' => ?_⟩
    rcases classify_half hc H hs' (hN'.trans H.KT) with h | h
    · exact Or.inl (hDeg N' P' hs' h)
    · exact Or.inr (subquotIso_trans hs'.invN H.invK h hi')
  rcases classify_two hc hTp π hπ hπker hπT Hp Hm hs with h | h | h
  · exact absurd (hDeg N P hs h) hnd
  · exact key Hp h
  · exact key Hm h

end GroupIso.W12Ax
