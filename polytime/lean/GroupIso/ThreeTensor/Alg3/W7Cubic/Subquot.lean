import GroupIso.Prelim.TensorModule
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Simple subquotients and their isomorphisms, for families of linear maps

Helpers for `GroupIso.W4Cubic.cubic_targets_detect` (`cubic:detection`):
a simple subquotient of a direct sum is isomorphic to a simple subquotient of one summand. The
acting "group" is an arbitrary index type `G` with a family `A : G → V →ₗ[F] V` of linear maps
(no multiplicativity is needed).

* `Inv A X`: `X` is invariant; `SQ A N P`: `P ≤ N` are invariant and nothing invariant lies
  strictly between them (`N = P` is allowed); `gact A c`: the action of `c : G →₀ F`.
* `SQIso A N P B N' P'`: a linear map `f` inducing an equivariant bijection `N/P → N'/P'`.
* `sqIso_trans`, `sqIso_symm`, `SQ.of_sqIso` (simplicity passes along an isomorphism),
  `gact_sqIso` (so does non-annihilation by `c`), `sqIso_of_equiv`.
* `sq_split`: for jointly injective equivariant maps `π₁ : V → V₁`, `π₂ : V → V₂`, a simple
  subquotient of `V` is isomorphic to one of `V₁` (its image) or of `V₂`.
-/

namespace GroupIso.W7Cubic

section Generic

variable {F G V V' V'' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V'] [AddCommGroup V''] [Module F V'']

/-- `X` is invariant under every `A g`. -/
def Inv (A : G → V →ₗ[F] V) (X : Submodule F V) : Prop := ∀ g, ∀ x ∈ X, A g x ∈ X

/-- `N/P` is a simple (or zero) subquotient: `P ≤ N` are invariant and every invariant `X` with
`P ≤ X ≤ N` is `P` or `N`. -/
structure SQ (A : G → V →ₗ[F] V) (N P : Submodule F V) : Prop where
  le : P ≤ N
  invN : Inv A N
  invP : Inv A P
  simple : ∀ X : Submodule F V, P ≤ X → X ≤ N → Inv A X → X = P ∨ X = N

/-- An isomorphism `N/P ≅ N'/P'` of subquotients induced by a linear map `f`. -/
def SQIso (A : G → V →ₗ[F] V) (N P : Submodule F V) (B : G → V' →ₗ[F] V')
    (N' P' : Submodule F V') : Prop :=
  ∃ f : V →ₗ[F] V', (∀ x ∈ N, f x ∈ N') ∧ (∀ x ∈ N, f x ∈ P' ↔ x ∈ P) ∧
    (∀ y ∈ N', ∃ x ∈ N, f x - y ∈ P') ∧ ∀ g, ∀ x ∈ N, f (A g x) - B g (f x) ∈ P'

/-- The action of an element `c` of the group algebra. -/
def gact (A : G → V →ₗ[F] V) (c : G →₀ F) (x : V) : V := c.sum fun g a => a • A g x

theorem Inv.sup {A : G → V →ₗ[F] V} {X Y : Submodule F V} (hX : Inv A X) (hY : Inv A Y) :
    Inv A (X ⊔ Y) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (hX g a ha) (hY g b hb)

theorem Inv.inf {A : G → V →ₗ[F] V} {X Y : Submodule F V} (hX : Inv A X) (hY : Inv A Y) :
    Inv A (X ⊓ Y) :=
  fun g x hx => ⟨hX g x hx.1, hY g x hx.2⟩

theorem inv_ker {A : G → V →ₗ[F] V} {A₁ : G → V' →ₗ[F] V'} (π : V →ₗ[F] V')
    (hπ : ∀ g x, π (A g x) = A₁ g (π x)) : Inv A (LinearMap.ker π) := by
  intro g x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hπ, hx, map_zero]

theorem inv_map {A : G → V →ₗ[F] V} {A₁ : G → V' →ₗ[F] V'} (π : V →ₗ[F] V')
    (hπ : ∀ g x, π (A g x) = A₁ g (π x)) {X : Submodule F V} (hX : Inv A X) :
    Inv A₁ (X.map π) := by
  rintro g _ ⟨x, hx, rfl⟩
  exact ⟨A g x, hX g x hx, hπ g x⟩

theorem gact_mem {A : G → V →ₗ[F] V} {X : Submodule F V} (hX : Inv A X) (c : G →₀ F) {x : V}
    (hx : x ∈ X) : gact A c x ∈ X :=
  Submodule.finsuppSum_mem _ _ _ _ fun g _ => X.smul_mem _ (hX g x hx)

theorem map_gact (A : G → V →ₗ[F] V) (f : V →ₗ[F] V') (c : G →₀ F) (x : V) :
    f (gact A c x) = c.sum fun g a => a • f (A g x) := by
  simp only [gact, map_finsuppSum, map_smul]

/-- Isomorphisms of subquotients compose. -/
theorem sqIso_trans {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} {C : G → V'' →ₗ[F] V''}
    {N P : Submodule F V} {N' P' : Submodule F V'} {N'' P'' : Submodule F V''} (hP' : P' ≤ N')
    (h1 : SQIso A N P B N' P') (h2 : SQIso B N' P' C N'' P'') : SQIso A N P C N'' P'' := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h1
  obtain ⟨f', hf'N, hf'P, hf's, hf'e⟩ := h2
  refine ⟨f' ∘ₗ f, fun x hx => hf'N _ (hfN x hx), fun x hx => ?_, fun z hz => ?_,
    fun g x hx => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [hf'P _ (hfN x hx), hfP x hx]
  · obtain ⟨y, hy, hy'⟩ := hf's z hz
    obtain ⟨x, hx, hx'⟩ := hfs y hy
    refine ⟨x, hx, ?_⟩
    have hmem : f x - y ∈ N' := N'.sub_mem (hfN x hx) hy
    have h3 : f' (f x - y) ∈ P'' := (hf'P _ hmem).2 hx'
    simp only [LinearMap.comp_apply]
    have e : f' (f x) - z = f' (f x - y) + (f' y - z) := by rw [map_sub]; abel
    rw [e]; exact P''.add_mem h3 hy'
  · simp only [LinearMap.comp_apply]
    have h3 := hfe g x hx
    have hmem : f (A g x) - B g (f x) ∈ N' := hP' h3
    have e : f' (f (A g x)) - C g (f' (f x)) =
        f' (f (A g x) - B g (f x)) + (f' (B g (f x)) - C g (f' (f x))) := by
      rw [map_sub]; abel
    rw [e]; exact P''.add_mem ((hf'P _ hmem).2 h3) (hf'e g _ (hfN x hx))

/-- Isomorphisms of subquotients can be inverted (over a field). -/
theorem sqIso_symm {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} {N P : Submodule F V}
    {N' P' : Submodule F V'} (hs : SQ A N P) (hs' : SQ B N' P') (h : SQIso A N P B N' P') :
    SQIso B N' P' A N P := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h
  set P'' : Submodule F N' := P'.comap N'.subtype with hP''
  set f0 : N →ₗ[F] N' := (f.domRestrict N).codRestrict N' (fun x => hfN x x.2) with hf0
  set q : N →ₗ[F] N' ⧸ P'' := P''.mkQ ∘ₗ f0 with hq
  have hqx : ∀ x : N, ∀ y : N', q x = P''.mkQ y ↔ f x - y ∈ P' := by
    intro x y
    rw [hq, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    rfl
  have hq0 : ∀ x : N, q x = 0 ↔ (x : V) ∈ P := by
    intro x
    rw [← (P''.mkQ).map_zero, hqx x 0]
    simp only [ZeroMemClass.coe_zero, sub_zero]
    exact hfP x x.2
  have hsurj : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    obtain ⟨y, rfl⟩ := P''.mkQ_surjective z
    obtain ⟨x, hx, hx'⟩ := hfs y y.2
    exact ⟨⟨x, hx⟩, (hqx ⟨x, hx⟩ y).2 hx'⟩
  obtain ⟨s, hs0⟩ := q.exists_rightInverse_of_surjective hsurj
  have hqs : ∀ z, q (s z) = z := fun z => LinearMap.congr_fun hs0 z
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (N.subtype ∘ₗ s ∘ₗ P''.mkQ)
  have hgy : ∀ y : N', g y = (s (P''.mkQ y) : V) := fun y => LinearMap.congr_fun hg y
  refine ⟨g, fun y hy => ?_, fun y hy => ?_, fun x hx => ?_, fun h y hy => ?_⟩
  · rw [hgy ⟨y, hy⟩]; exact (s _).2
  · rw [hgy ⟨y, hy⟩, ← hq0, hqs, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  · refine ⟨f x, hfN x hx, ?_⟩
    rw [hgy ⟨f x, hfN x hx⟩]
    have : q (s (P''.mkQ ⟨f x, hfN x hx⟩) - ⟨x, hx⟩) = 0 := by
      rw [map_sub, hqs, sub_eq_zero, eq_comm, hqx]
      simp
    rw [hq0] at this
    simpa using this
  · have hy' : B h y ∈ N' := hs'.invN h y hy
    rw [hgy ⟨_, hy'⟩, hgy ⟨y, hy⟩]
    set x : N := s (P''.mkQ ⟨y, hy⟩) with hx
    have hρx : A h x ∈ N := hs.invN h x x.2
    have hxy : f x - y ∈ P' := (hqx x ⟨y, hy⟩).1 (hqs _)
    have key : q (s (P''.mkQ ⟨_, hy'⟩) - ⟨A h x, hρx⟩) = 0 := by
      rw [map_sub, hqs, sub_eq_zero, eq_comm, hqx]
      have e : f (A h x) - B h y = (f (A h x) - B h (f x)) + B h (f x - y) := by
        rw [map_sub]; abel
      simp only
      rw [e]
      exact P'.add_mem (hfe h x x.2) (hs'.invP h _ hxy)
    rw [hq0] at key
    simpa using key

/-- Simplicity passes along an isomorphism of subquotients. -/
theorem SQ.of_sqIso {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} {N P : Submodule F V}
    {N' P' : Submodule F V'} (hs : SQ A N P) (h : SQIso A N P B N' P') (hle : P' ≤ N')
    (hN' : Inv B N') (hP' : Inv B P') : SQ B N' P' := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h
  refine ⟨hle, hN', hP', fun X hPX hXN hX => ?_⟩
  let Y : Submodule F V := N ⊓ X.comap f
  have hPY : P ≤ Y := fun x hx => ⟨hs.le hx, hPX ((hfP x (hs.le hx)).2 hx)⟩
  have hYinv : Inv A Y := by
    intro g x hx
    refine ⟨hs.invN g x hx.1, ?_⟩
    show f (A g x) ∈ X
    have e : f (A g x) = (f (A g x) - B g (f x)) + B g (f x) := by abel
    rw [e]
    exact X.add_mem (hPX (hfe g x hx.1)) (hX g _ hx.2)
  rcases hs.simple Y hPY inf_le_left hYinv with hY | hY
  · left
    refine le_antisymm (fun y hy => ?_) hPX
    obtain ⟨x, hx, hxy⟩ := hfs y (hXN hy)
    have hfx : f x ∈ X := by
      have e : f x = (f x - y) + y := by abel
      rw [e]; exact X.add_mem (hPX hxy) hy
    have hxP : x ∈ P := hY ▸ (⟨hx, hfx⟩ : x ∈ Y)
    have e : y = f x - (f x - y) := by abel
    rw [e]
    exact P'.sub_mem ((hfP x hx).2 hxP) hxy
  · right
    refine le_antisymm hXN (fun y hy => ?_)
    obtain ⟨x, hx, hxy⟩ := hfs y hy
    have hxY : x ∈ Y := hY ▸ hx
    have e : y = f x - (f x - y) := by abel
    rw [e]
    exact X.sub_mem hxY.2 (hPX hxy)

/-- Non-annihilation by an element of the group algebra passes along an isomorphism. -/
theorem gact_sqIso {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} {N P : Submodule F V}
    {N' P' : Submodule F V'} (hN : Inv A N) (h : SQIso A N P B N' P') (c : G →₀ F)
    (hc : ∃ x ∈ N, gact A c x ∉ P) : ∃ y ∈ N', gact B c y ∉ P' := by
  obtain ⟨f, hfN, hfP, -, hfe⟩ := h
  obtain ⟨x, hx, hcx⟩ := hc
  refine ⟨f x, hfN x hx, fun hy => hcx ?_⟩
  refine (hfP _ (gact_mem hN c hx)).1 ?_
  have e : f (gact A c x) = (c.sum fun g a => a • (f (A g x) - B g (f x))) + gact B c (f x) := by
    rw [map_gact, gact, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [smul_sub, sub_add_cancel]
  rw [e]
  exact P'.add_mem (Submodule.finsuppSum_mem _ _ _ _ fun g _ => P'.smul_mem _ (hfe g x hx)) hy

/-- An equivariant linear equivalence induces isomorphisms of subquotients. -/
theorem sqIso_of_equiv {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (Φ : V ≃ₗ[F] V')
    (hΦ : ∀ g x, Φ (A g x) = B g (Φ x)) (N P : Submodule F V) :
    SQIso A N P B (N.map Φ.toLinearMap) (P.map Φ.toLinearMap) := by
  refine ⟨Φ.toLinearMap, fun x hx => ⟨x, hx, rfl⟩, fun x _ => ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩,
    fun y hy => ?_, fun g x _ => ?_⟩
  · rintro ⟨x', hx', he⟩
    have : x' = x := Φ.injective he
    exact this ▸ hx'
  · obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by simp⟩
  · simp [hΦ]

/-- The image of an invariant subspace under an equivariant equivalence is invariant. -/
theorem inv_map_equiv {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (Φ : V ≃ₗ[F] V')
    (hΦ : ∀ g x, Φ (A g x) = B g (Φ x)) {X : Submodule F V} (hX : Inv A X) :
    Inv B (X.map Φ.toLinearMap) :=
  inv_map Φ.toLinearMap hΦ hX

/-- **A simple subquotient of a direct sum.** If `π₁ : V → V₁` and `π₂ : V → V₂` are
equivariant and jointly injective, a simple subquotient `N/P` of `V` is isomorphic to the simple
subquotient `π₁(N)/π₁(P)` of `V₁` (when `N ≰ P + ker π₁`), or to the simple subquotient
`π₂(N ∩ ker π₁)/π₂(P ∩ ker π₁)` of `V₂`. -/
theorem sq_split {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    {A : G → V →ₗ[F] V} {A₁ : G → V₁ →ₗ[F] V₁} {A₂ : G → V₂ →ₗ[F] V₂}
    (π₁ : V →ₗ[F] V₁) (π₂ : V →ₗ[F] V₂) (h₁ : ∀ g x, π₁ (A g x) = A₁ g (π₁ x))
    (h₂ : ∀ g x, π₂ (A g x) = A₂ g (π₂ x)) (hinj : ∀ x, π₁ x = 0 → π₂ x = 0 → x = 0)
    {N P : Submodule F V} (hs : SQ A N P) :
    (SQ A₁ (N.map π₁) (P.map π₁) ∧ SQIso A N P A₁ (N.map π₁) (P.map π₁)) ∨
    (SQ A₂ ((N ⊓ LinearMap.ker π₁).map π₂) ((P ⊓ LinearMap.ker π₁).map π₂) ∧
      SQIso A N P A₂ ((N ⊓ LinearMap.ker π₁).map π₂) ((P ⊓ LinearMap.ker π₁).map π₂)) := by
  set K := LinearMap.ker π₁ with hK
  have hKinv : Inv A K := inv_ker π₁ h₁
  by_cases hN : N ≤ P ⊔ K
  · right
    set N₁ := N ⊓ K
    set P₁ := P ⊓ K
    have hP₁N₁ : P₁ ≤ N₁ := inf_le_inf_right _ hs.le
    have hs₁ : SQ A N₁ P₁ := by
      refine ⟨hP₁N₁, hs.invN.inf hKinv, hs.invP.inf hKinv, fun X hPX hXN hX => ?_⟩
      rcases hs.simple (P ⊔ X) le_sup_left (sup_le hs.le (hXN.trans inf_le_left))
        (hs.invP.sup hX) with h | h
      · left
        exact le_antisymm (le_inf (h ▸ le_sup_right) (hXN.trans inf_le_right)) hPX
      · right
        refine le_antisymm hXN (fun x hx => ?_)
        have hxs : x ∈ P ⊔ X := h ▸ hx.1
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxs
        have hbK : b ∈ K := (hXN hb).2
        have haK : a ∈ K := by
          have := K.sub_mem hx.2 hbK
          simpa using this
        exact X.add_mem (hPX ⟨ha, haK⟩) hb
    -- the inclusion `N₁/P₁ → N/P`
    have hinc : SQIso A N₁ P₁ A N P := by
      refine ⟨LinearMap.id, fun x hx => hx.1, fun x hx => ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩,
        fun y hy => ?_, fun g x _ => by simp⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hN hy)
      have hbN : b ∈ N := by
        have := N.sub_mem hy (hs.le ha)
        simpa using this
      exact ⟨b, ⟨hbN, hb⟩, by simpa using P.neg_mem ha⟩
    have hinv := sqIso_symm hs₁ hs hinc
    -- `π₂` is injective on `ker π₁`
    have hπ₂ : SQIso A N₁ P₁ A₂ (N₁.map π₂) (P₁.map π₂) := by
      refine ⟨π₂, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨?_, fun h => ⟨x, h, rfl⟩⟩,
        fun y hy => ?_, fun g x _ => by simp [h₂]⟩
      · rintro ⟨q, hq, he⟩
        have hxq : x - q = 0 := hinj _ (by
          rw [map_sub, sub_eq_zero]
          exact (LinearMap.mem_ker.1 hx.2).trans (LinearMap.mem_ker.1 hq.2).symm)
          (by rw [map_sub, he, sub_self])
        rw [sub_eq_zero] at hxq
        exact hxq ▸ hq
      · obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hx, by simp⟩
    have hiso := sqIso_trans hP₁N₁ hinv hπ₂
    exact ⟨hs.of_sqIso hiso (Submodule.map_mono hP₁N₁) (inv_map π₂ h₂ hs₁.invN)
      (inv_map π₂ h₂ hs₁.invP), hiso⟩
  · left
    have hiso : SQIso A N P A₁ (N.map π₁) (P.map π₁) := by
      refine ⟨π₁, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨?_, fun h => ⟨x, h, rfl⟩⟩,
        fun y hy => ?_, fun g x _ => by simp [h₁]⟩
      · rintro ⟨q, hq, he⟩
        have hxK : x ∈ P ⊔ K := by
          have : x - q ∈ K := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
          have e : x = q + (x - q) := by abel
          rw [e]; exact Submodule.add_mem_sup hq this
        rcases hs.simple (N ⊓ (P ⊔ K)) (le_inf hs.le le_sup_left) inf_le_left
          (hs.invN.inf (hs.invP.sup hKinv)) with h | h
        · exact h ▸ (⟨hx, hxK⟩ : x ∈ N ⊓ (P ⊔ K))
        · exact absurd (h ▸ inf_le_right) hN
      · obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hx, by simp⟩
    exact ⟨hs.of_sqIso hiso (Submodule.map_mono hs.le) (inv_map π₁ h₁ hs.invN)
      (inv_map π₁ h₁ hs.invP), hiso⟩

end Generic

end GroupIso.W7Cubic
