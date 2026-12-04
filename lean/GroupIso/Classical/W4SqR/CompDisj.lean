import GroupIso.Classical.CentralChar
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# A calculus of composition-disjointness

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.sp_square_commutant_le_of_cited`,
`GroupIso.Classical.su_square_contains_sl` and `GroupIso.Classical.leviGrade_compDisjoint`
(`family:sp-square`, `family:su-square`, `family:orthogonal-density`: the Levi components of a tensor square have disjoint
simple types). For representations `ρ`, `ρ'` and subspaces `U`, `U'`, `CompDisjoint ρ U ρ' U'`
says that no simple subquotient of `U` is isomorphic to a simple subquotient of `U'`
(`family:joint-enveloping-algebras`).

* `subquotIso_trans`, `subquotIso_symm`: isomorphisms of simple subquotients compose and invert.
* `compDisjoint_symm`, `compDisjoint_mono_left`, `compDisjoint_mono_right`.
* `compDisjoint_map_left`: transport along an injective equivariant map.
* `compDisjoint_of_comp`: composition-disjointness for a subgroup (through a homomorphism `ψ`)
  implies it for the group ("composition factors of a Levi module restrict to sums of composition
  factors for a subgroup"; finite-dimensional spaces).
* `compDisjoint_split_left`: splitting along an equivariant endomorphism (a direct sum of two
  invariant pieces).
* `compDisjoint_sum_idem`: ranges of sums of orthogonal equivariant idempotents.
* `compDisjoint_trivial_right`: a trivial module is composition-disjoint from `U` when the trivial
  line of some module is.
* `exists_coprime_aeval`: an endomorphism without nonzero fixed vectors on an invariant subspace is
  killed there by a polynomial coprime to `X - 1` (for `compDisjoint_of_coprime_aeval`).

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Polynomial

section Calc

variable {k G W W' W'' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W'] [AddCommGroup W''] [Module k W'']

/-- Isomorphisms of subquotients compose. -/
theorem subquotIso_trans {ρ : Representation k G W} {ρ' : Representation k G W'}
    {ρ'' : Representation k G W''} {N P : Submodule k W} {N' P' : Submodule k W'}
    {N'' P'' : Submodule k W''} (hP' : P' ≤ N')
    (h1 : SubquotIso ρ N P ρ' N' P') (h2 : SubquotIso ρ' N' P' ρ'' N'' P'') :
    SubquotIso ρ N P ρ'' N'' P'' := by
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
    have hmem : f (ρ g x) - ρ' g (f x) ∈ N' := hP' h3
    have e : f' (f (ρ g x)) - ρ'' g (f' (f x)) =
        f' (f (ρ g x) - ρ' g (f x)) + (f' (ρ' g (f x)) - ρ'' g (f' (f x))) := by
      rw [map_sub]; abel
    rw [e]; exact P''.add_mem ((hf'P _ hmem).2 h3) (hf'e g _ (hfN x hx))

/-- Isomorphisms of simple subquotients can be inverted (over a field). -/
theorem subquotIso_symm {ρ : Representation k G W} {ρ' : Representation k G W'}
    {N P : Submodule k W} {N' P' : Submodule k W'} (hs : IsSimpleSubquot ρ N P)
    (hs' : IsSimpleSubquot ρ' N' P') (h : SubquotIso ρ N P ρ' N' P') :
    SubquotIso ρ' N' P' ρ N P := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h
  set P'' : Submodule k N' := P'.comap N'.subtype with hP''
  set f0 : N →ₗ[k] N' := (f.domRestrict N).codRestrict N' (fun x => hfN x x.2) with hf0
  set q : N →ₗ[k] N' ⧸ P'' := P''.mkQ ∘ₗ f0 with hq
  have hqx : ∀ x : N, ∀ y : N', q x = P''.mkQ y ↔ f x - y ∈ P' := by
    intro x y
    rw [hq, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    rfl
  have hq0 : ∀ x : N, q x = 0 ↔ (x : W) ∈ P := by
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
  have hgy : ∀ y : N', g y = (s (P''.mkQ y) : W) := fun y => LinearMap.congr_fun hg y
  have hPN : P ≤ N := hs.le.le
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
  · have hy' : ρ' h y ∈ N' := hs'.invN h y hy
    rw [hgy ⟨_, hy'⟩, hgy ⟨y, hy⟩]
    set x : N := s (P''.mkQ ⟨y, hy⟩) with hx
    have hρx : ρ h x ∈ N := hs.invN h x x.2
    have hxy : f x - y ∈ P' := (hqx x ⟨y, hy⟩).1 (hqs _)
    have key : q (s (P''.mkQ ⟨_, hy'⟩) - ⟨ρ h x, hρx⟩) = 0 := by
      rw [map_sub, hqs, sub_eq_zero, eq_comm, hqx]
      have e : f (ρ h x) - ρ' h y = (f (ρ h x) - ρ' h (f x)) + ρ' h (f x - y) := by
        rw [map_sub]; abel
      simp only
      rw [e]
      exact P'.add_mem (hfe h x x.2) (hs'.invP h _ hxy)
    rw [hq0] at key
    simpa using key

/-- Composition-disjointness is symmetric. -/
theorem compDisjoint_symm {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U : Submodule k W} {U' : Submodule k W'} (h : CompDisjoint ρ U ρ' U') :
    CompDisjoint ρ' U' ρ U :=
  fun N' P' N P hN' hN hs' hs hiso => h N P N' P' hN hN' hs hs' (subquotIso_symm hs' hs hiso)

theorem compDisjoint_mono_left {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U₁ U : Submodule k W} {U' : Submodule k W'} (hle : U₁ ≤ U) (h : CompDisjoint ρ U ρ' U') :
    CompDisjoint ρ U₁ ρ' U' :=
  fun N P N' P' hN hN' => h N P N' P' (hN.trans hle) hN'

theorem compDisjoint_mono_right {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U : Submodule k W} {U₁ U' : Submodule k W'} (hle : U₁ ≤ U') (h : CompDisjoint ρ U ρ' U') :
    CompDisjoint ρ U ρ' U₁ :=
  fun N P N' P' hN hN' => h N P N' P' hN (hN'.trans hle)

theorem compDisjoint_bot_left {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U' : Submodule k W'} : CompDisjoint ρ ⊥ ρ' U' := by
  intro N P N' P' hN _ hs
  exact absurd (hs.le.trans_le hN) (not_lt_bot)

/-- **Restriction**: if `N ∩ S ⊄ P` for an invariant `S`, then `(N ∩ S)/(P ∩ S)` is a simple
subquotient isomorphic to `N/P` (by the identity). -/
theorem simpleSubquot_inf {ρ : Representation k G W} {N P S : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) (hNS : ¬ N ⊓ S ≤ P) :
    IsSimpleSubquot ρ (N ⊓ S) (P ⊓ S) ∧ SubquotIso ρ (N ⊓ S) (P ⊓ S) ρ N P := by
  have hPN : P ≤ N := hs.le.le
  have hinvNS : ∀ g, ∀ x ∈ N ⊓ S, ρ g x ∈ N ⊓ S :=
    fun g x hx => ⟨hs.invN g x hx.1, hS g x hx.2⟩
  have hsup : N ⊓ S ⊔ P = N := by
    rcases hs.simple (N ⊓ S ⊔ P) le_sup_right (sup_le inf_le_left hPN) (fun g x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hinvNS g a ha) (hs.invP g b hb)) with h | h
    · exact absurd (le_sup_left.trans h.le) hNS
    · exact h
  refine ⟨⟨lt_of_le_of_ne (inf_le_inf_right S hPN) (fun h => hNS (by
      rw [← h]; exact inf_le_left)), hinvNS, fun g x hx => ⟨hs.invP g x hx.1, hS g x hx.2⟩,
      fun X hX1 hX2 hXinv => ?_⟩, ⟨LinearMap.id, fun x hx => hx.1,
      fun x hx => ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩, fun y hy => ?_, fun g x _ => by simp⟩⟩
  · have hXS : X ≤ S := hX2.trans inf_le_right
    rcases hs.simple (X ⊔ P) le_sup_right (sup_le (hX2.trans inf_le_left) hPN) (fun g x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hXinv g a ha) (hs.invP g b hb)) with h | h
    · left
      refine le_antisymm (fun x hx => ⟨?_, hXS hx⟩) hX1
      rw [← h]; exact Submodule.mem_sup_left hx
    · right
      refine le_antisymm hX2 (fun x hx => ?_)
      have : x ∈ X ⊔ P := by rw [h]; exact hx.1
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 this
      have hbS : b ∈ S := by
        have : b = (a + b) - a := by abel
        rw [this]; exact S.sub_mem hx.2 (hXS ha)
      exact X.add_mem ha (hX1 ⟨hb, hbS⟩)
  · rw [← hsup] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨a, ha, ?_⟩
    simp only [LinearMap.id_apply, sub_add_cancel_left, neg_mem_iff]
    exact hb

/-- **Image**: an equivariant endomorphism `e` whose kernel meets `N` inside `P` maps the simple
subquotient `N/P` isomorphically onto the simple subquotient `e(N)/e(P)`. -/
theorem simpleSubquot_map {ρ : Representation k G W} {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) (e : Module.End k W) (he : ∀ g x, e (ρ g x) = ρ g (e x))
    (hker : ∀ x ∈ N, e x = 0 → x ∈ P) :
    IsSimpleSubquot ρ (N.map e) (P.map e) ∧ SubquotIso ρ N P ρ (N.map e) (P.map e) := by
  have hPN : P ≤ N := hs.le.le
  have hinj : ∀ x ∈ N, e x ∈ P.map e → x ∈ P := by
    intro x hx hex
    obtain ⟨p, hp, hpx⟩ := hex
    have : x - p ∈ P := hker _ (N.sub_mem hx (hPN hp)) (by rw [map_sub, hpx, sub_self])
    have e2 : x = (x - p) + p := by abel
    rw [e2]; exact P.add_mem this hp
  have hinvMap : ∀ (X : Submodule k W), (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      ∀ g, ∀ y ∈ X.map e, ρ g y ∈ X.map e := by
    rintro X hX g _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hX g x hx, he g x⟩
  obtain ⟨x₀, hx₀N, hx₀P⟩ := IsConcreteLE.exists_of_lt hs.le
  refine ⟨⟨lt_of_le_of_ne (Submodule.map_mono hPN) (fun h => hx₀P (hinj x₀ hx₀N (by
      rw [h]; exact ⟨x₀, hx₀N, rfl⟩))), hinvMap N hs.invN, hinvMap P hs.invP,
      fun X hX1 hX2 hXinv => ?_⟩,
    ⟨e, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨hinj x hx, fun h => ⟨x, h, rfl⟩⟩,
      fun y hy => ?_, fun g x _ => by simp [he]⟩⟩
  · set Y : Submodule k W := X.comap e ⊓ N
    rcases hs.simple Y (fun x hx => ⟨hX1 ⟨x, hx, rfl⟩, hPN hx⟩) inf_le_right
      (fun g x hx => ⟨by show e (ρ g x) ∈ X; rw [he]; exact hXinv g _ hx.1,
        hs.invN g x hx.2⟩) with h | h
    · left
      refine le_antisymm (fun y hy => ?_) hX1
      obtain ⟨x, hx, rfl⟩ := hX2 hy
      have : x ∈ Y := ⟨hy, hx⟩
      rw [h] at this
      exact ⟨x, this, rfl⟩
    · right
      refine le_antisymm hX2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have : x ∈ Y := by rw [h]; exact hx
      exact this.1
  · obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by simp⟩

/-- **Transport along an injective equivariant map.** -/
theorem compDisjoint_map_left {W₁ : Type*} [AddCommGroup W₁] [Module k W₁]
    {ρ₁ : Representation k G W₁} {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U₁ : Submodule k W₁} {U' : Submodule k W'} (ι : W₁ →ₗ[k] W)
    (hι : Function.Injective ι) (he : ∀ g x, ι (ρ₁ g x) = ρ g (ι x))
    (h : CompDisjoint ρ₁ U₁ ρ' U') : CompDisjoint ρ (U₁.map ι) ρ' U' := by
  intro N P N' P' hN hN' hs hs' hiso
  have hPN : P ≤ N := hs.le.le
  set N₁ := N.comap ι
  set P₁ := P.comap ι
  have hN₁ : N₁ ≤ U₁ := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := hN hx
    rw [← hι hux]; exact hu
  have hinvC : ∀ (X : Submodule k W), (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      ∀ g, ∀ x ∈ X.comap ι, ρ₁ g x ∈ X.comap ι := by
    intro X hX g x hx
    show ι (ρ₁ g x) ∈ X
    rw [he]; exact hX g _ hx
  obtain ⟨y₀, hy₀N, hy₀P⟩ := IsConcreteLE.exists_of_lt hs.le
  obtain ⟨x₀, -, hx₀⟩ := hN hy₀N
  have hs₁ : IsSimpleSubquot ρ₁ N₁ P₁ := by
    refine ⟨lt_of_le_of_ne (Submodule.comap_mono hPN) (fun h => hy₀P ?_), hinvC N hs.invN,
      hinvC P hs.invP, fun X hX1 hX2 hXinv => ?_⟩
    · have : x₀ ∈ N₁ := by show ι x₀ ∈ N; rw [hx₀]; exact hy₀N
      rw [← h] at this
      rw [← hx₀]; exact this
    · rcases hs.simple (X.map ι ⊔ P) le_sup_right
        (sup_le (Submodule.map_le_iff_le_comap.2 hX2) hPN) (fun g x hx => by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
          obtain ⟨a', ha', rfl⟩ := ha
          rw [map_add, ← he]
          exact Submodule.add_mem_sup ⟨_, hXinv g a' ha', rfl⟩ (hs.invP g b hb)) with h | h
      · left
        refine le_antisymm (fun x hx => ?_) hX1
        show ι x ∈ P
        rw [← h]; exact Submodule.mem_sup_left ⟨x, hx, rfl⟩
      · right
        refine le_antisymm hX2 (fun x hx => ?_)
        have : ι x ∈ X.map ι ⊔ P := by rw [h]; exact hx
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 this
        obtain ⟨a', ha', rfl⟩ := ha
        have hb' : x - a' ∈ P₁ := by
          show ι (x - a') ∈ P
          rw [map_sub, ← hab, add_sub_cancel_left]; exact hb
        have e2 : x = a' + (x - a') := by abel
        rw [e2]; exact X.add_mem ha' (hX1 hb')
  have hiso₁ : SubquotIso ρ₁ N₁ P₁ ρ N P := by
    refine ⟨ι, fun x hx => hx, fun x _ => Iff.rfl, fun y hy => ?_, fun g x _ => by simp [he]⟩
    obtain ⟨x, -, rfl⟩ := hN hy
    exact ⟨x, hy, by simp⟩
  exact h N₁ P₁ N' P' hN₁ hN' hs₁ hs' (subquotIso_trans hPN hiso₁ hiso)

theorem compDisjoint_map_right {W₁ : Type*} [AddCommGroup W₁] [Module k W₁]
    {ρ₁ : Representation k G W₁} {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U₁ : Submodule k W₁} {U' : Submodule k W'} (ι : W₁ →ₗ[k] W)
    (hι : Function.Injective ι) (he : ∀ g x, ι (ρ₁ g x) = ρ g (ι x))
    (h : CompDisjoint ρ' U' ρ₁ U₁) : CompDisjoint ρ' U' ρ (U₁.map ι) :=
  compDisjoint_symm (compDisjoint_map_left ι hι he (compDisjoint_symm h))

/-- **Splitting along an equivariant endomorphism.** If `e` maps `U` into `U₁` and every element
of `U` killed by `e` lies in `U₂`, then composition-disjointness of `U₁` and of `U₂` from `U'`
gives that of `U`. -/
theorem compDisjoint_split_left {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U U₁ U₂ : Submodule k W} {U' : Submodule k W'} (e : Module.End k W)
    (he : ∀ g x, e (ρ g x) = ρ g (e x)) (h1 : ∀ x ∈ U, e x ∈ U₁)
    (h2 : ∀ x ∈ U, e x = 0 → x ∈ U₂) (d1 : CompDisjoint ρ U₁ ρ' U')
    (d2 : CompDisjoint ρ U₂ ρ' U') : CompDisjoint ρ U ρ' U' := by
  intro N P N' P' hN hN' hs hs' hiso
  have hPN : P ≤ N := hs.le.le
  by_cases hk : ∀ x ∈ N, e x = 0 → x ∈ P
  · obtain ⟨hs₁, hiso₁⟩ := simpleSubquot_map hs e he hk
    refine d1 _ _ N' P' ?_ hN' hs₁ hs' (subquotIso_trans hPN (subquotIso_symm hs hs₁ hiso₁) hiso)
    rintro _ ⟨x, hx, rfl⟩
    exact h1 x (hN hx)
  · have hS : ∀ g, ∀ x ∈ LinearMap.ker e, ρ g x ∈ LinearMap.ker e := by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [he, hx, map_zero]
    have hNS : ¬ N ⊓ LinearMap.ker e ≤ P := by
      intro hle
      exact hk fun x hx h0 => hle ⟨hx, h0⟩
    obtain ⟨hs₂, hiso₂⟩ := simpleSubquot_inf hs hS hNS
    exact d2 (N ⊓ LinearMap.ker e) (P ⊓ LinearMap.ker e) N' P'
      (fun x hx => h2 x (hN (Submodule.mem_inf.1 hx).1) (Submodule.mem_inf.1 hx).2) hN' hs₂ hs'
      (subquotIso_trans hPN hiso₂ hiso)

theorem compDisjoint_split_right {ρ : Representation k G W} {ρ' : Representation k G W'}
    {U : Submodule k W} {U' U₁ U₂ : Submodule k W'} (e : Module.End k W')
    (he : ∀ g x, e (ρ' g x) = ρ' g (e x)) (h1 : ∀ x ∈ U', e x ∈ U₁)
    (h2 : ∀ x ∈ U', e x = 0 → x ∈ U₂) (d1 : CompDisjoint ρ U ρ' U₁)
    (d2 : CompDisjoint ρ U ρ' U₂) : CompDisjoint ρ U ρ' U' :=
  compDisjoint_symm (compDisjoint_split_left e he h1 h2 (compDisjoint_symm d1)
    (compDisjoint_symm d2))

/-- Ranges of sums of orthogonal equivariant idempotents, on the left. -/
theorem compDisjoint_sum_idem_left {ι : Type*} [DecidableEq ι] {ρ : Representation k G W}
    {ρ' : Representation k G W'} {U' : Submodule k W'} (e : ι → Module.End k W)
    (horth : ∀ i j, e i * e j = if i = j then e i else 0)
    (he : ∀ i g x, e i (ρ g x) = ρ g (e i x)) (S : Finset ι)
    (h : ∀ i ∈ S, CompDisjoint ρ (LinearMap.range (e i)) ρ' U') :
    CompDisjoint ρ (LinearMap.range (∑ i ∈ S, e i)) ρ' U' := by
  induction S using Finset.induction_on with
  | empty => simpa using (compDisjoint_bot_left : CompDisjoint ρ ⊥ ρ' U')
  | insert a S haS ih =>
    have hS : ∀ y, e a ((∑ i ∈ S, e i) y) = 0 := by
      intro y
      rw [LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hai : a ≠ i := by rintro rfl; exact haS hi
      have := horth a i
      rw [ite_eq_right_iff.2 (fun h => absurd h hai)] at this
      exact LinearMap.congr_fun this y
    refine compDisjoint_split_left (U₁ := LinearMap.range (e a))
      (U₂ := LinearMap.range (∑ i ∈ S, e i)) (e a) (he a) (fun x _ => ⟨x, rfl⟩)
      (fun x hx h0 => ?_)
      (h a (Finset.mem_insert_self a S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨y, rfl⟩ := hx
    rw [Finset.sum_insert haS, LinearMap.add_apply] at h0 ⊢
    have hea : e a (e a y) = e a y := by
      have := horth a a; simp only [↓reduceIte] at this; exact LinearMap.congr_fun this y
    rw [map_add, hea, hS, add_zero] at h0
    rw [h0, zero_add]
    exact ⟨y, rfl⟩

/-- Ranges of sums of orthogonal equivariant idempotents, on both sides. -/
theorem compDisjoint_sum_idem {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {ρ : Representation k G W} {ρ' : Representation k G W'} (e : ι → Module.End k W)
    (e' : ι' → Module.End k W')
    (horth : ∀ i j, e i * e j = if i = j then e i else 0)
    (horth' : ∀ i j, e' i * e' j = if i = j then e' i else 0)
    (he : ∀ i g x, e i (ρ g x) = ρ g (e i x)) (he' : ∀ i g x, e' i (ρ' g x) = ρ' g (e' i x))
    (S : Finset ι) (S' : Finset ι')
    (h : ∀ i ∈ S, ∀ j ∈ S', CompDisjoint ρ (LinearMap.range (e i)) ρ' (LinearMap.range (e' j))) :
    CompDisjoint ρ (LinearMap.range (∑ i ∈ S, e i)) ρ' (LinearMap.range (∑ j ∈ S', e' j)) :=
  compDisjoint_sum_idem_left e horth he S fun i hi => compDisjoint_symm
    (compDisjoint_sum_idem_left e' horth' he' S' fun j hj => compDisjoint_symm (h i hi j hj))

/-- A maximal invariant subspace below `N`: in finite dimension, every pair `P < N` of invariant
subspaces contains a simple subquotient `N/P₁` with `P ≤ P₁`. -/
theorem exists_simpleSubquot_top [FiniteDimensional k W] {ρ : Representation k G W}
    {N P : Submodule k W} (hlt : P < N) (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N)
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) :
    ∃ P₁ : Submodule k W, P ≤ P₁ ∧ IsSimpleSubquot ρ N P₁ := by
  set S : Set (Submodule k W) := {X | P ≤ X ∧ X < N ∧ ∀ g, ∀ x ∈ X, ρ g x ∈ X}
  obtain ⟨P₁, ⟨hP₁, hP₁N, hP₁inv⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule k W)).has_min S ⟨P, le_rfl, hlt, hP⟩
  refine ⟨P₁, hP₁, ⟨hP₁N, hN, hP₁inv, fun X hX1 hX2 hXinv => ?_⟩⟩
  by_cases hXN : X = N
  · exact Or.inr hXN
  · left
    by_contra hne
    exact hmax X ⟨hP₁.trans hX1, lt_of_le_of_ne hX2 hXN, hXinv⟩ (lt_of_le_of_ne hX1 (Ne.symm hne))

/-- **Restriction to a subgroup.** Composition-disjointness for the group acting through
`ψ : H → G` implies composition-disjointness for `G` (finite-dimensional `W`). -/
theorem compDisjoint_of_comp [FiniteDimensional k W] {H : Type*} [Group H] (ψ : H →* G)
    {ρ : Representation k G W} {ρ' : Representation k G W'} {U : Submodule k W}
    {U' : Submodule k W'} (h : CompDisjoint (ρ.comp ψ) U (ρ'.comp ψ) U') :
    CompDisjoint ρ U ρ' U' := by
  intro N P N' P' hN hN' hs hs' ⟨f, hfN, hfP, hfs, hfe⟩
  have hPN : P ≤ N := hs.le.le
  obtain ⟨P₁, hPP₁, hs₁⟩ := exists_simpleSubquot_top (ρ := ρ.comp ψ) hs.le
    (fun g => hs.invN (ψ g)) (fun g => hs.invP (ψ g))
  have hP₁N : P₁ ≤ N := hs₁.le.le
  set P₁' : Submodule k W' := P₁.map f ⊔ P'
  have hP'N' : P' ≤ N' := hs'.le.le
  have hfP₁ : ∀ x ∈ N, f x ∈ P₁' ↔ x ∈ P₁ := by
    intro x hx
    refine ⟨fun h => ?_, fun h => Submodule.mem_sup_left ⟨x, h, rfl⟩⟩
    obtain ⟨a, ⟨p, hp, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 h
    have : x - p ∈ P := (hfP _ (N.sub_mem hx (hP₁N hp))).1 (by
      rw [map_sub, ← hab, add_sub_cancel_left]; exact hb)
    have e2 : x = (x - p) + p := by abel
    rw [e2]; exact P₁.add_mem (hPP₁ this) hp
  obtain ⟨x₀, hx₀N, hx₀P⟩ := IsConcreteLE.exists_of_lt hs₁.le
  have hs₁' : IsSimpleSubquot (ρ'.comp ψ) N' P₁' := by
    refine ⟨lt_of_le_of_ne (sup_le (Submodule.map_le_iff_le_comap.2 fun x hx => hfN x
        (hP₁N hx)) hP'N') (fun h => hx₀P ((hfP₁ x₀ hx₀N).1 (by rw [h]; exact hfN x₀ hx₀N))),
      fun g => hs'.invN (ψ g), fun g y hy => ?_, fun X hX1 hX2 hXinv => ?_⟩
    · obtain ⟨a, ⟨p, hp, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add]
      refine P₁'.add_mem ?_ (Submodule.mem_sup_right (hs'.invP (ψ g) b hb))
      have e : (ρ'.comp ψ) g (f p) = f (ρ (ψ g) p) - (f (ρ (ψ g) p) - ρ' (ψ g) (f p)) := by
        simp
      rw [e]
      exact P₁'.sub_mem (Submodule.mem_sup_left ⟨_, hs₁.invP g p hp, rfl⟩)
        (Submodule.mem_sup_right (hfe (ψ g) p (hP₁N hp)))
    · set Y : Submodule k W := X.comap f ⊓ N
      have hYinv : ∀ g, ∀ x ∈ Y, (ρ.comp ψ) g x ∈ Y := by
        intro g x hx
        refine ⟨?_, hs.invN (ψ g) x hx.2⟩
        show f (ρ (ψ g) x) ∈ X
        have e : f (ρ (ψ g) x) = ρ' (ψ g) (f x) + (f (ρ (ψ g) x) - ρ' (ψ g) (f x)) := by abel
        rw [e]
        exact X.add_mem (hXinv g _ hx.1) (hX1 (Submodule.mem_sup_right (hfe (ψ g) x hx.2)))
      rcases hs₁.simple Y (fun x hx => ⟨hX1 (Submodule.mem_sup_left ⟨x, hx, rfl⟩), hP₁N hx⟩)
        inf_le_right hYinv with h | h
      · left
        refine le_antisymm (fun y hy => ?_) hX1
        obtain ⟨x, hx, hx'⟩ := hfs y (hX2 hy)
        have hfx : f x ∈ X := by
          have e : f x = (f x - y) + y := by abel
          rw [e]; exact X.add_mem (hX1 (Submodule.mem_sup_right hx')) hy
        have : x ∈ Y := ⟨hfx, hx⟩
        rw [h] at this
        have e : y = f x - (f x - y) := by abel
        rw [e]
        exact P₁'.sub_mem (Submodule.mem_sup_left ⟨x, this, rfl⟩) (Submodule.mem_sup_right hx')
      · right
        refine le_antisymm hX2 (fun y hy => ?_)
        obtain ⟨x, hx, hx'⟩ := hfs y hy
        have : x ∈ Y := by rw [h]; exact hx
        have e : y = f x - (f x - y) := by abel
        rw [e]
        exact X.sub_mem this.1 (hX1 (Submodule.mem_sup_right hx'))
  refine h N P₁ N' P₁' hN hN' hs₁ hs₁' ⟨f, hfN, hfP₁, fun y hy => ?_, fun g x hx => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := hfs y hy
    exact ⟨x, hx, Submodule.mem_sup_right hx'⟩
  · exact Submodule.mem_sup_right (hfe (ψ g) x hx)

/-- **A trivial module against the trivial line.** If `x₀ ≠ 0` is fixed by `ρ₀` and `U` is
composition-disjoint from `ρ₀`, then `U` is composition-disjoint from every subspace on which
`ρ'` acts trivially. -/
theorem compDisjoint_trivial_right {W₀ : Type*} [AddCommGroup W₀] [Module k W₀]
    {ρ : Representation k G W} {ρ₀ : Representation k G W₀} {ρ' : Representation k G W'}
    {U : Submodule k W} {U₀ : Submodule k W₀} {U' : Submodule k W'} (x₀ : W₀) (hx₀ : x₀ ≠ 0)
    (hx₀U : x₀ ∈ U₀) (hfix : ∀ g, ρ₀ g x₀ = x₀) (htriv : ∀ g, ∀ y ∈ U', ρ' g y = y)
    (h : CompDisjoint ρ U ρ₀ U₀) : CompDisjoint ρ U ρ' U' := by
  intro N P N' P' hN hN' hs hs' hiso
  obtain ⟨y, hyN, hyP⟩ := IsConcreteLE.exists_of_lt hs'.le
  obtain ⟨φ, hφy, hφP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hyP inferInstance
  have hφP' : ∀ p ∈ P', φ p = 0 := by
    intro p hp
    have : φ p ∈ P'.map φ := ⟨p, hp, rfl⟩
    rw [hφP] at this
    exact (Submodule.mem_bot k).1 this
  set h₀ : W' →ₗ[k] W₀ := (LinearMap.toSpanSingleton k W₀ ((φ y)⁻¹ • x₀)).comp φ
  have hspan : P' ⊔ k ∙ y = N' := by
    rcases hs'.simple (P' ⊔ k ∙ y) le_sup_left
      (sup_le hs'.le.le ((Submodule.span_singleton_le_iff_mem _ _).2 hyN)) (fun g x hx => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        rw [map_add, htriv g b (hN' ((Submodule.span_singleton_le_iff_mem _ _).2 hyN hb))]
        exact Submodule.add_mem_sup (hs'.invP g a ha) hb) with h | h
    · exact absurd (by rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) hyP
    · exact h
  have hs₀ : IsSimpleSubquot ρ₀ (k ∙ x₀) ⊥ := by
    refine ⟨bot_lt_iff_ne_bot.2 (by simpa using hx₀), fun g x hx => ?_, fun g x hx => by
      rw [(Submodule.mem_bot k).1 hx, map_zero]; exact Submodule.zero_mem _,
      fun X _ hX2 _ => ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, hfix]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x₀)
    · by_cases hX : X = ⊥
      · exact Or.inl hX
      · right
        refine le_antisymm hX2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
        obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hX2 hz)
        have hc : c ≠ 0 := by rintro rfl; simp at hz0
        have := X.smul_mem c⁻¹ hz
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hiso₀ : SubquotIso ρ' N' P' ρ₀ (k ∙ x₀) ⊥ := by
    refine ⟨h₀, fun z _ => ?_, fun z hz => ?_, fun w hw => ?_, fun g z hz => ?_⟩
    · simp only [h₀, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x₀)
    · rw [Submodule.mem_bot]
      rw [← hspan] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      simp only [h₀, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_add, map_smul,
        hφP' a ha, smul_smul]
      rw [mul_inv_cancel₀ hφy, mul_one, zero_mul, zero_smul, zero_add]
      constructor
      · intro h0
        have hc : c = 0 := by
          by_contra hc
          exact hx₀ (by simpa [hc] using h0)
        rw [hc, zero_smul, add_zero]; exact ha
      · intro hmem
        by_contra hc0
        have hc : c ≠ 0 := by rintro rfl; simp at hc0
        apply hyP
        have : c • y ∈ P' := by
          have e : c • y = (a + c • y) - a := by abel
          rw [e]; exact P'.sub_mem hmem ha
        have := P'.smul_mem c⁻¹ this
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      refine ⟨c • y, N'.smul_mem c hyN, ?_⟩
      simp only [h₀, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, smul_smul]
      rw [mul_inv_cancel₀ hφy, mul_one, sub_self]
      exact Submodule.zero_mem _
    · rw [htriv g z (hN' hz)]
      simp only [h₀, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, hfix,
        sub_self]
      exact Submodule.zero_mem _
  exact h N P (k ∙ x₀) ⊥ hN ((Submodule.span_singleton_le_iff_mem _ _).2 hx₀U) hs hs₀
    (subquotIso_trans hs'.le.le hiso hiso₀)

end Calc

section Poly

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
/-- Polynomials in an endomorphism commute with restriction to an invariant subspace. -/
theorem aeval_restrict_apply (f : Module.End k V) {S : Submodule k V} (hS : ∀ v ∈ S, f v ∈ S)
    (p : k[X]) (v : V) (hv : v ∈ S) :
    aeval f p v = ((aeval (f.restrict hS) p) ⟨v, hv⟩ : S) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp v hv, hq v hv, Submodule.coe_add]
  | monomial n a ih =>
    have e1 : aeval f (C a * X ^ (n + 1)) = aeval f (C a * X ^ n) * f := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have e2 : aeval (f.restrict hS) (C a * X ^ (n + 1)) =
        aeval (f.restrict hS) (C a * X ^ n) * f.restrict hS := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, e2, mul_apply_eq_comp, mul_apply_eq_comp, ih (f v) (hS v hv)]
    rfl

/-- An endomorphism with no nonzero fixed vector in an invariant subspace `S` is killed on `S`
by a polynomial coprime to `X - 1`. -/
theorem exists_coprime_aeval (f : Module.End k V) {S : Submodule k V} (hS : ∀ v ∈ S, f v ∈ S)
    (hfix : ∀ v ∈ S, f v = v → v = 0) :
    ∃ P : k[X], IsCoprime P (X - C 1) ∧ ∀ v ∈ S, aeval f P v = 0 := by
  set f' := f.restrict hS
  refine ⟨minpoly k f', ?_, fun v hv => ?_⟩
  · have hroot : ¬ (minpoly k f').IsRoot 1 := by
      rw [← Module.End.hasEigenvalue_iff_isRoot]
      intro hev
      obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
      apply hw.2
      have h1 : f' w = (1 : k) • w := hw.apply_eq_smul
      rw [one_smul] at h1
      have : (w : V) = 0 := hfix w w.2 (congrArg Subtype.val h1)
      exact Subtype.ext this
    have := (Polynomial.irreducible_X_sub_C (1 : k)).coprime_iff_not_dvd.2
      (fun h => hroot (Polynomial.dvd_iff_isRoot.1 h))
    exact this.symm
  · rw [aeval_restrict_apply f hS _ v hv, minpoly.aeval]
    rfl

end Poly

end GroupIso.W4SqR
