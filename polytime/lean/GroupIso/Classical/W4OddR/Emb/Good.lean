import GroupIso.Classical.W4OddR.Emb.Linear

/-!
# Linked subquotients and the splitting of a module into a linked part and a semisimple part

Helpers for `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`. Fix a family of target subquotients `N_e/P_e` of one
representation `ρ'` (in the application: the chain injectives `M_i/K_i I` and `(⊕_i M_i)/P_*`
of `family:chain-injectives`).

* `Linked ρ ρ' N P Z₁ Z₂`: the subquotient `Z₁/Z₂` of `ρ` embeds in some `N_e/P_e`.
* `Good Q`: every nonzero subquotient of `Q` contains a nonzero linked subquotient. This holds for
  `⊥` (`good_bot`), for a simple linked `Y` (`good_of_simple`) and for sums (`good_sup`,
  `good_iSup`): a subquotient of `Q₁ + Q₂` either meets `Q₁` or is isomorphic to a subquotient
  of `Q₂` (the isomorphism theorems, through `EmbedsAdd.sup` and `EmbedsAdd.restrict`).
* `goursat`: if `W = X ⊕ S` with `X` good and `S` semisimple without simple linked submodules,
  then every invariant `N` is `(N ∩ X) ⊕ (N ∩ S)`, i.e. the projection to `S` maps `N` into `N`.
  Otherwise `π_S(N)/(N ∩ S)`, a semisimple module, would contain a simple `Y`, isomorphic to a
  subquotient of `X`; a linked subquotient of the latter transports to `Y`, so `Y` is linked.
  This is the separation of the semisimple blocks of the enveloping algebra (`family:odd-image`, `family:chain-injectives`) in module form.

All proved, without cited axioms.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {p : ℕ} [Fact p.Prime]

variable {D W W' ε : Type*} [Group D] [AddCommGroup W] [AddCommGroup W']

section Defs

variable (ρ : Representation ℤ D W) (ρ' : Representation ℤ D W') (NE PE : ε → AddSubgroup W')

/-- The subquotient `Z₁/Z₂` embeds in one of the targets `N_e/P_e`. -/
def Linked (Z₁ Z₂ : AddSubgroup W) : Prop :=
  ∃ e, EmbedsAdd ρ Z₁ Z₂ ρ' (NE e) (PE e)

/-- Every nonzero invariant subquotient of `Q` contains a nonzero linked invariant
subquotient. -/
def Good (Q : AddSubgroup W) : Prop :=
  ∀ Z₁ Z₂ : AddSubgroup W, IsInv ρ Z₁ → IsInv ρ Z₂ → Z₂ ≤ Z₁ → Z₁ ≤ Q → ¬ Z₁ ≤ Z₂ →
    ∃ W₁ W₂ : AddSubgroup W, IsInv ρ W₁ ∧ IsInv ρ W₂ ∧ Z₂ ≤ W₂ ∧ W₂ ≤ W₁ ∧ W₁ ≤ Z₁ ∧
      ¬ W₁ ≤ W₂ ∧ Linked ρ ρ' NE PE W₁ W₂

end Defs

variable {ρ : Representation ℤ D W} {ρ' : Representation ℤ D W'} {NE PE : ε → AddSubgroup W'}

theorem good_bot : Good ρ ρ' NE PE ⊥ := fun _ _ _ _ _ h1 hn => absurd (h1.trans bot_le) hn

/-- A simple linked invariant subgroup is good. -/
theorem good_of_simple {Y : AddSubgroup W} (hY : IsSimpleInv ρ Y)
    (hl : Linked ρ ρ' NE PE Y ⊥) : Good ρ ρ' NE PE Y := by
  intro Z₁ Z₂ hZ₁ hZ₂ h21 h1 hn
  rcases hY.2 Z₁ h1 hZ₁ with h | h
  · exact absurd (h ▸ bot_le) hn
  rcases hY.2 Z₂ (h21.trans h1) hZ₂ with h' | h'
  · subst h h'
    exact ⟨Z₁, ⊥, hZ₁, hZ₂, le_rfl, bot_le, le_rfl, hn, hl⟩
  · exact absurd (h1.trans h'.ge) hn

theorem isInv_finset_sup {ι : Type*} {Q : ι → AddSubgroup W} (hQ : ∀ i, IsInv ρ (Q i))
    (s : Finset ι) : IsInv ρ (s.sup Q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isInv_bot ρ
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact P6bOddImg.isInv_sup ρ (hQ a) ih

section Sup

variable [Finite W] (hW : ∀ x : W, p • x = 0) (hW' : ∀ x : W', p • x = 0)
  (hPinv : ∀ e, IsInv ρ' (PE e)) (hPN : ∀ e, PE e ≤ NE e)
include hW hW' hPinv hPN

/-- **Sums of good subgroups are good.** -/
theorem good_sup {Q₁ Q₂ : AddSubgroup W} (hQ₁ : IsInv ρ Q₁) (hQ₂ : IsInv ρ Q₂)
    (g₁ : Good ρ ρ' NE PE Q₁) (g₂ : Good ρ ρ' NE PE Q₂) : Good ρ ρ' NE PE (Q₁ ⊔ Q₂) := by
  intro Z₁ Z₂ hZ₁ hZ₂ h21 h1 hn
  by_cases hc : Z₁ ⊓ Q₁ ≤ Z₂
  · -- `Z₁/Z₂` is isomorphic to `((Z₁ + Q₁) ∩ Q₂)/((Z₂ + Q₁) ∩ Q₂)`
    have hZ₁' : IsInv ρ ((Z₁ ⊔ Q₁) ⊓ Q₂) :=
      P6bOddImg.isInv_inf ρ (P6bOddImg.isInv_sup ρ hZ₁ hQ₁) hQ₂
    have hZ₂' : IsInv ρ ((Z₂ ⊔ Q₁) ⊓ Q₂) :=
      P6bOddImg.isInv_inf ρ (P6bOddImg.isInv_sup ρ hZ₂ hQ₁) hQ₂
    have hn' : ¬ (Z₁ ⊔ Q₁) ⊓ Q₂ ≤ (Z₂ ⊔ Q₁) ⊓ Q₂ := by
      intro hle
      obtain ⟨z, hz1, hz2⟩ := IsConcreteLE.not_le_iff_exists.1 hn
      obtain ⟨q₁, hq₁, q₂, hq₂, hzq⟩ := AddSubgroup.mem_sup.1 (h1 hz1)
      have hq₂' : q₂ ∈ (Z₁ ⊔ Q₁) ⊓ Q₂ := by
        refine AddSubgroup.mem_inf.2 ⟨?_, hq₂⟩
        have : q₂ = z - q₁ := by rw [← hzq]; abel
        rw [this]
        exact sub_mem (AddSubgroup.mem_sup_left hz1) (AddSubgroup.mem_sup_right hq₁)
      obtain ⟨z₂, hz₂, q₁', hq₁', hq⟩ := AddSubgroup.mem_sup.1 (AddSubgroup.mem_inf.1 (hle hq₂')).1
      have hmem : z - z₂ ∈ Z₁ ⊓ Q₁ := by
        refine AddSubgroup.mem_inf.2 ⟨sub_mem hz1 (h21 hz₂), ?_⟩
        have : z - z₂ = q₁ + q₁' := by rw [← hzq, ← hq]; abel
        rw [this]
        exact add_mem hq₁ hq₁'
      apply hz2
      have : z = (z - z₂) + z₂ := by abel
      rw [this]
      exact add_mem (hc hmem) hz₂
    obtain ⟨W₁, W₂, hW₁, hW₂, h2W, hWW, hW1, hnW, e, hE⟩ := g₂ _ _ hZ₁' hZ₂'
      (inf_le_inf_right _ (sup_le_sup_right h21 _)) inf_le_right hn'
    have hcap : W₁ ⊓ Q₁ ≤ W₂ := by
      rintro x ⟨hx1, hxQ⟩
      exact h2W ⟨AddSubgroup.mem_sup_right hxQ, (hW1 hx1).2⟩
    have hE' := EmbedsAdd.restrict (EmbedsAdd.sup hW hW' (hPinv e) (hPN e) hW₁ hQ₁ hE hWW hcap)
      (B₁ := Z₁ ⊓ (W₁ ⊔ Q₁)) (B₂ := Z₁ ⊓ (W₂ ⊔ Q₁)) inf_le_right inf_le_right
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    refine ⟨Z₁ ⊓ (W₁ ⊔ Q₁), Z₁ ⊓ (W₂ ⊔ Q₁),
      P6bOddImg.isInv_inf ρ hZ₁ (P6bOddImg.isInv_sup ρ hW₁ hQ₁),
      P6bOddImg.isInv_inf ρ hZ₁ (P6bOddImg.isInv_sup ρ hW₂ hQ₁), fun z₂ hz₂ => ?_,
      inf_le_inf_left _ (sup_le_sup_right hWW _), inf_le_left, ?_, e, hE'⟩
    · refine AddSubgroup.mem_inf.2 ⟨h21 hz₂, ?_⟩
      obtain ⟨q₁, hq₁, q₂, hq₂, hzq⟩ := AddSubgroup.mem_sup.1 (h1 (h21 hz₂))
      have hq₂' : q₂ ∈ (Z₂ ⊔ Q₁) ⊓ Q₂ := by
        refine AddSubgroup.mem_inf.2 ⟨?_, hq₂⟩
        have : q₂ = z₂ - q₁ := by rw [← hzq]; abel
        rw [this]
        exact sub_mem (AddSubgroup.mem_sup_left hz₂) (AddSubgroup.mem_sup_right hq₁)
      rw [← hzq, add_comm]
      exact AddSubgroup.add_mem_sup (h2W hq₂') hq₁
    · intro hle
      obtain ⟨w, hw1, hw2⟩ := IsConcreteLE.not_le_iff_exists.1 hnW
      obtain ⟨z, hz, q₁, hq₁, hzq⟩ := AddSubgroup.mem_sup.1 (AddSubgroup.mem_inf.1 (hW1 hw1)).1
      have hzW : z ∈ Z₁ ⊓ (W₁ ⊔ Q₁) := by
        refine AddSubgroup.mem_inf.2 ⟨hz, ?_⟩
        have : z = w - q₁ := by rw [← hzq]; abel
        rw [this]
        exact sub_mem (AddSubgroup.mem_sup_left hw1) (AddSubgroup.mem_sup_right hq₁)
      obtain ⟨a, ha, q₁', hq₁', haq⟩ := AddSubgroup.mem_sup.1 (AddSubgroup.mem_inf.1 (hle hzW)).2
      have hwa : w - a ∈ W₁ ⊓ Q₁ := by
        refine AddSubgroup.mem_inf.2 ⟨sub_mem hw1 (hWW ha), ?_⟩
        have : w - a = q₁' + q₁ := by rw [← hzq, ← haq]; abel
        rw [this]
        exact add_mem hq₁' hq₁
      apply hw2
      have : w = (w - a) + a := by abel
      rw [this]
      exact add_mem (hcap hwa) ha
  · -- `Z₁ ∩ Q₁` gives a nonzero subquotient inside `Q₁`
    have hn' : ¬ Z₁ ⊓ Q₁ ≤ Z₂ ⊓ Q₁ := fun hle => hc (hle.trans inf_le_left)
    obtain ⟨W₁, W₂, hW₁, hW₂, h2W, hWW, hW1, hnW, e, hE⟩ := g₁ _ _
      (P6bOddImg.isInv_inf ρ hZ₁ hQ₁) (P6bOddImg.isInv_inf ρ hZ₂ hQ₁)
      (inf_le_inf_right _ h21) inf_le_right hn'
    have hcap : W₁ ⊓ Z₂ ≤ W₂ := by
      rintro x ⟨hx1, hx2⟩
      exact h2W ⟨hx2, (hW1 hx1).2⟩
    refine ⟨W₁ ⊔ Z₂, W₂ ⊔ Z₂, P6bOddImg.isInv_sup ρ hW₁ hZ₂, P6bOddImg.isInv_sup ρ hW₂ hZ₂,
      le_sup_right, sup_le_sup_right hWW _, sup_le (hW1.trans inf_le_left) h21, ?_, e,
      EmbedsAdd.sup hW hW' (hPinv e) (hPN e) hW₁ hZ₂ hE hWW hcap⟩
    intro hle
    obtain ⟨w, hw1, hw2⟩ := IsConcreteLE.not_le_iff_exists.1 hnW
    obtain ⟨a, ha, z, hz, haz⟩ := AddSubgroup.mem_sup.1 (hle (AddSubgroup.mem_sup_left hw1))
    have hzQ : z ∈ W₁ ⊓ Z₂ := by
      refine AddSubgroup.mem_inf.2 ⟨?_, hz⟩
      have : z = w - a := by rw [← haz]; abel
      rw [this]
      exact sub_mem hw1 (hWW ha)
    apply hw2
    rw [← haz]
    exact add_mem ha (hcap hzQ)

theorem good_finset_sup {ι : Type*} {Q : ι → AddSubgroup W} (hQ : ∀ i, IsInv ρ (Q i))
    (hg : ∀ i, Good ρ ρ' NE PE (Q i)) (s : Finset ι) : Good ρ ρ' NE PE (s.sup Q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact good_bot
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact good_sup hW hW' hPinv hPN (hQ a) (isInv_finset_sup hQ s) (hg a) ih

/-- **Finite sums of good subgroups are good.** -/
theorem good_iSup {ι : Type*} [Fintype ι] {Q : ι → AddSubgroup W} (hQ : ∀ i, IsInv ρ (Q i))
    (hg : ∀ i, Good ρ ρ' NE PE (Q i)) : Good ρ ρ' NE PE (⨆ i, Q i) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact good_finset_sup hW hW' hPinv hPN hQ hg Finset.univ

end Sup

section Goursat

/-- The projection `π` onto `S` along `X` (for `W = X ⊕ S`) takes values in `S`, has kernel
part in `X`, and is equivariant. -/
theorem proj_props {X S : AddSubgroup W} (hX : IsInv ρ X) (hS : IsInv ρ S) (hXS' : X ⊔ S = ⊤)
    {π : W →+ W} (hπS : ∀ s ∈ S, π s = s) (hπX : ∀ x ∈ X, π x = 0) :
    (∀ b, π b ∈ S ∧ b - π b ∈ X) ∧ ∀ g b, π (ρ g b) = ρ g (π b) := by
  have hdec : ∀ b, ∃ x ∈ X, ∃ s ∈ S, b = x + s := fun b => by
    obtain ⟨x, hx, s, hs, h⟩ := AddSubgroup.mem_sup.1 (hXS' ▸ AddSubgroup.mem_top b :
      b ∈ X ⊔ S)
    exact ⟨x, hx, s, hs, h.symm⟩
  refine ⟨fun b => ?_, fun g b => ?_⟩
  · obtain ⟨x, hx, s, hs, rfl⟩ := hdec b
    rw [map_add, hπX x hx, hπS s hs, zero_add]
    exact ⟨hs, by rw [add_sub_cancel_right]; exact hx⟩
  · obtain ⟨x, hx, s, hs, rfl⟩ := hdec b
    simp only [map_add, hπX x hx, hπS s hs, hπX _ (hX g x hx), hπS _ (hS g s hs), zero_add]

variable [Finite W] (hW : ∀ x : W, p • x = 0)
include hW

/-- **Splitting of invariant subgroups** (`family:odd-image`, `family:chain-injectives`: the
semisimple factors separate). If `W = X ⊕ S` with `X` good and `S` semisimple containing no
simple linked submodule, the projection `π` onto `S` along `X` maps every invariant `N` into
`N`. -/
theorem goursat {X S : AddSubgroup W} (hX : IsInv ρ X) (hS : IsInv ρ S) (hXS' : X ⊔ S = ⊤)
    (hgood : Good ρ ρ' NE PE X) (hss : IsSemisimpleAdd ρ S)
    (hno : ∀ Y ≤ S, IsSimpleInv ρ Y → Linked ρ ρ' NE PE Y ⊥ → Y = ⊥)
    {π : W →+ W} (hπS : ∀ s ∈ S, π s = s) (hπX : ∀ x ∈ X, π x = 0)
    {N : AddSubgroup W} (hN : IsInv ρ N) : ∀ n ∈ N, π n ∈ N := by
  obtain ⟨hπ, hπeq⟩ := proj_props hX hS hXS' hπS hπX
  set σX : W →+ W := AddMonoidHom.id W - π with hσX
  have hσXa : ∀ b, σX b = b - π b := fun b => rfl
  have hσXeq : ∀ g b, σX (ρ g b) = ρ g (σX b) := fun g b => by
    rw [hσXa, hσXa, hπeq, map_sub]
  intro n hn
  by_contra hπn
  -- the image `π(N) ≤ S`, the part `N ∩ S`, and a complement `Xc` of `N ∩ S` in `S`
  have hπNinv : IsInv ρ (N.map π) := by
    rintro g _ ⟨m, hm, rfl⟩
    exact ⟨ρ g m, hN g m hm, hπeq g m⟩
  have hNSinv : IsInv ρ (N ⊓ S) := P6bOddImg.isInv_inf ρ hN hS
  obtain ⟨Xc, hXcinv, hXcS, hXcN, hXcsup⟩ := hss (N ⊓ S) inf_le_right hNSinv
  have hNSπ : N ⊓ S ≤ N.map π := fun s hs => ⟨s, hs.1, hπS s hs.2⟩
  set T := Xc ⊓ N.map π with hT
  have hTinv : IsInv ρ T := P6bOddImg.isInv_inf ρ hXcinv hπNinv
  have hT0 : T ≠ ⊥ := by
    intro hT0
    have hπn' : π n ∈ Xc ⊔ (N ⊓ S) := by rw [hXcsup]; exact (hπ n).1
    obtain ⟨c, hc, m, hm, hcm⟩ := AddSubgroup.mem_sup.1 hπn'
    have hcT : c ∈ T := by
      refine AddSubgroup.mem_inf.2 ⟨hc, ?_⟩
      have : c = π n - m := by rw [← hcm]; abel
      rw [this]
      exact sub_mem ⟨n, hn, rfl⟩ (hNSπ hm)
    rw [hT0, AddSubgroup.mem_bot] at hcT
    rw [hcT, zero_add] at hcm
    exact hπn (hcm ▸ hm.1)
  obtain ⟨Y, hYT, hY0, hYs⟩ := exists_simple_le ρ hTinv hT0
  apply hY0
  refine hno Y (hYT.trans (inf_le_left.trans hXcS)) hYs ?_
  -- `Y` is linked
  have hYN : ∀ y ∈ Y, y ∈ N → y = 0 := fun y hy hyN => by
    have : y ∈ Xc ⊓ (N ⊓ S) := ⟨(hYT hy).1, hyN, hXcS (hYT hy).1⟩
    rwa [hXcN, AddSubgroup.mem_bot] at this
  set NY := N ⊓ Y.comap π with hNY
  have hNYinv : IsInv ρ NY := fun g m hm => ⟨hN g m hm.1, by
    change π (ρ g m) ∈ Y
    rw [hπeq]
    exact hYs.1 g _ hm.2⟩
  have hZ₁inv : IsInv ρ (NY.map σX) := by
    rintro g _ ⟨m, hm, rfl⟩
    exact ⟨ρ g m, hNYinv g m hm, hσXeq g m⟩
  have hZ₂inv : IsInv ρ (N ⊓ X) := P6bOddImg.isInv_inf ρ hN hX
  have h21 : N ⊓ X ≤ NY.map σX := fun x hx => ⟨x, ⟨hx.1, by
    change π x ∈ Y
    rw [hπX x hx.2]
    exact zero_mem _⟩, by rw [hσXa, hπX x hx.2, sub_zero]⟩
  have h1 : NY.map σX ≤ X := by
    rintro _ ⟨m, -, rfl⟩
    exact (hπ m).2
  have hn' : ¬ NY.map σX ≤ N ⊓ X := by
    intro hle
    obtain ⟨y, hy⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hY0
    obtain ⟨m, hm, hmy⟩ := (hYT y.2).2
    have hmNY : m ∈ NY := ⟨hm, by change π m ∈ Y; rw [hmy]; exact y.2⟩
    have := (hle ⟨m, hmNY, rfl⟩).1
    apply hy
    apply Subtype.ext
    refine hYN y y.2 ?_
    rw [← hmy]
    have e : π m = m - σX m := by rw [hσXa]; abel
    rw [e]
    exact sub_mem hm this
  obtain ⟨W₁, W₂, hW₁inv, hW₂inv, h2W, hWW, hW1, hnW, e, f, hfN, hfP, hfP', hfeq⟩ :=
    hgood _ _ hZ₁inv hZ₂inv h21 h1 hn'
  set T₁ := NY ⊓ W₁.comap σX with hT₁
  have hT₁inv : IsInv ρ (T₁.map π) := by
    rintro g _ ⟨m, hm, rfl⟩
    refine ⟨ρ g m, ⟨hNYinv g m hm.1, ?_⟩, hπeq g m⟩
    change σX (ρ g m) ∈ W₁
    rw [hσXeq]
    exact hW₁inv g _ hm.2
  have hY'le : T₁.map π ≤ Y := by
    rintro _ ⟨m, hm, rfl⟩
    exact (AddSubgroup.mem_inf.1 (AddSubgroup.mem_inf.1 hm).1).2
  have hY'eq : T₁.map π = Y := by
    rcases hYs.2 _ hY'le hT₁inv with h | h
    · exfalso
      obtain ⟨w, hw1, hw2⟩ := IsConcreteLE.not_le_iff_exists.1 hnW
      obtain ⟨m, hm, rfl⟩ := hW1 hw1
      apply hw2
      have hπm : π m = 0 := by
        have : π m ∈ T₁.map π := ⟨m, AddSubgroup.mem_inf.2 ⟨hm, hw1⟩, rfl⟩
        rwa [h, AddSubgroup.mem_bot] at this
      apply h2W
      refine AddSubgroup.mem_inf.2 ⟨?_, (hπ m).2⟩
      rw [hσXa, hπm, sub_zero]
      exact (AddSubgroup.mem_inf.1 hm).1
    · exact h
  have hY''inv : IsInv ρ ((NY ⊓ W₂.comap σX).map π) := by
    rintro g _ ⟨m, hm, rfl⟩
    refine ⟨ρ g m, AddSubgroup.mem_inf.2 ⟨hNYinv g m (AddSubgroup.mem_inf.1 hm).1, ?_⟩, hπeq g m⟩
    change σX (ρ g m) ∈ W₂
    rw [hσXeq]
    exact hW₂inv g _ (AddSubgroup.mem_inf.1 hm).2
  have hY''le : (NY ⊓ W₂.comap σX).map π ≤ Y := by
    rintro _ ⟨m, hm, rfl⟩
    exact (AddSubgroup.mem_inf.1 (AddSubgroup.mem_inf.1 hm).1).2
  have hkill : ∀ m ∈ NY, σX m ∈ W₂ → π m = 0 := by
    intro m hm hmW
    rcases hYs.2 _ hY''le hY''inv with h | h
    · have : π m ∈ (NY ⊓ W₂.comap σX).map π := ⟨m, AddSubgroup.mem_inf.2 ⟨hm, hmW⟩, rfl⟩
      rwa [h, AddSubgroup.mem_bot] at this
    · exfalso
      apply hnW
      intro w hw
      obtain ⟨m₁, hm₁, rfl⟩ := hW1 hw
      have hm₁Y : π m₁ ∈ (NY ⊓ W₂.comap σX).map π := by
        rw [h]
        exact (AddSubgroup.mem_inf.1 hm₁).2
      obtain ⟨m₂, hm₂, he⟩ := hm₁Y
      have hm₂N : m₂ ∈ N := (AddSubgroup.mem_inf.1 (AddSubgroup.mem_inf.1 hm₂).1).1
      have hd : m₁ - m₂ ∈ N ⊓ X := by
        refine AddSubgroup.mem_inf.2 ⟨sub_mem (AddSubgroup.mem_inf.1 hm₁).1 hm₂N, ?_⟩
        have : m₁ - m₂ = σX (m₁ - m₂) := by rw [hσXa, map_sub, he, sub_self, sub_zero]
        rw [this]
        exact (hπ _).2
      have : σX m₁ = σX m₂ + (m₁ - m₂) := by rw [hσXa, hσXa, ← he]; abel
      rw [this]
      exact add_mem (AddSubgroup.mem_inf.1 hm₂).2 (h2W hd)
  obtain ⟨s, hs⟩ := exists_section hW hW π (T := T₁) (Y := Y) hY'eq.ge
  refine ⟨e, f.comp (σX.comp s), fun y hy => ?_, fun y hy hfy => ?_, fun x hx => ?_,
    fun g y hy => ?_⟩
  · exact hfN _ (AddSubgroup.mem_inf.1 (hs y hy).1).2
  · obtain ⟨hsT, hsπ⟩ := hs y hy
    have h2 := hfP _ (AddSubgroup.mem_inf.1 hsT).2 hfy
    rw [AddSubgroup.mem_bot, ← hsπ]
    exact hkill _ (AddSubgroup.mem_inf.1 hsT).1 h2
  · rw [AddSubgroup.mem_bot] at hx
    subst hx
    simp only [map_zero]
    exact zero_mem _
  · have hy' := hYs.1 g y hy
    obtain ⟨hsT, hsπ⟩ := hs y hy
    obtain ⟨hsT', hsπ'⟩ := hs _ hy'
    set d := s (ρ g y) - ρ g (s y) with hd
    have hdN : d ∈ N := sub_mem (AddSubgroup.mem_inf.1 (AddSubgroup.mem_inf.1 hsT').1).1
      (hN g _ (AddSubgroup.mem_inf.1 (AddSubgroup.mem_inf.1 hsT).1).1)
    have hdπ : π d = 0 := by rw [hd, map_sub, hsπ', hπeq, hsπ, sub_self]
    have hdX : d ∈ N ⊓ X := by
      refine AddSubgroup.mem_inf.2 ⟨hdN, ?_⟩
      have : d = σX d := by rw [hσXa, hdπ, sub_zero]
      rw [this]
      exact (hπ d).2
    have e0 : s (ρ g y) = d + ρ g (s y) := by rw [hd, sub_add_cancel]
    have e1 : σX (s (ρ g y)) = d + ρ g (σX (s y)) := by
      rw [e0, map_add, hσXeq, hσXa d, hdπ, sub_zero]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e1, map_add, add_sub_assoc]
    exact add_mem (hfP' d (h2W hdX)) (hfeq g _ (AddSubgroup.mem_inf.1 hsT).2)

end Goursat

end GroupIso.Classical.W4OddR
