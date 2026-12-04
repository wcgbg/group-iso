import GroupIso.Classical.OddCharBase

/-!
# Sums of simple invariant subgroups

Helpers for `GroupIso.Classical.odd_image_sameFactor` (`family:odd-image`), namespace
`GroupIso.Classical.W4OddR`. Semisimplicity over `F_p` (`IsSemisimpleAdd`) of a finite module
is the same as being a sum of simple invariant subgroups (`ss_of_sumSimple`, `sumSimple_of_ss`).
Sums are closed under sums (`sumSimple_sup`, `sumSimple_iSup`) and under pull-back along maps that
are injective and equivariant on the subgroup (`sumSimple_comap`). An irreducible `K`-subspace of
a `K`-linear representation is such a sum (`sumSimple_of_irred`: the multiples `c X₀` of one
minimal invariant subgroup `X₀`, i.e. restriction of scalars from `K` to `F_p` keeps
semisimplicity), and so is a module with trivial action (`sumSimple_of_trivial`).
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {D W : Type*} [Group D] [AddCommGroup W]

/-- A simple invariant subgroup (possibly `⊥`; `⊥` contributes nothing to a sum). -/
def IsSimpleInv (ρ : Representation ℤ D W) (T : AddSubgroup W) : Prop :=
  IsInv ρ T ∧ ∀ X : AddSubgroup W, X ≤ T → IsInv ρ X → X = ⊥ ∨ X = T

/-- `N` is a sum of simple invariant subgroups. -/
def SumSimple (ρ : Representation ℤ D W) (N : AddSubgroup W) : Prop :=
  ∃ 𝒯 : Set (AddSubgroup W), (∀ T ∈ 𝒯, IsSimpleInv ρ T) ∧ sSup 𝒯 = N

theorem isInv_sSup (ρ : Representation ℤ D W) {𝒯 : Set (AddSubgroup W)}
    (h : ∀ T ∈ 𝒯, IsInv ρ T) : IsInv ρ (sSup 𝒯) := by
  intro g
  have : sSup 𝒯 ≤ (sSup 𝒯).comap (ρ g).toAddMonoidHom :=
    sSup_le fun T hT x hx => le_sSup hT (h T hT g x hx)
  exact fun x hx => this hx

theorem isInv_bot (ρ : Representation ℤ D W) : IsInv ρ (⊥ : AddSubgroup W) := by
  intro g x hx
  rw [AddSubgroup.mem_bot] at hx ⊢
  rw [hx, map_zero]

theorem isInv_top (ρ : Representation ℤ D W) : IsInv ρ (⊤ : AddSubgroup W) :=
  fun _ _ _ => AddSubgroup.mem_top _

theorem sumSimple_isInv {ρ : Representation ℤ D W} {N : AddSubgroup W} (h : SumSimple ρ N) :
    IsInv ρ N := by
  obtain ⟨𝒯, h𝒯, rfl⟩ := h
  exact isInv_sSup ρ fun T hT => (h𝒯 T hT).1

/-- A nonzero invariant subgroup of a finite module contains a nonzero simple one. -/
theorem exists_simple_le [Finite W] (ρ : Representation ℤ D W) {N : AddSubgroup W}
    (hN : IsInv ρ N) (hne : N ≠ ⊥) : ∃ T ≤ N, T ≠ ⊥ ∧ IsSimpleInv ρ T := by
  obtain ⟨T, ⟨hTN, hTinv, hT0⟩, hmin⟩ := Set.Finite.exists_minimal
    (s := {T : AddSubgroup W | T ≤ N ∧ IsInv ρ T ∧ T ≠ ⊥}) (Set.toFinite _) ⟨N, le_rfl, hN, hne⟩
  refine ⟨T, hTN, hT0, hTinv, fun X hXT hX => ?_⟩
  by_cases hX0 : X = ⊥
  · exact Or.inl hX0
  · exact Or.inr (le_antisymm hXT (hmin ⟨hXT.trans hTN, hX, hX0⟩ hXT))

/-- **Sums of simple invariant subgroups are semisimple** (finite modules). -/
theorem ss_of_sumSimple [Finite W] {ρ : Representation ℤ D W} {N : AddSubgroup W}
    (h : SumSimple ρ N) : IsSemisimpleAdd ρ N := by
  obtain ⟨𝒯, h𝒯, rfl⟩ := h
  intro X hXN hX
  obtain ⟨Y, ⟨hYinv, hYN, hYX⟩, hmax⟩ := Set.Finite.exists_maximal
    (s := {Y : AddSubgroup W | IsInv ρ Y ∧ Y ≤ sSup 𝒯 ∧ Y ⊓ X = ⊥}) (Set.toFinite _)
    ⟨⊥, isInv_bot ρ, bot_le, bot_inf_eq _⟩
  refine ⟨Y, hYinv, hYN, hYX, le_antisymm (sup_le hYN hXN) (sSup_le fun T hT => ?_)⟩
  by_contra hTle
  have hTi := h𝒯 T hT
  have hcap : T ⊓ (Y ⊔ X) = ⊥ := by
    rcases hTi.2 (T ⊓ (Y ⊔ X)) inf_le_left
        (P6bOddImg.isInv_inf ρ hTi.1 (P6bOddImg.isInv_sup ρ hYinv hX)) with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hTle
  have hY'X : (Y ⊔ T) ⊓ X = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz, hzX⟩
    obtain ⟨y, hy, t, ht, rfl⟩ := AddSubgroup.mem_sup.1 hz
    have ht0 : t ∈ T ⊓ (Y ⊔ X) := by
      refine AddSubgroup.mem_inf.2 ⟨ht, ?_⟩
      have : t = (y + t) - y := by abel
      rw [this]
      exact sub_mem (AddSubgroup.mem_sup_right hzX) (AddSubgroup.mem_sup_left hy)
    rw [hcap, AddSubgroup.mem_bot] at ht0
    rw [ht0, add_zero] at hzX ⊢
    have : y ∈ Y ⊓ X := ⟨hy, hzX⟩
    rwa [hYX] at this
  have hle := hmax ⟨P6bOddImg.isInv_sup ρ hYinv hTi.1, sup_le hYN (le_sSup hT), hY'X⟩
    (le_sup_left : Y ≤ Y ⊔ T)
  apply hTle
  have hTY : T ≤ Y := le_sup_right.trans hle
  exact hTY.trans le_sup_left

/-- **Semisimple finite modules are sums of simple invariant subgroups.** -/
theorem sumSimple_of_ss [Finite W] {ρ : Representation ℤ D W} {N : AddSubgroup W}
    (h : IsSemisimpleAdd ρ N) : SumSimple ρ N := by
  set 𝒯 := {T : AddSubgroup W | IsSimpleInv ρ T ∧ T ≤ N}
  refine ⟨𝒯, fun T hT => hT.1, ?_⟩
  have hle : sSup 𝒯 ≤ N := sSup_le fun T hT => hT.2
  obtain ⟨Y, hYinv, hYN, hYX, hYsup⟩ := h (sSup 𝒯) hle (isInv_sSup ρ fun T hT => hT.1.1)
  by_cases hY0 : Y = ⊥
  · rw [hY0, bot_sup_eq] at hYsup
    exact hYsup
  obtain ⟨T, hTY, hT0, hTs⟩ := exists_simple_le ρ hYinv hY0
  have : T ≤ Y ⊓ sSup 𝒯 := le_inf hTY (le_sSup ⟨hTs, hTY.trans hYN⟩)
  rw [hYX] at this
  exact absurd (le_bot_iff.1 this) hT0

theorem sumSimple_bot (ρ : Representation ℤ D W) : SumSimple ρ ⊥ :=
  ⟨∅, fun _ h => h.elim, sSup_empty⟩

theorem sumSimple_sup {ρ : Representation ℤ D W} {N₁ N₂ : AddSubgroup W} (h₁ : SumSimple ρ N₁)
    (h₂ : SumSimple ρ N₂) : SumSimple ρ (N₁ ⊔ N₂) := by
  obtain ⟨𝒯₁, h𝒯₁, rfl⟩ := h₁
  obtain ⟨𝒯₂, h𝒯₂, rfl⟩ := h₂
  refine ⟨𝒯₁ ∪ 𝒯₂, fun T hT => hT.elim (h𝒯₁ T) (h𝒯₂ T), sSup_union⟩

theorem sumSimple_iSup {ι : Sort*} {ρ : Representation ℤ D W} {N : ι → AddSubgroup W}
    (h : ∀ i, SumSimple ρ (N i)) : SumSimple ρ (⨆ i, N i) := by
  choose 𝒯 h𝒯 hsup using h
  refine ⟨⋃ i, 𝒯 i, fun T hT => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hT
    exact h𝒯 i T hi
  · rw [sSup_iUnion]
    exact iSup_congr hsup

/-- If `A ≤ N` and `f` is injective on `N` with `f(A) = f(N)`, then `A = N`. -/
theorem eq_of_map_eq {W' : Type*} [AddCommGroup W'] (f : W →+ W') {A N : AddSubgroup W}
    (hAN : A ≤ N) (hinj : ∀ x ∈ N, f x = 0 → x = 0) (h : N.map f ≤ A.map f) : A = N := by
  refine le_antisymm hAN fun y hy => ?_
  obtain ⟨a, ha, hfa⟩ := h ⟨y, hy, rfl⟩
  have : a - y = 0 := hinj _ (sub_mem (hAN ha) hy) (by rw [map_sub, hfa, sub_self])
  rw [sub_eq_zero] at this
  exact this ▸ ha

/-- **Pull-back of sums of simples** along a map injective and equivariant on `N`, mapping `N`
onto `N'` (equivariant along a surjection `π` of the acting groups). -/
theorem sumSimple_comap {D' W' : Type*} [Group D'] [AddCommGroup W']
    {ρ : Representation ℤ D W} {ρ' : Representation ℤ D' W'} (π : D → D')
    (hπ : Function.Surjective π) (f : W →+ W') {N : AddSubgroup W} {N' : AddSubgroup W'} (hN : IsInv ρ N)
    (hinj : ∀ x ∈ N, f x = 0 → x = 0) (hmap : N.map f = N')
    (heq : ∀ g, ∀ x ∈ N, f (ρ g x) = ρ' (π g) (f x)) (h : SumSimple ρ' N') :
    SumSimple ρ N := by
  obtain ⟨𝒯, h𝒯, hsup⟩ := h
  have hsimp : ∀ T ∈ 𝒯, IsSimpleInv ρ (T.comap f ⊓ N) := by
    intro T hT
    have hTi := h𝒯 T hT
    refine ⟨fun g y hy => ⟨?_, hN g y hy.2⟩, fun X hX hXi => ?_⟩
    · change f (ρ g y) ∈ T
      rw [heq g y hy.2]
      exact hTi.1 (π g) _ hy.1
    · have hXN : X ≤ N := hX.trans inf_le_right
      rcases hTi.2 (X.map f) (by
          rintro _ ⟨x, hx, rfl⟩
          exact (hX hx).1) (by
          rintro g' _ ⟨x, hx, rfl⟩
          obtain ⟨g, rfl⟩ := hπ g'
          exact ⟨ρ g x, hXi g x hx, heq g x (hXN hx)⟩) with h0 | h1
      · left
        rw [eq_bot_iff]
        intro x hx
        rw [AddSubgroup.mem_bot]
        exact hinj x (hXN hx) (by
          have : f x ∈ X.map f := ⟨x, hx, rfl⟩
          rwa [h0, AddSubgroup.mem_bot] at this)
      · right
        refine le_antisymm hX fun y hy => ?_
        have : f y ∈ X.map f := h1 ▸ hy.1
        obtain ⟨x, hx, hfx⟩ := this
        have : x - y = 0 := hinj _ (sub_mem (hXN hx) hy.2) (by rw [map_sub, hfx, sub_self])
        rw [sub_eq_zero] at this
        exact this ▸ hx
  refine ⟨(fun T => T.comap f ⊓ N) '' 𝒯, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact hsimp T hT
  · refine eq_of_map_eq f (sSup_le ?_) hinj ?_
    · rintro _ ⟨T, hT, rfl⟩
      exact inf_le_right
    · rw [hmap, ← hsup]
      refine sSup_le fun T hT => ?_
      intro t ht
      have htN' : t ∈ N' := hsup ▸ le_sSup hT ht
      rw [← hmap] at htN'
      obtain ⟨y, hy, rfl⟩ := htN'
      exact ⟨y, le_sSup (s := (fun T => T.comap f ⊓ N) '' 𝒯) ⟨T, hT, rfl⟩
        (AddSubgroup.mem_inf.2 ⟨ht, hy⟩), rfl⟩

/-- Simplicity is preserved by pull-back along an equivariant additive bijection. -/
theorem isSimpleInv_comap_equiv {ρ : Representation ℤ D W} (f f' : W →+ W)
    (hff' : ∀ x, f (f' x) = x) (hf'f : ∀ x, f' (f x) = x) (heq : ∀ g x, f (ρ g x) = ρ g (f x))
    {T : AddSubgroup W} (hT : IsSimpleInv ρ T) : IsSimpleInv ρ (T.comap f) := by
  have heq' : ∀ g x, f' (ρ g x) = ρ g (f' x) := fun g x => by
    have := hf'f (ρ g (f' x))
    rwa [heq, hff'] at this
  refine ⟨fun g x hx => ?_, fun X hX hXi => ?_⟩
  · change f (ρ g x) ∈ T
    rw [heq]
    exact hT.1 g _ hx
  · rcases hT.2 (X.comap f') (fun y hy => by
        have := hX hy
        change f (f' y) ∈ T at this
        rwa [hff'] at this) (fun g y hy => by
        change f' (ρ g y) ∈ X
        rw [heq']
        exact hXi g _ hy) with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : f x ∈ X.comap f' := by
        change f' (f x) ∈ X
        rwa [hf'f]
      rw [h, AddSubgroup.mem_bot] at this
      rw [AddSubgroup.mem_bot, ← hf'f x, this, map_zero]
    · right
      refine le_antisymm hX fun x hx => ?_
      have : f x ∈ X.comap f' := h ▸ hx
      change f' (f x) ∈ X at this
      rwa [hf'f] at this

/-- **Restriction of scalars keeps semisimplicity**: an irreducible `K`-subspace `U` of a
`K`-linear representation is a sum of simple invariant subgroups, the multiples `c X₀`
(`c ∈ Kˣ`) of one simple invariant subgroup `X₀ ≤ U`. -/
theorem sumSimple_of_irred {K : Type*} [Field K] [Module K W] [Finite W]
    (ρ : Representation ℤ D W) (hK : ∀ g (c : K) x, ρ g (c • x) = c • ρ g x)
    (U : Submodule K W) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    (hirr : ∀ U' : Submodule K W, U' ≤ U → (∀ g, ∀ x ∈ U', ρ g x ∈ U') → U' = ⊥ ∨ U' = U) :
    SumSimple ρ U.toAddSubgroup := by
  by_cases hU0 : U = ⊥
  · subst hU0
    have : (⊥ : Submodule K W).toAddSubgroup = ⊥ := rfl
    rw [this]
    exact sumSimple_bot ρ
  have hne : U.toAddSubgroup ≠ ⊥ := fun h => hU0 (by
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ U.toAddSubgroup := hx
    rw [h, AddSubgroup.mem_bot] at this
    rw [this]
    exact Submodule.zero_mem _)
  obtain ⟨X₀, hX₀U, hX₀0, hX₀⟩ := exists_simple_le ρ (N := U.toAddSubgroup) hU hne
  let sm : K → W →+ W := fun c => smulAddHom K W c
  have sm_apply : ∀ c x, sm c x = c • x := fun _ _ => rfl
  let 𝒯 : Set (AddSubgroup W) := {T | ∃ c : K, c ≠ 0 ∧ T = X₀.comap (sm c⁻¹)}
  have hsimp : ∀ T ∈ 𝒯, IsSimpleInv ρ T := by
    rintro _ ⟨c, hc, rfl⟩
    refine isSimpleInv_comap_equiv (sm c⁻¹) (sm c) (fun x => ?_) (fun x => ?_)
      (fun g x => ?_) hX₀
    · rw [sm_apply, sm_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rw [sm_apply, sm_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · rw [sm_apply, sm_apply, hK]
  have hsmul : ∀ (c : K), ∀ y ∈ sSup 𝒯, c • y ∈ sSup 𝒯 := by
    intro c
    by_cases hc : c = 0
    · intro y _
      rw [hc, zero_smul]
      exact zero_mem _
    have : sSup 𝒯 ≤ (sSup 𝒯).comap (sm c) := by
      refine sSup_le ?_
      rintro _ ⟨c', hc', rfl⟩ y hy
      change c • y ∈ sSup 𝒯
      refine le_sSup (s := 𝒯) ⟨c * c', mul_ne_zero hc hc', rfl⟩ ?_
      change (c * c')⁻¹ • c • y ∈ X₀
      rw [smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      exact hy
    exact fun y hy => this hy
  let U'' : Submodule K W :=
    { carrier := ((sSup 𝒯 : AddSubgroup W) : Set W)
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem (sSup 𝒯)
      smul_mem' := fun c y hy => hsmul c y hy }
  have hU''U : U'' ≤ U := by
    intro y hy
    change y ∈ U.toAddSubgroup
    refine (sSup_le ?_ : sSup 𝒯 ≤ U.toAddSubgroup) hy
    rintro _ ⟨c, hc, rfl⟩ x hx
    have hx' : c⁻¹ • x ∈ U := hX₀U hx
    have : x = c • (c⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [this]
    exact U.smul_mem c hx'
  have hX₀le : X₀ ≤ sSup 𝒯 := by
    refine le_trans ?_ (le_sSup (s := 𝒯) ⟨1, one_ne_zero, rfl⟩)
    intro x hx
    change (1 : K)⁻¹ • x ∈ X₀
    rwa [inv_one, one_smul]
  refine ⟨𝒯, hsimp, ?_⟩
  rcases hirr U'' hU''U (fun g x hx => isInv_sSup ρ (fun T hT => (hsimp T hT).1) g x hx) with h | h
  · exfalso
    apply hX₀0
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ U'' := hX₀le hx
    rw [h] at this
    exact (Submodule.mem_bot K).1 this
  · have : U''.toAddSubgroup = U.toAddSubgroup := by rw [h]
    exact this

/-- A finite elementary abelian `p`-group with trivial action is a sum of simples. -/
theorem sumSimple_of_trivial [Finite W] {p : ℕ} [Fact p.Prime] (hW : ∀ x : W, p • x = 0)
    (ρ : Representation ℤ D W) (htriv : ∀ g x, ρ g x = x) : SumSimple ρ ⊤ := by
  refine sumSimple_of_ss fun X _ _ => ?_
  obtain ⟨Y, -, hYX, hYsup⟩ := P6bOddImg.exists_compl_le hW (le_top : X ≤ ⊤)
  exact ⟨Y, fun g y hy => by rwa [htriv], le_top, hYX, hYsup⟩

end GroupIso.Classical.W4OddR
