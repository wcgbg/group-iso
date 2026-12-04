import GroupIso.Classical.Alg.Cogen.W10.LinOut

/-!
# Direct sums of two subquotients

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace `GroupIso.W11Cogen`.

The characteristic-two target model of `family:representation-reduction` is assembled from
pieces: "These maps assemble to `π_rem : I_rem → E`, and we set `π = 0 ⊕ π_rem`. The target is a
direct sum of the listed matrix and tensor-square quotient modules with vanishing first
cohomology" (`family:representation-reduction`). This file sets up the bookkeeping for a direct sum of two
modules abstractly, as `W3Cogen.PowData` does for powers: `BiData W₁ W₂ W'` says that `W'` is
`W₁ ⊕ W₂`, through projections `get₁`, `get₂` and injections `put₁`, `put₂`. For subgroups
`N₁ ≤ W₁`, `N₂ ≤ W₂`, `BiData.sub N₁ N₂ ≤ W'` is `N₁ ⊕ N₂`. Invariance, equivariant maps,
isomorphisms of subquotients and the vanishing of `H^1` pass to direct sums (`isInv`, `mapsAdd`,
`isoAdd`, `isoVia`, `h1`).

* `vecBi`: `F^{m+n} = F^m ⊕ F^n` (the blocks of `blockSum`).
* `prodBi`: the direct sum of pairs.
* `famBi`: `(∀ j : Fin (a + b), P (Sum.elim f g j)) = (∀ i, P (f i)) ⊕ (∀ i, P (g i))`.
-/

namespace GroupIso.W11Cogen

open GroupIso.Classical

/-- `W'` is the direct sum of `W₁` and `W₂`: projections `get₁`, `get₂` and injections `put₁`,
`put₂` with `get_a ∘ put_b = δ_{ab}` and `put₁ ∘ get₁ + put₂ ∘ get₂ = id`. -/
structure BiData (W₁ W₂ W' : Type*) [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W'] where
  get₁ : W' →+ W₁
  get₂ : W' →+ W₂
  put₁ : W₁ →+ W'
  put₂ : W₂ →+ W'
  get₁_put₁ : ∀ x, get₁ (put₁ x) = x
  get₁_put₂ : ∀ x, get₁ (put₂ x) = 0
  get₂_put₁ : ∀ x, get₂ (put₁ x) = 0
  get₂_put₂ : ∀ x, get₂ (put₂ x) = x
  put_get : ∀ y, put₁ (get₁ y) + put₂ (get₂ y) = y

namespace BiData

variable {W₁ W₂ W' : Type*} [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W']
  (B : BiData W₁ W₂ W')

theorem ext_get {y y' : W'} (h₁ : B.get₁ y = B.get₁ y') (h₂ : B.get₂ y = B.get₂ y') : y = y' := by
  rw [← B.put_get y, ← B.put_get y', h₁, h₂]

theorem get₁_sum (x₁ : W₁) (x₂ : W₂) : B.get₁ (B.put₁ x₁ + B.put₂ x₂) = x₁ := by
  rw [map_add, B.get₁_put₁, B.get₁_put₂, add_zero]

theorem get₂_sum (x₁ : W₁) (x₂ : W₂) : B.get₂ (B.put₁ x₁ + B.put₂ x₂) = x₂ := by
  rw [map_add, B.get₂_put₁, B.get₂_put₂, zero_add]

/-- The direct sum `N₁ ⊕ N₂ ≤ W'` of subgroups `N₁ ≤ W₁`, `N₂ ≤ W₂`. -/
def sub (N₁ : AddSubgroup W₁) (N₂ : AddSubgroup W₂) : AddSubgroup W' :=
  N₁.comap B.get₁ ⊓ N₂.comap B.get₂

variable {B}

theorem mem_sub {N₁ : AddSubgroup W₁} {N₂ : AddSubgroup W₂} {y : W'} :
    y ∈ B.sub N₁ N₂ ↔ B.get₁ y ∈ N₁ ∧ B.get₂ y ∈ N₂ := Iff.rfl

theorem sum_mem_sub {N₁ : AddSubgroup W₁} {N₂ : AddSubgroup W₂} {x₁ : W₁} {x₂ : W₂}
    (h₁ : x₁ ∈ N₁) (h₂ : x₂ ∈ N₂) : B.put₁ x₁ + B.put₂ x₂ ∈ B.sub N₁ N₂ :=
  mem_sub.2 ⟨by rw [B.get₁_sum]; exact h₁, by rw [B.get₂_sum]; exact h₂⟩

theorem put₁_mem_sub {N₁ : AddSubgroup W₁} {N₂ : AddSubgroup W₂} {x₁ : W₁} (h₁ : x₁ ∈ N₁) :
    B.put₁ x₁ ∈ B.sub N₁ N₂ :=
  mem_sub.2 ⟨by rw [B.get₁_put₁]; exact h₁, by rw [B.get₂_put₁]; exact zero_mem _⟩

theorem put₂_mem_sub {N₁ : AddSubgroup W₁} {N₂ : AddSubgroup W₂} {x₂ : W₂} (h₂ : x₂ ∈ N₂) :
    B.put₂ x₂ ∈ B.sub N₁ N₂ :=
  mem_sub.2 ⟨by rw [B.get₁_put₂]; exact zero_mem _, by rw [B.get₂_put₂]; exact h₂⟩

variable (B)

theorem sub_mono {N₁ M₁ : AddSubgroup W₁} {N₂ M₂ : AddSubgroup W₂} (h₁ : N₁ ≤ M₁) (h₂ : N₂ ≤ M₂) :
    B.sub N₁ N₂ ≤ B.sub M₁ M₂ :=
  fun _ hy => mem_sub.2 ⟨h₁ (mem_sub.1 hy).1, h₂ (mem_sub.1 hy).2⟩

theorem sub_top : B.sub (⊤ : AddSubgroup W₁) (⊤ : AddSubgroup W₂) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_sub.2 ⟨AddSubgroup.mem_top _, AddSubgroup.mem_top _⟩

theorem sub_bot : B.sub (⊥ : AddSubgroup W₁) (⊥ : AddSubgroup W₂) = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  rw [AddSubgroup.mem_bot, ← B.put_get y, AddSubgroup.mem_bot.1 (mem_sub.1 hy).1,
    AddSubgroup.mem_bot.1 (mem_sub.1 hy).2, map_zero, map_zero, add_zero]

theorem sub_inf (N₁ M₁ : AddSubgroup W₁) (N₂ M₂ : AddSubgroup W₂) :
    B.sub (N₁ ⊓ M₁) (N₂ ⊓ M₂) = B.sub N₁ N₂ ⊓ B.sub M₁ M₂ := by
  ext y
  simp only [AddSubgroup.mem_inf, mem_sub]
  tauto

theorem sub_sup (N₁ M₁ : AddSubgroup W₁) (N₂ M₂ : AddSubgroup W₂) :
    B.sub (N₁ ⊔ M₁) (N₂ ⊔ M₂) = B.sub N₁ N₂ ⊔ B.sub M₁ M₂ := by
  refine le_antisymm (fun y hy => ?_) (sup_le (B.sub_mono le_sup_left le_sup_left)
    (B.sub_mono le_sup_right le_sup_right))
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := AddSubgroup.mem_sup.1 (mem_sub.1 hy).1
  obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := AddSubgroup.mem_sup.1 (mem_sub.1 hy).2
  have e : y = (B.put₁ a₁ + B.put₂ a₂) + (B.put₁ b₁ + B.put₂ b₂) := by
    refine B.ext_get ?_ ?_
    · rw [map_add, B.get₁_sum, B.get₁_sum, hab₁]
    · rw [map_add, B.get₂_sum, B.get₂_sum, hab₂]
  rw [e]
  exact AddSubgroup.add_mem_sup (sum_mem_sub ha₁ ha₂) (sum_mem_sub hb₁ hb₂)

/-! ### Compatible representations -/

variable {G : Type*} [Group G]

/-- `ρ'` acts on `W'` as `ρ₁` on `W₁` and as `ρ₂` on `W₂`. -/
def IsRep (ρ₁ : Representation ℤ G W₁) (ρ₂ : Representation ℤ G W₂)
    (ρ' : Representation ℤ G W') : Prop :=
  ∀ g y, B.get₁ (ρ' g y) = ρ₁ g (B.get₁ y) ∧ B.get₂ (ρ' g y) = ρ₂ g (B.get₂ y)

variable {B}

theorem isRep_of_put {ρ₁ : Representation ℤ G W₁} {ρ₂ : Representation ℤ G W₂}
    {ρ' : Representation ℤ G W'} (h₁ : ∀ g x, ρ' g (B.put₁ x) = B.put₁ (ρ₁ g x))
    (h₂ : ∀ g x, ρ' g (B.put₂ x) = B.put₂ (ρ₂ g x)) : B.IsRep ρ₁ ρ₂ ρ' := by
  intro g y
  have key : ρ' g y = B.put₁ (ρ₁ g (B.get₁ y)) + B.put₂ (ρ₂ g (B.get₂ y)) := by
    conv_lhs => rw [← B.put_get y]
    rw [map_add, h₁, h₂]
  rw [key]
  exact ⟨B.get₁_sum _ _, B.get₂_sum _ _⟩

theorem isInv {ρ₁ : Representation ℤ G W₁} {ρ₂ : Representation ℤ G W₂}
    {ρ' : Representation ℤ G W'} (h : B.IsRep ρ₁ ρ₂ ρ') {N₁ : AddSubgroup W₁}
    {N₂ : AddSubgroup W₂} (hN₁ : IsInv ρ₁ N₁) (hN₂ : IsInv ρ₂ N₂) : IsInv ρ' (B.sub N₁ N₂) :=
  fun g _ hy => mem_sub.2 ⟨by rw [(h g _).1]; exact hN₁ g _ (mem_sub.1 hy).1,
    by rw [(h g _).2]; exact hN₂ g _ (mem_sub.1 hy).2⟩

theorem sub_le_fixedSub {ρ₁ : Representation ℤ G W₁} {ρ₂ : Representation ℤ G W₂}
    {ρ' : Representation ℤ G W'} (h : B.IsRep ρ₁ ρ₂ ρ') :
    B.sub (fixedSub ρ₁) (fixedSub ρ₂) ≤ fixedSub ρ' := by
  intro y hy g
  refine B.ext_get ?_ ?_
  · rw [(h g y).1]; exact (mem_sub.1 hy).1 g
  · rw [(h g y).2]; exact (mem_sub.1 hy).2 g

/-- `H^1` vanishing passes to direct sums. -/
theorem h1 {ρ₁ : Representation ℤ G W₁} {ρ₂ : Representation ℤ G W₂}
    {ρ' : Representation ℤ G W'} (h : B.IsRep ρ₁ ρ₂ ρ') {N₁ Q₁ : AddSubgroup W₁}
    {N₂ Q₂ : AddSubgroup W₂} (hH₁ : H1QuotZero ρ₁ N₁ Q₁) (hH₂ : H1QuotZero ρ₂ N₂ Q₂) :
    H1QuotZero ρ' (B.sub N₁ N₂) (B.sub Q₁ Q₂) := by
  intro c hcN hc
  obtain ⟨b₁, hb₁N, hb₁⟩ := hH₁ (fun g => B.get₁ (c g)) (fun g => (mem_sub.1 (hcN g)).1)
    (fun g g' => by
      have := (mem_sub.1 (hc g g')).1
      rwa [map_sub, map_add, (h g _).1] at this)
  obtain ⟨b₂, hb₂N, hb₂⟩ := hH₂ (fun g => B.get₂ (c g)) (fun g => (mem_sub.1 (hcN g)).2)
    (fun g g' => by
      have := (mem_sub.1 (hc g g')).2
      rwa [map_sub, map_add, (h g _).2] at this)
  refine ⟨B.put₁ b₁ + B.put₂ b₂, sum_mem_sub hb₁N hb₂N, fun g => mem_sub.2 ⟨?_, ?_⟩⟩
  · rw [map_sub, map_sub, (h g _).1, B.get₁_sum]
    exact hb₁ g
  · rw [map_sub, map_sub, (h g _).2, B.get₂_sum]
    exact hb₂ g

variable {X₁ X₂ X' : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X']
  {C : BiData X₁ X₂ X'}

/-- Equivariant maps of subquotients pass to direct sums. -/
theorem mapsAdd {ρ₁ : Representation ℤ G W₁} {ρ₂ : Representation ℤ G W₂}
    {ρ' : Representation ℤ G W'} {σ₁ : Representation ℤ G X₁} {σ₂ : Representation ℤ G X₂}
    {σ' : Representation ℤ G X'} (h : B.IsRep ρ₁ ρ₂ ρ') (hC : C.IsRep σ₁ σ₂ σ')
    {N₁ Q₁ : AddSubgroup W₁} {N₂ Q₂ : AddSubgroup W₂} {M₁ R₁ : AddSubgroup X₁}
    {M₂ R₂ : AddSubgroup X₂} {f₁ : W₁ →+ X₁} {f₂ : W₂ →+ X₂} {f' : W' →+ X'}
    (hf₁ : ∀ y, C.get₁ (f' y) = f₁ (B.get₁ y)) (hf₂ : ∀ y, C.get₂ (f' y) = f₂ (B.get₂ y))
    (hm₁ : MapsAdd ρ₁ N₁ Q₁ σ₁ M₁ R₁ f₁) (hm₂ : MapsAdd ρ₂ N₂ Q₂ σ₂ M₂ R₂ f₂) :
    MapsAdd ρ' (B.sub N₁ N₂) (B.sub Q₁ Q₂) σ' (C.sub M₁ M₂) (C.sub R₁ R₂) f' := by
  refine ⟨fun y hy => mem_sub.2 ⟨?_, ?_⟩, fun y hy => mem_sub.2 ⟨?_, ?_⟩,
    fun g y hy => mem_sub.2 ⟨?_, ?_⟩⟩
  · rw [hf₁]; exact hm₁.1 _ (mem_sub.1 hy).1
  · rw [hf₂]; exact hm₂.1 _ (mem_sub.1 hy).2
  · rw [hf₁]; exact hm₁.2.1 _ (mem_sub.1 hy).1
  · rw [hf₂]; exact hm₂.2.1 _ (mem_sub.1 hy).2
  · rw [map_sub, hf₁, (hC g _).1, hf₁, (h g _).1]
    exact hm₁.2.2 g _ (mem_sub.1 hy).1
  · rw [map_sub, hf₂, (hC g _).2, hf₂, (h g _).2]
    exact hm₂.2.2 g _ (mem_sub.1 hy).2

/-- Isomorphisms of subquotients given by explicit additive functions pass to direct sums. -/
theorem isoVia {ρ₁ : Representation ℤ G W₁} {ρ₂ : Representation ℤ G W₂}
    {ρ' : Representation ℤ G W'} {σ₁ : Representation ℤ G X₁} {σ₂ : Representation ℤ G X₂}
    {σ' : Representation ℤ G X'} (h : B.IsRep ρ₁ ρ₂ ρ') (hC : C.IsRep σ₁ σ₂ σ')
    {N₁ Q₁ : AddSubgroup W₁} {N₂ Q₂ : AddSubgroup W₂} {M₁ R₁ : AddSubgroup X₁}
    {M₂ R₂ : AddSubgroup X₂} {f₁ : W₁ → X₁} {f₂ : W₂ → X₂} {f' : W' → X'}
    (hf₁ : ∀ y, C.get₁ (f' y) = f₁ (B.get₁ y)) (hf₂ : ∀ y, C.get₂ (f' y) = f₂ (B.get₂ y))
    (hi₁ : IsoVia ρ₁ N₁ Q₁ σ₁ M₁ R₁ f₁) (hi₂ : IsoVia ρ₂ N₂ Q₂ σ₂ M₂ R₂ f₂) :
    IsoVia ρ' (B.sub N₁ N₂) (B.sub Q₁ Q₂) σ' (C.sub M₁ M₂) (C.sub R₁ R₂) f' := by
  obtain ⟨hadd₁, hN₁, hQ₁, he₁, hinj₁, hsurj₁⟩ := hi₁
  obtain ⟨hadd₂, hN₂, hQ₂, he₂, hinj₂, hsurj₂⟩ := hi₂
  refine ⟨fun x y => C.ext_get ?_ ?_, fun y hy => mem_sub.2 ⟨?_, ?_⟩,
    fun y hy => mem_sub.2 ⟨?_, ?_⟩, fun g y hy => mem_sub.2 ⟨?_, ?_⟩,
    fun y hy hfy => mem_sub.2 ⟨?_, ?_⟩, fun y hy => ?_⟩
  · rw [map_add, hf₁, hf₁, hf₁, map_add, hadd₁]
  · rw [map_add, hf₂, hf₂, hf₂, map_add, hadd₂]
  · rw [hf₁]; exact hN₁ _ (mem_sub.1 hy).1
  · rw [hf₂]; exact hN₂ _ (mem_sub.1 hy).2
  · rw [hf₁]; exact hQ₁ _ (mem_sub.1 hy).1
  · rw [hf₂]; exact hQ₂ _ (mem_sub.1 hy).2
  · rw [map_sub, hf₁, (hC g _).1, hf₁, (h g _).1]
    exact he₁ g _ (mem_sub.1 hy).1
  · rw [map_sub, hf₂, (hC g _).2, hf₂, (h g _).2]
    exact he₂ g _ (mem_sub.1 hy).2
  · exact hinj₁ _ (mem_sub.1 hy).1 (by rw [← hf₁]; exact (mem_sub.1 hfy).1)
  · exact hinj₂ _ (mem_sub.1 hy).2 (by rw [← hf₂]; exact (mem_sub.1 hfy).2)
  · obtain ⟨x₁, hx₁, hxy₁⟩ := hsurj₁ _ (mem_sub.1 hy).1
    obtain ⟨x₂, hx₂, hxy₂⟩ := hsurj₂ _ (mem_sub.1 hy).2
    refine ⟨B.put₁ x₁ + B.put₂ x₂, sum_mem_sub hx₁ hx₂, mem_sub.2 ⟨?_, ?_⟩⟩
    · rw [map_sub, hf₁, B.get₁_sum]; exact hxy₁
    · rw [map_sub, hf₂, B.get₂_sum]; exact hxy₂

/-- Isomorphisms of subquotients pass to direct sums. -/
theorem isoAdd {ρ₁ : Representation ℤ G W₁} {ρ₂ : Representation ℤ G W₂}
    {ρ' : Representation ℤ G W'} {σ₁ : Representation ℤ G X₁} {σ₂ : Representation ℤ G X₂}
    {σ' : Representation ℤ G X'} (h : B.IsRep ρ₁ ρ₂ ρ') (hC : C.IsRep σ₁ σ₂ σ')
    {N₁ Q₁ : AddSubgroup W₁} {N₂ Q₂ : AddSubgroup W₂} {M₁ R₁ : AddSubgroup X₁}
    {M₂ R₂ : AddSubgroup X₂} (hi₁ : IsoAdd ρ₁ N₁ Q₁ σ₁ M₁ R₁) (hi₂ : IsoAdd ρ₂ N₂ Q₂ σ₂ M₂ R₂) :
    IsoAdd ρ' (B.sub N₁ N₂) (B.sub Q₁ Q₂) σ' (C.sub M₁ M₂) (C.sub R₁ R₂) := by
  obtain ⟨f₁, hm₁, hinj₁, hsurj₁⟩ := hi₁
  obtain ⟨f₂, hm₂, hinj₂, hsurj₂⟩ := hi₂
  let f' : W' →+ X' := (C.put₁.comp (f₁.comp B.get₁)) + (C.put₂.comp (f₂.comp B.get₂))
  have hf₁ : ∀ y, C.get₁ (f' y) = f₁ (B.get₁ y) := fun y => C.get₁_sum _ _
  have hf₂ : ∀ y, C.get₂ (f' y) = f₂ (B.get₂ y) := fun y => C.get₂_sum _ _
  have hv := isoVia (f₁ := f₁) (f₂ := f₂) (f' := f') h hC hf₁ hf₂
    ⟨fun x y => map_add f₁ x y, hm₁.1, hm₁.2.1, hm₁.2.2, hinj₁, hsurj₁⟩
    ⟨fun x y => map_add f₂ x y, hm₂.1, hm₂.2.1, hm₂.2.2, hinj₂, hsurj₂⟩
  exact ⟨f', ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1⟩, hv.2.2.2.2.1, hv.2.2.2.2.2⟩

end BiData

/-! ### Instances -/

section Vec

variable {R : Type*} [CommRing R] (m n : ℕ)

/-- `R^{m+n} = R^m ⊕ R^n`, with the blocks of `blockSum`. -/
def vecBi : BiData (Fin m → R) (Fin n → R) (Fin (m + n) → R) where
  get₁ :=
    { toFun := fun v k => v (finSumFinEquiv (Sum.inl k))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  get₂ :=
    { toFun := fun v k => v (finSumFinEquiv (Sum.inr k))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  put₁ := W10Cogen.inlV m n
  put₂ := W10Cogen.inrV m n
  get₁_put₁ x := by
    funext k
    change Sum.elim x 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl k))) = x k
    simp
  get₁_put₂ x := by
    funext k
    change Sum.elim (0 : Fin m → R) x (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl k))) = 0
    simp
  get₂_put₁ x := by
    funext k
    change Sum.elim x (0 : Fin n → R) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k))) = 0
    simp
  get₂_put₂ x := by
    funext k
    change Sum.elim (0 : Fin m → R) x (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k))) = x k
    simp
  put_get y := W10Cogen.inlV_add_inrV y

theorem vecBi_get₁' (v : Fin (m + n) → R) (k : Fin m) :
    (vecBi (R := R) m n).get₁ v k = v (Fin.castAdd n k) := rfl

theorem vecBi_get₂' (v : Fin (m + n) → R) (k : Fin n) :
    (vecBi (R := R) m n).get₂ v k = v (Fin.natAdd m k) := rfl

end Vec

section Prod

variable {W₁ W₂ W' X₁ X₂ X' : Type*} [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W']
  [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X'] (B : BiData W₁ W₂ W')
  (C : BiData X₁ X₂ X')

/-- The direct sum of pairs. -/
def prodBi : BiData (W₁ × X₁) (W₂ × X₂) (W' × X') where
  get₁ := B.get₁.prodMap C.get₁
  get₂ := B.get₂.prodMap C.get₂
  put₁ := B.put₁.prodMap C.put₁
  put₂ := B.put₂.prodMap C.put₂
  get₁_put₁ _ := Prod.ext (B.get₁_put₁ _) (C.get₁_put₁ _)
  get₁_put₂ _ := Prod.ext (B.get₁_put₂ _) (C.get₁_put₂ _)
  get₂_put₁ _ := Prod.ext (B.get₂_put₁ _) (C.get₂_put₁ _)
  get₂_put₂ _ := Prod.ext (B.get₂_put₂ _) (C.get₂_put₂ _)
  put_get _ := Prod.ext (B.put_get _) (C.put_get _)

theorem prodBi_sub (N₁ : AddSubgroup W₁) (M₁ : AddSubgroup X₁) (N₂ : AddSubgroup W₂)
    (M₂ : AddSubgroup X₂) :
    (prodBi B C).sub (N₁.prod M₁) (N₂.prod M₂) = (B.sub N₁ N₂).prod (C.sub M₁ M₂) := by
  ext y
  simp only [BiData.mem_sub, AddSubgroup.mem_prod]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

end Prod

section Fam

variable {X : Type*} (P : X → Type*) [∀ x, AddCommGroup (P x)] {a b : ℕ} (f : Fin a → X)
  (g : Fin b → X)

/-- `(∀ x : Fin a ⊕ Fin b, P (Sum.elim f g x)) ≃ (∀ j : Fin (a + b), …)`. -/
def famE : (∀ x : Fin a ⊕ Fin b, P (Sum.elim f g x)) ≃+
    (∀ j : Fin (a + b), P (Sum.elim f g (finSumFinEquiv.symm j))) :=
  AddEquiv.mk' (Equiv.piCongrLeft' (fun x : Fin a ⊕ Fin b => P (Sum.elim f g x)) finSumFinEquiv)
    (fun _ _ => rfl)

theorem famE_apply (y : ∀ x : Fin a ⊕ Fin b, P (Sum.elim f g x)) (j : Fin (a + b)) :
    famE P f g y j = y (finSumFinEquiv.symm j) := rfl

theorem famE_symm_apply (y : ∀ j : Fin (a + b), P (Sum.elim f g (finSumFinEquiv.symm j)))
    (j : Fin (a + b)) : (famE P f g).symm y (finSumFinEquiv.symm j) = y j :=
  Equiv.piCongrLeft'_symm_apply_apply (fun x : Fin a ⊕ Fin b => P (Sum.elim f g x))
    finSumFinEquiv y j

/-- The direct sum of two families. -/
def famBi : BiData (∀ i, P (f i)) (∀ i, P (g i))
    (∀ j : Fin (a + b), P (Sum.elim f g (finSumFinEquiv.symm j))) where
  get₁ :=
    { toFun := fun y i => (famE P f g).symm y (Sum.inl i)
      map_zero' := by funext i; rw [map_zero]; rfl
      map_add' := fun y y' => by funext i; rw [map_add]; rfl }
  get₂ :=
    { toFun := fun y i => (famE P f g).symm y (Sum.inr i)
      map_zero' := by funext i; rw [map_zero]; rfl
      map_add' := fun y y' => by funext i; rw [map_add]; rfl }
  put₁ :=
    { toFun := fun x => famE P f g (fun z => Sum.rec (motive := fun z => P (Sum.elim f g z))
        (fun i => x i) (fun i => (0 : P (g i))) z)
      map_zero' := by
        rw [← map_zero (famE P f g)]
        congr 1
        funext z
        rcases z with i | i <;> rfl
      map_add' := fun x x' => by
        rw [← map_add]
        congr 1
        funext z
        rcases z with i | i
        · rfl
        · exact (add_zero 0).symm }
  put₂ :=
    { toFun := fun x => famE P f g (fun z => Sum.rec (motive := fun z => P (Sum.elim f g z))
        (fun i => (0 : P (f i))) (fun i => x i) z)
      map_zero' := by
        rw [← map_zero (famE P f g)]
        congr 1
        funext z
        rcases z with i | i <;> rfl
      map_add' := fun x x' => by
        rw [← map_add]
        congr 1
        funext z
        rcases z with i | i
        · exact (add_zero 0).symm
        · rfl }
  get₁_put₁ x := by
    funext i
    change (famE P f g).symm (famE P f g _) (Sum.inl i) = _
    rw [AddEquiv.symm_apply_apply]
  get₁_put₂ _ := by
    funext i
    change (famE P f g).symm (famE P f g _) (Sum.inl i) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  get₂_put₁ _ := by
    funext i
    change (famE P f g).symm (famE P f g _) (Sum.inr i) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  get₂_put₂ x := by
    funext i
    change (famE P f g).symm (famE P f g _) (Sum.inr i) = _
    rw [AddEquiv.symm_apply_apply]
  put_get y := by
    change famE P f g _ + famE P f g _ = y
    rw [← map_add]
    conv_rhs => rw [← AddEquiv.apply_symm_apply (famE P f g) y]
    congr 1
    funext z
    rcases z with i | i
    · exact add_zero _
    · exact zero_add _

theorem famBi_get₁ (y : ∀ j : Fin (a + b), P (Sum.elim f g (finSumFinEquiv.symm j))) (i : Fin a) :
    (famBi P f g).get₁ y i = (famE P f g).symm y (Sum.inl i) := rfl

theorem famBi_get₂ (y : ∀ j : Fin (a + b), P (Sum.elim f g (finSumFinEquiv.symm j))) (i : Fin b) :
    (famBi P f g).get₂ y i = (famE P f g).symm y (Sum.inr i) := rfl

/-- The direct sum of two products of subgroups is the product of all of them. -/
theorem famBi_sub_pi (N₁ : ∀ i, AddSubgroup (P (f i))) (N₂ : ∀ i, AddSubgroup (P (g i)))
    (N : ∀ z : Fin a ⊕ Fin b, AddSubgroup (P (Sum.elim f g z)))
    (h₁ : ∀ i, N (Sum.inl i) = N₁ i) (h₂ : ∀ i, N (Sum.inr i) = N₂ i) :
    (famBi P f g).sub (AddSubgroup.pi Set.univ N₁) (AddSubgroup.pi Set.univ N₂) =
      AddSubgroup.pi Set.univ fun j => N (finSumFinEquiv.symm j) := by
  ext y
  simp only [BiData.mem_sub, AddSubgroup.mem_pi, Set.mem_univ, true_implies, famBi_get₁,
    famBi_get₂]
  constructor
  · rintro ⟨hl, hr⟩ j
    rw [← famE_symm_apply P f g y j]
    rcases finSumFinEquiv.symm j with i | i
    · rw [h₁]; exact hl i
    · rw [h₂]; exact hr i
  · intro h
    have : ∀ z, (famE P f g).symm y z ∈ N z := by
      intro z
      obtain ⟨j, rfl⟩ := finSumFinEquiv.symm.surjective z
      rw [famE_symm_apply]
      exact h j
    exact ⟨fun i => h₁ i ▸ this (Sum.inl i), fun i => h₂ i ▸ this (Sum.inr i)⟩

/-- Componentwise maps commute with the projections of `famBi`. -/
theorem famBi_get_map (A : ∀ x, P x → P x)
    (y z : ∀ j : Fin (a + b), P (Sum.elim f g (finSumFinEquiv.symm j)))
    (hz : ∀ j, z j = A _ (y j)) :
    (famBi P f g).get₁ z = (fun i => A _ ((famBi P f g).get₁ y i)) ∧
      (famBi P f g).get₂ z = (fun i => A _ ((famBi P f g).get₂ y i)) := by
  have e : z = famE P f g (fun w => A _ ((famE P f g).symm y w)) := by
    funext j
    rw [hz, famE_apply, famE_symm_apply]
  subst e
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;>
    simp only [famBi_get₁, famBi_get₂, AddEquiv.symm_apply_apply] <;> rfl

end Fam

end GroupIso.W11Cogen
