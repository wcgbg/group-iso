import GroupIso.Classical.Alg.Defs

/-!
# Finite powers of subquotients

The cogenerator `C` of `family:representation-reduction` is used through its powers `C^s`
(`family:cogenerator`: `ι = (f_1, …, f_s) : Q → C^s`). This file sets up the
bookkeeping for powers abstractly: `PowData s W W'` says that `W'` is the `s`-th power of `W`,
through projections `get k` and injections `put k`. For a subgroup `N ≤ W`, `PowData.sub N ≤ W'` is its
power `N^s`. Invariance, equivariant maps, isomorphisms of subquotients and the vanishing of `H^1`
pass to powers (`isInv`, `mapsAdd`, `isoAdd`, `isoVia`, `h1`).
-/

namespace GroupIso.Classical.W3Cogen

open GroupIso.Classical

/-- `W'` is the `s`-th power of `W`: projections `get k` and injections `put k` with
`get k ∘ put l = δ_{kl}` and `Σ_k put k ∘ get k = id`. -/
structure PowData (s : ℕ) (W W' : Type*) [AddCommGroup W] [AddCommGroup W'] where
  get : Fin s → W' →+ W
  put : Fin s → W →+ W'
  get_put : ∀ k l x, get k (put l x) = if k = l then x else 0
  sum_put_get : ∀ y, ∑ k, put k (get k y) = y

namespace PowData

variable {s : ℕ} {W W' : Type*} [AddCommGroup W] [AddCommGroup W'] (P : PowData s W W')

theorem ext_get {y y' : W'} (h : ∀ k, P.get k y = P.get k y') : y = y' := by
  rw [← P.sum_put_get y, ← P.sum_put_get y']
  simp only [h]

theorem get_sum_put (x : Fin s → W) (k : Fin s) : P.get k (∑ l, P.put l (x l)) = x k := by
  rw [map_sum]
  simp [P.get_put]

/-- The power `N^s ≤ W'` of a subgroup `N ≤ W`. -/
def sub (N : AddSubgroup W) : AddSubgroup W' := ⨅ k, N.comap (P.get k)

variable {P}

theorem mem_sub {N : AddSubgroup W} {y : W'} : y ∈ P.sub N ↔ ∀ k, P.get k y ∈ N := by
  simp [sub, AddSubgroup.mem_iInf]

theorem put_mem_sub {N : AddSubgroup W} (k : Fin s) {x : W} (hx : x ∈ N) :
    P.put k x ∈ P.sub N := by
  rw [mem_sub]
  intro l
  rw [P.get_put]
  split_ifs
  · exact hx
  · exact zero_mem _

theorem sum_put_mem_sub {N : AddSubgroup W} {x : Fin s → W} (hx : ∀ k, x k ∈ N) :
    ∑ k, P.put k (x k) ∈ P.sub N :=
  sum_mem fun k _ => put_mem_sub k (hx k)

variable (P)

theorem sub_mono {N M : AddSubgroup W} (h : N ≤ M) : P.sub N ≤ P.sub M :=
  fun _ hy => mem_sub.2 fun k => h (mem_sub.1 hy k)

theorem sub_top : P.sub (⊤ : AddSubgroup W) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_sub.2 fun _ => AddSubgroup.mem_top _

theorem sub_inf (N M : AddSubgroup W) : P.sub (N ⊓ M) = P.sub N ⊓ P.sub M := by
  ext y
  simp only [AddSubgroup.mem_inf, mem_sub]
  exact ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.1 k, h.2 k⟩⟩

theorem sub_sup (N M : AddSubgroup W) : P.sub (N ⊔ M) = P.sub N ⊔ P.sub M := by
  refine le_antisymm (fun y hy => ?_) (sup_le (P.sub_mono le_sup_left) (P.sub_mono le_sup_right))
  have : ∀ k, ∃ a ∈ N, ∃ b ∈ M, a + b = P.get k y := fun k =>
    AddSubgroup.mem_sup.1 (mem_sub.1 hy k)
  choose a ha b hb hab using this
  have e : y = ∑ k, P.put k (a k) + ∑ k, P.put k (b k) := by
    refine P.ext_get fun k => ?_
    rw [map_add, P.get_sum_put, P.get_sum_put, hab]
  rw [e]
  exact AddSubgroup.add_mem_sup (sum_put_mem_sub ha) (sum_put_mem_sub hb)

/-! ### Compatible representations -/

variable {G : Type*} [Group G]

/-- `ρ'` acts on `W'` as `ρ` on every factor. -/
def IsRep (ρ : Representation ℤ G W) (ρ' : Representation ℤ G W') : Prop :=
  ∀ g k y, P.get k (ρ' g y) = ρ g (P.get k y)

variable {P}

theorem put_rep {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'} (h : P.IsRep ρ ρ')
    (g : G) (k : Fin s) (x : W) : ρ' g (P.put k x) = P.put k (ρ g x) :=
  P.ext_get fun l => by
    rw [h, P.get_put, P.get_put]
    split_ifs <;> simp

theorem isInv {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'} (h : P.IsRep ρ ρ')
    {N : AddSubgroup W} (hN : IsInv ρ N) : IsInv ρ' (P.sub N) :=
  fun g _ hy => mem_sub.2 fun k => by rw [h]; exact hN g _ (mem_sub.1 hy k)

theorem sub_le_fixedSub {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    (h : P.IsRep ρ ρ') : P.sub (fixedSub ρ) ≤ fixedSub ρ' := by
  intro y hy g
  refine P.ext_get fun k => ?_
  rw [h]
  exact mem_sub.1 hy k g

/-- `H^1` vanishing passes to powers. -/
theorem h1 {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'} (h : P.IsRep ρ ρ')
    {N Q : AddSubgroup W} (hH : H1QuotZero ρ N Q) : H1QuotZero ρ' (P.sub N) (P.sub Q) := by
  intro c hcN hc
  have : ∀ k, ∃ b ∈ N, ∀ g, P.get k (c g) - (ρ g b - b) ∈ Q := fun k =>
    hH (fun g => P.get k (c g)) (fun g => mem_sub.1 (hcN g) k) (fun g g' => by
      have := mem_sub.1 (hc g g') k
      rwa [map_sub, map_add, h] at this)
  choose b hbN hb using this
  refine ⟨∑ k, P.put k (b k), sum_put_mem_sub hbN, fun g => mem_sub.2 fun k => ?_⟩
  rw [map_sub, map_sub, h, P.get_sum_put]
  exact hb k g

variable {W₂ W₂' : Type*} [AddCommGroup W₂] [AddCommGroup W₂'] {P₂ : PowData s W₂ W₂'}

/-- Equivariant maps of subquotients pass to powers. -/
theorem mapsAdd {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {ρ₂ : Representation ℤ G W₂} {ρ₂' : Representation ℤ G W₂'} (h : P.IsRep ρ ρ')
    (h₂ : P₂.IsRep ρ₂ ρ₂') {N Q : AddSubgroup W} {N₂ Q₂ : AddSubgroup W₂} {f : W →+ W₂}
    {f' : W' →+ W₂'} (hf : ∀ k y, P₂.get k (f' y) = f (P.get k y))
    (hm : MapsAdd ρ N Q ρ₂ N₂ Q₂ f) :
    MapsAdd ρ' (P.sub N) (P.sub Q) ρ₂' (P₂.sub N₂) (P₂.sub Q₂) f' := by
  refine ⟨fun y hy => mem_sub.2 fun k => ?_, fun y hy => mem_sub.2 fun k => ?_,
    fun g y hy => mem_sub.2 fun k => ?_⟩
  · rw [hf]; exact hm.1 _ (mem_sub.1 hy k)
  · rw [hf]; exact hm.2.1 _ (mem_sub.1 hy k)
  · rw [map_sub, hf, h₂, hf, h]
    exact hm.2.2 g _ (mem_sub.1 hy k)

/-- Isomorphisms of subquotients given by an explicit additive function pass to powers. -/
theorem isoVia {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {ρ₂ : Representation ℤ G W₂} {ρ₂' : Representation ℤ G W₂'} (h : P.IsRep ρ ρ')
    (h₂ : P₂.IsRep ρ₂ ρ₂') {N Q : AddSubgroup W} {N₂ Q₂ : AddSubgroup W₂} {f : W → W₂}
    {f' : W' → W₂'} (hf : ∀ k y, P₂.get k (f' y) = f (P.get k y))
    (hi : IsoVia ρ N Q ρ₂ N₂ Q₂ f) :
    IsoVia ρ' (P.sub N) (P.sub Q) ρ₂' (P₂.sub N₂) (P₂.sub Q₂) f' := by
  obtain ⟨hadd, hN, hQ, he, hinj, hsurj⟩ := hi
  refine ⟨fun x y => P₂.ext_get fun k => ?_, fun y hy => mem_sub.2 fun k => ?_,
    fun y hy => mem_sub.2 fun k => ?_, fun g y hy => mem_sub.2 fun k => ?_,
    fun y hy hfy => mem_sub.2 fun k => ?_, fun y hy => ?_⟩
  · rw [map_add, hf, hf, hf, map_add, hadd]
  · rw [hf]; exact hN _ (mem_sub.1 hy k)
  · rw [hf]; exact hQ _ (mem_sub.1 hy k)
  · rw [map_sub, hf, h₂, hf, h]
    exact he g _ (mem_sub.1 hy k)
  · exact hinj _ (mem_sub.1 hy k) (by rw [← hf]; exact mem_sub.1 hfy k)
  · have : ∀ k, ∃ x ∈ N, f x - P₂.get k y ∈ Q₂ := fun k => hsurj _ (mem_sub.1 hy k)
    choose x hx hxy using this
    refine ⟨∑ k, P.put k (x k), sum_put_mem_sub hx, mem_sub.2 fun k => ?_⟩
    rw [map_sub, hf, P.get_sum_put]
    exact hxy k

/-- Isomorphisms of subquotients pass to powers. -/
theorem isoAdd {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {ρ₂ : Representation ℤ G W₂} {ρ₂' : Representation ℤ G W₂'} (h : P.IsRep ρ ρ')
    (h₂ : P₂.IsRep ρ₂ ρ₂') {N Q : AddSubgroup W} {N₂ Q₂ : AddSubgroup W₂}
    (hi : IsoAdd ρ N Q ρ₂ N₂ Q₂) :
    IsoAdd ρ' (P.sub N) (P.sub Q) ρ₂' (P₂.sub N₂) (P₂.sub Q₂) := by
  obtain ⟨f, hm, hinj, hsurj⟩ := hi
  let f' : W' →+ W₂' :=
    { toFun := fun y => ∑ k, P₂.put k (f (P.get k y))
      map_zero' := by simp
      map_add' := fun x y => by simp [Finset.sum_add_distrib] }
  have hf : ∀ k y, P₂.get k (f' y) = f (P.get k y) := fun k y => P₂.get_sum_put _ k
  have hv := isoVia (f := f) (f' := f') h h₂ hf ⟨fun x y => map_add f x y, hm.1, hm.2.1, hm.2.2,
    hinj, hsurj⟩
  exact ⟨f', ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1⟩, hv.2.2.2.2.1, hv.2.2.2.2.2⟩

end PowData

end GroupIso.Classical.W3Cogen
