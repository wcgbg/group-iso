import GroupIso.Classical.Basic
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Order.Preorder.Finite

/-!
# A simplicity criterion over the prime field (helper for `family:odd-image`)

`family:odd-image` (the coefficient fields of `family:odd-image`). Let `D` act additively on `W`,
commuting with the scalars of a field `K`, and let `P < N` be invariant. Suppose that

* the `S`-span of the action (`S ⊆ K` a set of scalars closed under multiplication) moves every
  `x ∈ N \ P` to every `y ∈ N` modulo `P` (`htrans`; for an absolutely irreducible `N/P` this is
  the action of the full matrix algebra over the defining field);
* there is a `K`-linear map `B` with `B v ∈ N \ P` for some `v ∈ N` such that every scalar
  multiple `c • B`, `c ∈ S`, agrees on `N` modulo `P` with an element of the prime-field
  enveloping algebra `envFp ρ` (`he`; in the application `B X = N X N` for a root element
  `1 + s N`).

Then every invariant additive subgroup between `P` and `N` is `P` or `N`, so `N/P` is simple over
`F_p` (`simple_crit`). The proof writes the rank-one map `x ↦ y` as `ψ ∘ B ∘ φ` with `φ`, `ψ` in
the `S`-span and moves the scalars onto `B`. This replaces the paper's trace computation of the
coefficient field by a root element of the group.

Also: `exists_compl_le` (complements of additive subgroups inside a subgroup of a group of
exponent `p`), `isInv_sup`, and `two_ne_zero'` (odd characteristic).

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

open GroupIso.Classical

section Crit

variable {D W K : Type*} [Group D] [AddCommGroup W] [Field K] [Module K W]

/-- Elements of the prime-field enveloping algebra preserve invariant additive subgroups. -/
theorem envFp_apply_mem (ρ : Representation ℤ D W) {X : AddSubgroup W} (hX : IsInv ρ X)
    {e : Module.End ℤ W} (he : e ∈ envFp ρ) {x : W} (hx : x ∈ X) : e x ∈ X := by
  induction he using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact hX g x hx
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | neg a _ ha => simpa using neg_mem ha

/-- `ρ(g₁) - ρ(g₂) - ρ(g₃) + ρ(1)` lies in the prime-field enveloping algebra. -/
theorem four_mem_envFp (ρ : Representation ℤ D W) (g₁ g₂ g₃ : D) :
    ρ g₁ - ρ g₂ - ρ g₃ + 1 ∈ envFp ρ := by
  have h : ∀ g, ρ g ∈ envFp ρ := fun g => AddSubgroup.subset_closure ⟨g, rfl⟩
  have h1 : (1 : Module.End ℤ W) ∈ envFp ρ := by
    rw [← map_one ρ]; exact h 1
  exact add_mem (sub_mem (sub_mem (h g₁) (h g₂)) (h g₃)) h1

/-- **The simplicity criterion** (`family:odd-image`, with a root element in place of the trace
computation). See the module docstring. -/
theorem simple_crit (ρ : Representation ℤ D W) (S : Set K) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hρ : ∀ g (c : K) (x : W), ρ g (c • x) = c • ρ g x)
    {N P : AddSubgroup W} (hN : IsInv ρ N) (hP : IsInv ρ P) (hPS : ∀ c ∈ S, ∀ x ∈ P, c • x ∈ P)
    (htrans : ∀ x ∈ N, x ∉ P → ∀ y ∈ N, ∃ c : D →₀ K, (∀ g, c g ∈ S) ∧
      (c.sum fun g a => a • ρ g x) - y ∈ P)
    (B : W →+ W) (hB : ∀ (c : K) (x : W), B (c • x) = c • B x) (hBP : ∀ x ∈ P, B x ∈ P)
    {v : W} (hv : v ∈ N) (hBvN : B v ∈ N) (hBv : B v ∉ P)
    (he : ∀ c ∈ S, ∃ e ∈ envFp ρ, ∀ x ∈ N, e x - c • B x ∈ P)
    (X : AddSubgroup W) (hPX : P ≤ X) (hXN : X ≤ N) (hX : IsInv ρ X) : X = P ∨ X = N := by
  by_cases hXP : X ≤ P
  · exact Or.inl (le_antisymm hXP hPX)
  right
  refine le_antisymm hXN fun y hy => ?_
  obtain ⟨x, hxX, hxP⟩ := IsConcreteLE.not_le_iff_exists.1 hXP
  obtain ⟨c, hcS, hc⟩ := htrans x (hXN hxX) hxP v hv
  obtain ⟨d, hdS, hd⟩ := htrans (B v) hBvN hBv y hy
  set φx := c.sum fun g a => a • ρ g x
  -- each scalar multiple of `ρ h ∘ B ∘ ρ g` maps `x` into `X`
  have hterm : ∀ (h g : D) (a : K), a ∈ S → a • ρ h (B (ρ g x)) ∈ X := by
    intro h g a ha
    obtain ⟨e, heρ, hee⟩ := he a ha
    have h1 := hee (ρ g x) (hN g x (hXN hxX))
    have e1 : a • ρ h (B (ρ g x)) =
        ρ h (e (ρ g x)) - ρ h (e (ρ g x) - a • B (ρ g x)) := by
      rw [map_sub, sub_sub_cancel, hρ]
    rw [e1]
    exact sub_mem (hX h _ (envFp_apply_mem ρ hX heρ (hX g x hxX))) (hPX (hP h _ h1))
  have hBφ : ∀ h : D, ρ h (B φx) = c.sum fun g a => a • ρ h (B (ρ g x)) := by
    intro h
    simp only [φx, map_finsuppSum, hB, hρ]
  have hT : (d.sum fun h b => b • ρ h (B φx)) ∈ X := by
    refine sum_mem fun h _ => ?_
    simp only
    rw [hBφ h, Finsupp.smul_sum]
    refine sum_mem fun g _ => ?_
    simp only
    rw [smul_smul]
    exact hterm h g _ (hS _ (hdS h) _ (hcS g))
  have hT' : (d.sum fun h b => b • ρ h (B φx)) - (d.sum fun h b => b • ρ h (B v)) ∈ P := by
    rw [← Finsupp.sum_sub]
    refine sum_mem fun h _ => ?_
    simp only
    rw [← smul_sub, ← map_sub, ← map_sub]
    exact hPS _ (hdS h) _ (hP h _ (hBP _ hc))
  have e2 : y = (d.sum fun h b => b • ρ h (B φx)) -
      ((d.sum fun h b => b • ρ h (B φx)) - (d.sum fun h b => b • ρ h (B v))) -
      ((d.sum fun h b => b • ρ h (B v)) - y) := by abel
  rw [e2]
  exact sub_mem (sub_mem hT (hPX hT')) (hPX hd)

end Crit

section Lattice

/-- **Complements in a finite elementary abelian `p`-group**: every additive subgroup `X ≤ T`
has a complement `Y ≤ T` (`Y ⊓ X = ⊥`, `Y ⊔ X = T`). Take `Y ≤ T` maximal with `Y ⊓ X = ⊥`; if
`t ∈ T \ (Y ⊔ X)`, then `Y + ℤ t` still meets `X` trivially, since `k t ∈ Y ⊔ X` forces `p ∣ k`. -/
theorem exists_compl_le {W : Type*} [AddCommGroup W] [Finite W] {p : ℕ} [Fact p.Prime]
    (hW : ∀ x : W, p • x = 0) {X T : AddSubgroup W} (hXT : X ≤ T) :
    ∃ Y : AddSubgroup W, Y ≤ T ∧ Y ⊓ X = ⊥ ∧ Y ⊔ X = T := by
  obtain ⟨Y, ⟨hYT, hYX⟩, hmax⟩ := Set.Finite.exists_maximal
    (s := {Y : AddSubgroup W | Y ≤ T ∧ Y ⊓ X = ⊥}) (Set.toFinite _) ⟨⊥, bot_le, bot_inf_eq _⟩
  refine ⟨Y, hYT, hYX, le_antisymm (sup_le hYT hXT) fun t ht => ?_⟩
  by_contra htYX
  set Y' := Y ⊔ AddSubgroup.zmultiples t
  have hY'X : Y' ⊓ X = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzY', hzX⟩
    obtain ⟨y, hy, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hzY'
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
    have hkt : k • t ∈ Y ⊔ X := by
      have : k • t = (y + k • t) - y := by abel
      rw [this]
      exact sub_mem (AddSubgroup.mem_sup_right hzX) (AddSubgroup.mem_sup_left hy)
    by_cases hpk : (p : ℤ) ∣ k
    · obtain ⟨m, rfl⟩ := hpk
      have h0 : (↑p * m) • t = 0 := by rw [mul_comm, mul_zsmul, natCast_zsmul, hW, zsmul_zero]
      rw [h0, add_zero] at hzX ⊢
      have : y ∈ Y ⊓ X := ⟨hy, hzX⟩
      rwa [hYX] at this
    · exfalso
      apply htYX
      have hnd : ¬p ∣ k.natAbs := fun h => hpk (Int.natCast_dvd.2 h)
      have hcop : IsCoprime k (p : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
        exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hnd).symm
      obtain ⟨a, b, hab⟩ := hcop
      have e : t = a • (k • t) + b • ((p : ℤ) • t) := by
        rw [smul_smul, smul_smul, ← add_smul, hab, one_smul]
      rw [e, natCast_zsmul, hW, zsmul_zero, add_zero]
      exact zsmul_mem hkt a
  have hle : Y ≤ Y' := le_sup_left
  have := hmax ⟨sup_le hYT ((AddSubgroup.zmultiples_le).2 ht), hY'X⟩ hle
  exact htYX (AddSubgroup.mem_sup_left (this (AddSubgroup.mem_sup_right
    (AddSubgroup.mem_zmultiples t))))

variable {D W : Type*} [Group D] [AddCommGroup W]

/-- A sum of invariant additive subgroups is invariant. -/
theorem isInv_sup {k : Type*} [CommRing k] [Module k W] (ρ : Representation k D W)
    {A B : AddSubgroup W} (hA : IsInv ρ A) (hB : IsInv ρ B) : IsInv ρ (A ⊔ B) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx
  rw [map_add]
  exact AddSubgroup.add_mem_sup (hA g a ha) (hB g b hb)

/-- An intersection of invariant additive subgroups is invariant. -/
theorem isInv_inf {k : Type*} [CommRing k] [Module k W] (ρ : Representation k D W)
    {A B : AddSubgroup W} (hA : IsInv ρ A) (hB : IsInv ρ B) : IsInv ρ (A ⊓ B) :=
  fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩

end Lattice

/-- `2 ≠ 0` in odd characteristic. -/
theorem two_ne_zero' {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this)

end GroupIso.Classical.P6bOddImg
