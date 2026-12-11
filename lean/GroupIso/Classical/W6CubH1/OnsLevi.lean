import GroupIso.Classical.W6CubH1.Tensor
import GroupIso.Prelim.RestrictionAverage
import GroupIso.Classical.CharTwo.OrthH1

/-!
# Cohomology of a Levi factor `L₀ × S` (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. In nonsplit type the Levi subgroup of the parabolic is `L ≅ GL(m, K) × S`,
`S = SO(Z)` of odd order (`tensor:omega-cubic-cohomology`); the paper diagonalizes `S` and uses its nontrivial
characters: "With two such factors and one `Z` factor, its nontrivial `S`-character kills
cohomology" (`tensor:omega-cubic-cohomology`). Here this is done without extending scalars:

* `kill_h0`, `kill_h1`, `kill_h2`: if a central element `z` acts by `ρ(z)` with `ρ(z) - 1`
  bijective, then `H^0`, `H^1` and `H^2` vanish (a nontrivial character of the central factor `S`);
* `infl_h1`: for `L = L₀ × S`, `H^1(L, M) = 0` once `H^1(L₀, M) = 0` and `M^{L₀} = 0`;
* `infl_h1_triv`: for `L₀` acting trivially, `H^1(L, M) = 0` from `H^1(L₀, M) = 0` and
  `H^1(S, M) = 0`; `h1_of_card`: `H^1(S, M) = 0` when `|S|` is invertible
  (`group:restriction-average` for the trivial subgroup);
* `infl_h2`: `H^2(L, M) = 0` from `H^2(L₀, M) = 0` when `|S|` is invertible
  (`group:restriction-average`, for the subgroup `L₀ × 1` of index `|S|`);
* `res_h0`: invariants vanish if they vanish for a subgroup.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical
open scoped TensorProduct

section Kill

variable {K L V : Type} [Field K] [Group L] [AddCommGroup V] [Module K V]

/-- Invariants vanish if some element acts without fixed vectors. -/
theorem kill_h0 (ρ : Representation K L V) (z : L) (hz : Function.Injective (ρ z - (1 : V →ₗ[K] V))) :
    H0Zero ρ := by
  intro x _ hx
  have := hx z
  rw [AddSubgroup.mem_bot] at this ⊢
  apply hz
  simpa using this

/-- Invariants vanish if they vanish for the restriction along a homomorphism. -/
theorem res_h0 {L' : Type} [Group L'] (ρ : Representation K L V) (f : L' →* L)
    (h : H0Zero (ρ.comp f)) : H0Zero ρ :=
  fun x hx hfix => h x hx fun g => hfix (f g)

/-- **A central element without fixed vectors kills `H^1`**: `(ρ(z) - 1) c(g) = (ρ(g) - 1) c(z)`
by the cocycle identity for `z g = g z`, so `c` is the coboundary of `(ρ(z) - 1)⁻¹ c(z)`. -/
theorem kill_h1 (ρ : Representation K L V) (z : L) (hc : ∀ g, z * g = g * z)
    (hz : Function.Bijective (ρ z - (1 : V →ₗ[K] V))) : H1Zero ρ := by
  intro c _ hcoc
  have hc' : ∀ g h, c (g * h) = c g + ρ g (c h) := fun g h => by
    have := hcoc g h
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  set E := LinearEquiv.ofBijective (ρ z - (1 : V →ₗ[K] V)) hz
  have hE : ∀ x, E x = ρ z x - x := fun x => rfl
  have hcomm : ∀ g x, E (ρ g x) = ρ g (E x) := fun g x => by
    rw [hE, hE, map_sub, ← mul_apply_eq_comp (ρ z), ← mul_apply_eq_comp (ρ g), ← map_mul,
      ← map_mul, hc]
  have hcommi : ∀ g x, E.symm (ρ g x) = ρ g (E.symm x) := fun g x => by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply, hcomm, LinearEquiv.apply_symm_apply]
  refine ⟨E.symm (c z), AddSubgroup.mem_top _, fun g => ?_⟩
  rw [AddSubgroup.mem_bot, ← hcommi, ← map_sub, sub_eq_zero]
  apply E.injective
  rw [LinearEquiv.apply_symm_apply, hE]
  have h1 := hc' z g
  have h2 := hc' g z
  rw [hc g] at h1
  rw [h1] at h2
  rw [show ρ g (c z) - c z = (c g + ρ g (c z)) - c z - c g by abel, ← h2]
  abel

/-- **A central element without fixed vectors kills `H^2`**: for a `2`-cocycle `f`,
`(1 - ρ(z)) f = δb` with `b(g) = f(g, z) - f(z, g)`. -/
theorem kill_h2 (ρ : Representation K L V) (z : L) (hc : ∀ g, z * g = g * z)
    (hz : Function.Bijective (ρ z - (1 : V →ₗ[K] V))) : H2Zero ρ := by
  intro f _ hcoc
  have hf : ∀ g h l, ρ g (f h l) - f (g * h) l + f g (h * l) - f g h = 0 := fun g h l => by
    have := hcoc g h l
    rwa [AddSubgroup.mem_bot] at this
  set E := LinearEquiv.ofBijective (ρ z - (1 : V →ₗ[K] V)) hz
  have hE : ∀ x, E x = ρ z x - x := fun x => rfl
  have hcomm : ∀ g x, E (ρ g x) = ρ g (E x) := fun g x => by
    rw [hE, hE, map_sub, ← mul_apply_eq_comp (ρ z), ← mul_apply_eq_comp (ρ g), ← map_mul,
      ← map_mul, hc]
  have hcommi : ∀ g x, E.symm (ρ g x) = ρ g (E.symm x) := fun g x => by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply, hcomm, LinearEquiv.apply_symm_apply]
  set b : L → V := fun g => f g z - f z g with hb
  -- `δb = (1 - ρ z) f`
  have key : ∀ g h, ρ g (b h) - b (g * h) + b g = f g h - ρ z (f g h) := by
    intro g h
    have e1 := hf g h z
    have e2 := hf g z h
    have e3 := hf z g h
    rw [← hc h] at e1
    rw [hc g] at e3
    simp only [hb, map_sub]
    linear_combination (norm := abel) e1 - e2 + e3
  refine ⟨fun g => -E.symm (b g), fun _ => AddSubgroup.mem_top _, fun g h => ?_⟩
  rw [AddSubgroup.mem_bot]
  have e : ρ g (E.symm (b h)) - E.symm (b (g * h)) + E.symm (b g) = -f g h := by
    rw [← hcommi, ← map_sub, ← map_add, key g h]
    apply E.injective
    rw [LinearEquiv.apply_symm_apply, map_neg, hE]
    abel
  simp only [map_neg]
  rw [show f g h - (-(ρ g) (E.symm (b h)) - -E.symm (b (g * h)) + -E.symm (b g)) =
    f g h + (ρ g (E.symm (b h)) - E.symm (b (g * h)) + E.symm (b g)) by abel, e]
  abel

end Kill

section Prod

variable {K L₀ S V : Type} [Field K] [Group L₀] [Group S] [AddCommGroup V] [Module K V]

/-- **Inflation from `L₀`**: for `L = L₀ × S`, `H^1(L, M) = 0` if `H^1(L₀, M) = 0` and
`M^{L₀} = 0`: after normalizing on `L₀`, `c(1, s)` is `L₀`-fixed since `(1, s)` and `(A, 1)`
commute. -/
theorem infl_h1 (ρ : Representation K (L₀ × S) V) (h1 : H1Zero (ρ.comp (MonoidHom.inl L₀ S)))
    (h0 : H0Zero (ρ.comp (MonoidHom.inl L₀ S))) : H1Zero ρ := by
  intro c _ hcoc
  have hc' : ∀ g h, c (g * h) = c g + ρ g (c h) := fun g h => by
    have := hcoc g h
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  obtain ⟨b, -, hb⟩ := h1 (fun A => c (A, 1)) (fun _ => AddSubgroup.mem_top _) fun A B => by
    rw [AddSubgroup.mem_bot, sub_eq_zero]
    exact (congrArg c (by simp)).trans (hc' (A, 1) (B, 1))
  have hb' : ∀ A, c (A, 1) = ρ (A, 1) b - b := fun A => by
    have := hb A
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  set c' : L₀ × S → V := fun g => c g - (ρ g b - b) with hc'def
  have hc'c : ∀ g h, c' (g * h) = c' g + ρ g (c' h) := fun g h => by
    simp only [hc'def, hc' g h, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc'A : ∀ A, c' (A, 1) = 0 := fun A => by simp [hc'def, hb' A]
  have hc'S : ∀ s, c' (1, s) = 0 := by
    intro s
    have hfix : ∀ A, ρ (A, 1) (c' (1, s)) = c' (1, s) := by
      intro A
      have e1 := hc'c (A, 1) (1, s)
      have e2 := hc'c (1, s) (A, 1)
      rw [hc'A, zero_add] at e1
      rw [hc'A, map_zero, add_zero] at e2
      rw [← e1, ← e2]
      congr 1
      simp
    have := h0 (c' (1, s)) (AddSubgroup.mem_top _) fun A => by
      rw [AddSubgroup.mem_bot, sub_eq_zero]
      exact hfix A
    rwa [AddSubgroup.mem_bot] at this
  refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
  rw [AddSubgroup.mem_bot]
  have e := hc'c (g.1, 1) (1, g.2)
  rw [hc'A, hc'S, map_zero, add_zero] at e
  have : ((g.1, 1) * (1, g.2) : L₀ × S) = g := by simp
  rw [this] at e
  exact e

/-- **Inflation with `L₀` acting trivially**: `H^1(L, M) = 0` from `H^1(L₀, M) = 0` and
`H^1(S, M) = 0`. -/
theorem infl_h1_triv (ρ : Representation K (L₀ × S) V) (htriv : ∀ A, ρ (A, 1) = 1)
    (h1 : H1Zero (ρ.comp (MonoidHom.inl L₀ S))) (h1S : H1Zero (ρ.comp (MonoidHom.inr L₀ S))) :
    H1Zero ρ := by
  intro c _ hcoc
  have hc' : ∀ g h, c (g * h) = c g + ρ g (c h) := fun g h => by
    have := hcoc g h
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  have hcA : ∀ A, c (A, 1) = 0 := by
    obtain ⟨b, -, hb⟩ := h1 (fun A => c (A, 1)) (fun _ => AddSubgroup.mem_top _) fun A B => by
      rw [AddSubgroup.mem_bot, sub_eq_zero]
      exact (congrArg c (by simp)).trans (hc' (A, 1) (B, 1))
    intro A
    have := hb A
    rw [AddSubgroup.mem_bot, sub_eq_zero] at this
    rw [this]
    change ρ (A, 1) b - b = 0
    rw [htriv, one_apply_eq_self, sub_self]
  obtain ⟨b, -, hb⟩ := h1S (fun s => c (1, s)) (fun _ => AddSubgroup.mem_top _) fun s t => by
    rw [AddSubgroup.mem_bot, sub_eq_zero]
    exact (congrArg c (by simp)).trans (hc' (1, s) (1, t))
  refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
  rw [AddSubgroup.mem_bot]
  have e := hc' (g.1, 1) (1, g.2)
  rw [hcA, zero_add, htriv, one_apply_eq_self] at e
  have : ((g.1, 1) * (1, g.2) : L₀ × S) = g := by simp
  rw [this] at e
  have hb2 := hb g.2
  rw [AddSubgroup.mem_bot, sub_eq_zero] at hb2
  rw [e]
  change c (1, g.2) - (ρ g b - b) = 0
  rw [hb2]
  change ρ (1, g.2) b - b - (ρ g b - b) = 0
  have : g = (g.1, 1) * (1, g.2) := by simp
  rw [this, map_mul, mul_apply_eq_comp, htriv, one_apply_eq_self]
  simp

variable [Finite S]

/-- **`H^1` of a group of invertible order vanishes** (`group:restriction-average` for the trivial
subgroup). -/
theorem h1_of_card (ρ : Representation K S V) (hS : IsUnit (Nat.card S : K)) : H1Zero ρ := by
  refine h1Zero_of_subgroup_index ρ ⊥ ?_ ?_
  · rw [Subgroup.index_bot]
    exact hS.ne_zero
  · intro c _ hcoc
    refine ⟨0, AddSubgroup.mem_top _, fun g => ?_⟩
    obtain rfl : g = 1 := Subsingleton.elim _ _
    have := hcoc 1 1
    rw [AddSubgroup.mem_bot] at this ⊢
    simp only [mul_one, map_one, one_apply_eq_self] at this
    have h1 : c 1 = 0 := by
      have := congrArg (fun x => -x) this
      simp only [neg_zero] at this
      rw [← this]
      abel
    simp [h1]

/-- **Inflation of `H^2` from `L₀`** when `|S|` is invertible (`group:restriction-average`, for `L₀ × 1` of index `|S|`). -/
theorem infl_h2 (hS : IsUnit (Nat.card S : K)) (ρ : Representation K (L₀ × S) V)
    (h : H2Zero (ρ.comp (MonoidHom.inl L₀ S))) : H2Zero ρ := by
  classical
  let _ : DistribMulAction (L₀ × S) V :=
    { smul := fun g x => ρ g x
      one_smul := fun x => by change ρ 1 x = x; simp
      mul_smul := fun g h x => by change ρ (g * h) x = ρ g (ρ h x); simp
      smul_zero := fun g => map_zero (ρ g)
      smul_add := fun g x y => map_add (ρ g) x y }
  have hsm : ∀ (g : L₀ × S) (x : V), g • x = ρ g x := fun _ _ => rfl
  have : SMulCommClass (L₀ × S) K V := ⟨fun g c x => by rw [hsm, hsm, map_smul]⟩
  set T : Subgroup (L₀ × S) := (⊤ : Subgroup L₀).prod ⊥
  have hidx : T.index = Nat.card S := by
    rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, one_mul]
  have hfin : T.FiniteIndex := ⟨by rw [hidx]; exact Nat.card_pos.ne'⟩
  intro f _ hcoc
  have hf : ∀ g h l, ρ g (f h l) - f (g * h) l + f g (h * l) - f g h = 0 := fun g h l => by
    have := hcoc g h l
    rwa [AddSubgroup.mem_bot] at this
  set F : (L₀ × S) × (L₀ × S) → V := fun x => f x.1 x.2
  have hF : groupCohomology.IsCocycle₂ F := fun g h l => by
    simp only [F, hsm]
    have := hf g h l
    linear_combination (norm := abel) -this
  have hres : groupCohomology.IsCoboundary₂ fun x : T × T => F (x.1, x.2) := by
    obtain ⟨b, -, hb⟩ := h (fun A B => f (A, 1) (B, 1)) (fun _ _ => AddSubgroup.mem_top _)
      fun A B C => by
        rw [AddSubgroup.mem_bot]
        have := hf (A, 1) (B, 1) (C, 1)
        simpa using this
    refine ⟨fun t => b (t : L₀ × S).1, fun s t => ?_⟩
    have hs : ((s : L₀ × S)) = ((s : L₀ × S).1, 1) := Prod.ext rfl (s.2.2)
    have ht : ((t : L₀ × S)) = ((t : L₀ × S).1, 1) := Prod.ext rfl (t.2.2)
    have := hb (s : L₀ × S).1 (t : L₀ × S).1
    rw [AddSubgroup.mem_bot, sub_eq_zero] at this
    change ρ (s : L₀ × S) (b (t : L₀ × S).1) - b ((s : L₀ × S) * (t : L₀ × S)).1 +
      b (s : L₀ × S).1 = f (s : L₀ × S) (t : L₀ × S)
    conv_rhs => rw [hs, ht, this]
    conv_lhs => rw [hs]
    rfl
  obtain ⟨x, hx⟩ := restriction_average_two_of_isUnit (k := K) T (by rw [hidx]; exact hS) hF hres
  refine ⟨x, fun _ => AddSubgroup.mem_top _, fun g h => ?_⟩
  rw [AddSubgroup.mem_bot, sub_eq_zero]
  exact (hx g h).symm

end Prod

end GroupIso.W6CubH1
