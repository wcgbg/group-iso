import GroupIso.Classical.Basic

/-!
# Cocycle tools for the characteristic-two lemmas

Elementary facts about first cohomology of subquotients (`H1QuotZero`, `family:cohomology-conventions`) used by
`family:binary-acyclic` (`family:first-cohomology-characteristic-two`), all proved:

* `h1QuotZero_trans`: `H^1` of an extension vanishes when it vanishes on the submodule and the
  quotient (used for the additional `I_0` case).
* `h1QuotZero_of_h2_sub`: the quotient test of `family:cohomology-conventions` inside a submodule `N`.
* `h1QuotZero_of_central_scalar`: a central element acting by a scalar `μ` with `μ - 1` invertible
  kills `H^1` (`family:first-cohomology-characteristic-two`).
* `h1QuotZero_of_perfect_functional`: a perfect group has no nonzero homomorphism to an additive
  group, so `H^1` of a trivial one-dimensional quotient `N/(N ∩ ker f)` vanishes.
* `h1QuotZero_of_linearMap`: transport of `H^1 = 0` along an equivariant surjection `N → W'` with
  kernel `P`.
-/

namespace GroupIso.Classical

section Tools

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- `H^1` of an extension: if `P ≤ P' ≤ N`, `H^1(G, N/P') = 0` and `H^1(G, P'/P) = 0`, then
`H^1(G, N/P) = 0` (project a cocycle to `N/P'`, subtract the coboundary of a primitive, and treat
the remaining `P'`-valued cocycle). -/
theorem h1QuotZero_trans (ρ : Representation k G W) {N P' P : AddSubgroup W} (hPP' : P ≤ P')
    (hP'N : P' ≤ N) (h₁ : H1QuotZero ρ N P') (h₂ : H1QuotZero ρ P' P) : H1QuotZero ρ N P := by
  intro c hcN hc
  obtain ⟨b, hbN, hb⟩ := h₁ c hcN fun g h => hPP' (hc g h)
  obtain ⟨b', hb'P', hb'⟩ := h₂ (fun g => c g - (ρ g b - b)) hb fun g h => by
    have e : c (g * h) - (ρ (g * h) b - b) - (c g - (ρ g b - b) + ρ g (c h - (ρ h b - b))) =
        c (g * h) - (c g + ρ g (c h)) := by
      simp only [map_mul, mul_apply_eq_comp, map_sub]; abel
    rw [e]; exact hc g h
  refine ⟨b + b', N.add_mem hbN (hP'N hb'P'), fun g => ?_⟩
  have e : c g - (ρ g (b + b') - (b + b')) = c g - (ρ g b - b) - (ρ g b' - b') := by
    rw [map_add]; abel
  rw [e]; exact hb' g

/-- The quotient test of `family:cohomology-conventions` inside an invariant submodule: `H^1(G, N) = 0` and
`H^2(G, T) = 0` for `T ≤ N` give `H^1(G, N/T) = 0`. -/
theorem h1QuotZero_of_h2_sub (ρ : Representation k G W) {N T : AddSubgroup W} (hTN : T ≤ N)
    (h1 : H1QuotZero ρ N ⊥) (h2 : H2QuotZero ρ T ⊥) : H1QuotZero ρ N T := by
  intro c hcN hc
  set f : G → G → W := fun g h => c (g * h) - (c g + ρ g (c h)) with hf
  have hcoc : ∀ g h l, ρ g (f h l) - f (g * h) l + f g (h * l) - f g h ∈ (⊥ : AddSubgroup W) := by
    intro g h l
    rw [AddSubgroup.mem_bot]
    simp only [hf, map_sub, map_add, map_mul, mul_apply_eq_comp, mul_assoc]
    abel
  obtain ⟨b, hbT, hb⟩ := h2 f hc hcoc
  have hb' : ∀ g h, f g h = ρ g (b h) - b (g * h) + b g := fun g h => by
    simpa [sub_eq_zero] using hb g h
  have hcoc1 : ∀ g h, (c (g * h) + b (g * h)) - ((c g + b g) + ρ g (c h + b h)) ∈
      (⊥ : AddSubgroup W) := by
    intro g h
    rw [AddSubgroup.mem_bot]
    have := hb' g h
    simp only [hf] at this
    rw [map_add]
    calc c (g * h) + b (g * h) - (c g + b g + (ρ g (c h) + ρ g (b h)))
        = (c (g * h) - (c g + ρ g (c h))) - (ρ g (b h) - b (g * h) + b g) := by abel
      _ = 0 := by rw [this, sub_self]
  obtain ⟨b₀, hb₀N, hb₀⟩ := h1 (fun g => c g + b g) (fun g => N.add_mem (hcN g) (hTN (hbT g)))
    hcoc1
  refine ⟨b₀, hb₀N, fun g => ?_⟩
  have h0 := hb₀ g
  rw [AddSubgroup.mem_bot] at h0
  have : c g - (ρ g b₀ - b₀) = -b g := by
    calc c g - (ρ g b₀ - b₀) = (c g + b g - (ρ g b₀ - b₀)) - b g := by abel
      _ = -b g := by rw [h0, zero_sub]
  rw [this]
  exact T.neg_mem (hbT g)

/-- **Central scalars** (`family:first-cohomology-characteristic-two`). If a central element `s` acts on `N` modulo `P` by
a scalar `μ` with `μ - 1` invertible, and `P ≤ N` are `k`-submodules, then `H^1(G, N/P) = 0`:
comparing `z(sg)` with `z(gs)` gives `(μ - 1) z(g) = (g - 1) z(s)`. -/
theorem h1QuotZero_of_central_scalar (ρ : Representation k G W) {N P : Submodule k W}
    (s : G) (hs : ∀ g, s * g = g * s) (μ : k) (hμ : IsUnit (μ - 1))
    (hsμ : ∀ x ∈ N, ρ s x - μ • x ∈ P) :
    H1QuotZero ρ N.toAddSubgroup P.toAddSubgroup := by
  intro c hcN hc
  obtain ⟨u, hu⟩ := hμ
  refine ⟨(↑u⁻¹ : k) • c s, N.smul_mem _ (hcN s), fun g => ?_⟩
  have h1 := hc s g
  have h2 := hc g s
  have h3 := hsμ (c g) (hcN g)
  rw [hs g] at h1
  have key : (μ - 1) • c g - (ρ g (c s) - c s) ∈ P := by
    have e : (μ - 1) • c g - (ρ g (c s) - c s) =
        (c (g * s) - (c g + ρ g (c s))) - (c (g * s) - (c s + ρ s (c g))) -
          (ρ s (c g) - μ • c g) := by
      simp only [sub_smul, one_smul]; abel
    rw [e]
    exact P.sub_mem (P.sub_mem h2 h1) h3
  have e : c g - (ρ g ((↑u⁻¹ : k) • c s) - (↑u⁻¹ : k) • c s) =
      (↑u⁻¹ : k) • ((μ - 1) • c g - (ρ g (c s) - c s)) := by
    rw [map_smul, smul_sub, smul_smul, ← hu, Units.inv_mul, one_smul, ← smul_sub]
  show _ ∈ P
  rw [e]
  exact P.smul_mem _ key

/-- **Trivial one-dimensional quotients of a perfect group.** If `G` is perfect and `f` is a
`G`-invariant additive functional on `N`, then `H^1(G, N/(N ∩ ker f)) = 0`: composing a cocycle
with `f` gives a homomorphism `G → (A, +)`, which is trivial (`family:trivial-h2`). -/
theorem h1QuotZero_of_perfect_functional {A : Type*} [AddCommGroup A]
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (ρ : Representation k G W) (N : AddSubgroup W)
    (f : W →+ A) (hf : ∀ g, ∀ x ∈ N, f (ρ g x) = f x) :
    H1QuotZero ρ N (N ⊓ f.ker) := by
  intro c hcN hc
  refine ⟨0, N.zero_mem, fun g => ?_⟩
  simp only [map_zero, sub_zero]
  -- `f ∘ c` is a homomorphism to `A`
  let φ : G →* Multiplicative A :=
    { toFun := fun g => Multiplicative.ofAdd (f (c g))
      map_one' := by
        have h := AddMonoidHom.mem_ker.1 (AddSubgroup.mem_inf.1 (hc 1 1)).2
        rw [map_sub, map_add, one_mul, hf 1 _ (hcN 1)] at h
        have : f (c 1) - (f (c 1) + f (c 1)) = -f (c 1) := by abel
        rw [this, neg_eq_zero] at h
        rw [h]; rfl
      map_mul' := fun g h => by
        have hk := AddMonoidHom.mem_ker.1 (AddSubgroup.mem_inf.1 (hc g h)).2
        rw [map_sub, map_add, hf g _ (hcN h), sub_eq_zero] at hk
        rw [hk]; rfl }
  have hφ : φ g = 1 := by
    have hle : (⊤ : Subgroup G) ≤ φ.ker := by
      rw [← hG]
      refine Subgroup.commutator_le.2 fun a _ b _ => ?_
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm (φ a) (φ b), mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
    exact hle (Subgroup.mem_top g)
  exact AddSubgroup.mem_inf.2 ⟨hcN g, AddMonoidHom.mem_ker.2 (congrArg Multiplicative.toAdd hφ)⟩

/-- **Transport along an equivariant surjection.** Let `φ : W → W'` be linear, equivariant on `N`,
mapping `N` onto `W'` with `N ∩ ker φ = P`. If `H^1(G, W') = 0` then `H^1(G, N/P) = 0`. -/
theorem h1QuotZero_of_linearMap {W' : Type*} [AddCommGroup W'] [Module k W']
    (ρ : Representation k G W) (ρ' : Representation k G W') (N P : AddSubgroup W) (φ : W →+ W')
    (hφ : ∀ g, ∀ x ∈ N, φ (ρ g x) = ρ' g (φ x)) (hsurj : ∀ y, ∃ x ∈ N, φ x = y)
    (hker : ∀ x ∈ N, φ x = 0 ↔ x ∈ P) (hN : IsInv ρ N) (h : H1Zero ρ') :
    H1QuotZero ρ N P := by
  intro c hcN hc
  obtain ⟨b', -, hb'⟩ := h (fun g => φ (c g)) (fun _ => AddSubgroup.mem_top _) fun g h => by
    rw [AddSubgroup.mem_bot]
    have := (hker _ (N.sub_mem (hcN _) (N.add_mem (hcN _) (hN _ _ (hcN _))))).2 (hc g h)
    rw [map_sub, map_add, hφ _ _ (hcN _)] at this
    exact this
  obtain ⟨b, hbN, rfl⟩ := hsurj b'
  refine ⟨b, hbN, fun g => (hker _ (N.sub_mem (hcN g) (N.sub_mem (hN g b hbN) hbN))).1 ?_⟩
  have := hb' g
  rw [AddSubgroup.mem_bot] at this
  rw [map_sub, map_sub, hφ _ _ hbN]
  exact this

end Tools

end GroupIso.Classical
