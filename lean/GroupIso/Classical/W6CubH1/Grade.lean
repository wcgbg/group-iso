import GroupIso.Classical.Basic

/-!
# The weight argument on a parabolic (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar` (`family:cohomology-cubic-pairing-quotients`, `tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`), namespace `GroupIso.W6CubH1`. Two group-theoretic steps
of the paper's radical calculation, for a representation `ρ` of a group `P` modulo an invariant
subspace `J`:

* `radical_mem_of_grading`: "Normalize a cocycle `c : P → T/J(T)` on `L`. Give the lower summand
  weight zero and `A` weight one. The radical strictly raises weight and `J(T)` is homogeneous.
  A first nonzero weight of `c|_U` is an additive `L`-equivariant map" (`tensor:su-cubic-cohomology`).
  If every additive (modulo `J`) `L`-equivariant (modulo `J`) map from the radical parameters to
  a weight space lies in `J`, a cocycle that vanishes on the Levi vanishes on the radical.
* `h1QuotZero_of_levi_radical`: if `P = L U`, `H^1(L, W/J) = 0` and every cocycle normalized on
  `L` vanishes on `U`, then `H^1(P, W/J) = 0`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical

variable {k P W : Type*} [Field k] [Group P] [AddCommGroup W] [Module k W]

/-- A cocycle modulo `J` on a product of three elements. -/
theorem cocycle_three (ρ : Representation k P W) (J : Submodule k W) (c : P → W)
    (hc : ∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J) (g h l : P) :
    c (g * h * l) - (c g + ρ g (c h) + ρ (g * h) (c l)) ∈ J := by
  have h1 := hc (g * h) l
  have h2 := hc g h
  have e : c (g * h * l) - (c g + ρ g (c h) + ρ (g * h) (c l)) =
      (c (g * h * l) - (c (g * h) + ρ (g * h) (c l))) + (c (g * h) - (c g + ρ g (c h))) := by
    abel
  rw [e]
  exact J.add_mem h1 h2

/-- **The weight argument on the radical** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`). Let `ℓ : L → P`
be a homomorphism (the Levi) and `υ : Γ → P` an additive parametrization of the radical with
`ℓ(A) υ(x) ℓ(A)⁻¹ = υ(A • x)`. Let `π_d` (`d < D`) be a complete family of orthogonal
projections of `W` (the weight spaces), commuting with the Levi, preserving `J`, such that every
radical element raises weight (`π_e (υ(x) - 1) π_d = 0` for `e ≤ d`). If every map `Γ → W` with
values in one weight space, additive and Levi-equivariant modulo `J`, takes values in `J`, then
every cocycle modulo `J` that vanishes modulo `J` on the Levi vanishes modulo `J` on the
radical. -/
theorem radical_mem_of_grading (ρ : Representation k P W) (J : Submodule k W)
    (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) {L Γ : Type*} [Group L] [AddCommGroup Γ] (ℓ : L →* P)
    (υ : Γ → P) (hυ : ∀ x y, υ (x + y) = υ x * υ y) (act : L → Γ → Γ)
    (hconj : ∀ A x, ℓ A * υ x * (ℓ A)⁻¹ = υ (act A x)) (D : ℕ) (π : ℕ → W →ₗ[k] W)
    (hsum : ∀ w, ∑ d ∈ Finset.range D, π d w = w)
    (hπ : ∀ d e w, π d (π e w) = if d = e then π d w else 0)
    (hπL : ∀ d A w, π d (ρ (ℓ A) w) = ρ (ℓ A) (π d w))
    (hπU : ∀ x d e w, e ≤ d → π e (ρ (υ x) (π d w) - π d w) = 0)
    (hπJ : ∀ d w, w ∈ J → π d w ∈ J)
    (hHV : ∀ d, ∀ f : Γ → W, (∀ x, π d (f x) = f x) → (∀ x y, f (x + y) - (f x + f y) ∈ J) →
      (∀ A x, f (act A x) - ρ (ℓ A) (f x) ∈ J) → ∀ x, f x ∈ J)
    (c : P → W) (hc : ∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J) (hcL : ∀ A, c (ℓ A) ∈ J) :
    ∀ x, c (υ x) ∈ J := by
  -- the claim: all weights below `d` lie in `J`
  have claim : ∀ d, ∀ x, ∀ e < d, π e (c (υ x)) ∈ J := by
    intro d
    induction d with
    | zero => intro x e he; omega
    | succ d ih =>
      -- the leading weight `d`
      set f : Γ → W := fun x => π d (c (υ x)) with hf
      have hproj : ∀ x, π d (f x) = f x := fun x => by
        simp [hf, hπ]
      -- the radical acts trivially modulo `J` on cocycle values of weight `d`
      have hlow : ∀ x y, π d (ρ (υ x) (c (υ y)) - c (υ y)) ∈ J := by
        intro x y
        set w := c (υ y)
        have e : ρ (υ x) w - w = ∑ e ∈ Finset.range D, (ρ (υ x) (π e w) - π e w) := by
          conv_lhs => rw [← hsum w]
          rw [map_sum, Finset.sum_sub_distrib]
        rw [e, map_sum]
        refine J.sum_mem fun e _ => ?_
        by_cases hde : d ≤ e
        · rw [hπU x e d w hde]
          exact J.zero_mem
        · push Not at hde
          have hw : π e w ∈ J := ih y e hde
          exact hπJ d _ (J.sub_mem (hJ _ _ hw) hw)
      have hadd : ∀ x y, f (x + y) - (f x + f y) ∈ J := by
        intro x y
        have h1 := hπJ d _ (hc (υ x) (υ y))
        rw [← hυ] at h1
        have e : f (x + y) - (f x + f y) =
            π d (c (υ (x + y)) - (c (υ x) + ρ (υ x) (c (υ y)))) +
              π d (ρ (υ x) (c (υ y)) - c (υ y)) := by
          simp only [hf, map_sub, map_add]
          abel
        rw [e]
        exact J.add_mem h1 (hlow x y)
      have hequiv : ∀ A x, f (act A x) - ρ (ℓ A) (f x) ∈ J := by
        intro A x
        have h3 := cocycle_three ρ J c hc (ℓ A) (υ x) (ℓ A)⁻¹
        rw [hconj] at h3
        have hinv : c (ℓ A)⁻¹ ∈ J := by rw [← map_inv]; exact hcL A⁻¹
        have h3' : c (υ (act A x)) - ρ (ℓ A) (c (υ x)) ∈ J := by
          have e : c (υ (act A x)) - ρ (ℓ A) (c (υ x)) =
              (c (υ (act A x)) - (c (ℓ A) + ρ (ℓ A) (c (υ x)) + ρ (ℓ A * υ x) (c (ℓ A)⁻¹))) +
                (c (ℓ A) + ρ (ℓ A * υ x) (c (ℓ A)⁻¹)) := by abel
          rw [e]
          exact J.add_mem h3 (J.add_mem (hcL A) (hJ _ _ hinv))
        have := hπJ d _ h3'
        rwa [map_sub, hπL] at this
      have hmem := hHV d f hproj hadd hequiv
      intro x e he
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · exact ih x e he
      · exact hmem x
  intro x
  rw [← hsum (c (υ x))]
  exact J.sum_mem fun d hd => claim D x d (Finset.mem_range.1 hd)

/-- **Normalization on the Levi** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`): if `P = ℓ(L) υ(Γ)`,
`H^1(L, W/J) = 0`, and every cocycle modulo `J` vanishing modulo `J` on `ℓ(L)` vanishes modulo `J`
on `υ(Γ)`, then `H^1(P, W/J) = 0`. -/
theorem h1QuotZero_of_levi_radical (ρ : Representation k P W) (J : Submodule k W)
    (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) {L Γ : Type*} [Group L] (ℓ : L →* P) (υ : Γ → P)
    (hdec : ∀ g, ∃ A x, g = ℓ A * υ x) (hL : H1QuotZero (ρ.comp ℓ) ⊤ J.toAddSubgroup)
    (hrad : ∀ c : P → W, (∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J) → (∀ A, c (ℓ A) ∈ J) →
      ∀ x, c (υ x) ∈ J) :
    H1QuotZero ρ ⊤ J.toAddSubgroup := by
  intro c _ hc
  have hc' : ∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J := fun g h => hc g h
  obtain ⟨b, -, hb⟩ := hL (fun A => c (ℓ A)) (fun _ => AddSubgroup.mem_top _) fun A B => by
    simpa using hc' (ℓ A) (ℓ B)
  set c' : P → W := fun g => c g - (ρ g b - b) with hc'def
  have hcoc : ∀ g h, c' (g * h) - (c' g + ρ g (c' h)) ∈ J := by
    intro g h
    have e : c' (g * h) - (c' g + ρ g (c' h)) = c (g * h) - (c g + ρ g (c h)) := by
      simp only [hc'def, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, map_sub]
      abel
    rw [e]
    exact hc' g h
  have hL' : ∀ A, c' (ℓ A) ∈ J := fun A => hb A
  have hU := hrad c' hcoc hL'
  refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
  obtain ⟨A, x, rfl⟩ := hdec g
  have h := hcoc (ℓ A) (υ x)
  have e : c (ℓ A * υ x) - (ρ (ℓ A * υ x) b - b) =
      (c' (ℓ A * υ x) - (c' (ℓ A) + ρ (ℓ A) (c' (υ x)))) + (c' (ℓ A) + ρ (ℓ A) (c' (υ x))) := by
    simp only [hc'def]
    abel
  show _ ∈ J
  rw [e]
  exact J.add_mem h (J.add_mem (hL' A) (hJ _ _ (hU x)))

end GroupIso.W6CubH1
