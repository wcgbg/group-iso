import GroupIso.Classical.W6CubH1.OnsComm

/-!
# The cubic quotient on the nonsplit orthogonal parabolic: abstract core (wave 6, key `CubH1`)

The core of `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`, nonsplit
type), namespace `GroupIso.W6CubH1`, in an abstract setting:

* three finite-dimensional representations `ρ_i` of a group `G` with injective pairing map;
* a group `P → G` (the parabolic) with a Levi homomorphism `ℓ : L₀ × S → P`
  (`SL_m(K) ≤ L₀ ≤ GL_m(K)`, `S` a finite commutative group of invertible order acting on
  `Z = K²` through `ν`, with an element `s₀` acting on every twist of `Z` and of its dual without
  fixed vectors), a central parametrization `υC : Mat_m(K) → P` (additive,
  `ℓ(A, s) υC(X) ℓ(A, s)⁻¹ = υC(A X Aᵀ)`, the alternating center `X ↦ X + Xᵀ`) and a quotient
  parametrization `υQ : Mat_{m×2}(K) → P`, additive and Levi-equivariant
  (`X ↦ A X ν(s)⁻¹`) up to central elements, with `P = ℓ(L₀ × S) υQ(Mat_{m×2}) υC(Mat_m)`;
* coordinates `V_i ≅ K^m × K² × K^m` in which the Levi acts by
  `A^{[a_i]} ⊕ Z^{[a_i]} ⊕ (A^{[b_i]})^*` (`IsBlockZ`), central elements by
  `(x, z, y) ↦ (x + N y, z, y)` (`IsRCZ`) and quotient elements by
  `(x, z, y) ↦ (x + X^{[a_i]} z + N y, z + l(y), y)` (`IsRQZ`).

Then `H^1(P, T/J(T)) = 0` (`ons_core`), following the paper (`tensor:omega-cubic-cohomology`): normalize on
the Levi, kill the cocycle on the center weight by weight by precomposition with `A ⊗ A`, on the
quotient radical kill the weights other than four, classify the weight-four term
`F(X) = X_1(b_1) + X_2(b_2) + X_3(b_3)`, force `b_1 = b_2 = b_3 = b` by the commutator identity,
subtract the coboundary of the `S`-fixed tensor `b ∈ Z ⊗ Z ⊗ Z`, and kill the remaining weights.

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} {L₀ : Subgroup (GL (Fin m) K)}

omit [Fintype K] [CharP K 2] in
theorem piW3_Qb3 {X Y V₁ V₂ V₃ : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y]
    [Module K Y] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] (e₁ : V₁ ≃ₗ[K] X × (Y × X)) (e₂ : V₂ ≃ₗ[K] X × (Y × X))
    (e₃ : V₃ ≃ₗ[K] X × (Y × X)) (d : ℕ) (β : Fin 3 × Fin 3 × Fin 3)
    (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW3 e₁ e₂ e₃ d (Qb3 e₁ e₂ e₃ β w) = if wt3 β = d then Qb3 e₁ e₂ e₃ β w else 0 := by
  classical
  rw [piW3_apply]
  have hQ : ∀ β', Qb3 e₁ e₂ e₃ β' (Qb3 e₁ e₂ e₃ β w) =
      if β' = β then Qb3 e₁ e₂ e₃ β w else 0 := fun β' => by
    rw [← LinearMap.comp_apply, Qb3_mul]
    split_ifs with h
    · subst h; rfl
    · rfl
  simp only [hQ]
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    simp [hβ']
  · simp

theorem special_wtZ (β : Fin 3 × Fin 3 × Fin 3) (h : SpecialB β) : wt3 β = 4 := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- **The cubic quotient on the nonsplit orthogonal parabolic, abstract form** (`tensor:omega-cubic-cohomology`). -/
theorem ons_core (hm : 12 ≤ m) (hSL : slG K m ≤ L₀) (hGL : GLInputs L₀) {S : Type} [CommGroup S]
    [Finite S] (hS : IsUnit (Nat.card S : K)) (ν : S →* GL (Fin 2) K) (s₀ : S)
    (hν : ∀ s : ℕ × Bool,
      Function.Bijective (basic 2 ν s s₀ - (1 : (Fin 2 → K) →ₗ[K] (Fin 2 → K))))
    {G : Type} [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₁]
    [FiniteDimensional K V₂] [FiniteDimensional K V₃] (ρ₁ : Representation K G V₁)
    (ρ₂ : Representation K G V₂) (ρ₃ : Representation K G V₃)
    (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃))
    {P : Type} [Group P] (ι : P →* G) (ℓ : (L₀ × S) →* P)
    (υC : Matrix (Fin m) (Fin m) K → P) (hυC : ∀ X Y, υC (X + Y) = υC X * υC Y)
    (hconjC : ∀ g X, ℓ g * υC X * (ℓ g)⁻¹ =
      υC ((φA L₀ S g : Matrix (Fin m) (Fin m) K) * X * (tw 0 (φA L₀ S g))ᵀ))
    (υQ : Matrix (Fin m) (Fin 2) K → P)
    (hQadd : ∀ X Y, ∃ Z, υQ X * υQ Y = υQ (X + Y) * υC Z)
    (hQconj : ∀ g X, ∃ Z, ℓ g * υQ X * (ℓ g)⁻¹ =
      υQ ((φA L₀ S g : Matrix (Fin m) (Fin m) K) * X * (tw 0 (κQ L₀ ν g))ᵀ) * υC Z)
    (hdec : ∀ p, ∃ g X Z, p = ℓ g * υQ X * υC Z)
    (e₁ : V₁ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
    (e₂ : V₂ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
    (e₃ : V₃ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))) {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hb₁ : IsBlockZ L₀ ν (ρ₁.comp (ι.comp ℓ)) e₁ a₁ b₁)
    (hb₂ : IsBlockZ L₀ ν (ρ₂.comp (ι.comp ℓ)) e₂ a₂ b₂)
    (hb₃ : IsBlockZ L₀ ν (ρ₃.comp (ι.comp ℓ)) e₃ a₃ b₃)
    (hrC₁ : ∀ Z, IsRCZ e₁ (ρ₁ (ι (υC Z)))) (hrC₂ : ∀ Z, IsRCZ e₂ (ρ₂ (ι (υC Z))))
    (hrC₃ : ∀ Z, IsRCZ e₃ (ρ₃ (ι (υC Z))))
    (hrQ₁ : ∀ X, IsRQZ e₁ (ρ₁ (ι (υQ X))) (mtw a₁ X))
    (hrQ₂ : ∀ X, IsRQZ e₂ (ρ₂ (ι (υQ X))) (mtw a₂ X))
    (hrQ₃ : ∀ X, IsRQZ e₃ (ρ₃ (ι (υQ X))) (mtw a₃ X)) :
    H1QuotZero ((cubeRep ρ₁ ρ₂ ρ₃).comp ι) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  classical
  set ψ := ι.comp ℓ
  set ρP := (cubeRep ρ₁ ρ₂ ρ₃).comp ι
  set J := pairingSub ρ₁ ρ₂ ρ₃
  set π := piW3 e₁ e₂ e₃
  set ρL := tp (ρ₁.comp ψ) (tp (ρ₂.comp ψ) (ρ₃.comp ψ))
  have hJ : ∀ g, ∀ x ∈ J, ρP g x ∈ J := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨paramRep ρ₁ ρ₂ ρ₃ (ι g) y, LinearMap.congr_fun (pairingMap_equivariant ρ₁ ρ₂ ρ₃ (ι g)) y⟩
  have hJL : ∀ g, ∀ x ∈ J, ρL g x ∈ J := fun g x hx => hJ (ℓ g) x hx
  -- the Levi step (`tensor:omega-cubic-cohomology`)
  have hEq : ρP.comp ℓ = ρL := MonoidHom.ext fun _ => rfl
  have hEq' : ρP.comp ℓ = (cubeRep ρ₁ ρ₂ ρ₃).comp ψ := MonoidHom.comp_assoc _ _ _
  have hL : H1QuotZero (ρP.comp ℓ) ⊤ J.toAddSubgroup := by
    have T1 : H1Zero (ρP.comp ℓ) := by
      rw [hEq]
      exact levi_h1_ons hν hm hSL hGL hS hb₁ hb₂ hb₃
    have J2 : H2QuotZero (ρP.comp ℓ) J.toAddSubgroup ⊥ := by
      rw [hEq']
      exact pairing_h2 ψ ρ₁ ρ₂ ρ₃ hinj (levi_h2_ons hν hGL hS hb₁) (levi_h2_ons hν hGL hS hb₂)
        (levi_h2_ons hν hGL hS hb₃)
    refine (family_quotient_cocycles (ρP.comp ℓ) J.toAddSubgroup ⊤ le_top).2.2 ?_ ?_
    · intro f hfJ hf _
      obtain ⟨b, hbJ, hb⟩ := J2 f hfJ fun g h l => by rw [hf g h l]; exact AddSubgroup.zero_mem _
      exact ⟨b, hbJ, fun g h => by simpa [sub_eq_zero] using hb g h⟩
    · intro c _ hc
      obtain ⟨b, -, hb⟩ := T1 c (fun _ => AddSubgroup.mem_top _) fun g h => by
        rw [hc g h, AddSubgroup.mem_bot]; abel
      refine ⟨0, fun _ => J.toAddSubgroup.zero_mem, fun g h => by simp, b,
        AddSubgroup.mem_top _, fun g => ?_⟩
      simpa [sub_eq_zero] using hb g
  -- the weights (`tensor:omega-cubic-cohomology`)
  have hπL : ∀ d g w, π d (ρP (ℓ g) w) = ρP (ℓ g) (π d w) := fun d g w =>
    piW3_comm_Z hb₁ hb₂ hb₃ d g w
  have hP₁ : ∀ η ∈ pB₁ ρ₂ ρ₃, PairWt2 e₂ e₃ η := fun η hη =>
    pairWt2_ons hν hm hSL hb₂ hb₃ η fun g => hη (ψ g)
  have hP₂ : ∀ η ∈ pB₂ ρ₁ ρ₃, PairWt2 e₁ e₃ η := fun η hη =>
    pairWt2_ons hν hm hSL hb₁ hb₃ η fun g => hη (ψ g)
  have hP₃ : ∀ η ∈ pB₃ ρ₁ ρ₂, PairWt2 e₁ e₂ η := fun η hη =>
    pairWt2_ons hν hm hSL hb₁ hb₂ η fun g => hη (ψ g)
  have hπJ : ∀ d w, w ∈ J → π d w ∈ J := fun d w hw =>
    (piW3_pairing e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ hP₁ hP₂ hP₃ d w hw).1
  have hJ5 : ∀ w ∈ J, π 5 w = 0 := fun w hw =>
    (piW3_pairing e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ hP₁ hP₂ hP₃ 5 w hw).2 le_rfl
  have hπUC : ∀ Z d d' w, d' ≤ d → π d' (ρP (υC Z) (π d w) - π d w) = 0 := fun Z d d' w hd =>
    piW3_rad e₁ e₂ e₃ _ _ _ (rcZ_uni (hrC₁ Z)) (rcZ_uni (hrC₂ Z)) (rcZ_uni (hrC₃ Z)) d d' hd w
  have hπUQ : ∀ X d d' w, d' ≤ d → π d' (ρP (υQ X) (π d w) - π d w) = 0 := fun X d d' w hd =>
    piW3_rad e₁ e₂ e₃ _ _ _ (rqZ_uni (hrQ₁ X)) (rqZ_uni (hrQ₂ X)) (rqZ_uni (hrQ₃ X)) d d' hd w
  have hππ : ∀ d w, π d (π d w) = π d w := fun d w => by rw [piW3_mul, iteT rfl]
  -- normalize the cocycle on the Levi
  intro c _ hc
  have hc' : ∀ g h, c (g * h) - (c g + ρP g (c h)) ∈ J := fun g h => hc g h
  obtain ⟨b₀, -, hb₀⟩ := hL (fun A => c (ℓ A)) (fun _ => AddSubgroup.mem_top _) fun A B => by
    simpa using hc' (ℓ A) (ℓ B)
  have hcob : ∀ (c' : P → _) (b : V₁ ⊗[K] (V₂ ⊗[K] V₃)),
      (∀ g h, c' (g * h) - (c' g + ρP g (c' h)) ∈ J) →
        ∀ g h, (c' (g * h) - (ρP (g * h) b - b)) - ((c' g - (ρP g b - b)) +
          ρP g (c' h - (ρP h b - b))) ∈ J := by
    intro c' b hc'' g h
    have e : (c' (g * h) - (ρP (g * h) b - b)) - ((c' g - (ρP g b - b)) +
        ρP g (c' h - (ρP h b - b))) = c' (g * h) - (c' g + ρP g (c' h)) := by
      simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, map_sub]
      abel
    rw [e]
    exact hc'' g h
  set c₁ : P → V₁ ⊗[K] (V₂ ⊗[K] V₃) := fun g => c g - (ρP g b₀ - b₀) with hc₁def
  have hc₁ : ∀ g h, c₁ (g * h) - (c₁ g + ρP g (c₁ h)) ∈ J := hcob c b₀ hc'
  have hc₁L : ∀ A, c₁ (ℓ A) ∈ J := fun A => hb₀ A
  -- the center (`tensor:omega-cubic-cohomology`)
  have hHVC : ∀ d, ∀ f : Matrix (Fin m) (Fin m) K → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ X, π d (f X) = f X) → (∀ X Y, f (X + Y) - (f X + f Y) ∈ J) →
      (∀ g X, f ((φA L₀ S g : Matrix (Fin m) (Fin m) K) * X * (tw 0 (φA L₀ S g))ᵀ) -
        ρP (ℓ g) (f X) ∈ J) →
      ∀ X, f X ∈ J := by
    intro d f _ hadd heq
    refine add_rect_van ρL J hJL (φA L₀ S) (φA L₀ S) 0 (fun a => ?_) (fun a => ?_) f hadd heq
    · exact cen_h0_ons hν hm hSL hGL a (a + 0) hb₁ hb₂ hb₃
    · exact pairing_pre_h1R ψ _ ρ₁ ρ₂ ρ₃ hinj (cen_h1_ons hν hGL a (a + 0) hb₁)
        (cen_h1_ons hν hGL a (a + 0) hb₂) (cen_h1_ons hν hGL a (a + 0) hb₃)
  have hcC : ∀ Z, c₁ (υC Z) ∈ J :=
    radical_mem_of_grading ρP J hJ ℓ υC hυC _ hconjC 7 π (piW3_sum e₁ e₂ e₃) (piW3_mul e₁ e₂ e₃)
      hπL hπUC hπJ hHVC c₁ hc₁ hc₁L
  -- central elements change cocycle values only modulo `J`
  have hcz : ∀ c' : P → V₁ ⊗[K] (V₂ ⊗[K] V₃), (∀ g h, c' (g * h) - (c' g + ρP g (c' h)) ∈ J) →
      (∀ Z, c' (υC Z) ∈ J) → ∀ g Z, c' (g * υC Z) - c' g ∈ J := by
    intro c' hc'' hC g Z
    have e : c' (g * υC Z) - c' g =
        (c' (g * υC Z) - (c' g + ρP g (c' (υC Z)))) + ρP g (c' (υC Z)) := by abel
    rw [e]
    exact J.add_mem (hc'' g (υC Z)) (hJ g _ (hC Z))
  set act : (L₀ × S) → Matrix (Fin m) (Fin 2) K → Matrix (Fin m) (Fin 2) K :=
    fun g X => (φA L₀ S g : Matrix (Fin m) (Fin m) K) * X * (tw 0 (κQ L₀ ν g))ᵀ with hact
  have happ : ∀ c' : P → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ g h, c' (g * h) - (c' g + ρP g (c' h)) ∈ J) → (∀ Z, c' (υC Z) ∈ J) →
      (∀ X Y, c' (υQ (X + Y)) - c' (υQ X * υQ Y) ∈ J) ∧
        ∀ g X, c' (υQ (act g X)) - c' (ℓ g * υQ X * (ℓ g)⁻¹) ∈ J := by
    intro c' hc'' hC
    refine ⟨fun X Y => ?_, fun g X => ?_⟩
    · obtain ⟨Z, hZ⟩ := hQadd X Y
      rw [hZ]
      have := J.neg_mem (hcz c' hc'' hC (υQ (X + Y)) Z)
      rwa [neg_sub] at this
    · obtain ⟨Z, hZ⟩ := hQconj g X
      rw [hZ]
      have := J.neg_mem (hcz c' hc'' hC (υQ (act g X)) Z)
      rwa [neg_sub] at this
  have h1Q : ∀ a, H1QuotZero (tp (parQ L₀ ν a) ρL) (tJR m 2 J).toAddSubgroup ⊥ :=
    fun a => pairing_pre_h1R ψ _ ρ₁ ρ₂ ρ₃ hinj (quo_h1_ons hν hm hSL hGL a hb₁)
      (quo_h1_ons hν hm hSL hGL a hb₂) (quo_h1_ons hν hm hSL hGL a hb₃)
  -- the weights other than four on the quotient radical (`tensor:omega-cubic-cohomology`)
  have hstepA : ∀ c' : P → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ g h, c' (g * h) - (c' g + ρP g (c' h)) ∈ J) → (∀ A, c' (ℓ A) ∈ J) →
      (∀ Z, c' (υC Z) ∈ J) → ∀ d, (∀ β, wt3 β = d → ¬ SpecialB β) →
      (∀ X, ∀ e < d, π e (c' (υQ X)) ∈ J) → ∀ X, π d (c' (υQ X)) ∈ J := by
    intro c' hc'' hL' hC d hd hlow
    obtain ⟨happ1, happ2⟩ := happ c' hc'' hC
    obtain ⟨hadd, heq⟩ := lead_props ρP J hJ ℓ υQ act 7 π (piW3_sum e₁ e₂ e₃) hπL hπUQ hπJ c'
      hc'' hL' happ1 happ2 d hlow
    exact quo_nomap_ons hν hm hSL hGL hb₁ hb₂ hb₃ J hJL h1Q d (hπJ d) hd
      (fun X => π d (c' (υQ X))) (fun X => hππ d _) hadd heq
  have hnospec : ∀ d, d ≠ 4 → ∀ β, wt3 β = d → ¬ SpecialB β :=
    fun d hd β hw hs => hd (hw ▸ special_wtZ β hs)
  have hlow4 : ∀ X, ∀ e < 4, π e (c₁ (υQ X)) ∈ J := by
    have key : ∀ d, d ≤ 4 → ∀ X, ∀ e < d, π e (c₁ (υQ X)) ∈ J := by
      intro d
      induction d with
      | zero => intro _ X e he; omega
      | succ d ih =>
        intro hd X e he
        rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
        · exact ih (by omega) X e he
        · exact hstepA c₁ hc₁ hc₁L hcC e (hnospec e (by omega)) (ih (by omega)) X
    exact key 4 le_rfl
  -- the weight-four term (`tensor:omega-cubic-cohomology`)
  obtain ⟨happ1, happ2⟩ := happ c₁ hc₁ hcC
  obtain ⟨hadd4, heq4⟩ := lead_props ρP J hJ ℓ υQ act 7 π (piW3_sum e₁ e₂ e₃) hπL hπUQ hπJ c₁
    hc₁ hc₁L happ1 happ2 4 hlow4
  obtain ⟨μ₁, μ₂, μ₃, hinv, hμ⟩ := quo_wt4_ons hν hm hSL hGL hb₁ hb₂ hb₃ J hJL h1Q (hπJ 4)
    (fun X => π 4 (c₁ (υQ X))) (fun X => hππ 4 _) hadd4 heq4
  set F : Matrix (Fin m) (Fin 2) K → V₁ ⊗[K] (V₂ ⊗[K] V₃) := fun X =>
    ιZ₁ e₁ e₂ e₃ (mtw a₁ X) μ₁ + ιZ₂ e₁ e₂ e₃ (mtw a₂ X) μ₂ + ιZ₃ e₁ e₂ e₃ (mtw a₃ X) μ₃
    with hFdef
  have hF5 : ∀ X, π 5 (F X) = 0 := by
    intro X
    simp only [hFdef, map_add]
    rw [← Qb3_ιZ₁, ← Qb3_ιZ₂, ← Qb3_ιZ₃, piW3_Qb3, piW3_Qb3, piW3_Qb3]
    simp [wt3_mk]
  -- the commutator identity in weight five (`tensor:omega-cubic-cohomology`)
  have hcomm : ∀ Φ : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K, (∀ w, Φ (π 5 w) = Φ w) →
      ∀ X Y, Φ (ρP (υQ X) (F Y)) = Φ (ρP (υQ Y) (F X)) := by
    intro Φ hΦ X Y
    have hΦJ : ∀ w ∈ J, Φ w = 0 := fun w hw => by rw [← hΦ, hJ5 w hw, map_zero]
    have hred : ∀ X Y, Φ (ρP (υQ X) (c₁ (υQ Y)) - c₁ (υQ Y)) = Φ (ρP (υQ X) (F Y)) := by
      intro X Y
      set w := c₁ (υQ Y)
      have hw : ρP (υQ X) w - w =
          ∑ d ∈ Finset.range 7, (ρP (υQ X) (π d w) - π d w) := by
        conv_lhs => rw [← piW3_sum e₁ e₂ e₃ w]
        rw [map_sum, Finset.sum_sub_distrib]
      have hlowΦ : ∀ d < 4, Φ (ρP (υQ X) (π d w) - π d w) = 0 := fun d hd =>
        hΦJ _ (J.sub_mem (hJ _ _ (hlow4 Y d hd)) (hlow4 Y d hd))
      have hhighΦ : ∀ d, 5 ≤ d → Φ (ρP (υQ X) (π d w) - π d w) = 0 := fun d hd => by
        rw [← hΦ, hπUQ X d 5 w hd, map_zero]
      have h4 : Φ (ρP (υQ X) (π 4 w) - π 4 w) = Φ (ρP (υQ X) (F Y) - F Y) := by
        have hμY : π 4 w - F Y ∈ J := hμ Y
        have hd : ρP (υQ X) (π 4 w - F Y) - (π 4 w - F Y) ∈ J :=
          J.sub_mem (hJ (υQ X) _ hμY) hμY
        have e : ρP (υQ X) (π 4 w) - π 4 w =
            (ρP (υQ X) (F Y) - F Y) + (ρP (υQ X) (π 4 w - F Y) - (π 4 w - F Y)) := by
          rw [map_sub (ρP (υQ X)) (π 4 w) (F Y)]
          abel
        rw [e, map_add, hΦJ _ hd, add_zero]
      rw [hw, map_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hlowΦ 0 (by norm_num), hlowΦ 1 (by norm_num), hlowΦ 2 (by norm_num),
        hlowΦ 3 (by norm_num), hhighΦ 5 le_rfl, hhighΦ 6 (by norm_num), h4, map_sub,
        ← hΦ (F Y), hF5, map_zero]
      ring
    have hD : (ρP (υQ X) (c₁ (υQ Y)) - c₁ (υQ Y)) - (ρP (υQ Y) (c₁ (υQ X)) - c₁ (υQ X)) ∈ J := by
      have e1 := happ1 X Y
      have e2 := happ1 Y X
      rw [add_comm Y X] at e2
      have e3 := hc₁ (υQ X) (υQ Y)
      have e4 := hc₁ (υQ Y) (υQ X)
      have e : (ρP (υQ X) (c₁ (υQ Y)) - c₁ (υQ Y)) - (ρP (υQ Y) (c₁ (υQ X)) - c₁ (υQ X)) =
          (c₁ (υQ (X + Y)) - c₁ (υQ Y * υQ X)) - (c₁ (υQ (X + Y)) - c₁ (υQ X * υQ Y)) -
            (c₁ (υQ X * υQ Y) - (c₁ (υQ X) + ρP (υQ X) (c₁ (υQ Y)))) +
              (c₁ (υQ Y * υQ X) - (c₁ (υQ Y) + ρP (υQ Y) (c₁ (υQ X)))) := by abel
      rw [e]
      exact J.add_mem (J.sub_mem (J.sub_mem e2 e1) e3) e4
    have := hΦJ _ hD
    rw [map_sub, hred, hred] at this
    exact sub_eq_zero.1 this
  obtain ⟨h21, h31⟩ := bs_eq e₁ e₂ e₃ (by omega) a₁ a₂ a₃ (fun X => ρ₁ (ι (υQ X)))
    (fun X => ρ₂ (ι (υQ X))) (fun X => ρ₃ (ι (υQ X))) hrQ₁ hrQ₂ hrQ₃ μ₁ μ₂ μ₃
    (fun X Y k l t => hcomm (Φ₁₂Z e₁ e₂ e₃ k l t) (Φ₁₂Z_piW3 e₁ e₂ e₃ k l t) X Y)
    (fun X Y k l t => hcomm (Φ₁₃Z e₁ e₂ e₃ k l t) (Φ₁₃Z_piW3 e₁ e₂ e₃ k l t) X Y)
  -- the coboundary of `b` (`tensor:omega-cubic-cohomology`)
  set b₁ : V₁ ⊗[K] (V₂ ⊗[K] V₃) := tbZ e₁ e₂ e₃ μ₁ with hb₁def
  have hb₁L : ∀ g, ρP (ℓ g) b₁ = b₁ := by
    intro g
    change ρL g (tbZ e₁ e₂ e₃ μ₁) = tbZ e₁ e₂ e₃ μ₁
    rw [tbZ_levi hb₁ hb₂ hb₃ g μ₁, hinv g.2]
  have hb₁C : ∀ Z, ρP (υC Z) b₁ = b₁ := by
    intro Z
    change TensorProduct.map (ρ₁ (ι (υC Z))) (TensorProduct.map (ρ₂ (ι (υC Z)))
      (ρ₃ (ι (υC Z)))) (tbZ e₁ e₂ e₃ μ₁) = tbZ e₁ e₂ e₃ μ₁
    simp only [tbZ, map_sum, map_smul, TensorProduct.map_tmul, rcZ_z (hrC₁ Z), rcZ_z (hrC₂ Z),
      rcZ_z (hrC₃ Z)]
  have hFX : ∀ X, F X = ιZ₁ e₁ e₂ e₃ (mtw a₁ X) μ₁ + ιZ₂ e₁ e₂ e₃ (mtw a₂ X) μ₁ +
      ιZ₃ e₁ e₂ e₃ (mtw a₃ X) μ₁ := by
    intro X
    simp only [hFdef, h21, h31]
  have hb₁Q : ∀ X, (∀ d < 4, π d (ρP (υQ X) b₁ - b₁) = 0) ∧ π 4 (ρP (υQ X) b₁ - b₁) = F X := by
    intro X
    refine ⟨fun d hd => ?_, ?_⟩
    · exact piW3_act_tbZ_lt e₁ e₂ e₃ (hrQ₁ X) (hrQ₂ X) (hrQ₃ X) μ₁ d hd
    · rw [hFX]
      exact piW3_act_tbZ_four e₁ e₂ e₃ (hrQ₁ X) (hrQ₂ X) (hrQ₃ X) μ₁
  -- the new cocycle and the remaining weights
  set c₂ : P → V₁ ⊗[K] (V₂ ⊗[K] V₃) := fun g => c₁ g - (ρP g b₁ - b₁) with hc₂def
  have hc₂ : ∀ g h, c₂ (g * h) - (c₂ g + ρP g (c₂ h)) ∈ J := hcob c₁ b₁ hc₁
  have hc₂L : ∀ A, c₂ (ℓ A) ∈ J := fun A => by
    simp only [hc₂def, hb₁L, sub_self, sub_zero]
    exact hc₁L A
  have hc₂C : ∀ Z, c₂ (υC Z) ∈ J := fun Z => by
    simp only [hc₂def, hb₁C, sub_self, sub_zero]
    exact hcC Z
  have hlow5 : ∀ X, ∀ e < 5, π e (c₂ (υQ X)) ∈ J := by
    intro X e he
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · simp only [hc₂def, map_sub, (hb₁Q X).1 e he, sub_zero]
      exact hlow4 X e he
    · show π 4 (c₁ (υQ X) - (ρP (υQ X) b₁ - b₁)) ∈ J
      rw [map_sub (π 4) (c₁ (υQ X)), (hb₁Q X).2]
      exact hμ X
  have h5 := hstepA c₂ hc₂ hc₂L hc₂C 5 (hnospec 5 (by decide)) hlow5
  have hlow6 : ∀ X, ∀ e < 6, π e (c₂ (υQ X)) ∈ J := by
    intro X e he
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · exact hlow5 X e he
    · exact h5 X
  have h6 := hstepA c₂ hc₂ hc₂L hc₂C 6 (hnospec 6 (by decide)) hlow6
  have hc₂Q : ∀ X, c₂ (υQ X) ∈ J := by
    intro X
    rw [← piW3_sum e₁ e₂ e₃ (c₂ (υQ X))]
    refine J.sum_mem fun d hd => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hd) with hd | rfl
    · exact hlow6 X d hd
    · exact h6 X
  -- conclusion: `c` is the coboundary of `b₀ + b₁` modulo `J`
  refine ⟨b₀ + b₁, AddSubgroup.mem_top _, fun g => ?_⟩
  obtain ⟨A, X, Z, rfl⟩ := hdec g
  have h3 := cocycle_three ρP J c₂ hc₂ (ℓ A) (υQ X) (υC Z)
  have hmem : c₂ (ℓ A * υQ X * υC Z) ∈ J := by
    have e : c₂ (ℓ A * υQ X * υC Z) = (c₂ (ℓ A * υQ X * υC Z) - (c₂ (ℓ A) +
        ρP (ℓ A) (c₂ (υQ X)) + ρP (ℓ A * υQ X) (c₂ (υC Z)))) + (c₂ (ℓ A) +
          ρP (ℓ A) (c₂ (υQ X)) + ρP (ℓ A * υQ X) (c₂ (υC Z))) := by abel
    rw [e]
    exact J.add_mem h3 (J.add_mem (J.add_mem (hc₂L A) (hJ _ _ (hc₂Q X))) (hJ _ _ (hc₂C Z)))
  have e : c (ℓ A * υQ X * υC Z) - (ρP (ℓ A * υQ X * υC Z) (b₀ + b₁) - (b₀ + b₁)) =
      c₂ (ℓ A * υQ X * υC Z) := by
    simp only [hc₂def, hc₁def, map_add]
    abel
  show _ ∈ J
  rw [e]
  exact hmem

end GroupIso.W6CubH1
