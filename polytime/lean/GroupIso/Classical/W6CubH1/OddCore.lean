import GroupIso.Classical.W6CubH1.OddComm

/-!
# The cubic quotient on the odd-dimensional unitary parabolic: abstract core (wave 6, key `CubH1`)

The core of `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`, in an abstract setting:

* three finite-dimensional representations `ρ_i` of a group `G` with injective pairing map;
* a group `P → G` (the parabolic) with a Levi homomorphism `ℓ : GL(m, K) → P`, a central
  parametrization `υC : Mat_m(K) → P` (additive, `ℓ(A) υC(X) ℓ(A)⁻¹ = υC(A X (A^{[s]})ᵀ)`), and a
  quotient parametrization `υQ : K^m → P`, additive and Levi-equivariant
  (`X ↦ χ(A)^{-1} A X`, `χ = det^{N_χ}`) up to central elements, with `P = ℓ(L) υQ(K^m) υC(Mat_m)`;
* coordinates `V_i ≅ K^m × K × K^m` in which the Levi acts by `A^{[a_i]} ⊕ K_{det^{N_i}} ⊕
  (A^{[b_i]})^*` (`IsBlock3`), central elements by `(x, τ, y) ↦ (x + N y, τ, y)` (`IsRC`) and
  quotient elements by `(x, τ, y) ↦ (x + τ X^{[a_i]} + N y, τ + l(y), y)` (`IsRQ`);
* the character conditions: every `det^{N_i}` and every `χ^{2^a}` is nontrivial, and
  `det^{N₁ + N₂ + N₃}` is trivial (the trivial central character).

Then `H^1(P, T/J(T)) = 0` (`odd_core`), following the paper: normalize on the Levi (`tensor:su-cubic-cohomology`), kill the cocycle on the center weight by weight (`tensor:su-cubic-cohomology`), and on the quotient
radical kill the weights other than four, classify the weight-four term, force its three
parameters to agree by the commutation identity, subtract the coboundary of `γ t ⊗ t ⊗ t`, and
kill the remaining weights (`tensor:su-cubic-cohomology`).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

omit [Fintype K] in
theorem levi_tvec {V : Type} [AddCommGroup V] [Module K V]
    {ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V} {e} {a b : ℕ} {N : ℤ}
    (h : IsBlock3 ρ e a N b) (A : (⊤ : Subgroup (GL (Fin m) K))) :
    ρ A (tvec e) = ((dch K m N A : Kˣ) : K) • tvec e := by
  have ht : e (tvec e) = (0, (1, 0)) := e.apply_symm_apply _
  apply e.injective
  rw [h A, map_smul, ht]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change bas _ _ A 0 = _
    simp
  · change chr (dch K m N) A 1 = _
    simp [chr_apply]
  · change bas _ _ A 0 = _
    simp

theorem special_wt (β : Fin 3 × Fin 3 × Fin 3) (h : SpecialB β) : wt3 β = 4 := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- **The cubic quotient on the odd-dimensional unitary parabolic, abstract form** (`tensor:su-cubic-cohomology`). -/
theorem odd_core (hm : 12 ≤ m) (hGL : GLInputs (K := K) (⊤ : Subgroup (GL (Fin m) K)))
    {G : Type} [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₁]
    [FiniteDimensional K V₂] [FiniteDimensional K V₃] (ρ₁ : Representation K G V₁)
    (ρ₂ : Representation K G V₂) (ρ₃ : Representation K G V₃)
    (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃))
    {P : Type} [Group P] (ι : P →* G) (ℓ : (⊤ : Subgroup (GL (Fin m) K)) →* P)
    (υC : Matrix (Fin m) (Fin m) K → P) (s : ℕ) (hυC : ∀ X Y, υC (X + Y) = υC X * υC Y)
    (hconjC : ∀ A X, ℓ A * υC X * (ℓ A)⁻¹ =
      υC ((A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ))
    (υQ : (Fin m → K) → P) (Nχ : ℤ)
    (hQadd : ∀ X Y, ∃ Z, υQ X * υQ Y = υQ (X + Y) * υC Z)
    (hQconj : ∀ A X, ∃ Z, ℓ A * υQ X * (ℓ A)⁻¹ =
      υQ ((((dch K m Nχ A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X)) * υC Z)
    (hdec : ∀ g, ∃ A X Z, g = ℓ A * υQ X * υC Z)
    (e₁ : V₁ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
    (e₂ : V₂ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
    (e₃ : V₃ ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}
    (hb₁ : IsBlock3 (ρ₁.comp (ι.comp ℓ)) e₁ a₁ N₁ b₁)
    (hb₂ : IsBlock3 (ρ₂.comp (ι.comp ℓ)) e₂ a₂ N₂ b₂)
    (hb₃ : IsBlock3 (ρ₃.comp (ι.comp ℓ)) e₃ a₃ N₃ b₃)
    (hN₁ : dch K m N₁ ≠ 1) (hN₂ : dch K m N₂ ≠ 1) (hN₃ : dch K m N₃ ≠ 1)
    (hNsum : dch K m (N₁ + N₂ + N₃) = 1) (hχ : ∀ a, dch K m (2 ^ a * Nχ) ≠ 1)
    (hrC₁ : ∀ Z, IsRC e₁ (ρ₁ (ι (υC Z)))) (hrC₂ : ∀ Z, IsRC e₂ (ρ₂ (ι (υC Z))))
    (hrC₃ : ∀ Z, IsRC e₃ (ρ₃ (ι (υC Z))))
    (hrQ₁ : ∀ X, IsRQ e₁ (ρ₁ (ι (υQ X))) (vtw a₁ X))
    (hrQ₂ : ∀ X, IsRQ e₂ (ρ₂ (ι (υQ X))) (vtw a₂ X))
    (hrQ₃ : ∀ X, IsRQ e₃ (ρ₃ (ι (υQ X))) (vtw a₃ X)) :
    H1QuotZero ((cubeRep ρ₁ ρ₂ ρ₃).comp ι) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  classical
  set ψ := ι.comp ℓ
  set ρP := (cubeRep ρ₁ ρ₂ ρ₃).comp ι
  set J := pairingSub ρ₁ ρ₂ ρ₃
  set π := piW3 e₁ e₂ e₃
  set ρL := tp (ρ₁.comp ψ) (tp (ρ₂.comp ψ) (ρ₃.comp ψ))
  have hρL : ∀ A w, ρL A w = ρP (ℓ A) w := fun _ _ => rfl
  have hJ : ∀ g, ∀ x ∈ J, ρP g x ∈ J := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨paramRep ρ₁ ρ₂ ρ₃ (ι g) y, LinearMap.congr_fun (pairingMap_equivariant ρ₁ ρ₂ ρ₃ (ι g)) y⟩
  have hJL : ∀ A, ∀ x ∈ J, ρL A x ∈ J := fun A x hx => hJ (ℓ A) x hx
  -- the Levi step (`tensor:su-cubic-cohomology`)
  have hEq : ρP.comp ℓ = ρL := MonoidHom.ext fun _ => rfl
  have hEq' : ρP.comp ℓ = (cubeRep ρ₁ ρ₂ ρ₃).comp ψ := MonoidHom.comp_assoc _ _ _
  have hL : H1QuotZero (ρP.comp ℓ) ⊤ J.toAddSubgroup := by
    have T1 : H1Zero (ρP.comp ℓ) := by
      rw [hEq]
      exact levi3_h1 hGL (by omega) hb₁ hb₂ hb₃
    have J2 : H2QuotZero (ρP.comp ℓ) J.toAddSubgroup ⊥ := by
      rw [hEq']
      exact pairing_h2 ψ ρ₁ ρ₂ ρ₃ hinj (levi3_h2 hGL (by omega) hb₁)
        (levi3_h2 hGL (by omega) hb₂) (levi3_h2 hGL (by omega) hb₃)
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
  -- the weights (`tensor:su-cubic-cohomology`)
  have hπL : ∀ d A w, π d (ρP (ℓ A) w) = ρP (ℓ A) (π d w) := fun d A w =>
    piW3_comm_levi hb₁ hb₂ hb₃ d A w
  have hP₁ : ∀ η ∈ pB₁ ρ₂ ρ₃, PairWt2 e₂ e₃ η := fun η hη =>
    pairWt2_of_inv hGL (by omega) hb₂ hb₃ η fun A => hη (ψ A)
  have hP₂ : ∀ η ∈ pB₂ ρ₁ ρ₃, PairWt2 e₁ e₃ η := fun η hη =>
    pairWt2_of_inv hGL (by omega) hb₁ hb₃ η fun A => hη (ψ A)
  have hP₃ : ∀ η ∈ pB₃ ρ₁ ρ₂, PairWt2 e₁ e₂ η := fun η hη =>
    pairWt2_of_inv hGL (by omega) hb₁ hb₂ η fun A => hη (ψ A)
  have hπJ : ∀ d w, w ∈ J → π d w ∈ J := fun d w hw =>
    (piW3_pairing e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ hP₁ hP₂ hP₃ d w hw).1
  have hJ5 : ∀ w ∈ J, π 5 w = 0 := fun w hw =>
    (piW3_pairing e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ hP₁ hP₂ hP₃ 5 w hw).2 le_rfl
  have hπUC : ∀ Z d d' w, d' ≤ d → π d' (ρP (υC Z) (π d w) - π d w) = 0 := fun Z d d' w hd =>
    piW3_rad e₁ e₂ e₃ _ _ _ (rc_uni _ _ (hrC₁ Z)) (rc_uni _ _ (hrC₂ Z)) (rc_uni _ _ (hrC₃ Z))
      d d' hd w
  have hπUQ : ∀ X d d' w, d' ≤ d → π d' (ρP (υQ X) (π d w) - π d w) = 0 := fun X d d' w hd =>
    piW3_rad e₁ e₂ e₃ _ _ _ (rq_uni _ _ (hrQ₁ X)) (rq_uni _ _ (hrQ₂ X)) (rq_uni _ _ (hrQ₃ X))
      d d' hd w
  have hππ : ∀ d w, π d (π d w) = π d w := fun d w => by rw [piW3_mul, iteT rfl]
  -- normalize the cocycle on the Levi
  intro c _ hc
  have hc' : ∀ g h, c (g * h) - (c g + ρP g (c h)) ∈ J := fun g h => hc g h
  obtain ⟨b₀, -, hb₀⟩ := hL (fun A => c (ℓ A)) (fun _ => AddSubgroup.mem_top _) fun A B => by
    simpa using hc' (ℓ A) (ℓ B)
  -- a cocycle minus a coboundary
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
  -- the center (`tensor:su-cubic-cohomology`)
  have hHVC : ∀ d, ∀ f : Matrix (Fin m) (Fin m) K → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ X, π d (f X) = f X) → (∀ X Y, f (X + Y) - (f X + f Y) ∈ J) →
      (∀ (A : (⊤ : Subgroup (GL (Fin m) K))) X,
        f ((A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ) - ρP (ℓ A) (f X) ∈ J) →
      ∀ X, f X ∈ J := by
    intro d f _ hadd heq
    refine add_hom_mem (⊤ : Subgroup (GL (Fin m) K)) ρL J hJL s (fun a => ?_) (fun a => ?_) f
      hadd heq
    · exact cen_h0 hGL (by omega) a (a + s) hb₁ hb₂ hb₃ hN₁ hN₂ hN₃
    · have := pairing_pre_h1 ψ _ ρ₁ ρ₂ ρ₃ hinj (cen_h1 hGL (by omega) a (a + s) hb₁)
        (cen_h1 hGL (by omega) a (a + s) hb₂) (cen_h1 hGL (by omega) a (a + s) hb₃)
      exact this
  have hcC : ∀ Z, c₁ (υC Z) ∈ J :=
    radical_mem_of_grading ρP J hJ ℓ υC hυC _ hconjC 7 π (piW3_sum e₁ e₂ e₃) (piW3_mul e₁ e₂ e₃)
      hπL hπUC hπJ hHVC c₁ hc₁ hc₁L
  -- central elements change cocycle values only modulo `J` (`tensor:su-cubic-cohomology`)
  have hcz : ∀ c' : P → V₁ ⊗[K] (V₂ ⊗[K] V₃), (∀ g h, c' (g * h) - (c' g + ρP g (c' h)) ∈ J) →
      (∀ Z, c' (υC Z) ∈ J) → ∀ g Z, c' (g * υC Z) - c' g ∈ J := by
    intro c' hc'' hC g Z
    have e : c' (g * υC Z) - c' g =
        (c' (g * υC Z) - (c' g + ρP g (c' (υC Z)))) + ρP g (c' (υC Z)) := by abel
    rw [e]
    exact J.add_mem (hc'' g (υC Z)) (hJ g _ (hC Z))
  set act : (⊤ : Subgroup (GL (Fin m) K)) → (Fin m → K) → (Fin m → K) :=
    fun A X => (((dch K m Nχ A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X) with hact
  have happ : ∀ c' : P → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ g h, c' (g * h) - (c' g + ρP g (c' h)) ∈ J) → (∀ Z, c' (υC Z) ∈ J) →
      (∀ X Y, c' (υQ (X + Y)) - c' (υQ X * υQ Y) ∈ J) ∧
        ∀ A X, c' (υQ (act A X)) - c' (ℓ A * υQ X * (ℓ A)⁻¹) ∈ J := by
    intro c' hc'' hC
    refine ⟨fun X Y => ?_, fun A X => ?_⟩
    · obtain ⟨Z, hZ⟩ := hQadd X Y
      rw [hZ]
      have := J.neg_mem (hcz c' hc'' hC (υQ (X + Y)) Z)
      rwa [neg_sub] at this
    · obtain ⟨Z, hZ⟩ := hQconj A X
      rw [hZ]
      have := J.neg_mem (hcz c' hc'' hC (υQ (act A X)) Z)
      rwa [neg_sub] at this
  have h1Q : ∀ a, H1QuotZero (tp (parD (chiA (dch K m Nχ) a) a) ρL) (tJV J).toAddSubgroup ⊥ :=
    fun a => pairing_pre_h1V ψ _ ρ₁ ρ₂ ρ₃ hinj (quo_h1 (by omega) Nχ a hb₁)
      (quo_h1 (by omega) Nχ a hb₂) (quo_h1 (by omega) Nχ a hb₃)
  -- the weights other than four on the quotient radical (`tensor:su-cubic-cohomology`)
  have hstepA : ∀ c' : P → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ g h, c' (g * h) - (c' g + ρP g (c' h)) ∈ J) → (∀ A, c' (ℓ A) ∈ J) →
      (∀ Z, c' (υC Z) ∈ J) → ∀ d, (∀ β, wt3 β = d → ¬ SpecialB β) →
      (∀ X, ∀ e < d, π e (c' (υQ X)) ∈ J) → ∀ X, π d (c' (υQ X)) ∈ J := by
    intro c' hc'' hL' hC d hd hlow
    obtain ⟨happ1, happ2⟩ := happ c' hc'' hC
    obtain ⟨hadd, heq⟩ := lead_props ρP J hJ ℓ υQ act 7 π (piW3_sum e₁ e₂ e₃) hπL hπUQ hπJ c'
      hc'' hL' happ1 happ2 d hlow
    exact quo_nomap hGL (by omega) hb₁ hb₂ hb₃ Nχ hχ J hJL h1Q d (hπJ d) hd
      (fun X => π d (c' (υQ X))) (fun X => hππ d _) hadd heq
  have hnospec : ∀ d, d ≠ 4 → ∀ β, wt3 β = d → ¬ SpecialB β :=
    fun d hd β hw hs => hd (hw ▸ special_wt β hs)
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
  -- the weight-four term (`tensor:su-cubic-cohomology`)
  obtain ⟨happ1, happ2⟩ := happ c₁ hc₁ hcC
  obtain ⟨hadd4, heq4⟩ := lead_props ρP J hJ ℓ υQ act 7 π (piW3_sum e₁ e₂ e₃) hπL hπUQ hπJ c₁
    hc₁ hc₁L happ1 happ2 4 hlow4
  obtain ⟨μ₁, μ₂, μ₃, hμ⟩ := quo_wt4 hGL (by omega) hb₁ hb₂ hb₃ Nχ hχ J hJL h1Q (hπJ 4)
    (fun X => π 4 (c₁ (υQ X))) (fun X => hππ 4 _) hadd4 heq4
  set F : (Fin m → K) → V₁ ⊗[K] (V₂ ⊗[K] V₃) := fun X => ιs₁ e₁ e₂ e₃ (μ₁ • vtw a₁ X) +
    ιs₂ e₁ e₂ e₃ (μ₂ • vtw a₂ X) + ιs₃ e₁ e₂ e₃ (μ₃ • vtw a₃ X) with hFdef
  have hF5 : ∀ X, π 5 (F X) = 0 := by
    intro X
    simp only [hFdef, map_add, ιs₁_apply, ιs₂_apply, ιs₃_apply]
    rw [piW3_blk e₁ e₂ e₃ (bq3_uvec e₁ _) (bq3_tvec e₂) (bq3_tvec e₃),
      piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_uvec e₂ _) (bq3_tvec e₃),
      piW3_blk e₁ e₂ e₃ (bq3_tvec e₁) (bq3_tvec e₂) (bq3_uvec e₃ _)]
    simp
  -- the commutation identity in weight five (`tensor:su-cubic-cohomology`)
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
  obtain ⟨h21, h31⟩ := gammas_eq e₁ e₂ e₃ (by omega) a₁ a₂ a₃ (fun X => ρ₁ (ι (υQ X)))
    (fun X => ρ₂ (ι (υQ X))) (fun X => ρ₃ (ι (υQ X))) hrQ₁ hrQ₂ hrQ₃ μ₁ μ₂ μ₃
    (fun X Y k l => hcomm (Φ₁₂ e₁ e₂ e₃ k l) (Φ₁₂_piW3 e₁ e₂ e₃ k l) X Y)
    (fun X Y k l => hcomm (Φ₁₃ e₁ e₂ e₃ k l) (Φ₁₃_piW3 e₁ e₂ e₃ k l) X Y)
  -- the coboundary of `γ t ⊗ t ⊗ t` (`tensor:su-cubic-cohomology`)
  set b₁ : V₁ ⊗[K] (V₂ ⊗[K] V₃) := μ₁ • ttt e₁ e₂ e₃ with hb₁def
  have hb₁L : ∀ A, ρP (ℓ A) b₁ = b₁ := by
    intro A
    have ht₁ : ρ₁ (ψ A) (tvec e₁) = ((dch K m N₁ A : Kˣ) : K) • tvec e₁ := levi_tvec hb₁ A
    have ht₂ : ρ₂ (ψ A) (tvec e₂) = ((dch K m N₂ A : Kˣ) : K) • tvec e₂ := levi_tvec hb₂ A
    have ht₃ : ρ₃ (ψ A) (tvec e₃) = ((dch K m N₃ A : Kˣ) : K) • tvec e₃ := levi_tvec hb₃ A
    have hθ : ((dch K m N₁ A : Kˣ) : K) * (((dch K m N₂ A : Kˣ) : K) *
        ((dch K m N₃ A : Kˣ) : K)) = 1 := by
      have := congrArg (fun χ : (⊤ : Subgroup (GL (Fin m) K)) →* Kˣ => ((χ A : Kˣ) : K)) hNsum
      simp only [dch_add, MonoidHom.mul_apply, Units.val_mul, MonoidHom.one_apply,
        Units.val_one] at this
      rw [← this]
      ring
    have : ρP (ℓ A) (ttt e₁ e₂ e₃) = ttt e₁ e₂ e₃ := by
      change TensorProduct.map (ρ₁ (ψ A)) (TensorProduct.map (ρ₂ (ψ A)) (ρ₃ (ψ A)))
        (tvec e₁ ⊗ₜ (tvec e₂ ⊗ₜ tvec e₃)) = _
      have key : ∀ a b c : K, (a • tvec e₁) ⊗ₜ[K] ((b • tvec e₂) ⊗ₜ[K] (c • tvec e₃)) =
          (a * (b * c)) • ttt e₁ e₂ e₃ := by
        intro a b c
        simp only [ttt, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
        congr 1
        ring
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, ht₁, ht₂, ht₃, key, hθ, one_smul]
    rw [hb₁def, map_smul, this]
  have hb₁C : ∀ Z, ρP (υC Z) b₁ = b₁ := by
    intro Z
    have : ρP (υC Z) (ttt e₁ e₂ e₃) = ttt e₁ e₂ e₃ := by
      change TensorProduct.map (ρ₁ (ι (υC Z))) (TensorProduct.map (ρ₂ (ι (υC Z)))
        (ρ₃ (ι (υC Z)))) (tvec e₁ ⊗ₜ (tvec e₂ ⊗ₜ tvec e₃)) = _
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, rc_t e₁ _ (hrC₁ Z), rc_t e₂ _ (hrC₂ Z),
        rc_t e₃ _ (hrC₃ Z)]
    rw [hb₁def, map_smul, this]
  have hFX : ∀ X, F X = μ₁ • (ιs₁ e₁ e₂ e₃ (vtw a₁ X) + ιs₂ e₁ e₂ e₃ (vtw a₂ X) +
      ιs₃ e₁ e₂ e₃ (vtw a₃ X)) := by
    intro X
    simp only [hFdef, h21, h31, map_smul, smul_add]
  have hb₁Q : ∀ X, (∀ d < 4, π d (ρP (υQ X) b₁ - b₁) = 0) ∧ π 4 (ρP (υQ X) b₁ - b₁) = F X := by
    intro X
    have e : ρP (υQ X) b₁ - b₁ = μ₁ • (TensorProduct.map (ρ₁ (ι (υQ X)))
        (TensorProduct.map (ρ₂ (ι (υQ X))) (ρ₃ (ι (υQ X)))) (ttt e₁ e₂ e₃) - ttt e₁ e₂ e₃) := by
      rw [hb₁def, map_smul, smul_sub]
      rfl
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [e, map_smul, piW3_act_ttt_lt e₁ e₂ e₃ (hrQ₁ X) (hrQ₂ X) (hrQ₃ X) d hd, smul_zero]
    · rw [e, map_smul, piW3_act_ttt_four e₁ e₂ e₃ (hrQ₁ X) (hrQ₂ X) (hrQ₃ X), hFX]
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
