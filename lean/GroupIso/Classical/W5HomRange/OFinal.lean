import GroupIso.Classical.W5HomRange.OSetup

/-!
# Maps from a basic module into a cubic module of one orthogonal factor

The orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range` (`tensor:insertion-support`),
namespace `GroupIso.W5HomRange`: `same_factor_hom_range_orthogonal`.

Let `D_k = Ω(Q)`, `p` odd, `n ≥ 64`, and `φ : S → T₁ ⊗ T₂ ⊗ T₃` a `D`-map, all four modules natural,
dual or twisted modules of the factor `k`. Choose an orthogonal frame `P` of `Q` with an
orthonormal block `R` of more than sixteen vectors (`orth_frame_R`) and the module frames
`tw(P) D` in which every element acts by `M^{[r]}`, `M = P⁻¹ g P` (`twFrame_act`). Products of two
reflections of equal value lie in `Ω(Q)`, so the coordinates of every intertwiner satisfy the
reflection equations at tuples avoiding two fresh indices (`orthEqs_of_equiv`). Then:

1. on `R` the coordinates of `φ` have the closed form `model α β γ δ'` (signs and swaps,
   `closed_form_R`), and a nonzero `α` (`β`, `γ`) forces equal twists at the source and the
   remaining position and at the paired positions (`o_alpha_cond`);
2. `Ψ = φ - α φ_A - β φ_B - γ φ_C` (insertions of the twisted inverse Gram tensors `etaW`, which
   are invariants) is again an intertwiner; its coordinates on `R` are `δ' Σ_a e_a^{⊗3}`, so
   `δ' = 0` (`o_delta_zero`), and they vanish off `R` (`o_induct`, with the reflections in
   `e_z - s e_x - t e_y`);
3. hence `φ = α φ_A + β φ_B + γ φ_C`, whose image lies in `J(T)`.

A coordinate computation in place of the paper's currying argument (`tensor:insertion-support`); no
citation. It divides only by two.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical QuadraticMap
open scoped TensorProduct

section Psi

variable {K : Type} [Field K] {n : ℕ}

/-- `x ↦ x ⊗ η`. -/
noncomputable def psiA (η : (Fin n → K) ⊗[K] (Fin n → K)) :
    (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
  (TensorProduct.mk K _ _).flip η

/-- `x ↦ κ₂(η ⊗ x)`. -/
noncomputable def psiB (η : (Fin n → K) ⊗[K] (Fin n → K)) :
    (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
  kappa₂ ∘ₗ TensorProduct.mk K _ _ η

/-- `x ↦ κ₃(η ⊗ x)`. -/
noncomputable def psiC (η : (Fin n → K) ⊗[K] (Fin n → K)) :
    (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
  kappa₃ ∘ₗ TensorProduct.mk K _ _ η

theorem conjMapF_conj (P₀ P₁ P₂ P₃ : GL (Fin n) K)
    (ψ : (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :
    conjMapF P₀ P₁ P₂ P₃ (map3 P₁ P₂ P₃ ∘ₗ ψ ∘ₗ Matrix.toLin' (Units.val P₀⁻¹)) = ψ := by
  refine LinearMap.ext fun x => ?_
  simp only [conjMapF, LinearMap.comp_apply, Matrix.toLin'_apply, map3_map3,
    Matrix.mulVec_mulVec]
  simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, map3_one]
  rfl

end Psi

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] in
/-- An intertwiner of the frame actions gives an intertwiner. -/
theorem matEquiv_of_frame (h2 : (2 : K) ≠ 0) (k : Fin t) (Q : QuadraticForm K (Fin (ns k) → K))
    (hk : Fm k = .orthogonal Q) (P : GL (Fin (ns k)) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) (hw : ∀ i, wts Q P i ≠ 0)
    (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (ψ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hψ : ∀ M : GL (Fin (ns k)) K, (M : Matrix _ _ K)ᵀ * diagonal (wts Q P) * (M : Matrix _ _ K) =
      diagonal (wts Q P) → ∀ x,
      ψ ((M : Matrix _ _ K).map (iterateFrobenius K p r₀) *ᵥ x) =
        map3 ((M : Matrix _ _ K).map (iterateFrobenius K p r₁))
          ((M : Matrix _ _ K).map (iterateFrobenius K p r₂))
          ((M : Matrix _ _ K).map (iterateFrobenius K p r₃)) (ψ x)) :
    MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃
      (map3 (twFrame p P (wts Q P) hw r₁ d₁) (twFrame p P (wts Q P) hw r₂ d₂)
        (twFrame p P (wts Q P) hw r₃ d₃) ∘ₗ ψ ∘ₗ
        Matrix.toLin' (Units.val (twFrame p P (wts Q P) hw r₀ d₀)⁻¹)) := by
  intro g
  have hfull : ∀ x : GL (Fin (ns k)) K, x ∈ (Fm k).full → x ∈ oG Q := by
    rw [hk]; exact fun x hx => hx
  have hM := frame_orth h2 P hP (hfull _ ((Fm k).derived_le_full (g k).2))
  have hact := fun r d => twFrame_act (p := p) h2 k Q hk P hP hw r d g
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
  exact conjF_equiv _ _ _ _ ψ (hψ _ hM) (hact r₀ d₀) (hact r₁ d₁) (hact r₂ d₂) (hact r₃ d₃) x

omit [Fintype K] in
/-- The image of a frame pairing tensor is an invariant. -/
theorem etaW_mem (h2 : (2 : K) ≠ 0) (k : Fin t) (Q : QuadraticForm K (Fin (ns k) → K))
    (hk : Fm k = .orthogonal Q) (P : GL (Fin (ns k)) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) (hw : ∀ i, wts Q P i ≠ 0)
    {r r' : ℕ} {d d' : Bool}
    (hrr : ∀ c, iterateFrobenius K p r c = iterateFrobenius K p r' c) :
    TensorProduct.map (Matrix.toLin' (twFrame p P (wts Q P) hw r d : Matrix _ _ K))
        (Matrix.toLin' (twFrame p P (wts Q P) hw r' d' : Matrix _ _ K))
        (etaW (iterateFrobenius K p r) (wts Q P)) ∈
      ((sRep (Fm := Fm) p (k, r, d)).tprod (sRep (Fm := Fm) p (k, r', d'))).invariants := by
  intro g
  have hfull : ∀ x : GL (Fin (ns k)) K, x ∈ (Fm k).full → x ∈ oG Q := by
    rw [hk]; exact fun x hx => hx
  have hM := frame_orth h2 P hP (hfull _ ((Fm k).derived_le_full (g k).2))
  rw [Representation.tprod_apply, sRep_apply_toLin', sRep_apply_toLin']
  exact frame_map_fixed _ (twFrame_act (p := p) h2 k Q hk P hP hw r d g)
    (twFrame_act (p := p) h2 k Q hk P hP hw r' d' g)
    (etaW_fixed _ _ hrr _ hw _ hM)

/-- **Maps from a basic module into a cubic module of one orthogonal factor** (the orthogonal
case of `tensor:insertion-support`). In odd characteristic, if the factor `k` is `Ω(Q)` with at least
sixty-four dimensions, every `D`-map `φ : V_{d₀}^{[r₀]} → T₁ ⊗ T₂ ⊗ T₃` from a basic module of the
factor `k` into a cubic module of three basic modules of the factor `k` has image in `J(T)`. -/
theorem same_factor_hom_range_orthogonal (hp : p ≠ 2) (k : Fin t) (hn : 64 ≤ ns k)
    (Q : QuadraticForm K (Fin (ns k) → K)) (hk : Fm k = .orthogonal Q)
    (hV : (ClForm.orthogonal Q : ClForm K (ns k)).Valid) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  classical
  have h2 := two_ne_zero_of_ne (K := K) hp
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  obtain ⟨P, hP, R, hRc, hR⟩ := orth_frame_R hp Q hV (by omega)
  have hw : ∀ i, wts Q P i ≠ 0 := P6bDerTr.map_col_ne_zero hV P hP
  set w := wts Q P
  set P₀ := twFrame p P w hw r₀ d₀
  set P₁ := twFrame p P w hw r₁ d₁
  set P₂ := twFrame p P w hw r₂ d₂
  set P₃ := twFrame p P w hw r₃ d₃
  have hφ' : MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ := fun g => by
    have := hφ g
    rwa [sRep_apply_toLin', cubeRep_eq_map3] at this
  -- four distinct indices of `R`
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy, -, -⟩ := exists_fresh2 R ∅ (by simp; omega)
  obtain ⟨z₀, s₀, hz₀, hs₀, hzs, hzT, hsT⟩ := exists_fresh2 R {x₀, y₀} (by
    have := Finset.card_le_two (a := x₀) (b := y₀); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzT hsT
  -- the closed form of `φ` on `R`
  set F : Fin (ns k) → Fin (ns k) → Fin (ns k) → Fin (ns k) → K :=
    fun a i j l => cf i j l (conjMapF P₀ P₁ P₂ P₃ φ (ev a)) with hFdef
  have hEF : OrthEqs w R (iterateFrobenius K p r₀) (iterateFrobenius K p r₁)
      (iterateFrobenius K p r₂) (iterateFrobenius K p r₃) F :=
    orthEqs_of_equiv hp k Q hk P hP hw R hR r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ'
  set α := F x₀ x₀ y₀ y₀
  set β := F x₀ y₀ x₀ y₀
  set γ := F x₀ y₀ y₀ x₀
  set δ' := F x₀ x₀ x₀ x₀ - α - β - γ
  have hcf : ∀ a ∈ R, ∀ i ∈ R, ∀ j ∈ R, ∀ l ∈ R, F a i j l = model α β γ δ' a i j l :=
    fun a ha i hi j hj l hl => closed_form_R h2 (by omega)
      (fun x hx => sign_eq hEF hR (by omega) hx)
      (fun x hx y hy hxy' => swap_eq hEF hR (by omega) h2 hx hy hxy') hx₀ hy₀ hxy ha hi hj hl
  have hα := fun h => o_alpha_cond hEF hR (by omega) h2 hcf hx₀ hy₀ hz₀ hxy
    (Ne.symm hzT.1) (Ne.symm hzT.2) h
  have hβ := fun h => o_beta_cond hEF hR (by omega) h2 hcf hx₀ hy₀ hz₀ hxy
    (Ne.symm hzT.1) (Ne.symm hzT.2) h
  have hγ := fun h => o_gamma_cond hEF hR (by omega) h2 hcf hx₀ hy₀ hz₀ hxy
    (Ne.symm hzT.1) (Ne.symm hzT.2) h
  -- the insertion terms
  set ψA := psiA (etaW (iterateFrobenius K p r₂) w)
  set ψB := psiB (etaW (iterateFrobenius K p r₁) w)
  set ψC := psiC (etaW (iterateFrobenius K p r₁) w)
  set φA := map3 P₁ P₂ P₃ ∘ₗ ψA ∘ₗ Matrix.toLin' (Units.val P₀⁻¹)
  set φB := map3 P₁ P₂ P₃ ∘ₗ ψB ∘ₗ Matrix.toLin' (Units.val P₀⁻¹)
  set φC := map3 P₁ P₂ P₃ ∘ₗ ψC ∘ₗ Matrix.toLin' (Units.val P₀⁻¹)
  have hmapeq : ∀ (f g : K →+* K), (∀ c, f c = g c) → ∀ M : Matrix (Fin (ns k)) (Fin (ns k)) K,
      M.map f = M.map g := fun f g h M => by ext; simp [h]
  have hAeq : α ≠ 0 → MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φA := fun h =>
    matEquiv_of_frame h2 k Q hk P hP hw r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ ψA fun M hM x => by
      simp only [ψA, psiA, LinearMap.flip_apply, TensorProduct.mk_apply, map3_tmul,
        etaW_fixed _ _ (hα h).2 w hw _ hM, hmapeq _ _ (hα h).1]
  have hBeq : β ≠ 0 → MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φB := fun h =>
    matEquiv_of_frame h2 k Q hk P hP hw r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ ψB fun M hM x => by
      simp only [ψB, psiB, LinearMap.comp_apply, TensorProduct.mk_apply, map3_kappa₂,
        etaW_fixed _ _ (hβ h).2 w hw _ hM, hmapeq _ _ (hβ h).1]
  have hCeq : γ ≠ 0 → MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φC := fun h =>
    matEquiv_of_frame h2 k Q hk P hP hw r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ ψC fun M hM x => by
      simp only [ψC, psiC, LinearMap.comp_apply, TensorProduct.mk_apply, map3_kappa₃,
        etaW_fixed _ _ (fun c => ((hγ h).2 c).symm) w hw _ hM, hmapeq _ _ (hγ h).1]
  set Ψ := φ - α • φA - β • φB - γ • φC
  have hterm : ∀ (c : K) (φX : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K)))),
      (c ≠ 0 → MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φX) →
      MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (c • φX) := by
    intro c φX h g
    by_cases hc : c = 0
    · simp [hc]
    · rw [LinearMap.smul_comp, LinearMap.comp_smul, h hc g]
  have hΨ : MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ Ψ := by
    intro g
    simp only [Ψ, LinearMap.sub_comp, LinearMap.comp_sub, hφ' g, hterm α φA hAeq g,
      hterm β φB hBeq g, hterm γ φC hCeq g]
  -- the coordinates of `Ψ`
  set G : Fin (ns k) → Fin (ns k) → Fin (ns k) → Fin (ns k) → K :=
    fun a i j l => cf i j l (conjMapF P₀ P₁ P₂ P₃ Ψ (ev a)) with hGdef
  have hEG : OrthEqs w R (iterateFrobenius K p r₀) (iterateFrobenius K p r₁)
      (iterateFrobenius K p r₂) (iterateFrobenius K p r₃) G :=
    orthEqs_of_equiv hp k Q hk P hP hw R hR r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ Ψ hΨ
  have hconj : conjMapF P₀ P₁ P₂ P₃ Ψ =
      conjMapF P₀ P₁ P₂ P₃ φ - α • ψA - β • ψB - γ • ψC := by
    have hl : ∀ (A B : (Fin (ns k) → K) →ₗ[K]
        ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K)))) (c : K),
        conjMapF P₀ P₁ P₂ P₃ (A - c • B) = conjMapF P₀ P₁ P₂ P₃ A - c • conjMapF P₀ P₁ P₂ P₃ B :=
      fun A B c => by
        simp only [conjMapF, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp,
          LinearMap.comp_smul]
    simp only [Ψ, hl, φA, φB, φC, conjMapF_conj]
  have hGv : ∀ a i j l, G a i j l = F a i j l - α * cf i j l (ψA (ev a)) -
      β * cf i j l (ψB (ev a)) - γ * cf i j l (ψC (ev a)) := fun a i j l => by
    simp only [hGdef, hFdef, hconj, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      map_smul, smul_eq_mul]
  have hGR : ∀ a ∈ R, ∀ i ∈ R, ∀ j ∈ R, ∀ l ∈ R,
      G a i j l = if i = a ∧ j = a ∧ l = a then δ' else 0 := by
    intro a ha i hi j hj l hl
    rw [hGv, hcf a ha i hi j hj l hl]
    simp only [ψA, ψB, ψC, psiA, psiB, psiC, LinearMap.flip_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, cf_tmul_etaW, cf_kappa₂_etaW, cf_kappa₃_etaW, hR j hj, hR i hi,
      map_one, inv_one, model]
    split_ifs <;> ring
  have hδ : δ' = 0 := o_delta_zero hEG hR (by omega) h2 hGR hx₀ hy₀ hz₀ hs₀ hxy
    (Ne.symm hzT.1) (Ne.symm hsT.1) (Ne.symm hzT.2) (Ne.symm hsT.2) hzs
  -- `G` vanishes
  have hG0 : ∀ a i j l, G a i j l = 0 := by
    refine o_induct R G (fun a i j l ha hi hj hl => by
      rw [hGR a ha i hi j hj l hl, hδ]; simp) fun z hz T hT => ?_
    obtain ⟨x, y, hxR, hyR, hxy', hxT, hyT⟩ := exists_fresh2 R T (by omega)
    obtain ⟨p', q', hp', hq', hpq', hpT, hqT⟩ := exists_fresh2 R (insert x (insert y T)) (by
      have := Finset.card_insert_le x (insert y T)
      have := Finset.card_insert_le y T
      omega)
    simp only [Finset.mem_insert, not_or] at hpT hqT
    obtain ⟨s, s', hs, hss⟩ : ∃ s s' : K, s ≠ 0 ∧ s * s + s' * s' = w z := by
      obtain ⟨s, s', h⟩ := P6bDerTr.exists_sq_add_sq hK (w z)
      by_cases h0 : s = 0
      · refine ⟨s', 0, fun h' => hw z ?_, by rw [← h, h0]; ring⟩
        show w z = 0
        rw [← h, h0, h']; ring
      · exact ⟨s, s', h0, h⟩
    have hzx : z ≠ x := fun h => hz (h ▸ hxR)
    have hzy : z ≠ y := fun h => hz (h ▸ hyR)
    have hpz : p' ≠ z := fun h => hz (h ▸ hp')
    have hqz : q' ≠ z := fun h => hz (h ▸ hq')
    refine ⟨x, y, _, _, _, _, hxT, hyT, testMats_refl R w (iterateFrobenius K p r₀)
      (iterateFrobenius K p r₁) (iterateFrobenius K p r₂) (iterateFrobenius K p r₃) hxR hyR hzx hzy
      hxy'
      (hR x hxR) (hR y hyR) (hw z) h2 hs hss, fun a i j l ha hi hj hl => ?_⟩
    have hu : Qw w (uz z x y s s') ≠ 0 := by
      rw [Qw_uz w hzx hzy hxy' (hR x hxR) (hR y hyR), add_assoc, hss, ← two_mul]
      exact mul_ne_zero h2 (hw z)
    have hfr : ∀ c, c ∈ insert x T → c ≠ p' ∧ c ≠ q' := by
      intro c hc
      simp only [Finset.mem_insert] at hc
      rcases hc with rfl | hc
      · exact ⟨Ne.symm hpT.1, Ne.symm hqT.1⟩
      · exact ⟨fun h => hpT.2.2 (h ▸ hc), fun h => hqT.2.2 (h ▸ hc)⟩
    exact hEG _ p' q' hu hp' hq' hpq' (by simp [uz_apply, hpz, hpT.1, hpT.2.1])
      (by simp [uz_apply, hqz, hqT.1, hqT.2.1]) a i j l (hfr a ha).1 (hfr a ha).2
      (hfr i hi).1 (hfr i hi).2 (hfr j hj).1 (hfr j hj).2 (hfr l hl).1 (hfr l hl).2
  -- hence `Ψ = 0`
  have hc0 : conjMapF P₀ P₁ P₂ P₃ Ψ = 0 := by
    refine (Pi.basisFun K (Fin (ns k))).ext fun a => ?_
    rw [Pi.basisFun_apply, LinearMap.zero_apply]
    exact cf_ext fun i j l => by rw [map_zero]; exact hG0 a i j l
  have hΨ0 : ∀ v, Ψ v = 0 := fun v => by
    rw [conjMapF_inv P₀ P₁ P₂ P₃ Ψ v, hc0, LinearMap.zero_apply, map_zero]
  -- the image
  rintro _ ⟨v, rfl⟩
  have hv : φ v = α • φA v + β • φB v + γ • φC v := by
    have h := hΨ0 v
    simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply] at h
    rw [show φ v = (φ v - α • φA v - β • φB v - γ • φC v) + α • φA v + β • φB v + γ • φC v by
      abel, h, zero_add]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : α = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    simp only [φA, ψA, psiA, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    exact conj_tmul_mem _ _ _ _ _ _ _ _
      (etaW_mem (p := p) h2 k Q hk P hP hw (d := d₂) (d' := d₃) (hα h).2)
  · by_cases h : β = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    simp only [φB, ψB, psiB, LinearMap.comp_apply, TensorProduct.mk_apply]
    exact conj_kappa₂_mem _ _ _ _ _ _ _ _
      (etaW_mem (p := p) h2 k Q hk P hP hw (d := d₁) (d' := d₃) (hβ h).2)
  · by_cases h : γ = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    simp only [φC, ψC, psiC, LinearMap.comp_apply, TensorProduct.mk_apply]
    exact conj_kappa₃_mem _ _ _ _ _ _ _ _
      (etaW_mem (p := p) h2 k Q hk P hP hw (d := d₁) (d' := d₂) fun c => ((hγ h).2 c).symm)

end Main

end GroupIso.W5HomRange
