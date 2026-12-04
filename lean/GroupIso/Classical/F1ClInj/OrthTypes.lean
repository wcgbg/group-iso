import GroupIso.Classical.CharTwo.OrthImage
import GroupIso.Classical.F1ClInj.SpTypes

/-!
# The indecomposable injective types of the orthogonal enveloping algebra

The completeness clause of `family:orthogonal-image` ("Its injectives are
`I_H`, `I_W`, `I_0`"), in the representation framework of `CharTwo/Common.lean`.

* `GroupIso.F1ClInj.orth_simple_maps`: every simple module over `𝓑` maps nontrivially to one of
  the three models. A simple module is a quotient of a subquotient of `T`
  (`subqData_of_simple`), hence of a factor of the invariant chain
  `0 ≤ Kω ≤ Kω + ker ℓ ≤ A ≤ A + K X ≤ Γ + K X ≤ T`; `(A + K X)/A` and `T/(Γ + K X)` are moved by
  `x` onto `Kω` and `A/Kω`. The factors are simple by the socle computations of `I_H`
  (`orth_H_socle`) and `I_W` (`orth_W_socle`), copied from `P6bC2Img.hModel` and `wModel`.
* `GroupIso.Classical.family_orthogonal_image_types`: the three models are, up to isomorphism, all
  the finite-dimensional indecomposable injective modules over the enveloping algebra `𝓑` of
  `Ω(Q)`, and they are pairwise non-isomorphic (by dimension).
* `GroupIso.Classical.family_orthogonal_projection_socle` (`family:orthogonal-projection`): the projections of `I_0` to `I_H` (`m` odd) and `I_H²` (`m` even) kill
  every class fixed by `Ω(Q)`, i.e. the scalar socle; from the socle computations of `I_0`
  (`orth_I0odd_socle`, `orth_I0even_socle`, copied from `P6bC2Img.oddModel` and `evenModel`).
-/

namespace GroupIso.F1ClInj

open GroupIso.Classical GroupIso.Classical.P6bC2Img Matrix

section Orth

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

local notation "Tn" => Matrix (Fin n) (Fin n) K

/-- **The socle of `I_H`** (`family:orthogonal-image`): a `𝓑`-submodule of `T` strictly containing
`Kω` contains `ker ℓ` (the argument of `P6bC2Img.hModel`). -/
theorem orth_H_socle (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) (M : Submodule K Tn) (hMB : ∀ b ∈ orthAlg Q, ∀ x ∈ M, b x ∈ M)
    (hlt : (K ∙ omegaMat (polarMat Q)) < M) : ellKer (polarMat Q) ≤ M := by
  have h := od_of Q hV
  intro u hu
  obtain ⟨Y, hYM, hYω⟩ := IsConcreteLE.exists_of_lt hlt
  by_cases hYA : Y ∈ (altSub : Submodule K Tn)
  · obtain ⟨v, hvω, hYv⟩ := ex_omega h hn hYω
    obtain ⟨⟨u₁, rfl⟩, huX⟩ := (mem_ellKer h _).1 hu
    have hu₁ω : pp (polarMat Q) u₁ (omegaMat (polarMat Q)) = 0 := by
      rwa [pp_sqX h, h.sqX_X] at huX
    have := hMB _ (sk_mem Q hV hu₁ω hvω) Y hYM
    rw [sk_apply, ← pp_sqX h, show sqX Y = 0 from altSub_le_symSub hYA, map_zero,
      LinearMap.zero_apply, zero_smul, zero_add] at this
    exact smul_mem_of_ne hYv this
  · obtain ⟨γ, hγ, hYγ⟩ := ex_sym h hYA
    have huX : pp (polarMat Q) (qRepX Q) u = 0 := by
      rw [pp_comm h]; exact ((mem_ellKer h u).1 hu).2
    have := hMB _ (rk_mem Q hV (ellKer_le_sym h hu) hγ (Or.inr hu) (Or.inl huX)) Y hYM
    rw [rk_apply] at this
    exact smul_mem_of_ne hYγ this

/-- **The socle of `I_W`** (`family:orthogonal-image`): a `𝓑`-submodule of `T` strictly containing
`A + K X` contains `Γ` (the argument of `P6bC2Img.wModel`). -/
theorem orth_W_socle (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) (M : Submodule K Tn) (hMB : ∀ b ∈ orthAlg Q, ∀ x ∈ M, b x ∈ M)
    (hlt : (altSub : Submodule K Tn) ⊔ K ∙ qRepX Q < M) : (symSub : Submodule K Tn) ≤ M := by
  have h := od_of Q hV
  obtain ⟨γ₀, hγ₀, hγ₀1⟩ := exists_gamma0 Q hV hn
  obtain ⟨a₁, ha₁, ha₁1⟩ := exists_alt_one h hn
  have hXa₁ : pp (polarMat Q) (qRepX Q) a₁ = 1 := by rw [pp_comm h]; exact ha₁1
  intro u hu
  have hXM : qRepX Q ∈ M :=
    hlt.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hAM : ∀ a ∈ (altSub : Submodule K Tn), a ∈ M :=
    fun a ha => hlt.le (Submodule.mem_sup_left ha)
  obtain ⟨Y, hYM, hYP⟩ := IsConcreteLE.exists_of_lt hlt
  by_cases hYΓ : Y ∈ (symSub : Submodule K Tn) ⊔ K ∙ qRepX Q
  · obtain ⟨γ', hγ', z, hz, rfl⟩ := Submodule.mem_sup.1 hYΓ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hγ'M : γ' ∈ M := by
      have := M.sub_mem hYM (M.smul_mem c hXM)
      rwa [add_sub_cancel_right] at this
    have hγ'P : γ' ∉ (altSub : Submodule K Tn) ⊔ K ∙ qRepX Q :=
      fun hh => hYP (Submodule.add_mem _ hh (Submodule.mem_sup_right
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
    obtain ⟨v, hv, hvX, hγ'v⟩ := ex_kerfQ h hγ₀ hγ₀1 hγ'P
    have hker : ∀ u' ∈ (symSub : Submodule K Tn),
        pp (polarMat Q) (qRepX Q) u' = 0 → u' ∈ M := fun u' hu' hu'X => by
      have := hMB _ (rk_mem Q hV hu' hv (Or.inl hvX) (Or.inl hu'X)) γ' hγ'M
      rw [rk_apply] at this
      exact smul_mem_of_ne hγ'v this
    have h1 : u - pp (polarMat Q) (qRepX Q) u • a₁ ∈ M :=
      hker _ (Submodule.sub_mem _ hu (Submodule.smul_mem _ _ (altSub_le_symSub ha₁))) (by
        rw [map_sub, map_smul, hXa₁, smul_eq_mul, mul_one, sub_self])
    have := M.add_mem h1 (M.smul_mem (pp (polarMat Q) (qRepX Q) u) (hAM a₁ ha₁))
    rwa [sub_add_cancel] at this
  · obtain ⟨v, hv, hYv⟩ := ex_ellKer h hn hYΓ
    have hvX : pp (polarMat Q) (qRepX Q) v = 0 := by
      rw [pp_comm h]; exact ((mem_ellKer h v).1 hv).2
    have := hMB _ (rk_mem Q hV hu (ellKer_le_sym h hv) (Or.inl hvX) (Or.inr hv)) Y hYM
    rw [rk_apply] at this
    exact smul_mem_of_ne hYv this

/-- `ker ℓ` is invariant under `End_C(T)` (any size). -/
theorem ellKer_inv_comm (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) {b : Module.End K Tn} (hb : b ∈ orthAlg Q) :
    ∀ x ∈ ellKer (polarMat Q), b x ∈ ellKer (polarMat Q) := by
  have h := od_of Q hV
  obtain ⟨hbx, c, b', hbω, hadj, -, -⟩ := orthAlg_props Q hb
  intro x hx
  obtain ⟨hxA, hxX⟩ := (mem_ellKer h x).1 hx
  rw [mem_ellKer h]
  obtain ⟨Z, rfl⟩ := hxA
  refine ⟨⟨b Z, (hbx Z).symm⟩, ?_⟩
  -- `y` commutes with `b`: `⟨b Z, ω⟩ ω = ⟨Z, ω⟩ b ω`
  have hcomm : b ∈ commutant ({sqX, yOp (polarMat Q)} : Set (Module.End K Tn)) := hb.1
  have hy0 : b * yOp (polarMat Q) = yOp (polarMat Q) * b :=
    hcomm (yOp (polarMat Q)) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hy : b (yOp (polarMat Q) Z) = yOp (polarMat Q) (b Z) := LinearMap.congr_fun hy0 Z
  rw [yOp_eq h, yOp_eq h, map_smul] at hy
  have hZ : pp (polarMat Q) Z (omegaMat (polarMat Q)) = 0 := by
    have : pp (polarMat Q) (sqX Z) (qRepX Q) = 0 := hxX
    rwa [pp_sqX h, h.sqX_X] at this
  rw [hZ, zero_smul] at hy
  have hbZ : pp (polarMat Q) (b Z) (omegaMat (polarMat Q)) = 0 :=
    (smul_eq_zero.1 hy.symm).resolve_right (omega_ne_zero h hn)
  rw [hbx, pp_sqX h, h.sqX_X]
  exact hbZ

omit [CharP K 2] in
/-- The diagonal action on `T ⊕ T` satisfies the linear relations of the action on `T`. -/
theorem prodRep_rel_n {G : Type*} [Group G] (ρ : Representation K G Tn) :
    ∀ c : G →₀ K, (c.sum fun g k => k • ρ g) = 0 →
      (c.sum fun g k => k • (prodRep ρ ρ) g) = 0 := by
  intro c hc
  have key : (c.sum fun g k => k • prodRep ρ ρ g) = diagEnd Tn (c.sum fun g k => k • ρ g) := by
    simp only [Finsupp.sum, map_sum, map_smul]
    rfl
  rw [key, hc, map_zero]

omit [CharP K 2] in
/-- The first-copy map `s ↦ (ψ s, 0)` into `(T ⊕ 0)/(P₀ ⊕ 0)`. -/
theorem first_copy_map_n {G U : Type*} [Group G] [AddCommGroup U] [Module K U]
    (ρ : Representation K G Tn) (σ : Representation K G U) (S : Submodule K U)
    (P₀ : Submodule K Tn) (ψ : U →ₗ[K] Tn)
    (heq : ∀ g, ∀ s ∈ S, ψ (σ g s) - ρ g (ψ s) ∈ P₀) (hne : ∃ s ∈ S, ψ s ∉ P₀) :
    ∃ f : U →ₗ[K] Tn × Tn, (∀ s ∈ S, f s ∈ Submodule.prod (⊤ : Submodule K Tn) ⊥) ∧
      (∀ g, ∀ s ∈ S, f (σ g s) - prodRep ρ ρ g (f s) ∈ Submodule.prod P₀ ⊥) ∧
      ∃ s ∈ S, f s ∉ Submodule.prod P₀ ⊥ := by
  refine ⟨LinearMap.prod ψ 0, fun s _ => ⟨trivial, (Submodule.mem_bot K).2 rfl⟩,
    fun g s hs => ⟨heq g s hs, (Submodule.mem_bot K).2 (by simp [prodRep])⟩, ?_⟩
  obtain ⟨s, hs, hψs⟩ := hne
  exact ⟨s, hs, fun h => hψs h.1⟩

variable [Fintype K]

/-- **Every simple module over `𝓑` maps nontrivially to `I_H`, `I_W` or `I_0`**
(`family:orthogonal-image`). -/
theorem orth_simple_maps (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K Tn)) = orthAlg Q)
    (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (σ : Representation K (omegaG Q) U)
    (hσ : ∀ c : omegaG Q →₀ K, (c.sum fun g k => k • sqRep (omegaG Q) g) = 0 →
      (c.sum fun g k => k • σ g) = 0)
    (S : Submodule K U) (hS' : IsSimpleInv σ S) :
    ∃ NP ∈ orthInjModels Q, ∃ f : U →ₗ[K] Tn × Tn, (∀ s ∈ S, f s ∈ NP.1) ∧
      (∀ g, ∀ s ∈ S, f (σ g s) - sqRep2 (omegaG Q) g (f s) ∈ NP.2) ∧ ∃ s ∈ S, f s ∉ NP.2 := by
  set ρ := sqRep (omegaG Q) with hρdef
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  set J := polarMat Q with hJdef
  set X := qRepX Q with hXdef
  set ω := omegaMat J with hωdef
  have hgB : ∀ g, ρ g ∈ orthAlg Q := fun g => by
    rw [← hB]; exact Submodule.subset_span ⟨g, rfl⟩
  have invOf : ∀ Y : Submodule K Tn, (∀ b ∈ orthAlg Q, ∀ x ∈ Y, b x ∈ Y) → IsInv ρ Y :=
    fun Y hY g => hY _ (hgB g)
  have spOf : ∀ Y : Submodule K Tn, IsInv ρ Y → ∀ b ∈ orthAlg Q, ∀ x ∈ Y, b x ∈ Y :=
    fun Y hY b hb => mem_envAlg_invariant ρ Y hY (by rw [← SetLike.mem_coe, hB]; exact hb)
  have hω0 : ω ≠ 0 := omega_ne_zero h hn
  have hωA : ω ∈ (altSub : Submodule K Tn) := omega_mem_alt h
  have hXω : sqX X = ω := h.sqX_X
  have hXΓ : X ∉ (symSub : Submodule K Tn) := fun hh => hω0 (by rw [← hXω]; exact hh)
  have hAG : (altSub : Submodule K Tn) ≤ symSub := altSub_le_symSub
  -- invariant subspaces
  have hωinv : IsInv ρ (K ∙ ω) := invOf _ fun b hb x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨-, c', b', hbω, -⟩ := orthAlg_props Q hb
    rw [map_smul, hbω]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hEinv : IsInv ρ (ellKer J) := invOf _ fun b hb => ellKer_inv_comm Q hV hn hb
  have hcommB : ∀ b ∈ orthAlg Q, ∀ Y, sqX (b Y) = b (sqX Y) := fun b hb Y =>
    ((orthAlg_props Q hb).1 Y).symm
  have hAinv : IsInv ρ (altSub : Submodule K Tn) := invOf _ fun b hb => by
    rintro _ ⟨Y, rfl⟩; exact ⟨b Y, hcommB b hb Y⟩
  have hGinvB : ∀ b ∈ orthAlg Q, ∀ x ∈ (symSub : Submodule K Tn), b x ∈ symSub :=
    fun b hb x hx => by
      show sqX (b x) = 0
      rw [hcommB b hb, show sqX x = 0 from hx, map_zero]
  have hGinv : IsInv ρ (symSub : Submodule K Tn) := invOf _ hGinvB
  have hAXinv : IsInv ρ ((altSub : Submodule K Tn) ⊔ K ∙ X) := invOf _ fun b hb p hp =>
    altX_inv Q hV hb hp
  have hGXinv : IsInv ρ ((symSub : Submodule K Tn) ⊔ K ∙ X) := invOf _ fun b hb p hp => by
    obtain ⟨-, c, b', -, -, hbX, -⟩ := orthAlg_props Q hb
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hdec : b (s + d • X) = (b s + d • (b X - c • X)) + (d * c) • X := by
      rw [map_add, map_smul, smul_sub, smul_smul]; abel
    rw [hdec]
    exact Submodule.add_mem_sup (Submodule.add_mem _ (hGinvB b hb s hs)
      (Submodule.smul_mem _ _ (ellKer_le_sym h hbX)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hbot : IsInv ρ (⊥ : Submodule K Tn) := fun g x hx => by
    rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _
  have htop : IsInv ρ (⊤ : Submodule K Tn) := fun _ _ _ => trivial
  set P1 := (K ∙ ω) ⊔ ellKer J with hP1
  have hP1inv : IsInv ρ P1 := isInv_sup hωinv hEinv
  have hEA : ellKer J ≤ altSub := inf_le_left
  have hP1A : P1 ≤ altSub := sup_le (by rw [Submodule.span_singleton_le_iff_mem]; exact hωA) hEA
  have hcomm : ∀ g (Y : Tn), sqX (ρ g Y) = ρ g (sqX Y) := fun g Y => hcommB _ (hgB g) Y
  have hcomap : Submodule.comap sqX (K ∙ ω) = (symSub : Submodule K Tn) ⊔ K ∙ X :=
    (family_orthogonal_projection Q hV hS).2.2.1
  -- the three models
  have hHmem : ((Submodule.prod (⊤ : Submodule K Tn) ⊥), Submodule.prod (K ∙ ω) ⊥) ∈
      orthInjModels Q := List.mem_cons_self
  have hWmem : ((Submodule.prod (⊤ : Submodule K Tn) ⊥),
      Submodule.prod ((altSub : Submodule K Tn) ⊔ K ∙ X) ⊥) ∈ orthInjModels Q :=
    List.mem_cons_of_mem _ List.mem_cons_self
  set P0 := ((symSub : Submodule K Tn) ⊓ LinearMap.ker (fQ J X)) ⊔ K ∙ X with hP0
  have hI0mem : (if Even (n / 2) then ((⊤ : Submodule K (Tn × Tn)), evenDen J X) else
      (Submodule.prod (⊤ : Submodule K Tn) ⊥, Submodule.prod P0 ⊥)) ∈ orthInjModels Q :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- the scalar factor `Kω`
  have caseω : SubqData σ S ρ (K ∙ ω) ⊥ → ∃ NP ∈ orthInjModels Q, ∃ f : U →ₗ[K] Tn × Tn,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - sqRep2 (omegaG Q) g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    obtain ⟨ψ, hψN, hψeq, s₀, hs₀, hψ₀⟩ := SubqData.base hS' hbot bot_le
      (fun Y _ _ hY => le_span_singleton_cases ω Y hY) hd
    have hψeq0 : ∀ g, ∀ s ∈ S, ψ (σ g s) = ρ g (ψ s) := fun g s hs => by
      have := hψeq g s hs; rwa [Submodule.mem_bot, sub_eq_zero] at this
    have hψ0 : ψ s₀ ≠ 0 := fun hh => hψ₀ (by rw [hh]; exact Submodule.zero_mem _)
    by_cases he : Even (n / 2)
    · simp only [he, ↓reduceIte] at hI0mem
      refine ⟨_, hI0mem, LinearMap.prod 0 ψ, fun s _ => trivial, fun g s hs => ?_, s₀, hs₀,
        fun hh => hψ0 ?_⟩
      · have : (LinearMap.prod 0 ψ) (σ g s) - sqRep2 (omegaG Q) g ((LinearMap.prod 0 ψ) s) =
            0 := by
          refine Prod.ext ?_ ?_
          · show (0 : Tn) - sqRep (omegaG Q) g 0 = 0
            simp
          · show ψ (σ g s) - sqRep (omegaG Q) g (ψ s) = 0
            rw [hψeq0 g s hs, sub_self]
        rw [this]; exact Submodule.zero_mem _
      · rw [mem_evenDen] at hh
        obtain ⟨s, hs, d, he'⟩ := hh
        have h1 : (0 : Tn) = s + d • X := congrArg Prod.fst he'
        have h2 : ψ s₀ = pp J X s • ω := congrArg Prod.snd he'
        have hd0 : d = 0 := by
          have := congrArg sqX h1
          rw [map_zero, map_add, map_smul, show sqX s = 0 from hs, zero_add, hXω] at this
          exact (smul_eq_zero.1 this.symm).resolve_right hω0
        rw [hd0, zero_smul, add_zero] at h1
        rw [h2, ← h1, map_zero, zero_smul]
    · simp only [he, ↓reduceIte] at hI0mem
      refine ⟨_, hI0mem, first_copy_map_n ρ σ S P0 ψ (fun g s hs => by
        rw [hψeq0 g s hs, sub_self]; exact Submodule.zero_mem _) ⟨s₀, hs₀, fun hh => ?_⟩⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hψN s₀ hs₀)
      have hc0 : c ≠ 0 := fun h0 => hψ0 (by rw [← hc, h0, zero_smul])
      have hωP : ω ∈ P0 := by
        rw [← hc] at hh
        exact (Submodule.smul_mem_iff _ hc0).1 hh
      obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.1 hωP
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hd0 : d = 0 := by
        have := congrArg sqX hsz
        rw [map_add, map_smul, show sqX s = 0 from (Submodule.mem_inf.1 hs).1, zero_add, hXω,
          show sqX ω = 0 from sqX_omega h] at this
        exact (smul_eq_zero.1 this).resolve_right hω0
      rw [hd0, zero_smul, add_zero] at hsz
      have hf : fQ J X s = 0 := (Submodule.mem_inf.1 hs).2
      rw [hsz] at hf
      have hodd : Odd (n / 2) := Nat.not_even_iff_odd.1 he
      have : pp J X ω = 1 := by rw [pp_comm h]; exact pp_omega_X_odd h hodd
      exact one_ne_zero (this.symm.trans hf)
  -- the factor `(Kω + ker ℓ)/Kω`
  have caseH : SubqData σ S ρ P1 (K ∙ ω) → ∃ NP ∈ orthInjModels Q, ∃ f : U →ₗ[K] Tn × Tn,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - sqRep2 (omegaG Q) g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    obtain ⟨ψ, -, hψeq, hψ₀⟩ := SubqData.base hS' hωinv le_sup_left (fun Y hY hωY hYP => by
      rcases eq_or_lt_of_le hωY with hh | hh
      · exact Or.inl hh.symm
      · exact Or.inr (le_antisymm hYP (sup_le hωY (orth_H_socle Q hV hn Y (spOf Y hY) hh)))) hd
    exact ⟨_, hHmem, first_copy_map_n ρ σ S (K ∙ ω) ψ hψeq hψ₀⟩
  -- the factor `A/(Kω + ker ℓ)`
  have hsimpA2 : ∀ Y : Submodule K Tn, IsInv ρ Y → P1 ≤ Y → Y ≤ altSub → Y = P1 ∨ Y = altSub := by
    intro Y _ hPY hYA
    by_cases hex : ∃ y ∈ Y, pp J y X ≠ 0
    · right
      obtain ⟨y, hyY, hy0⟩ := hex
      refine le_antisymm hYA fun a ha => ?_
      have hdiff : a - (pp J a X / pp J y X) • y ∈ ellKer J := by
        rw [mem_ellKer h]
        refine ⟨Submodule.sub_mem _ ha (Submodule.smul_mem _ _ (hYA hyY)), ?_⟩
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hy0, sub_self]
      have := Y.add_mem (hPY (Submodule.mem_sup_right hdiff))
        (Y.smul_mem (pp J a X / pp J y X) hyY)
      simpa using this
    · left
      push Not at hex
      exact le_antisymm (fun y hy => Submodule.mem_sup_right ((mem_ellKer h y).2
        ⟨hYA hy, hex y hy⟩)) hPY
  have caseA2 : SubqData σ S ρ altSub P1 → ∃ NP ∈ orthInjModels Q, ∃ f : U →ₗ[K] Tn × Tn,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - sqRep2 (omegaG Q) g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    obtain ⟨ψ, hψN, hψeq, s₀, hs₀, hψ₀⟩ := SubqData.base hS' hP1inv hP1A hsimpA2 hd
    by_cases he : Even (n / 2)
    · simp only [he, ↓reduceIte] at hI0mem
      have hωX : pp J ω X = 0 := pp_omega_X_even h he
      refine ⟨_, hI0mem, LinearMap.prod ψ 0, fun s _ => trivial, fun g s hs => ?_, s₀, hs₀,
        fun hh => hψ₀ ?_⟩
      · have hd := hψeq g s hs
        rw [mem_evenDen]
        refine ⟨ψ (σ g s) - ρ g (ψ s), hAG (hP1A hd), 0, ?_⟩
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hd
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        have hzX : pp J X z = 0 := by rw [pp_comm h]; exact ((mem_ellKer h z).1 hz).2
        have hpp : pp J X (ψ (σ g s) - ρ g (ψ s)) = 0 := by
          rw [← hyz, map_add, map_smul, smul_eq_mul, pp_comm h X ω, hωX, mul_zero, zero_add, hzX]
        refine Prod.ext ?_ ?_
        · show ψ (σ g s) - sqRep (omegaG Q) g (ψ s) = _ + 0 • X
          rw [zero_smul, add_zero]
        · show (0 : Tn) - sqRep (omegaG Q) g 0 = _
          rw [hpp]
          simp
      · rw [mem_evenDen] at hh
        obtain ⟨s, hs, d, he'⟩ := hh
        have h1 : ψ s₀ = s + d • X := congrArg Prod.fst he'
        have h2 : (0 : Tn) = pp J X s • ω := congrArg Prod.snd he'
        have hd0 : d = 0 := by
          have := congrArg sqX h1
          rw [show sqX (ψ s₀) = 0 from hAG (hψN s₀ hs₀), map_add, map_smul,
            show sqX s = 0 from hs, zero_add, hXω] at this
          exact (smul_eq_zero.1 this.symm).resolve_right hω0
        rw [hd0, zero_smul, add_zero] at h1
        have hs0 : pp J X s = 0 := (smul_eq_zero.1 h2.symm).resolve_right hω0
        refine Submodule.mem_sup_right ((mem_ellKer h _).2 ⟨hψN s₀ hs₀, ?_⟩)
        rw [pp_comm h, h1, hs0]
    · exfalso
      have hodd : Odd (n / 2) := Nat.not_even_iff_odd.1 he
      have hωX : pp J ω X = 1 := pp_omega_X_odd h hodd
      apply hψ₀
      have ha := hψN s₀ hs₀
      have hdiff : ψ s₀ - pp J (ψ s₀) X • ω ∈ ellKer J := by
        rw [mem_ellKer h]
        refine ⟨Submodule.sub_mem _ ha (Submodule.smul_mem _ _ hωA), ?_⟩
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hωX, smul_eq_mul,
          mul_one, sub_self]
      have := P1.add_mem (Submodule.mem_sup_right hdiff)
        (Submodule.mem_sup_left (Submodule.smul_mem _ (pp J (ψ s₀) X)
          (Submodule.mem_span_singleton_self ω)) : pp J (ψ s₀) X • ω ∈ P1)
      simpa using this
  -- the factor `Γ/A` (as `(Γ + K X)/(A + K X)`)
  have caseW : SubqData σ S ρ ((symSub : Submodule K Tn) ⊔ K ∙ X)
      ((altSub : Submodule K Tn) ⊔ K ∙ X) → ∃ NP ∈ orthInjModels Q, ∃ f : U →ₗ[K] Tn × Tn,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - sqRep2 (omegaG Q) g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    obtain ⟨ψ, -, hψeq, hψ₀⟩ := SubqData.base hS' hAXinv (sup_le_sup_right hAG _)
      (fun Y hY hAY hYG => by
        rcases eq_or_lt_of_le hAY with hh | hh
        · exact Or.inl hh.symm
        · exact Or.inr (le_antisymm hYG (sup_le (orth_W_socle Q hV hn Y (spOf Y hY) hh)
            (le_sup_right.trans hAY)))) hd
    exact ⟨_, hWmem, first_copy_map_n ρ σ S _ ψ hψeq hψ₀⟩
  -- the chain of `T`
  have hd := subqData_of_simple ρ σ hσ hS'
  let Y : ℕ → Submodule K Tn := fun k =>
    if k = 0 then ⊥ else if k = 1 then K ∙ ω else if k = 2 then P1 else if k = 3 then altSub
    else if k = 4 then (altSub : Submodule K Tn) ⊔ K ∙ X
    else if k = 5 then (symSub : Submodule K Tn) ⊔ K ∙ X else ⊤
  have hYinv : ∀ k, IsInv ρ (Y k) := by
    intro k; simp only [Y]; split_ifs
    exacts [hbot, hωinv, hP1inv, hAinv, hAXinv, hGXinv, htop]
  obtain ⟨k, hk, hdk⟩ := SubqData.chain hS' Y hYinv 6 (by simpa [Y] using hd)
  interval_cases k
  · exact caseω (by simpa [Y] using hdk)
  · exact caseH (by simpa [Y] using hdk)
  · exact caseA2 (by simpa [Y] using hdk)
  · -- `(A + K X)/A`, moved onto `Kω` by `x`
    refine caseω (SubqData.transfer (ρ₂ := ρ) sqX (fun g x _ => hcomm g x) (fun x hx => ?_)
      (fun x hx hx0 => ?_) (by simpa [Y] using hdk))
    · obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_add, map_smul, show sqX a = 0 from hAG ha, zero_add, hXω]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact sym_mem_altX h hn ((Submodule.mem_bot K).1 hx0) hx
  · exact caseW (by simpa [Y] using hdk)
  · -- `T/(Γ + K X)`, moved onto `A/Kω` by `x`
    have hdA : SubqData σ S ρ altSub (K ∙ ω) :=
      SubqData.transfer (ρ₂ := ρ) sqX (fun g x _ => hcomm g x)
        (fun x _ => LinearMap.mem_range_self sqX x)
        (fun x _ hx => show x ∈ (symSub : Submodule K Tn) ⊔ K ∙ X by rw [← hcomap]; exact hx)
        (by simpa [Y] using hdk)
    let Y' : ℕ → Submodule K Tn := fun k => if k = 0 then K ∙ ω else if k = 1 then P1 else altSub
    have hY'inv : ∀ k, IsInv ρ (Y' k) := by
      intro k; simp only [Y']; split_ifs
      exacts [hωinv, hP1inv, hAinv]
    obtain ⟨k', hk', hdk'⟩ := SubqData.chain hS' Y' hY'inv 2 (by simpa [Y'] using hdA)
    interval_cases k'
    · exact caseH (by simpa [Y'] using hdk')
    · exact caseA2 (by simpa [Y'] using hdk')

omit [CharP K 2] [Fintype K] in
theorem smul_mem_of_ne' {M : Submodule K Tn} {c : K} {u : Tn} (hc : c ≠ 0) (h : c • u ∈ M) :
    u ∈ M :=
  (Submodule.smul_mem_iff M hc).1 h

omit [Fintype K] in
/-- **The socle of `I_0` for odd `m`** (`family:orthogonal-image`): a `𝓑`-submodule of `T` strictly
containing `(Γ ∩ ker f_Q) + K X` contains `ω` (the argument of `P6bC2Img.oddModel`). -/
theorem orth_I0odd_socle (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) (hm : Odd (n / 2)) (M : Submodule K Tn)
    (hMB : ∀ b ∈ orthAlg Q, ∀ x ∈ M, b x ∈ M)
    (hlt : ((symSub : Submodule K Tn) ⊓ LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔
      K ∙ qRepX Q < M) : omegaMat (polarMat Q) ∈ M := by
  have h := od_of Q hV
  set P₀ := ((symSub : Submodule K Tn) ⊓ LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔
    K ∙ qRepX Q with hP₀
  have memP : ∀ s ∈ (symSub : Submodule K Tn), pp (polarMat Q) (qRepX Q) s = 0 → s ∈ P₀ :=
    fun s hs hsX => Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hs, hsX⟩)
  have hXP : qRepX Q ∈ P₀ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hωX : pp (polarMat Q) (omegaMat (polarMat Q)) (qRepX Q) = 1 := pp_omega_X_odd h hm
  have hXω : pp (polarMat Q) (qRepX Q) (omegaMat (polarMat Q)) = 1 := by
    rw [pp_comm h]; exact hωX
  have hXM : qRepX Q ∈ M := hlt.le hXP
  obtain ⟨Y, hYM, hYP⟩ := IsConcreteLE.exists_of_lt hlt
  by_cases hYΓ : Y ∈ (symSub : Submodule K Tn) ⊔ K ∙ qRepX Q
  · obtain ⟨γ, hγ, z, hz, rfl⟩ := Submodule.mem_sup.1 hYΓ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hγM : γ ∈ M := by
      have := M.sub_mem hYM (M.smul_mem c hXM)
      rwa [add_sub_cancel_right] at this
    have hγX : pp (polarMat Q) (qRepX Q) γ ≠ 0 := fun hh =>
      hYP (Submodule.add_mem _ (memP γ hγ hh) (Submodule.smul_mem _ _ hXP))
    have h1 : omegaMat (polarMat Q) - (pp (polarMat Q) (qRepX Q) γ)⁻¹ • γ ∈ M :=
      hlt.le (memP _ (Submodule.sub_mem _ (omega_mem_sym h) (Submodule.smul_mem _ _ hγ)) (by
        rw [map_sub, map_smul, hXω, smul_eq_mul, inv_mul_cancel₀ hγX, sub_self]))
    have := M.add_mem h1 (M.smul_mem (pp (polarMat Q) (qRepX Q) γ)⁻¹ hγM)
    rwa [sub_add_cancel] at this
  · obtain ⟨w, hw, hYw⟩ := ex_ellKer h hn hYΓ
    have hwX : pp (polarMat Q) (qRepX Q) w = 0 := by
      rw [pp_comm h]; exact ((mem_ellKer h w).1 hw).2
    have := hMB _ (rk_mem Q hV (omega_mem_sym h) (ellKer_le_sym h hw) (Or.inl hwX)
      (Or.inr hw)) Y hYM
    rw [rk_apply] at this
    exact smul_mem_of_ne' hYw this

omit [Fintype K] in
/-- **The socle of `I_0` for even `m`** (`family:orthogonal-image`): a `𝓑`-submodule of `T ⊕ T`
(acting diagonally) strictly containing `{(s + c X, f_Q(s) ω)}` contains `(0, ω)` (the argument of
`P6bC2Img.evenModel`). -/
theorem orth_I0even_socle (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) (hm : Even (n / 2)) (M : Submodule K (Tn × Tn))
    (hMB : ∀ b ∈ orthAlg Q, ∀ Y₁ Y₂, (Y₁, Y₂) ∈ M → (b Y₁, b Y₂) ∈ M)
    (hlt : evenDen (polarMat Q) (qRepX Q) < M) :
    ((0 : Tn), omegaMat (polarMat Q)) ∈ M := by
  have h := od_of Q hV
  set Jq := polarMat Q
  set Xq := qRepX Q
  set ωq := omegaMat Jq
  have hxX : sqX Xq = ωq := h.sqX_X
  have hωX : pp Jq ωq Xq = 0 := pp_omega_X_even h hm
  have hXω : pp Jq Xq ωq = 0 := by rw [pp_comm h]; exact hωX
  obtain ⟨a, haA, ha1⟩ := exists_alt_one h hn
  have haΓ : a ∈ (symSub : Submodule K Tn) := altSub_le_symSub haA
  have hXa : pp Jq Xq a = 1 := by rw [pp_comm h]; exact ha1
  have hDM : ∀ z ∈ evenDen Jq Xq, z ∈ M := fun z hz => hlt.le hz
  have hωD : (ωq, (0 : Tn)) ∈ evenDen Jq Xq :=
    (mem_evenDen _ _ _).2 ⟨ωq, omega_mem_sym h, 0, by rw [zero_smul, add_zero, hXω, zero_smul]⟩
  have hXD : (Xq, (0 : Tn)) ∈ evenDen Jq Xq :=
    (mem_evenDen _ _ _).2 ⟨0, Submodule.zero_mem _, 1, by rw [zero_add, one_smul, map_zero,
      zero_smul]⟩
  have haD : (a, ωq) ∈ evenDen Jq Xq :=
    (mem_evenDen _ _ _).2 ⟨a, haΓ, 0, by rw [zero_smul, add_zero, hXa, one_smul]⟩
  have hωK : ωq ∈ ellKer Jq := (mem_ellKer h _).2 ⟨omega_mem_alt h, hωX⟩
  have fin : ∀ c : K, c ≠ 0 → ((0 : Tn), c • ωq) ∈ M → ((0 : Tn), ωq) ∈ M := fun c hc hcm => by
    have := M.smul_mem c⁻¹ hcm
    rwa [Prod.smul_mk, smul_zero, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨⟨Y₁, Y₂⟩, hYM, hYD⟩ := IsConcreteLE.exists_of_lt hlt
  by_cases hY₂A : Y₂ ∈ (altSub : Submodule K Tn)
  · by_cases hY₂ω : Y₂ ∈ K ∙ ωq
    · obtain ⟨κ₂, rfl⟩ := Submodule.mem_span_singleton.1 hY₂ω
      by_cases hY₁Γ : Y₁ ∈ (symSub : Submodule K Tn) ⊔ K ∙ Xq
      · obtain ⟨γ', hγ', z, hz, rfl⟩ := Submodule.mem_sup.1 hY₁Γ
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        have hd : (γ' + c • Xq, pp Jq Xq γ' • ωq) ∈ evenDen Jq Xq :=
          (mem_evenDen _ _ _).2 ⟨γ', hγ', c, rfl⟩
        have hne : κ₂ - pp Jq Xq γ' ≠ 0 := fun h0 => hYD (by rw [sub_eq_zero.1 h0]; exact hd)
        refine fin _ hne ?_
        have := M.sub_mem hYM (hDM _ hd)
        rwa [Prod.mk_sub_mk, sub_self, ← sub_smul] at this
      · obtain ⟨w, hw, hY₁w⟩ := ex_ellKer h hn hY₁Γ
        have hwX : pp Jq Xq w = 0 := by rw [pp_comm h]; exact ((mem_ellKer h w).1 hw).2
        have h4 := hMB _ (rk_mem Q hV haΓ (ellKer_le_sym h hw) (Or.inl hwX) (Or.inr hw)) _ _ hYM
        rw [rk_apply, rk_apply, map_smul, LinearMap.smul_apply,
          pp_alt_sym h (omega_mem_alt h) (ellKer_le_sym h hw), smul_zero, zero_smul] at h4
        have h5 := M.smul_mem (pp Jq Y₁ w)⁻¹ h4
        rw [Prod.smul_mk, smul_smul, inv_mul_cancel₀ hY₁w, one_smul, smul_zero] at h5
        have := M.sub_mem (hDM _ haD) h5
        rwa [Prod.mk_sub_mk, sub_self, sub_zero] at this
    · obtain ⟨v, hvω, hY₂v⟩ := ex_omega h hn hY₂ω
      have h4 := hMB _ (sk_mem Q hV hXω hvω) _ _ hYM
      rw [sk_apply, sk_apply, hxX, ← pp_sqX h Y₂, show sqX Y₂ = 0 from altSub_le_symSub hY₂A,
        map_zero, LinearMap.zero_apply, zero_smul, zero_add] at h4
      have h3 : (pp Jq Y₁ (sqX v) • Xq + pp Jq Y₁ v • ωq, (0 : Tn)) ∈ M := by
        have := Submodule.add_mem _ (Submodule.smul_mem _ (pp Jq Y₁ (sqX v)) hXD)
          (Submodule.smul_mem _ (pp Jq Y₁ v) hωD)
        rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero, add_zero] at this
        exact hDM _ this
      refine fin _ hY₂v ?_
      have := M.sub_mem h4 h3
      rwa [Prod.mk_sub_mk, sub_self, sub_zero] at this
  · obtain ⟨γ', hγ', hY₂γ⟩ := ex_sym h hY₂A
    have h4 := hMB _ (rk_mem Q hV (omega_mem_sym h) hγ' (Or.inr hωK) (Or.inl hXω)) _ _ hYM
    rw [rk_apply, rk_apply] at h4
    have h3 : (pp Jq Y₁ γ' • ωq, (0 : Tn)) ∈ M := by
      have := Submodule.smul_mem _ (pp Jq Y₁ γ') hωD
      rw [Prod.smul_mk, smul_zero] at this
      exact hDM _ this
    refine fin _ hY₂γ ?_
    have := M.sub_mem h4 h3
    rwa [Prod.mk_sub_mk, sub_self, sub_zero] at this

end Orth

end GroupIso.F1ClInj

namespace GroupIso.Classical

open GroupIso.F1ClInj GroupIso.Classical.P6bC2Img

section OrthTypes

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

local notation "Tn" => Matrix (Fin n) (Fin n) K

/-- **`family:orthogonal-image`, the injective types** (`family:orthogonal-image`): in the
stable range, every finite-dimensional module over the enveloping algebra `𝓑` of `Ω(Q)` on
`T = V ⊗ V` that is injective and indecomposable is isomorphic to one of the three models
`I_H = T/Kω`, `I_W = T/(A + K X)`, `I_0` (`orthInjModels`); and two of the models are isomorphic
only if they are equal. With `family_orthogonal_image` (the enveloping algebra is `𝓑`, each model
is injective and indecomposable, and the prime-field algebra) this is the whole statement of the
proposition. -/
theorem family_orthogonal_image_types (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    let ρ := sqRep (omegaG Q)
    (∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K (omegaG Q) U),
      (∀ c : omegaG Q →₀ K, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
      IsAInjectiveK ρ σ ⊤ ⊥ → IsIndecK σ ⊤ ⊥ →
        ∃ NP ∈ orthInjModels Q, SubquotIso σ ⊤ ⊥ (sqRep2 (omegaG Q)) NP.1 NP.2) ∧
    (∀ NP ∈ orthInjModels Q, ∀ NP' ∈ orthInjModels Q,
      SubquotIso (sqRep2 (omegaG Q)) NP.1 NP.2 (sqRep2 (omegaG Q)) NP'.1 NP'.2 → NP = NP') := by
  intro ρ
  have hfam := family_orthogonal_image Q hV hS
  have hB := hfam.1
  have hmodels := hfam.2.1
  have hn : 64 ≤ n := hS.1
  have h := od_of Q hV
  -- invariance of the models
  have hgB : ∀ g, ρ g ∈ orthAlg Q := fun g => by
    rw [← hB]; exact Submodule.subset_span ⟨g, rfl⟩
  have hprod : ∀ P₀ : Submodule K Tn, (∀ g, ∀ x ∈ P₀, ρ g x ∈ P₀) →
      F1ClInj.IsInv (sqRep2 (omegaG Q)) (Submodule.prod P₀ ⊥) := by
    rintro P₀ hP₀ g ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨hP₀ g x hx, ?_⟩
    have hy' : y = 0 := (Submodule.mem_bot K).1 hy
    show ρ g y ∈ (⊥ : Submodule K Tn)
    rw [hy', map_zero]; exact Submodule.zero_mem _
  have hinv : ∀ NP ∈ orthInjModels Q, F1ClInj.IsInv (sqRep2 (omegaG Q)) NP.1 ∧
      F1ClInj.IsInv (sqRep2 (omegaG Q)) NP.2 := by
    intro NP hNP
    have htop : F1ClInj.IsInv (sqRep2 (omegaG Q)) (Submodule.prod (⊤ : Submodule K Tn) ⊥) :=
      hprod ⊤ fun _ _ _ => trivial
    simp only [orthInjModels, orthInjModelsJX, List.mem_cons, List.not_mem_nil, or_false] at hNP
    rcases hNP with rfl | rfl | rfl
    · refine ⟨htop, hprod _ fun g x hx => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨-, c', b', hbω, -⟩ := orthAlg_props Q (hgB g)
      rw [map_smul, hbω]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · exact ⟨htop, hprod _ fun g x hx => altX_inv Q hV (hgB g) hx⟩
    · by_cases he : Even (n / 2)
      · simp only [he, ↓reduceIte]
        exact ⟨fun _ _ _ => trivial, fun g z hz => evenDen_inv Q hV (hgB g) hz⟩
      · simp only [he, ↓reduceIte]
        exact ⟨htop, hprod _ fun g x hx => kerfQX_inv Q hV (hgB g) hx⟩
  refine ⟨fun U _ _ _ σ hσ hinj hind => ?_, ?_⟩
  · exact types_of_simple_maps ρ (sqRep2 (omegaG Q)) (prodRep_rel_n ρ) (orthInjModels Q)
      (fun NP hNP => ⟨(hmodels NP hNP).1, (hmodels NP hNP).2, (hinv NP hNP).1, (hinv NP hNP).2⟩)
      (fun U _ _ _ σ hσ S hS' => orth_simple_maps Q hV hS hB U σ hσ S hS') U σ hσ hinj hind
  · -- dimensions
    intro NP hNP NP' hNP' hiso
    have hd := finrank_of_subquotIso' (hmodels NP hNP).2.1.le (hmodels NP' hNP').2.1.le hiso
    have fop := family_orthogonal_projection Q hV hS
    have hω0 : omegaMat (polarMat Q) ≠ 0 := omega_ne_zero h (by omega)
    have hXΓ : qRepX Q ∉ (symSub : Submodule K Tn) := fun hh => hω0 (by
      rw [← h.sqX_X]; exact hh)
    have hXA : qRepX Q ∉ (altSub : Submodule K Tn) := fun hh => hXΓ (altSub_le_symSub hh)
    have dAX : Module.finrank K ↥((altSub : Submodule K Tn) ⊔ K ∙ qRepX Q) =
        Module.finrank K (altSub : Submodule K Tn) + 1 :=
      finrank_sup_span_singleton hXA
    have dGX : Module.finrank K ↥((symSub : Submodule K Tn) ⊔ K ∙ qRepX Q) =
        Module.finrank K (altSub : Submodule K Tn) + 1 + n := by
      rw [fop.2.2.2.1, dAX]
    have hdA : 1 ≤ Module.finrank K (altSub : Submodule K Tn) := by
      have : (altSub : Submodule K Tn) ≠ ⊥ := fun hh => hω0 (by
        have := omega_mem_alt h; rw [hh] at this; exact (Submodule.mem_bot K).1 this)
      exact Nat.one_le_iff_ne_zero.2 fun h0 => this (Submodule.finrank_eq_zero.1 h0)
    have hN2 : Module.finrank K (altSub : Submodule K Tn) +
        Module.finrank K (altSub : Submodule K Tn) + n = n * n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (sqX : Module.End K Tn)
      have h2 := finrank_symSub (K := K) (n := n)
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
      change Module.finrank K (altSub : Submodule K Tn) +
        Module.finrank K (symSub : Submodule K Tn) = _ at h1
      omega
    have dprod : ∀ P₀ : Submodule K Tn, Module.finrank K ↥(Submodule.prod P₀ (⊥ : Submodule K Tn)) =
        Module.finrank K P₀ := fun P₀ => by rw [finrank_subProd, finrank_bot, add_zero]
    have dtop : Module.finrank K ↥(⊤ : Submodule K Tn) = n * n := by
      rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have dtop2 : Module.finrank K ↥(⊤ : Submodule K (Tn × Tn)) = n * n + n * n := by
      rw [finrank_top, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one]
    have dω : Module.finrank K ↥(K ∙ omegaMat (polarMat Q)) = 1 := finrank_span_singleton hω0
    simp only [orthInjModels, orthInjModelsJX, List.mem_cons, List.not_mem_nil, or_false]
      at hNP hNP'
    by_cases he : Even (n / 2)
    · simp only [he, ↓reduceIte] at hNP hNP'
      have hmem3 : ((⊤ : Submodule K (Tn × Tn)), evenDen (polarMat Q) (qRepX Q)) ∈
          orthInjModels Q := by
        simp only [orthInjModels, orthInjModelsJX, he, ↓reduceIte]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h3 : ((⊤ : Submodule K (Tn × Tn)), evenDen (polarMat Q) (qRepX Q)) =
          (orthInjModels Q)[2]! := by
        simp only [orthInjModels, orthInjModelsJX, he, ↓reduceIte]
        rfl
      have hD := (fop.2.2.2.2.2 he _ hmem3 h3).2
      rw [finrank_subProd, dω, dGX] at hD
      have dD : Module.finrank K ↥((Submodule.prod symSub (⊤ : Submodule K K)).map
          (LinearMap.prod ((LinearMap.fst K Tn K) + (LinearMap.toSpanSingleton K _ (qRepX Q)).comp
              (LinearMap.snd K _ K))
            ((LinearMap.toSpanSingleton K _ (omegaMat (polarMat Q))).comp
              ((fQ (polarMat Q) (qRepX Q)).comp (LinearMap.fst K _ K))))) =
          Module.finrank K (altSub : Submodule K Tn) + 1 + n := by
        change Module.finrank K ↥(evenDen (polarMat Q) (qRepX Q)) = _
        simp only at hD; omega
      rcases hNP with rfl | rfl | rfl <;> rcases hNP' with rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso
           dsimp only at hd
           simp only [dprod, dtop, dω, dAX, dtop2, dD] at hd
           omega)
    · simp only [he, ↓reduceIte] at hNP hNP'
      have hP := (fop.2.2.2.2.1 (Nat.not_even_iff_odd.1 he)).2
      rw [dGX] at hP
      have dP : Module.finrank K ↥(((symSub : Submodule K Tn) ⊓
          LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔ K ∙ qRepX Q) =
          Module.finrank K (altSub : Submodule K Tn) + n := by omega
      rcases hNP with rfl | rfl | rfl <;> rcases hNP' with rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso
           dsimp only at hd
           simp only [dprod, dtop, dω, dAX, dP] at hd
           omega)

/-- **The projections kill the full scalar socle** (`family:orthogonal-projection`). The only model with a
scalar (trivial) socle is `I_0`; its scalar socle consists of the classes fixed by `Ω(Q)`, and every
such class lies in the kernel of the map to `I_H` (`m` odd, `[Y] ↦ x Y + Kω`) or to `I_H²`
(`m` even, `[(Y, Z)] ↦ (x Y + Kω, Z + Kω)`). -/
theorem family_orthogonal_projection_socle (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    let J := polarMat Q
    let X := qRepX Q
    let ω := omegaMat J
    (Odd (n / 2) → ∀ Y : Tn, (∀ g : omegaG Q, sqRep (omegaG Q) g Y - Y ∈
        ((symSub : Submodule K Tn) ⊓ LinearMap.ker (fQ J X)) ⊔ K ∙ X) → sqX Y ∈ K ∙ ω) ∧
    (Even (n / 2) → ∀ z : Tn × Tn, (∀ g : omegaG Q, sqRep2 (omegaG Q) g z - z ∈ evenDen J X) →
      sqX z.1 ∈ K ∙ ω ∧ z.2 ∈ K ∙ ω) := by
  intro J X ω
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  have hB := (family_orthogonal_image Q hV hS).1
  have hgB : ∀ g, sqRep (omegaG Q) g ∈ orthAlg Q := fun g => by
    rw [← hB]; exact Submodule.subset_span ⟨g, rfl⟩
  have toE : ∀ b ∈ orthAlg Q, b ∈ envAlg (sqRep (omegaG Q)) := fun b hb => by
    rw [← SetLike.mem_coe, hB]; exact hb
  have hω0 : ω ≠ 0 := omega_ne_zero h hn
  have hXω' : sqX X = ω := h.sqX_X
  have hcomap : Submodule.comap sqX (K ∙ ω) = (symSub : Submodule K Tn) ⊔ K ∙ X :=
    (family_orthogonal_projection Q hV hS).2.2.1
  have hsqXΓX : ∀ y ∈ (symSub : Submodule K Tn) ⊔ K ∙ X, sqX y ∈ K ∙ ω := fun y hy => by
    rw [← hcomap] at hy; exact hy
  refine ⟨fun hm Y hY => ?_, fun hm z hz => ?_⟩
  · set P₀ := ((symSub : Submodule K Tn) ⊓ LinearMap.ker (fQ J X)) ⊔ K ∙ X with hP₀
    have hP0le : P₀ ≤ (symSub : Submodule K Tn) ⊔ K ∙ X := sup_le_sup_right inf_le_left _
    by_cases hYP : Y ∈ P₀
    · exact hsqXΓX Y (hP0le hYP)
    set M := (K ∙ Y) ⊔ P₀ with hM
    have hMinv : ∀ g, ∀ x ∈ M, sqRep (omegaG Q) g x ∈ M := by
      intro g x hx
      obtain ⟨y, hy, p, hp, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hgp : sqRep (omegaG Q) g p ∈ P₀ := kerfQX_inv Q hV (hgB g) hp
      have hdec : sqRep (omegaG Q) g (c • Y + p) =
          c • Y + (c • (sqRep (omegaG Q) g Y - Y) + sqRep (omegaG Q) g p) := by
        rw [map_add, map_smul, smul_sub]; abel
      rw [hdec]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hY g)) hgp)
    have hMB : ∀ b ∈ orthAlg Q, ∀ x ∈ M, b x ∈ M := fun b hb =>
      mem_envAlg_invariant _ M hMinv (toE b hb)
    have hlt : P₀ < M := lt_of_le_of_ne le_sup_right fun heq => hYP (by
      rw [heq]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    have hω := orth_I0odd_socle Q hV hn hm M hMB hlt
    obtain ⟨y, hy, p, hp, hyp⟩ := Submodule.mem_sup.1 hω
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hωP : ω ∉ P₀ := by
      intro hh
      obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.1 hh
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have hd0 : d = 0 := by
        have := congrArg sqX hsw
        rw [map_add, map_smul, show sqX s = 0 from (Submodule.mem_inf.1 hs).1, zero_add, hXω',
          show sqX ω = 0 from sqX_omega h] at this
        exact (smul_eq_zero.1 this).resolve_right hω0
      rw [hd0, zero_smul, add_zero] at hsw
      have hf : fQ J X s = 0 := (Submodule.mem_inf.1 hs).2
      rw [hsw] at hf
      have : pp J X ω = 1 := by rw [pp_comm h]; exact pp_omega_X_odd h hm
      exact one_ne_zero (this.symm.trans hf)
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at hyp
      have hωp : ω = p := hyp.symm
      exact hωP (by rw [hωp]; exact hp)
    have h1 : c • sqX Y = -sqX p := by
      have := congrArg sqX hyp
      rw [map_add, map_smul, show sqX ω = 0 from sqX_omega h] at this
      exact eq_neg_of_add_eq_zero_left this
    have h2 : c • sqX Y ∈ K ∙ ω := by
      rw [h1]; exact Submodule.neg_mem _ (hsqXΓX p (hP0le hp))
    exact (Submodule.smul_mem_iff _ hc).1 h2
  · set D := evenDen J X with hD
    have hDsq : ∀ d ∈ D, sqX d.1 ∈ K ∙ ω ∧ d.2 ∈ K ∙ ω := by
      intro d hd
      obtain ⟨s, hs, c, rfl⟩ := (mem_evenDen _ _ _).1 hd
      refine ⟨hsqXΓX _ (Submodule.add_mem_sup hs (Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self _))), Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self _)⟩
    by_cases hzD : z ∈ D
    · exact hDsq z hzD
    set M := (K ∙ z) ⊔ D with hM
    have hMinv : ∀ g, ∀ x ∈ M, sqRep2 (omegaG Q) g x ∈ M := by
      intro g x hx
      obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hgd : sqRep2 (omegaG Q) g d ∈ D := evenDen_inv Q hV (hgB g) hd
      have hdec : sqRep2 (omegaG Q) g (c • z + d) =
          c • z + (c • (sqRep2 (omegaG Q) g z - z) + sqRep2 (omegaG Q) g d) := by
        rw [map_add, map_smul, smul_sub]; abel
      rw [hdec]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hz g)) hgd)
    have hMB : ∀ b ∈ orthAlg Q, ∀ Y₁ Y₂, (Y₁, Y₂) ∈ M → (b Y₁, b Y₂) ∈ M :=
      fun b hb Y₁ Y₂ hY =>
        act_mem (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) (diagEnd _) (fun _ => rfl) M hMinv
          (toE b hb) _ hY
    have hlt : D < M := lt_of_le_of_ne le_sup_right fun heq => hzD (by
      rw [heq]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    have h0ω := orth_I0even_socle Q hV hn hm M hMB hlt
    obtain ⟨y, hy, d, hd, hyd⟩ := Submodule.mem_sup.1 h0ω
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h0ωD : ((0 : Tn), ω) ∉ D := by
      intro hh
      obtain ⟨s, hs, c', hsc⟩ := (mem_evenDen _ _ _).1 hh
      have e1 : (0 : Tn) = s + c' • X := congrArg Prod.fst hsc
      have e2 : ω = pp J X s • ω := congrArg Prod.snd hsc
      have h3 := congrArg sqX e1
      rw [map_zero, map_add, map_smul, show sqX s = 0 from hs, zero_add, hXω'] at h3
      rcases smul_eq_zero.1 h3.symm with hc' | hω'
      · rw [hc', zero_smul, add_zero] at e1
        rw [← e1, map_zero, zero_smul] at e2
        exact hω0 e2
      · exact hω0 hω'
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at hyd
      exact h0ωD (hyd ▸ hd)
    obtain ⟨hd1, hd2⟩ := hDsq d hd
    have e1 : c • z.1 = -d.1 := by
      have := congrArg Prod.fst hyd
      simp only [Prod.fst_add, Prod.smul_fst] at this
      exact eq_neg_of_add_eq_zero_left this
    have e2 : c • z.2 = ω - d.2 := by
      have := congrArg Prod.snd hyd
      simp only [Prod.snd_add, Prod.smul_snd] at this
      change c • z.2 = omegaMat (polarMat Q) - d.2
      rw [← this]; abel
    refine ⟨(Submodule.smul_mem_iff _ hc).1 ?_, (Submodule.smul_mem_iff _ hc).1 ?_⟩
    · rw [← map_smul, e1, map_neg]; exact Submodule.neg_mem _ hd1
    · rw [e2]; exact Submodule.sub_mem _ (Submodule.mem_span_singleton_self _) hd2

end OrthTypes

end GroupIso.Classical
