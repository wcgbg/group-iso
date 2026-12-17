import GroupIso.Classical.CharTwo.P6bC2Img.InjCrit
import GroupIso.Classical.CharTwo.P6bC2Img.OrthPair

/-!
# The orthogonal injective models

Helpers for `GroupIso.Classical.orthInjModels_spec` (`family:orthogonal-image`). Assume that the defining-field enveloping algebra of `Ω(Q)` on
`T = Mat(n, K)` is `𝓑` (`orthAlg`). For each model `N/P` we give an idempotent `e ∈ 𝓑` (the
projection onto an indecomposable summand of `T`) and a functional `μ = ⟨·, s⟩` identifying `N/P`
with the dual of the right ideal `e 𝓑` (equation `family:dual-right-evaluation`;
`isAInjectiveK_of_functional`), and an essential simple socle (indecomposability), using the
elements `r_{u,v}`, `s_{u,v}` of `𝓑` (`OrthPair.lean`) and the orthogonal complements computed
there:

* `hModel`: `I_H = T/K ω`, `e = s_{t,s}` (a summand `C/(y)` spanned by `t, x t` with
  `x t ∈ ker ℓ \ K ω`), socle `ker ℓ` modulo `K ω`;
* `wModel`: `I_W = T/(A + K X)`, `e = r_{w,s}` (a trivial summand `K w`, `w ∈ Γ ∩ X^⊥ \ A`),
  socle `Γ` modulo `A + K X`;
* `oddModel` (`m` odd): `I_0 = T/(ker f_Q + K X)`, `e = r_{X,ω} + r_{ω,v}`, `v = X + ⟨X, X⟩ ω`
  (the summand `C/(x + y)` spanned by `X, ω`), socle `K ω`;
* `evenModel` (`m` even): `I_0 = (T ⊕ T)/{(s + c X, f_Q(s) ω)}`, `e` the projection onto the
  four-dimensional summand `⟨X, Y, ω, a⟩` (`x Y = a`, `ℓ(a) = 1`) of `family:orthogonal-image`, with
  `μ(Z₁, Z₂) = ⟨Z₁, q⟩ + ⟨Z₂, p⟩` for the dual vectors `p, q`; socle the class of `(0, ω)`.

The arguments for `I_H` and `I_W` do not depend on the parity of `m`.
-/

namespace GroupIso.Classical.P6bC2Img

open GroupIso.Classical Matrix

section Models

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
theorem smul_mem_of_ne {M : Submodule K (Matrix (Fin n) (Fin n) K)} {c : K}
    {u : Matrix (Fin n) (Fin n) K} (hc : c ≠ 0) (h : c • u ∈ M) : u ∈ M :=
  (Submodule.smul_mem_iff M hc).1 h

/-- **The model `I_H = T/K ω`** is injective over `𝓑` and indecomposable. -/
theorem hModel (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) =
      orthAlg Q) :
    IsAInjectiveK (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) (Submodule.prod ⊤ ⊥)
        (Submodule.prod (K ∙ omegaMat (polarMat Q)) ⊥) ∧
      IsIndecK (sqRep2 (omegaG Q)) (Submodule.prod ⊤ ⊥)
        (Submodule.prod (K ∙ omegaMat (polarMat Q)) ⊥) := by
  have h := od_of Q hV
  have hn : 3 ≤ n := by have := hS.1; omega
  have toE : ∀ b ∈ orthAlg Q, b ∈ envAlg (sqRep (omegaG Q)) := fun b hb => by
    rw [← SetLike.mem_coe, hB]; exact hb
  have ofE : ∀ b ∈ envAlg (sqRep (omegaG Q)), b ∈ orthAlg Q := fun b hb => by
    rw [← hB]; exact hb
  have hPB : ∀ b ∈ orthAlg Q, ∀ p ∈ K ∙ omegaMat (polarMat Q), b p ∈ K ∙ omegaMat (polarMat Q) := by
    intro b hb p hp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
    obtain ⟨-, c', b', hω, -⟩ := orthAlg_props Q hb
    rw [map_smul, hω]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  -- the summand `C t = ⟨t, x t⟩` and the dual vector `s`
  obtain ⟨a₀, ha₀, ha₀ω⟩ := exists_ellKer_not_omega h hn
  obtain ⟨⟨t₀, rfl⟩, ha₀X⟩ := (mem_ellKer h _).1 ha₀
  have ht₀ω : pp (polarMat Q) t₀ (omegaMat (polarMat Q)) = 0 := by
    rwa [pp_sqX h, h.sqX_X] at ha₀X
  obtain ⟨Z, hZω, hZ⟩ := ex_omega h (by omega) ha₀ω
  obtain ⟨s, hs_def⟩ : ∃ s, s = (pp (polarMat Q) (sqX t₀) Z)⁻¹ • Z := ⟨_, rfl⟩
  have hsω : pp (polarMat Q) s (omegaMat (polarMat Q)) = 0 := by
    rw [hs_def, map_smul, LinearMap.smul_apply, hZω, smul_zero]
  have hs1 : pp (polarMat Q) (sqX t₀) s = 1 := by
    rw [hs_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hZ]
  obtain ⟨γ₁, hγ₁, hsγ₁⟩ : ∃ γ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)),
      pp (polarMat Q) s γ ≠ 0 := by
    refine ex_sym h fun hsA => ?_
    have := pp_alt_sym h ⟨t₀, rfl⟩ (altSub_le_symSub hsA)
    rw [hs1] at this
    exact one_ne_zero this
  obtain ⟨t, ht_def⟩ : ∃ t, t = t₀ - (pp (polarMat Q) t₀ s / pp (polarMat Q) s γ₁) • γ₁ :=
    ⟨_, rfl⟩
  have hγ₁0 : sqX γ₁ = 0 := hγ₁
  have hxt : sqX t = sqX t₀ := by
    rw [ht_def, map_sub, map_smul, hγ₁0, smul_zero, sub_zero]
  have htω : pp (polarMat Q) t (omegaMat (polarMat Q)) = 0 := by
    rw [ht_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ht₀ω,
      pp_sym_alt h (omega_mem_alt h) hγ₁, smul_zero, sub_zero]
  have hts : pp (polarMat Q) t s = 0 := by
    rw [ht_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pp_comm h γ₁ s, div_mul_cancel₀ _ hsγ₁, sub_self]
  have hxts : pp (polarMat Q) (sqX t) s = 1 := by rw [hxt, hs1]
  have htxs : pp (polarMat Q) t (sqX s) = 1 := by rw [← pp_sqX h, hxts]
  have hxtxs : pp (polarMat Q) (sqX t) (sqX s) = 0 := pp_sqX_sqX h _ _
  -- the idempotent `e = s_{t,s}`
  obtain ⟨e, he_def⟩ : ∃ e, e = sk (polarMat Q) t s := ⟨_, rfl⟩
  have heB : e ∈ orthAlg Q := by rw [he_def]; exact sk_mem Q hV htω hsω
  have happ : ∀ Y, e Y = pp (polarMat Q) Y (sqX s) • t + pp (polarMat Q) Y s • sqX t :=
    fun Y => by rw [he_def, sk_apply]
  have hes : ∀ Y, pp (polarMat Q) (e Y) s = pp (polarMat Q) Y s := by
    intro Y
    rw [happ, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hts, hxts, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
  have hexs : ∀ Y, pp (polarMat Q) (e Y) (sqX s) = pp (polarMat Q) Y (sqX s) := by
    intro Y
    rw [happ, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, htxs, hxtxs, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_one]
  have hee : e * e = e := by
    refine LinearMap.ext fun Y => ?_
    rw [mul_apply_eq_comp, happ (e Y), hexs, hes, ← happ]
  refine ⟨?_, ?_⟩
  · refine isAInjectiveK_prod (sqRep (omegaG Q)) _ (fun g => hPB _ (ofE _
      (Submodule.subset_span ⟨g, rfl⟩))) e (toE e heB) hee ((pp (polarMat Q)).flip s) ?_ ?_ ?_
    · intro p hp
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
      rw [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, pp_comm h, hsω, smul_zero]
    · intro Y hY
      refine perp_omega h (by omega) fun u hu => ?_
      have := hY _ (toE _ (sk_mem Q hV htω hu))
      rw [mul_apply_eq_comp, LinearMap.flip_apply, hes, sk_apply, map_add, map_smul,
        map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hts, hxts,
        smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one] at this
      exact this
    · intro b hb h0
      obtain ⟨hbx, -⟩ := orthAlg_props Q (ofE b hb)
      have h1 : ∀ Y, pp (polarMat Q) (b Y) s = 0 := fun Y => by
        have := h0 Y
        rwa [mul_apply_eq_comp, LinearMap.flip_apply, hes] at this
      refine LinearMap.ext fun Y => ?_
      rw [mul_apply_eq_comp, happ, ← pp_sqX h, ← hbx, h1, h1, zero_smul, zero_smul,
        add_zero, LinearMap.zero_apply]
  · refine isIndecK_prod (sqRep (omegaG Q)) _ (ellKer (polarMat Q)) ?_ ?_ ?_
    · exact lt_top_iff_ne_top.2 fun htop => ha₀ω (htop ▸ Submodule.mem_top)
    · exact fun hle => ha₀ω (hle ha₀)
    · intro M hM hlt u hu
      have hMB : ∀ b ∈ orthAlg Q, ∀ x ∈ M, b x ∈ M := fun b hb =>
        mem_envAlg_invariant _ M hM (toE b hb)
      obtain ⟨Y, hYM, hYω⟩ := IsConcreteLE.exists_of_lt hlt
      by_cases hYA : Y ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))
      · obtain ⟨v, hvω, hYv⟩ := ex_omega h (by omega) hYω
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

/-- `Γ ∩ (A + K X) = A`. -/
theorem sym_mem_altX {J X : Matrix (Fin n) (Fin n) K} (h : OD J X) (hn : 0 < n)
    {γ : Matrix (Fin n) (Fin n) K} (hγ : γ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)))
    (hγP : γ ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X) :
    γ ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hγP
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have h0 : sqX (a + c • X) = 0 := hγ
  rw [map_add, map_smul, show sqX a = 0 from altSub_le_symSub ha, zero_add, h.sqX_X] at h0
  rcases smul_eq_zero.1 h0 with hc | hω
  · rw [hc, zero_smul, add_zero]; exact ha
  · exact absurd hω (omega_ne_zero h hn)

/-- `A + K X` is invariant under `𝓑`. -/
theorem altX_inv (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    {b : Module.End K (Matrix (Fin n) (Fin n) K)} (hb : b ∈ orthAlg Q)
    {p : Matrix (Fin n) (Fin n) K}
    (hp : p ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q) :
    b p ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q := by
  have h := od_of Q hV
  obtain ⟨hbx, c, b', -, -, hX, -⟩ := orthAlg_props Q hb
  obtain ⟨a, ⟨Z, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hbX : b (qRepX Q) = (b (qRepX Q) - c • qRepX Q) + c • qRepX Q := by abel
  rw [map_add, map_smul, hbx, hbX, smul_add, ← add_assoc]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ ⟨b Z, rfl⟩
    (Submodule.smul_mem _ _ ((mem_ellKer h _).1 hX).1))) (Submodule.mem_sup_right
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))

/-- **The model `I_W = T/(A + K X)`** is injective over `𝓑` and indecomposable. -/
theorem wModel (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) =
      orthAlg Q) :
    IsAInjectiveK (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) (Submodule.prod ⊤ ⊥)
        (Submodule.prod (altSub ⊔ K ∙ qRepX Q) ⊥) ∧
      IsIndecK (sqRep2 (omegaG Q)) (Submodule.prod ⊤ ⊥)
        (Submodule.prod (altSub ⊔ K ∙ qRepX Q) ⊥) := by
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  have toE : ∀ b ∈ orthAlg Q, b ∈ envAlg (sqRep (omegaG Q)) := fun b hb => by
    rw [← SetLike.mem_coe, hB]; exact hb
  have ofE : ∀ b ∈ envAlg (sqRep (omegaG Q)), b ∈ orthAlg Q := fun b hb => by
    rw [← hB]; exact hb
  obtain ⟨γ₀, hγ₀, hγ₀1⟩ := exists_gamma0 Q hV hn
  obtain ⟨a₁, ha₁, ha₁1⟩ := exists_alt_one h hn
  have hXa₁ : pp (polarMat Q) (qRepX Q) a₁ = 1 := by rw [pp_comm h]; exact ha₁1
  obtain ⟨δ, hδ, hδA⟩ := exists_sym_not_alt (K := K) hn
  have hδP : δ ∉ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q :=
    fun hh => hδA (sym_mem_altX h hn hδ hh)
  -- the trivial summand `K w` and the dual vector `s`
  obtain ⟨w, hw_def⟩ : ∃ w, w = δ - pp (polarMat Q) (qRepX Q) δ • a₁ := ⟨_, rfl⟩
  have hw : w ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    rw [hw_def]; exact Submodule.sub_mem _ hδ (Submodule.smul_mem _ _ (altSub_le_symSub ha₁))
  have hwX : pp (polarMat Q) (qRepX Q) w = 0 := by
    rw [hw_def, map_sub, map_smul, hXa₁, smul_eq_mul, mul_one, sub_self]
  have hwP : w ∉ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q := by
    intro hh
    apply hδA
    have : δ = w + pp (polarMat Q) (qRepX Q) δ • a₁ := by rw [hw_def]; abel
    rw [this]
    exact Submodule.add_mem _ (sym_mem_altX h hn hw hh) (Submodule.smul_mem _ _ ha₁)
  obtain ⟨γ, hγ, hγX, hwγ⟩ := ex_kerfQ h hγ₀ hγ₀1 hwP
  obtain ⟨s, hs_def⟩ : ∃ s, s = (pp (polarMat Q) w γ)⁻¹ • γ := ⟨_, rfl⟩
  have hs : s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    rw [hs_def]; exact Submodule.smul_mem _ _ hγ
  have hsX : pp (polarMat Q) (qRepX Q) s = 0 := by
    rw [hs_def, map_smul, hγX, smul_zero]
  have hws : pp (polarMat Q) w s = 1 := by
    rw [hs_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hwγ]
  have hμP : ∀ p ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q,
      pp (polarMat Q) p s = 0 := by
    intro p hp
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, pp_alt_sym h ha hs, hsX,
      smul_zero, add_zero]
  -- the idempotent `e = r_{w,s}`
  obtain ⟨e, he_def⟩ : ∃ e, e = rk (polarMat Q) w s := ⟨_, rfl⟩
  have heB : e ∈ orthAlg Q := by rw [he_def]; exact rk_mem Q hV hw hs (Or.inl hsX) (Or.inl hwX)
  have happ : ∀ Y, e Y = pp (polarMat Q) Y s • w := fun Y => by rw [he_def, rk_apply]
  have hes : ∀ Y, pp (polarMat Q) (e Y) s = pp (polarMat Q) Y s := fun Y => by
    rw [happ, map_smul, LinearMap.smul_apply, hws, smul_eq_mul, mul_one]
  have hee : e * e = e := LinearMap.ext fun Y => by rw [mul_apply_eq_comp, happ (e Y), hes, ← happ]
  refine ⟨?_, ?_⟩
  · refine isAInjectiveK_prod (sqRep (omegaG Q)) _ (fun g p hp => altX_inv Q hV (ofE _
      (Submodule.subset_span ⟨g, rfl⟩)) hp) e (toE e heB) hee ((pp (polarMat Q)).flip s)
      (fun p hp => hμP p hp) ?_ ?_
    · intro Y hY
      refine perp_kerfQ h hγ₀ hγ₀1 fun u hu huX => ?_
      have := hY _ (toE _ (rk_mem Q hV hw hu (Or.inl huX) (Or.inl hwX)))
      rwa [mul_apply_eq_comp, LinearMap.flip_apply, hes, rk_apply, map_smul,
        LinearMap.smul_apply, hws, smul_eq_mul, mul_one] at this
    · intro b hb h0
      refine LinearMap.ext fun Y => ?_
      have := h0 Y
      rw [mul_apply_eq_comp, LinearMap.flip_apply, hes] at this
      rw [mul_apply_eq_comp, happ, this, zero_smul, LinearMap.zero_apply]
  · refine isIndecK_prod (sqRep (omegaG Q)) _ symSub ?_ ?_ ?_
    · exact lt_top_iff_ne_top.2 fun htop => hδP (htop ▸ Submodule.mem_top)
    · exact fun hle => hδP (hle hδ)
    · intro M hM hlt u hu
      have hMB : ∀ b ∈ orthAlg Q, ∀ x ∈ M, b x ∈ M := fun b hb =>
        mem_envAlg_invariant _ M hM (toE b hb)
      have hXM : qRepX Q ∈ M :=
        hlt.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      have hAM : ∀ a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)), a ∈ M :=
        fun a ha => hlt.le (Submodule.mem_sup_left ha)
      obtain ⟨Y, hYM, hYP⟩ := IsConcreteLE.exists_of_lt hlt
      by_cases hYΓ : Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q
      · obtain ⟨γ', hγ', z, hz, rfl⟩ := Submodule.mem_sup.1 hYΓ
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        have hγ'M : γ' ∈ M := by
          have := M.sub_mem hYM (M.smul_mem c hXM)
          rwa [add_sub_cancel_right] at this
        have hγ'P : γ' ∉ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q :=
          fun hh => hYP (Submodule.add_mem _ hh (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
        obtain ⟨v, hv, hvX, hγ'v⟩ := ex_kerfQ h hγ₀ hγ₀1 hγ'P
        have hker : ∀ u' ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)),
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

/-- `(Γ ∩ ker f_Q) + K X` is invariant under `𝓑`. -/
theorem kerfQX_inv (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    {b : Module.End K (Matrix (Fin n) (Fin n) K)} (hb : b ∈ orthAlg Q)
    {p : Matrix (Fin n) (Fin n) K}
    (hp : p ∈ ((symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊓
      LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔ K ∙ qRepX Q) :
    b p ∈ ((symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊓
      LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔ K ∙ qRepX Q := by
  have h := od_of Q hV
  obtain ⟨hbx, c, b', -, hadj, hX, hX'⟩ := orthAlg_props Q hb
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz
  obtain ⟨hsΓ, hsK⟩ := Submodule.mem_inf.1 hs
  have hsX : pp (polarMat Q) (qRepX Q) s = 0 := hsK
  have hbs : b s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊓
      LinearMap.ker (fQ (polarMat Q) (qRepX Q)) := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · change sqX (b s) = 0
      rw [← hbx, show sqX s = 0 from hsΓ, map_zero]
    · change pp (polarMat Q) (qRepX Q) (b s) = 0
      have hb'X : b' (qRepX Q) = (b' (qRepX Q) - c • qRepX Q) + c • qRepX Q := by abel
      rw [pp_comm h, hadj, hb'X, map_add, map_smul, pp_sym_alt h ((mem_ellKer h _).1 hX').1 hsΓ,
        smul_eq_mul, pp_comm h s, hsX, mul_zero, zero_add]
  have hk : b (qRepX Q) - c • qRepX Q ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊓
      LinearMap.ker (fQ (polarMat Q) (qRepX Q)) := by
    refine Submodule.mem_inf.2 ⟨ellKer_le_sym h hX, ?_⟩
    change pp (polarMat Q) (qRepX Q) _ = 0
    rw [pp_comm h]; exact ((mem_ellKer h _).1 hX).2
  have hbX : b (qRepX Q) = (b (qRepX Q) - c • qRepX Q) + c • qRepX Q := by abel
  rw [map_add, map_smul, hbX, smul_add, ← add_assoc]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ hbs
    (Submodule.smul_mem _ _ hk))) (Submodule.mem_sup_right
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))

/-- **The model `I_0 = T/(ker f_Q + K X)` for odd `m`** is injective over `𝓑` and
indecomposable. -/
theorem oddModel (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (hm : Odd (n / 2))
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) =
      orthAlg Q) :
    IsAInjectiveK (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) (Submodule.prod ⊤ ⊥)
        (Submodule.prod ((symSub ⊓ LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔
          K ∙ qRepX Q) ⊥) ∧
      IsIndecK (sqRep2 (omegaG Q)) (Submodule.prod ⊤ ⊥)
        (Submodule.prod ((symSub ⊓ LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔
          K ∙ qRepX Q) ⊥) := by
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  have toE : ∀ b ∈ orthAlg Q, b ∈ envAlg (sqRep (omegaG Q)) := fun b hb => by
    rw [← SetLike.mem_coe, hB]; exact hb
  have ofE : ∀ b ∈ envAlg (sqRep (omegaG Q)), b ∈ orthAlg Q := fun b hb => by
    rw [← hB]; exact hb
  set P₀ := ((symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊓
    LinearMap.ker (fQ (polarMat Q) (qRepX Q))) ⊔ K ∙ qRepX Q with hP₀
  have memP : ∀ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)),
      pp (polarMat Q) (qRepX Q) s = 0 → s ∈ P₀ := fun s hs hsX =>
    Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hs, hsX⟩)
  have hXP : qRepX Q ∈ P₀ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  obtain ⟨γ₀, hγ₀, hγ₀1⟩ := exists_gamma0 Q hV hn
  have hωX : pp (polarMat Q) (omegaMat (polarMat Q)) (qRepX Q) = 1 := pp_omega_X_odd h hm
  have hXω : pp (polarMat Q) (qRepX Q) (omegaMat (polarMat Q)) = 1 := by rw [pp_comm h]; exact hωX
  have hωω := pp_omega_omega h
  -- `v = X + ⟨X, X⟩ ω`
  obtain ⟨v, hv_def⟩ : ∃ v, v = qRepX Q + pp (polarMat Q) (qRepX Q) (qRepX Q) •
      omegaMat (polarMat Q) := ⟨_, rfl⟩
  have hxv : sqX v = omegaMat (polarMat Q) := by
    rw [hv_def, map_add, map_smul, h.sqX_X, sqX_omega h, smul_zero, add_zero]
  have hXv : pp (polarMat Q) (qRepX Q) v = 0 := by
    rw [hv_def, map_add, map_smul, hXω, smul_eq_mul, mul_one]
    exact CharTwo.add_self_eq_zero _
  have hvX : pp (polarMat Q) v (qRepX Q) = 0 := by rw [pp_comm h]; exact hXv
  have hωv : pp (polarMat Q) (omegaMat (polarMat Q)) v = 1 := by
    rw [hv_def, map_add, map_smul, hωX, hωω, smul_zero, add_zero]
  have hvω : pp (polarMat Q) v (omegaMat (polarMat Q)) = 1 := by rw [pp_comm h]; exact hωv
  -- the idempotent `e = r_{X,ω} + r_{ω,v}` onto the summand `⟨X, ω⟩ ≅ C/(x + y)`
  obtain ⟨e, he_def⟩ : ∃ e, e = rk (polarMat Q) (qRepX Q) (omegaMat (polarMat Q)) +
      rk (polarMat Q) (omegaMat (polarMat Q)) v := ⟨_, rfl⟩
  have happ : ∀ Y, e Y = pp (polarMat Q) Y (omegaMat (polarMat Q)) • qRepX Q +
      pp (polarMat Q) Y v • omegaMat (polarMat Q) := fun Y => by
    rw [he_def, LinearMap.add_apply, rk_apply, rk_apply]
  have heB : e ∈ orthAlg Q := by
    refine mem_orthAlg_of Q hV (a' := rk (polarMat Q) (omegaMat (polarMat Q)) (qRepX Q) +
      rk (polarMat Q) v (omegaMat (polarMat Q))) 1 (fun Y => ?_) (fun Y Z => ?_) ?_ ?_ ?_ ?_
    · rw [happ, happ, pp_sqX h, pp_sqX h, sqX_omega h, hxv, map_zero, zero_smul, zero_add,
        map_add, map_smul, map_smul, h.sqX_X, sqX_omega h, smul_zero, add_zero]
    · rw [he_def, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply,
        rk_adj h, rk_adj h, map_add]
    · rw [happ, hωω, zero_smul, zero_add, hωv]
    · rw [LinearMap.add_apply, rk_apply, rk_apply, hωX, hωω, zero_smul, add_zero]
    · rw [happ, hXω, hXv, one_smul, zero_smul, add_zero, sub_self]
      exact Submodule.zero_mem _
    · rw [LinearMap.add_apply, rk_apply, rk_apply, hXω, one_smul, one_smul, hv_def]
      have : pp (polarMat Q) (qRepX Q) (qRepX Q) • omegaMat (polarMat Q) +
          (qRepX Q + pp (polarMat Q) (qRepX Q) (qRepX Q) • omegaMat (polarMat Q)) - qRepX Q =
          (pp (polarMat Q) (qRepX Q) (qRepX Q) + pp (polarMat Q) (qRepX Q) (qRepX Q)) •
            omegaMat (polarMat Q) := by
        rw [add_smul]; abel
      rw [this, CharTwo.add_self_eq_zero, zero_smul]
      exact Submodule.zero_mem _
  have heX : e (qRepX Q) = qRepX Q := by rw [happ, hXω, hXv, one_smul, zero_smul, add_zero]
  have heω : e (omegaMat (polarMat Q)) = omegaMat (polarMat Q) := by
    rw [happ, hωω, hωv, zero_smul, zero_add, one_smul]
  have hee : e * e = e := LinearMap.ext fun Y => by
    rw [mul_apply_eq_comp, happ Y, map_add, map_smul, map_smul, heX, heω]
  have hev : ∀ Y, pp (polarMat Q) (e Y) v = pp (polarMat Q) Y v := fun Y => by
    rw [happ, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hXv, hωv, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
  have hμP : ∀ p ∈ P₀, pp (polarMat Q) p v = 0 := by
    intro p hp
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨hsΓ, hsK⟩ := Submodule.mem_inf.1 hs
    have hsX : pp (polarMat Q) (qRepX Q) s = 0 := hsK
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hXv, smul_zero, add_zero,
      hv_def, map_add, map_smul, pp_comm h s, hsX, pp_sym_alt h (omega_mem_alt h) hsΓ, smul_zero,
      add_zero]
  have hωP : omegaMat (polarMat Q) ∉ P₀ := by
    intro hh
    obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.1 hh
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨hsΓ, hsK⟩ := Submodule.mem_inf.1 hs
    have hsX : pp (polarMat Q) (qRepX Q) s = 0 := hsK
    have h0 := congrArg sqX hsz
    rw [map_add, map_smul, show sqX s = 0 from hsΓ, zero_add, h.sqX_X, sqX_omega h] at h0
    rcases smul_eq_zero.1 h0 with hc | hω
    · rw [hc, zero_smul, add_zero] at hsz
      rw [hsz, hXω] at hsX
      exact one_ne_zero hsX
    · exact omega_ne_zero h hn hω
  refine ⟨?_, ?_⟩
  · refine isAInjectiveK_prod (sqRep (omegaG Q)) P₀ (fun g p hp => kerfQX_inv Q hV (ofE _
      (Submodule.subset_span ⟨g, rfl⟩)) hp) e (toE e heB) hee ((pp (polarMat Q)).flip v)
      (fun p hp => hμP p hp) ?_ ?_
    · intro Y hY
      have h1 : pp (polarMat Q) Y v = 0 := by
        have := hY 1 (Submodule.subset_span ⟨1, map_one _⟩)
        rwa [mul_one, LinearMap.flip_apply, hev] at this
      have hYΓ : Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q := by
        refine perp_ellKer h hn fun u hu => ?_
        have huX : pp (polarMat Q) (qRepX Q) u = 0 := by
          rw [pp_comm h]; exact ((mem_ellKer h u).1 hu).2
        have := hY _ (toE _ (rk_mem Q hV hγ₀ (ellKer_le_sym h hu) (Or.inl huX) (Or.inr hu)))
        rwa [mul_apply_eq_comp, LinearMap.flip_apply, hev, rk_apply, map_smul,
          LinearMap.smul_apply, hv_def, map_add, map_smul, pp_comm h γ₀, hγ₀1,
          pp_sym_alt h (omega_mem_alt h) hγ₀, smul_zero, add_zero, smul_eq_mul, mul_one] at this
      obtain ⟨γ, hγ, z, hz, rfl⟩ := Submodule.mem_sup.1 hYΓ
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      refine Submodule.add_mem _ (memP γ hγ ?_) (Submodule.smul_mem _ _ hXP)
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hXv, smul_zero, add_zero,
        hv_def, map_add, map_smul, pp_sym_alt h (omega_mem_alt h) hγ, smul_zero, add_zero,
        pp_comm h] at h1
      exact h1
    · intro b hb h0
      obtain ⟨hbx, -⟩ := orthAlg_props Q (ofE b hb)
      have h1 : ∀ Y, pp (polarMat Q) (b Y) v = 0 := fun Y => by
        have := h0 Y
        rwa [mul_apply_eq_comp, LinearMap.flip_apply, hev] at this
      refine LinearMap.ext fun Y => ?_
      rw [mul_apply_eq_comp, happ, ← hxv, ← pp_sqX h, ← hbx, h1, h1, zero_smul, zero_smul,
        add_zero, LinearMap.zero_apply]
  · refine isIndecK_prod (sqRep (omegaG Q)) P₀ (K ∙ omegaMat (polarMat Q)) ?_ ?_ ?_
    · exact lt_top_iff_ne_top.2 fun htop => hωP (htop ▸ Submodule.mem_top)
    · exact fun hle => hωP (hle (Submodule.mem_span_singleton_self _))
    · intro M hM hlt
      rw [Submodule.span_singleton_le_iff_mem]
      have hMB : ∀ b ∈ orthAlg Q, ∀ x ∈ M, b x ∈ M := fun b hb =>
        mem_envAlg_invariant _ M hM (toE b hb)
      have hXM : qRepX Q ∈ M := hlt.le hXP
      obtain ⟨Y, hYM, hYP⟩ := IsConcreteLE.exists_of_lt hlt
      by_cases hYΓ : Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ qRepX Q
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
        exact smul_mem_of_ne hYw this

end Models

section Even

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- The denominator `{(s + c X, f_Q(s) ω) : s ∈ Γ, c ∈ K}` of `I_0` for even `m`
(`family:orthogonal-image`), as in `orthInjModelsJX`. -/
noncomputable def evenDen (J X : Matrix (Fin n) (Fin n) K) :
    Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
  (Submodule.prod symSub (⊤ : Submodule K K)).map
    (LinearMap.prod ((LinearMap.fst K _ K) + (LinearMap.toSpanSingleton K _ X).comp
        (LinearMap.snd K _ K))
      ((LinearMap.toSpanSingleton K _ (omegaMat J)).comp ((fQ J X).comp (LinearMap.fst K _ K))))

omit [CharP K 2] in
theorem mem_evenDen (J X : Matrix (Fin n) (Fin n) K)
    (z : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :
    z ∈ evenDen J X ↔ ∃ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), ∃ c : K,
      z = (s + c • X, pp J X s • omegaMat J) := by
  constructor
  · rintro ⟨⟨s, c⟩, ⟨hs, -⟩, rfl⟩
    exact ⟨s, hs, c, rfl⟩
  · rintro ⟨s, hs, c, rfl⟩
    exact ⟨(s, c), ⟨hs, trivial⟩, rfl⟩

omit [CharP K 2] in
theorem diagEnd_apply {W : Type*} [AddCommGroup W] [Module K W] (a : Module.End K W) (x : W × W) :
    diagEnd W a x = (a x.1, a x.2) := rfl

variable (Q : QuadraticForm K (Fin n → K))

local notation "Jq" => polarMat Q
local notation "Xq" => qRepX Q
local notation "ωq" => omegaMat (polarMat Q)
local notation "⟪" Y ", " Z "⟫" => pp (polarMat Q) Y Z

/-- `evenDen` is invariant under `𝓑` (acting diagonally). -/
theorem evenDen_inv (hV : (ClForm.orthogonal Q).Valid)
    {b : Module.End K (Matrix (Fin n) (Fin n) K)} (hb : b ∈ orthAlg Q)
    {z : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K} (hz : z ∈ evenDen Jq Xq) :
    (b z.1, b z.2) ∈ evenDen Jq Xq := by
  have h := od_of Q hV
  obtain ⟨hbx, c, b', hω, hadj, hX, hX'⟩ := orthAlg_props Q hb
  obtain ⟨s, hs, d, rfl⟩ := (mem_evenDen _ _ _).1 hz
  rw [mem_evenDen]
  have hbs : sqX (b s) = 0 := by rw [← hbx, show sqX s = 0 from hs, map_zero]
  have hbsX : ⟪Xq, b s⟫ = c * ⟪Xq, s⟫ := by
    have hb'X : b' Xq = (b' Xq - c • Xq) + c • Xq := by abel
    rw [pp_comm h, hadj, hb'X, map_add, map_smul, pp_sym_alt h ((mem_ellKer h _).1 hX').1 hs,
      smul_eq_mul, zero_add, pp_comm h s]
  have hkX : ⟪Xq, b Xq - c • Xq⟫ = 0 := by
    rw [pp_comm h]; exact ((mem_ellKer h _).1 hX).2
  refine ⟨b s + d • (b Xq - c • Xq), Submodule.add_mem _ hbs
    (Submodule.smul_mem _ _ (ellKer_le_sym h hX)), d * c, Prod.ext ?_ ?_⟩
  · show b (s + d • Xq) = (b s + d • (b Xq - c • Xq)) + (d * c) • Xq
    rw [map_add, map_smul, smul_sub, smul_smul]; abel
  · show b (⟪Xq, s⟫ • ωq) = ⟪Xq, b s + d • (b Xq - c • Xq)⟫ • ωq
    rw [map_smul, hω, map_add, map_smul, hbsX, hkX, smul_zero, add_zero, smul_smul, mul_comm]

/-- **The model `I_0` for even `m`**, `(T ⊕ T)/{(s + c X, f_Q(s) ω)}`, is injective over `𝓑`
and indecomposable. -/
theorem evenModel (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    (hm : Even (n / 2))
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) =
      orthAlg Q) :
    IsAInjectiveK (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) ⊤ (evenDen Jq Xq) ∧
      IsIndecK (sqRep2 (omegaG Q)) ⊤ (evenDen Jq Xq) := by
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  have toE : ∀ b ∈ orthAlg Q, b ∈ envAlg (sqRep (omegaG Q)) := fun b hb => by
    rw [← SetLike.mem_coe, hB]; exact hb
  have ofE : ∀ b ∈ envAlg (sqRep (omegaG Q)), b ∈ orthAlg Q := fun b hb => by
    rw [← hB]; exact hb
  have hωX : ⟪ωq, Xq⟫ = 0 := pp_omega_X_even h hm
  have hXω : ⟪Xq, ωq⟫ = 0 := by rw [pp_comm h]; exact hωX
  have hωω : ⟪ωq, ωq⟫ = 0 := pp_omega_omega h
  have hxω : sqX ωq = 0 := sqX_omega h
  have hxX : sqX Xq = ωq := h.sqX_X
  -- the summand `⟨X, Y₀, ω, a⟩`, `x Y₀ = a`, `ℓ(a) = 1`
  obtain ⟨Y₀, hY₀ω⟩ := exists_pp_omega_one h hn
  have hωY₀ : ⟪ωq, Y₀⟫ = 1 := by rw [pp_comm h]; exact hY₀ω
  obtain ⟨a, ha_def⟩ : ∃ a, a = sqX Y₀ := ⟨_, rfl⟩
  have haA : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := ⟨Y₀, ha_def.symm⟩
  have haΓ := altSub_le_symSub haA
  have hxa : sqX a = 0 := haΓ
  have haX : ⟪a, Xq⟫ = 1 := by rw [ha_def, pp_sqX h, hxX, hY₀ω]
  have hXa : ⟪Xq, a⟫ = 1 := by rw [pp_comm h]; exact haX
  have haa : ⟪a, a⟫ = 0 := by rw [ha_def]; exact pp_sqX_sqX h _ _
  have haω : ⟪a, ωq⟫ = 0 := by rw [ha_def, ← hxX]; exact pp_sqX_sqX h _ _
  have hωa : ⟪ωq, a⟫ = 0 := by rw [pp_comm h]; exact haω
  set κ := ⟪Xq, Xq⟫ with hκ
  -- the dual vectors `q = X + a'` and `p`
  obtain ⟨a', ha'_def⟩ : ∃ a', a' = (-κ) • a + (κ * ⟪Y₀, a⟫ - ⟪Y₀, Xq⟫) • ωq := ⟨_, rfl⟩
  have ha'A : a' ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    rw [ha'_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ haA)
      (Submodule.smul_mem _ _ (omega_mem_alt h))
  have ha'X : ⟪a', Xq⟫ = -κ := by
    rw [ha'_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, haX, hωX, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨q, hq_def⟩ : ∃ q, q = Xq + a' := ⟨_, rfl⟩
  have hxq : sqX q = ωq := by
    rw [hq_def, ha'_def, map_add, map_add, map_smul, map_smul, hxa, hxω, hxX]; simp
  have pq : ∀ w, ⟪w, q⟫ = ⟪w, Xq⟫ + (-κ) * ⟪w, a⟫ + (κ * ⟪Y₀, a⟫ - ⟪Y₀, Xq⟫) * ⟪w, ωq⟫ := by
    intro w
    rw [hq_def, ha'_def, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_assoc]
  have hXq : ⟪Xq, q⟫ = 0 := by rw [pq, hXa, hXω, ← hκ]; ring
  have hωq : ⟪ωq, q⟫ = 0 := by rw [pq, hωX, hωa, hωω]; ring
  have hY₀q : ⟪Y₀, q⟫ = 0 := by rw [pq, hY₀ω]; ring
  have haq : ⟪a, q⟫ = 1 := by rw [pq, haX, haa, haω]; ring
  obtain ⟨α, hα⟩ : ∃ α : K, α = -⟪a, Y₀⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : K, β = -⟪Xq, Y₀⟫ - α * κ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : K, γ = -(⟪Y₀, Y₀⟫ + α * ⟪Y₀, Xq⟫ + β * ⟪Y₀, a⟫) := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p, p = Y₀ + α • Xq + β • a + γ • ωq := ⟨_, rfl⟩
  have pp' : ∀ w, ⟪w, p⟫ = ⟪w, Y₀⟫ + α * ⟪w, Xq⟫ + β * ⟪w, a⟫ + γ * ⟪w, ωq⟫ := by
    intro w
    rw [hp_def, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  have hXp : ⟪Xq, p⟫ = 0 := by
    rw [pp', hXa, hXω, ← hκ, hβ, pp_comm h Xq Y₀]; ring
  have hωp : ⟪ωq, p⟫ = 1 := by rw [pp', hωY₀, hωX, hωa, hωω]; ring
  have hY₀p : ⟪Y₀, p⟫ = 0 := by rw [pp', hY₀ω, hγ]; ring
  have hap : ⟪a, p⟫ = 0 := by rw [pp', haX, haa, haω, hα, pp_comm h a Y₀]; ring
  have hXxp : ⟪Xq, sqX p⟫ = 1 := by rw [← pp_sqX h, hxX, hωp]
  have hωxp : ⟪ωq, sqX p⟫ = 0 := by rw [← pp_sqX h, hxω, map_zero, LinearMap.zero_apply]
  have hY₀xp : ⟪Y₀, sqX p⟫ = 0 := by rw [← pp_sqX h, ← ha_def, hap]
  have haxp : ⟪a, sqX p⟫ = 0 := by rw [ha_def]; exact pp_sqX_sqX h _ _
  -- the idempotent `e` onto `⟨X, Y₀, ω, a⟩`
  obtain ⟨e, he_def⟩ : ∃ e, e = rk Jq Xq (sqX p) + rk Jq ωq p + rk Jq Y₀ ωq + rk Jq a q :=
    ⟨_, rfl⟩
  have happ : ∀ Z, e Z = ⟪Z, sqX p⟫ • Xq + ⟪Z, p⟫ • ωq + ⟪Z, ωq⟫ • Y₀ + ⟪Z, q⟫ • a := fun Z => by
    rw [he_def]; rfl
  have hepw : ∀ Z w, ⟪e Z, w⟫ = ⟪Z, sqX p⟫ * ⟪Xq, w⟫ + ⟪Z, p⟫ * ⟪ωq, w⟫ + ⟪Z, ωq⟫ * ⟪Y₀, w⟫ +
      ⟪Z, q⟫ * ⟪a, w⟫ := by
    intro Z w
    rw [happ]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have heq : ∀ Z, ⟪e Z, q⟫ = ⟪Z, q⟫ := fun Z => by rw [hepw, hXq, hωq, hY₀q, haq]; ring
  have hep : ∀ Z, ⟪e Z, p⟫ = ⟪Z, p⟫ := fun Z => by rw [hepw, hXp, hωp, hY₀p, hap]; ring
  have heX : e Xq = Xq := by rw [happ, hXxp, hXp, hXω, hXq]; simp
  have heω : e ωq = ωq := by rw [happ, hωxp, hωp, hωω, hωq]; simp
  have heY : e Y₀ = Y₀ := by rw [happ, hY₀xp, hY₀p, hY₀ω, hY₀q]; simp
  have hea : e a = a := by rw [happ, haxp, hap, haω, haq]; simp
  have hee : e * e = e := LinearMap.ext fun Z => by
    rw [mul_apply_eq_comp, happ Z, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, heX, heω, heY, hea]
  have heB : e ∈ orthAlg Q := by
    refine mem_orthAlg_of Q hV (a' := rk Jq (sqX p) Xq + rk Jq p ωq + rk Jq ωq Y₀ + rk Jq q a) 1
      (fun Z => ?_) (fun Y Z => ?_) ?_ ?_ ?_ ?_
    · rw [happ, happ]
      simp only [pp_sqX h, sqX_sqX, hxω, hxq, map_zero, zero_smul, map_add, map_smul, hxX, ← ha_def, hxa, smul_zero, add_zero, zero_add]
    · rw [he_def]
      simp only [LinearMap.add_apply, map_add, rk_adj h]
    · rw [heω, one_smul]
    · simp only [LinearMap.add_apply, rk_apply, hωX, hωω, hωY₀, hωa, zero_smul, one_smul,
        zero_add, add_zero]
    · rw [heX, one_smul, sub_self]; exact Submodule.zero_mem _
    · have : (rk Jq (sqX p) Xq + rk Jq p ωq + rk Jq ωq Y₀ + rk Jq q a) Xq - (1 : K) • Xq =
          κ • sqX p + ⟪Xq, Y₀⟫ • ωq + a' := by
        simp only [LinearMap.add_apply, rk_apply, ← hκ, hXω, hXa, zero_smul, one_smul, add_zero,
          hq_def]
        abel
      rw [this, mem_ellKer h]
      refine ⟨Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ⟨p, rfl⟩)
        (Submodule.smul_mem _ _ (omega_mem_alt h))) ha'A, ?_⟩
      rw [map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, pp_comm h (sqX p), hXxp, hωX, ha'X,
        smul_eq_mul, smul_eq_mul]
      ring
  -- the functional `μ(Z₁, Z₂) = ⟨Z₁, q⟩ + ⟨Z₂, p⟩`
  obtain ⟨μ, hμ_def⟩ : ∃ μ : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K →ₗ[K] K,
      μ = ((pp Jq).flip q).comp (LinearMap.fst K _ _) +
        ((pp Jq).flip p).comp (LinearMap.snd K _ _) := ⟨_, rfl⟩
  have hμapp : ∀ Y₁ Y₂, μ (Y₁, Y₂) = ⟪Y₁, q⟫ + ⟪Y₂, p⟫ := fun _ _ => by rw [hμ_def]; rfl
  have hμe : ∀ b Y₁ Y₂, μ (diagEnd _ (e * b) (Y₁, Y₂)) = ⟪b Y₁, q⟫ + ⟪b Y₂, p⟫ := by
    intro b Y₁ Y₂
    rw [diagEnd_apply, hμapp]
    show ⟪e (b Y₁), q⟫ + ⟪e (b Y₂), p⟫ = _
    rw [heq, hep]
  have hΓq : ∀ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), ⟪s, q⟫ = ⟪Xq, s⟫ := by
    intro s hs
    rw [pq, pp_sym_alt h haA hs, pp_sym_alt h (omega_mem_alt h) hs, pp_comm h s]; ring
  have hμD : ∀ t ∈ evenDen Jq Xq, μ t = 0 := by
    intro t ht
    obtain ⟨s, hs, c, rfl⟩ := (mem_evenDen _ _ _).1 ht
    rw [hμapp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hXq, map_smul,
      LinearMap.smul_apply, hωp, hΓq s hs, smul_zero, add_zero, smul_eq_mul, mul_one]
    exact CharTwo.add_self_eq_zero _
  have huniq : ∀ t ∈ (⊤ : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)),
      (∀ b ∈ envAlg (sqRep (omegaG Q)), μ (diagEnd _ (e * b) t) = 0) → t ∈ evenDen Jq Xq := by
    rintro ⟨Y₁, Y₂⟩ - ht
    have hb : ∀ b ∈ orthAlg Q, ⟪b Y₁, q⟫ + ⟪b Y₂, p⟫ = 0 := fun b hb => by
      rw [← hμe]; exact ht b (toE b hb)
    have h1 : ⟪Y₁, q⟫ + ⟪Y₂, p⟫ = 0 := by
      have := ht 1 (Submodule.subset_span ⟨1, map_one _⟩)
      rwa [hμe] at this
    have hY₂ : Y₂ ∈ K ∙ ωq := perp_omega h hn fun u hu => by
      have := hb _ (sk_mem Q hV hXω hu)
      simpa only [sk_apply, hxX, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hXq, hωq, hXp, hωp, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] using this
    have hY₁ : Y₁ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ Xq :=
      perp_ellKer h hn fun u hu => by
        have huX : ⟪Xq, u⟫ = 0 := by rw [pp_comm h]; exact ((mem_ellKer h u).1 hu).2
        have := hb _ (rk_mem Q hV haΓ (ellKer_le_sym h hu) (Or.inl huX) (Or.inr hu))
        simpa only [rk_apply, map_smul, LinearMap.smul_apply, haq, hap, smul_eq_mul, mul_one,
          mul_zero, add_zero] using this
    obtain ⟨κ₂, rfl⟩ := Submodule.mem_span_singleton.1 hY₂
    obtain ⟨γ', hγ', z, hz, rfl⟩ := Submodule.mem_sup.1 hY₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hXq, smul_zero, add_zero,
      hΓq γ' hγ', map_smul, LinearMap.smul_apply, hωp, smul_eq_mul, mul_one] at h1
    refine (mem_evenDen _ _ _).2 ⟨γ', hγ', c, Prod.ext rfl ?_⟩
    show κ₂ • ωq = ⟪Xq, γ'⟫ • ωq
    have : κ₂ = -⟪Xq, γ'⟫ := by linear_combination h1
    rw [this, CharTwo.neg_eq]
  have hfaith : ∀ b ∈ envAlg (sqRep (omegaG Q)),
      (∀ t ∈ (⊤ : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)),
        μ (diagEnd _ (e * b) t) = 0) → e * b = 0 := by
    intro b hb h0
    obtain ⟨hbx, -⟩ := orthAlg_props Q (ofE b hb)
    have h1 : ∀ Z, ⟪b Z, q⟫ = 0 := fun Z => by
      have := h0 (Z, 0) Submodule.mem_top
      rwa [hμe, map_zero, map_zero, LinearMap.zero_apply, add_zero] at this
    have h2 : ∀ Z, ⟪b Z, p⟫ = 0 := fun Z => by
      have := h0 (0, Z) Submodule.mem_top
      rwa [hμe, map_zero, map_zero, LinearMap.zero_apply, zero_add] at this
    refine LinearMap.ext fun Z => ?_
    have hxp0 : ⟪b Z, sqX p⟫ = 0 := by rw [← pp_sqX h, ← hbx, h2]
    have hω0 : ⟪b Z, ωq⟫ = 0 := by rw [← hxq, ← pp_sqX h, ← hbx, h1]
    rw [mul_apply_eq_comp, happ, hxp0, hω0, h1, h2]
    simp
  have hD : ∀ g, ∀ x ∈ evenDen Jq Xq, sqRep2 (omegaG Q) g x ∈ evenDen Jq Xq := fun g x hx =>
    evenDen_inv Q hV (ofE _ (Submodule.subset_span ⟨g, rfl⟩)) hx
  refine ⟨isAInjectiveK_of_functional (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) ⊤ (evenDen Jq Xq)
    (fun _ _ _ => Submodule.mem_top) hD (diagEnd _) (fun _ => rfl) e (toE e heB) hee μ hμD huniq
    (hsurj_of_faithful _ ⊤ (diagEnd _) e μ hfaith), ?_⟩
  -- the socle: the class of `(0, ω)`
  have h0ω : ((0 : Matrix (Fin n) (Fin n) K), ωq) ∉ evenDen Jq Xq := by
    intro hh
    obtain ⟨s, hs, c, hsc⟩ := (mem_evenDen _ _ _).1 hh
    have e1 : 0 = s + c • Xq := congrArg Prod.fst hsc
    have e2 : ωq = ⟪Xq, s⟫ • ωq := congrArg Prod.snd hsc
    have h3 := congrArg sqX e1
    rw [map_zero, map_add, map_smul, show sqX s = 0 from hs, zero_add, hxX] at h3
    rcases smul_eq_zero.1 h3.symm with hc | hω'
    · rw [hc, zero_smul, add_zero] at e1
      rw [← e1, map_zero, zero_smul] at e2
      exact omega_ne_zero h hn e2
    · exact omega_ne_zero h hn hω'
  refine isIndecK_of_socle (sqRep2 (omegaG Q)) ⊤ _ (K ∙ ((0 : Matrix (Fin n) (Fin n) K), ωq))
    (lt_top_iff_ne_top.2 fun htop => h0ω (htop ▸ Submodule.mem_top))
    (fun hle => h0ω (hle (Submodule.mem_span_singleton_self _))) ?_
  intro M hM hlt _
  rw [Submodule.span_singleton_le_iff_mem]
  have hMB : ∀ b ∈ orthAlg Q, ∀ Y₁ Y₂, (Y₁, Y₂) ∈ M → (b Y₁, b Y₂) ∈ M := fun b hb Y₁ Y₂ hY =>
    act_mem (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) (diagEnd _) (fun _ => rfl) M hM (toE b hb) _ hY
  have hDM : ∀ z ∈ evenDen Jq Xq, z ∈ M := fun z hz => hlt.le hz
  have hωD : (ωq, (0 : Matrix (Fin n) (Fin n) K)) ∈ evenDen Jq Xq :=
    (mem_evenDen _ _ _).2 ⟨ωq, omega_mem_sym h, 0, by rw [zero_smul, add_zero, hXω, zero_smul]⟩
  have hXD : (Xq, (0 : Matrix (Fin n) (Fin n) K)) ∈ evenDen Jq Xq :=
    (mem_evenDen _ _ _).2 ⟨0, Submodule.zero_mem _, 1, by rw [zero_add, one_smul, map_zero,
      zero_smul]⟩
  have haD : (a, ωq) ∈ evenDen Jq Xq :=
    (mem_evenDen _ _ _).2 ⟨a, haΓ, 0, by rw [zero_smul, add_zero, hXa, one_smul]⟩
  have hωK : ωq ∈ ellKer Jq := (mem_ellKer h _).2 ⟨omega_mem_alt h, hωX⟩
  have fin : ∀ c : K, c ≠ 0 → ((0 : Matrix (Fin n) (Fin n) K), c • ωq) ∈ M →
      ((0 : Matrix (Fin n) (Fin n) K), ωq) ∈ M := fun c hc hcm => by
    have := M.smul_mem c⁻¹ hcm
    rwa [Prod.smul_mk, smul_zero, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨⟨Y₁, Y₂⟩, hYM, hYD⟩ := IsConcreteLE.exists_of_lt hlt
  by_cases hY₂A : Y₂ ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))
  · by_cases hY₂ω : Y₂ ∈ K ∙ ωq
    · obtain ⟨κ₂, rfl⟩ := Submodule.mem_span_singleton.1 hY₂ω
      by_cases hY₁Γ : Y₁ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ Xq
      · obtain ⟨γ', hγ', z, hz, rfl⟩ := Submodule.mem_sup.1 hY₁Γ
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        have hd : (γ' + c • Xq, ⟪Xq, γ'⟫ • ωq) ∈ evenDen Jq Xq :=
          (mem_evenDen _ _ _).2 ⟨γ', hγ', c, rfl⟩
        have hne : κ₂ - ⟪Xq, γ'⟫ ≠ 0 := fun h0 => hYD (by rw [sub_eq_zero.1 h0]; exact hd)
        refine fin _ hne ?_
        have := M.sub_mem hYM (hDM _ hd)
        rwa [Prod.mk_sub_mk, sub_self, ← sub_smul] at this
      · obtain ⟨w, hw, hY₁w⟩ := ex_ellKer h hn hY₁Γ
        have hwX : ⟪Xq, w⟫ = 0 := by rw [pp_comm h]; exact ((mem_ellKer h w).1 hw).2
        have h4 := hMB _ (rk_mem Q hV haΓ (ellKer_le_sym h hw) (Or.inl hwX) (Or.inr hw)) _ _ hYM
        rw [rk_apply, rk_apply, map_smul, LinearMap.smul_apply,
          pp_alt_sym h (omega_mem_alt h) (ellKer_le_sym h hw), smul_zero, zero_smul] at h4
        have h5 := M.smul_mem (⟪Y₁, w⟫)⁻¹ h4
        rw [Prod.smul_mk, smul_smul, inv_mul_cancel₀ hY₁w, one_smul, smul_zero] at h5
        have := M.sub_mem (hDM _ haD) h5
        rwa [Prod.mk_sub_mk, sub_self, sub_zero] at this
    · obtain ⟨v, hvω, hY₂v⟩ := ex_omega h hn hY₂ω
      have h4 := hMB _ (sk_mem Q hV hXω hvω) _ _ hYM
      rw [sk_apply, sk_apply, hxX, ← pp_sqX h Y₂, show sqX Y₂ = 0 from altSub_le_symSub hY₂A,
        map_zero, LinearMap.zero_apply, zero_smul, zero_add] at h4
      have h3 : (⟪Y₁, sqX v⟫ • Xq + ⟪Y₁, v⟫ • ωq, (0 : Matrix (Fin n) (Fin n) K)) ∈ M := by
        have := Submodule.add_mem _ (Submodule.smul_mem _ (⟪Y₁, sqX v⟫) hXD)
          (Submodule.smul_mem _ (⟪Y₁, v⟫) hωD)
        rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero, add_zero] at this
        exact hDM _ this
      refine fin _ hY₂v ?_
      have := M.sub_mem h4 h3
      rwa [Prod.mk_sub_mk, sub_self, sub_zero] at this
  · obtain ⟨γ', hγ', hY₂γ⟩ := ex_sym h hY₂A
    have h4 := hMB _ (rk_mem Q hV (omega_mem_sym h) hγ' (Or.inr hωK) (Or.inl hXω)) _ _ hYM
    rw [rk_apply, rk_apply] at h4
    have h3 : (⟪Y₁, γ'⟫ • ωq, (0 : Matrix (Fin n) (Fin n) K)) ∈ M := by
      have := Submodule.smul_mem _ (⟪Y₁, γ'⟫) hωD
      rw [Prod.smul_mk, smul_zero] at this
      exact hDM _ this
    refine fin _ hY₂γ ?_
    have := M.sub_mem h4 h3
    rwa [Prod.mk_sub_mk, sub_self, sub_zero] at this

end Even

end GroupIso.Classical.P6bC2Img
