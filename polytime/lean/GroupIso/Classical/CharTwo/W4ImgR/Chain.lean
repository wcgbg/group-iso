import GroupIso.Classical.CharTwo.W4ImgR.BaseChange
import GroupIso.Classical.CharTwo.P6bC2Img.OrthPair

/-!
# A composition series of the orthogonal tensor square with absolutely simple factors

Helper for `GroupIso.Classical.P6bC2Img.orthogonal_sqTwistNoCommon` (`family:orthogonal-image`). Given that the defining-field enveloping algebra of `Ω(Q)` on
`T = Mat(n, K)` is `𝓑` (`orthAlg`), the following chains of `𝓑`-invariant subspaces have rank-one
rich steps (`RankOneRich`: every rank-one map of the step is induced by `𝓑`), realized by the
explicit elements `r_{u,v}` (`rk`) and `s_{u,v}` (`sk`) of `𝓑`:

* `m` odd (`oddChain`): `0 < K ω < A < Γ < Γ + K X < T`, with factors `K`, `H`, `W`, `K`, `H`;
* `m` even (`evenChain`): `0 < K ω < ker ℓ < Γ ∩ X^⊥ < Γ < Γ + K X < ω^⊥ < T`, with factors
  `K`, `H`, `W`, `K`, `K`, `H`, `K`.

Here `A = im x`, `Γ = ker x`, `ker ℓ = {a ∈ A : ⟨a, X⟩ = 0}` (`ellKer`), `X^⊥`, `ω^⊥` are taken
for the tensor polar pairing `⟨·,·⟩` (`pp`), `H ≅ ker ℓ / K ω` (or `ker ℓ`) and `W ≅ Γ/A ≅ V^{[1]}`
(`family:orthogonal-image`). The main result is `richChain_sqRep`.
-/

namespace GroupIso.W4ImgR

open GroupIso.Classical GroupIso.Classical.P6bC2Img Matrix

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) K

omit [CharP K 2] in
/-- Every functional on `T` is `⟨·, v⟩` for some `v` (nondegeneracy of the tensor polar pairing). -/
theorem exists_rep {J X : Mt} (h : OD J X) (μ : Mt →ₗ[K] K) : ∃ v, ∀ Y, μ Y = pp J Y v := by
  have hnd : (pp J).Nondegenerate := ⟨fun x hx => pp_nondeg h hx, fun y hy => pp_nondeg' h hy⟩
  refine ⟨(LinearMap.BilinForm.toDual (pp J) hnd).symm μ, fun Y => ?_⟩
  rw [pp_comm h, LinearMap.BilinForm.apply_toDual_symm_apply]

omit [CharP K 2] in
/-- A vector orthogonal to `A` lies in `Γ`. -/
theorem mem_sym_of_perp_alt {J X : Mt} (h : OD J X) {v : Mt}
    (hv : ∀ a ∈ (altSub : Submodule K Mt), pp J a v = 0) : v ∈ (symSub : Submodule K Mt) := by
  change sqX v = 0
  exact pp_nondeg h fun Z => by rw [pp_sqX h, pp_comm h]; exact hv _ ⟨Z, rfl⟩

omit [CharP K 2] in
/-- A one-dimensional step is rank-one rich (scalars lie in the enveloping algebra). -/
theorem rich_of_line {G : Type*} [Group G] {σ : Representation K G Mt} {N P : Submodule K Mt}
    {w : Mt} (hN : N ≤ P ⊔ K ∙ w) : RankOneRich σ N P := by
  intro μ hμ y hy
  have h1 : (1 : Module.End K Mt) ∈ envAlg σ := Submodule.subset_span ⟨1, map_one σ⟩
  obtain ⟨p₀, hp₀, z, hz, rfl⟩ := Submodule.mem_sup.1 (hN hy)
  obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨(μ w * e) • 1, Submodule.smul_mem _ _ h1, fun x hx => ?_⟩
  obtain ⟨p, hp, z', hz', rfl⟩ := Submodule.mem_sup.1 (hN hx)
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz'
  have : ((μ w * e) • (1 : Module.End K Mt)) (p + d • w) - μ (p + d • w) • (p₀ + e • w) =
      (μ w * e) • p - (d * μ w) • p₀ := by
    simp only [LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul, hμ p hp,
      smul_eq_mul, smul_add, smul_smul]
    rw [zero_add]; module
  rw [this]
  exact P.sub_mem (P.smul_mem _ hp) (P.smul_mem _ hp₀)

section Orth

variable (Q : QuadraticForm K (Fin n → K))

omit [CharP K 2] in
/-- The `𝓑`-invariant subspaces of the chains. -/
theorem orthAlg_inv_omega {b : Module.End K Mt} (hb : b ∈ orthAlg Q) :
    ∀ Y ∈ K ∙ omegaMat (polarMat Q), b Y ∈ K ∙ omegaMat (polarMat Q) := by
  obtain ⟨-, c, b', hω, -⟩ := orthAlg_props Q hb
  intro Y hY
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hY
  rw [map_smul, hω]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

omit [CharP K 2] in
theorem orthAlg_inv_alt {b : Module.End K Mt} (hb : b ∈ orthAlg Q) :
    ∀ Y ∈ (altSub : Submodule K Mt), b Y ∈ (altSub : Submodule K Mt) := by
  obtain ⟨hx, -⟩ := orthAlg_props Q hb
  rintro _ ⟨Z, rfl⟩
  exact ⟨b Z, (hx Z).symm⟩

omit [CharP K 2] in
theorem orthAlg_inv_sym {b : Module.End K Mt} (hb : b ∈ orthAlg Q) :
    ∀ Y ∈ (symSub : Submodule K Mt), b Y ∈ (symSub : Submodule K Mt) := by
  obtain ⟨hx, -⟩ := orthAlg_props Q hb
  intro Y hY
  change sqX (b Y) = 0
  rw [← hx, show sqX Y = 0 from hY, map_zero]

theorem orthAlg_inv_symX (hV : (ClForm.orthogonal Q).Valid) {b : Module.End K Mt}
    (hb : b ∈ orthAlg Q) :
    ∀ Y ∈ (symSub : Submodule K Mt) ⊔ K ∙ qRepX Q,
      b Y ∈ (symSub : Submodule K Mt) ⊔ K ∙ qRepX Q := by
  have h := od_of Q hV
  obtain ⟨-, c, b', -, -, hX, -⟩ := orthAlg_props Q hb
  intro Y hY
  obtain ⟨γ, hγ, z, hz, rfl⟩ := Submodule.mem_sup.1 hY
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, map_smul]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (orthAlg_inv_sym Q hb γ hγ)) ?_
  have : b (qRepX Q) = (b (qRepX Q) - c • qRepX Q) + c • qRepX Q := by abel
  rw [this, smul_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (ellKer_le_sym h hX)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _))))

theorem orthAlg_inv_ellKer (hV : (ClForm.orthogonal Q).Valid) {b : Module.End K Mt}
    (hb : b ∈ orthAlg Q) : ∀ Y ∈ ellKer (polarMat Q), b Y ∈ ellKer (polarMat Q) := by
  have h := od_of Q hV
  obtain ⟨-, c, b', -, hadj, -, hX'⟩ := orthAlg_props Q hb
  intro Y hY
  obtain ⟨hYa, hYX⟩ := (mem_ellKer h Y).1 hY
  refine (mem_ellKer h _).2 ⟨orthAlg_inv_alt Q hb Y hYa, ?_⟩
  rw [hadj]
  have : b' (qRepX Q) = (b' (qRepX Q) - c • qRepX Q) + c • qRepX Q := by abel
  rw [this, map_add, map_smul, hYX, smul_zero, add_zero]
  exact pp_alt_sym h hYa (ellKer_le_sym h hX')

theorem orthAlg_inv_kerfQ (hV : (ClForm.orthogonal Q).Valid) {b : Module.End K Mt}
    (hb : b ∈ orthAlg Q) :
    ∀ Y ∈ (symSub : Submodule K Mt) ⊓ LinearMap.ker (pp (polarMat Q) (qRepX Q)),
      b Y ∈ (symSub : Submodule K Mt) ⊓ LinearMap.ker (pp (polarMat Q) (qRepX Q)) := by
  have h := od_of Q hV
  obtain ⟨-, c, b', -, hadj, -, hX'⟩ := orthAlg_props Q hb
  intro Y hY
  obtain ⟨hYs, hYX⟩ := Submodule.mem_inf.1 hY
  rw [LinearMap.mem_ker] at hYX
  refine Submodule.mem_inf.2 ⟨orthAlg_inv_sym Q hb Y hYs, ?_⟩
  rw [LinearMap.mem_ker, pp_comm h, hadj]
  have : b' (qRepX Q) = (b' (qRepX Q) - c • qRepX Q) + c • qRepX Q := by abel
  rw [this, map_add, map_smul, pp_comm h Y (qRepX Q), hYX, smul_zero, add_zero]
  exact pp_sym_alt h ((mem_ellKer h _).1 hX').1 hYs

theorem orthAlg_inv_omPerp (hV : (ClForm.orthogonal Q).Valid) (hn : 0 < n)
    {b : Module.End K Mt} (hb : b ∈ orthAlg Q) :
    ∀ Y ∈ LinearMap.ker ((pp (polarMat Q)).flip (omegaMat (polarMat Q))),
      b Y ∈ LinearMap.ker ((pp (polarMat Q)).flip (omegaMat (polarMat Q))) := by
  have h := od_of Q hV
  have hc := hb.1
  obtain ⟨-, c, b', hω, -⟩ := orthAlg_props Q hb
  intro Y hY
  rw [LinearMap.mem_ker, LinearMap.flip_apply] at hY ⊢
  have hy : b * yOp (polarMat Q) = yOp (polarMat Q) * b :=
    hc (yOp (polarMat Q)) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have e := LinearMap.congr_fun hy Y
  rw [mul_apply_eq_comp, mul_apply_eq_comp, yOp_eq h, yOp_eq h, hY, zero_smul,
    map_zero] at e
  exact ((smul_eq_zero.1 e.symm).resolve_right (omega_ne_zero h hn))

/-- The chain for odd `m`: `0 < K ω < A < Γ < Γ + K X < T`. -/
noncomputable def oddChain : ℕ → Submodule K Mt
  | 0 => ⊥
  | 1 => K ∙ omegaMat (polarMat Q)
  | 2 => altSub
  | 3 => symSub
  | 4 => symSub ⊔ K ∙ qRepX Q
  | _ => ⊤

/-- The chain for even `m`: `0 < K ω < ker ℓ < Γ ∩ X^⊥ < Γ < Γ + K X < ω^⊥ < T`. -/
noncomputable def evenChain : ℕ → Submodule K Mt
  | 0 => ⊥
  | 1 => K ∙ omegaMat (polarMat Q)
  | 2 => ellKer (polarMat Q)
  | 3 => symSub ⊓ LinearMap.ker (pp (polarMat Q) (qRepX Q))
  | 4 => symSub
  | 5 => symSub ⊔ K ∙ qRepX Q
  | 6 => LinearMap.ker ((pp (polarMat Q)).flip (omegaMat (polarMat Q)))
  | _ => ⊤

theorem oddChain_inv (hV : (ClForm.orthogonal Q).Valid) {b : Module.End K Mt}
    (hb : b ∈ orthAlg Q) (t : ℕ) : ∀ Y ∈ oddChain Q t, b Y ∈ oddChain Q t := by
  match t with
  | 0 => intro Y hY; rw [oddChain, Submodule.mem_bot] at hY ⊢; rw [hY, map_zero]
  | 1 => exact orthAlg_inv_omega Q hb
  | 2 => exact orthAlg_inv_alt Q hb
  | 3 => exact orthAlg_inv_sym Q hb
  | 4 => exact orthAlg_inv_symX Q hV hb
  | _ + 5 => intro Y _; trivial

theorem evenChain_inv (hV : (ClForm.orthogonal Q).Valid) (hn : 0 < n) {b : Module.End K Mt}
    (hb : b ∈ orthAlg Q) (t : ℕ) : ∀ Y ∈ evenChain Q t, b Y ∈ evenChain Q t := by
  match t with
  | 0 => intro Y hY; rw [evenChain, Submodule.mem_bot] at hY ⊢; rw [hY, map_zero]
  | 1 => exact orthAlg_inv_omega Q hb
  | 2 => exact orthAlg_inv_ellKer Q hV hb
  | 3 => exact orthAlg_inv_kerfQ Q hV hb
  | 4 => exact orthAlg_inv_sym Q hb
  | 5 => exact orthAlg_inv_symX Q hV hb
  | 6 => exact orthAlg_inv_omPerp Q hV hn hb
  | _ + 7 => intro Y _; trivial

theorem oddChain_mono (hV : (ClForm.orthogonal Q).Valid) (t : ℕ) :
    oddChain Q t ≤ oddChain Q (t + 1) := by
  have h := od_of Q hV
  match t with
  | 0 => exact bot_le
  | 1 => exact (Submodule.span_singleton_le_iff_mem _ _).2 (omega_mem_alt h)
  | 2 => exact altSub_le_symSub
  | 3 => exact le_sup_left
  | 4 => exact le_top
  | _ + 5 => exact le_top

theorem evenChain_mono (hV : (ClForm.orthogonal Q).Valid) (hm : Even (n / 2)) (t : ℕ) :
    evenChain Q t ≤ evenChain Q (t + 1) := by
  have h := od_of Q hV
  match t with
  | 0 => exact bot_le
  | 1 =>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ((mem_ellKer h _).2
      ⟨omega_mem_alt h, pp_omega_X_even h hm⟩)
  | 2 =>
    intro Y hY
    refine Submodule.mem_inf.2 ⟨ellKer_le_sym h hY, ?_⟩
    rw [LinearMap.mem_ker, pp_comm h]; exact ((mem_ellKer h Y).1 hY).2
  | 3 => exact inf_le_left
  | 4 => exact le_sup_left
  | 5 =>
    refine sup_le (fun Y hY => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · rw [evenChain, LinearMap.mem_ker, LinearMap.flip_apply]
      exact pp_sym_alt h (omega_mem_alt h) hY
    · rw [evenChain, LinearMap.mem_ker, LinearMap.flip_apply, pp_comm h]
      exact pp_omega_X_even h hm
  | 6 => exact le_top
  | _ + 7 => exact le_top

/-! ## The rank-one rich steps -/

section Rich

/-- The step `Γ/A ≅ W` (`m` odd): `r_{u,v}` with `u, v ∈ Γ ∩ X^⊥`. -/
theorem rich_W_odd {G : Type*} [Group G] {σ : Representation K G Mt}
    (hV : (ClForm.orthogonal Q).Valid) (hn : 0 < n)
    (hE : ∀ a ∈ orthAlg Q, a ∈ envAlg σ) : RankOneRich σ symSub altSub := by
  have h := od_of Q hV
  obtain ⟨a₁, ha₁, ha₁X⟩ := exists_alt_one h hn
  have ha₁s := altSub_le_symSub ha₁
  have hXa₁ : pp (polarMat Q) (qRepX Q) a₁ = 1 := by rw [pp_comm h]; exact ha₁X
  intro μ hμ y hy
  obtain ⟨v₀, hv₀⟩ := exists_rep h μ
  have hv₀s : v₀ ∈ (symSub : Submodule K Mt) :=
    mem_sym_of_perp_alt h fun a ha => by rw [← hv₀]; exact hμ a ha
  set v := v₀ - pp (polarMat Q) (qRepX Q) v₀ • a₁ with hv
  set u := y - pp (polarMat Q) (qRepX Q) y • a₁ with hu
  have hvs : v ∈ (symSub : Submodule K Mt) := Submodule.sub_mem _ hv₀s (Submodule.smul_mem _ _ ha₁s)
  have hus : u ∈ (symSub : Submodule K Mt) := Submodule.sub_mem _ hy (Submodule.smul_mem _ _ ha₁s)
  have hXv : pp (polarMat Q) (qRepX Q) v = 0 := by
    rw [hv, map_sub, map_smul, hXa₁, smul_eq_mul, mul_one, sub_self]
  have hXu : pp (polarMat Q) (qRepX Q) u = 0 := by
    rw [hu, map_sub, map_smul, hXa₁, smul_eq_mul, mul_one, sub_self]
  refine ⟨rk (polarMat Q) u v, hE _ (rk_mem Q hV hus hvs (Or.inl hXv) (Or.inl hXu)),
    fun x hx => ?_⟩
  have e : pp (polarMat Q) x v = μ x := by
    rw [hv, map_sub, map_smul, smul_eq_mul, pp_sym_alt h ha₁ hx, mul_zero, sub_zero, hv₀]
  rw [rk_apply, e, ← smul_sub, hu, sub_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ ha₁))

/-- The step `(Γ ∩ X^⊥)/ker ℓ ≅ W` (`m` even): `r_{y,v}` with `v ∈ Γ ∩ X^⊥`. -/
theorem rich_W_even {G : Type*} [Group G] {σ : Representation K G Mt}
    (hV : (ClForm.orthogonal Q).Valid) (hn : 0 < n)
    (hE : ∀ a ∈ orthAlg Q, a ∈ envAlg σ) :
    RankOneRich σ ((symSub : Submodule K Mt) ⊓ LinearMap.ker (pp (polarMat Q) (qRepX Q)))
      (ellKer (polarMat Q)) := by
  have h := od_of Q hV
  obtain ⟨a₁, ha₁, ha₁X⟩ := exists_alt_one h hn
  have ha₁s := altSub_le_symSub ha₁
  have hXa₁ : pp (polarMat Q) (qRepX Q) a₁ = 1 := by rw [pp_comm h]; exact ha₁X
  intro μ hμ y hy
  obtain ⟨hys, hyX⟩ := Submodule.mem_inf.1 hy
  rw [LinearMap.mem_ker] at hyX
  obtain ⟨v₀, hv₀⟩ := exists_rep h μ
  have hμa : ∀ a ∈ (altSub : Submodule K Mt), μ a = pp (polarMat Q) a (qRepX Q) * μ a₁ := by
    intro a ha
    have hk : a - pp (polarMat Q) a (qRepX Q) • a₁ ∈ ellKer (polarMat Q) :=
      (mem_ellKer h _).2 ⟨Submodule.sub_mem _ ha (Submodule.smul_mem _ _ ha₁), by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ha₁X, smul_eq_mul,
          mul_one, sub_self]⟩
    have := hμ _ hk
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  set v₁ := v₀ - μ a₁ • qRepX Q with hv₁
  have hv₁s : v₁ ∈ (symSub : Submodule K Mt) := mem_sym_of_perp_alt h fun a ha => by
    rw [hv₁, map_sub, map_smul, smul_eq_mul, ← hv₀, hμa a ha]; ring
  set v := v₁ - pp (polarMat Q) (qRepX Q) v₁ • a₁ with hv
  have hvs : v ∈ (symSub : Submodule K Mt) := Submodule.sub_mem _ hv₁s (Submodule.smul_mem _ _ ha₁s)
  have hXv : pp (polarMat Q) (qRepX Q) v = 0 := by
    rw [hv, map_sub, map_smul, hXa₁, smul_eq_mul, mul_one, sub_self]
  refine ⟨rk (polarMat Q) y v, hE _ (rk_mem Q hV hys hvs (Or.inl hXv) (Or.inl hyX)),
    fun x hx => ?_⟩
  obtain ⟨hxs, hxX⟩ := Submodule.mem_inf.1 hx
  rw [LinearMap.mem_ker] at hxX
  have e : pp (polarMat Q) x v = μ x := by
    rw [hv, map_sub, map_smul, smul_eq_mul, pp_sym_alt h ha₁ hxs, mul_zero, sub_zero, hv₁,
      map_sub, map_smul, smul_eq_mul, pp_comm h x (qRepX Q), hxX, mul_zero, sub_zero, hv₀]
  rw [rk_apply, e, sub_self]
  exact Submodule.zero_mem _

/-- The step `A/K ω ≅ H` (`m` odd): `s_{u,v}` with `u, v ∈ ω^⊥`. -/
theorem rich_H1_odd {G : Type*} [Group G] {σ : Representation K G Mt}
    (hV : (ClForm.orthogonal Q).Valid) (hm : Odd (n / 2))
    (hE : ∀ a ∈ orthAlg Q, a ∈ envAlg σ) :
    RankOneRich σ altSub (K ∙ omegaMat (polarMat Q)) := by
  have h := od_of Q hV
  intro μ hμ y hy
  obtain ⟨v, hv⟩ := exists_rep h μ
  have hvω : pp (polarMat Q) v (omegaMat (polarMat Q)) = 0 := by
    rw [pp_comm h, ← hv]; exact hμ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨z, rfl⟩ := hy
  have hXω : pp (polarMat Q) (qRepX Q) (omegaMat (polarMat Q)) = 1 := by
    rw [pp_comm h]; exact pp_omega_X_odd h hm
  set u := z - pp (polarMat Q) z (omegaMat (polarMat Q)) • qRepX Q with hu
  have huω : pp (polarMat Q) u (omegaMat (polarMat Q)) = 0 := by
    rw [hu, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hXω, smul_eq_mul,
      mul_one, sub_self]
  refine ⟨sk (polarMat Q) u v, hE _ (sk_mem Q hV huω hvω), fun x hx => ?_⟩
  have h1 : pp (polarMat Q) x (sqX v) = 0 := by
    rw [← pp_sqX h, show sqX x = 0 from altSub_le_symSub hx, map_zero, LinearMap.zero_apply]
  rw [sk_apply, h1, zero_smul, zero_add, ← hv, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have : sqX u - sqX z = -(pp (polarMat Q) z (omegaMat (polarMat Q)) • omegaMat (polarMat Q)) := by
    rw [hu, map_sub, map_smul, h.sqX_X]; abel
  rw [this]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- A functional vanishing on `Γ + K X` is `⟨·, x w⟩` with `w ∈ ω^⊥`. -/
theorem exists_rep_symX (hV : (ClForm.orthogonal Q).Valid) (μ : Mt →ₗ[K] K)
    (hμ : ∀ x ∈ (symSub : Submodule K Mt) ⊔ K ∙ qRepX Q, μ x = 0) :
    ∃ w, pp (polarMat Q) w (omegaMat (polarMat Q)) = 0 ∧ ∀ Y, μ Y = pp (polarMat Q) Y (sqX w) := by
  have h := od_of Q hV
  obtain ⟨v₀, hv₀⟩ := exists_rep h μ
  have hv₀a : v₀ ∈ (altSub : Submodule K Mt) := perp_sym h fun γ hγ => by
    rw [pp_comm h, ← hv₀]; exact hμ γ (Submodule.mem_sup_left hγ)
  obtain ⟨w, rfl⟩ := hv₀a
  refine ⟨w, ?_, hv₀⟩
  rw [← h.sqX_X, ← pp_sqX h, pp_comm h, ← hv₀]
  exact hμ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

/-- The step `T/(Γ + K X) ≅ H` (`m` odd): `s_{u,w}` with `u, w ∈ ω^⊥`. -/
theorem rich_H2_odd {G : Type*} [Group G] {σ : Representation K G Mt}
    (hV : (ClForm.orthogonal Q).Valid) (hm : Odd (n / 2))
    (hE : ∀ a ∈ orthAlg Q, a ∈ envAlg σ) :
    RankOneRich σ ⊤ ((symSub : Submodule K Mt) ⊔ K ∙ qRepX Q) := by
  have h := od_of Q hV
  intro μ hμ y _
  obtain ⟨w, hwω, hw⟩ := exists_rep_symX Q hV μ hμ
  have hXω : pp (polarMat Q) (qRepX Q) (omegaMat (polarMat Q)) = 1 := by
    rw [pp_comm h]; exact pp_omega_X_odd h hm
  set u := y - pp (polarMat Q) y (omegaMat (polarMat Q)) • qRepX Q with hu
  have huω : pp (polarMat Q) u (omegaMat (polarMat Q)) = 0 := by
    rw [hu, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hXω, smul_eq_mul,
      mul_one, sub_self]
  refine ⟨sk (polarMat Q) u w, hE _ (sk_mem Q hV huω hwω), fun x _ => ?_⟩
  rw [sk_apply, ← hw]
  have : μ x • u + pp (polarMat Q) x w • sqX u - μ x • y =
      μ x • (-(pp (polarMat Q) y (omegaMat (polarMat Q)) • qRepX Q)) +
        pp (polarMat Q) x w • sqX u := by
    rw [hu]; module
  rw [this]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.smul_mem _ _
    (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))))
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ (altSub_le_symSub ⟨u, rfl⟩)))

/-- The step `ker ℓ / K ω ≅ H` (`m` even): `s_{z,v}` with `x z = y`. -/
theorem rich_H1_even {G : Type*} [Group G] {σ : Representation K G Mt}
    (hV : (ClForm.orthogonal Q).Valid)
    (hE : ∀ a ∈ orthAlg Q, a ∈ envAlg σ) :
    RankOneRich σ (ellKer (polarMat Q)) (K ∙ omegaMat (polarMat Q)) := by
  have h := od_of Q hV
  intro μ hμ y hy
  obtain ⟨v, hv⟩ := exists_rep h μ
  have hvω : pp (polarMat Q) v (omegaMat (polarMat Q)) = 0 := by
    rw [pp_comm h, ← hv]; exact hμ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨hya, hyX⟩ := (mem_ellKer h y).1 hy
  obtain ⟨z, rfl⟩ := hya
  have hzω : pp (polarMat Q) z (omegaMat (polarMat Q)) = 0 := by
    rw [← ell_sqX h, ell_alt h ⟨z, rfl⟩]; exact hyX
  refine ⟨sk (polarMat Q) z v, hE _ (sk_mem Q hV hzω hvω), fun x hx => ?_⟩
  have h1 : pp (polarMat Q) x (sqX v) = 0 := by
    rw [← pp_sqX h, show sqX x = 0 from ellKer_le_sym h hx, map_zero, LinearMap.zero_apply]
  rw [sk_apply, h1, zero_smul, zero_add, ← hv, sub_self]
  exact Submodule.zero_mem _

/-- The step `ω^⊥/(Γ + K X) ≅ H` (`m` even): `s_{y,w}`. -/
theorem rich_H2_even {G : Type*} [Group G] {σ : Representation K G Mt}
    (hV : (ClForm.orthogonal Q).Valid)
    (hE : ∀ a ∈ orthAlg Q, a ∈ envAlg σ) :
    RankOneRich σ (LinearMap.ker ((pp (polarMat Q)).flip (omegaMat (polarMat Q))))
      ((symSub : Submodule K Mt) ⊔ K ∙ qRepX Q) := by
  intro μ hμ y hy
  rw [LinearMap.mem_ker, LinearMap.flip_apply] at hy
  obtain ⟨w, hwω, hw⟩ := exists_rep_symX Q hV μ hμ
  refine ⟨sk (polarMat Q) y w, hE _ (sk_mem Q hV hy hwω), fun x _ => ?_⟩
  rw [sk_apply, ← hw, add_sub_cancel_left]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (altSub_le_symSub ⟨y, rfl⟩))

end Rich

/-- **The rank-one rich chain of `T`** (`family:orthogonal-image`): given that the enveloping algebra of
`Ω(Q)` on `T` is `𝓑`, the tensor square has a chain of invariant subspaces with rank-one rich
steps (`oddChain` for `m` odd, `evenChain` for `m` even). -/
theorem richChain_sqRep (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K Mt)) = orthAlg Q) :
    ∃ c L, RichChain (sqRep (omegaG Q)) c L := by
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  have hE : ∀ a ∈ orthAlg Q, a ∈ envAlg (sqRep (omegaG Q)) := fun a ha => by
    rw [← SetLike.mem_coe, hB]; exact ha
  have hσ : ∀ g, sqRep (omegaG Q) g ∈ orthAlg Q := fun g => by
    rw [← hB]; exact Submodule.subset_span ⟨g, rfl⟩
  rcases Nat.even_or_odd (n / 2) with hm | hm
  · refine ⟨evenChain Q, 7, rfl, rfl, evenChain_mono Q hV hm,
      fun t g x hx => evenChain_inv Q hV hn (hσ g) t x hx, fun t ht => ?_⟩
    interval_cases t
    · exact rich_of_line (w := omegaMat (polarMat Q)) le_sup_right
    · exact rich_H1_even Q hV hE
    · exact rich_W_even Q hV hn hE
    · obtain ⟨γ₀, hγ₀, h1⟩ := exists_gamma0 Q hV hn
      refine rich_of_line (w := γ₀) fun γ hγ => ?_
      refine Submodule.mem_sup.2 ⟨γ - pp (polarMat Q) (qRepX Q) γ • γ₀,
        Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hγ (Submodule.smul_mem _ _ hγ₀), ?_⟩,
        pp (polarMat Q) (qRepX Q) γ • γ₀, Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
    · exact rich_of_line (w := qRepX Q) le_rfl
    · exact rich_H2_even Q hV hE
    · obtain ⟨Y₀, hY₀⟩ := exists_pp_omega_one h hn
      refine rich_of_line (w := Y₀) fun Y _ => ?_
      refine Submodule.mem_sup.2 ⟨Y - pp (polarMat Q) Y (omegaMat (polarMat Q)) • Y₀, ?_,
        pp (polarMat Q) Y (omegaMat (polarMat Q)) • Y₀, Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
      change _ ∈ LinearMap.ker _
      rw [LinearMap.mem_ker, LinearMap.flip_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, hY₀, smul_eq_mul, mul_one, sub_self]
  · refine ⟨oddChain Q, 5, rfl, rfl, oddChain_mono Q hV,
      fun t g x hx => oddChain_inv Q hV (hσ g) t x hx, fun t ht => ?_⟩
    interval_cases t
    · exact rich_of_line (w := omegaMat (polarMat Q)) le_sup_right
    · exact rich_H1_odd Q hV hm hE
    · exact rich_W_odd Q hV hn hE
    · exact rich_of_line (w := qRepX Q) le_rfl
    · exact rich_H2_odd Q hV hm hE

end Orth

end GroupIso.W4ImgR
