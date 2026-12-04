import GroupIso.Classical.CharTwo.W5OrthImg.Alg

/-!
# The algebra `𝓑` is spanned by `1`, the `s_{p,q}` and the `r_{p,q}`

Helpers (wave 5, key `OrthImg`) for `GroupIso.Classical.orthAlg_subset_envAlg_odd` and
`GroupIso.Classical.orthAlg_subset_envAlg_even` (`family:orthogonal-image`). Over a field of
characteristic 2 with `OD J X`:

* `mem_span_rk`: an operator with image in `P` that kills `Qs^⊥` lies in the span of the rank-one
  operators `r_{p,q}`, `p ∈ P`, `q ∈ Qs`;
* `mem_span_of_orthAlg`: every operator `b` with the defining properties of `𝓑` (it commutes with
  `x` and `y`, `b ω = c ω`, and `b X - c X`, `b' X - c X ∈ ker ℓ` for its adjoint `b'`) is
  `c · 1 + Σ s_{p,q} + Σ r_{p',q'}` with `p, q ∈ ω^⊥` and `p', q' ∈ Γ ∩ X^⊥`. This is the block
  description of `𝓑` used in the paper's calculation, in a form that does not depend on the parity
  of `m`.
-/

namespace GroupIso.W5OrthImg

open GroupIso.Classical GroupIso.Classical.P6bC2Img Matrix

variable {L : Type} [Field L] {n : ℕ} {J X : Matrix (Fin n) (Fin n) L}

local notation "Mt" => Matrix (Fin n) (Fin n) L

/-- `Γ ∩ X^⊥`. -/
def gam0 (J X : Matrix (Fin n) (Fin n) L) : Submodule L (Matrix (Fin n) (Fin n) L) :=
  symSub ⊓ LinearMap.ker (pp J X)

/-- `ω^⊥`. -/
noncomputable def omPerp (J : Matrix (Fin n) (Fin n) L) : Submodule L (Matrix (Fin n) (Fin n) L) :=
  LinearMap.ker ((pp J).flip (omegaMat J))

theorem mem_gam0 {Y : Mt} : Y ∈ gam0 J X ↔ sqX Y = 0 ∧ pp J X Y = 0 := Iff.rfl

theorem mem_omPerp {Y : Mt} : Y ∈ omPerp J ↔ pp J Y (omegaMat J) = 0 := Iff.rfl

/-- The span of the `s_{p,q}`, `p, q ∈ ω^⊥`. -/
noncomputable def sSpan (J : Matrix (Fin n) (Fin n) L) : Submodule L (Module.End L Mt) :=
  Submodule.span L {a | ∃ p ∈ omPerp J, ∃ q ∈ omPerp J, a = sk J p q}

/-- The span of the `r_{p,q}`, `p, q ∈ Γ ∩ X^⊥`. -/
noncomputable def rSpan (J X : Matrix (Fin n) (Fin n) L) : Submodule L (Module.End L Mt) :=
  Submodule.span L {a | ∃ p ∈ gam0 J X, ∃ q ∈ gam0 J X, a = rk J p q}

/-- **Rank-one decomposition.** An operator `a` with image in `P` that vanishes on
`Qs^⊥ = {Y : ⟨Y, q⟩ = 0 for all q ∈ Qs}` lies in the span of the `r_{p,q}`, `p ∈ P`, `q ∈ Qs`. -/
theorem mem_span_rk (h : OD J X) (P Qs : Submodule L Mt) (a : Module.End L Mt)
    (haP : ∀ Y, a Y ∈ P) (haQ : ∀ Y, (∀ q ∈ Qs, pp J Y q = 0) → a Y = 0) :
    a ∈ Submodule.span L {r | ∃ p ∈ P, ∃ q ∈ Qs, r = rk J p q} := by
  set b := Module.finBasis L Qs
  set k := Module.finrank L Qs
  let Φ : Mt →ₗ[L] (Fin k → L) := LinearMap.pi fun i => (pp J).flip (b i)
  have hΦ : ∀ Y i, Φ Y i = pp J Y (b i) := fun _ _ => rfl
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v, v ∉ LinearMap.range Φ := by
      by_contra hc; push Not at hc; exact hne (eq_top_iff.2 fun v _ => hc v)
    obtain ⟨φ, hφv, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    set c : Fin k → L := fun i => φ (Pi.single i 1)
    have hφx : ∀ x : Fin k → L, φ x = ∑ i, x i * c i := by
      intro x
      conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : Fin k → L) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul, c]
    have h0 : ∀ Y, pp J Y (∑ i, c i • (b i : Mt)) = 0 := by
      intro Y
      have : φ (Φ Y) = 0 := by
        have : φ (Φ Y) ∈ (LinearMap.range Φ).map φ := ⟨Φ Y, ⟨Y, rfl⟩, rfl⟩
        rwa [hφ, Submodule.mem_bot] at this
      rw [hφx] at this
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [hΦ]; ring
    have hsum : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      simpa using pp_nondeg' h h0
    have hc0 : ∀ i, c i = 0 := fun i =>
      (Fintype.linearIndependent_iff.1 b.linearIndependent) c hsum i
    exact hφv (by rw [hφx v]; simp [hc0])
  choose Yb hYb using fun i => hsurj (Pi.single i 1)
  have hY : ∀ Y, a Y = ∑ i, pp J Y (b i) • a (Yb i) := by
    intro Y
    have hzj : ∀ j, pp J (Y - ∑ i, pp J Y (b i) • Yb i) (b j) = 0 := by
      intro j
      rw [← hΦ, map_sub, map_sum]
      simp only [map_smul, hYb, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, hΦ]
      rw [Finset.sum_ite_eq]; simp
    have hz : ∀ q ∈ Qs, pp J (Y - ∑ i, pp J Y (b i) • Yb i) q = 0 := by
      intro q hq
      have hq' : q = ∑ j, b.repr ⟨q, hq⟩ j • (b j : Mt) := by
        have := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
        rw [Submodule.coe_sum] at this
        simpa only [Submodule.coe_smul] using this.symm
      rw [hq', map_sum]
      simp only [map_smul, hzj, smul_zero, Finset.sum_const_zero]
    have := haQ _ hz
    rw [map_sub, sub_eq_zero, map_sum] at this
    rw [this]; simp only [map_smul]
  have ha : a = ∑ i, rk J (a (Yb i)) (b i) :=
    LinearMap.ext fun Y => by rw [hY, LinearMap.sum_apply]; rfl
  rw [ha]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, haP _, _, (b i).2, rfl⟩

variable [CharP L 2]

theorem sk_sqX (h : OD J X) (u v Y : Mt) : sk J u v (sqX Y) = sqX (sk J u v Y) := by
  rw [sk_apply, sk_apply, pp_sqX_sqX h, zero_smul, zero_add, pp_sqX h, map_add, map_smul,
    map_smul, sqX_sqX, smul_zero, add_zero]

theorem sSpan_sqX (h : OD J X) {a : Module.End L Mt} (ha : a ∈ sSpan J) (Y : Mt) :
    a (sqX Y) = sqX (a Y) := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨p, -, q, -, rfl⟩ := hx; exact sk_sqX h p q Y
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem ellKer_le_gam0 (h : OD J X) : ellKer J ≤ gam0 J X := fun a ha =>
  ⟨ellKer_le_sym h ha, LinearMap.mem_ker.2 (by rw [pp_comm h]; exact ((mem_ellKer h a).1 ha).2)⟩

theorem sqX_omPerp_mem (h : OD J X) {p : Mt} (hp : p ∈ omPerp J) : sqX p ∈ gam0 J X :=
  ⟨sqX_sqX p, LinearMap.mem_ker.2 (by rw [pp_X_sqX h]; exact hp)⟩

/-- **The spanning set of `𝓑`** (the block descriptions of `family:orthogonal-image`,
without coordinates). -/
theorem mem_span_of_orthAlg (h : OD J X) (hn : 0 < n) {γ₀ : Mt} (hγ₀ : sqX γ₀ = 0)
    (h1 : pp J X γ₀ = 1) (b b' : Module.End L Mt) (c : L)
    (hx : ∀ Y, b (sqX Y) = sqX (b Y)) (hy : ∀ Y, b (yOp J Y) = yOp J (b Y))
    (hω : b (omegaMat J) = c • omegaMat J) (hadj : ∀ Y Z, pp J (b Y) Z = pp J Y (b' Z))
    (hX : b X - c • X ∈ ellKer J) (hX' : b' X - c • X ∈ ellKer J) :
    b ∈ Submodule.span L {(1 : Module.End L Mt)} ⊔ sSpan J ⊔ rSpan J X := by
  have hω0 : omegaMat J ≠ 0 := omega_ne_zero h hn
  have hbω : ∀ Y, pp J (b Y) (omegaMat J) = c * pp J Y (omegaMat J) := by
    intro Y
    have e := hy Y
    rw [yOp_eq h, yOp_eq h, map_smul, hω, smul_smul] at e
    have e2 := sub_eq_zero.2 e
    rw [← sub_smul] at e2
    have e3 := (smul_eq_zero.1 e2).resolve_right hω0
    rw [sub_eq_zero] at e3
    rw [← e3]; ring
  set b₀ := b - c • (1 : Module.End L Mt) with hb₀def
  set b₀' := b' - c • (1 : Module.End L Mt) with hb₀'def
  have hb₀ : ∀ Y, b₀ Y = b Y - c • Y := fun Y => rfl
  have hb₀' : ∀ Y, b₀' Y = b' Y - c • Y := fun Y => rfl
  have hadj₀ : ∀ Y Z, pp J (b₀ Y) Z = pp J Y (b₀' Z) := by
    intro Y Z
    rw [hb₀, hb₀', map_sub, map_sub, LinearMap.sub_apply, hadj, map_smul, map_smul,
      LinearMap.smul_apply]
  have hx₀ : ∀ Y, b₀ (sqX Y) = sqX (b₀ Y) := by
    intro Y; rw [hb₀, hb₀, hx, map_sub, map_smul]
  have hT : ∀ Y, b₀ Y ∈ omPerp J := by
    intro Y
    rw [mem_omPerp, hb₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hbω,
      smul_eq_mul, sub_self]
  have hX₀ : b₀ X ∈ ellKer J := by rw [hb₀]; exact hX
  have hX₀' : b₀' X ∈ ellKer J := by rw [hb₀']; exact hX'
  have hΓ : ∀ γ, sqX γ = 0 → b₀ γ ∈ gam0 J X := by
    intro γ hγ
    refine ⟨?_, LinearMap.mem_ker.2 ?_⟩
    · change sqX (b₀ γ) = 0; rw [← hx₀, hγ, map_zero]
    · rw [pp_comm h, hadj₀]; exact pp_sym_alt h ((mem_ellKer h _).1 hX₀').1 hγ
  set M := (symSub : Submodule L Mt) ⊔ L ∙ X
  have hMG : ∀ Y ∈ M, b₀ Y ∈ gam0 J X := by
    intro Y hY
    obtain ⟨γ, hγ, z, hz, rfl⟩ := Submodule.mem_sup.1 hY
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_add, map_smul]
    exact (gam0 J X).add_mem (hΓ γ hγ) ((gam0 J X).smul_mem t (ellKer_le_gam0 h hX₀))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl M
  set π := C.projection M hC.symm
  have hπM : ∀ Y ∈ M, π Y = 0 := fun Y hY => Submodule.projection_apply_of_mem_right _ hY
  have hπs : ∀ Y, Y - π Y ∈ M := by
    intro Y
    have := Submodule.projection_add_projection_eq_self hC.symm Y
    rw [← eq_sub_iff_add_eq'] at this
    rw [← this]
    exact Submodule.projection_apply_mem _ _
  have hφ : b₀ ∘ₗ π ∈ Submodule.span L {r | ∃ p ∈ omPerp J, ∃ q ∈ ellKer J, r = rk J p q} :=
    mem_span_rk h (omPerp J) (ellKer J) _ (fun Y => hT _) (fun Y hY => by
      rw [LinearMap.comp_apply, hπM Y (perp_ellKer h hn fun a ha => hY a ha), map_zero])
  have hlift : ∀ φ ∈ Submodule.span L {r | ∃ p ∈ omPerp J, ∃ q ∈ ellKer J, r = rk J p q},
      ∃ σ ∈ sSpan J, (∀ Y, σ Y - φ Y ∈ gam0 J X) ∧ σ X = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, a, ha, rfl⟩ := hx
      obtain ⟨q', hq'⟩ := ((mem_ellKer h a).1 ha).1
      have haX : pp J a X = 0 := ((mem_ellKer h a).1 ha).2
      set qa := q' - pp J X q' • γ₀
      have hqa : sqX qa = a := by simp only [qa, map_sub, map_smul, hγ₀, smul_zero, sub_zero, hq']
      have hqω : qa ∈ omPerp J := by
        rw [mem_omPerp]
        simp only [qa, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
        rw [pp_sym_alt h (omega_mem_alt h) hγ₀, ← pp_X_sqX h, hq', pp_comm h, haX]; simp
      have hqX : pp J X qa = 0 := by simp [qa, h1]
      refine ⟨sk J p qa, Submodule.subset_span ⟨p, hp, qa, hqω, rfl⟩, fun Y => ?_, ?_⟩
      · have e : sk J p qa Y - rk J p a Y = pp J Y qa • sqX p := by
          rw [sk_apply, rk_apply, hqa]; abel
        rw [e]; exact (gam0 J X).smul_mem _ (sqX_omPerp_mem h hp)
      · rw [sk_apply, hqa, pp_comm h X a, haX, hqX, zero_smul, zero_smul, add_zero]
    | zero => exact ⟨0, Submodule.zero_mem _, fun Y => by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨σ, hσ, h2, h3⟩ := hx
      obtain ⟨τ, hτ, h4, h5⟩ := hy
      refine ⟨σ + τ, Submodule.add_mem _ hσ hτ, fun Y => ?_, by simp [h3, h5]⟩
      have := (gam0 J X).add_mem (h2 Y) (h4 Y)
      convert this using 1
      simp only [LinearMap.add_apply]; abel
    | smul t x _ hx =>
      obtain ⟨σ, hσ, h2, h3⟩ := hx
      refine ⟨t • σ, Submodule.smul_mem _ t hσ, fun Y => ?_, by simp [h3]⟩
      have := (gam0 J X).smul_mem t (h2 Y)
      convert this using 1
      simp only [LinearMap.smul_apply, smul_sub]
  obtain ⟨σ, hσS, hσΓ, hσX⟩ := hlift _ hφ
  obtain ⟨p₀, hp₀⟩ := ((mem_ellKer h _).1 hX₀).1
  have hp₀ω : p₀ ∈ omPerp J := by
    rw [mem_omPerp, ← pp_X_sqX h, hp₀, pp_comm h]; exact ((mem_ellKer h _).1 hX₀).2
  have hγ₀ω : γ₀ ∈ omPerp J := mem_omPerp.2 (pp_sym_alt h (omega_mem_alt h) hγ₀)
  have hsk₀ : ∀ Y, sk J p₀ γ₀ Y = pp J Y γ₀ • b₀ X := by
    intro Y; rw [sk_apply, hγ₀, map_zero, zero_smul, zero_add, hp₀]
  obtain ⟨D, hDdef⟩ : ∃ D, D = b₀ - σ - sk J p₀ γ₀ := ⟨_, rfl⟩
  have hDY : ∀ Y, D Y = b₀ (Y - π Y) - (σ Y - b₀ (π Y)) - pp J Y γ₀ • b₀ X := by
    intro Y
    rw [hDdef, LinearMap.sub_apply, LinearMap.sub_apply, hsk₀, map_sub]; abel
  have hDG : ∀ Y, D Y ∈ gam0 J X := by
    intro Y
    rw [hDY]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hMG _ (hπs Y)) (hσΓ Y))
      (Submodule.smul_mem _ _ (ellKer_le_gam0 h hX₀))
  have hD : D ∈ rSpan J X := by
    refine mem_span_rk h (gam0 J X) (gam0 J X) D hDG fun Y hY => ?_
    have hY' := perp_kerfQ h hγ₀ h1 (fun γ hγ hXγ => hY γ ⟨hγ, hXγ⟩)
    obtain ⟨a, ⟨Z, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hY'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hDx : D (sqX Z) = sqX (D Z) := by
      simp only [hDdef, LinearMap.sub_apply, hx₀, sSpan_sqX h hσS, sk_sqX h, map_sub]
    have hDX : D X = 0 := by
      simp only [hDdef, LinearMap.sub_apply, hσX, hsk₀, h1, one_smul, sub_zero,
        sub_self]
    rw [map_add, map_smul, hDx, hDX, smul_zero, add_zero]
    exact (hDG Z).1
  have hb : b = c • (1 : Module.End L Mt) + (σ + sk J p₀ γ₀) + D := by
    rw [hDdef, hb₀def]; abel
  rw [hb]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.add_mem _ hσS
      (Submodule.subset_span ⟨p₀, hp₀ω, γ₀, hγ₀ω, rfl⟩))))) (Submodule.mem_sup_right hD)


/-! ## An algebra containing the Siegel coefficients contains `1`, all `s_{p,q}` and all `r_{p,q}` -/

omit [CharP L 2] in
theorem rk_add_left (u u' v : Mt) : rk J (u + u') v = rk J u v + rk J u' v :=
  LinearMap.ext fun Y => by simp [rk_apply, smul_add]

omit [CharP L 2] in
theorem rk_smul_left (t : L) (u v : Mt) : rk J (t • u) v = t • rk J u v :=
  LinearMap.ext fun Y => by simp [rk_apply, smul_smul, mul_comm]

omit [CharP L 2] in
theorem rk_add_right (u v v' : Mt) : rk J u (v + v') = rk J u v + rk J u v' :=
  LinearMap.ext fun Y => by simp [rk_apply, add_smul]

omit [CharP L 2] in
theorem rk_smul_right (t : L) (u v : Mt) : rk J u (t • v) = t • rk J u v :=
  LinearMap.ext fun Y => by simp [rk_apply, smul_smul]

omit [CharP L 2] in
theorem rk_zero_left (v : Mt) : rk J 0 v = 0 := LinearMap.ext fun Y => by simp [rk_apply]

omit [CharP L 2] in
theorem rk_zero_right (u : Mt) : rk J u 0 = 0 := LinearMap.ext fun Y => by simp [rk_apply]

omit [CharP L 2] in
theorem sk_add_left (u u' v : Mt) : sk J (u + u') v = sk J u v + sk J u' v := by
  simp only [sk, map_add, rk_add_left]; abel

omit [CharP L 2] in
theorem sk_smul_left (t : L) (u v : Mt) : sk J (t • u) v = t • sk J u v := by
  simp only [sk, map_smul, rk_smul_left, smul_add]

omit [CharP L 2] in
theorem sk_add_right (u v v' : Mt) : sk J u (v + v') = sk J u v + sk J u v' := by
  simp only [sk, map_add, rk_add_right]; abel

omit [CharP L 2] in
theorem sk_smul_right (t : L) (u v : Mt) : sk J u (t • v) = t • sk J u v := by
  simp only [sk, map_smul, rk_smul_right, smul_add]

/-- The subspace `{p : f p ∈ E}` for an additive, homogeneous `f`. -/
def preSub (E : Submodule L (Module.End L Mt)) (f : Mt → Module.End L Mt)
    (hf0 : f 0 = 0) (hfa : ∀ u u', f (u + u') = f u + f u') (hfs : ∀ (t : L) u, f (t • u) = t • f u) :
    Submodule L Mt where
  carrier := {p | f p ∈ E}
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, hfa]; exact E.add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, hf0]; exact E.zero_mem
  smul_mem' t a ha := by simp only [Set.mem_ofPred_eq, hfs]; exact E.smul_mem t ha

/-- **The Siegel coefficients generate.** Let `E` be a subspace of `End_L(T)` closed under
products, commuting with `x`, closed under adjoints for `⟨·,·⟩`, and containing the Siegel
coefficient operators `L₁, L₂, L₄` for every singular `c` and `d ⊥ c`. Given a frame of three
hyperbolic pairs, `E` contains every `r_{p,q}` with `p, q ∈ Γ ∩ X^⊥` and every `s_{p,q}` with
`p, q ∈ ω^⊥`. -/
theorem spans_le_of_moves (H : HypFrame J X) (E : Submodule L (Module.End L Mt))
    (hmul : ∀ a b, a ∈ E → b ∈ E → a * b ∈ E) (hx : ∀ a ∈ E, ∀ Y, a (sqX Y) = sqX (a Y))
    (hadj : ∀ a ∈ E, ∃ a' ∈ E, ∀ Y Z, pp J (a Y) Z = pp J Y (a' Z))
    (hL : ∀ c d, qf J X c = 0 → bf J c d = 0 →
      Lop1 J c d ∈ E ∧ Lop2 J X c d ∈ E ∧ Lop4 J X c d ∈ E) :
    rSpan J X ≤ E ∧ sSpan J ≤ E := by
  have h := H.od
  -- left and right stability
  have hleft : ∀ (N : Submodule L Mt), (∀ a ∈ E, ∀ Y ∈ N, a Y ∈ N) → Moves J X N :=
    fun N hN c d hc hcd Y hY => ⟨hN _ (hL c d hc hcd).1 Y hY, hN _ (hL c d hc hcd).2.1 Y hY,
      hN _ (hL c d hc hcd).2.2 Y hY⟩
  -- the adjoint of an element of `E`, on the other side
  have hadj' : ∀ a ∈ E, ∃ a' ∈ E, ∀ Y Z, pp J (a' Y) Z = pp J Y (a Z) := by
    intro a ha
    obtain ⟨a', ha', h'⟩ := hadj a ha
    exact ⟨a', ha', fun Y Z => by rw [pp_comm h, ← h', pp_comm h]⟩
  have hrk_left : ∀ (a : Module.End L Mt) (u v : Mt), a * rk J u v = rk J (a u) v :=
    fun a u v => LinearMap.ext fun Y => by simp [rk_apply]
  have hrk_right : ∀ (a a' : Module.End L Mt) (u v : Mt), (∀ Y Z, pp J (a' Y) Z = pp J Y (a Z)) →
      rk J u v * a' = rk J u (a v) :=
    fun a a' u v hh => LinearMap.ext fun Y => by
      simp only [mul_apply_eq_comp, rk_apply, hh]
  have hsk_left : ∀ a : Module.End L Mt, (∀ Y, a (sqX Y) = sqX (a Y)) → ∀ (u v : Mt), a * sk J u v = sk J (a u) v :=
    fun a ha u v => LinearMap.ext fun Y => by simp [sk_apply, ha]
  have hsk_right : ∀ (a a' : Module.End L Mt) (u v : Mt), (∀ Y, a (sqX Y) = sqX (a Y)) →
      (∀ Y Z, pp J (a' Y) Z = pp J Y (a Z)) → sk J u v * a' = sk J u (a v) :=
    fun a a' u v ha hh => LinearMap.ext fun Y => by
      simp only [mul_apply_eq_comp, sk_apply, hh, ha]
  have he_mem : vecMulVec H.e H.e ∈ gam0 J X := ⟨vmv_mem_sym _, H.q_e⟩
  -- the seed `r_{e eᵀ, e eᵀ}`
  have hd1 : bf J H.e (H.e₁ + H.f₁) = 0 := by simp [bf_add_right]
  have seedR : rk J (vecMulVec H.e H.e) (vecMulVec H.e H.e) ∈ E := by
    have := (hL H.e (H.e₁ + H.f₁) H.q_e hd1).2.2
    rwa [Lop4_eq, qf_e₁f₁ H, one_pow, one_smul] at this
  -- `r_{p, e eᵀ}` for `p ∈ Γ ∩ X^⊥`
  have hR1 : ∀ p ∈ gam0 J X, rk J p (vecMulVec H.e H.e) ∈ E := by
    let N := preSub E (fun p => rk J p (vecMulVec H.e H.e)) (rk_zero_left _) (fun _ _ => rk_add_left _ _ _)
      (fun _ _ => rk_smul_left _ _ _)
    have hN : ∀ a ∈ E, ∀ Y ∈ N, a Y ∈ N := fun a ha Y hY => by
      change rk J (a Y) _ ∈ E; rw [← hrk_left]; exact hmul _ _ ha hY
    exact fun p hp => genR H N (hleft N hN) seedR p hp.1 hp.2
  have hR : rSpan J X ≤ E := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    let N := preSub E (fun q => rk J p q) (rk_zero_right _) (fun _ _ => rk_add_right _ _ _)
      (fun _ _ => rk_smul_right _ _ _)
    have hN : ∀ a ∈ E, ∀ Y ∈ N, a Y ∈ N := fun a ha Y hY => by
      obtain ⟨a', ha', hh⟩ := hadj' a ha
      change rk J p (a Y) ∈ E; rw [← hrk_right a a' p Y hh]; exact hmul _ _ hY ha'
    exact genR H N (hleft N hN) (hR1 p hp) q hq.1 hq.2
  -- the seed `s_{e e₁ᵀ, e e₁ᵀ}`
  have he₁_mem : vecMulVec H.e₁ H.e₁ ∈ gam0 J X := ⟨vmv_mem_sym _, H.q_e₁⟩
  have hrmem : ∀ p ∈ gam0 J X, ∀ q ∈ gam0 J X, rk J p q ∈ E :=
    fun p hp q hq => hR (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩)
  have seedS : sk J (vecMulVec H.e H.e₁) (vecMulVec H.e H.e₁) ∈ E := by
    have := (hL H.e H.e₁ H.q_e H.b_ee₁).2.1
    rw [Lop2_eq _ _ H.q_e₁] at this
    have e2 := E.sub_mem this (E.add_mem (hrmem _ he_mem _ he₁_mem) (hrmem _ he₁_mem _ he_mem))
    rwa [add_sub_cancel_left] at e2
  have hs_om : vecMulVec H.e H.e₁ ∈ omPerp J := by
    rw [mem_omPerp, pp_vmv_omega h]; exact H.b_ee₁
  have hS1 : ∀ p ∈ omPerp J, sk J p (vecMulVec H.e H.e₁) ∈ E := by
    let N := preSub E (fun p => sk J p (vecMulVec H.e H.e₁)) (by simp [sk, rk_zero_left])
      (fun _ _ => sk_add_left _ _ _) (fun _ _ => sk_smul_left _ _ _)
    have hN : ∀ a ∈ E, ∀ Y ∈ N, a Y ∈ N := fun a ha Y hY => by
      change sk J (a Y) _ ∈ E; rw [← hsk_left a (hx a ha)]; exact hmul _ _ ha hY
    refine fun p hp => genS H N (hleft N hN) (fun Y hY hXY => ?_) seedS p hp
    change sk J Y _ ∈ E
    rw [sk, hY, rk_zero_left, add_zero]
    exact hrmem _ ⟨hY, hXY⟩ _ (sqX_omPerp_mem h hs_om)
  refine ⟨hR, Submodule.span_le.2 ?_⟩
  rintro _ ⟨p, hp, q, hq, rfl⟩
  let N := preSub E (fun q => sk J p q) (by simp [sk, rk_zero_right])
    (fun _ _ => sk_add_right _ _ _) (fun _ _ => sk_smul_right _ _ _)
  have hN : ∀ a ∈ E, ∀ Y ∈ N, a Y ∈ N := fun a ha Y hY => by
    obtain ⟨a', ha', hh⟩ := hadj' a ha
    change sk J p (a Y) ∈ E; rw [← hsk_right a a' p Y (hx a ha) hh]; exact hmul _ _ hY ha'
  refine genS H N (hleft N hN) (fun Y hY hXY => ?_) (hS1 p hp) q hq
  change sk J p Y ∈ E
  rw [sk, hY, rk_zero_right, zero_add]
  exact hrmem _ (sqX_omPerp_mem h hp) _ ⟨hY, hXY⟩

end GroupIso.W5OrthImg
