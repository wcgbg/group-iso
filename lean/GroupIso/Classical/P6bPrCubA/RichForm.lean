import GroupIso.Classical.P6bPrCubA.RichLin

/-!
# Helpers for `binary_distinct_factors`: orthogonal and unitary factors are `Rich`

Namespace `GroupIso.Classical.P6bPrCubA`. Elementary.

* `Ω(Q)` (`rich_orthogonal`, natural dimension at least `6`): products `r_v r_w` of two
  orthogonal reflections `r_v : x ↦ x + b_Q(v, x)/Q(v) · v` with `Q(v) = Q(w) = b_Q(v, w) ≠ 0`.
  Such a product has order three, and a product `ab` of two involutions with `(ab)³ = 1` is
  `⁅a, b⁆²`, so it lies in `Ω(Q) = ⁅O(Q), O(Q)⁆` (`mul_mem_commutator_of_invol`). In a symplectic
  basis of the polar form (`exists_hyp_family`) every nonzero functional is nonzero on the first
  vector `v` of such a pair (`orth_key`).
* `SU(σ, H)` (`rich_unitary`, a nonzero isotropic vector): products of two unitary transvections
  `x ↦ x + h(v, x) v` along a hyperbolic pair `h(v, v) = h(w, w) = 0`, `h(v, w) = 1`; they lie in
  `SU`. From one isotropic vector, every nonzero functional is nonzero on some isotropic vector
  (`unit_key`), using that the trace `l ↦ l + σ l` maps onto the fixed field of `σ`.
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped commutatorElement

/-! ## Products of two involutions -/

/-- A product `ab` of two involutions of `H` with `(ab)³ = 1` equals `⁅a, b⁆²`, so it lies in
`⁅H, H⁆`. -/
theorem mul_mem_commutator_of_invol {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) (ha2 : a * a = 1) (hb2 : b * b = 1) (h3 : (a * b) ^ 3 = 1) :
    a * b ∈ ⁅H, H⁆ := by
  have hc := Subgroup.commutator_mem_commutator ha hb
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have e : a * b = ⁅a, b⁆ * ⁅a, b⁆ := by
    rw [commutatorElement_def, ha', hb']
    calc a * b = (a * b) ^ 3 * (a * b) := by rw [h3, one_mul]
      _ = a * b * a * b * (a * b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [e]
  exact Subgroup.mul_mem _ hc hc

theorem tvGL_mul_self {K : Type} [Field K] [CharP K 2] {n : ℕ} {v p : Fin n → K}
    (h : p ⬝ᵥ v = 0) : tvGL v p h * tvGL v p h = 1 :=
  Units.ext (tv_mul_self h)

theorem sum_single_eq {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    ∑ i, x i • (Pi.single i (1 : K) : Fin n → K) = x := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- A linear functional vanishing on a spanning family is zero. -/
theorem exists_ne_zero_of_span {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : ι → V} (hspan : Submodule.span K (Set.range v) = ⊤) {φ : V →ₗ[K] K} (hφ : φ ≠ 0) :
    ∃ p, φ (v p) ≠ 0 := by
  by_contra h
  push Not at h
  apply hφ
  have : ∀ x ∈ Submodule.span K (Set.range v), φ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact h p
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  exact LinearMap.ext fun x => this x (hspan ▸ Submodule.mem_top)

/-- The functional `x ↦ x ⬝ᵥ u`. -/
def dotL {K : Type} [Field K] {n : ℕ} (u : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun x := x ⬝ᵥ u
  map_add' x y := add_dotProduct x y u
  map_smul' a x := smul_dotProduct a x u

theorem dotL_ne_zero {K : Type} [Field K] {n : ℕ} {u : Fin n → K} (hu : u ≠ 0) : dotL u ≠ 0 := by
  intro h
  apply hu
  funext k
  have := LinearMap.congr_fun h (Pi.single k 1)
  simpa [dotL, single_one_dotProduct] using this

/-! ## Orthogonal factors -/

section Orthogonal

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- The vector of the functional `x ↦ b_Q(v, x) / c`. -/
noncomputable def polVec (Q : QuadraticForm K (Fin n → K)) (v : Fin n → K) (c : K) :
    Fin n → K :=
  fun i => QuadraticMap.polar Q v (Pi.single i 1) / c

omit [CharP K 2] in
theorem polVec_dot (Q : QuadraticForm K (Fin n → K)) (v : Fin n → K) (c : K) (x : Fin n → K) :
    polVec Q v c ⬝ᵥ x = QuadraticMap.polar Q v x / c := by
  conv_rhs => rw [← sum_single_eq x]
  rw [← QuadraticMap.polarBilin_apply_apply, map_sum]
  simp only [map_smul, QuadraticMap.polarBilin_apply_apply, smul_eq_mul, dotProduct, polVec,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem polar_self_two (Q : QuadraticForm K (Fin n → K)) (x : Fin n → K) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, two_nsmul, CharTwo.add_self_eq_zero]

/-- The orthogonal reflection `x ↦ x + b_Q(v, x)/Q(v) · v` lies in `O(Q)`. -/
theorem refl_mem_oG (Q : QuadraticForm K (Fin n → K)) {v : Fin n → K} {c : K} (hc : Q v = c)
    (hc0 : c ≠ 0) (h : polVec Q v c ⬝ᵥ v = 0) : tvGL v (polVec Q v c) h ∈ oG Q := by
  intro x
  show Q (tv v (polVec Q v c) *ᵥ x) = Q x
  rw [tv_mulVec, polVec_dot, QuadraticMap.map_add Q, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q x v, hc]
  set P := QuadraticMap.polar Q v x
  simp only [smul_eq_mul]
  have e : P / c * (P / c) * c = P / c * P := by field_simp
  rw [e, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The relations of the reflection pair `(v, w)` with `Q(v) = Q(w) = b_Q(v, w) = c ≠ 0`. -/
theorem tq_orth (Q : QuadraticForm K (Fin n → K)) {v w : Fin n → K} {c : K} (hc0 : c ≠ 0)
    (hvw : QuadraticMap.polar Q v w = c) :
    TQ v w (polVec Q v c) (polVec Q w c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [polVec_dot, polar_self_two, zero_div]
  · rw [polVec_dot, polar_self_two, zero_div]
  · rw [polVec_dot, hvw, div_self hc0]
  · rw [polVec_dot, QuadraticMap.polar_comm, hvw, div_self hc0]

theorem tpairGL_mem_omegaG (Q : QuadraticForm K (Fin n → K)) {v w : Fin n → K} {c : K}
    (hv : Q v = c) (hw : Q w = c) (hc0 : c ≠ 0) (hTQ : TQ v w (polVec Q v c) (polVec Q w c)) :
    tpairGL hTQ ∈ omegaG Q :=
  mul_mem_commutator_of_invol (refl_mem_oG Q hv hc0 hTQ.1) (refl_mem_oG Q hw hc0 hTQ.2.1)
    (tvGL_mul_self hTQ.1) (tvGL_mul_self hTQ.2.1) (tpairGL_pow_three hTQ)

/-- Values of `Q` on a hyperbolic plane `b_Q(e, f) = 1`, with a partner. -/
theorem plane_value_partner [Fintype K] (Q : QuadraticForm K (Fin n → K)) {e f : Fin n → K}
    (hef : QuadraticMap.polar Q e f = 1) {d : K} (hd : d ≠ 0) :
    ∃ a b c c' : K, Q (a • e + b • f) = d ∧
      QuadraticMap.polar Q (a • e + b • f) (c • e + c' • f) = 1 := by
  have hee := polar_self_two Q e
  have hfe : QuadraticMap.polar Q f e = 1 := by rw [QuadraticMap.polar_comm, hef]
  by_cases he : Q e = 0
  · refine ⟨d - Q f, 1, 1, 0, ?_, ?_⟩
    · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hef, he]
      simp only [smul_eq_mul]; ring
    · simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hee, hef, hfe,
        polar_self_two, smul_eq_mul]
      ring
  · obtain ⟨a, ha⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) (d / Q e)
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero, div_eq_zero_iff] at ha
      exact ha.elim hd he
    refine ⟨a, 0, 0, a⁻¹, ?_, ?_⟩
    · rw [zero_smul, add_zero, QuadraticMap.map_smul, ← ha, smul_eq_mul, div_mul_cancel₀ _ he]
    · simp only [zero_smul, add_zero, zero_add, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, hef, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ ha0

theorem plane_value [Fintype K] (Q : QuadraticForm K (Fin n → K)) {e f : Fin n → K}
    (hef : QuadraticMap.polar Q e f = 1) (d : K) : ∃ a b : K, Q (a • e + b • f) = d := by
  by_cases hd : d = 0
  · exact ⟨0, 0, by simp [hd]⟩
  · obtain ⟨a, b, -, -, h, -⟩ := plane_value_partner Q hef hd
    exact ⟨a, b, h⟩

omit [CharP K 2] in
/-- The partner of an anisotropic vector: `w = y + z` with `b_Q(v, y) = Q(v)`, `z ⊥ v, y` and
`Q(z) = Q(v) - Q(y)`. -/
theorem adm_of (Q : QuadraticForm K (Fin n → K)) {v y z : Fin n → K}
    (hvy : QuadraticMap.polar Q v y = Q v) (hvz : QuadraticMap.polar Q v z = 0)
    (hyz : QuadraticMap.polar Q y z = 0) (hz : Q z = Q v - Q y) :
    Q (y + z) = Q v ∧ QuadraticMap.polar Q v (y + z) = Q v := by
  refine ⟨?_, ?_⟩
  · rw [QuadraticMap.map_add Q, hz, hyz]; ring
  · rw [QuadraticMap.polar_add_right, hvy, hvz, add_zero]

theorem hypSn_two {m : ℕ} (p : Fin m × Bool) : (hypSn p : K) = 1 := by
  unfold hypSn; split <;> simp [CharTwo.neg_eq]

/-- **Key lemma for `Ω(Q)`**: every nonzero functional is nonzero on the first vector of a pair
`Q(v) = Q(w) = b_Q(v, w) ≠ 0`. -/
theorem orth_key [Fintype K] (Q : QuadraticForm K (Fin n → K))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (hn : 6 ≤ n) {φ : (Fin n → K) →ₗ[K] K}
    (hφ : φ ≠ 0) :
    ∃ v w : Fin n → K, Q v ≠ 0 ∧ Q w = Q v ∧ QuadraticMap.polar Q v w = Q v ∧ φ v ≠ 0 := by
  set B := QuadraticMap.polarBilin Q with hB
  have halt : ∀ x, B x x = 0 := fun x => polar_self_two Q x
  obtain ⟨m, v, hspan, hgram⟩ :=
    exists_hyp_family B halt ⊤ (fun w _ hw => hQ.1 w fun u => hw u trivial)
  have hm : 3 ≤ m := by
    have h1 := finrank_range_le_card (R := K) v
    rw [Set.finrank, hspan, finrank_top, Module.finrank_fin_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool] at h1
    omega
  have hpol : ∀ p q, QuadraticMap.polar Q (v p) (v q) = hypGram p q := fun p q => hgram p q
  have hne : ∀ p q : Fin m × Bool, p.1 ≠ q.1 → QuadraticMap.polar Q (v p) (v q) = 0 :=
    fun p q h => by rw [hpol]; simp [hypGram, h]
  have hpt : ∀ p, QuadraticMap.polar Q (v p) (v (hypPt p)) = 1 := fun p => by
    rw [hpol]; simpa [hypGram, hypPt, hypSn] using hypSn_two (K := K) p
  -- vectors of plane `j`
  let pv : Fin m → K → K → Fin n → K := fun j a b => a • v (j, false) + b • v (j, true)
  have hpv : ∀ (q : Fin m × Bool) (j : Fin m) (a b : K), q.1 ≠ j →
      QuadraticMap.polar Q (v q) (pv j a b) = 0 := by
    intro q j a b h
    simp only [pv, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      hne q (j, false) h, hne q (j, true) h, smul_zero, add_zero]
  have hpvpv : ∀ (j l : Fin m) (a b c d : K), j ≠ l →
      QuadraticMap.polar Q (pv j a b) (pv l c d) = 0 := by
    intro j l a b c d h
    simp only [pv, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left]
    rw [hpv (j, false) l c d h, hpv (j, true) l c d h, smul_zero, smul_zero, add_zero]
  have hplane : ∀ j : Fin m, QuadraticMap.polar Q (v (j, false)) (v (j, true)) = 1 :=
    fun j => hpt (j, false)
  obtain ⟨p, hp⟩ := exists_ne_zero_of_span hspan hφ
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ p.1 := by
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm p.1 p.1
    exact ⟨j, hj⟩
  obtain ⟨l, hli, hlj⟩ := hyp_third_plane hm p.1 j
  set x₀ := v p
  set y₀ := v (hypPt p)
  have hxy : QuadraticMap.polar Q x₀ y₀ = 1 := hpt p
  have hy₀ : ∀ k a b, k ≠ p.1 → QuadraticMap.polar Q y₀ (pv k a b) = 0 :=
    fun k a b h => hpv (hypPt p) k a b (Ne.symm h)
  by_cases hx₀ : Q x₀ = 0
  · obtain ⟨a, b, c, c', hz, hzy⟩ := plane_value_partner Q (hplane j) (one_ne_zero (α := K))
    by_cases hφz : φ (x₀ + pv j a b) = 0
    · -- `v = z`
      have hφz' : φ (pv j a b) ≠ 0 := by
        intro h0; rw [map_add, h0, add_zero] at hφz; exact hp hφz
      obtain ⟨a', b', hz'⟩ := plane_value Q (hplane l) (1 - Q (pv j c c'))
      have hzz : QuadraticMap.polar Q (pv j a b) (pv j c c') = Q (pv j a b) := by
        rw [hz]; exact hzy
      obtain ⟨hw1, hw2⟩ := adm_of Q hzz (hpvpv j l a b a' b' (Ne.symm hlj))
        (hpvpv j l c c' a' b' (Ne.symm hlj)) (by rw [hz]; exact hz')
      exact ⟨_, _, by rw [hz]; exact one_ne_zero, hw1, hw2, hφz'⟩
    · -- `v = x₀ + z`
      have hQv : Q (x₀ + pv j a b) = 1 := by
        rw [QuadraticMap.map_add Q, hx₀, hz, hpv p j a b (Ne.symm hj)]; ring
      obtain ⟨a', b', hz'⟩ := plane_value Q (hplane l) (1 - Q y₀)
      have hvy : QuadraticMap.polar Q (x₀ + pv j a b) y₀ = Q (x₀ + pv j a b) := by
        rw [hQv, QuadraticMap.polar_add_left, hxy, QuadraticMap.polar_comm,
          hy₀ j a b hj, add_zero]
      have hvz : QuadraticMap.polar Q (x₀ + pv j a b) (pv l a' b') = 0 := by
        rw [QuadraticMap.polar_add_left, hpv p l a' b' (Ne.symm hli),
          hpvpv j l a b a' b' (Ne.symm hlj), add_zero]
      obtain ⟨hw1, hw2⟩ := adm_of Q hvy hvz (hy₀ l a' b' hli) (by rw [hQv]; exact hz')
      exact ⟨_, _, by rw [hQv]; exact one_ne_zero, hw1, hw2, hφz⟩
  · -- `v = x₀`
    obtain ⟨a', b', hz'⟩ := plane_value Q (hplane j) (Q x₀ - Q (Q x₀ • y₀))
    have hvy : QuadraticMap.polar Q x₀ (Q x₀ • y₀) = Q x₀ := by
      rw [QuadraticMap.polar_smul_right, hxy, smul_eq_mul, mul_one]
    have hyz : QuadraticMap.polar Q (Q x₀ • y₀) (pv j a' b') = 0 := by
      rw [QuadraticMap.polar_smul_left, hy₀ j a' b' hj, smul_zero]
    obtain ⟨hw1, hw2⟩ := adm_of Q hvy (hpv p j a' b' (Ne.symm hj)) hyz hz'
    exact ⟨_, _, hx₀, hw1, hw2, hp⟩

/-- **`Ω(Q)` is `Rich`** (natural dimension at least `6`): reflection pairs. -/
theorem rich_orthogonal [Fintype K] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q : ClForm K n).Valid) (hn : 6 ≤ n) :
    Rich (ClForm.orthogonal Q : ClForm K n) := by
  have hQ : (QuadraticMap.polarBilin Q).Nondegenerate := hV
  have elt : ∀ v w : Fin n → K, Q v ≠ 0 → Q w = Q v → QuadraticMap.polar Q v w = Q v →
      ∃ hTQ : TQ v w (polVec Q v (Q v)) (polVec Q w (Q v)),
        tpairGL hTQ ∈ (ClForm.orthogonal Q : ClForm K n).derived :=
    fun v w hv hw hvw => ⟨tq_orth Q hv hvw, tpairGL_mem_omegaG Q rfl hw hv _⟩
  intro u hu
  constructor
  · have hφ : QuadraticMap.polarBilin Q u ≠ 0 := by
      intro h
      exact hu (hQ.1 u fun y => by rw [h, LinearMap.zero_apply])
    obtain ⟨v, w, hv, hw, hvw, hφv⟩ := orth_key Q hQ hn hφ
    obtain ⟨hTQ, hmem⟩ := elt v w hv hw hvw
    refine ⟨_, hmem, tpairGL_pow_three hTQ, tpairGL_moves hTQ (Or.inl ?_)⟩
    rw [polVec_dot, QuadraticMap.polar_comm]
    exact div_ne_zero hφv hv
  · obtain ⟨v, w, hv, hw, hvw, hφv⟩ := orth_key Q hQ hn (dotL_ne_zero hu)
    obtain ⟨hTQ, hmem⟩ := elt v w hv hw hvw
    exact ⟨_, hmem, tpairGL_pow_three hTQ, tpairGL_moves_transpose hTQ (Or.inr hφv)⟩

end Orthogonal

/-! ## Unitary factors -/

section Unitary

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- The Hermitian form `h(x, y) = σ(x) ⬝ H y`. -/
def hf (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : K :=
  (fun i => σ (x i)) ⬝ᵥ H *ᵥ y

omit [CharP K 2] in
theorem hf_add_left (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x x' y : Fin n → K) :
    hf σ H (x + x') y = hf σ H x y + hf σ H x' y := by
  simp only [hf, Pi.add_apply, map_add]
  exact add_dotProduct _ _ _

omit [CharP K 2] in
theorem hf_add_right (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x y y' : Fin n → K) :
    hf σ H x (y + y') = hf σ H x y + hf σ H x y' := by
  simp only [hf, Matrix.mulVec_add, dotProduct_add]

omit [CharP K 2] in
theorem hf_smul_left (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (a : K) (x y : Fin n → K) :
    hf σ H (a • x) y = σ a * hf σ H x y := by
  have : (fun i => σ ((a • x) i)) = σ a • fun i => σ (x i) := by
    funext i; simp
  rw [hf, this, smul_dotProduct, smul_eq_mul, hf]

omit [CharP K 2] in
theorem hf_smul_right (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (a : K) (x y : Fin n → K) :
    hf σ H x (a • y) = a * hf σ H x y := by
  simp only [hf, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

omit [CharP K 2] in
theorem hf_zero_left (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    hf σ H 0 y = 0 := by
  simp [hf]

omit [CharP K 2] in
theorem hf_swap (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hσ : ∀ x, σ (σ x) = x)
    (hH : (H.map σ)ᵀ = H) (x y : Fin n → K) : hf σ H y x = σ (hf σ H x y) := by
  have hHij : ∀ i j, H j i = σ (H i j) := fun i j => by
    have := congrFun (congrFun hH j) i
    simpa [Matrix.transpose_apply, Matrix.map_apply] using this.symm
  simp only [hf, dotProduct, Matrix.mulVec, map_sum, map_mul, hσ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hHij]
  ring

omit [CharP K 2] in
theorem hf_dot (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (v x : Fin n → K) :
    ((fun i => σ (v i)) ᵥ* H) ⬝ᵥ x = hf σ H v x := by
  rw [hf, Matrix.dotProduct_mulVec]

/-- The trace `l ↦ l + σ l` maps onto the fixed field of `σ` (characteristic 2). -/
theorem exists_trace_eq (σ : K ≃+* K) (hσ1 : σ ≠ RingEquiv.refl K) (hσ : ∀ x, σ (σ x) = x)
    {μ : K} (hμ : σ μ = μ) : ∃ l, l + σ l = μ := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ + σ l₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hσ1
    ext x
    rw [RingEquiv.refl_apply]
    linear_combination h x - x * h2
  set s := l₀ + σ l₀
  have hs : σ s = s := by
    simp only [s, map_add, hσ]; ring
  refine ⟨μ * s⁻¹ * l₀, ?_⟩
  rw [map_mul, map_mul, map_inv₀, hs, hμ]
  field_simp
  ring

omit [CharP K 2] in
theorem hf_exists_one (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hH : IsUnit H.det)
    {x : Fin n → K} (hx : x ≠ 0) : ∃ y, hf σ H x y = 1 := by
  have hσx : (fun i => σ (x i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrFun h i
    simpa using this
  have hinj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det H).2 hH)
  have hne : (fun i => σ (x i)) ᵥ* H ≠ 0 := fun h =>
    hσx (hinj (show (fun i => σ (x i)) ᵥ* H = 0 ᵥ* H by rw [h, Matrix.zero_vecMul]))
  obtain ⟨y, hy⟩ := exists_dot_eq_one hne
  exact ⟨y, by rw [← hf_dot, hy]⟩

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- An isotropic `v ≠ 0` has an isotropic partner `w`, `h(v, w) = 1`. -/
theorem iso_partner (hV : (ClForm.unitary σ H : ClForm K n).Valid) {v : Fin n → K} (hv0 : v ≠ 0)
    (hv : hf σ H v v = 0) : ∃ w, hf σ H w w = 0 ∧ hf σ H v w = 1 := by
  obtain ⟨hσ1, hσ, hH, hHu⟩ := hV
  obtain ⟨y, hy⟩ := hf_exists_one σ H hHu hv0
  obtain ⟨l, hl⟩ := exists_trace_eq σ hσ1 hσ
    (show σ (hf σ H y y) = hf σ H y y from (hf_swap σ H hσ hH y y).symm)
  refine ⟨y + l • v, ?_, ?_⟩
  · have hyv : hf σ H y v = 1 := by rw [hf_swap σ H hσ hH, hy, map_one]
    rw [hf_add_left, hf_add_right, hf_add_right, hf_smul_left, hf_smul_left, hf_smul_right,
      hf_smul_right, hv, hyv, hy, ← hl]
    linear_combination (l + σ l) * (CharTwo.two_eq_zero : (2 : K) = 0)
  · rw [hf_add_right, hf_smul_right, hv, hy, mul_zero, add_zero]

/-- Adding a multiple of an isotropic `f` with `h(f, x) ≠ 0` makes `x` isotropic. -/
theorem iso_modify (hV : (ClForm.unitary σ H : ClForm K n).Valid) {f x : Fin n → K}
    (hf0 : hf σ H f f = 0) (hfx : hf σ H f x ≠ 0) :
    ∃ μ : K, hf σ H (x + μ • f) (x + μ • f) = 0 := by
  obtain ⟨hσ1, hσ, hH, -⟩ := hV
  have hxf : hf σ H x f = σ (hf σ H f x) := hf_swap σ H hσ hH f x
  have hxf0 : hf σ H x f ≠ 0 := by rw [hxf]; exact (map_ne_zero σ).2 hfx
  obtain ⟨l, hl⟩ := exists_trace_eq σ hσ1 hσ
    (show σ (hf σ H x x) = hf σ H x x from (hf_swap σ H hσ hH x x).symm)
  refine ⟨l / hf σ H x f, ?_⟩
  have hfx' : hf σ H f x = σ (hf σ H x f) := hf_swap σ H hσ hH x f
  rw [hf_add_left, hf_add_right, hf_add_right, hf_smul_left, hf_smul_left, hf_smul_right,
    hf_smul_right, hf0, hfx', ← hl, map_div₀, div_mul_cancel₀ _ hxf0,
    div_mul_cancel₀ _ ((map_ne_zero σ).2 hxf0), mul_zero, mul_zero, add_zero]
  linear_combination (l + σ l) * (CharTwo.two_eq_zero : (2 : K) = 0)

/-- **Key lemma for `SU`**: from one nonzero isotropic vector, every nonzero functional is
nonzero on the first vector of a hyperbolic pair. -/
theorem unit_key (hV : (ClForm.unitary σ H : ClForm K n).Valid) {e : Fin n → K} (he0 : e ≠ 0)
    (he : hf σ H e e = 0) {φ : (Fin n → K) →ₗ[K] K} (hφ : φ ≠ 0) :
    ∃ v w, hf σ H v v = 0 ∧ hf σ H w w = 0 ∧ hf σ H v w = 1 ∧ φ v ≠ 0 := by
  obtain ⟨f, hff, hef⟩ := iso_partner hV he0 he
  have hfe : hf σ H f e = 1 := by rw [hf_swap σ H hV.2.1 hV.2.2.1, hef, map_one]
  -- an isotropic vector on which `φ` is nonzero
  have step : ∀ x, φ x ≠ 0 → hf σ H f x ≠ 0 → ∃ v, hf σ H v v = 0 ∧ φ v ≠ 0 := by
    intro x hx hfx
    obtain ⟨μ, hμ⟩ := iso_modify hV hff hfx
    by_cases h : φ (x + μ • f) = 0
    · refine ⟨f, hff, fun h0 => hx ?_⟩
      rw [map_add, map_smul, h0, smul_zero, add_zero] at h
      exact h
    · exact ⟨_, hμ, h⟩
  have hiso : ∃ v, hf σ H v v = 0 ∧ φ v ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    by_cases hfx : hf σ H f x = 0
    · by_cases hφe : φ e = 0
      · refine step (x + e) (by rw [map_add, hφe, add_zero]; exact hx) ?_
        rw [hf_add_right, hfx, hfe, zero_add]; exact one_ne_zero
      · exact ⟨e, he, hφe⟩
    · exact step x hx hfx
  obtain ⟨v, hv, hφv⟩ := hiso
  have hv0 : v ≠ 0 := by rintro rfl; exact hφv (map_zero φ)
  obtain ⟨w, hw, hvw⟩ := iso_partner hV hv0 hv
  exact ⟨v, w, hv, hw, hvw, hφv⟩

/-- A unitary transvection `x ↦ x + h(v, x) v` (`v` isotropic) lies in `SU(σ, H)`. -/
theorem tvGL_mem_suG (hV : (ClForm.unitary σ H : ClForm K n).Valid) {v : Fin n → K}
    (h : ((fun i => σ (v i)) ᵥ* H) ⬝ᵥ v = 0) :
    tvGL v ((fun i => σ (v i)) ᵥ* H) h ∈ suG σ H := by
  obtain ⟨-, hσ, hH, -⟩ := hV
  have hvv : hf σ H v v = 0 := by rw [← hf_dot]; exact h
  refine Subgroup.mem_inf.2 ⟨mem_formStab_of _ H _ fun a b => ?_, ?_⟩
  · show hf σ H (tv v ((fun i => σ (v i)) ᵥ* H) *ᵥ a) (tv v ((fun i => σ (v i)) ᵥ* H) *ᵥ b) =
      hf σ H a b
    rw [tv_mulVec, tv_mulVec, hf_dot, hf_dot, hf_add_left, hf_add_right, hf_add_right,
      hf_smul_left, hf_smul_left, hf_smul_right, hf_smul_right, hvv,
      hf_swap σ H hσ hH v a]
    linear_combination (σ (hf σ H v a) * hf σ H v b) * (CharTwo.two_eq_zero : (2 : K) = 0)
  · show tvGL v _ h ∈ (Matrix.GeneralLinearGroup.det).ker
    rw [MonoidHom.mem_ker]
    exact Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact det_tv h)

/-- **`SU(σ, H)` is `Rich`** when it has a nonzero isotropic vector: transvection pairs along
hyperbolic pairs. -/
theorem rich_unitary (hV : (ClForm.unitary σ H : ClForm K n).Valid) {e : Fin n → K} (he0 : e ≠ 0)
    (he : hf σ H e e = 0) : Rich (ClForm.unitary σ H : ClForm K n) := by
  have hσ := hV.2.1
  have hH := hV.2.2.1
  have elt : ∀ v w : Fin n → K, hf σ H v v = 0 → hf σ H w w = 0 → hf σ H v w = 1 →
      ∃ hTQ : TQ v w ((fun i => σ (v i)) ᵥ* H) ((fun i => σ (w i)) ᵥ* H),
        tpairGL hTQ ∈ (ClForm.unitary σ H : ClForm K n).derived := by
    intro v w hv hw hvw
    have hTQ : TQ v w ((fun i => σ (v i)) ᵥ* H) ((fun i => σ (w i)) ᵥ* H) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_dot]; exact hv
      · rw [hf_dot]; exact hw
      · rw [hf_dot]; exact hvw
      · rw [hf_dot, hf_swap σ H hσ hH, hvw, map_one]
    exact ⟨hTQ, (suG σ H).mul_mem (tvGL_mem_suG hV hTQ.1) (tvGL_mem_suG hV hTQ.2.1)⟩
  intro u hu
  constructor
  · have hφ : (⟨⟨hf σ H u, hf_add_right σ H u⟩, fun a x => hf_smul_right σ H a u x⟩ :
        (Fin n → K) →ₗ[K] K) ≠ 0 := by
      intro h
      obtain ⟨y, hy⟩ := hf_exists_one σ H hV.2.2.2 hu
      have := LinearMap.congr_fun h y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at this
      rw [this] at hy
      exact zero_ne_one hy
    obtain ⟨v, w, hv, hw, hvw, hφv⟩ := unit_key hV he0 he hφ
    obtain ⟨hTQ, hmem⟩ := elt v w hv hw hvw
    refine ⟨_, hmem, tpairGL_pow_three hTQ, tpairGL_moves hTQ (Or.inl ?_)⟩
    rw [hf_dot, hf_swap σ H hσ hH]
    exact (map_ne_zero σ).2 hφv
  · obtain ⟨v, w, hv, hw, hvw, hφv⟩ := unit_key hV he0 he (dotL_ne_zero hu)
    obtain ⟨hTQ, hmem⟩ := elt v w hv hw hvw
    exact ⟨_, hmem, tpairGL_pow_three hTQ, tpairGL_moves_transpose hTQ (Or.inr hφv)⟩

end Unitary

end GroupIso.Classical.P6bPrCubA
