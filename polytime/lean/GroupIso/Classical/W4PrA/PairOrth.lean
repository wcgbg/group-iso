import GroupIso.Classical.W4PrA.PairSp

/-!
# Two positions in one factor: even orthogonal factors

Helpers for `GroupIso.Classical.binary_two_factors_tri` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`, characteristic 2: `pair_inv_orth`, the two-position statement `PairInvStmt` for
an orthogonal factor. As in `orth_triple`, an orthogonal independent pair is moved into two frame
blocks by Witt extension (`hWitt`), the reflection pairs of the blocks are conjugated back, and
the form of `v` vanishes on the pair (`orth_pair`); then `pair_inv_core` applies with the polar
Gram matrix.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section OrthPair

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] [CharP K 2] in
/-- Conjugates of admissible elements by an isometry. -/
theorem conj_adm {n : ℕ} (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K} (hg : g ∈ oG Q)
    {h h' : GL (Fin n) K} (hm : h ∈ omegaG Q) (hm' : h' ∈ omegaG Q) (h3 : h ^ 3 = 1)
    (hX : ((h : Matrix (Fin n) (Fin n) K) - 1) * ((h' : Matrix (Fin n) (Fin n) K) - 1) = 0)
    {x : Fin n → K}
    (hx : (h : Matrix (Fin n) (Fin n) K) *ᵥ x +
      (h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ x) = x) :
    g⁻¹ * h * g⁻¹⁻¹ ∈ omegaG Q ∧ (g⁻¹ * h * g⁻¹⁻¹) ^ 3 = 1 ∧
      (((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1) *
        (((g⁻¹ * h' * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1) = 0 ∧
      ((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) +
        ((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          (((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
            (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x)) =
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x := by
  have _ := hm'
  set G := (g : Matrix (Fin n) (Fin n) K)
  set G' := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGG' : G * G' = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hG'G : G' * G = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcoe : ∀ k : GL (Fin n) K, ((g⁻¹ * k * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      G' * (k : Matrix (Fin n) (Fin n) K) * G := fun k => by
    simp only [inv_inv, Units.val_mul, G, G']
  refine ⟨P6Orth.conj_mem_omegaG Q ((oG Q).inv_mem hg) hm, ?_, ?_, ?_⟩
  · rw [conj_pow, h3, mul_one, mul_inv_cancel]
  · rw [hcoe, hcoe]
    have e : ∀ H : Matrix (Fin n) (Fin n) K, G' * H * G - 1 = G' * (H - 1) * G :=
      fun H => by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hG'G]
    rw [e, e]
    calc G' * ((h : Matrix (Fin n) (Fin n) K) - 1) * G *
          (G' * ((h' : Matrix (Fin n) (Fin n) K) - 1) * G)
        = G' * (((h : Matrix (Fin n) (Fin n) K) - 1) * (G * G') *
          ((h' : Matrix (Fin n) (Fin n) K) - 1)) * G := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGG', Matrix.mul_one, hX, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hcoe]
    simp only [Matrix.mulVec_mulVec]
    rw [show G' * (h : Matrix (Fin n) (Fin n) K) * G * G' = G' * (h : Matrix (Fin n) (Fin n) K) by
          rw [Matrix.mul_assoc _ G, hGG', Matrix.mul_one],
      show G' * (h : Matrix (Fin n) (Fin n) K) * G * (G' * (h : Matrix (Fin n) (Fin n) K)) =
        G' * ((h : Matrix (Fin n) (Fin n) K) * (h : Matrix (Fin n) (Fin n) K)) by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G, hGG', Matrix.one_mul]]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      ← Matrix.mulVec_mulVec, hx]

/-- The form vanishes on the images under `g⁻¹` of two parts in blocks `0` and `1`. -/
theorem orth_pair_parts (i : Fin t) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q) (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool)
    (v : (Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)) (hk : PairKilled (Fm := Fm) i rA dA rB dB v)
    {e f : Fin 12 → Fin (ns i) → K} (hfr : QFrame Q 12 e f) {g : GL (Fin (ns i)) K}
    (hg : g ∈ oG Q) (p₀ p₁ : Fin (ns i) → K) (hp₀ : PartOK (Q := Q) e f 0 p₀)
    (hp₁ : PartOK (Q := Q) e f 1 p₁) :
    pairF (polarMat Q) rA dA rB dB v
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ p₀)
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ p₁) = 0 := by
  rcases hp₀ with rfl | ⟨w₀, c₀, hc₀, hq₀, hqw₀, hpw₀, hvm₀, hwm₀⟩
  · simp [pairF, Matrix.mulVec_zero, slotL_zero, ev2]
  rcases hp₁ with rfl | ⟨w₁, c₁, hc₁, hq₁, hqw₁, hpw₁, hvm₁, hwm₁⟩
  · simp [pairF, Matrix.mulVec_zero, slotL_zero, ev2]
  have hT₀ := tq_orth Q hc₀ hpw₀
  have hT₁ := tq_orth Q hc₁ hpw₁
  have hΩ₀ := tpairGL_mem_omegaG Q hq₀ hqw₀ hc₀ hT₀
  have hΩ₁ := tpairGL_mem_omegaG Q hq₁ hqw₁ hc₁ hT₁
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hX : ∀ {j l : Fin 3} {a b a' b' : Fin (ns i) → K} {c c' : K}, j ≠ l → a ∈ blk e f j →
      b ∈ blk e f j → a' ∈ blk e f l → b' ∈ blk e f l →
      (tpair a b (polVec Q a c) (polVec Q b c) - 1) *
        (tpair a' b' (polVec Q a' c') (polVec Q b' c') - 1) = 0 := by
    intro j l a b a' b' c c' hjl ha hb ha' hb'
    apply tpair_sub_mul
    · rw [polVec_dot, blk_orth hfr hjl ha ha', zero_div]
    · rw [polVec_dot, blk_orth hfr hjl ha hb', zero_div]
    · rw [polVec_dot, blk_orth hfr hjl hb ha', zero_div]
    · rw [polVec_dot, blk_orth hfr hjl hb hb', zero_div]
  have hmv₀ : (tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ p₀ +
      (tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ p₀) = p₀ := by
    rw [tpairGL_coe]; exact tpair_add_sq hT₀
  have hmv₁ : (tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ p₁ +
      (tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ p₁) = p₁ := by
    rw [tpairGL_coe]; exact tpair_add_sq hT₁
  obtain ⟨m₀, c3₀, x01, mv₀⟩ := conj_adm Q hg hΩ₀ hΩ₁ (tpairGL_pow_three hT₀)
    (by rw [tpairGL_coe, tpairGL_coe]; exact hX h01 hvm₀ hwm₀ hvm₁ hwm₁) hmv₀
  obtain ⟨m₁, c3₁, x10, mv₁⟩ := conj_adm Q hg hΩ₁ hΩ₀ (tpairGL_pow_three hT₁)
    (by rw [tpairGL_coe, tpairGL_coe]; exact hX h01.symm hvm₁ hwm₁ hvm₀ hwm₀) hmv₁
  have hD : ∀ x : GL (Fin (ns i)) K, x ∈ omegaG Q → x ∈ (Fm i).derived := fun x hx => by
    rw [hQ]; exact hx
  exact pairF_van i (polarMat Q) rA dA rB dB v hk ⟨_, hD _ m₀⟩ ⟨_, hD _ m₁⟩
    (omega_le_spG Q m₀) (omega_le_spG Q m₁) (Subtype.ext c3₀) (Subtype.ext c3₁) x01 x10 mv₀ mv₁

omit [Fintype K] [CharP K 2] in
/-- `Q` on a combination of two orthogonal vectors. -/
theorem quad_sum2 {n : ℕ} (Q : QuadraticForm K (Fin n → K)) (x : Fin 2 → Fin n → K)
    (horth : QuadraticMap.polar Q (x 0) (x 1) = 0) (c : Fin 2 → K) :
    Q (∑ j, c j • x j) = ∑ j, c j * c j * Q (x j) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, horth, smul_eq_mul, mul_zero, add_zero]

/-- **Vanishing on orthogonal pairs**: the form of `v` vanishes on every linearly independent
orthogonal pair. -/
theorem orth_pair (i : Fin t) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q) (hV : (ClForm.orthogonal Q).Valid)
    (hWG : (ClForm.orthogonal Q).WittGE 12)
    (hWitt : ∀ (U : Submodule K (Fin (ns i) → K)) (φ : U →ₗ[K] (Fin (ns i) → K)),
      Function.Injective φ → (∀ y : U, Q (φ y) = Q y) →
        ∃ g ∈ oG Q, ∀ y : U, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (y : Fin (ns i) → K) = φ y)
    (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool) (v : (Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))
    (hk : PairKilled (Fm := Fm) i rA dA rB dB v)
    (x : Fin 2 → Fin (ns i) → K) (hli : LinearIndependent K x)
    (horth : QuadraticMap.polar Q (x 0) (x 1) = 0) :
    pairF (polarMat Q) rA dA rB dB v (x 0) (x 1) = 0 := by
  obtain ⟨e, f, hfr⟩ := exists_qframe Q hV hWG
  set j2 : Fin 2 → Fin 3 := fun j => Fin.castLE (by omega) j
  set x' : Fin 2 → Fin (ns i) → K := fun j => bvec e f (j2 j) (Q (x j))
  have hmem' : ∀ j, x' j ∈ blk e f (j2 j) := fun j =>
    Submodule.add_mem _ (ex_mem e f _ 0) (Submodule.smul_mem _ _ (fx_mem e f _ 0))
  have horth' : QuadraticMap.polar Q (x' 0) (x' 1) = 0 :=
    blk_orth hfr (by decide) (hmem' 0) (hmem' 1)
  have hq' : ∀ j, Q (x' j) = Q (x j) := fun j => bvec_quad hfr _ _
  have hpf : ∀ j l, QuadraticMap.polar Q (x' j) (f (ix (j2 l) 0)) = if j = l then 1 else 0 := by
    intro j l
    simp only [x', bvec, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hfr.ef,
      hfr.ff, smul_eq_mul, mul_zero, add_zero]
    by_cases hjl : j = l
    · simp [hjl]
    · have : j2 j ≠ j2 l := fun h => hjl (Fin.castLE_injective _ h)
      simp [hjl, ix_ne_of_ne this]
  have hli' : LinearIndependent K x' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have := congrArg (fun w => QuadraticMap.polarBilin Q w (f (ix (j2 l) 0))) hc
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      QuadraticMap.polarBilin_apply_apply, hpf, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, LinearMap.zero_apply] at this
    exact this
  set U := Submodule.span K (Set.range x)
  set bU := Module.Basis.span hli
  have hbU : ∀ j, (bU j : Fin (ns i) → K) = x j := fun j => by
    rw [Module.Basis.span_apply]
  set φ : U →ₗ[K] (Fin (ns i) → K) := bU.constr K x'
  have hφ : ∀ y : U, φ y = ∑ j, bU.repr y j • x' j := by
    intro y
    rw [Module.Basis.constr_apply, Finsupp.sum_fintype]
    intro j
    exact zero_smul K _
  have hcoe : ∀ y : U, (y : Fin (ns i) → K) = ∑ j, bU.repr y j • x j := by
    intro y
    conv_lhs => rw [← bU.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbU]
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    rw [hφ] at hy
    have h0 := (Fintype.linearIndependent_iff.1 hli') _ hy
    apply bU.repr.injective
    ext j
    rw [h0 j, map_zero, Finsupp.zero_apply]
  have hpres : ∀ y : U, Q (φ y) = Q y := by
    intro y
    rw [hφ, hcoe, quad_sum2 Q x' horth', quad_sum2 Q x horth]
    simp only [hq']
  obtain ⟨g, hg, hgx⟩ := hWitt U φ hinj hpres
  have hgx' : ∀ j, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x j = x' j := by
    intro j
    have := hgx (bU j)
    rw [hbU, Module.Basis.constr_basis] at this
    exact this
  have hx : ∀ j, x j = ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
      (partA e f (j2 j) (Q (x j)) + partB e f (j2 j) (Q (x j))) := by
    intro j
    rw [← bvec_eq, ← show x' j = bvec e f (j2 j) (Q (x j)) from rfl, ← hgx', Matrix.mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have key := orth_pair_parts i Q hQ rA dA rB dB v hk hfr hg
  rw [hx 0, hx 1]
  simp only [Matrix.mulVec_add, pairF_add₁, pairF_add₂]
  rw [key _ _ (partA_ok hfr (j2 0) _) (partA_ok hfr (j2 1) _),
    key _ _ (partA_ok hfr (j2 0) _) (partB_ok hfr (j2 1) _),
    key _ _ (partB_ok hfr (j2 0) _) (partA_ok hfr (j2 1) _),
    key _ _ (partB_ok hfr (j2 0) _) (partB_ok hfr (j2 1) _)]
  simp

/-- **The two-position statement for an even orthogonal factor**. -/
theorem pair_inv_orth (hF : KProd.InRange Fm 36 12) (i : Fin t)
    (Q : QuadraticForm K (Fin (ns i) → K)) (hQ : Fm i = .orthogonal Q)
    (hWitt : ∀ (U : Submodule K (Fin (ns i) → K)) (φ : U →ₗ[K] (Fin (ns i) → K)),
      Function.Injective φ → (∀ y : U, Q (φ y) = Q y) →
        ∃ g ∈ oG Q, ∀ y : U, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (y : Fin (ns i) → K) = φ y)
    (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool) : PairInvStmt (Fm := Fm) i rA dA rB dB := by
  intro S _ hSkill v hv
  have hV : (ClForm.orthogonal Q : ClForm K (ns i)).Valid := by
    have h := (hF i).1
    rw [hQ] at h
    exact h
  have hWG : (ClForm.orthogonal Q : ClForm K (ns i)).WittGE 12 := by
    have h := (hF i).2.2
    rw [hQ] at h
    exact h
  set J := polarMat Q
  obtain ⟨hJt, hJd, hJu⟩ := polarMat_valid Q hV
  obtain ⟨m, bs, hm2, hgramM⟩ := exists_hyp_basis J hJt hJd hJu
  have hm : 3 ≤ m := by have := (hF i).2.1; omega
  have hgram : ∀ p q, bJ J (bs p) (bs q) = hypGram p q := fun p q => by
    rw [bJ_apply]; exact hgramM p q
  refine pair_inv_core i J hJt hJu hm hm2 bs hgram rA dA rB dB
    (fun hφ x => pairT_mem_orth i Q hQ hJu hm2 bs hgram rA dA rB dB hφ x) v ⟨fun y y' z =>
      pairF_add₁ J rA dA rB dB v y y' z, fun y z z' => pairF_add₂ J rA dA rB dB v y z z', ?_⟩
  intro y z w₁ w₂ hpp
  obtain ⟨h1, h2, hx⟩ := hpp
  have hy : y ∈ ({y, w₁} : Set (Fin (ns i) → K)) := by simp
  have hw₁ : w₁ ∈ ({y, w₁} : Set (Fin (ns i) → K)) := by simp
  have hz : z ∈ ({z, w₂} : Set (Fin (ns i) → K)) := by simp
  have hw₂ : w₂ ∈ ({z, w₂} : Set (Fin (ns i) → K)) := by simp
  have hli : LinearIndependent K ![y, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have hp := fun w => congrArg (fun x => bJ J x w) hc
    have e0 := hp w₁
    have e1 := hp w₂
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, map_zero, LinearMap.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ] at e0 e1
    rw [h1, (hx w₁ hw₁ z hz).2] at e0
    rw [h2, (hx y hy w₂ hw₂).1] at e1
    fin_cases l
    · simpa using e0
    · simpa using e1
  have := orth_pair i Q hQ hV hWG hWitt rA dA rB dB v (hSkill v hv) ![y, z] hli
    (by rw [← bJ_polarMat]; exact (hx y hy z hz).1)
  simpa using this

end OrthPair

end GroupIso.W4PrA
