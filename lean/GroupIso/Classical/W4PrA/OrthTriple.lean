import GroupIso.Classical.W4PrA.OrthWitt

/-!
# The orthogonal coordinate argument: vanishing on orthogonal triples

Helpers for `GroupIso.Classical.binary_same_orthogonal_tri` (`tensor:binary-insertion-support`), in the
namespace `GroupIso.W4PrA`, characteristic 2: `orth_triple` (see `OrthWitt.lean`).
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section TriF

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ)
  (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
  (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))

theorem slotL_zero (r : ℕ) (d : Bool) : slotL J r d (0 : Fin n → K) = 0 := by
  have := slotL_smul J r d (0 : K) (0 : Fin n → K)
  simpa using this

theorem triF_zero₁ (y z : Fin n → K) : triF J r₁ d₁ r₂ d₂ r₃ d₃ u 0 y z = 0 := by
  simp [triF, slotL_zero, ev3]

theorem triF_zero₂ (x z : Fin n → K) : triF J r₁ d₁ r₂ d₂ r₃ d₃ u x 0 z = 0 := by
  simp [triF, slotL_zero, ev3]

theorem triF_zero₃ (x y : Fin n → K) : triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y 0 = 0 := by
  simp [triF, slotL_zero, ev3]

theorem triF_add₁ (x x' y z : Fin n → K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ u (x + x') y z =
      triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z + triF J r₁ d₁ r₂ d₂ r₃ d₃ u x' y z := by
  simp only [triF, slotL_add, ev3_add_left]

theorem triF_add₂ (x y y' z : Fin n → K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ u x (y + y') z =
      triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z + triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y' z := by
  simp only [triF, slotL_add, ev3_add_mid]

theorem triF_add₃ (x y z z' : Fin n → K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y (z + z') =
      triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z + triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z' := by
  simp only [triF, slotL_add, ev3_add_right]

end TriF

section Quad

variable {K : Type} [Field K] {n : ℕ} (Q : QuadraticForm K (Fin n → K))

/-- `Q` on a combination of three mutually orthogonal vectors. -/
theorem quad_sum3 (x : Fin 3 → Fin n → K)
    (horth : ∀ j l, j ≠ l → QuadraticMap.polar Q (x j) (x l) = 0) (c : Fin 3 → K) :
    Q (∑ j, c j • x j) = ∑ j, c j * c j * Q (x j) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_add_left,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, horth 0 1 (by decide),
    horth 0 2 (by decide), horth 1 2 (by decide), smul_eq_mul, mul_zero, add_zero]

end Quad

section Triple

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The form vanishes on the images under `g⁻¹` of three parts in the three blocks. -/
theorem orth_parts (i : Fin t) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    {e f : Fin 12 → Fin (ns i) → K} (hfr : QFrame Q 12 e f) {g : GL (Fin (ns i)) K}
    (hg : g ∈ oG Q) (v : Fin 3 → Fin (ns i) → K) (hv : ∀ j, PartOK (Q := Q) e f j (v j)) {u}
    (hu : u ∈ P) :
    triF (polarMat Q) r₁ d₁ r₂ d₂ r₃ d₃ u
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ v 0)
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ v 1)
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ v 2) = 0 := by
  by_cases hz : ∃ j, v j = 0
  · obtain ⟨j, hj⟩ := hz
    fin_cases j
    · simp only [Fin.zero_eta] at hj
      rw [hj, Matrix.mulVec_zero, triF_zero₁]
    · simp only [Fin.mk_one] at hj
      rw [hj, Matrix.mulVec_zero, triF_zero₂]
    · simp only [Fin.reduceFinMk] at hj
      rw [hj, Matrix.mulVec_zero, triF_zero₃]
  push Not at hz
  choose w c hc hq hqw hpw hvm hwm using fun j => (hv j).resolve_left (hz j)
  have hTQ : ∀ j, TQ (v j) (w j) (polVec Q (v j) (c j)) (polVec Q (w j) (c j)) := fun j =>
    tq_orth Q (hc j) (hpw j)
  refine orth_van_conj i Q hQ r₁ d₁ r₂ d₂ r₃ d₃ P hW hg (fun j => tpairGL (hTQ j))
    (fun j => tpairGL_mem_omegaG Q (hq j) (hqw j) (hc j) (hTQ j))
    (fun j => tpairGL_pow_three (hTQ j)) (fun j l hjl => ?_) v (fun j => ?_) hu
  · rw [tpairGL_coe, tpairGL_coe]
    apply tpair_sub_mul
    · rw [polVec_dot, blk_orth hfr hjl (hvm j) (hvm l), zero_div]
    · rw [polVec_dot, blk_orth hfr hjl (hvm j) (hwm l), zero_div]
    · rw [polVec_dot, blk_orth hfr hjl (hwm j) (hvm l), zero_div]
    · rw [polVec_dot, blk_orth hfr hjl (hwm j) (hwm l), zero_div]
  · rw [tpairGL_coe]
    exact tpair_add_sq (hTQ j)

/-- **Vanishing on orthogonal triples** (`tensor:binary-insertion-support`): if every admissible triple kills
`P`, the form of `u ∈ P` vanishes on every linearly independent triple with zero mutual polar
products. -/
theorem orth_triple (i : Fin t) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q) (hV : (ClForm.orthogonal Q).Valid)
    (hWG : (ClForm.orthogonal Q).WittGE 12)
    (hWitt : ∀ (U : Submodule K (Fin (ns i) → K)) (φ : U →ₗ[K] (Fin (ns i) → K)),
      Function.Injective φ → (∀ y : U, Q (φ y) = Q y) →
        ∃ g ∈ oG Q, ∀ y : U, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (y : Fin (ns i) → K) = φ y)
    (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    (x : Fin 3 → Fin (ns i) → K) (hli : LinearIndependent K x)
    (horth : ∀ j l, j ≠ l → QuadraticMap.polar Q (x j) (x l) = 0) {u} (hu : u ∈ P) :
    triF (polarMat Q) r₁ d₁ r₂ d₂ r₃ d₃ u (x 0) (x 1) (x 2) = 0 := by
  obtain ⟨e, f, hfr⟩ := exists_qframe Q hV hWG
  set x' : Fin 3 → Fin (ns i) → K := fun j => bvec e f j (Q (x j))
  have hmem' : ∀ j, x' j ∈ blk e f j := fun j =>
    Submodule.add_mem _ (ex_mem e f j 0) (Submodule.smul_mem _ _ (fx_mem e f j 0))
  have horth' : ∀ j l, j ≠ l → QuadraticMap.polar Q (x' j) (x' l) = 0 := fun j l hjl =>
    blk_orth hfr hjl (hmem' j) (hmem' l)
  have hq' : ∀ j, Q (x' j) = Q (x j) := fun j => bvec_quad hfr j _
  have hpf : ∀ j l, QuadraticMap.polar Q (x' j) (f (ix l 0)) = if j = l then 1 else 0 := by
    intro j l
    simp only [x', bvec, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hfr.ef,
      hfr.ff, smul_eq_mul, mul_zero, add_zero]
    by_cases hjl : j = l
    · simp [hjl]
    · simp [hjl, ix_ne_of_ne hjl]
  have hli' : LinearIndependent K x' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have := congrArg (fun v => QuadraticMap.polarBilin Q v (f (ix l 0))) hc
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      QuadraticMap.polarBilin_apply_apply, hpf, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, LinearMap.zero_apply] at this
    exact this
  -- the isometry of the spans, and Witt extension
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
    rw [hφ, hcoe, quad_sum3 Q x' horth', quad_sum3 Q x horth]
    simp only [hq']
  obtain ⟨g, hg, hgx⟩ := hWitt U φ hinj hpres
  have hgx' : ∀ j, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x j = x' j := by
    intro j
    have := hgx (bU j)
    rw [hbU, Module.Basis.constr_basis] at this
    exact this
  have hx : ∀ j, x j = ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
      (partA e f j (Q (x j)) + partB e f j (Q (x j))) := by
    intro j
    rw [← bvec_eq, ← show x' j = bvec e f j (Q (x j)) from rfl, ← hgx', Matrix.mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have key : ∀ a b c : Fin (ns i) → K, PartOK (Q := Q) e f 0 a → PartOK (Q := Q) e f 1 b →
      PartOK (Q := Q) e f 2 c →
      triF (polarMat Q) r₁ d₁ r₂ d₂ r₃ d₃ u
        (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ a)
        (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ b)
        (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ c) = 0 := by
    intro a b c ha hb hc
    have := orth_parts i Q hQ r₁ d₁ r₂ d₂ r₃ d₃ P hW hfr hg ![a, b, c]
      (fun j => by fin_cases j; exacts [ha, hb, hc]) hu
    simpa using this
  rw [hx 0, hx 1, hx 2]
  simp only [Matrix.mulVec_add, triF_add₁, triF_add₂, triF_add₃]
  rw [key _ _ _ (partA_ok hfr 0 _) (partA_ok hfr 1 _) (partA_ok hfr 2 _),
    key _ _ _ (partA_ok hfr 0 _) (partA_ok hfr 1 _) (partB_ok hfr 2 _),
    key _ _ _ (partA_ok hfr 0 _) (partB_ok hfr 1 _) (partA_ok hfr 2 _),
    key _ _ _ (partA_ok hfr 0 _) (partB_ok hfr 1 _) (partB_ok hfr 2 _),
    key _ _ _ (partB_ok hfr 0 _) (partA_ok hfr 1 _) (partA_ok hfr 2 _),
    key _ _ _ (partB_ok hfr 0 _) (partA_ok hfr 1 _) (partB_ok hfr 2 _),
    key _ _ _ (partB_ok hfr 0 _) (partB_ok hfr 1 _) (partA_ok hfr 2 _),
    key _ _ _ (partB_ok hfr 0 _) (partB_ok hfr 1 _) (partB_ok hfr 2 _)]
  simp

end Triple

end GroupIso.W4PrA
