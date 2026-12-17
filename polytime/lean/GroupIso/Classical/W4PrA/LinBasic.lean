import GroupIso.Classical.W4PrA.LinCoord

/-!
# The special linear coordinate argument: functionals and admissible triples

Helpers for `GroupIso.Classical.binary_same_linear_tri` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`, characteristic 2.

* `linL r y`: the functional `x ↦ x · φ_r(y)` on a position with Frobenius twist `r`. For
  `g ∈ GL_n(K)`, `linL r y ∘ ρ(g) = linL r (act d g y)` (`linL_comp`), where `act` is `y ↦ gᵀ y`
  at a natural position and `y ↦ g⁻¹ y` at a dual one.
* `linF r₁ r₂ r₃ u x y z`: the (additive, semilinear) form of a cubic tensor `u`.
* `lin_van`: if every admissible triple kills `P` (`P6bPrCubA.TriKilled`), the form of `u ∈ P`
  is a `LinForm`: for biorthogonal bases `(v, w)` and distinct indices `a, b, c`, the transvection
  pairs `tpair (v a) (v a') (w a') (w a)` on three disjoint index pairs lie in `SL_n(K)` and form an
  admissible triple, and `E(g)` fixes the parameter `v a` (dual) or `w a` (natural).
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section LinL

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- The functional `x ↦ x · φ_r(y)`. -/
def linL (r : ℕ) (y : Fin n → K) : (Fin n → K) →ₗ[K] K := dotL (frobV r y)

theorem linL_apply (r : ℕ) (y x : Fin n → K) : linL r y x = x ⬝ᵥ frobV r y := rfl

theorem linL_add (r : ℕ) (y y' : Fin n → K) : linL r (y + y') = linL r y + linL r y' := by
  refine LinearMap.ext fun x => ?_
  simp only [linL_apply, frobV_add, dotProduct_add, LinearMap.add_apply]

theorem linL_smul (r : ℕ) (a : K) (y : Fin n → K) :
    linL r (a • y) = iterateFrobenius K 2 r a • linL r y := by
  refine LinearMap.ext fun x => ?_
  simp only [linL_apply, frobV_smul, dotProduct_smul, LinearMap.smul_apply]

/-- The functional of a standard basis vector is the coordinate functional. -/
theorem linL_ee (r : ℕ) (a : Fin n) (x : Fin n → K) : linL r (ee a) x = x a := by
  rw [linL_apply, ee, frobV_single, dotProduct_single, mul_one]

/-- The parameter action: `gᵀ y` at a natural position, `g⁻¹ y` at a dual one. -/
noncomputable def act (d : Bool) (g : GL (Fin n) K) (y : Fin n → K) : Fin n → K :=
  if d then ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y
  else (g : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ y

variable [Fintype K]

/-- **Transformation law** of the functionals. -/
theorem linL_comp (r : ℕ) (d : Bool) (g : GL (Fin n) K) (y : Fin n → K) :
    linL r y ∘ₗ Matrix.toLinAlgEquiv' (twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K) =
      linL r (act d g y) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, Matrix.toLinAlgEquiv'_apply, linL_apply, linL_apply, dot_mulVec_eq]
  congr 1
  cases d with
  | false =>
    simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte, act]
    rw [twistHom_coe, ← Matrix.transpose_map, ← frobV_mulVec]
  | true =>
    simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply, act]
    show ((((twistHom 2 n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀᵀ *ᵥ frobV r y = _
    rw [Matrix.transpose_transpose, ← map_inv, twistHom_coe, ← frobV_mulVec]

theorem linL_comp_eP (r : ℕ) (d : Bool) (g : GL (Fin n) K) (y : Fin n → K)
    (hy : act d g y + act d g (act d g y) = y) :
    linL r y ∘ₗ eP (Matrix.toLinAlgEquiv' (twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K)) =
      linL r y := by
  rw [eP, LinearMap.comp_add, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, linL_comp,
    linL_comp, ← linL_add, hy]

omit [Fintype K] in
/-- `E(g)` fixes the first vector (dual position) and the last covector (natural position) of a
transvection pair. -/
theorem tpair_moved (d : Bool) {v w p q : Fin n → K} (h : TQ v w p q) :
    act d (tpairGL h) (sel d v q) + act d (tpairGL h) (act d (tpairGL h) (sel d v q)) =
      sel d v q := by
  cases d with
  | false =>
    simp only [act, sel, Bool.false_eq_true, ↓reduceIte]
    rw [tpairGL_coe, tpair_transpose]
    exact tpair_add_sq (tq_transpose h)
  | true =>
    simp only [act, sel, ↓reduceIte]
    set T := tpair v w p q
    have h3 : T ^ 3 = 1 := tpair_pow_three h
    have hinv : (((tpairGL h)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = T * T := by
      have h3' := tpairGL_pow_three h
      have : (tpairGL h)⁻¹ = tpairGL h * tpairGL h := by
        rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ', h3']
      rw [this, Units.val_mul, tpairGL_coe]
    have hT4 : T * T * (T * T) = T := by
      calc T * T * (T * T) = T ^ 3 * T := by
              simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
        _ = T := by rw [h3, Matrix.one_mul]
    rw [hinv, Matrix.mulVec_mulVec, hT4, ← Matrix.mulVec_mulVec, add_comm]
    exact tpair_add_sq h

end LinL

section LinF

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The form of a cubic tensor on the three positions of one special linear factor. -/
noncomputable def linF {n : ℕ} (r₁ r₂ r₃ : ℕ) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y z : Fin n → K) : K :=
  ev3 (linL r₁ x) (linL r₂ y) (linL r₃ z) u

omit [Fintype K] in
theorem linF_smul {n : ℕ} (r₁ r₂ r₃ : ℕ) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (a b c : K) (x y z : Fin n → K) :
    linF r₁ r₂ r₃ u (a • x) (b • y) (c • z) =
      iterateFrobenius K 2 r₁ a * (iterateFrobenius K 2 r₂ b *
        (iterateFrobenius K 2 r₃ c * linF r₁ r₂ r₃ u x y z)) := by
  simp only [linF, linL_smul, ev3_smul_left, ev3_smul_mid, ev3_smul_right]
  ring

/-- The form of a transformed tensor. -/
theorem linF_cube (i : Fin t) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (x : KProd K ns Fm) (u : (Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)))
    (y₁ y₂ y₃ : Fin (ns i) → K) :
    linF r₁ r₂ r₃ (cubeRep (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
        (sRep (Fm := Fm) 2 (i, r₃, d₃)) x u) y₁ y₂ y₃ =
      linF r₁ r₂ r₃ u (act d₁ (x i) y₁) (act d₂ (x i) y₂) (act d₃ (x i) y₃) := by
  unfold linF
  rw [cube_apply_eq, ev3_map]
  simp only [sRep, basicRep_apply_eq, linL_comp]

/-- Three spare indices. -/
theorem exists_spare {n : ℕ} (hn : 6 ≤ n) (a b c : Fin n) :
    ∃ a' b' c' : Fin n, a' ≠ a ∧ a' ≠ b ∧ a' ≠ c ∧ b' ≠ a ∧ b' ≠ b ∧ b' ≠ c ∧ b' ≠ a' ∧
      c' ≠ a ∧ c' ≠ b ∧ c' ≠ c ∧ c' ≠ a' ∧ c' ≠ b' := by
  have key : ∀ S : Finset (Fin n), S.card < n → ∃ x, x ∉ S := fun S hS => by
    have : S.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact hS
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card this
    exact ⟨x, hx⟩
  obtain ⟨a', ha'⟩ := key {a, b, c} (lt_of_le_of_lt Finset.card_le_three (by omega))
  obtain ⟨b', hb'⟩ := key {a, b, c, a'} (lt_of_le_of_lt Finset.card_le_four (by omega))
  obtain ⟨c', hc'⟩ := key {a, b, c, a', b'} (lt_of_le_of_lt Finset.card_le_five (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha' hb' hc'
  exact ⟨a', b', c', ha'.1, ha'.2.1, ha'.2.2, hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2, hc'.1,
    hc'.2.1, hc'.2.2.1, hc'.2.2.2.1, hc'.2.2.2.2⟩

/-- **Vanishing on biorthogonal bases** (`tensor:binary-insertion-support`): if every admissible
triple kills `P`, the form of `u ∈ P` on one special linear factor is a `LinForm`. -/
theorem lin_van (i : Fin t) (hL : Fm i = .linear) (hn : 6 ≤ ns i) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P) {u} (hu : u ∈ P) :
    LinForm d₁ d₂ d₃ (linF r₁ r₂ r₃ u) := by
  refine ⟨fun x x' y z => by simp only [linF, linL_add, ev3_add_left],
    fun x y y' z => by simp only [linF, linL_add, ev3_add_mid],
    fun x y z z' => by simp only [linF, linL_add, ev3_add_right], ?_⟩
  intro v w hvw a b c hab hac hbc
  obtain ⟨a', b', c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := exists_spare hn a b c
  set idx : Fin 3 → Fin (ns i) := ![a, b, c]
  set idx' : Fin 3 → Fin (ns i) := ![a', b', c']
  have hd1 : ∀ j l, idx' j ≠ idx l := by
    intro j l; fin_cases j <;> fin_cases l <;> simp [idx, idx', *]
  have hd2 : ∀ j l, j ≠ l → idx j ≠ idx l := by
    intro j l hjl; fin_cases j <;> fin_cases l <;> simp_all [idx, Ne.symm hab, Ne.symm hac,
      Ne.symm hbc]
  have hd3 : ∀ j l, j ≠ l → idx' j ≠ idx' l := by
    intro j l hjl; fin_cases j <;> fin_cases l <;> simp_all [idx', Ne.symm h7, Ne.symm h11,
      Ne.symm h12]
  have hb : ∀ x y : Fin (ns i), x ≠ y → w x ⬝ᵥ v y = 0 := fun x y hxy => by rw [hvw x y]; simp [hxy]
  have hb1 : ∀ x : Fin (ns i), w x ⬝ᵥ v x = 1 := fun x => by rw [hvw x x]; simp
  have hTQ : ∀ j, TQ (v (idx j)) (v (idx' j)) (w (idx' j)) (w (idx j)) := fun j =>
    ⟨hb _ _ (hd1 j j), hb _ _ (hd1 j j).symm, hb1 _, hb1 _⟩
  have hmem : ∀ j, tpairGL (hTQ j) ∈ (Fm i).derived := fun j => by
    rw [hL]
    show tpairGL (hTQ j) ∈ (Matrix.GeneralLinearGroup.det).ker
    rw [MonoidHom.mem_ker]
    exact det_tpairGL (hTQ j)
  set gs : Fin 3 → (Fm i).derived := fun j => ⟨tpairGL (hTQ j), hmem j⟩
  have hA : Adm3 (fun j => (Pi.mulSingle i (gs j) : KProd K ns Fm)) := by
    refine adm3_single i gs (fun j => Subtype.ext ?_) (fun j l hjl => ?_)
    · show tpairGL (hTQ j) ^ 3 = 1
      exact tpairGL_pow_three (hTQ j)
    · show ((tpairGL (hTQ j) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
        ((tpairGL (hTQ l) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0
      rw [tpairGL_coe, tpairGL_coe]
      exact tpair_sub_mul (hb _ _ (hd1 j l)) (hb _ _ (hd3 j l hjl)) (hb _ _ (hd2 j l hjl))
        (hb _ _ (hd1 l j).symm)
  have hk := hW _ hA u hu
  have hrep : ∀ (r : ℕ) (d : Bool) (j : Fin 3),
      sRep (Fm := Fm) 2 (i, r, d) (Pi.mulSingle i (gs j)) =
        Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (tpairGL (hTQ j)) :
          Matrix (Fin (ns i)) (Fin (ns i)) K) := fun r d j =>
    basicRep_mulSingle_eq i r d (gs j)
  simp only [hrep] at hk
  have e1 := linL_comp_eP r₁ d₁ _ _ (tpair_moved d₁ (hTQ 0))
  have e2 := linL_comp_eP r₂ d₂ _ _ (tpair_moved d₂ (hTQ 1))
  have e3 := linL_comp_eP r₃ d₃ _ _ (tpair_moved d₃ (hTQ 2))
  unfold linF
  change ev3 (linL r₁ (sel d₁ (v (idx 0)) (w (idx 0))))
    (linL r₂ (sel d₂ (v (idx 1)) (w (idx 1)))) (linL r₃ (sel d₃ (v (idx 2)) (w (idx 2)))) u = 0
  rw [← e1, ← e2, ← e3, ← ev3_map, hk, map_zero]

end LinF

end GroupIso.W4PrA
