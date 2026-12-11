import GroupIso.Classical.CharTwo.OrthH1.Coords

/-!
# `family:orthogonal-h1` in characteristic two: the parabolic contains a Sylow two-subgroup

Helpers for `GroupIso.Classical.omegaStab_index_odd` (`family:orthogonal-h1`: "The parabolic has
odd index because it contains a Sylow two-subgroup"; `family:orthogonal-h1`).

* `even_card_isotropic`: a quadratic form with nondegenerate polar form on `K^k`, `k ≥ 3`, over a
  finite field of characteristic two, with a nonzero singular vector, has an even number of
  singular vectors (in coordinates `x y + q₂(z)`, each fibre over `z` has odd size).
* `exists_fixed_maxTotSing`: a two-subgroup of `Ω(Q)` stabilizes some maximal totally singular
  subspace. Let `W` be an invariant totally singular subspace of maximal dimension; if `W` were not
  maximal, the induced action on the singular vectors of `W^⊥/W` (in coordinates adapted to `W`)
  would fix a nonzero singular class: for `dim W^⊥/W ≥ 3` by counting, and for
  `dim W^⊥/W = 2` because the image in `GL(W^⊥/W)` is a two-group inside a group of odd order
  (`zBlock_range_odd`).

All proved; no cited axiom.
-/

namespace GroupIso.Classical.P6bC2OrthH1

open Matrix GroupIso.Classical GroupIso.Classical.P6Orth Module

section Count

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- In characteristic two, `#{(x, y) : x y = t}` is odd. -/
theorem sum_mul_eq_odd [CharP K 2] (t : K) :
    (∑ x : K, ∑ y : K, (if x * y = t then 1 else 0 : ZMod 2)) = 1 := by
  have hq : ((Fintype.card K : ℕ) : ZMod 2) = 0 := by
    obtain ⟨n, hp, hn⟩ := FiniteField.card K 2
    rw [hn, Nat.cast_pow, ZMod.natCast_self, zero_pow n.ne_zero]
  have hinner : ∀ x : K, x ≠ 0 → (∑ y : K, (if x * y = t then 1 else 0 : ZMod 2)) = 1 := by
    intro x hx
    have : ∀ y, (x * y = t ↔ y = x⁻¹ * t) := fun y => by
      constructor
      · rintro rfl; field_simp
      · rintro rfl; field_simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  rw [Finset.sum_congr rfl fun x hx => hinner x (Finset.ne_of_mem_erase hx)]
  simp only [zero_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  rw [Nat.cast_sub (Fintype.card_pos), hq, Nat.cast_one]
  by_cases ht : (0 : K) = t
  · simp [ht]
  · simp [ht]

omit [Fintype K] [DecidableEq K] in
/-- The validity of a quadratic form whose polar Gram matrix is invertible. -/
theorem valid_of_polar {k : ℕ} (qZ : QuadraticForm K (Fin k → K)) (H : Matrix (Fin k) (Fin k) K)
    (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (hHu : IsUnit H.det) :
    (ClForm.orthogonal qZ).Valid := by
  change (QuadraticMap.polarBilin qZ).Nondegenerate
  rw [← LinearMap.nondegenerate_toMatrix₂'_iff, ← polarMat_eq_toMatrix₂',
    Matrix.nondegenerate_iff_det_ne_zero]
  have : polarMat qZ = H := by
    ext i j
    simp [polarMat, hqZ, Matrix.mulVec_single, single_dotProduct]
  rw [this]
  exact hHu.ne_zero

/-- **The number of singular vectors is even** (`k ≥ 3`, a nonzero singular vector, characteristic
two): in coordinates `x y + q₂(z)` adapted to a singular line (`exists_std_coords`), every fibre
over `z` has odd size and there is an even number of `z`. -/
theorem even_card_isotropic [CharP K 2] {k : ℕ} (qZ : QuadraticForm K (Fin k → K))
    (H : Matrix (Fin k) (Fin k) K) (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y)
    (hHu : IsUnit H.det) (hk : 3 ≤ k) {z₀ : Fin k → K} (hz₀ : z₀ ≠ 0) (hq₀ : qZ z₀ = 0) :
    (∑ z : Fin k → K, (if qZ z = 0 then 1 else 0 : ZMod 2)) = 0 := by
  have hV := valid_of_polar qZ H hqZ hHu
  set U₀ := K ∙ z₀
  have hU₀ : ∀ u ∈ U₀, qZ u = 0 := by
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [QuadraticMap.map_smul, hq₀, smul_zero]
  have hdim : finrank K U₀ = 1 := finrank_span_singleton hz₀
  obtain ⟨k', σ₁, q₂, H₂, g₁, -, -, -, hstd, -⟩ := exists_std_coords qZ hV U₀ hU₀
  -- transfer along `g₁`
  let e₁ : (Fin k → K) ≃ (Fin k → K) :=
    { toFun := fun v => (g₁ : Matrix (Fin k) (Fin k) K) *ᵥ v
      invFun := fun w => ((g₁⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ w
      left_inv := fun v => by
        simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]
      right_inv := fun w => by
        simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec] }
  rw [← Fintype.sum_equiv e₁ (fun v => if qZ ((g₁ : Matrix (Fin k) (Fin k) K) *ᵥ v) = 0
    then (1 : ZMod 2) else 0) _ (fun v => rfl)]
  have hstd' : ∀ v, qZ ((g₁ : Matrix (Fin k) (Fin k) K) *ᵥ v) =
      vblk σ₁ .E v ⬝ᵥ vblk σ₁ .F v + q₂ (vblk σ₁ .Z v) := fun v => hstd v
  simp only [hstd']
  clear hstd' hstd
  revert σ₁
  generalize finrank K U₀ = m₀ at hdim ⊢
  subst hdim
  intro σ₁
  have hcard : 1 + 1 + k' = k := by
    have := Fintype.card_congr σ₁
    rw [Fintype.card_sigma, Blk.sum_eq, Fintype.card_fin] at this
    simpa [bd] using this
  -- the block coordinates
  let e₂ : (Fin k → K) ≃ (Fin 1 → K) × (Fin 1 → K) × (Fin k' → K) :=
    { toFun := fun v => (vblk σ₁ .E v, vblk σ₁ .F v, vblk σ₁ .Z v)
      invFun := fun p => mk3 σ₁ p.1 p.2.1 p.2.2
      left_inv := fun v => (eq_mk3 σ₁ v).symm
      right_inv := fun p => by simp }
  rw [Fintype.sum_equiv e₂ (fun v => if vblk σ₁ .E v ⬝ᵥ vblk σ₁ .F v + q₂ (vblk σ₁ .Z v) = 0
    then (1 : ZMod 2) else 0) (fun p => if p.1 ⬝ᵥ p.2.1 + q₂ p.2.2 = 0 then (1 : ZMod 2) else 0)
    (fun v => rfl)]
  have hfib : ∀ z : Fin k' → K, (∑ x : Fin 1 → K, ∑ y : Fin 1 → K,
      (if x ⬝ᵥ y + q₂ z = 0 then 1 else 0 : ZMod 2)) = 1 := by
    intro z
    have hdot : ∀ x y : Fin 1 → K, x ⬝ᵥ y = x 0 * y 0 := fun x y => by
      simp [dotProduct]
    have hiff : ∀ a : K, a + q₂ z = 0 ↔ a = q₂ z := fun a => by
      rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
    simp only [hdot, hiff]
    rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) K).symm
      (fun a => ∑ y : Fin 1 → K, (if a * y 0 = q₂ z then 1 else 0 : ZMod 2)) _ (fun a => rfl)]
    refine Eq.trans ?_ (sum_mul_eq_odd (q₂ z))
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) K) _ _ (fun y => rfl))
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun z _ => hfib z]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin]
  obtain ⟨t, hp, ht⟩ := FiniteField.card K 2
  rw [ht, Nat.cast_pow, Nat.cast_pow, ZMod.natCast_self, zero_pow t.ne_zero, zero_pow (by omega)]

end Count

section Fixed

variable {K : Type} [Field K] {n : ℕ}

theorem finrank_sup_span_singleton' {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W : Submodule K V} {x : V} (hx : x ∉ W) :
    finrank K ↥(W ⊔ K ∙ x) = finrank K W + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ W.zero_mem)
  have hinf : W ⊓ K ∙ x = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyW, hy⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ hyW) hx
  have := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ x)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at this
  exact this

theorem std_polar {m k : ℕ} {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n}
    {qZ : QuadraticForm K (Fin k → K)} {Q : QuadraticForm K (Fin n → K)} (hQ : IsStdForm σ qZ Q)
    (x y x' y' : Fin m → K) (z z' : Fin k → K) :
    QuadraticMap.polar Q (mk3 σ x y z) (mk3 σ x' y' z') =
      x ⬝ᵥ y' + y ⬝ᵥ x' + QuadraticMap.polar qZ z z' := by
  simp only [QuadraticMap.polar, mk3_add, std_mk3 hQ, add_dotProduct, dotProduct_add]
  rw [dotProduct_comm y x']
  ring

theorem conj_mulVec_left' (g₀ h : GL (Fin n) K) (v : Fin n → K) :
    (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ (((g₀⁻¹ * h * g₀ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v) =
      (h : Matrix (Fin n) (Fin n) K) *ᵥ ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
  simp only [Units.val_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← Units.val_mul g₀ g₀⁻¹, mul_inv_cancel, Units.val_one, Matrix.one_mul]

theorem gl_mulVec_inv (g₀ : GL (Fin n) K) (w : Fin n → K) :
    (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ (((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w) =
      w := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

variable [Fintype K] [CharP K 2]

/-- **A fixed singular class** (`family:orthogonal-h1`). Let `S ≤ Ω(Q)` be a two-group leaving
invariant a totally singular subspace `W` which is not maximal. Then there is a singular vector
`x ∈ W^⊥ \ W` with `s x - x ∈ W` for every `s ∈ S`. -/
theorem exists_fixed_class (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 8 ≤ n) (S : Subgroup (GL (Fin n) K)) (hSΩ : S ≤ omegaG Q) (hS : IsPGroup 2 S)
    (W W' : Submodule K (Fin n → K)) (hW : ∀ w ∈ W, Q w = 0)
    (hWinv : ∀ s ∈ S, ∀ v ∈ W, (s : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W)
    (hle : W < W') (hW' : ∀ w ∈ W', Q w = 0) :
    ∃ x, (∀ w ∈ W, QuadraticMap.polar Q w x = 0) ∧ Q x = 0 ∧ x ∉ W ∧
      ∀ s ∈ S, (s : Matrix (Fin n) (Fin n) K) *ᵥ x - x ∈ W := by
  classical
  obtain ⟨k, σ, qZ, H, g₀, hqZ, hHt, hHu, hstd, hEU⟩ := exists_std_coords Q hV W hW
  set Q' := compGL Q g₀ with hQ'
  have hV' : (ClForm.orthogonal Q').Valid := by
    change (QuadraticMap.polarBilin (compGL Q g₀)).Nondegenerate
    have h := polarMat_det_ne_zero Q hV
    have hg : ((g₀ : Matrix (Fin n) (Fin n) K)).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g₀) |>.ne_zero
    rw [← LinearMap.nondegenerate_toMatrix₂'_iff, ← polarMat_eq_toMatrix₂',
      Matrix.nondegenerate_iff_det_ne_zero, P6Orth.polarMat_compGL, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hg h) hg
  have hcard : finrank K W + finrank K W + k = n := by
    have := Fintype.card_congr σ
    rw [Fintype.card_sigma, Blk.sum_eq, Fintype.card_fin] at this
    simpa [bd] using this
  have hpolQ : ∀ u v, QuadraticMap.polar Q' u v = QuadraticMap.polar Q
      ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ u) ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
    intro u v
    simp [QuadraticMap.polar, hQ', Matrix.mulVec_add]
  -- the isotropic vector `z₀` of `Z`
  obtain ⟨w', hw'W', hw'W⟩ := IsConcreteLE.exists_of_lt hle
  set v := ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w' with hv
  have hgv : (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v = w' := gl_mulVec_inv g₀ w'
  have hvF : vblk σ .F v = 0 := by
    funext i
    have hmem : (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ mk3 σ (Pi.single i 1) 0 0 ∈ W' :=
      hle.le ((hEU _).1 (mk3_mem_stdE σ _))
    have h1 := hpolQ (mk3 σ (Pi.single i 1) 0 0) (mk3 σ (vblk σ .E v) (vblk σ .F v) (vblk σ .Z v))
    rw [std_polar hstd, ← eq_mk3 σ v, hgv, polar_eq_zero_of_totSing Q hW' hmem hw'W'] at h1
    simpa [single_dotProduct] using h1
  set z₀ := vblk σ .Z v
  have hqz₀ : qZ z₀ = 0 := by
    have := hstd v
    rw [hvF, dotProduct_zero, zero_add] at this
    rw [← this]
    change Q ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v) = 0
    rw [hgv]
    exact hW' w' hw'W'
  have hz₀ : z₀ ≠ 0 := by
    intro h0
    apply hw'W
    rw [← hgv]
    exact (hEU v).1 ⟨hvF, h0⟩
  -- the conjugated two-group acts on `E`, hence on `Z`
  have hconjS : ∀ s ∈ S, g₀⁻¹ * s * g₀ ∈ stabE σ Q' := by
    intro s hs
    refine ⟨P6Orth.conj_mem_omegaG_compGL Q g₀ (hSΩ hs), fun u => ?_⟩
    rw [hEU, hEU, conj_mulVec_left']
    constructor
    · exact hWinv s hs _
    · intro h
      have := hWinv s⁻¹ (S.inv_mem hs) _ h
      rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec] at this
  let ψ : S →* stabE σ Q' :=
    { toFun := fun s => ⟨g₀⁻¹ * s * g₀, hconjS s s.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s t => Subtype.ext (by simp [mul_assoc]) }
  set φ := (zBlock hstd hqZ hHt).comp ψ with hφ
  have hφM : ∀ s : S, ((φ s : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) =
      blk σ .Z .Z (((g₀⁻¹ * s * g₀ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) :=
    fun s => zBlock_coe hstd hqZ hHt _
  have hφq : ∀ s : S, ∀ z, qZ (((φ s : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ z) = qZ z := by
    intro s z
    have hs := hconjS s s.2
    rw [hφM]
    exact (stab_blocks H hstd hqZ hHt (omegaG_le_oG Q' hs.1) (stabE_blocks hs).1
      (stabE_blocks hs).2).2.2.2.1 z
  -- a fixed nonzero singular vector of `Z`
  have hφp : IsPGroup 2 φ.range := hS.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨z, hz0, hqz, hfix⟩ : ∃ z : Fin k → K, z ≠ 0 ∧ qZ z = 0 ∧
      ∀ s : S, ((φ s : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ z = z := by
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with hk | hk | hk
      · subst hk
        exact absurd (funext fun i => i.elim0) hz₀
      · subst hk
        exfalso
        have h00 : H 0 0 = 0 := by
          have := hqZ (Pi.single 0 1) (Pi.single 0 1)
          rw [polar_self_charTwo] at this
          simpa [Matrix.mulVec_single, single_dotProduct] using this.symm
        exact hHu.ne_zero (by rw [Matrix.det_fin_one, h00])
      · -- the image is a two-group inside a group of odd order
        have hodd := zBlock_range_odd hstd hqZ hHt hV' (by omega) (Or.inr hk)
        obtain ⟨j, hj⟩ := (IsPGroup.iff_card).1 hφp
        have hdvd : Nat.card φ.range ∣ Nat.card (zBlock hstd hqZ hHt).range :=
          Subgroup.card_dvd_of_le (by rintro _ ⟨s, rfl⟩; exact ⟨ψ s, rfl⟩)
        have hj0 : j = 0 := by
          by_contra hj0
          rw [hj] at hdvd
          have h2 : 2 ∣ Nat.card (zBlock hstd hqZ hHt).range :=
            (dvd_pow_self 2 hj0).trans hdvd
          exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)
        rw [hj0, pow_zero] at hj
        have hbot : φ.range = ⊥ := Subgroup.eq_bot_of_card_eq _ hj
        refine ⟨z₀, hz₀, hqz₀, fun s => ?_⟩
        have hs1 : φ s = 1 := by
          have : φ s ∈ φ.range := ⟨s, rfl⟩
          rwa [hbot, Subgroup.mem_bot] at this
        rw [hs1, Units.val_one, Matrix.one_mulVec]
    · -- counting singular vectors
      let X := {z : Fin k → K // z ≠ 0 ∧ qZ z = 0}
      have hne : ∀ (s : S) (z : Fin k → K), z ≠ 0 →
          ((φ s : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ z ≠ 0 := by
        intro s z hz h
        apply hz
        have := congrArg (fun w => (((φ s)⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ w) h
        simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
      let _inst : MulAction S X :=
        { smul := fun s z => ⟨((φ s : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ z.1,
            hne s z.1 z.2.1, by rw [hφq]; exact z.2.2⟩
          one_smul := fun z => Subtype.ext (show ((φ 1 : GL (Fin k) K) :
              Matrix (Fin k) (Fin k) K) *ᵥ z.1 = z.1 by
            rw [map_one, Units.val_one, Matrix.one_mulVec])
          mul_smul := fun s t z => Subtype.ext (show ((φ (s * t) : GL (Fin k) K) :
              Matrix (Fin k) (Fin k) K) *ᵥ z.1 =
              ((φ s : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ
                (((φ t : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ z.1) by
            rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]) }
      have hmod := hS.card_modEq_card_fixedPoints X
      have hX : Odd (Nat.card X) := by
        classical
        have hev := even_card_isotropic qZ H hqZ hHu hk3 hz₀ hqz₀
        rw [Finset.sum_boole, ZMod.natCast_eq_zero_iff_even] at hev
        set F₀ := Finset.univ.filter fun z : Fin k → K => qZ z = 0
        have h0 : (0 : Fin k → K) ∈ F₀ := by simp [F₀]
        have hcardX : Nat.card X = (F₀.erase 0).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1
          ext z
          simp [F₀]
        rw [hcardX, Finset.card_erase_of_mem h0]
        obtain ⟨t, ht⟩ := hev
        have hpos : 0 < F₀.card := Finset.card_pos.2 ⟨0, h0⟩
        exact ⟨t - 1, by omega⟩
      have hfp : Nat.card (MulAction.fixedPoints S X) ≠ 0 := by
        intro h0
        rw [h0] at hmod
        have := Nat.odd_iff.1 hX
        rw [Nat.ModEq] at hmod
        omega
      obtain ⟨⟨⟨z, hz⟩, hzfix⟩⟩ := (Nat.card_ne_zero.1 hfp).1
      refine ⟨z, hz.1, hz.2, fun s => ?_⟩
      have := congrArg Subtype.val (hzfix s)
      exact this
  -- the vector `x`
  refine ⟨(g₀ : Matrix (Fin n) (Fin n) K) *ᵥ mk3 σ 0 0 z, fun w hw => ?_, ?_, fun hx => ?_,
    fun s hs => ?_⟩
  · set u := ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w
    have hgu : (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ u = w := gl_mulVec_inv g₀ w
    have hu : u ∈ stdE σ := (hEU u).2 (hgu ▸ hw)
    rw [← hgu, ← hpolQ, eq_mk3 σ u, hu.1, hu.2, std_polar hstd]
    simp
  · change Q' (mk3 σ 0 0 z) = 0
    rw [std_mk3 hstd]
    simp [hqz]
  · have := (hEU _).2 hx
    exact hz0 (by simpa using this.2)
  · have hs' := hconjS s hs
    have e1 : (s : Matrix (Fin n) (Fin n) K) *ᵥ ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ mk3 σ 0 0 z) =
        (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ (((g₀⁻¹ * s * g₀ : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ mk3 σ 0 0 z) := (conj_mulVec_left' g₀ s _).symm
    have hFZ := stabE_FZ hstd hqZ hHt hs'
    have hZZ := hfix ⟨s, hs⟩
    rw [hφM] at hZZ
    rw [e1, stab_mulVec _ (stabE_blocks hs').1 (stabE_blocks hs').2, hFZ, hZZ, ← Matrix.mulVec_sub]
    simp only [Matrix.mulVec_zero, Matrix.zero_mulVec, zero_add, add_zero, mk3_sub, sub_self,
      sub_zero]
    exact (hEU _).1 (mk3_mem_stdE σ _)

/-- **A two-subgroup of `Ω(Q)` stabilizes a maximal totally singular subspace** (`family:orthogonal-h1`): an invariant totally singular subspace of maximal dimension is maximal, by
`exists_fixed_class`. -/
theorem exists_fixed_maxTotSing (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hn : 8 ≤ n) (S : Subgroup (GL (Fin n) K))
    (hSΩ : S ≤ omegaG Q) (hS : IsPGroup 2 S) :
    ∃ U : Submodule K (Fin n → K), (∀ u ∈ U, Q u = 0) ∧
      (∀ U' : Submodule K (Fin n → K), U ≤ U' → (∀ u ∈ U', Q u = 0) → U' = U) ∧
      ∀ s ∈ S, ∀ v ∈ U, (s : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U := by
  classical
  let P : ℕ → Prop := fun d => ∃ W : Submodule K (Fin n → K), finrank K W = d ∧
    (∀ w ∈ W, Q w = 0) ∧ ∀ s ∈ S, ∀ v ∈ W, (s : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W
  have hP0 : P 0 := ⟨⊥, finrank_bot K _, fun w hw => by rw [(Submodule.mem_bot K).1 hw,
    QuadraticMap.map_zero], fun s _ v hv => by
      rw [(Submodule.mem_bot K).1 hv, Matrix.mulVec_zero]; exact Submodule.zero_mem _⟩
  have hb : ∀ d, P d → d ≤ n := fun d ⟨W, hW, _, _⟩ =>
    hW ▸ (Submodule.finrank_le W).trans (by simp)
  obtain ⟨W, hWd, hWts, hWinv⟩ := Nat.findGreatest_spec (P := P) (hb 0 hP0) hP0
  refine ⟨W, hWts, fun W' hle hW'ts => ?_, hWinv⟩
  by_contra hne
  have hlt : W < W' := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨x, hxperp, hxQ, hxW, hxS⟩ :=
    exists_fixed_class Q hV hn S hSΩ hS W W' hWts hWinv hlt hW'ts
  have hW'' : P (Nat.findGreatest P n + 1) := by
    refine ⟨W ⊔ K ∙ x, by rw [finrank_sup_span_singleton' hxW, hWd], fun u hu => ?_,
      fun s hs u hu => ?_⟩
    · obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
        hWts w hw, hxQ, hxperp w hw]
      simp
    · obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have e : (s : Matrix (Fin n) (Fin n) K) *ᵥ (w + c • x) =
          ((s : Matrix (Fin n) (Fin n) K) *ᵥ w + c • ((s : Matrix (Fin n) (Fin n) K) *ᵥ x - x)) +
            c • x := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]; abel
      rw [e]
      exact Submodule.add_mem_sup (W.add_mem (hWinv s hs w hw) (W.smul_mem c (hxS s hs)))
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x))
  have := Nat.le_findGreatest (hb _ hW'') hW''
  omega

end Fixed

/-! ## Maximal totally singular subspaces are conjugate (Witt) -/

section Witt

variable {K : Type} [Field K] {n : ℕ}

theorem exists_injective_into {V : Type*} [AddCommGroup V] [Module K V]
    (A B : Submodule K V) [FiniteDimensional K A] [FiniteDimensional K B]
    (h : finrank K A ≤ finrank K B) : ∃ f : A →ₗ[K] V, Function.Injective f ∧ ∀ a, f a ∈ B := by
  classical
  set bA := Module.finBasis K A
  set bB := Module.finBasis K B
  set v : Fin (finrank K A) → V := fun i => (bB (Fin.castLE h i) : V)
  have hli : LinearIndependent K v :=
    (bB.linearIndependent.comp _ (Fin.castLE_injective h)).map' B.subtype (Submodule.ker_subtype B)
  refine ⟨bA.constr K v, (injective_iff_map_eq_zero _).2 fun a ha => ?_, fun a => ?_⟩
  · rw [Basis.constr_apply_fintype] at ha
    have hc := (Fintype.linearIndependent_iff.1 hli) _ ha
    have : bA.equivFun a = 0 := funext hc
    simpa using this
  · rw [Basis.constr_apply_fintype]
    exact B.sum_mem fun i _ => B.smul_mem _ (bB _).2

/-- **Witt** ([Taylor92, Thm 7.4], `Cited.taylor92_witt_extension`): two maximal totally singular
subspaces are conjugate under `O(Q)`. Embed the one of smaller dimension isometrically into the
other (any linear map between totally singular subspaces is an isometry), extend to `g ∈ O(Q)`, and
use maximality. -/
theorem witt_conj [Fintype K] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (U U' : Submodule K (Fin n → K))
    (hU : ∀ u ∈ U, Q u = 0)
    (hUm : ∀ W : Submodule K (Fin n → K), U ≤ W → (∀ u ∈ W, Q u = 0) → W = U)
    (hU' : ∀ u ∈ U', Q u = 0)
    (hU'm : ∀ W : Submodule K (Fin n → K), U' ≤ W → (∀ u ∈ W, Q u = 0) → W = U') :
    ∃ h ∈ oG Q, ∀ v, v ∈ U ↔ (h : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U' := by
  have key : ∀ A B : Submodule K (Fin n → K), (∀ u ∈ A, Q u = 0) →
      (∀ W : Submodule K (Fin n → K), A ≤ W → (∀ u ∈ W, Q u = 0) → W = A) →
      (∀ u ∈ B, Q u = 0) → finrank K A ≤ finrank K B →
      ∃ g ∈ oG Q, ∀ v, v ∈ A ↔ (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ B := by
    intro A B hA hAm hB hdim
    obtain ⟨f, hf, hfB⟩ := exists_injective_into A B hdim
    obtain ⟨g, hg, hgf⟩ := Cited.taylor92_witt_extension (.orthogonal Q) hV A f hf
      (show ∀ u : A, Q (f u) = Q u from fun u => by rw [hB _ (hfB u), hA _ u.2])
    have hg' : g ∈ oG Q := hg
    set C := B.comap (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K))
    have hAC : A ≤ C := fun v hv => by
      change (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ B
      rw [show v = ((⟨v, hv⟩ : A) : Fin n → K) from rfl, hgf]
      exact hfB _
    have hC : ∀ u ∈ C, Q u = 0 := fun u hu => by
      rw [← hg' u]
      exact hB _ hu
    have hCA := hAm C hAC hC
    refine ⟨g, hg', fun v => ?_⟩
    rw [← hCA]
    rfl
  rcases le_total (finrank K U) (finrank K U') with h | h
  · exact key U U' hU hUm hU' h
  · obtain ⟨g, hg, hgv⟩ := key U' U hU' hU'm hU h
    refine ⟨g⁻¹, (oG Q).inv_mem hg, fun v => ?_⟩
    rw [hgv, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]

end Witt

end GroupIso.Classical.P6bC2OrthH1
