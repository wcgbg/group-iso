import GroupIso.Classical.CharTwo.OrthH1
import GroupIso.Classical.CharTwo.DensityAux.Curves
import GroupIso.Classical.W4SqR.LeviBlocks
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Coordinates adapted to a Witt decomposition

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.leviGrade_compDisjoint` (`family:orthogonal-density`). For the projections `A`, `B`, `C` of `K^n = U ⊕ U' ⊕ W`
(`U` maximal totally singular, `U'` totally singular in perfect polar duality with `U`,
`W = (U + U')^⊥`), `orth_coords` gives coordinate matrices `Q_a`, `Q_b`, `Q_c` with left inverses
`P_a`, `P_b`, `P_c` (`Q_a P_a = A`, ...), dual bases of `U` and `U'` (`b(Q_a x, Q_b y) = x ⬝ y`),
and: `dim U ≥ 16` in the stable range, `W` is anisotropic, and `dim W ≤ 2` (Chevalley–Warning).

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix Module QuadraticMap

section Proj

variable {K : Type*} [Field K] {n : ℕ}

/-- An idempotent matrix factors as `Q P` with `P Q = 1`, through its range. -/
theorem exists_proj_coords (A : Matrix (Fin n) (Fin n) K) (hA : A * A = A) :
    ∃ (k : ℕ) (Qm : Matrix (Fin n) (Fin k) K) (Pm : Matrix (Fin k) (Fin n) K),
      Pm * Qm = 1 ∧ Qm * Pm = A ∧ k = finrank K (LinearMap.range (Matrix.toLin' A)) := by
  set S := LinearMap.range (Matrix.toLin' A)
  let b := Module.finBasis K S
  set f : (Fin n → K) →ₗ[K] (Fin (finrank K S) → K) :=
    b.equivFun.toLinearMap ∘ₗ (Matrix.toLin' A).rangeRestrict
  set g : (Fin (finrank K S) → K) →ₗ[K] (Fin n → K) := S.subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨finrank K S, LinearMap.toMatrix' g, LinearMap.toMatrix' f, ?_, ?_, rfl⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : f ∘ₗ g = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      simp only [f, g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      have hs : (Matrix.toLin' A).rangeRestrict (b.equivFun.symm x : Fin n → K) =
          b.equivFun.symm x := by
        apply Subtype.ext
        obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
        rw [LinearMap.codRestrict_apply, ← hy, Matrix.toLin'_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, hA]
      rw [Submodule.subtype_apply, hs, LinearEquiv.apply_symm_apply]
    rw [this, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have : g ∘ₗ f = Matrix.toLin' A := by
      refine LinearMap.ext fun x => ?_
      simp [f, g]
    rw [this, LinearMap.toMatrix'_toLin']

end Proj

section Orth

variable {K : Type} [Field K] {n : ℕ}

/-- Coordinates adapted to `K^n = U ⊕ U' ⊕ W`: `Q_a P_a = A`, `Q_b P_b = B`, `Q_c P_c = C`,
`P_i Q_i = 1`, dual bases `b(Q_a x, Q_b y) = x ⬝ y` of the totally singular `U`, `U'`, and
`W ⊥ U + U'`. -/
structure OrthCoords (Q : QuadraticForm K (Fin n → K)) (A B C : Matrix (Fin n) (Fin n) K)
    (m k : ℕ) where
  Qa : Matrix (Fin n) (Fin m) K
  Pa : Matrix (Fin m) (Fin n) K
  Qb : Matrix (Fin n) (Fin m) K
  Pb : Matrix (Fin m) (Fin n) K
  Qc : Matrix (Fin n) (Fin k) K
  Pc : Matrix (Fin k) (Fin n) K
  ha : Pa * Qa = 1
  hb : Pb * Qb = 1
  hc : Pc * Qc = 1
  hA : Qa * Pa = A
  hB : Qb * Pb = B
  hC : Qc * Pc = C
  qa : ∀ x, Q (Qa *ᵥ x) = 0
  qb : ∀ y, Q (Qb *ᵥ y) = 0
  pab : ∀ x y, polar Q (Qa *ᵥ x) (Qb *ᵥ y) = x ⬝ᵥ y
  pac : ∀ x z, polar Q (Qa *ᵥ x) (Qc *ᵥ z) = 0
  pbc : ∀ y z, polar Q (Qb *ᵥ y) (Qc *ᵥ z) = 0

theorem dot_mulVec_left {a b : ℕ} (M : Matrix (Fin a) (Fin b) K) (x : Fin b → K)
    (w : Fin a → K) : (M *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- **Chevalley–Warning**: a quadratic form on `K^3`, `K` finite, has a nonzero zero. -/
theorem exists_zero_three [Fintype K] (Q : QuadraticForm K (Fin n → K))
    (v : Fin 3 → Fin n → K) : ∃ x : Fin 3 → K, x ≠ 0 ∧ Q (∑ i, x i • v i) = 0 := by
  classical
  set M := qMat Q
  let P : MvPolynomial (Fin 3) K := ∑ i, ∑ j,
    MvPolynomial.C (v i ⬝ᵥ M *ᵥ v j) * MvPolynomial.X i * MvPolynomial.X j
  have hdeg : P.totalDegree < Fintype.card (Fin 3) := by
    have h1 : ∀ i j, (MvPolynomial.C (v i ⬝ᵥ M *ᵥ v j) * MvPolynomial.X i *
        (MvPolynomial.X j : MvPolynomial (Fin 3) K)).totalDegree ≤ 2 := fun i j => by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    have h2 : P.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => h1 i j)
    rw [Fintype.card_fin]; omega
  have heval : ∀ x : Fin 3 → K, MvPolynomial.eval x P = Q (∑ i, x i • v i) := by
    intro x
    rw [quad_eq_dot]
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, sum_dotProduct,
      smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hCP : CharP K (ringChar K) := ringChar.charP K
  have hdvd := char_dvd_card_solutions (ringChar K) hdeg
  have hp : 1 < ringChar K := (CharP.char_is_prime K (ringChar K)).one_lt
  have h0 : MvPolynomial.eval (0 : Fin 3 → K) P = 0 := by rw [heval]; simp
  have hpos : 0 < Fintype.card {x : Fin 3 → K // MvPolynomial.eval x P = 0} :=
    Fintype.card_pos_iff.2 ⟨⟨0, h0⟩⟩
  have hcard := lt_of_lt_of_le hp (Nat.le_of_dvd hpos hdvd)
  obtain ⟨⟨x, hx⟩, hx0⟩ := Fintype.exists_ne_of_one_lt_card hcard ⟨0, h0⟩
  exact ⟨x, fun h => hx0 (Subtype.ext h), by rw [← heval]; exact hx⟩

/-- **Coordinates for a Witt decomposition** (`family:orthogonal-density`: `V = E ⊕ E^*` in split
type, `V = E ⊕ Z ⊕ E^*` in nonsplit type), in the setting of `leviGrade_compDisjoint`. Besides
`OrthCoords`: `dim U ≥ 16` (stable range), `W` is anisotropic, and `dim W ≤ 2`. -/
theorem orth_coords [Fintype K] [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    {U U' : Submodule K (Fin n → K)} (hU : IsMaxTotSing Q U) (hU' : IsTotSing Q U')
    (hdim : Module.finrank K U' = Module.finrank K U)
    (hpair : ∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0)
    {A B C : Matrix (Fin n) (Fin n) K} (hA : ∀ v, A *ᵥ v ∈ U) (hB : ∀ v, B *ᵥ v ∈ U')
    (hC : ∀ v, ∀ u ∈ U ⊔ U', QuadraticMap.polar Q u (C *ᵥ v) = 0) (hsum : A + B + C = 1)
    (hAA : A * A = A) (hBB : B * B = B) (hCC : C * C = C) :
    ∃ (m k : ℕ) (X : OrthCoords Q A B C m k), 16 ≤ m ∧ k ≤ 2 ∧
      (∀ z, Q (X.Qc *ᵥ z) = 0 → z = 0) := by
  have hQ : (P6bC2Dens.pB Q).Nondegenerate := hV
  have hpairL : ∀ w ∈ U, (∀ w' ∈ U', QuadraticMap.polar Q w' w = 0) → w = 0 :=
    fun w hw h => hpair w hw fun w' hw' => by rw [QuadraticMap.polar_comm]; exact h w' hw'
  have hpair' := P6bC2Dens.pair_symm hQ hdim hpairL
  have hdecv : ∀ v, v = A *ᵥ v + B *ᵥ v + C *ᵥ v := fun v => by
    rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
  have sol : ∀ v x y z : Fin n → K, v = x + y + z →
      y = v - x - z ∧ x = v - y - z ∧ z = v - x - y := by
    rintro v x y z rfl; exact ⟨by abel, by abel, by abel⟩
  have hUU : ∀ x ∈ U, ∀ y ∈ U, QuadraticMap.polar Q x y = 0 :=
    fun x hx y hy => polar_eq_zero_of_totSing Q hU.1 hx hy
  have hU'U' : ∀ x ∈ U', ∀ y ∈ U', QuadraticMap.polar Q x y = 0 :=
    fun x hx y hy => polar_eq_zero_of_totSing Q hU' hx hy
  have hCU : ∀ v, ∀ x ∈ U, QuadraticMap.polar Q x (C *ᵥ v) = 0 :=
    fun v x hx => hC v x (Submodule.mem_sup_left hx)
  have hCU' : ∀ v, ∀ x ∈ U', QuadraticMap.polar Q x (C *ᵥ v) = 0 :=
    fun v x hx => hC v x (Submodule.mem_sup_right hx)
  -- `B` and `C` vanish on `U`; `A` and `C` vanish on `U'`
  have hBU : ∀ u ∈ U, B *ᵥ u = 0 := by
    intro u hu
    refine hpair' _ (hB u) fun x hx => ?_
    have e : B *ᵥ u = u - A *ᵥ u - C *ᵥ u := (sol _ _ _ _ (hdecv u)).1
    rw [e, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right, hUU x hx u hu,
      hUU x hx _ (hA u), hCU u x hx, sub_zero, sub_zero]
  have hCU0 : ∀ u ∈ U, C *ᵥ u = 0 := by
    intro u hu
    have hCmem : C *ᵥ u ∈ U := by
      have e : C *ᵥ u = u - A *ᵥ u := by
        rw [(sol _ _ _ _ (hdecv u)).2.2, hBU u hu, sub_zero]
      rw [e]; exact U.sub_mem hu (hA u)
    refine hpair _ hCmem fun x hx => ?_
    rw [QuadraticMap.polar_comm]; exact hCU' u x hx
  have hAU' : ∀ u ∈ U', A *ᵥ u = 0 := by
    intro u hu
    refine hpair _ (hA u) fun x hx => ?_
    have e : A *ᵥ u = u - B *ᵥ u - C *ᵥ u := (sol _ _ _ _ (hdecv u)).2.1
    rw [e, QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_left, hU'U' u hu x hx,
      hU'U' _ (hB u) x hx, QuadraticMap.polar_comm, hCU' u x hx, sub_zero, sub_zero]
  have hCU'0 : ∀ u ∈ U', C *ᵥ u = 0 := by
    intro u hu
    have hCmem : C *ᵥ u ∈ U' := by
      have e : C *ᵥ u = u - B *ᵥ u := by
        rw [(sol _ _ _ _ (hdecv u)).2.2, hAU' u hu, sub_zero]
      rw [e]; exact U'.sub_mem hu (hB u)
    exact hpair' _ hCmem fun x hx => hCU u x hx
  have hUA : ∀ u ∈ U, A *ᵥ u = u := fun u hu => by
    have := hdecv u
    rw [hBU u hu, hCU0 u hu, add_zero, add_zero] at this
    exact this.symm
  have hU'B : ∀ u ∈ U', B *ᵥ u = u := fun u hu => by
    have := hdecv u
    rw [hAU' u hu, hCU'0 u hu, add_zero, zero_add] at this
    exact this.symm
  have hrangeA : LinearMap.range (Matrix.toLin' A) = U := by
    ext u
    refine ⟨fun ⟨v, hv⟩ => hv ▸ hA v, fun hu => ⟨u, hUA u hu⟩⟩
  have hrangeB : LinearMap.range (Matrix.toLin' B) = U' := by
    ext u
    refine ⟨fun ⟨v, hv⟩ => hv ▸ hB v, fun hu => ⟨u, hU'B u hu⟩⟩
  -- anisotropy of `W`
  have haniso : ∀ v, Q (C *ᵥ v) = 0 → C *ᵥ v = 0 := by
    intro v hq
    set w := C *ᵥ v
    have hTS : IsTotSing Q (U ⊔ K ∙ w) := by
      intro x hx
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, hq,
        hU.1 u hu, hCU v u hu]
      simp
    have heq := hU.2 _ le_sup_left hTS
    have hwU : w ∈ U := by
      rw [← heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    have : A *ᵥ w = 0 := by
      show A *ᵥ (C *ᵥ v) = 0
      have hAC : A * C = 0 := by
        have h1 : A * (A + B + C) = A := by rw [hsum, Matrix.mul_one]
        have h2 : (A + B + C) * C = C := by rw [hsum, Matrix.one_mul]
        -- from the vector identities
        refine P6bC2Dens.mat_ext_mulVec' fun x => ?_
        rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
        have hCx : C *ᵥ x ∈ (P6bC2Dens.pB Q).orthogonal (U ⊔ U') := fun u hu => hC x u hu
        refine hpair _ (hA _) fun y hy => ?_
        have e : A *ᵥ (C *ᵥ x) = C *ᵥ x - B *ᵥ (C *ᵥ x) - C *ᵥ (C *ᵥ x) :=
          (sol _ _ _ _ (hdecv (C *ᵥ x))).2.1
        let _ := hCx; let _ := h1; let _ := h2
        rw [e, QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_left, QuadraticMap.polar_comm,
          hCU' x y hy, hU'U' _ (hB _) y hy, QuadraticMap.polar_comm, hCU' _ y hy, sub_zero,
          sub_zero]
      rw [Matrix.mulVec_mulVec, hAC, Matrix.zero_mulVec]
    rw [← hUA w hwU, this]
  -- coordinates
  obtain ⟨ka, Qa, Pa, ha, hQa, hka⟩ := exists_proj_coords A hAA
  obtain ⟨kb, Qb0, Pb0, hb0, hQb0, hkb⟩ := exists_proj_coords B hBB
  obtain ⟨kc, Qc, Pc, hc, hQc, hkc⟩ := exists_proj_coords C hCC
  rw [hrangeA] at hka
  rw [hrangeB, hdim, ← hka] at hkb
  subst hkb
  have hQaU : ∀ x, Qa *ᵥ x ∈ U := fun x => by
    have : Qa *ᵥ x = A *ᵥ (Qa *ᵥ (Pa *ᵥ (Qa *ᵥ x))) := by
      rw [← hQa]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, ha, Matrix.mul_one]
    rw [this]; exact hA _
  have hQbU' : ∀ y, Qb0 *ᵥ y ∈ U' := fun y => by
    have : Qb0 *ᵥ y = B *ᵥ (Qb0 *ᵥ (Pb0 *ᵥ (Qb0 *ᵥ y))) := by
      rw [← hQb0]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hb0, Matrix.mul_one]
    rw [this]; exact hB _
  have hQcW : ∀ z, Qc *ᵥ z = C *ᵥ (Qc *ᵥ z) := fun z => by
    rw [← hQc]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hc, Matrix.mul_one]
  -- the pairing matrix
  set J := polarMat Q
  set G : Matrix (Fin kb) (Fin kb) K := Qaᵀ * J * Qb0
  have hpolG : ∀ x y, polar Q (Qa *ᵥ x) (Qb0 *ᵥ y) = x ⬝ᵥ G *ᵥ y := by
    intro x y
    rw [polar_eq_dot, dot_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hGu : IsUnit G := by
    rw [← Matrix.vecMul_injective_iff_isUnit]
    intro x x' hxx'
    rw [← sub_eq_zero]
    have hx : (x - x') ᵥ* G = 0 := by rw [Matrix.sub_vecMul, sub_eq_zero]; exact hxx'
    have : Qa *ᵥ (x - x') = 0 := by
      refine hpair _ (hQaU _) fun u hu => ?_
      rw [← hU'B u hu, ← hQb0, ← Matrix.mulVec_mulVec, hpolG, Matrix.dotProduct_mulVec, hx,
        zero_dotProduct]
    rw [← Matrix.one_mulVec (x - x'), ← ha, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]
  set Qb := Qb0 * G⁻¹
  set Pb := G * Pb0
  have hb : Pb * Qb = 1 := by
    rw [show Pb * Qb = G * (Pb0 * Qb0) * G⁻¹ by simp only [Pb, Qb, Matrix.mul_assoc], hb0,
      Matrix.mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).1 hGu)]
  have hQb : Qb * Pb = B := by
    rw [show Qb * Pb = Qb0 * (G⁻¹ * G) * Pb0 by simp only [Pb, Qb, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).1 hGu), Matrix.mul_one, hQb0]
  let X : OrthCoords Q A B C kb kc :=
    { Qa := Qa, Pa := Pa, Qb := Qb, Pb := Pb, Qc := Qc, Pc := Pc, ha := ha, hb := hb, hc := hc
      hA := hQa, hB := hQb, hC := hQc
      qa := fun x => hU.1 _ (hQaU x)
      qb := fun y => hU' _ (by rw [← Matrix.mulVec_mulVec]; exact hQbU' _)
      pab := fun x y => by
        rw [← Matrix.mulVec_mulVec, hpolG, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).1 hGu), Matrix.one_mulVec]
      pac := fun x z => by rw [hQcW]; exact hCU _ _ (hQaU x)
      pbc := fun y z => by
        rw [hQcW, ← Matrix.mulVec_mulVec]; exact hCU' _ _ (hQbU' _) }
  have hcz : ∀ z, Q (Qc *ᵥ z) = 0 → z = 0 := by
    intro z hz
    rw [hQcW] at hz
    have h0 := haniso _ hz
    rw [← hQcW] at h0
    rw [← Matrix.one_mulVec z, ← hc, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  refine ⟨kb, kc, X, ?_, ?_, fun z hz => hcz z hz⟩
  · -- `dim U ≥ 16`: a `32`-dimensional totally singular `U₀` meets `U^⊥` inside `U`
    obtain ⟨U₀, hU₀d, hU₀⟩ := hS.2
    set Uperp := (P6bC2Dens.pB Q).orthogonal U
    have hle : U₀ ⊓ Uperp ≤ U := by
      rintro x ⟨hx0, hxp⟩
      have hBx : B *ᵥ x = 0 := by
        refine hpair' _ (hB x) fun w hw => ?_
        have e : B *ᵥ x = x - A *ᵥ x - C *ᵥ x := (sol _ _ _ _ (hdecv x)).1
        have hwx : QuadraticMap.polar Q w x = 0 := hxp w hw
        rw [e, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right, hwx,
          hUU w hw _ (hA x), hCU x w hw, sub_zero, sub_zero]
      have hx := hdecv x
      rw [hBx, add_zero] at hx
      have hq : Q (C *ᵥ x) = 0 := by
        have h1 := hU₀ x hx0
        rw [hx, QuadraticMap.map_add Q, hU.1 _ (hA x), hCU x _ (hA x), zero_add, add_zero]
          at h1
        exact h1
      rw [hx, haniso x hq, add_zero]
      exact hA x
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U₀ Uperp
    have h3 := Submodule.finrank_le (U₀ ⊔ Uperp)
    have h4 : finrank K Uperp = n - finrank K U := P6bC2Dens.finrank_orth hQ U
    have h5 := P6bC2Dens.two_mul_finrank_le hQ hU.1
    rw [finrank_fin_fun] at h3
    rw [← hka] at h1 h4 h5
    omega
  · by_contra hk
    push Not at hk
    obtain ⟨x, hx0, hx⟩ := exists_zero_three Q (fun i => Qc *ᵥ Pi.single (Fin.castLE hk i) 1)
    set z : Fin kc → K := ∑ i, x i • Pi.single (Fin.castLE hk i) 1
    have hz : Qc *ᵥ z = ∑ i, x i • Qc *ᵥ Pi.single (Fin.castLE hk i) 1 := by
      simp [z, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [← hz] at hx
    have := hcz z hx
    apply hx0
    funext i
    have := congrFun this (Fin.castLE hk i)
    simpa [z, Finset.sum_apply, Pi.single_apply, Fin.castLE_inj] using this

end Orth

end GroupIso.W4SqR
