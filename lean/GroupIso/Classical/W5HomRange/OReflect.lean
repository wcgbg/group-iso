import GroupIso.Classical.W5HomRange.OFrame
import GroupIso.Classical.P6bDerTr.OrthFrame

/-!
# Reflections in an orthogonal frame

Helpers for the orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

Let `P` be an orthogonal frame of a quadratic form `Q` (`β(P e_i, P e_j) = 0` for `i ≠ j`), with
weights `w_i = Q(P e_i)`, so that `Q(P y) = Σ w_i y_i²` (`Q_frame`).

* `reflM w u = 1 - (2 / Q_w(u)) u (W u)ᵀ`: the reflection in `P u`, in the frame (`conj_refl`).
  Its row and column sums, its twist `reflM_map`, and `supp_reflM`.
* `reflPair_mem_omega`: the product of the reflections in `P u` and `P u'` with
  `Q_w(u) = Q_w(u') ≠ 0` lies in `Ω(Q)`: it is the commutator `[r_{Pu}, h]` for an isometry `h`
  conjugating one reflection to the other (`P6bDerTr.exists_conj_refl`).
* `frame_orth`: for `g ∈ O(Q)`, `M = P⁻¹ g P` satisfies `Mᵀ W M = W`.
* `twFrame_mul`: in the module frames `tw(P) D` (`D = W^{[r]}` on the dual modules), `g` acts on
  every basic module `V_d^{[r]}` by `M^{[r]}`.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical QuadraticMap

section Weights

variable {K : Type} [Field K] {n : ℕ}

/-- The diagonal quadratic form `Σ_i w_i u_i²`. -/
def Qw (w u : Fin n → K) : K := ∑ i, w i * (u i * u i)

/-- The reflection in `u` for the diagonal form of weights `w`. -/
noncomputable def reflM (w u : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  of fun i j => (1 : Matrix (Fin n) (Fin n) K) i j - 2 / Qw w u * u i * (w j * u j)

theorem sum_reflM_row (w u g : Fin n → K) (i : Fin n) :
    ∑ i', reflM w u i i' * g i' = g i - 2 / Qw w u * u i * ∑ i', w i' * u i' * g i' := by
  simp only [reflM, of_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_reflM_col (w u g : Fin n → K) (a : Fin n) :
    ∑ a', reflM w u a' a * g a' = g a - 2 / Qw w u * (w a * u a) * ∑ a', u a' * g a' := by
  simp only [reflM, of_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem reflM_map (f : K →+* K) (w u : Fin n → K) :
    (reflM w u).map f = reflM (fun i => f (w i)) (fun i => f (u i)) := by
  ext i j
  simp only [reflM, map_apply, of_apply, Qw, map_sub, map_mul, map_div₀, map_ofNat, map_sum]
  congr 1
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem supp_reflM (w u : Fin n → K) (S : Finset (Fin n)) (hS : ∀ i ∉ S, u i = 0) :
    Supp S (reflM w u) := by
  intro i j h
  simp only [reflM, of_apply]
  rcases h with h | h <;> simp [hS _ h]

end Weights

section Frame

open scoped commutatorElement

variable {K : Type} [Field K] {n : ℕ} {Q : QuadraticForm K (Fin n → K)}

/-- The weights of a frame. -/
noncomputable def wts (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K) : Fin n → K :=
  fun i => Q (colv P i)

theorem Q_frame (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) (y : Fin n → K) :
    Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ y) = Qw (wts Q P) y := by
  rw [P6bDerTr.mulVec_eq_sum_col, QuadraticMap.map_sum]
  have h0 : ∑ ij ∈ (Finset.univ : Finset (Fin n)).sym2 with ¬ij.IsDiag,
      QuadraticMap.polarSym2 Q (ij.map fun i => y i • colv P i) = 0 := by
    refine Finset.sum_eq_zero fun ij hij => ?_
    induction ij using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa using (Finset.mem_filter.1 hij).2
      rw [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, hP a b hab, smul_zero, smul_zero]
  rw [h0, add_zero, Qw]
  exact Finset.sum_congr rfl fun i _ => by
    rw [QuadraticMap.map_smul, smul_eq_mul, wts]; ring

theorem polar_frame (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) (y y' : Fin n → K) :
    polar Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ y) ((P : Matrix (Fin n) (Fin n) K) *ᵥ y') =
      2 * ∑ i, wts Q P i * (y i * y' i) := by
  rw [polar, ← Matrix.mulVec_add, Q_frame P hP, Q_frame P hP, Q_frame P hP, Qw, Qw, Qw,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- **The reflection in a frame.** -/
theorem conj_refl (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) {u : Fin n → K}
    {g : GL (Fin n) K} (hg : P6bDerTr.IsRefl Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ u) g) :
    ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = reflM (wts Q P) u := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
  rw [hg, polar_frame P hP, Q_frame P hP, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  ext i
  simp only [reflM, Matrix.mulVec, dotProduct, of_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv]
  ring

variable [Fintype K]

/-- **Pairs of reflections of equal value lie in `Ω(Q)`.** -/
theorem reflPair_mem_omega {p : ℕ} [CharP K p] (hp : p ≠ 2) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) {u u' : Fin n → K}
    (h0 : Qw (wts Q P) u ≠ 0) (heq : Qw (wts Q P) u = Qw (wts Q P) u') :
    ∃ M : GL (Fin n) K, P * M * P⁻¹ ∈ omegaG Q ∧
      (M : Matrix (Fin n) (Fin n) K) = reflM (wts Q P) u * reflM (wts Q P) u' := by
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  have hv : Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ u) ≠ 0 := by rw [Q_frame P hP]; exact h0
  have hv' : Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ u') ≠ 0 := by
    rw [Q_frame P hP, ← heq]; exact h0
  obtain ⟨g, hg⟩ := P6bDerTr.exists_isRefl hv
  obtain ⟨g', hg'⟩ := P6bDerTr.exists_isRefl hv'
  have hcl : IsSquare (Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ u)) ↔
      IsSquare (Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ u')) := by
    rw [Q_frame P hP, Q_frame P hP, heq]
  obtain ⟨h, hh, hconj⟩ := P6bDerTr.exists_conj_refl hK hv hv' hcl hg hg'
  refine ⟨P⁻¹ * (g * g') * P, ?_, ?_⟩
  · have e : P * (P⁻¹ * (g * g') * P) * P⁻¹ = ⁅g, h⁆ := by
      rw [commutatorElement_def, hg.inv_eq hv, ← hconj]
      group
    rw [e]
    exact Subgroup.commutator_mem_commutator (hg.mem_oG hv) hh
  · have : P⁻¹ * (g * g') * P = (P⁻¹ * g * P) * (P⁻¹ * g' * P) := by group
    rw [this, Units.val_mul, conj_refl P hP hg, conj_refl P hP hg']

end Frame

section Orth

variable {K : Type} [Field K] {n : ℕ} {Q : QuadraticForm K (Fin n → K)}

/-- **Isometries are orthogonal in the frame**: `Mᵀ W M = W`. -/
theorem frame_orth (h2 : (2 : K) ≠ 0) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) {g : GL (Fin n) K} (hg : g ∈ oG Q) :
    ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * diagonal (wts Q P) *
      ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = diagonal (wts Q P) := by
  set M := ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hPM : (P : Matrix (Fin n) (Fin n) K) * M = (g : Matrix (Fin n) (Fin n) K) * P := by
    simp only [M, Units.val_mul, ← Matrix.mul_assoc]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have key : ∀ y y' : Fin n → K, ∑ i, wts Q P i * ((M *ᵥ y) i * (M *ᵥ y') i) =
      ∑ i, wts Q P i * (y i * y' i) := by
    intro y y'
    have := P6bDerTr.polar_mulVec_of_mem_oG Q hg ((P : Matrix (Fin n) (Fin n) K) *ᵥ y)
      ((P : Matrix (Fin n) (Fin n) K) *ᵥ y')
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hPM, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, polar_frame P hP, polar_frame P hP] at this
    exact mul_left_cancel₀ h2 this
  have hcol : ∀ k, (M *ᵥ Pi.single k (1 : K)) = fun x => M x k := fun k => by
    ext x; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs : ∀ i j : Fin n, ∑ x, wts Q P x * ((Pi.single i (1 : K) : Fin n → K) x *
      (Pi.single j (1 : K) : Fin n → K) x) = if i = j then wts Q P i else 0 := by
    intro i j
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro x _ hx; simp [Pi.single_apply, hx]
    · simp
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  rw [hcol, hcol, hs] at this
  rw [Matrix.mul_apply, Matrix.diagonal_apply, ← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

end Orth

section TwFrame

variable {K : Type} [Field K] {n : ℕ} {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The diagonal matrix of nonzero entries in `GL`. -/
noncomputable def dGL (c : Fin n → K) (hc : ∀ i, c i ≠ 0) : GL (Fin n) K :=
  ⟨diagonal c, diagonal fun i => (c i)⁻¹, by
    rw [diagonal_mul_diagonal]; simp [hc], by rw [diagonal_mul_diagonal]; simp [hc]⟩

variable (p) in
/-- The frame `tw(P) D` of the basic module `V_d^{[r]}`, `D = W^{[r]}` on dual modules. -/
noncomputable def twFrame (P : GL (Fin n) K) (w : Fin n → K) (hw : ∀ i, w i ≠ 0) (r : ℕ)
    (d : Bool) : GL (Fin n) K :=
  twistDualHom p n r d P *
    (if d then dGL (fun i => iterateFrobenius K p r (w i)) (fun i => (map_ne_zero _).2 (hw i))
      else 1)

/-- **The frame action.** If `M = P⁻¹ g P` is orthogonal for `W`, then `g` acts on `V_d^{[r]}` in
the frame `tw(P) D` by `M^{[r]}`. -/
theorem twFrame_mul (P : GL (Fin n) K) (w : Fin n → K) (hw : ∀ i, w i ≠ 0) (r : ℕ) (d : Bool)
    (g : GL (Fin n) K)
    (hM : ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * diagonal w *
      ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = diagonal w) :
    tw p r d g * (twFrame p P w hw r d : Matrix (Fin n) (Fin n) K) =
      (twFrame p P w hw r d : Matrix (Fin n) (Fin n) K) *
        ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r) := by
  set M : GL (Fin n) K := P⁻¹ * g * P
  have hgP : g * P = P * M := by simp only [M]; group
  have h1 : tw p r d g * tw p r d P = tw p r d P * tw p r d M := by
    rw [← tw_mul, ← tw_mul, hgP]
  cases d with
  | false =>
    simp only [twFrame, Bool.false_eq_true, ↓reduceIte, mul_one]
    change tw p r false g * tw p r false P = tw p r false P * _
    rw [h1, tw_false, tw_false]
  | true =>
    simp only [twFrame, ↓reduceIte, Units.val_mul]
    change tw p r true g * (tw p r true P * _) = tw p r true P * _ * _
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    -- `M^{-T} D = D M` for `D = W^{[r]}`
    set U := twistHom p n r M
    have hU : (U : Matrix (Fin n) (Fin n) K) = (M : Matrix (Fin n) (Fin n) K).map
        (iterateFrobenius K p r) := rfl
    have hD : ((dGL (fun i => iterateFrobenius K p r (w i))
        (fun i => (map_ne_zero _).2 (hw i)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (diagonal w).map (iterateFrobenius K p r) := by
      simp [dGL, Matrix.diagonal_map]
    have hMW := congrArg (fun X => X.map (iterateFrobenius K p r)) hM
    simp only [Matrix.map_mul, Matrix.transpose_map] at hMW
    rw [tw_true, hD, ← hU]
    rw [← hU] at hMW
    calc (Units.val U⁻¹)ᵀ * (diagonal w).map (iterateFrobenius K p r)
        = (Units.val U⁻¹)ᵀ * ((U : Matrix (Fin n) (Fin n) K)ᵀ *
            (diagonal w).map (iterateFrobenius K p r) * U) := by rw [hMW]
      _ = ((U : Matrix (Fin n) (Fin n) K) * Units.val U⁻¹)ᵀ *
            (diagonal w).map (iterateFrobenius K p r) * U := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (diagonal w).map (iterateFrobenius K p r) * U := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one,
            Matrix.one_mul]

end TwFrame

end GroupIso.W5HomRange
