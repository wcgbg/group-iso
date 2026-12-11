import GroupIso.ThreeTensor.Alg3.W22Ax.Std
import GroupIso.ThreeTensor.Alg3.W13Ax.USpan

/-!
# Standard coordinates for a Hermitian form, and transport of simplicity

* `exists_std`: hyperbolic coordinates `V = E ⊕ E' ⊕ Z` (`W4SqR.UCoords`, `dim Z ≤ 1`) give an
  invertible matrix `R` and an involution `ι` of `Fin n` with at most one fixed point such that
  `ct(R) H R = Hs ι` (the standard Hermitian Gram matrix of `W22Ax/Std.lean`).
* `transport`: if the subspaces between `A` and `M` invariant under `SU(σ, Hs ι)` are `A` and `M`,
  the same holds for `SU(σ, H)`, for any action `T` of the matrices under which `A` and `M` are
  invariant by `R` and `R⁻¹`.

Helpers for the special unitary cubes over `F_4` and `F_9` (`cubic:detection`, `cubic:finite-restriction`).
All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR Matrix

variable {K : Type} [Field K] {n : ℕ}

section Std

variable {m r : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- The coordinate columns of hyperbolic coordinates. -/
def colQ (X : UCoords σ H m r) : (Fin m ⊕ Fin m) ⊕ Fin r → Fin n → K
  | .inl (.inl k) => fun x => X.Qa x k
  | .inl (.inr k) => fun x => X.Qb x k
  | .inr s => fun x => X.Qz x s

/-- The coordinate rows of hyperbolic coordinates. -/
def rowP (X : UCoords σ H m r) : (Fin m ⊕ Fin m) ⊕ Fin r → Fin n → K
  | .inl (.inl k) => fun x => X.Pa k x
  | .inl (.inr k) => fun x => X.Pb k x
  | .inr s => fun x => X.Pz s x

/-- The exchange of `E` and `E'`. -/
def swE : (Fin m ⊕ Fin m) ⊕ Fin r → (Fin m ⊕ Fin m) ⊕ Fin r
  | .inl (.inl k) => .inl (.inr k)
  | .inl (.inr k) => .inl (.inl k)
  | .inr s => .inr s

theorem swE_swE (u : (Fin m ⊕ Fin m) ⊕ Fin r) : swE (swE u) = u := by
  rcases u with (k | k) | s <;> rfl

theorem entry_of {a b c : Type*} [Fintype b] [DecidableEq a] [DecidableEq c]
    {P : Matrix a b K} {Q : Matrix b c K} (i : a) (j : c) :
    ∑ x, P i x * Q x j = (P * Q) i j := (Matrix.mul_apply).symm

theorem rowP_colQ (X : UCoords σ H m r) (u v : (Fin m ⊕ Fin m) ⊕ Fin r) :
    ∑ x, rowP X u x * colQ X v x = if u = v then 1 else 0 := by
  rcases u with (k | k) | s <;> rcases v with (l | l) | t <;>
    simp only [rowP, colQ, entry_of, X.haa, X.hab, X.haz, X.hba, X.hbb, X.hbz, X.hza, X.hzb,
      X.hzz, Matrix.one_apply, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      ite_false]

theorem colQ_rowP (X : UCoords σ H m r) (x x' : Fin n) :
    ∑ u, colQ X u x * rowP X u x' = if x = x' then 1 else 0 := by
  have := congrFun (congrFun X.hsum x) x'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at this
  rw [← this, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem ct_colQ_H (X : UCoords σ H m r) (u : (Fin m ⊕ Fin m) ⊕ Fin r) (x' : Fin n) :
    ∑ x, σ (colQ X u x) * H x x' = rowP X (swE u) x' := by
  rcases u with (k | k) | s
  · have := congrFun (congrFun X.ctQa_H k) x'
    simpa [Matrix.mul_apply, colQ, rowP, swE] using this
  · have := congrFun (congrFun X.ctQb_H k) x'
    simpa [Matrix.mul_apply, colQ, rowP, swE] using this
  · have := congrFun (congrFun X.ctQz_H s) x'
    simpa [Matrix.mul_apply, colQ, rowP, swE] using this

/-- **Standard coordinates** from hyperbolic coordinates with `dim Z ≤ 1`. -/
theorem exists_std (X : UCoords σ H m r) (hmr : 2 * m + r = n) (hr : r ≤ 1) :
    ∃ (R R' : Matrix (Fin n) (Fin n) K) (ι : Fin n → Fin n), Function.Involutive ι ∧
      (∀ z w, ι z = z → ι w = w → z = w) ∧ R * R' = 1 ∧ R' * R = 1 ∧
      ct σ R * H * R = Hs ι := by
  classical
  let τ : Fin n ≃ (Fin m ⊕ Fin m) ⊕ Fin r := (finCongr hmr.symm).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr ((finCongr (two_mul m)).trans
      finSumFinEquiv.symm) (Equiv.refl _)))
  let R : Matrix (Fin n) (Fin n) K := Matrix.of fun x y => colQ X (τ y) x
  let R' : Matrix (Fin n) (Fin n) K := Matrix.of fun y x => rowP X (τ y) x
  let ι : Fin n → Fin n := fun y => τ.symm (swE (τ y))
  refine ⟨R, R', ι, fun y => ?_, fun z w hz hw => ?_, ?_, ?_, ?_⟩
  · simp only [ι, Equiv.apply_symm_apply, swE_swE, Equiv.symm_apply_apply]
  · have hz' : swE (τ z) = τ z := by
      have := congrArg τ hz; simpa [ι] using this
    have hw' : swE (τ w) = τ w := by
      have := congrArg τ hw; simpa [ι] using this
    apply τ.injective
    rcases hτz : τ z with (k | k) | s <;> rw [hτz] at hz' <;> simp [swE] at hz'
    rcases hτw : τ w with (k' | k') | s' <;> rw [hτw] at hw' <;> simp [swE] at hw'
    congr 1
    ext; omega
  · ext x x'
    rw [Matrix.mul_apply, Matrix.one_apply, ← colQ_rowP X x x']
    simp only [R, R', Matrix.of_apply]
    exact Equiv.sum_comp τ (fun u => colQ X u x * rowP X u x')
  · ext y y'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [R, R', Matrix.of_apply]
    rw [rowP_colQ]
    simp only [τ.injective.eq_iff]
  · ext y y'
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, ct_apply, R, Matrix.of_apply, Hs, ι]
    have e : ∀ x', (∑ x, σ (colQ X (τ y) x) * H x x') * colQ X (τ y') x' =
        rowP X (swE (τ y)) x' * colQ X (τ y') x' := fun x' => by rw [ct_colQ_H]
    simp only [e, rowP_colQ]
    by_cases h : swE (τ y) = τ y'
    · rw [ite_eq_left h, ite_eq_left]; rw [h]; simp
    · rw [ite_eq_right h, ite_eq_right]; intro h'; apply h; rw [h']; simp

end Std

section Transport

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **Transport of a simple layer** along a change of coordinates `R`. -/
theorem transport (T : Matrix (Fin n) (Fin n) K → V →ₗ[K] V)
    (hmul : ∀ g h v, T (g * h) v = T g (T h v)) (hone : ∀ v, T 1 v = v)
    {R R' : Matrix (Fin n) (Fin n) K} (hRR : R * R' = 1) (hR'R : R' * R = 1)
    {A M : Submodule K V} (hAR : ∀ v ∈ A, T R v ∈ A) (hAR' : ∀ v ∈ A, T R' v ∈ A)
    (hMR : ∀ v ∈ M, T R v ∈ M) (hMR' : ∀ v ∈ M, T R' v ∈ M)
    (G G' : Matrix (Fin n) (Fin n) K → Prop) (hG : ∀ h, G h → G' (R * h * R'))
    (hS : ∀ Y : Submodule K V, (∀ h, G h → ∀ y ∈ Y, T h y ∈ Y) → A ≤ Y → Y ≤ M →
      Y = A ∨ Y = M)
    {Y : Submodule K V} (hY : ∀ k, G' k → ∀ y ∈ Y, T k y ∈ Y) (hAY : A ≤ Y) (hYM : Y ≤ M) :
    Y = A ∨ Y = M := by
  have back : ∀ v, T R (T R' v) = v := fun v => by rw [← hmul, hRR, hone]
  have back' : ∀ v, T R' (T R v) = v := fun v => by rw [← hmul, hR'R, hone]
  let Y' := Y.map (T R')
  have hY' : ∀ h, G h → ∀ y ∈ Y', T h y ∈ Y' := by
    rintro h hh _ ⟨y, hy, rfl⟩
    refine ⟨T (R * h * R') y, hY _ (hG h hh) y hy, ?_⟩
    rw [← hmul, ← hmul, ← mul_assoc, ← mul_assoc, hR'R, one_mul]
  have hAY' : A ≤ Y' := fun a ha => ⟨T R a, hAY (hAR a ha), back' a⟩
  have hY'M : Y' ≤ M := by
    rintro _ ⟨y, hy, rfl⟩
    exact hMR' y (hYM hy)
  have key : ∀ v, v ∈ Y ↔ T R' v ∈ Y' := fun v =>
    ⟨fun h => ⟨v, h, rfl⟩, fun ⟨y, hy, he⟩ => by
      have := congrArg (T R) he
      rw [back, back] at this
      rw [← this]; exact hy⟩
  rcases hS Y' hY' hAY' hY'M with h | h
  · left
    ext v
    rw [key, h]
    exact ⟨fun hv => by simpa [back] using hAR _ hv, fun hv => hAR' v hv⟩
  · right
    ext v
    rw [key, h]
    exact ⟨fun hv => by simpa [back] using hMR _ hv, fun hv => hMR' v hv⟩

end Transport

end GroupIso.W22Ax
