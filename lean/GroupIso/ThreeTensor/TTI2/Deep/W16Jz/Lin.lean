import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Defs

/-!
# Linear algebra for the presentation of the comparisons inside `J(Z)`

* `decMat_colsOf`, `colsOf_mulVec`, `range_colsOf`: the matrix whose columns are listed vectors;
* `solN_spec`, `solN_wf`: a solvable system is solved by `solN`;
* `colsOf_kernel_inj`: the matrix of a listed kernel basis is injective;
* `restrHom`: the restriction of a representation to an invariant subspace with an injective
  matrix of basis vectors, characterized by `mul_restrHom`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix
open GroupIso.Deg2.Alg2.FpA (vel)

section Lists

variable {p : ℕ}

local notation "M[" n ", " m "] " A => decMat (decFp p) n m A
local notation "V[" n "] " v => decVec (decFp p) n v

theorem decMat_colsOf (n m : ℕ) (vs : List FVec) (z : Fin n) (t : Fin m) :
    (M[n, m] colsOf n vs) z t = (V[n] (vs.getD t [])) z := by
  simp only [decMat, colsOf, decVec]
  rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ z.2]
  by_cases ht : (t : ℕ) < vs.length
  · rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
      List.getD_eq_getElem _ _ ht]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using ht),
      List.getD_eq_default vs [] (show vs.length ≤ (t : ℕ) by omega)]
    rfl

theorem colsOf_col (n m : ℕ) (vs : List FVec) (t : Fin m) :
    (M[n, m] colsOf n vs).col t = V[n] (vs.getD t []) := by
  funext z
  exact decMat_colsOf n m vs z t

theorem colsOf_mulVec (n m : ℕ) (vs : List FVec) (x : Fin m → ZMod p) :
    (M[n, m] colsOf n vs) *ᵥ x = ∑ t, x t • V[n] (vs.getD t []) := by
  funext z
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, decMat_colsOf]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- **The range of the matrix of listed columns is their span.** -/
theorem range_colsOf {n m : ℕ} {vs : List FVec} (hm : m = vs.length) :
    LinearMap.range (M[n, m] colsOf n vs).mulVecLin = spanVecs (decFp p) n vs := by
  rw [Matrix.range_mulVecLin, spanVecs]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨vs[(t : ℕ)]'(by omega), List.getElem_mem _, ?_⟩
    rw [colsOf_col, List.getD_eq_getElem _ _ (by omega)]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨⟨t, by omega⟩, by rw [colsOf_col, List.getD_eq_getElem _ _ ht]⟩

theorem decVec_solN (n m : ℕ) (A : FMat) (v : FVec) :
    (V[m] (solN p n m A v)) = V[m] ((FpLA.solve p n m A v).getD []) := by
  unfold solN
  rw [FpLA.decVec_toFVec, ← FpLA.decVec_vecN]

/-- **A solvable system is solved by `solN`.** -/
theorem solN_spec [Fact p.Prime] {n m : ℕ} {A : FMat} {v : FVec} (h : ∃ x, (M[n, m] A) *ᵥ x = V[n] v) :
    (M[n, m] A) *ᵥ (V[m] (solN p n m A v)) = V[n] v := by
  rw [decVec_solN]
  rcases hs : FpLA.solve p n m A v with _ | x
  · exact absurd hs ((FpLA.solve_eq_none_iff n m A v).not.2 (not_not.2 h))
  · exact (FpLA.solve_some hs).1

theorem solN_wf [Fact p.Prime] (n m : ℕ) (A : FMat) (v : FVec) : WellFormedVec p 1 m (solN p n m A v) :=
  FpLA.wellFormed_toFVec (FpLA.length_vecN _ _) (FpLA.bnd_vecN _ _)

/-- **The matrix of a listed kernel basis is injective.** -/
theorem colsOf_kernel_inj [Fact p.Prime] (n n' : ℕ) (A : FMat) {e : ℕ}
    (he : e = (FpLA.kernel p n' n A).length) :
    Function.Injective (M[n, e] colsOf n (FpLA.kernel p n' n A)).mulVec := by
  subst he
  have hli := FpLA.kernel_linearIndependent (p := p) n' n A
  intro x y hxy
  rw [← sub_eq_zero]
  have h0 : (M[n, (FpLA.kernel p n' n A).length] colsOf n (FpLA.kernel p n' n A)) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [colsOf_mulVec] at h0
  funext t
  refine Fintype.linearIndependent_iff.1 hli (x - y) ?_ t
  rw [← h0]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [List.getD_eq_getElem _ _ t.2]
  rfl

end Lists

/-! ### The restriction of a representation to an invariant subspace -/

section Restr

variable {K : Type*} [Field K] {G : Type*} [Group G] {n e : ℕ}
  (Bm : Matrix (Fin n) (Fin e) K) (Kz : G →* Matrix (Fin n) (Fin n) K)

theorem mul_cancel_of_inj (hinj : Function.Injective Bm.mulVec) {Y Y' : Matrix (Fin e) (Fin e) K}
    (h : Bm * Y = Bm * Y') : Y = Y' := by
  ext r c
  have := congrArg (fun M => M *ᵥ Pi.single c 1) h
  simp only [← Matrix.mulVec_mulVec] at this
  have := hinj this
  have := congrFun this r
  simpa [Matrix.mulVec_single_one] using this

variable (hinv : ∀ (g : G) (c : Fin e), ∃ w, Bm *ᵥ w = Kz g *ᵥ (Bm *ᵥ Pi.single c 1))

/-- The matrix on the subspace: column `c` is the coordinate vector of `Kz g (Bm e_c)`. -/
noncomputable def restrMat (g : G) : Matrix (Fin e) (Fin e) K :=
  Matrix.of fun r c => Classical.choose (hinv g c) r

theorem mul_restrMat (g : G) : Bm * restrMat Bm Kz hinv g = Kz g * Bm := by
  ext r c
  have h := Classical.choose_spec (hinv g c)
  have e1 : (Bm * restrMat Bm Kz hinv g) r c = (Bm *ᵥ Classical.choose (hinv g c)) r := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, restrMat, Matrix.of_apply]
  rw [e1, h, Matrix.mulVec_single_one]
  simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply]

variable (hinj : Function.Injective Bm.mulVec)

/-- **The restriction of `Kz` to the subspace spanned by the columns of `Bm`.** -/
noncomputable def restrHom : G →* Matrix (Fin e) (Fin e) K where
  toFun := restrMat Bm Kz hinv
  map_one' := mul_cancel_of_inj Bm hinj (by rw [mul_restrMat, map_one, Matrix.one_mul,
    Matrix.mul_one])
  map_mul' g h := mul_cancel_of_inj Bm hinj (by
    rw [mul_restrMat, ← Matrix.mul_assoc, mul_restrMat, Matrix.mul_assoc, mul_restrMat,
      ← Matrix.mul_assoc, map_mul])

theorem mul_restrHom (g : G) : Bm * restrHom Bm Kz hinv hinj g = Kz g * Bm :=
  mul_restrMat Bm Kz hinv g

theorem restrHom_unique {g : G} {Y : Matrix (Fin e) (Fin e) K} (hY : Bm * Y = Kz g * Bm) :
    Y = restrHom Bm Kz hinv hinj g :=
  mul_cancel_of_inj Bm hinj (by rw [hY, mul_restrHom])

end Restr

end GroupIso.W16Jz
