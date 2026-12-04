import GroupIso.Classical.W6CubH1.OddVec

/-!
# Maps between twisted natural modules of `SL_m(K)` (wave 6, key `CubH1`)

Helper for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`: "The possible
maps into `T_d` have exactly one factor that is a twist of `A` or its dual, which must be the
matching `A^{[a]}`"), namespace `GroupIso.W6CubH1`. A matrix `M` with `M A^{[a]} = A^{[b]} M` for
every `A ∈ SL_m(K)`, `m ≥ 2`, is a scalar `μ`, and `μ = 0` unless the twists agree on `K`
(`twist_schur`): compare with the elementary transvections `1 + λ E_{ij}`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

/-- The elementary transvection `1 + c E_{ij}` as an element of `GL(m, K)`. -/
noncomputable def trv (i j : Fin m) (hij : i ≠ j) (c : K) : GL (Fin m) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j c)
    (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact one_ne_zero)

omit [CharP K 2] in
theorem trv_coe (i j : Fin m) (hij : i ≠ j) (c : K) :
    ((trv i j hij c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Matrix.transvection i j c := rfl

omit [CharP K 2] in
theorem trv_mem_sl (i j : Fin m) (hij : i ≠ j) (c : K) : trv i j hij c ∈ slG K m := by
  change Matrix.GeneralLinearGroup.det (trv i j hij c) = 1
  ext
  simp [trv_coe, Matrix.det_transvection_of_ne _ _ hij]

theorem tw_trv (a : ℕ) (i j : Fin m) (hij : i ≠ j) (c : K) :
    tw a (trv i j hij c) = Matrix.transvection i j (iterateFrobenius K 2 a c) := by
  ext k l
  simp only [tw, twistHom, Matrix.GeneralLinearGroup.map_apply, trv_coe, Matrix.transvection,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp_all

/-- **Schur's lemma for twisted natural modules of `SL_m(K)`**. -/
theorem twist_schur (hm : 2 ≤ m) (M : Matrix (Fin m) (Fin m) K) (a b : ℕ)
    (hM : ∀ A : GL (Fin m) K, A ∈ slG K m → M * tw a A = tw b A * M) :
    ∃ μ : K, M = μ • 1 ∧ (μ ≠ 0 → ∀ x : K, iterateFrobenius K 2 a x =
      iterateFrobenius K 2 b x) := by
  classical
  have key : ∀ (i j : Fin m) (hij : i ≠ j) (c : K),
      M * Matrix.transvection i j (iterateFrobenius K 2 a c) =
        Matrix.transvection i j (iterateFrobenius K 2 b c) * M := by
    intro i j hij c
    have := hM _ (trv_mem_sl i j hij c)
    rwa [tw_trv, tw_trv] at this
  -- `M` commutes with `E_ij`
  have hcomm : ∀ i j : Fin m, i ≠ j → M * Matrix.single i j 1 = Matrix.single i j 1 * M := by
    intro i j hij
    have := key i j hij 1
    simp only [map_one, Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul] at this
    exact add_left_cancel this
  have hent : ∀ i j : Fin m, i ≠ j → ∀ k, M k i = if k = i then M j j else 0 := by
    intro i j hij k
    have := congrFun (congrFun (hcomm i j hij) k) j
    rw [Matrix.mul_single_apply_same, mul_one] at this
    rw [this]
    by_cases hk : k = i
    · subst hk
      rw [Matrix.single_mul_apply_same, one_mul, iteT rfl]
    · rw [Matrix.single_mul_apply_of_ne (h := hk), iteF hk]
  have hdiag : ∀ p q : Fin m, M p p = M q q := by
    intro p q
    by_cases hpq : p = q
    · rw [hpq]
    · have := hent p q hpq p
      rwa [iteT rfl] at this
  have i0 : Fin m := ⟨0, by omega⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, j0 ≠ i0 :=
    ⟨if (i0 : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      intro h
      have := congrArg Fin.val h
      split_ifs at this with h0 <;> simp_all⟩
  have hM1 : M = M i0 i0 • 1 := by
    ext k l
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ l := by
      by_cases h : l = i0
      · exact ⟨j0, h ▸ hj0⟩
      · exact ⟨i0, Ne.symm h⟩
    rw [hent l j (Ne.symm hj) k, hdiag j i0]
    simp [Matrix.one_apply]
  refine ⟨M i0 i0, hM1, fun hμ x => ?_⟩
  have := congrFun (congrFun (key j0 i0 hj0 x) j0) i0
  rw [hM1] at this
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
    Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul,
    iteF hj0] at this
  simpa [hμ] using this

end GroupIso.W6CubH1
