import GroupIso.Classical.W4SqR.BaseChange
import GroupIso.Classical.P6bC2Sq.SpGen
import GroupIso.Classical.P6bC2Sq.SpForm
import GroupIso.Classical.Tools

/-!
# The Siegel Levi of the symplectic tensor square

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.sp_square_commutant_le_of_cited` (`family:sp-square`). In a symplectic basis `V = E ⊕ E^*` (`SpCoords`: coordinate matrices `Q_a`, `Q_b` of
`E`, `E^*` with left inverses `P_a`, `P_b` and `J = P_aᵀ P_b + P_bᵀ P_a` in characteristic 2):

* `spLevi`: the Siegel Levi `GL(m, K) → Sp(J)`, `g ↦ Q_a g P_a + Q_b g^{-t} P_b`.
* `sp_levi_proj_mem`: the three tensor-grade projectors `X ↦ A X Aᵀ`, `X ↦ A X Bᵀ + B X Aᵀ`,
  `X ↦ B X Bᵀ` (`A = Q_a P_a`, `B = Q_b P_b`) lie in the enveloping algebra of `Sp(J)` on `T`,
  given the composition-disjointness of the Levi components (`LeviSquareDisjoint`, from
  [SteinbergLectures, Thms 41, 43]), by `family_joint_enveloping_splitting`.

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix

section Coords

variable {K : Type} [Field K] {n m : ℕ}

/-- Coordinates of a symplectic basis `V = E ⊕ E^*` in characteristic 2. -/
structure SpCoords (J : Matrix (Fin n) (Fin n) K) (m : ℕ) where
  Qa : Matrix (Fin n) (Fin m) K
  Pa : Matrix (Fin m) (Fin n) K
  Qb : Matrix (Fin n) (Fin m) K
  Pb : Matrix (Fin m) (Fin n) K
  ha : Pa * Qa = 1
  hb : Pb * Qb = 1
  hab : Pa * Qb = 0
  hba : Pb * Qa = 0
  hsum : Qa * Pa + Qb * Pb = 1
  hJ : J = Paᵀ * Pb + Pbᵀ * Pa

/-- The swap `E ↔ E^*` of symplectic coordinates. -/
def SpCoords.swap {J : Matrix (Fin n) (Fin n) K} (X : SpCoords J m) : SpCoords J m where
  Qa := X.Qb
  Pa := X.Pb
  Qb := X.Qa
  Pb := X.Pa
  ha := X.hb
  hb := X.ha
  hab := X.hba
  hba := X.hab
  hsum := by rw [add_comm]; exact X.hsum
  hJ := by rw [add_comm]; exact X.hJ

theorem exists_spCoords [CharP K 2] {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hJ : (ClForm.symplectic J).Valid) : Nonempty (SpCoords J m) := by
  obtain ⟨hJt, hJd, hJu⟩ := hJ
  obtain ⟨m', Q, Q', hm', hQQ', hQ'Q, hQJ⟩ := P6Sym.exists_sympl_change J hJt hJd hJu
  obtain rfl : m' = m := by omega
  have e1 : ∀ x y, (Q' * Q) x y = (1 : Matrix (Fin m' ⊕ Fin m') (Fin m' ⊕ Fin m') K) x y :=
    fun x y => by rw [hQ'Q]
  have e2 : ∀ i j, (Q * Q') i j = (1 : Matrix (Fin (2 * m')) (Fin (2 * m')) K) i j :=
    fun i j => by rw [hQQ']
  have hJ' : J = Q'ᵀ * P6Sym.J0 m' * Q' := by
    rw [← hQJ]
    simp only [← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQ', Matrix.transpose_one,
      Matrix.one_mul]
    rw [Matrix.mul_assoc, hQQ', Matrix.mul_one]
  refine ⟨⟨Matrix.of fun i k => Q i (Sum.inl k), Matrix.of fun k i => Q' (Sum.inl k) i,
    Matrix.of fun i k => Q i (Sum.inr k), Matrix.of fun k i => Q' (Sum.inr k) i, ?_, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · ext k l; have := e1 (Sum.inl k) (Sum.inl l)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] using this
  · ext k l; have := e1 (Sum.inr k) (Sum.inr l)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] using this
  · ext k l; have := e1 (Sum.inl k) (Sum.inr l)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] using this
  · ext k l; have := e1 (Sum.inr k) (Sum.inl l)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] using this
  · ext i j; have := e2 i j
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply] using this
  · ext i j
    rw [hJ']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, P6Sym.J0,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.of_apply]
    simp only [mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, CharTwo.neg_eq]
    rw [add_comm]

end Coords

section Levi

variable {K : Type} [Field K] {n m : ℕ} {J : Matrix (Fin n) (Fin n) K} (X : SpCoords J m)

/-- The Siegel Levi matrix `Q_a g P_a + Q_b g^{-t} P_b`. -/
noncomputable def spLeviMat (g : GL (Fin m) K) : Matrix (Fin n) (Fin n) K :=
  X.Qa * (g : Matrix (Fin m) (Fin m) K) * X.Pa +
    X.Qb * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * X.Pb

theorem spLeviMat_mul (g h : GL (Fin m) K) :
    spLeviMat X g * spLeviMat X h = spLeviMat X (g * h) := by
  have e1 : ((g * h)⁻¹ : GL (Fin m) K) = h⁻¹ * g⁻¹ := mul_inv_rev g h
  simp only [spLeviMat, e1, Units.val_mul, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add]
  have t : ∀ {Q₁ Q₂ : Matrix (Fin n) (Fin m) K} {P₁ P₂ : Matrix (Fin m) (Fin n) K}
      (M N : Matrix (Fin m) (Fin m) K), Q₁ * M * P₁ * (Q₂ * N * P₂) = Q₁ * M * (P₁ * Q₂) * N * P₂ :=
    fun M N => by simp only [Matrix.mul_assoc]
  rw [t, t, t, t, X.ha, X.hb, X.hab, X.hba]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_assoc]

theorem spLeviMat_one : spLeviMat X 1 = 1 := by
  simp only [spLeviMat, inv_one, Units.val_one, Matrix.transpose_one, Matrix.mul_one, X.hsum]

/-- The Siegel Levi `GL(m, K) → GL(n, K)`. -/
noncomputable def spLeviGL : GL (Fin m) K →* GL (Fin n) K where
  toFun g := ⟨spLeviMat X g, spLeviMat X g⁻¹, by rw [spLeviMat_mul, mul_inv_cancel, spLeviMat_one],
    by rw [spLeviMat_mul, inv_mul_cancel, spLeviMat_one]⟩
  map_one' := Units.ext (spLeviMat_one X)
  map_mul' g h := Units.ext (spLeviMat_mul X g h).symm

theorem spLeviMat_mem (g : GL (Fin m) K) : spLeviGL X g ∈ spG J := by
  rw [P6Sym.mem_spG_iff]
  show (spLeviMat X g)ᵀ * J * spLeviMat X g = J
  have hJL : J * spLeviMat X g = X.Paᵀ * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * X.Pb +
      X.Pbᵀ * (g : Matrix (Fin m) (Fin m) K) * X.Pa := by
    have h : (X.Paᵀ * X.Pb + X.Pbᵀ * X.Pa) * spLeviMat X g =
        X.Paᵀ * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * X.Pb +
          X.Pbᵀ * (g : Matrix (Fin m) (Fin m) K) * X.Pa := by
      simp only [spLeviMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc X.Pb, ← Matrix.mul_assoc X.Pa, X.ha, X.hb, X.hab, X.hba,
        Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
      rw [add_comm]
    rwa [← X.hJ] at h
  rw [Matrix.mul_assoc, hJL]
  simp only [spLeviMat, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hT : ∀ {P₁ P₂ : Matrix (Fin m) (Fin n) K} {Q₁ : Matrix (Fin n) (Fin m) K}, P₂ * Q₁ = 0 →
      ∀ (M N : Matrix (Fin m) (Fin m) K) (R : Matrix (Fin m) (Fin n) K),
      P₁ᵀ * (M * (Q₁ᵀ * (P₂ᵀ * (N * R)))) = 0 := by
    intro P₁ P₂ Q₁ h M N R
    rw [← Matrix.mul_assoc Q₁ᵀ, ← Matrix.transpose_mul, h]; simp
  have hO : ∀ {P₁ P₂ : Matrix (Fin m) (Fin n) K} {Q₁ : Matrix (Fin n) (Fin m) K}, P₂ * Q₁ = 1 →
      ∀ (M N : Matrix (Fin m) (Fin m) K) (R : Matrix (Fin m) (Fin n) K),
      P₁ᵀ * (M * (Q₁ᵀ * (P₂ᵀ * (N * R)))) = P₁ᵀ * (M * N * R) := by
    intro P₁ P₂ Q₁ h M N R
    rw [← Matrix.mul_assoc Q₁ᵀ, ← Matrix.transpose_mul, h]; simp [Matrix.mul_assoc]
  rw [hO X.ha, hT X.hba, hT X.hab, hO X.hb]
  rw [← Units.val_mul, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.transpose_one, Matrix.one_mul]
  simp only [zero_add, add_zero, Matrix.one_mul]
  exact X.hJ.symm

theorem spLeviMat_Qa (g : GL (Fin m) K) :
    spLeviMat X g * X.Qa = X.Qa * (g : Matrix (Fin m) (Fin m) K) := by
  simp only [spLeviMat, Matrix.add_mul, Matrix.mul_assoc, X.ha, X.hba, Matrix.mul_one,
    Matrix.mul_zero, add_zero]

theorem spLeviMat_Qb (g : GL (Fin m) K) :
    spLeviMat X g * X.Qb = X.Qb * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ := by
  simp only [spLeviMat, Matrix.add_mul, Matrix.mul_assoc, X.hb, X.hab, Matrix.mul_one,
    Matrix.mul_zero, zero_add]

end Levi

section Proj

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
  {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (X : SpCoords J m)

omit [Fintype K] [CharP K 2] in
@[simp] theorem biMap_zero_l {a b c d : ℕ} (R : Matrix (Fin c) (Fin d) K) :
    biMap (0 : Matrix (Fin a) (Fin b) K) R = 0 := LinearMap.ext fun X => by simp

omit [Fintype K] [CharP K 2] in
@[simp] theorem biMap_zero_r {a b c d : ℕ} (P : Matrix (Fin a) (Fin b) K) :
    biMap P (0 : Matrix (Fin c) (Fin d) K) = 0 := LinearMap.ext fun X => by simp

/-- The weights of the blocks `E`, `E^*`. -/
def wt2 : Fin 2 → ℤ
  | 0 => 1
  | 1 => -1

/-- **The Siegel-Levi projectors lie in the enveloping algebra** (`family:sp-square`): given
the composition-disjointness of the Levi components (the conclusion of
`Cited.steinberg_leviSquare_disjoint` for `GL(m, K)` and `c = 0`), the three tensor-grade projectors
of `T` lie in `Span_K{g ⊗ g : g ∈ Sp(J)}`, by `family_joint_enveloping_splitting` for the finite
Levi. -/
theorem sp_levi_proj_mem
    (hL : CompDisjoint (matRep (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (matRep ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤
        (Cited.matPairRep ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤) :
    biMap (X.Qa * X.Pa) (X.Qa * X.Pa) ∈ envAlg (sqRep (spG J)) ∧
      biMap (X.Qa * X.Pa) (X.Qb * X.Pb) + biMap (X.Qb * X.Pb) (X.Qa * X.Pa) ∈
        envAlg (sqRep (spG J)) ∧
      biMap (X.Qb * X.Pb) (X.Qb * X.Pb) ∈ envAlg (sqRep (spG J)) := by
  classical
  obtain ⟨ax1, ax2, ax3, ax4⟩ := hL
  rw [matPairRep_eq_rectRep, matPairRep_eq_rectRep] at ax2 ax3 ax4
  let _ := ax1
  set H := (⊤ : Subgroup (GL (Fin m) K))
  let ψ : H →* spG J :=
    { toFun := fun g => ⟨spLeviGL X g, spLeviMat_mem X g⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun g h => Subtype.ext (map_mul _ _ _) }
  set ρ : Representation K H (Matrix (Fin (2 * m)) (Fin (2 * m)) K) := (sqRep (spG J)).comp ψ
    with hρdef
  set M : H → Matrix (Fin (2 * m)) (Fin (2 * m)) K := fun h => spLeviMat X h with hMdef
  have hρ : ∀ g Y, ρ g Y = M g * Y * (M g)ᵀ := fun _ _ => rfl
  set E : H →* GL (Fin m) K := H.subtype
  set F : H →* GL (Fin m) K := (twistDualHom 2 m 0 true).comp H.subtype with hF
  have hRa : ∀ h, M (MonoidHom.id H h) * X.Qa =
      X.Qa * ((E h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun h => spLeviMat_Qa X _
  have hRb : ∀ h, M (MonoidHom.id H h) * X.Qb =
      X.Qb * ((F h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun h => by
    rw [hF, MonoidHom.comp_apply, twistDualHom_zero_true_coe]
    exact spLeviMat_Qb X _
  have fAA_AB := block_compDisjoint ρ M hρ (MonoidHom.id H) X.ha X.ha X.ha X.hb E E E F hRa hRa
    hRa hRb ax2
  have fAA_BA := block_compDisjoint ρ M hρ (MonoidHom.id H) X.ha X.ha X.hb X.ha E E F E hRa hRa
    hRb hRa (rectRep_transpose_right _ _ ax2)
  have fAA_BB := block_compDisjoint ρ M hρ (MonoidHom.id H) X.ha X.ha X.hb X.hb E E F F hRa hRa
    hRb hRb ax3
  have fAB_BB := block_compDisjoint ρ M hρ (MonoidHom.id H) X.ha X.hb X.hb X.hb E F F F hRa hRb
    hRb hRb ax4
  have fBA_BB := block_compDisjoint ρ M hρ (MonoidHom.id H) X.hb X.ha X.hb X.hb F E F F hRb hRa
    hRb hRb (rectRep_transpose_left _ _ ax4)
  -- the block family
  set A := X.Qa * X.Pa with hA
  set B := X.Qb * X.Pb with hB
  have hAA : A * A = A := by
    rw [hA, show X.Qa * X.Pa * (X.Qa * X.Pa) = X.Qa * (X.Pa * X.Qa) * X.Pa by
      simp only [Matrix.mul_assoc], X.ha, Matrix.mul_one]
  have hBB : B * B = B := by
    rw [hB, show X.Qb * X.Pb * (X.Qb * X.Pb) = X.Qb * (X.Pb * X.Qb) * X.Pb by
      simp only [Matrix.mul_assoc], X.hb, Matrix.mul_one]
  have hAB : A * B = 0 := by
    rw [hA, hB, show X.Qa * X.Pa * (X.Qb * X.Pb) = X.Qa * (X.Pa * X.Qb) * X.Pb by
      simp only [Matrix.mul_assoc], X.hab]; simp
  have hBA : B * A = 0 := by
    rw [hA, hB, show X.Qb * X.Pb * (X.Qa * X.Pa) = X.Qb * (X.Pb * X.Qa) * X.Pa by
      simp only [Matrix.mul_assoc], X.hba]; simp
  have hMA : ∀ h, M h * A = A * M h := fun h => by
    simp only [hMdef, hA, spLeviMat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc X.Pa, ← Matrix.mul_assoc X.Pb, X.ha, X.hba, X.hab,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hMB : ∀ h, M h * B = B * M h := fun h => by
    simp only [hMdef, hB, spLeviMat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc X.Pa, ← Matrix.mul_assoc X.Pb, X.hb, X.hba, X.hab,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add]
  set Pm : Fin 2 → Matrix (Fin (2 * m)) (Fin (2 * m)) K := ![A, B] with hPm_def
  set e : Fin 2 × Fin 2 → Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
    fun b => biMap (Pm b.1) (Pm b.2) with he_def
  have hPm : ∀ i j, Pm i * Pm j = if i = j then Pm i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Pm, hAA, hAB, hBA, hBB]
  have horth : ∀ b b', e b * e b' = if b = b' then e b else 0 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [he_def, Module.End.mul_eq_comp, biMap_mul, hPm, Prod.mk.injEq]
    by_cases h : i = i' <;> by_cases h' : j = j' <;> simp [h, h', biMap_zero_l, biMap_zero_r]
  have hcomm : ∀ g i, M g * Pm i = Pm i * M g := by
    intro g i
    fin_cases i
    · exact hMA g
    · exact hMB g
  have he : ∀ b g Y, e b (ρ g Y) = ρ g (e b Y) := by
    rintro ⟨i, j⟩ g Y
    simp only [he_def, biMap_apply, hρ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm g i, Matrix.mul_assoc _ _ (Pm j)ᵀ,
      ← Matrix.transpose_mul, ← hcomm g j, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hsumPm : ∑ i, Pm i = 1 := by
    rw [Fin.sum_univ_two]; simpa [Pm] using X.hsum
  have hall : ∀ Y, (∑ b, e b) Y = Y := by
    intro Y
    rw [LinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [he_def, biMap_apply]
    have : (∑ i, ∑ j, Pm i * Y * (Pm j)ᵀ) = (∑ i, Pm i) * Y * (∑ j, Pm j)ᵀ := by
      simp only [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    rw [this, hsumPm, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have pairAll : ∀ b b', wt2 b.1 + wt2 b.2 ≠ wt2 b'.1 + wt2 b'.2 →
      CompDisjoint ρ (LinearMap.range (e b)) ρ (LinearMap.range (e b')) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hw
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      try exact (hw (by decide)).elim
    exacts [fAA_AB, fAA_BA, fAA_BB, compDisjoint_symm fAA_AB, fAB_BB, compDisjoint_symm fAA_BA,
      fBA_BB, compDisjoint_symm fAA_BB, compDisjoint_symm fAB_BB, compDisjoint_symm fBA_BB]
  have key : ∀ g : ℤ, CompDisjoint ρ
      (LinearMap.range (∑ b ∈ Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = g),
        e b)) ρ
      (LinearMap.ker (∑ b ∈ Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = g),
        e b)) := by
    intro g
    set S := Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = g)
    refine compDisjoint_mono_right (U₁ := LinearMap.ker (∑ b ∈ S, e b))
      (U' := LinearMap.range (∑ b ∈ Sᶜ, e b)) ?_
      (compDisjoint_sum_idem e e horth horth he he S Sᶜ fun b hb b' hb' => pairAll b b' ?_)
    · intro Y hY
      refine ⟨Y, ?_⟩
      have h1 := hall Y
      rw [← Finset.sum_add_sum_compl S, LinearMap.add_apply, LinearMap.mem_ker.1 hY,
        zero_add] at h1
      exact h1
    · simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
      rw [hb]; exact Ne.symm hb'
  -- the splitting
  have hfinH : Finite H := inferInstance
  have hle : envAlg ρ ≤ envAlg (sqRep (spG J)) :=
    Submodule.span_mono (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)
  have split : ∀ Pr : Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K), IsIdempotentElem Pr →
      (∀ g : H, ρ g * Pr = Pr * ρ g) →
      CompDisjoint ρ (LinearMap.range Pr) ρ (LinearMap.ker Pr) → Pr ∈ envAlg (sqRep (spG J)) := by
    intro Pr hid hc hd
    have hinvR : ∀ g, ∀ x ∈ LinearMap.range Pr, ρ g x ∈ LinearMap.range Pr := by
      rintro g _ ⟨y, rfl⟩
      exact ⟨ρ g y, LinearMap.congr_fun (hc g).symm y⟩
    have hinvK : ∀ g, ∀ x ∈ LinearMap.ker Pr, ρ g x ∈ LinearMap.ker Pr := by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := LinearMap.congr_fun (hc g) x
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, hx, map_zero] at this
      exact this.symm
    obtain ⟨h1, -, -⟩ := family_joint_enveloping_splitting ρ _ _ hinvR hinvK
      (LinearMap.IsIdempotentElem.isCompl hid) hd
    rw [← Submodule.projection, ← LinearMap.IsIdempotentElem.eq_projection hid] at h1
    exact hle h1
  have hidem : ∀ S : Finset (Fin 2 × Fin 2), IsIdempotentElem (∑ b ∈ S, e b) := by
    intro S
    rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single b (fun b' _ hb' => by simp [horth, Ne.symm hb'])
      (fun h => absurd hb h), horth]
    simp
  have hcommS : ∀ (S : Finset (Fin 2 × Fin 2)) (g : H),
      ρ g * (∑ b ∈ S, e b) = (∑ b ∈ S, e b) * ρ g := by
    intro S g
    refine LinearMap.ext fun Y => ?_
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, he]
  have hS2 : biMap A A = ∑ b ∈ Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = 2),
      e b := by
    rw [show Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = 2) = {(0, 0)} by
      decide]
    simp [he_def, Pm]
  have hS0 : biMap A B + biMap B A =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = 0), e b := by
    rw [show Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = 0) =
      {(0, 1), (1, 0)} by decide]
    simp [he_def, Pm]
  have hSm2 : biMap B B =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = -2), e b := by
    rw [show Finset.univ.filter (fun b : Fin 2 × Fin 2 => wt2 b.1 + wt2 b.2 = -2) = {(1, 1)} by
      decide]
    simp [he_def, Pm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS2]; exact split _ (hidem _) (hcommS _) (key 2)
  · rw [hS0]; exact split _ (hidem _) (hcommS _) (key 0)
  · rw [hSm2]; exact split _ (hidem _) (hcommS _) (key (-2))

end Proj

end GroupIso.W4SqR
