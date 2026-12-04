import GroupIso.Classical.W4SqR.UCoords
import GroupIso.Classical.W4SqR.SpSquare

/-!
# The Levi grades of the unitary tensor square

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.su_square_contains_sl` (`family:su-square`).
In hyperbolic coordinates `V = E ⊕ E' ⊕ Z` (`UCoords`) the group `L = GL(m, K) × U_1`
(`U_1 = {λ : λ σ(λ) = 1}`) acts on `V` by `diag(g, g^{\bar *}, λ)` (`leviU`, inside `U(σ, H)`); when
`σ = Frob^c`, `E' = E^{\bar *}` is the twisted dual `twistDualHom 2 m c true`.

* `u_class_proj_mem`: the projector of `T = V ⊗ V` onto each class of blocks `E_i ⊗ E_j` with the
  same `(#E - #E', #Z)` lies in `Span_K{g ⊗ g : g ∈ U(σ, H)}`, by
  `family_joint_enveloping_splitting` for the finite group `L`: blocks with different `#Z` are separated by the central element `(1, λ)`,
  `λ ≠ 1` (acting by `λ^{#Z}`), and blocks with the same `#Z` by the composition-disjointness of the
  Levi components (`LeviSquareDisjoint`, from [SteinbergLectures, Thms 41, 43]): `E ⊗ E`,
  `E ⊗ E'`, `E' ⊗ E'` for `#Z = 0`, and `E ⊗ Z ≅ E` against `E' ⊗ Z ≅ E'` for `#Z = 1`
  (the Levi projections of `family:su-square`; for odd `n` the Levi is
  `GL(m, K) × U_1` and the central character of `U_1` separates the `Z`-components).
* `u_torus_mem`: hence `ρ(diag(α, β, γ)) = Σ α^{#E} β^{#E'} γ^{#Z} Π_{class}` lies there for all
  `α, β, γ ∈ K`.

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix Polynomial

section Scalar

variable {k G W W' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup W']
  [Module k W']

/-- **Separation by a scalar element**: an element acting by distinct scalars on `U`, `U'`. -/
theorem compDisjoint_of_scalar (ρ : Representation k G W) (ρ' : Representation k G W')
    (U : Submodule k W) (U' : Submodule k W') (z : G) (a b : k) (hab : a ≠ b)
    (hU : ∀ x ∈ U, ρ z x = a • x) (hU' : ∀ y ∈ U', ρ' z y = b • y) : CompDisjoint ρ U ρ' U' :=
  compDisjoint_of_coprime_aeval ρ ρ' U U' z (X - C a) (X - C b)
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit)
    (fun x hx => by simp [hU x hx]) (fun y hy => by simp [hU' y hy])

end Scalar

section Levi

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n m r : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K}

/-- The norm-one units `U_1 = {λ : λ σ(λ) = 1}`. -/
def normOne (σ : K ≃+* K) : Subgroup Kˣ := (MonoidHom.id Kˣ * Units.map (σ : K →* K)).ker

omit [Fintype K] [CharP K 2] in
theorem mem_normOne {u : Kˣ} : u ∈ normOne σ ↔ (u : K) * σ u = 1 := by
  rw [normOne, MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- The scalar action of `U_1` on `Z`. -/
noncomputable def rZ (σ : K ≃+* K) (r m : ℕ) : GL (Fin m) K × normOne σ →* GL (Fin r) K :=
  (Units.map (Matrix.scalar (Fin r) : K →+* Matrix (Fin r) (Fin r) K).toMonoidHom).comp
    ((normOne σ).subtype.comp (MonoidHom.snd _ _))

omit [Fintype K] [CharP K 2] in
theorem rZ_coe (h : GL (Fin m) K × normOne σ) :
    ((rZ σ r m h : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) =
      ((h.2 : Kˣ) : K) • (1 : Matrix (Fin r) (Fin r) K) := by
  simp [rZ, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

omit [Fintype K] in
theorem twist_coe {c : ℕ} (hσ : ∀ x, σ x = x ^ 2 ^ c) (g : GL (Fin m) K) :
    ((twistDualHom 2 m c true g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      ct σ ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply]
  change ((((twistHom 2 m c g)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ = _
  rw [← map_inv]
  change ((((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map (iterateFrobenius K 2 c))ᵀ = _
  ext i j
  simp [ct, hσ, iterateFrobenius_def]

variable (X : UCoords σ H m r)

/-- The Levi matrix `diag(g, g^{\bar *}, λ)`. -/
noncomputable def uLeviMat (c : ℕ) (h : GL (Fin m) K × normOne σ) : Matrix (Fin n) (Fin n) K :=
  X.blk ((h.1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    ((twistDualHom 2 m c true h.1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    ((rZ σ r m h : GL (Fin r) K) : Matrix (Fin r) (Fin r) K)

omit [Fintype K] in
theorem uLeviMat_mul (c : ℕ) (h h' : GL (Fin m) K × normOne σ) :
    uLeviMat X c h * uLeviMat X c h' = uLeviMat X c (h * h') := by
  simp only [uLeviMat, X.blk_mul, Prod.fst_mul, map_mul, Units.val_mul]

omit [Fintype K] in
theorem uLeviMat_one (c : ℕ) : uLeviMat X c 1 = 1 := by
  simp only [uLeviMat, Prod.fst_one, map_one, Units.val_one, X.blk_one]

omit [Fintype K] in
theorem uLeviMat_unitary {c : ℕ} (hσ : ∀ x, σ x = x ^ 2 ^ c) (hσ2 : ∀ x, σ (σ x) = x)
    (h : GL (Fin m) K × normOne σ) : ct σ (uLeviMat X c h) * H * uLeviMat X c h = H := by
  refine X.blk_unitary ?_ ?_ ?_
  · rw [twist_coe hσ, ← ct_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, ct_one]
  · rw [twist_coe hσ, ct_ct σ hσ2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · rw [rZ_coe, ct_smul, ct_one, smul_mul_smul_comm, Matrix.one_mul, mul_comm,
      mem_normOne.1 h.2.2, one_smul]

/-- The Levi `GL(m, K) × U_1 → U(σ, H)`. -/
noncomputable def leviU (c : ℕ) (hσ : ∀ x, σ x = x ^ 2 ^ c) (hσ2 : ∀ x, σ (σ x) = x)
    (hdet : IsUnit H.det) : GL (Fin m) K × normOne σ →* uG σ H where
  toFun h := mkU hdet (uLeviMat X c h) (uLeviMat_unitary X hσ hσ2 h)
  map_one' := Subtype.ext (Units.ext (uLeviMat_one X c))
  map_mul' h h' := Subtype.ext (Units.ext (uLeviMat_mul X c h h').symm)

end Levi

section Proj

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n m r : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K} (X : UCoords σ H m r)

/-- The weights `#E - #E'` of the blocks `E`, `E'`, `Z`. -/
def wE : Fin 3 → ℤ := ![1, -1, 0]

/-- The weights `#Z` of the blocks `E`, `E'`, `Z`. -/
def wZ : Fin 3 → ℕ := ![0, 0, 1]

/-- The class `(#E - #E', #Z)` of the block `E_i ⊗ E_j`. -/
def ukey (b : Fin 3 × Fin 3) : ℤ × ℕ := (wE b.1 + wE b.2, wZ b.1 + wZ b.2)

/-- The block idempotents `Q_a P_a`, `Q_b P_b`, `Q_z P_z`. -/
def UCoords.pm : Fin 3 → Matrix (Fin n) (Fin n) K := ![X.Qa * X.Pa, X.Qb * X.Pb, X.Qz * X.Pz]

omit [Fintype K] [CharP K 2] in
theorem UCoords.pm_mul (i j : Fin 3) : X.pm i * X.pm j = if i = j then X.pm i else 0 := by
  have t : ∀ {a b : ℕ} (Q₁ : Matrix (Fin n) (Fin a) K) (P₁ : Matrix (Fin a) (Fin n) K)
      (Q₂ : Matrix (Fin n) (Fin b) K) (P₂ : Matrix (Fin b) (Fin n) K),
      Q₁ * P₁ * (Q₂ * P₂) = Q₁ * (P₁ * Q₂) * P₂ := fun _ _ _ _ => by simp only [Matrix.mul_assoc]
  fin_cases i <;> fin_cases j <;>
    simp [UCoords.pm, t, X.haa, X.hbb, X.hzz, X.hab, X.hba, X.haz, X.hza, X.hbz, X.hzb]

omit [Fintype K] [CharP K 2] in
theorem UCoords.pm_sum : ∑ i, X.pm i = 1 := by
  rw [Fin.sum_univ_three]; exact X.hsum

omit [Fintype K] [CharP K 2] in
theorem UCoords.blk_pm (a b : Matrix (Fin m) (Fin m) K) (z : Matrix (Fin r) (Fin r) K) (i : Fin 3) :
    X.blk a b z * X.pm i = X.pm i * X.blk a b z := by
  fin_cases i
  · show X.blk a b z * (X.Qa * X.Pa) = X.Qa * X.Pa * X.blk a b z
    rw [← Matrix.mul_assoc, X.blk_Qa, Matrix.mul_assoc, Matrix.mul_assoc, X.Pa_blk]
  · show X.blk a b z * (X.Qb * X.Pb) = X.Qb * X.Pb * X.blk a b z
    rw [← Matrix.mul_assoc, X.blk_Qb, Matrix.mul_assoc, Matrix.mul_assoc, X.Pb_blk]
  · show X.blk a b z * (X.Qz * X.Pz) = X.Qz * X.Pz * X.blk a b z
    rw [← Matrix.mul_assoc, X.blk_Qz, Matrix.mul_assoc, Matrix.mul_assoc, X.Pz_blk]

omit [Fintype K] in
theorem pow_ne_pow_of_ne_one {l : K} (hl0 : l ≠ 0) (hl1 : l ≠ 1) {a b : ℕ} (ha : a ≤ 2)
    (hb : b ≤ 2) (hab : a ≠ b) : l ^ a ≠ l ^ b := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hsq : l ^ 2 ≠ 1 := by
    intro h
    apply hl1
    have : (l + 1) ^ 2 = 0 := by linear_combination h + (l + 1) * h2
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linear_combination this - h2
  have hsq' : l ^ 2 ≠ l := by
    intro h
    apply hl1
    have : l * (l - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hl0
    · exact sub_eq_zero.1 h0
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd rfl hab
    | simp only [pow_zero, pow_one]
      first | exact hl1 | exact Ne.symm hl1 | exact hsq | exact Ne.symm hsq | exact hsq'
        | exact fun h => hsq' (by simpa using h.symm)

/-- **The class projectors lie in the enveloping algebra** (`family:su-square`): given
the
composition-disjointness of the Levi components for `GL(m, K)` and the twist `c` (the conclusion of
`Cited.steinberg_leviSquare_disjoint`), `σ = Frob^c`, and a norm-one `λ ≠ 1`, the projector of
`T` onto the sum of the blocks `E_i ⊗ E_j` of a given class `(#E - #E', #Z)` lies in
`Span_K{g ⊗ g : g ∈ U(σ, H)}`. -/
theorem u_class_proj_mem {c : ℕ} (hσ : ∀ x, σ x = x ^ 2 ^ c) (hσ2 : ∀ x, σ (σ x) = x)
    (hdet : IsUnit H.det) {l : K} (hl : l * σ l = 1) (hl1 : l ≠ 1)
    (hL : CompDisjoint (matRep (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (matRep ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤
        (Cited.matPairRep ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤)
    (κ : ℤ × ℕ) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => ukey b = κ), biMap (X.pm b.1) (X.pm b.2) ∈
      envAlg (sqRep (uG σ H)) := by
  classical
  obtain ⟨ax1, ax2, ax3, ax4⟩ := hL
  rw [matPairRep_eq_rectRep, matPairRep_eq_rectRep] at ax2 ax3 ax4
  set G0 := (⊤ : Subgroup (GL (Fin m) K))
  set ψ := leviU X c hσ hσ2 hdet
  set ρ : Representation K (GL (Fin m) K × normOne σ) (Matrix (Fin n) (Fin n) K) :=
    (sqRep (uG σ H)).comp ψ with hρdef
  set M : GL (Fin m) K × normOne σ → Matrix (Fin n) (Fin n) K := fun h => uLeviMat X c h with hMdef
  have hρ : ∀ g Y, ρ g Y = M g * Y * (M g)ᵀ := fun _ _ => rfl
  set RA : GL (Fin m) K × normOne σ →* GL (Fin m) K := MonoidHom.fst _ _
  set RB : GL (Fin m) K × normOne σ →* GL (Fin m) K := (twistDualHom 2 m c true).comp RA
  set RZ : GL (Fin m) K × normOne σ →* GL (Fin r) K := rZ σ r m
  have hRa : ∀ h, M (MonoidHom.id _ h) * X.Qa = X.Qa * ((RA h : GL (Fin m) K) : Matrix _ _ K) :=
    fun h => X.blk_Qa _ _ _
  have hRb : ∀ h, M (MonoidHom.id _ h) * X.Qb = X.Qb * ((RB h : GL (Fin m) K) : Matrix _ _ K) :=
    fun h => X.blk_Qb _ _ _
  have hRz : ∀ h, M (MonoidHom.id _ h) * X.Qz = X.Qz * ((RZ h : GL (Fin r) K) : Matrix _ _ K) :=
    fun h => X.blk_Qz _ _ _
  -- transport of the Levi facts from `GL(m, K)` to `GL(m, K) × U_1`
  set ι : G0 →* GL (Fin m) K × normOne σ := (MonoidHom.inl _ _).comp G0.subtype
  have L2 : CompDisjoint (rectRep RA RA) ⊤ (rectRep RA RB) ⊤ := compDisjoint_of_comp ι ax2
  have L3 : CompDisjoint (rectRep RA RA) ⊤ (rectRep RB RB) ⊤ := compDisjoint_of_comp ι ax3
  have L4 : CompDisjoint (rectRep RA RB) ⊤ (rectRep RB RB) ⊤ := compDisjoint_of_comp ι ax4
  have hZ1 : ∀ g : G0, ((RZ (ι g) : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = 1 := by
    intro g
    rw [rZ_coe]
    simp [ι]
  have eA : (rectRep RA RZ).comp ι = rectRep G0.subtype (1 : G0 →* GL (Fin r) K) := by
    ext g Y : 2
    simp only [MonoidHom.comp_apply, rectRep_apply, hZ1, MonoidHom.one_apply, Units.val_one]
    rfl
  have eB : (rectRep RB RZ).comp ι =
      rectRep ((twistDualHom 2 m c true).comp G0.subtype) (1 : G0 →* GL (Fin r) K) := by
    ext g Y : 2
    simp only [MonoidHom.comp_apply, rectRep_apply, hZ1, MonoidHom.one_apply, Units.val_one]
    rfl
  have LZ : CompDisjoint (rectRep RA RZ) ⊤ (rectRep RB RZ) ⊤ := by
    refine compDisjoint_of_comp ι ?_
    rw [eA, eB]
    exact rectRep_multiplicity _ _ ax1
  -- the blocks
  have bd := fun {a b c' d : ℕ} {Q₁ : Matrix (Fin n) (Fin a) K} {P₁ : Matrix (Fin a) (Fin n) K}
      {Q₂ : Matrix (Fin n) (Fin b) K} {P₂ : Matrix (Fin b) (Fin n) K}
      {Q₃ : Matrix (Fin n) (Fin c') K} {P₃ : Matrix (Fin c') (Fin n) K}
      {Q₄ : Matrix (Fin n) (Fin d) K} {P₄ : Matrix (Fin d) (Fin n) K} =>
    @block_compDisjoint K _ _ _ _ _ n a b c' d ρ M hρ (MonoidHom.id _) Q₁ P₁ Q₂ P₂ Q₃ P₃ Q₄ P₄
  have fAA_AB := bd X.haa X.haa X.haa X.hbb RA RA RA RB hRa hRa hRa hRb L2
  have fAA_BA := bd X.haa X.haa X.hbb X.haa RA RA RB RA hRa hRa hRb hRa
    (rectRep_transpose_right _ _ L2)
  have fAA_BB := bd X.haa X.haa X.hbb X.hbb RA RA RB RB hRa hRa hRb hRb L3
  have fAB_BB := bd X.haa X.hbb X.hbb X.hbb RA RB RB RB hRa hRb hRb hRb L4
  have fBA_BB := bd X.hbb X.haa X.hbb X.hbb RB RA RB RB hRb hRa hRb hRb
    (rectRep_transpose_left _ _ L4)
  have fAZ_BZ := bd X.haa X.hzz X.hbb X.hzz RA RZ RB RZ hRa hRz hRb hRz LZ
  have fAZ_ZB := bd X.haa X.hzz X.hzz X.hbb RA RZ RZ RB hRa hRz hRz hRb
    (rectRep_transpose_right _ _ LZ)
  have fZA_BZ := bd X.hzz X.haa X.hbb X.hzz RZ RA RB RZ hRz hRa hRb hRz
    (rectRep_transpose_left _ _ LZ)
  have fZA_ZB := bd X.hzz X.haa X.hzz X.hbb RZ RA RZ RB hRz hRa hRz hRb
    (rectRep_transpose_left _ _ (rectRep_transpose_right _ _ LZ))
  -- the block family
  set e : Fin 3 × Fin 3 → Module.End K (Matrix (Fin n) (Fin n) K) :=
    fun b => biMap (X.pm b.1) (X.pm b.2) with he_def
  have horth : ∀ b b', e b * e b' = if b = b' then e b else 0 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [he_def, Module.End.mul_eq_comp, biMap_mul, X.pm_mul, Prod.mk.injEq]
    by_cases h : i = i' <;> by_cases h' : j = j' <;> simp [h, h', biMap_zero_l, biMap_zero_r]
  have he : ∀ b g Y, e b (ρ g Y) = ρ g (e b Y) := by
    rintro ⟨i, j⟩ g Y
    simp only [he_def, biMap_apply, hρ]
    have hc : ∀ i, M g * X.pm i = X.pm i * M g := fun i => X.blk_pm _ _ _ i
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc i, Matrix.mul_assoc _ _ (X.pm j)ᵀ,
      ← Matrix.transpose_mul, ← hc j, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hall : ∀ Y, (∑ b, e b) Y = Y := by
    intro Y
    rw [LinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [he_def, biMap_apply]
    have : (∑ i, ∑ j, X.pm i * Y * (X.pm j)ᵀ) = (∑ i, X.pm i) * Y * (∑ j, X.pm j)ᵀ := by
      simp only [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    rw [this, X.pm_sum, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  -- separation of different `#Z` by the central element `(1, λ)`
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  set z : GL (Fin m) K × normOne σ := (1, ⟨Units.mk0 l hl0, mem_normOne.2 hl⟩)
  set cz : Fin 3 → K := ![1, 1, l]
  have hMz : ∀ i, M z * X.pm i = cz i • X.pm i := by
    intro i
    fin_cases i
    · show uLeviMat X c z * (X.Qa * X.Pa) = (1 : K) • (X.Qa * X.Pa)
      rw [← Matrix.mul_assoc, uLeviMat, X.blk_Qa]
      simp [z]
    · show uLeviMat X c z * (X.Qb * X.Pb) = (1 : K) • (X.Qb * X.Pb)
      rw [← Matrix.mul_assoc, uLeviMat, X.blk_Qb]
      simp [z]
    · show uLeviMat X c z * (X.Qz * X.Pz) = l • (X.Qz * X.Pz)
      rw [← Matrix.mul_assoc, uLeviMat, X.blk_Qz, rZ_coe]
      simp [z, Matrix.mul_smul, Matrix.smul_mul]
  have hzact : ∀ b, ∀ Y ∈ LinearMap.range (e b), ρ z Y = (l ^ (ukey b).2) • Y := by
    rintro ⟨i, j⟩ _ ⟨Y, rfl⟩
    simp only [he_def, biMap_apply, hρ]
    rw [show M z * (X.pm i * Y * (X.pm j)ᵀ) * (M z)ᵀ =
        (M z * X.pm i) * Y * (M z * X.pm j)ᵀ by simp only [Matrix.transpose_mul, Matrix.mul_assoc],
      hMz, hMz]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    fin_cases i <;> fin_cases j <;> simp [ukey, wZ, cz, pow_two]
  have hlpow := fun a b => pow_ne_pow_of_ne_one hl0 hl1 (a := a) (b := b)
  have hkey2 : ∀ b : Fin 3 × Fin 3, (ukey b).2 ≤ 2 := by decide
  have pairAll : ∀ b b', ukey b ≠ ukey b' →
      CompDisjoint ρ (LinearMap.range (e b)) ρ (LinearMap.range (e b')) := by
    intro b b' hbb
    by_cases hz : (ukey b).2 = (ukey b').2
    · rcases b with ⟨i, j⟩
      rcases b' with ⟨i', j'⟩
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
        (try exact (hbb (by decide)).elim) <;> (try exact absurd hz (by decide))
      exacts [fAA_AB, fAA_BA, fAA_BB, compDisjoint_symm fAA_AB, fAB_BB, fAZ_BZ, fAZ_ZB,
        compDisjoint_symm fAA_BA, fBA_BB, compDisjoint_symm fAA_BB, compDisjoint_symm fAB_BB,
        compDisjoint_symm fBA_BB, compDisjoint_symm fAZ_BZ, compDisjoint_symm fZA_BZ, fZA_BZ,
        fZA_ZB, compDisjoint_symm fAZ_ZB, compDisjoint_symm fZA_ZB]
    · exact compDisjoint_of_scalar ρ ρ _ _ z _ _ (hlpow _ _ (hkey2 b) (hkey2 b') hz)
        (hzact b) (hzact b')
  have key : CompDisjoint ρ
      (LinearMap.range (∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => ukey b = κ), e b)) ρ
      (LinearMap.ker (∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => ukey b = κ), e b)) := by
    set S := Finset.univ.filter (fun b : Fin 3 × Fin 3 => ukey b = κ)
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
  have hle : envAlg ρ ≤ envAlg (sqRep (uG σ H)) :=
    Submodule.span_mono (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)
  set S := Finset.univ.filter (fun b : Fin 3 × Fin 3 => ukey b = κ)
  have hid : IsIdempotentElem (∑ b ∈ S, e b) := by
    rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single b (fun b' _ hb' => by simp [horth, Ne.symm hb'])
      (fun h => absurd hb h), horth]
    simp
  have hc : ∀ g, ρ g * (∑ b ∈ S, e b) = (∑ b ∈ S, e b) * ρ g := by
    intro g
    refine LinearMap.ext fun Y => ?_
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, he]
  have hinvR : ∀ g, ∀ x ∈ LinearMap.range (∑ b ∈ S, e b),
      ρ g x ∈ LinearMap.range (∑ b ∈ S, e b) := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨ρ g y, LinearMap.congr_fun (hc g).symm y⟩
  have hinvK : ∀ g, ∀ x ∈ LinearMap.ker (∑ b ∈ S, e b), ρ g x ∈ LinearMap.ker (∑ b ∈ S, e b) := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := LinearMap.congr_fun (hc g) x
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, hx, map_zero] at this
    exact this.symm
  obtain ⟨h1, -, -⟩ := family_joint_enveloping_splitting ρ _ _ hinvR hinvK
    (LinearMap.IsIdempotentElem.isCompl hid) key
  rw [← Submodule.projection, ← LinearMap.IsIdempotentElem.eq_projection hid] at h1
  exact hle h1

end Proj

section Torus

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n m r : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K} (X : UCoords σ H m r)

omit [Fintype K] [CharP K 2] in
/-- A combination of operators with coefficients constant on the fibres of `key` lies in a
subspace containing each fibre sum. -/
theorem sum_mem_of_fibres {ι κ V : Type*} [Fintype ι] [DecidableEq κ] [AddCommGroup V] [Module K V]
    (A : Submodule K V) (key : ι → κ) (f : ι → K) (e : ι → V)
    (hf : ∀ b b', key b = key b' → f b = f b')
    (hP : ∀ k, ∑ b ∈ Finset.univ.filter (fun b => key b = k), e b ∈ A) :
    ∑ b, f b • e b ∈ A := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image key) (g := key)
    (fun b _ => Finset.mem_image_of_mem key (Finset.mem_univ b))]
  refine Submodule.sum_mem _ fun k hk => ?_
  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.1 hk
  rw [Finset.sum_congr rfl (fun b hb => by rw [hf b b₀ (Finset.mem_filter.1 hb).2]),
    ← Finset.smul_sum]
  exact A.smul_mem _ (hP _)

omit [Fintype K] [CharP K 2] in
theorem UCoords.blk_smul_one (α β γ : K) :
    X.blk (α • 1) (β • 1) (γ • 1) = ∑ i, (![α, β, γ] i) • X.pm i := by
  simp [UCoords.blk, Fin.sum_univ_three, UCoords.pm, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype K] [CharP K 2] in
theorem biMap_sum_smul {ι : Type*} [Fintype ι] (c : ι → K) (P : ι → Matrix (Fin n) (Fin n) K) :
    biMap (∑ i, c i • P i) (∑ i, c i • P i) =
      ∑ b : ι × ι, (c b.1 * c b.2) • biMap (P b.1) (P b.2) := by
  ext1 Y
  simp only [biMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_prod_type,
    Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- **The Levi torus lies in the enveloping algebra**: `ρ(diag(α, β, γ))` (the block-scalar matrix
`α Q_a P_a + β Q_b P_b + γ Q_z P_z`) lies in `Span_K{g ⊗ g : g ∈ U(σ, H)}` for all `α, β, γ`,
being `Σ α^{#E} β^{#E'} γ^{#Z} Π_{class}` (`u_class_proj_mem`). -/
theorem u_torus_mem {c : ℕ} (hσ : ∀ x, σ x = x ^ 2 ^ c) (hσ2 : ∀ x, σ (σ x) = x)
    (hdet : IsUnit H.det) {l : K} (hl : l * σ l = 1) (hl1 : l ≠ 1)
    (hL : CompDisjoint (matRep (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (matRep ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤
        (Cited.matPairRep ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m c true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤)
    (α β γ : K) :
    biMap (X.blk (α • 1) (β • 1) (γ • 1)) (X.blk (α • 1) (β • 1) (γ • 1)) ∈
      envAlg (sqRep (uG σ H)) := by
  classical
  rw [X.blk_smul_one, biMap_sum_smul]
  refine sum_mem_of_fibres _ ukey _ _ (fun b b' hbb => ?_)
    (u_class_proj_mem X hσ hσ2 hdet hl hl1 hL)
  have hcomb : ∀ b b' : Fin 3 × Fin 3, ukey b = ukey b' → b = b' ∨ (b.1 = b'.2 ∧ b.2 = b'.1) := by
    decide
  rcases hcomb b b' hbb with rfl | ⟨h1, h2⟩
  · rfl
  · rw [h1, h2, mul_comm]

end Torus

end GroupIso.W4SqR
