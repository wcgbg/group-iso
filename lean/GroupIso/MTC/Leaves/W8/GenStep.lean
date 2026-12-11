import GroupIso.MTC.Leaves.W8.GenBlock

/-!
# Isometry groups of `σ`-Hermitian forms: the induction step

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`). For a subgroup `H` of the units of
`Mat(K^2 ⊕ K^ι)` containing the generators of `lem:semisimple-quotient`:

* `memM_uM`: the maps `u_{z,t}` for `z` in an additive generating set and `u_{0,c}` generate all
  `u_{z,t}` ("The map `u_{z,t} ↦ z` is additive under composition, with kernel the maps
  `u_{0,t}`, so this list generates all `u_{z,t}`", `lem:semisimple-quotient`);
* `memM_uM_zero`: `u_{0,c} = d(a) u_{0,1} d(a)⁻¹` for `c = a σ(a)`;
* `exists_col`: the transitivity on isotropic lines (`lem:semisimple-quotient`);
* `step_mem`: every isometry of `[[0, 1], [1, 0]] ⊕ N_W` lies in `H` ("Transitivity and the full
  line stabilizer prove generation", `lem:semisimple-quotient`);
* `fix_e`, `step_mem_one`: for the nonalternating symmetric case with even `r`
  (`lem:semisimple-quotient`), every isometry of `[[0, 1], [1, 1]] ⊕ N_W` (`N_W` alternating, `σ = 1`)
  fixes `e = v_0`, hence lies in `H`.
-/

namespace GroupIso.W8MTC

open Matrix

section MemM

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- `M` is the value of an element of `H`. -/
def MemM (H : Subgroup (Matrix n n K)ˣ) (M : Matrix n n K) : Prop := ∃ g ∈ H, (g : Matrix n n K) = M

variable {H : Subgroup (Matrix n n K)ˣ}

theorem MemM.mul {M M' : Matrix n n K} (h : MemM H M) (h' : MemM H M') : MemM H (M * M') := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g * g', H.mul_mem hg hg', rfl⟩

theorem memM_one : MemM H 1 := ⟨1, H.one_mem, rfl⟩

theorem MemM.mem {g : (Matrix n n K)ˣ} (h : MemM H g) : g ∈ H := by
  obtain ⟨g', hg', e⟩ := h
  rwa [← Units.ext e]

theorem MemM.inv {M M' : Matrix n n K} (h : MemM H M) (e : M * M' = 1) : MemM H M' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, H.inv_mem hg, Units.inv_eq_of_mul_eq_one_right e⟩

end MemM

section Step

variable {K : Type*} [Field K] {σ : K →+* K} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {NW : Matrix ι ι K} {H : Subgroup (Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K)ˣ}

/-- **Generation of the `u_{z,t}`** (`lem:semisimple-quotient`). -/
theorem memM_uM (hσ : ∀ a, σ (σ a) = a) (hNW : conjT σ NW = NW) {Zs : Set (ι → K)}
    (hZs : ∀ z ∈ Zs, ∃ t, t + σ t + bF σ NW z z = 0 ∧ MemM H (uM σ NW z t))
    (h0 : ∀ c, c + σ c = 0 → MemM H (uM σ NW 0 c)) :
    ∀ z ∈ AddSubgroup.closure Zs, ∀ t, t + σ t + bF σ NW z z = 0 → MemM H (uM σ NW z t) := by
  have hconj := bF_conj σ hσ hNW
  suffices h : ∀ z ∈ AddSubgroup.closure Zs, (∃ t, t + σ t + bF σ NW z z = 0) ∧
      ∀ t, t + σ t + bF σ NW z z = 0 → MemM H (uM σ NW z t) from fun z hz => (h z hz).2
  intro z hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨t0, ht0, hm⟩ := hZs z hz
    refine ⟨⟨t0, ht0⟩, fun t ht => ?_⟩
    have e : uM σ NW z t = uM σ NW z t0 * uM σ NW 0 (t - t0) := by
      rw [uM_mul, add_zero, bF_zero_right]
      congr 1
      ring
    rw [e]
    refine hm.mul (h0 _ ?_)
    rw [map_sub]
    linear_combination ht - ht0
  | zero =>
    refine ⟨⟨0, by simp⟩, fun t ht => h0 t ?_⟩
    simpa using ht
  | add z z' _ _ ih ih' =>
    obtain ⟨⟨t1, ht1⟩, hm1⟩ := ih
    obtain ⟨⟨t2, ht2⟩, hm2⟩ := ih'
    have hb : ∀ s s' : K, bF σ NW (z + z') (z + z') = bF σ NW z z + bF σ NW z z' +
        bF σ NW z' z + bF σ NW z' z' := fun _ _ => by
      rw [bF_add_left, bF_add_right, bF_add_right]
      ring
    have hzz' := hconj z z'
    refine ⟨⟨t1 + t2 - bF σ NW z z', ?_⟩, fun t ht => ?_⟩
    · rw [hb 0 0, map_sub, map_add]
      linear_combination ht1 + ht2 - hzz'
    · have e : uM σ NW (z + z') t = uM σ NW z t1 * uM σ NW z' (t - t1 + bF σ NW z z') := by
        rw [uM_mul]
        congr 1
        ring
      rw [e]
      refine (hm1 t1 ht1).mul (hm2 _ ?_)
      rw [hb 0 0] at ht
      rw [map_add, map_sub]
      linear_combination ht - ht1 + hzz'
  | neg z _ ih =>
    obtain ⟨⟨t1, ht1⟩, hm⟩ := ih
    have hn : bF σ NW (-z) (-z) = bF σ NW z z := by
      rw [bF_neg_left, show (-z) = (-1 : K) • z by simp, bF_smul_right]
      ring
    refine ⟨⟨t1, by rw [hn]; exact ht1⟩, fun t ht => ?_⟩
    rw [hn] at ht
    have hzz := hconj z z
    refine (hm (-t - bF σ NW z z) ?_).inv ?_
    · rw [map_sub, map_neg]
      linear_combination -ht - hzz
    · rw [uM_mul, add_neg_cancel, show (-z) = (-1 : K) • z by simp, bF_smul_right, ← uM_zero]
      congr 1
      ring

/-- **The maps `u_{0,c}`** from `u_{0,1}` and the scalings: `d(a) u_{0,1} d(a)⁻¹ = u_{0, a σ(a)}`.
`lem:semisimple-quotient` lists `u_{0,t}` for a basis of `ker(1 + σ)`; here `u_{0,1}` and its conjugates
by the scalings (`lem:semisimple-quotient`) give them all, since every `c` with `c + σ(c) = 0` is a norm
`a σ(a)` (hypothesis `hN`: the surjectivity of the norm onto the fixed field, or square roots for
`σ = 1`). -/
theorem memM_uM_zero (hσ : ∀ a, σ (σ a) = a) (h1 : MemM H (uM σ NW 0 1))
    (hdg : ∀ a ≠ 0, MemM H (dgM2 σ a))
    (hN : ∀ c ≠ 0, c + σ c = 0 → ∃ a ≠ 0, a * σ a = c) :
    ∀ c, c + σ c = 0 → MemM H (uM σ NW 0 c) := by
  intro c hc
  by_cases hc0 : c = 0
  · rw [hc0, uM_zero]
    exact memM_one
  obtain ⟨a, ha, rfl⟩ := hN c hc0 hc
  have e := dgM2_uM_dgM2 hσ NW ha 1
  rw [mul_one] at e
  rw [← e]
  exact ((hdg a ha).mul h1).mul (hdg _ (inv_ne_zero ha))

local notation "MM" => Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K

/-- The column of `g` at `e` is `d e`. -/
def ColE (d : K) (g : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K) : Prop :=
  ∀ c, g c (.inl 0) = if c = .inl 0 then d else 0

theorem bigN_unit {ε : K} (hNWu : IsUnit NW) : IsUnit (bigN ε NW) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hNWu ⊢
  rw [bigN, Matrix.det_fromBlocks_zero₂₁, isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ (isUnit_iff_ne_zero.1 hNWu)
  simp [J2, Matrix.det_fin_two]

/-- A unit with value `M`. -/
noncomputable def unitOf {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K}
    (h : IsUnit M) : (Matrix n n K)ˣ := h.unit

/-- A column of an invertible matrix is nonzero. -/
theorem col_ne_zero (g : MMˣ) (j : Fin 2 ⊕ ι) : ∃ c, (g : MM) c j ≠ 0 := by
  by_contra h
  push Not at h
  have := congrArg (fun M : MM => M j j) (congrArg Units.val (inv_mul_cancel g))
  simp only [Units.val_mul, Units.val_one] at this
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  simp [h] at this

theorem colE_dgM2 {d : K} (hd : d ≠ 0) {M : MM} (hc : ColE d M) : ColE 1 (dgM2 σ d⁻¹ * M) := by
  unfold ColE at hc ⊢
  intro c
  rw [Matrix.mul_apply]
  simp only [hc]
  rcases c with c | i
  · fin_cases c <;> simp [dgM2, hd]
  · simp [dgM2]

variable (hσ : ∀ a, σ (σ a) = a) (hNW : conjT σ NW = NW) (hNWu : IsUnit NW)
include hσ hNW hNWu

/-- **Transitivity, nonzero `f`-coordinate** (`lem:semisimple-quotient`: "A line with nonzero
`f`-coordinate is spanned by some `u_{z,t}(f)`"). -/
theorem exists_col_of_f {g : MMˣ}
    (hg : IsIsom σ (bigN 0 NW) g) (h1 : (g : MM) (.inl 1) (.inl 0) ≠ 0)
    (hsw : MemM H swM2)
    (hu : ∀ z t, t + σ t + bF σ NW z z = 0 → MemM H (uM σ NW z t)) :
    ∃ h ∈ H, ∃ d ≠ 0, ColE d ((h * g : MMˣ) : MM) ∧ IsIsom σ (bigN 0 NW) ((h * g : MMˣ) : MM) := by
  set G : MM := (g : MM) with hG
  have hiso := (isIsom_iff σ _ _).1 hg (.inl 0) (.inl 0)
  rw [bF_bigN] at hiso
  simp only [bigN, fromBlocks_apply₁₁, J2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero] at hiso
  have hcolG : ∀ k, G k (.inl 0) = (fun c => G c (.inl 0)) k := fun _ => rfl
  generalize hv : (fun c => G c (.inl 0)) = v at hcolG
  simp only [hcolG] at hiso
  have hv1 : G (.inl 1) (.inl 0) = v (.inl 1) := hcolG _
  rw [hv1] at h1
  have hs1 : σ (v (.inl 1)) ≠ 0 := fun h => h1 (by rw [← hσ (v (.inl 1)), h, map_zero])
  set z : ι → K := (v (.inl 1))⁻¹ • fun i => v (.inr i)
  set t : K := (v (.inl 1))⁻¹ * v (.inl 0)
  have ht : t + σ t + bF σ NW z z = 0 := by
    have e1 : bF σ NW z z = σ (v (.inl 1))⁻¹ * (v (.inl 1))⁻¹ *
        bF σ NW (fun i => v (.inr i)) (fun i => v (.inr i)) := by
      rw [bF_smul_left, bF_smul_right]
      ring
    rw [e1, map_mul, map_inv₀]
    have ea := inv_mul_cancel₀ h1
    have eb := inv_mul_cancel₀ hs1
    linear_combination (σ (v (.inl 1)))⁻¹ * (v (.inl 1))⁻¹ * hiso -
      (σ (v (.inl 1)))⁻¹ * σ (v (.inl 0)) * ea - (v (.inl 1))⁻¹ * v (.inl 0) * eb
  have hM : IsIsom σ (bigN 0 NW) (uM σ NW z t * swM2) :=
    isIsom_mul σ (isIsom_uM hσ hNW ht) isIsom_swM2
  set u0 := unitOf (isUnit_of_isIsom σ (bigN_unit hNWu) hM)
  have hu0 : (u0 : MM) = uM σ NW z t * swM2 := rfl
  have hu0H : u0 ∈ H := ((hu z t ht).mul hsw).mem
  refine ⟨u0⁻¹, H.inv_mem hu0H, v (.inl 1), h1, fun c => ?_, ?_⟩
  swap
  · rw [Units.val_mul]
    exact isIsom_mul σ (isIsom_inv (g := u0) (by rw [hu0]; exact hM)) hg
  have hcol : ∀ k, G k (.inl 0) = (u0 : MM) k (.inl 0) * v (.inl 1) := by
    intro k
    rw [hu0, hcolG]
    rcases k with k | i
    · fin_cases k <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, uM, swM2, t]
      field_simp
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, uM, swM2, z]
      field_simp
  have key : ((u0⁻¹ * g : MMˣ) : MM) = (↑u0⁻¹ : MM) * G := by rw [Units.val_mul]
  rw [key, Matrix.mul_apply]
  simp_rw [hcol, ← mul_assoc, ← Finset.sum_mul]
  rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

/-- **Transitivity on isotropic lines** (`lem:semisimple-quotient`): some element of `H` maps `g e` to a
multiple of `e`. -/
theorem exists_col {g : MMˣ} (hg : IsIsom σ (bigN 0 NW) g) (hsw : MemM H swM2)
    (hu : ∀ z t, t + σ t + bF σ NW z z = 0 → MemM H (uM σ NW z t))
    (hW : ∀ w : ι → K, w ≠ 0 → bF σ NW w w = 0 →
      ∃ z t, t + σ t + bF σ NW z z = 0 ∧ bF σ NW z w ≠ 0) :
    ∃ h ∈ H, ∃ d ≠ 0, ColE d ((h * g : MMˣ) : MM) ∧ IsIsom σ (bigN 0 NW) ((h * g : MMˣ) : MM) := by
  -- case B: zero `f`-coordinate, nonzero `e`-coordinate
  have caseB : ∀ g : MMˣ, IsIsom σ (bigN 0 NW) g → (g : MM) (.inl 0) (.inl 0) ≠ 0 →
      ∃ h ∈ H, ∃ d ≠ 0, ColE d ((h * g : MMˣ) : MM) ∧
        IsIsom σ (bigN 0 NW) ((h * g : MMˣ) : MM) := by
    intro g hg h0
    by_cases h1 : (g : MM) (.inl 1) (.inl 0) ≠ 0
    · exact exists_col_of_f hσ hNW hNWu hg h1 hsw hu
    obtain ⟨s, hs, hsv⟩ := hsw
    have hsg : IsIsom σ (bigN 0 NW) ((s * g : MMˣ) : MM) := by
      rw [Units.val_mul, hsv]
      exact isIsom_mul σ isIsom_swM2 hg
    have h1' : ((s * g : MMˣ) : MM) (.inl 1) (.inl 0) ≠ 0 := by
      rw [Units.val_mul, hsv]
      simpa [swM2, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] using h0
    obtain ⟨h, hh, d, hd, hc, hi⟩ := exists_col_of_f hσ hNW hNWu hsg h1' ⟨s, hs, hsv⟩ hu
    exact ⟨h * s, H.mul_mem hh hs, d, hd, by rwa [mul_assoc], by rwa [mul_assoc]⟩
  by_cases h1 : (g : MM) (.inl 1) (.inl 0) ≠ 0
  · exact exists_col_of_f hσ hNW hNWu hg h1 hsw hu
  push Not at h1
  by_cases h0 : (g : MM) (.inl 0) (.inl 0) ≠ 0
  · exact caseB g hg h0
  push Not at h0
  set w : ι → K := fun i => (g : MM) (.inr i) (.inl 0)
  have hw : w ≠ 0 := by
    intro hw0
    obtain ⟨c, hc⟩ := col_ne_zero g (.inl 0)
    rcases c with c | i
    · fin_cases c
      · exact hc h0
      · exact hc h1
    · exact hc (congrFun hw0 i)
  have hiso := (isIsom_iff σ _ _).1 hg (.inl 0) (.inl 0)
  rw [bF_bigN, h0, h1] at hiso
  simp only [map_zero, mul_zero, add_zero, zero_add, bigN, fromBlocks_apply₁₁, J2,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
    Matrix.cons_val_fin_one] at hiso
  obtain ⟨z, t, ht, hzw⟩ := hW w hw hiso
  obtain ⟨u, hu', huv⟩ := hu z t ht
  have hug : IsIsom σ (bigN 0 NW) ((u * g : MMˣ) : MM) := by
    rw [Units.val_mul, huv]
    exact isIsom_mul σ (isIsom_uM hσ hNW ht) hg
  have h0' : ((u * g : MMˣ) : MM) (.inl 0) (.inl 0) ≠ 0 := by
    rw [Units.val_mul, huv]
    simp only [uM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.of_apply, h0, h1, mul_zero, zero_add, ite_true]
    rw [bRow_dot]
    exact neg_ne_zero.2 hzw
  obtain ⟨h, hh, d, hd, hc, hi⟩ := caseB _ hug h0'
  exact ⟨h * u, H.mul_mem hh hu', d, hd, by rwa [mul_assoc], by rwa [mul_assoc]⟩

/-- **Generation** (`lem:semisimple-quotient`): if `H` contains the swap, the scalings, the `u_{z,t}`
and the isometries of `W`, it contains every isometry of `[[0, 1], [1, 0]] ⊕ N_W`. -/
theorem step_mem (hsw : MemM H swM2) (hdg : ∀ a ≠ 0, MemM H (dgM2 σ a))
    (hu : ∀ z t, t + σ t + bF σ NW z z = 0 → MemM H (uM σ NW z t))
    (hemb : ∀ D, IsIsom σ NW D → MemM H (embM D))
    (hW : ∀ w : ι → K, w ≠ 0 → bF σ NW w w = 0 →
      ∃ z t, t + σ t + bF σ NW z z = 0 ∧ bF σ NW z w ≠ 0)
    {g : MMˣ} (hg : IsIsom σ (bigN 0 NW) g) : g ∈ H := by
  obtain ⟨h, hh, d, hd, hc, hhg⟩ := exists_col hσ hNW hNWu hg hsw hu hW
  obtain ⟨dU, hdU, hdUv⟩ := hdg d hd
  set g1 : MMˣ := dU⁻¹ * (h * g)
  have hdUi : ((dU⁻¹ : MMˣ) : MM) = dgM2 σ d⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hdUv, dgM2_mul, mul_inv_cancel₀ hd, dgM2_one])
  have hg1 : IsIsom σ (bigN 0 NW) (g1 : MM) := by
    rw [Units.val_mul, hdUi]
    exact isIsom_mul σ (isIsom_dgM2 hσ (inv_ne_zero hd)) hhg
  have he : ∀ c, (g1 : MM) c (.inl 0) = if c = .inl 0 then 1 else 0 := by
    rw [Units.val_mul, hdUi]
    exact colE_dgM2 hd hc
  obtain ⟨ht, hD, e⟩ := stab_decomp hg1 he
  have hm : MemM H (g1 : MM) := by
    rw [e]
    exact (hu _ _ ht).mul (hemb _ hD)
  have : g = h⁻¹ * (dU * g1) := by
    simp only [g1]
    group
  rw [this]
  exact H.mul_mem (H.inv_mem hh) (H.mul_mem hdU hm.mem)

end Step

section Orth

variable {K : Type*} [Field K] {σ : K →+* K} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {NW : Matrix ι ι K} {H : Subgroup (Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K)ˣ}

local notation "MM" => Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K

theorem bF_eq_vecMul {n : Type*} [Fintype n] (N : Matrix n n K) (v w : n → K) :
    bF σ N v w = vecMul (fun c => σ (v c)) N ⬝ᵥ w := by
  simp only [bF, vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem sq_eq_ite (h2 : (2 : K) = 0) {x : K} {P : Prop} [Decidable P]
    (h : x * x = if P then 1 else 0) : x = if P then 1 else 0 := by
  split_ifs at h ⊢ with hP
  · have : (x + 1) * (x + 1) = 0 := by linear_combination h + x * h2 + h2
    have := mul_self_eq_zero.1 this
    linear_combination this - h2
  · exact mul_self_eq_zero.1 h

/-- **Every isometry fixes `v_0`** (`lem:semisimple-quotient`: "Every isometry fixes `v_0`, since
`b(v_0, v) = √(b(v, v))`"). For `σ = 1`, `N_W` alternating and the form
`[[0, 1], [1, 1]] ⊕ N_W` (`b(v, v) = v_f²`, `v_0 = e`), an isometry fixes `e`. -/
theorem fix_e (hσ : ∀ a, σ a = a) (h2 : (2 : K) = 0) (hNWu : IsUnit NW)
    (halt : ∀ v, bF σ NW v v = 0) {g : MMˣ} (hg : IsIsom σ (bigN 1 NW) (g : MM)) :
    ColE 1 (g : MM) := by
  have hb := (isIsom_iff σ _ _).1 hg
  have hdiag : ∀ i, NW i i = 0 := fun i => by
    have := halt (fun c => if c = i then 1 else 0)
    rw [bF_one_left, Finset.sum_eq_single i (fun d _ hd => by simp [hd]) (by simp)] at this
    simpa using this
  -- the row of `f`
  have hrow : ∀ b, (g : MM) (.inl 1) b = if b = .inl 1 then 1 else 0 := by
    intro b
    refine sq_eq_ite h2 ?_
    have := hb b b
    rw [bF_bigN, halt] at this
    simp only [hσ, mul_one, add_zero] at this
    rw [show (g : MM) (.inl 0) b * (g : MM) (.inl 1) b + (g : MM) (.inl 1) b * (g : MM) (.inl 0) b
      = 2 * ((g : MM) (.inl 0) b * (g : MM) (.inl 1) b) by ring, h2, zero_mul, zero_add] at this
    rw [this]
    rcases b with b | i
    · fin_cases b <;> simp [bigN, J2]
    · simp [bigN, hdiag]
  -- `y = g e - e` is orthogonal to every column of `g`
  set y : Fin 2 ⊕ ι → K := fun c => (g : MM) c (.inl 0) - if c = .inl 0 then 1 else 0
  have hy : ∀ b, bF σ (bigN 1 NW) y (fun d => (g : MM) d b) = 0 := by
    intro b
    have e1 : y = (fun c => (g : MM) c (.inl 0)) + -(fun c => if c = .inl 0 then 1 else 0) := by
      ext c
      simp [y, sub_eq_add_neg]
    rw [e1, bF_add_left, bF_neg_left, hb, bF_bigN]
    simp only [hσ, Fin.isValue, Sum.inl.injEq, Fin.reduceEq, ite_false, ite_true, reduceCtorEq,
      one_mul, zero_mul, add_zero, bF_zero_left', hrow]
    rcases b with b | i
    · fin_cases b <;> simp [bigN, J2]
    · simp [bigN]
  have hvm : vecMul (fun c => σ (y c)) (bigN 1 NW * (g : MM)) = 0 := by
    ext b
    rw [← Matrix.vecMul_vecMul]
    have := hy b
    rw [bF_eq_vecMul] at this
    simpa [vecMul, dotProduct] using this
  have hu : IsUnit (bigN 1 NW * (g : MM)) := (bigN_unit hNWu).mul g.isUnit
  have hy0 : (fun c => σ (y c)) = 0 := by
    have e := congrArg (fun v => vecMul v (bigN 1 NW * (g : MM))⁻¹) hvm
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.vecMul_one, Matrix.zero_vecMul] at e
    exact e
  intro c
  have := congrFun hy0 c
  simp only [hσ, Pi.zero_apply, y, sub_eq_zero] at this
  exact this

/-- **The nonalternating symmetric case, even `r`** (`lem:semisimple-quotient`): every isometry of
`[[0, 1], [1, 1]] ⊕ N_W` (`σ = 1`, `N_W` alternating) is `u_{z,a} · g` with `g ∈ Sp(W)`, so it
lies in any subgroup containing the `u_{z,a}` and the isometries of `W`. -/
theorem step_mem_one (hσ : ∀ a, σ a = a) (h2 : (2 : K) = 0) (hNWu : IsUnit NW)
    (halt : ∀ v, bF σ NW v v = 0)
    (hu : ∀ z t, t + σ t + bF σ NW z z = 0 → MemM H (uM σ NW z t))
    (hemb : ∀ D, IsIsom σ NW D → MemM H (embM D))
    {g : MMˣ} (hg : IsIsom σ (bigN 1 NW) (g : MM)) : g ∈ H := by
  have he := fix_e hσ h2 hNWu halt hg
  obtain ⟨ht, hD, e⟩ := stab_decomp hg (by simpa [ColE] using he)
  refine MemM.mem ?_
  rw [e]
  exact (hu _ _ ht).mul (hemb _ hD)

end Orth

section Homs

variable {K : Type*} [Field K] {σ : K →+* K} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalings as a homomorphism `K^× → GL`. -/
noncomputable def dgHom (_hσ : ∀ a, σ (σ a) = a) :
    Kˣ →* (Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K)ˣ where
  toFun a := ⟨dgM2 σ a, dgM2 σ (a⁻¹ : Kˣ), by rw [dgM2_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, dgM2_one], by rw [dgM2_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      dgM2_one]⟩
  map_one' := Units.ext (by simp [dgM2_one])
  map_mul' a b := Units.ext (by simp [dgM2_mul])

/-- **The scalings** by generators `a` of `K^×` (`lem:semisimple-quotient`) give all scalings. -/
theorem memM_dgM2_of_gens (hσ : ∀ a, σ (σ a) = a) {H : Subgroup (Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K)ˣ}
    {As : Set Kˣ} (hAs : Subgroup.closure As = ⊤) (h : ∀ a ∈ As, MemM H (dgM2 σ (a : K))) :
    ∀ a ≠ 0, MemM H (dgM2 σ a) := by
  intro a ha
  have hle : Subgroup.closure ((dgHom (ι := ι) hσ) '' As) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨b, hb, rfl⟩
    exact (h b hb).mem
  have hmem : dgHom (ι := ι) hσ (Units.mk0 a ha) ∈ Subgroup.closure ((dgHom (ι := ι) hσ) '' As) := by
    rw [← MonoidHom.map_closure, hAs]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_top _)
  exact ⟨_, hle hmem, rfl⟩

/-- The embedding of the units of `Mat(ι)` with the identity on `⟨e, f⟩`. -/
noncomputable def embHom : (Matrix ι ι K)ˣ →* (Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K)ˣ where
  toFun D := ⟨embM D, embM (↑D⁻¹ : Matrix ι ι K), by rw [embM_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, embM_one], by rw [embM_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, embM_one]⟩
  map_one' := Units.ext (by simp [embM_one])
  map_mul' a b := Units.ext (by simp [embM_mul])

/-- **The generators on `W`** (`lem:semisimple-quotient`): if every isometry of `N_W` lies in the
subgroup generated by `S`, then the embedded elements of `S` give every embedded isometry. -/
theorem memM_embM_of_gens {H : Subgroup (Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K)ˣ}
    {NW : Matrix ι ι K} (hNWu : IsUnit NW) {S : Set (Matrix ι ι K)}
    (hS : ∀ D : (Matrix ι ι K)ˣ, IsIsom σ NW D →
      D ∈ Subgroup.closure {u : (Matrix ι ι K)ˣ | (u : Matrix ι ι K) ∈ S})
    (h : ∀ s ∈ S, MemM H (embM s)) : ∀ D, IsIsom σ NW D → MemM H (embM D) := by
  intro D hD
  set u := unitOf (isUnit_of_isIsom σ hNWu hD)
  have hle : Subgroup.closure {u : (Matrix ι ι K)ˣ | (u : Matrix ι ι K) ∈ S} ≤
      H.comap (embHom (K := K)) := by
    rw [Subgroup.closure_le]
    intro v hv
    exact Subgroup.mem_comap.2 (MemM.mem (g := embHom v) (h _ hv))
  exact ⟨embHom u, hle (hS u hD), rfl⟩

end Homs

end GroupIso.W8MTC
