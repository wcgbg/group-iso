import GroupIso.Deg2.W6Cl.ShiftDec

/-!
# The scalar-shift tuples in odd characteristic: solution spaces

Decoding of the linear algebra of `W6Cl/ShiftAlg.lean`, over a prime `P`. A solution space is the
span `spanM B` of the matrices `vm w` (`d × d`, read from vectors of length `d²`, `vecToMat`) of a
listed basis `B`.

* `newB_span`: the new basis spans the elements `N` of the old span with `N U = W N`;
* `dcommVecs_span`: the normalized basis of the double commutant spans the matrices commuting with
  every matrix that commutes with the listed generators;
* `isNZv_ne_zero`: a vector passing the nonzero test decodes to a nonzero matrix.
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg

noncomputable section

variable {P : ℕ} [hP : Fact P.Prime]

local notation "M[" n "] " A => decMat (decFp P) n n A
local notation "V[" n "] " v => decVec (decFp P) n v

/-- The `d × d` matrix read from a vector of length `d²`. -/
def vm (P D : ℕ) (w : FVec) : Matrix (Fin D) (Fin D) (ZMod P) := decMat (decFp P) D D (vecToMat D w)

/-- The span of the matrices of a listed basis. -/
def spanM (P D : ℕ) (B : List FVec) : Submodule (ZMod P) (Matrix (Fin D) (Fin D) (ZMod P)) :=
  Submodule.span (ZMod P) {M | ∃ w ∈ B, vm P D w = M}

/-! ### Matrix arithmetic -/

theorem decMat_matSubP (d : ℕ) (A B : FMat) : (M[d] (matSubP P d A B)) = (M[d] A) - (M[d] B) := by
  ext i j
  simp only [decMat, matSubP, Matrix.sub_apply]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton, cast_md, Nat.cast_add,
    Nat.cast_sub (md_le P _), ZMod.natCast_self, cast_md, zero_sub, ← sub_eq_add_neg]
  rfl

theorem decMat_matAddP (d : ℕ) (A B : FMat) : (M[d] (matAddP P d A B)) = (M[d] A) + (M[d] B) := by
  ext i j
  simp only [decMat, matAddP, Matrix.add_apply]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton, cast_md, Nat.cast_add]
  rfl

theorem decMat_resid (D : ℕ) (U W N : FMat) :
    (M[D] (resid P D U W N)) = (M[D] N) * (M[D] U) - (M[D] W) * (M[D] N) := by
  rw [resid, decMat_matSubP, decMat_matMulP, decMat_matMulP]

/-! ### Reading matrices from vectors -/

omit hP in
theorem vm_apply (D : ℕ) (w : FVec) (u v : Fin D) :
    vm P D w u v = (V[D * D] w) (finProdFinEquiv (u, v)) := vecToMat_dec D w u v

theorem vm_combo (D : ℕ) (b : FVec) (B : List FVec) :
    vm P D (combo P (D * D) b B) = ∑ t : Fin B.length, (V[B.length] b) t • vm P D B[t] := by
  ext u v
  rw [vm_apply, combo_dec, Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.smul_apply, Matrix.smul_apply, vm_apply]

theorem vm_normVecP (D : ℕ) (w : FVec) : vm P D (normVecP P (D * D) w) = vm P D w := by
  ext u v
  rw [vm_apply, vm_apply, decVec_normVecP]

/-- The linear combinations of a listed basis. -/
def comboL (D : ℕ) (B : List FVec) :
    (Fin B.length → ZMod P) →ₗ[ZMod P] Matrix (Fin D) (Fin D) (ZMod P) :=
  Fintype.linearCombination (ZMod P) fun t : Fin B.length => vm P D B[t]

theorem comboL_apply (D : ℕ) (B : List FVec) (b : Fin B.length → ZMod P) :
    comboL D B b = ∑ t, b t • vm P D B[t] := by
  rw [comboL, Fintype.linearCombination_apply]

theorem spanM_eq_range (D : ℕ) (B : List FVec) : spanM P D B = LinearMap.range (comboL D B) := by
  rw [comboL, Fintype.range_linearCombination, spanM]
  congr 1
  ext M
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩

theorem spanM_map_combo (D : ℕ) (B : List FVec) (K : List FVec) :
    spanM P D (K.map fun b => combo P (D * D) b B) =
      Submodule.map (comboL D B) (spanVecs (decFp P) B.length K) := by
  rw [spanM, spanVecs, Submodule.map_span]
  congr 1
  ext M
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
    exact ⟨_, ⟨b, hb, rfl⟩, by rw [comboL_apply, vm_combo]⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, by rw [comboL_apply, vm_combo]⟩

theorem div_mod_lt {D k : ℕ} (hk : k < D * D) : k / D < D ∧ k % D < D := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hk
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul hk, Nat.mod_lt _ hD⟩

theorem solSys_entry (D : ℕ) (U W : FMat) (B : List FVec) (k : Fin (D * D)) (t : Fin B.length) :
    decMat (decFp P) (D * D) B.length (solSys P D U W B) k t =
      (vm P D B[t] * (M[D] U) - (M[D] W) * vm P D B[t])
        ⟨k / D, (div_mod_lt k.2).1⟩ ⟨k % D, (div_mod_lt k.2).2⟩ := by
  have h1 := congrFun (congrFun (decMat_resid (P := P) D U W (vecToMat D B[t]))
    ⟨k / D, (div_mod_lt k.2).1⟩) ⟨k % D, (div_mod_lt k.2).2⟩
  simp only [vm]
  rw [← h1]
  simp only [decMat, solSys]
  rw [getD_map_range _ _ k.2, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    decFp_singleton]
  rfl

/-- **The new solution space** (`newB`): the elements `N` of the old span with `N U = W N`. -/
theorem newB_span (D : ℕ) (U W : FMat) (B : List FVec) (N : Matrix (Fin D) (Fin D) (ZMod P)) :
    N ∈ spanM P D (newB P D U W B) ↔
      N ∈ spanM P D B ∧ N * (M[D] U) = (M[D] W) * N := by
  set R : Matrix (Fin D) (Fin D) (ZMod P) → Matrix (Fin D) (Fin D) (ZMod P) :=
    fun N => N * (M[D] U) - (M[D] W) * N with hR
  have hRlin : ∀ b : Fin B.length → ZMod P,
      R (comboL D B b) = ∑ t, b t • R (vm P D B[t]) := by
    intro b
    simp only [R, comboL_apply, Finset.sum_mul, Finset.mul_sum, smul_sub, ← Finset.sum_sub_distrib,
      smul_mul_assoc, mul_smul_comm]
  have hsys : ∀ b : Fin B.length → ZMod P,
      decMat (decFp P) (D * D) B.length (solSys P D U W B) *ᵥ b = 0 ↔ R (comboL D B b) = 0 := by
    intro b
    have hent : ∀ k : Fin (D * D),
        (decMat (decFp P) (D * D) B.length (solSys P D U W B) *ᵥ b) k =
          R (comboL D B b) ⟨k / D, (div_mod_lt k.2).1⟩ ⟨k % D, (div_mod_lt k.2).2⟩ := by
      intro k
      rw [hRlin, Matrix.sum_apply]
      simp only [mulVec, dotProduct, solSys_entry, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm]
    constructor
    · intro h
      ext u v
      have hk : (u : ℕ) * D + v < D * D := by
        have := u.2; have := v.2
        calc (u : ℕ) * D + v < u * D + D := by omega
          _ = (u + 1) * D := by ring
          _ ≤ D * D := Nat.mul_le_mul_right _ (by omega)
      have := hent ⟨u * D + v, hk⟩
      rw [h] at this
      have hu : ((u : ℕ) * D + v) / D = u := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := u.2; omega), Nat.div_eq_of_lt v.2,
          zero_add]
      have hv : ((u : ℕ) * D + v) % D = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
      simp only [hu, hv] at this
      exact this.symm
    · intro h
      funext k
      rw [hent, h]
      rfl
  rw [newB, spanM_map_combo, FpLA.spanVecs_kernel_eq_ker, spanM_eq_range, LinearMap.mem_range,
    Submodule.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, hsys] at hb
    exact ⟨⟨b, rfl⟩, sub_eq_zero.1 hb⟩
  · rintro ⟨⟨b, rfl⟩, h⟩
    exact ⟨b, by rw [LinearMap.mem_ker, mulVecLin_apply, hsys]; exact sub_eq_zero.2 h, rfl⟩

/-! ### Commutants -/

/-- Matrices as vectors of length `d²`. -/
def flatM (d : ℕ) : (Fin (d * d) → ZMod P) ≃ₗ[ZMod P] Matrix (Fin d) (Fin d) (ZMod P) where
  toFun z := Matrix.of fun u v => z (finProdFinEquiv (u, v))
  invFun Z := fun k => Z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' z z' := by ext; simp
  map_smul' c z := by ext; simp
  left_inv z := by funext k; simp [fpf_divNat_modNat]
  right_inv Z := by ext; simp

theorem vm_eq_flatM (D : ℕ) (w : FVec) : vm P D w = flatM D (V[D * D] w) := by
  ext u v
  rw [vm_apply]
  rfl

theorem spanM_eq_map (D : ℕ) (K : List FVec) :
    spanM P D K = Submodule.map (flatM (P := P) D).toLinearMap (spanVecs (decFp P) (D * D) K) := by
  rw [spanM, spanVecs, Submodule.map_span]
  congr 1
  ext M
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, (vm_eq_flatM D w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, vm_eq_flatM D w⟩

theorem fpf_div (d : ℕ) (r c : Fin d) : (finProdFinEquiv (r, c) : ℕ) / d = r := by
  rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ (by have := c.2; omega),
    Nat.div_eq_of_lt c.2, zero_add]

theorem fpf_mod (d : ℕ) (r c : Fin d) : (finProdFinEquiv (r, c) : ℕ) % d = c := by
  rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]

theorem commSys_entry (d : ℕ) (Gs : List FMat) (z : Fin (d * d) → ZMod P)
    (k : Fin (Gs.length * (d * d))) (r c : Fin d) (hr : k % (d * d) / d = r)
    (hc : k % (d * d) % d = c) :
    (decMat (decFp P) (Gs.length * (d * d)) (d * d) (commSys P d Gs) *ᵥ z) k =
      (flatM d z * (M[d] (Gs.getD (k / (d * d)) [])) -
        (M[d] (Gs.getD (k / (d * d)) [])) * flatM d z) r c := by
  simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply]
  rw [sum_fpf (m := d) (n := d)]
  have hent : ∀ r' c' : Fin d, decMat (decFp P) (Gs.length * (d * d)) (d * d) (commSys P d Gs) k
      (finProdFinEquiv (r', c')) =
      (if r' = r then (M[d] (Gs.getD (k / (d * d)) [])) c' c else 0) -
        (if c' = c then (M[d] (Gs.getD (k / (d * d)) [])) r r' else 0) := by
    intro r' c'
    simp only [decMat, commSys]
    rw [getD_map_range _ _ k.2, getD_map_range _ _ (finProdFinEquiv (r', c')).2, decFp_singleton,
      commEnt, cast_md, Nat.cast_add, fpf_div, fpf_mod, hr, hc]
    simp only [Fin.val_eq_val]
    split_ifs with h1 h2 h2
    · subst h1; subst h2
      rw [Nat.cast_sub (md_le P _), ZMod.natCast_self, cast_md, zero_sub, ← sub_eq_add_neg]; rfl
    · rw [Nat.cast_zero, add_zero, sub_zero]; rfl
    · rw [Nat.cast_sub (md_le P _), ZMod.natCast_self, cast_md, zero_sub, Nat.cast_zero, zero_add,
        zero_sub]; rfl
    · simp
  simp only [hent, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_eq_single r (fun x hx => by simp [hx])]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [mul_comm]; rfl
  · rw [Finset.sum_comm, Fintype.sum_eq_single c (fun x hx => by simp [hx])]
    simp only [ite_true]
    rfl

theorem idx_lt {d n g r c : ℕ} (hg : g < n) (hr : r < d) (hc : c < d) :
    g * (d * d) + (r * d + c) < n * (d * d) := by
  have h1 : r * d + c < d * d := by
    calc r * d + c < r * d + d := by omega
      _ = (r + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ (by omega)
  calc g * (d * d) + (r * d + c) < g * (d * d) + d * d := by omega
    _ = (g + 1) * (d * d) := by ring
    _ ≤ n * (d * d) := Nat.mul_le_mul_right _ (by omega)

theorem idx_div {d g r c : ℕ} (hr : r < d) (hc : c < d) :
    (g * (d * d) + (r * d + c)) / (d * d) = g ∧ (g * (d * d) + (r * d + c)) % (d * d) / d = r ∧
      (g * (d * d) + (r * d + c)) % (d * d) % d = c := by
  have h1 : r * d + c < d * d := by
    calc r * d + c < r * d + d := by omega
      _ = (r + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ (by omega)
  have hm : (g * (d * d) + (r * d + c)) % (d * d) = r * d + c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
  · rw [hm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  · rw [hm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem div_lt_of_lt_mul' {k n m : ℕ} (h : k < n * m) : k / m < n :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at h; exact h)

theorem pos_of_lt_mul' {k n m : ℕ} (h : k < n * m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, Nat.mul_zero] at h; omega
  · exact h0

/-- **The commutant**: the span of `commVecs` is the set of matrices commuting with the listed
matrices. -/
theorem commVecs_span (d : ℕ) (Gs : List FMat) (Z : Matrix (Fin d) (Fin d) (ZMod P)) :
    Z ∈ spanM P d (commVecs P d Gs) ↔ ∀ G ∈ Gs, Z * (M[d] G) = (M[d] G) * Z := by
  rw [spanM_eq_map, commVecs, FpLA.spanVecs_kernel_eq_ker, Submodule.mem_map_equiv,
    LinearMap.mem_ker, mulVecLin_apply]
  have hZ : flatM d ((flatM (P := P) d).symm Z) = Z := (flatM d).apply_symm_apply Z
  constructor
  · intro h G hG
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hG
    ext r c
    have := congrFun h ⟨g * (d * d) + (r * d + c), idx_lt hg r.2 c.2⟩
    obtain ⟨h1, h2, h3⟩ := idx_div (g := g) r.2 c.2
    rw [commSys_entry d Gs _ _ r c h2 h3, h1, hZ, Pi.zero_apply,
      List.getD_eq_getElem _ _ hg] at this
    exact sub_eq_zero.1 this
  · intro h
    funext k
    have hk : (k : ℕ) / (d * d) < Gs.length := div_lt_of_lt_mul' k.2
    have hdd : 0 < d * d := pos_of_lt_mul' k.2
    have hd : 0 < d := Nat.pos_of_mul_pos_left hdd
    rw [commSys_entry d Gs _ k ⟨k % (d * d) / d, Nat.div_lt_of_lt_mul (Nat.mod_lt _ hdd)⟩
      ⟨k % (d * d) % d, Nat.mod_lt _ hd⟩ rfl rfl, hZ,
      List.getD_eq_getElem _ _ hk, h _ (List.getElem_mem hk), sub_self]
    rfl

theorem spanM_normVecP (D : ℕ) (B : List FVec) :
    spanM P D (B.map (normVecP P (D * D))) = spanM P D B := by
  rw [spanM, spanM]
  congr 1
  ext M
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact ⟨v, hv, (vm_normVecP D v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, vm_normVecP D v⟩

/-- **The double commutant**: the (normalized) span of `dcommVecs` is the set of matrices commuting
with every matrix that commutes with the listed matrices. -/
theorem dcomm_span (d : ℕ) (Gs : List FMat) (Z : Matrix (Fin d) (Fin d) (ZMod P)) :
    Z ∈ spanM P d ((dcommVecs P d Gs).map (normVecP P (d * d))) ↔
      ∀ C : Matrix (Fin d) (Fin d) (ZMod P), (∀ G ∈ Gs, C * (M[d] G) = (M[d] G) * C) →
        Z * C = C * Z := by
  rw [spanM_normVecP, dcommVecs, commVecs_span]
  constructor
  · intro h C hC
    have hCm : C ∈ spanM P d (commVecs P d Gs) := (commVecs_span d Gs C).2 hC
    refine Submodule.span_induction (p := fun C _ => Z * C = C * Z) ?_ ?_ ?_ ?_ hCm
    · rintro _ ⟨w, hw, rfl⟩
      exact h _ (List.mem_map.2 ⟨w, hw, rfl⟩)
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
    · intro c x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  · intro h G hG
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hG
    refine h _ ((commVecs_span d Gs _).1 (Submodule.subset_span ⟨w, hw, rfl⟩))

/-- A vector passing the nonzero test decodes to a nonzero matrix. -/
theorem isNZv_ne_zero (D : ℕ) {w : FVec} (h : isNZv P (D * D) w = true) : vm P D w ≠ 0 := by
  unfold isNZv at h
  obtain ⟨k, hk, hpos⟩ := List.any_eq_true.1 h
  have hk' : k < D * D := List.mem_range.1 hk
  intro h0
  have h1 := congrFun (congrFun h0 ⟨k / D, (div_mod_lt hk').1⟩) ⟨k % D, (div_mod_lt hk').2⟩
  rw [vm_apply] at h1
  have hk2 : finProdFinEquiv ((⟨k / D, (div_mod_lt hk').1⟩ : Fin D), (⟨k % D, (div_mod_lt hk').2⟩ :
      Fin D)) = ⟨k, hk'⟩ := by
    ext
    rw [finProdFinEquiv_apply_val]
    simp only
    rw [Nat.mod_add_div]
  rw [hk2] at h1
  simp only [decVec, Matrix.zero_apply] at h1
  rw [decFp_eq_vel] at h1
  have := (ZMod.natCast_eq_zero_iff _ _).1 h1
  rw [decide_eq_true_eq, md_eq] at hpos
  have h2 : vel w k % P = 0 := Nat.mod_eq_zero_of_dvd this
  omega

theorem isNZv_of_ne_zero (D : ℕ) {w : FVec} (h : vm P D w ≠ 0) : isNZv P (D * D) w = true := by
  by_contra hf
  apply h
  ext u v
  rw [vm_apply, Matrix.zero_apply]
  have hk := (finProdFinEquiv (u, v)).2
  unfold isNZv at hf
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, not_exists, not_and,
    not_lt] at hf
  have h0 := hf _ hk
  rw [md_eq, Nat.le_zero] at h0
  simp only [decVec, decFp_eq_vel]
  exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero h0)

end

end GroupIso.W6Cl
