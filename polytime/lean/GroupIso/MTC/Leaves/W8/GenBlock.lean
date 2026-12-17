import GroupIso.MTC.Leaves.W8.FormInst

/-!
# Isometry groups of `σ`-Hermitian forms: one hyperbolic plane

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`). On `K^{2} ⊕ K^ι` with the form
`bigN ε N_W = [[0, 1], [1, ε]] ⊕ N_W` (`ε = 0`: a hyperbolic plane `⟨e, f⟩` orthogonal to `W`):

* `bF σ N v w = Σ σ(v_c) N_{cd} w_d` and `IsIsom σ N g` (`g^{σt} N g = N`);
* the generators of `lem:semisimple-quotient`: `swM2` (the swap `e ↔ f`), `dgM2 a`
  (`(e, f) ↦ (a e, σ(a)⁻¹ f)`), `embM D` (an isometry of `W`) and
  `uM z t` (`e ↦ e`, `w ↦ w - b(z, w) e`, `f ↦ f + z + t e`, with `t + σ(t) + b(z, z) = 0`);
* `stab_decomp`: an isometry fixing `e` is `uM z t * embM D` (`lem:semisimple-quotient`: "any element of
  this stabilizer fixes `e` and acts trivially on `e^⊥/Ke` ... forces exactly the displayed
  formula");
* `uM_mul`: `u_{z,t} u_{z',t'} = u_{z+z', t+t'-b(z,z')}` (`lem:semisimple-quotient`).
-/

namespace GroupIso.W8MTC

open Matrix

section Form

variable {K : Type*} [Field K] (σ : K →+* K)

/-- The sesquilinear form `b(v, w) = Σ_{c,d} σ(v_c) N_{cd} w_d`. -/
def bF {n : Type*} [Fintype n] (N : Matrix n n K) (v w : n → K) : K :=
  ∑ c, ∑ d, σ (v c) * N c d * w d

/-- `g` is an isometry of `N`: `g^{σt} N g = N`. -/
def IsIsom {n : Type*} [Fintype n] (N g : Matrix n n K) : Prop := conjT σ g * N * g = N

variable {n : Type*} [Fintype n]

theorem conjT_mul_mul_apply (g N : Matrix n n K) (a b : n) :
    (conjT σ g * N * g) a b = bF σ N (fun c => g c a) (fun d => g d b) := by
  simp only [bF, Matrix.mul_apply, conjT_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem isIsom_iff (N g : Matrix n n K) :
    IsIsom σ N g ↔ ∀ a b, bF σ N (fun c => g c a) (fun d => g d b) = N a b := by
  constructor
  · intro h a b
    rw [← conjT_mul_mul_apply]
    exact congrFun (congrFun h a) b
  · intro h
    ext a b
    rw [conjT_mul_mul_apply]
    exact h a b

theorem bF_add_left (N : Matrix n n K) (v v' w : n → K) :
    bF σ N (v + v') w = bF σ N v w + bF σ N v' w := by
  simp only [bF, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem bF_add_right (N : Matrix n n K) (v w w' : n → K) :
    bF σ N v (w + w') = bF σ N v w + bF σ N v w' := by
  simp only [bF, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bF_smul_left (N : Matrix n n K) (c : K) (v w : n → K) :
    bF σ N (c • v) w = σ c * bF σ N v w := by
  simp only [bF, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem bF_smul_right (N : Matrix n n K) (c : K) (v w : n → K) :
    bF σ N v (c • w) = c * bF σ N v w := by
  simp only [bF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem bF_neg_left (N : Matrix n n K) (v w : n → K) : bF σ N (-v) w = -bF σ N v w := by
  simp only [bF, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem bF_zero_left (N : Matrix n n K) (w : n → K) : bF σ N 0 w = 0 := by
  simp [bF]

@[simp] theorem bF_zero_right (N : Matrix n n K) (v : n → K) : bF σ N v 0 = 0 := by
  simp [bF]

/-- For a Hermitian `N`, `σ(b(v, w)) = b(w, v)`. -/
theorem bF_conj (hσ : ∀ a, σ (σ a) = a) {N : Matrix n n K} (hN : conjT σ N = N) (v w : n → K) :
    σ (bF σ N v w) = bF σ N w v := by
  simp only [bF, map_sum, map_mul, hσ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have : σ (N d c) = N c d := by
    have := congrFun (congrFun hN c) d
    rwa [conjT_apply] at this
  rw [this]
  ring

/-- An isometry of an invertible form is invertible. -/
theorem isUnit_of_isIsom [DecidableEq n] {N g : Matrix n n K} (hN : IsUnit N) (h : IsIsom σ N g) :
    IsUnit g := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hN ⊢
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at this
  exact hN this.symm

theorem isIsom_mul {N g h : Matrix n n K} (hg : IsIsom σ N g) (hh : IsIsom σ N h) :
    IsIsom σ N (g * h) := by
  unfold IsIsom at *
  rw [conjT_mul]
  calc conjT σ h * conjT σ g * N * (g * h) = conjT σ h * (conjT σ g * N * g) * h := by
        simp only [Matrix.mul_assoc]
    _ = N := by rw [hg, hh]

end Form

section Block

variable {K : Type*} [Field K] (σ : K →+* K) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The plane form `[[0, 1], [1, ε]]`. -/
def J2 (ε : K) : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, ε]

/-- The form `[[0, 1], [1, ε]] ⊕ N_W` on `K^2 ⊕ K^ι`. -/
def bigN (ε : K) (NW : Matrix ι ι K) : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K := fromBlocks (J2 ε) 0 0 NW

omit [DecidableEq ι] in
theorem bF_bigN (ε : K) (NW : Matrix ι ι K) (v w : Fin 2 ⊕ ι → K) :
    bF σ (bigN ε NW) v w = σ (v (.inl 0)) * w (.inl 1) + σ (v (.inl 1)) * w (.inl 0) +
      σ (v (.inl 1)) * ε * w (.inl 1) + bF σ NW (fun i => v (.inr i)) (fun i => w (.inr i)) := by
  simp [bF, bigN, Fintype.sum_sum_type, Fin.sum_univ_two, J2]
  ring

/-- The row `-z^{σt} N_W` (`w ↦ -b(z, w)`). -/
def bRow (NW : Matrix ι ι K) (z : ι → K) : ι → K := fun j => -∑ i, σ (z i) * NW i j

omit [DecidableEq ι] in
theorem bRow_dot (NW : Matrix ι ι K) (z w : ι → K) :
    ∑ j, bRow σ NW z j * w j = -bF σ NW z w := by
  simp only [bRow, bF, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `u_{z,t}`: `e ↦ e`, `w ↦ w - b(z, w) e`, `f ↦ f + z + t e` (`lem:semisimple-quotient`). -/
def uM (NW : Matrix ι ι K) (z : ι → K) (t : K) : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K :=
  fromBlocks !![1, t; 0, 1] (Matrix.of fun a j => if a = 0 then bRow σ NW z j else 0)
    (Matrix.of fun i a => if a = 1 then z i else 0) 1

/-- An isometry `D` of `W`, extended by the identity on `⟨e, f⟩`. -/
def embM (D : Matrix ι ι K) : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K := fromBlocks 1 0 0 D

/-- The swap `e ↔ f`, the identity on `W`. -/
def swM2 : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K := fromBlocks !![0, 1; 1, 0] 0 0 1

/-- The scaling `(e, f) ↦ (a e, σ(a)⁻¹ f)`. -/
def dgM2 (a : K) : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K := fromBlocks !![a, 0; 0, (σ a)⁻¹] 0 0 1

variable {σ}

/-- **The stabilizer of `e`** (`lem:semisimple-quotient`). An isometry `g` of `[[0, 1], [1, ε]] ⊕ N_W`
fixing `e` is `u_{z,t} · D` with `z`, `t` read off from `g f`, `t + σ(t) + b(z, z) = 0` and `D` an
isometry of `N_W`. -/
theorem stab_decomp {ε : K} {NW : Matrix ι ι K} {g : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K}
    (hg : IsIsom σ (bigN ε NW) g) (he : ∀ c, g c (.inl 0) = if c = .inl 0 then 1 else 0) :
    g (.inl 0) (.inl 1) + σ (g (.inl 0) (.inl 1)) +
        bF σ NW (fun i => g (.inr i) (.inl 1)) (fun i => g (.inr i) (.inl 1)) = 0 ∧
      IsIsom σ NW (toBlocks₂₂ g) ∧
      g = uM σ NW (fun i => g (.inr i) (.inl 1)) (g (.inl 0) (.inl 1)) * embM (toBlocks₂₂ g) := by
  have hb := (isIsom_iff σ _ _).1 hg
  have he00 : g (.inl 0) (.inl 0) = 1 := by rw [he]; simp
  have he10 : g (.inl 1) (.inl 0) = 0 := by rw [he]; simp
  have hcol0 : (fun i => g (.inr i) (.inl 0)) = 0 := funext fun i => by rw [he]; simp
  have h11 : g (.inl 1) (.inl 1) = 1 := by
    have := hb (.inl 0) (.inl 1)
    rw [bF_bigN, he00, he10, hcol0, bF_zero_left] at this
    simpa [bigN, J2] using this
  have h1W : ∀ i, g (.inl 1) (.inr i) = 0 := fun i => by
    have := hb (.inl 0) (.inr i)
    rw [bF_bigN, he00, he10, hcol0, bF_zero_left] at this
    simpa [bigN, J2] using this
  have h0W : ∀ i, g (.inl 0) (.inr i) =
      -bF σ NW (fun j => g (.inr j) (.inl 1)) (fun j => g (.inr j) (.inr i)) := fun i => by
    have := hb (.inl 1) (.inr i)
    rw [bF_bigN, h11, h1W] at this
    simp only [map_one, mul_zero, one_mul, zero_add, add_zero, bigN, fromBlocks_apply₁₂] at this
    exact eq_neg_of_add_eq_zero_left this
  refine ⟨?_, ?_, ?_⟩
  · have := hb (.inl 1) (.inl 1)
    rw [bF_bigN, h11] at this
    simp only [map_one, mul_one, one_mul, bigN, fromBlocks_apply₁₁, J2, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at this
    linear_combination this
  · refine (isIsom_iff σ _ _).2 fun i j => ?_
    have := hb (.inr i) (.inr j)
    rw [bF_bigN, h1W, h1W] at this
    simpa [bigN, toBlocks₂₂] using this
  · conv_lhs => rw [← fromBlocks_toBlocks g]
    rw [uM, embM, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.one_mul,
      zero_add]
    congr 1
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [toBlocks₁₁, he00, he10, h11]
    · ext a i
      fin_cases a
      · simp only [toBlocks₁₂, Matrix.of_apply, Matrix.mul_apply, Fin.zero_eta, Fin.isValue,
          ite_true, toBlocks₂₂]
        rw [bRow_dot, h0W]
      · simp [toBlocks₁₂, Matrix.mul_apply, h1W]
    · ext i a
      fin_cases a
      · simpa [toBlocks₂₁] using congrFun hcol0 i
      · simp [toBlocks₂₁]

end Block

section Gens

variable {K : Type*} [Field K] {σ : K →+* K} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bF_one_left {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n K) (i : n)
    (w : n → K) : bF σ N (fun c => if c = i then 1 else 0) w = ∑ d, N i d * w d := by
  simp only [bF]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

theorem bF_one_right {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n K) (v : n → K)
    (j : n) : bF σ N v (fun d => if d = j then 1 else 0) = ∑ c, σ (v c) * N c j := by
  simp only [bF]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro d _ hd
    simp [hd]
  · simp

@[simp] theorem bF_zero_left' {n : Type*} [Fintype n] (N : Matrix n n K) (w : n → K) :
    bF σ N (fun _ => 0) w = 0 := by
  simp [bF]

@[simp] theorem bF_zero_right' {n : Type*} [Fintype n] (N : Matrix n n K) (v : n → K) :
    bF σ N v (fun _ => 0) = 0 := by
  simp [bF]

theorem isIsom_inv {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n K}
    {g : (Matrix n n K)ˣ} (h : IsIsom σ N g) : IsIsom σ N (↑g⁻¹ : Matrix n n K) := by
  unfold IsIsom at *
  have e : conjT σ (↑g⁻¹ : Matrix n n K) * conjT σ (g : Matrix n n K) = 1 := by
    rw [← conjT_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjT_one]
  calc conjT σ (↑g⁻¹ : Matrix n n K) * N * ↑g⁻¹
      = conjT σ (↑g⁻¹ : Matrix n n K) * (conjT σ (g : Matrix n n K) * N * g) * ↑g⁻¹ := by
        rw [h]
    _ = N := by
        simp only [← Matrix.mul_assoc]
        rw [e, Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]

/-- `u_{z,t}` is an isometry when `t + σ(t) + b(z, z) = 0` (`lem:semisimple-quotient`). -/
theorem isIsom_uM (hσ : ∀ a, σ (σ a) = a) {ε : K} {NW : Matrix ι ι K} (hNW : conjT σ NW = NW)
    {z : ι → K} {t : K} (ht : t + σ t + bF σ NW z z = 0) :
    IsIsom σ (bigN ε NW) (uM σ NW z t) := by
  have hNs : ∀ i c, σ (NW c i) = NW i c := fun i c => by
    have := congrFun (congrFun hNW i) c
    rwa [conjT_apply] at this
  refine (isIsom_iff σ _ _).2 fun a b => ?_
  rw [bF_bigN]
  rcases a with a | i <;> rcases b with b | j
  · fin_cases a <;> fin_cases b <;>
      simp [uM, bigN, J2, bF_zero_left']
    linear_combination ht
  · fin_cases a
    · simp [uM, bigN]
    · simp [uM, bigN, bF_one_right, bRow, Matrix.one_apply]
  · fin_cases b
    · simp [uM, bigN]
    · simp [uM, bigN, bF_one_left, bRow, hσ, hNs, Matrix.one_apply]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  · simp [uM, bigN, bF_one_right, Matrix.one_apply]

theorem uM_mul (NW : Matrix ι ι K) (z z' : ι → K) (t t' : K) :
    uM σ NW z t * uM σ NW z' t' = uM σ NW (z + z') (t + t' - bF σ NW z z') := by
  rw [uM, uM, uM, fromBlocks_multiply]
  congr 1
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> simp
    rw [bRow_dot]
    ring
  · ext a j
    fin_cases a <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_one] <;>
      simp [bRow, Finset.sum_add_distrib, add_mul]
  · ext i a
    fin_cases a <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_mul] <;> simp
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]

theorem uM_zero (NW : Matrix ι ι K) : uM σ NW 0 0 = 1 := by
  rw [uM, ← fromBlocks_one]
  congr 1
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · ext a j
    simp [bRow]
  · ext i a
    simp

omit [DecidableEq ι] in
theorem embM_mul (D D' : Matrix ι ι K) : embM D * embM D' = embM (D * D') := by
  simp [embM, fromBlocks_multiply]

omit [Fintype ι] in
theorem embM_one : embM (1 : Matrix ι ι K) = 1 := by
  simp [embM, fromBlocks_one]

omit [DecidableEq ι] in
theorem isIsom_embM {ε : K} {NW D : Matrix ι ι K} (hD : IsIsom σ NW D) :
    IsIsom σ (bigN ε NW) (embM D) := by
  have hb := (isIsom_iff σ _ _).1 hD
  refine (isIsom_iff σ _ _).2 fun a b => ?_
  rw [bF_bigN]
  rcases a with a | i <;> rcases b with b | j
  · fin_cases a <;> fin_cases b <;> simp [embM, bigN, J2]
  · fin_cases a <;> simp [embM, bigN]
  · fin_cases b <;> simp [embM, bigN]
  · simpa [embM, bigN] using hb i j

theorem swM2_mul_self : swM2 (K := K) (ι := ι) * swM2 = 1 := by
  rw [swM2, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  all_goals simp

theorem isIsom_swM2 {NW : Matrix ι ι K} : IsIsom σ (bigN 0 NW) swM2 := by
  refine (isIsom_iff σ _ _).2 fun a b => ?_
  rw [bF_bigN]
  rcases a with a | i <;> rcases b with b | j
  · fin_cases a <;> fin_cases b <;> simp [swM2, bigN, J2]
  · fin_cases a <;> simp [swM2, bigN]
  · fin_cases b <;> simp [swM2, bigN]
  · simp [swM2, bigN, bF_one_right, Matrix.one_apply]

theorem dgM2_mul (a b : K) : dgM2 σ a * dgM2 σ b = dgM2 (ι := ι) σ (a * b) := by
  rw [dgM2, dgM2, dgM2, fromBlocks_multiply]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  all_goals simp

omit [Fintype ι] in
theorem dgM2_one : dgM2 σ (1 : K) = (1 : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K) := by
  rw [dgM2, ← fromBlocks_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isIsom_dgM2 (hσ : ∀ a, σ (σ a) = a) {NW : Matrix ι ι K} {a : K} (ha : a ≠ 0) :
    IsIsom σ (bigN 0 NW) (dgM2 σ a) := by
  have hsa : σ a ≠ 0 := fun h => ha (by rw [← hσ a, h, map_zero])
  refine (isIsom_iff σ _ _).2 fun i j => ?_
  rw [bF_bigN]
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [dgM2, bigN, J2, hσ, hsa, ha]
  · fin_cases i <;> simp [dgM2, bigN]
  · fin_cases j <;> simp [dgM2, bigN]
  · simp [dgM2, bigN, bF_one_right, Matrix.one_apply]

/-- Conjugating `u_{0,c}` by a scaling multiplies `c` by the norm `a σ(a)`. -/
theorem dgM2_uM_dgM2 (hσ : ∀ a, σ (σ a) = a) (NW : Matrix ι ι K) {a : K} (ha : a ≠ 0) (c : K) :
    dgM2 σ a * uM σ NW 0 c * dgM2 σ a⁻¹ = uM σ NW 0 (a * σ a * c) := by
  have hsa : σ a ≠ 0 := fun h => ha (by rw [← hσ a, h, map_zero])
  rw [dgM2, dgM2, uM, uM, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hsa, map_inv₀]
    field_simp
  · ext i j
    fin_cases i <;> simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [bRow]
  · ext i j
    fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> simp
  · simp

end Gens

end GroupIso.W8MTC
