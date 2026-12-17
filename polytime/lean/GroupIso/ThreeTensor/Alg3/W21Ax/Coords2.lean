import GroupIso.ThreeTensor.Alg3.W21Ax.Root
import GroupIso.ThreeTensor.Alg3.W14Ax.SpCoords
import GroupIso.Classical.CharTwo.QuadCoords

/-!
# Standard coordinates for a quadratic form in characteristic two

For a quadratic form `Q` on `K^n` with nondegenerate polar form over a finite field of
characteristic two and a twist exponent `b`, `exists_coordsQ2` gives a symplectic basis `R` of
the twisted polar form `B^{[b]}` (indexed by `Lt m`, `2m = n`) in which the twisted form
`v ↦ vᵀ U^{[b]} v` (`U = qMat Q`, `Q(v) = vᵀ U v`) is the standard form `Qs q` with `q` vanishing
off one class `s`: all classes but one are hyperbolic pairs (`cubic:highest-weight-setup` and the
orthogonal case of `cubic:binary-pure-powers`, where the dual slots are identified with the natural ones through
the polar form).

Proof: a symplectic basis `R₀` of `B^{[b]}` (`GroupIso.W14Ax.exists_stdCoords`; in characteristic
two the polar form is alternating) turns the twisted form into `Qs q₀` for the values `q₀` on the
basis (`quad_unique`: two quadratic functions with the same polar form and the same values on a
basis agree). Then one class `s` provides a vector `h` with `Qs q₀ h ≠ 0` and a partner `h'`
(`exists_helper`), and the basis `e_{i0} + c_i h`, `e_{i1} + d_i (e_{i0} + c_i h)` (`c_i² Qs(h) =
q₀(e_{i0})`, `d_i = q₀(e_{i1})`, square roots exist in a finite field of characteristic two), `h`,
`h' + Σ_i c_i e_{i1}` is symplectic (`pairU`) and has `Qs`-values zero outside the class `s`
(`qU_good`). All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.W14Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## The polar form `Bp` -/

theorem Bp_comm (v w : Lt m → K) : Bp v w = Bp w v := by
  unfold Bp
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Bp_add_left (v v' w : Lt m → K) : Bp (v + v') w = Bp v w + Bp v' w := by
  rw [Bp_comm, Bp_add, Bp_comm w, Bp_comm w]

theorem Bp_smul_left (v w : Lt m → K) (c : K) : Bp (c • v) w = c * Bp v w := by
  rw [Bp_comm, Bp_smul, Bp_comm]

theorem Bp_self (h2 : (2 : K) = 0) (v : Lt m → K) : Bp v v = 0 := by
  unfold Bp
  refine Finset.sum_eq_zero fun i _ => ?_
  linear_combination (v (i, false) * v (i, true)) * h2

theorem Bp_ev_ev (x y : Lt m) : Bp (ev x : Lt m → K) (ev y) = if y = pt x then 1 else 0 := by
  rw [Bp_ev]
  by_cases h : y = pt x
  · subst h; simp
  · have : pt y ≠ x := fun e => h (by rw [← e, pt_pt])
    simp [h, this]

theorem Bp_ev_left (x : Lt m) (v : Lt m → K) : Bp (ev x) v = v (pt x) := by
  rw [Bp_comm, Bp_ev]

theorem Qs_smul (q v : Lt m → K) (t : K) : Qs q (t • v) = t ^ 2 * Qs q v := by
  unfold Qs
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Qs_ev (q : Lt m → K) (x : Lt m) : Qs q (ev x) = q x := by
  unfold Qs
  have e1 : ∑ y, q y * (ev x : Lt m → K) y ^ 2 = q x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have e2 : ∑ i : Fin m, (ev x : Lt m → K) (i, false) * (ev x : Lt m → K) (i, true) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : x = (i, false)
    · have : ((i, true) : Lt m) ≠ x := by rw [h1]; simp
      simp [this]
    · simp [Ne.symm h1]
  rw [e1, e2, add_zero]

theorem dot_Jm (h2 : (2 : K) = 0) (v w : Lt m → K) : v ⬝ᵥ (Jm *ᵥ w) = Bp v w := by
  have e : ∀ x, (Jm *ᵥ w) x = w (pt x) := fun x => by
    simp only [Matrix.mulVec, dotProduct, Jm_apply, ite_mul, zero_mul, sg_two h2, one_mul]
    rw [Finset.sum_ite_eq']; simp
  unfold Bp
  simp only [dotProduct, e]
  rw [sum_lt]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pt]

/-! ## Quadratic functions with the same polar form -/

/-- **Two quadratic functions with the same polar form and the same values on the basis
agree.** -/
theorem quad_unique {f g : (Lt m → K) → K} (B : (Lt m → K) → (Lt m → K) → K)
    (hf : ∀ v w, f (v + w) = f v + f w + B v w) (hg : ∀ v w, g (v + w) = g v + g w + B v w)
    (hfs : ∀ (t : K) v, f (t • v) = t ^ 2 * f v) (hgs : ∀ (t : K) v, g (t • v) = t ^ 2 * g v)
    (he : ∀ x, f (ev x) = g (ev x)) (v : Lt m → K) : f v = g v := by
  classical
  set k : (Lt m → K) → K := fun v => f v - g v with hk
  have hadd : ∀ v w, k (v + w) = k v + k w := fun v w => by
    simp only [hk, hf, hg]; ring
  have hsm : ∀ (t : K) v, k (t • v) = t ^ 2 * k v := fun t v => by
    simp only [hk, hfs, hgs]; ring
  have h0 : k 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linear_combination -this
  have hsum : ∀ s : Finset (Lt m), k (∑ x ∈ s, v x • ev x) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, hadd, ih, hsm]
      simp only [hk, he, sub_self, mul_zero, add_zero]
  have hv : v = ∑ x, v x • (ev x : Lt m → K) := by
    funext y; simp [Finset.sum_apply, Pi.single_apply]
  have := hsum Finset.univ
  rw [← hv] at this
  simp only [hk] at this
  linear_combination this

/-! ## The normal form of the values -/

theorem exists_helper (h2 : (2 : K) = 0) (q₀ : Lt m → K) (s : Fin m) :
    ∃ h h' : Lt m → K, (∀ x : Lt m, x.1 ≠ s → h x = 0) ∧ (∀ x : Lt m, x.1 ≠ s → h' x = 0) ∧
      Bp h h' = 1 ∧ Qs q₀ h ≠ 0 := by
  have sup : ∀ (b : Bool) (x : Lt m), x.1 ≠ s → (ev ((s, b) : Lt m) : Lt m → K) x = 0 :=
    fun b x hx => by
      have : x ≠ (s, b) := fun e => hx (by rw [e])
      simp [this]
  by_cases h0 : q₀ (s, false) ≠ 0
  · refine ⟨ev (s, false), ev (s, true), sup false, sup true, ?_, by rw [Qs_ev]; exact h0⟩
    rw [Bp_ev_ev]; simp [pt]
  by_cases h1 : q₀ (s, true) ≠ 0
  · refine ⟨ev (s, true), ev (s, false), sup true, sup false, ?_, by rw [Qs_ev]; exact h1⟩
    rw [Bp_ev_ev]; simp [pt]
  push Not at h0 h1
  refine ⟨ev (s, false) + ev (s, true), ev (s, true), fun x hx => ?_, sup true, ?_, ?_⟩
  · rw [Pi.add_apply, sup false x hx, sup true x hx, add_zero]
  · rw [Bp_add_left, Bp_ev_ev, Bp_ev_ev]; simp [pt]
  · rw [Qs_add h2, Qs_ev, Qs_ev, h0, h1, Bp_ev_ev]; simp [pt]

section Normal

variable (s : Fin m) (c : Fin m → K)

/-- `Σ_{j ≠ s} c_j e_{j1}`. -/
noncomputable def sT : Lt m → K :=
  ∑ j, (if j = s then 0 else c j) • (ev ((j, true) : Lt m) : Lt m → K)

variable (h h' : Lt m → K) (d : Fin m → K)

/-- The new basis vectors. -/
noncomputable def uB (x : Lt m) : Lt m → K :=
  if x.1 = s then (if x.2 then h' + sT s c else h)
  else (if x.2 then ev x + d x.1 • ev (pt x) + (d x.1 * c x.1) • h else ev x + c x.1 • h)

/-- The matrix with the columns `uB x`. -/
noncomputable def MB : Matrix (Lt m) (Lt m) K := Matrix.of fun y x => uB s c h h' d x y

theorem MB_ev (x : Lt m) : MB s c h h' d *ᵥ ev x = uB s c h h' d x := by
  funext y; simp [MB, Matrix.mulVec, dotProduct, Pi.single_apply]

variable {s c h h' d}

theorem Bp_sumT (w : Fin m → K) (v : Lt m → K) :
    Bp v (∑ j, w j • (ev ((j, true) : Lt m) : Lt m → K)) = ∑ j, w j * v (j, false) := by
  have e : ∀ t : Finset (Fin m), Bp v (∑ j ∈ t, w j • (ev ((j, true) : Lt m) : Lt m → K)) =
      ∑ j ∈ t, w j * v (j, false) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      unfold Bp; simp
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Bp_add, ih, Bp_smul, Bp_ev]
      simp [pt]
  exact e Finset.univ

theorem Bp_v_sT (v : Lt m → K) (hv : ∀ x : Lt m, x.1 ≠ s → v x = 0) : Bp v (sT s c) = 0 := by
  rw [sT, Bp_sumT]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = s
  · simp [hj]
  · rw [hv (j, false) hj, mul_zero]

theorem Bp_ev_sT (x : Lt m) : Bp (ev x) (sT s c) = if x.2 = false ∧ x.1 ≠ s then c x.1 else 0 := by
  rw [sT, Bp_sumT]
  obtain ⟨i, b⟩ := x
  rw [Finset.sum_eq_single i]
  · cases b <;> by_cases hi : i = s <;> simp [hi]
  · intro j _ hj
    have : ((j, false) : Lt m) ≠ (i, b) := fun e => hj (congrArg Prod.fst e)
    simp [Ne.symm this]
  · simp

variable (h2 : (2 : K) = 0) (hh : ∀ x : Lt m, x.1 ≠ s → h x = 0)
  (hh' : ∀ x : Lt m, x.1 ≠ s → h' x = 0) (hB : Bp h h' = 1)
include h2 hh hh' hB

omit h2 hh' hB in
theorem Bp_ev_h {x : Lt m} (hx : x.1 ≠ s) : Bp (ev x) h = 0 := by
  rw [Bp_ev_left]; exact hh _ (by rw [pt_fst]; exact hx)

omit h2 hh hB in
theorem Bp_ev_h' {x : Lt m} (hx : x.1 ≠ s) : Bp (ev x) h' = 0 := by
  rw [Bp_ev_left]; exact hh' _ (by rw [pt_fst]; exact hx)

omit hh' hB in
theorem pair_u0_u0 {i j : Fin m} (hi : i ≠ s) (hj : j ≠ s) :
    Bp ((ev ((i, false) : Lt m) : Lt m → K) + c i • h) (ev (j, false) + c j • h) = 0 := by
  have hj' : ((j, false) : Lt m).1 ≠ s := hj
  have hi' : ((i, false) : Lt m).1 ≠ s := hi
  rw [Bp_add, Bp_add_left, Bp_add_left, Bp_smul, Bp_smul, Bp_smul_left, Bp_smul_left,
    Bp_ev_h hh hi', Bp_comm h (ev _), Bp_ev_h hh hj', Bp_self h2 h, Bp_ev_ev]
  simp [pt]

omit hh' hB in
theorem pair_u0_u1 {i j : Fin m} (hi : i ≠ s) (hj : j ≠ s) :
    Bp ((ev ((i, false) : Lt m) : Lt m → K) + c i • h)
      (ev (j, true) + d j • ev (j, false) + (d j * c j) • h) = if i = j then 1 else 0 := by
  have hj' : ((j, false) : Lt m).1 ≠ s := hj
  have hj'' : ((j, true) : Lt m).1 ≠ s := hj
  have hi' : ((i, false) : Lt m).1 ≠ s := hi
  simp only [Bp_add, Bp_add_left, Bp_smul, Bp_smul_left, Bp_ev_h hh hi',
    Bp_comm h (ev _), Bp_ev_h hh hj', Bp_ev_h hh hj'', Bp_self h2 h, Bp_ev_ev]
  by_cases hij : i = j
  · subst hij; simp [pt]
  · simp [pt, hij, Ne.symm hij]

omit hh' hB in
theorem pair_u1_u1 {i j : Fin m} (hi : i ≠ s) (hj : j ≠ s) :
    Bp ((ev ((i, true) : Lt m) : Lt m → K) + d i • ev (i, false) + (d i * c i) • h)
      (ev (j, true) + d j • ev (j, false) + (d j * c j) • h) = 0 := by
  have hj' : ((j, false) : Lt m).1 ≠ s := hj
  have hj'' : ((j, true) : Lt m).1 ≠ s := hj
  have hi' : ((i, false) : Lt m).1 ≠ s := hi
  have hi'' : ((i, true) : Lt m).1 ≠ s := hi
  simp only [Bp_add, Bp_add_left, Bp_smul, Bp_smul_left, Bp_ev_h hh hi',
    Bp_ev_h hh hi'', Bp_comm h (ev _), Bp_ev_h hh hj',
    Bp_ev_h hh hj'', Bp_self h2 h, Bp_ev_ev]
  by_cases hij : i = j
  · subst hij; simp [pt]; linear_combination d i * h2
  · simp [pt, Ne.symm hij]

theorem pair_u0_s1 {i : Fin m} (hi : i ≠ s) :
    Bp ((ev ((i, false) : Lt m) : Lt m → K) + c i • h) (h' + sT s c) = 0 := by
  have hi' : ((i, false) : Lt m).1 ≠ s := hi
  rw [Bp_add, Bp_add_left, Bp_add_left, Bp_smul_left, Bp_smul_left, Bp_ev_h' hh' hi', hB,
    Bp_ev_sT, Bp_v_sT h hh]
  simp [hi]
  linear_combination c i * h2

theorem pair_u1_s1 {i : Fin m} (hi : i ≠ s) :
    Bp ((ev ((i, true) : Lt m) : Lt m → K) + d i • ev (i, false) + (d i * c i) • h)
      (h' + sT s c) = 0 := by
  have hi' : ((i, false) : Lt m).1 ≠ s := hi
  have hi'' : ((i, true) : Lt m).1 ≠ s := hi
  simp only [Bp_add, Bp_add_left, Bp_smul_left, Bp_ev_h' hh' hi',
    Bp_ev_h' hh' hi'', hB, Bp_ev_sT, Bp_v_sT h hh]
  simp [hi]
  linear_combination d i * c i * h2

/-- **The new basis is symplectic.** -/
theorem pairU (x y : Lt m) :
    Bp (uB s c h h' d x) (uB s c h h' d y) = Bp (ev x : Lt m → K) (ev y) := by
  have hs1 : Bp h (h' + sT s c) = 1 := by rw [Bp_add, hB, Bp_v_sT h hh, add_zero]
  have sym : ∀ v w : Lt m → K, Bp v w = Bp w v := Bp_comm
  have u0h : ∀ i, i ≠ s → Bp ((ev ((i, false) : Lt m) : Lt m → K) + c i • h) h = 0 := fun i hi => by
    rw [Bp_add_left, Bp_smul_left, Bp_ev_h hh (show ((i, false) : Lt m).1 ≠ s from hi),
      Bp_self h2 h]; ring
  have u1h : ∀ i, i ≠ s → Bp ((ev ((i, true) : Lt m) : Lt m → K) + d i • ev (i, false) +
      (d i * c i) • h) h = 0 := fun i hi => by
    rw [Bp_add_left, Bp_add_left, Bp_smul_left, Bp_smul_left,
      Bp_ev_h hh (show ((i, false) : Lt m).1 ≠ s from hi),
      Bp_ev_h hh (show ((i, true) : Lt m).1 ≠ s from hi), Bp_self h2 h]; ring
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  rw [Bp_ev_ev]
  by_cases hi : i = s <;> by_cases hj : j = s
  · subst hi; subst hj
    cases a <;> cases b <;> simp only [uB, Bool.false_eq_true, ↓reduceIte]
    · rw [Bp_self h2 h]; simp [pt]
    · rw [hs1]; simp [pt]
    · rw [sym, hs1]; simp [pt]
    · rw [Bp_self h2]; simp [pt]
  · subst hi
    cases a <;> cases b <;> simp only [uB, hj, Bool.false_eq_true, ↓reduceIte,
      pt_true, pt_false]
    · rw [sym, u0h j hj]; simp [hj]
    · rw [sym, u1h j hj]; simp [hj]
    · rw [sym, pair_u0_s1 h2 hh hh' hB hj]; simp [hj]
    · rw [sym, pair_u1_s1 h2 hh hh' hB hj]; simp [hj]
  · subst hj
    cases a <;> cases b <;> simp only [uB, hi, Bool.false_eq_true, ↓reduceIte,
      pt_true, pt_false]
    · rw [u0h i hi]; simp [Ne.symm hi]
    · rw [pair_u0_s1 h2 hh hh' hB hi]; simp [Ne.symm hi]
    · rw [u1h i hi]; simp [Ne.symm hi]
    · rw [pair_u1_s1 h2 hh hh' hB hi]; simp [Ne.symm hi]
  · cases a <;> cases b <;> simp only [uB, hi, hj, Bool.false_eq_true, ↓reduceIte,
      pt_true, pt_false]
    · rw [pair_u0_u0 h2 hh hi hj]; simp
    · rw [pair_u0_u1 h2 hh hi hj]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · rw [sym, pair_u0_u1 h2 hh hj hi]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Ne.symm hij]
    · rw [pair_u1_u1 h2 hh hi hj]; simp

omit hh' hB in
theorem qU_good {q₀ : Lt m → K} (hc : ∀ i, i ≠ s → c i ^ 2 * Qs q₀ h = q₀ (i, false))
    (hd : ∀ i, d i = q₀ (i, true)) {x : Lt m} (hx : x.1 ≠ s) :
    Qs q₀ (uB s c h h' d x) = 0 := by
  obtain ⟨i, a⟩ := x
  have hi : i ≠ s := hx
  have hi0 : ((i, false) : Lt m).1 ≠ s := hi
  have hi1 : ((i, true) : Lt m).1 ≠ s := hi
  cases a
  · simp only [uB, hi, Bool.false_eq_true, ↓reduceIte]
    rw [Qs_add h2, Qs_ev, Qs_smul, Bp_smul, Bp_ev_h hh hi0, hc i hi]
    linear_combination q₀ (i, false) * h2
  · simp only [uB, hi, ↓reduceIte, pt_true]
    simp only [Qs_add h2, Qs_ev, Qs_smul, Bp_add_left, Bp_smul, Bp_smul_left, Bp_ev_ev,
      Bp_ev_h hh hi0, Bp_ev_h hh hi1, pt_true, ite_true, mul_pow]
    linear_combination -(hd i) + d i ^ 2 * hc i hi + (d i + d i ^ 2 * q₀ (i, false)) * h2

end Normal

theorem Jm_mul_Jm (h2 : (2 : K) = 0) : (Jm : Matrix (Lt m) (Lt m) K) * Jm = 1 := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (pt x)]
  · simp only [Jm_apply, sg_two h2, ite_true, one_mul, pt_pt, Matrix.one_apply]
    by_cases h : z = x
    · simp [h]
    · simp [h, Ne.symm h]
  · intro y _ hy; simp [Jm_apply, hy]
  · simp

theorem mat_entry (A : Matrix (Lt m) (Lt m) K) (x y : Lt m) : A x y = ev x ⬝ᵥ (A *ᵥ ev y) := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem dot_transpose {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β K) (v : β → K)
    (y : α → K) :
    (M *ᵥ v) ⬝ᵥ y = v ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **The normal form of a quadratic form with polar form `Jm`** (characteristic two, square
roots): a symplectic change of basis makes the values vanish off one class `s`. -/
theorem exists_normalQ (h2 : (2 : K) = 0) (hsq : ∀ t : K, ∃ r, r ^ 2 = t) (q₀ : Lt m → K)
    (s : Fin m) :
    ∃ (M M' : Matrix (Lt m) (Lt m) K) (q : Lt m → K), M * M' = 1 ∧ M' * M = 1 ∧
      Mᵀ * Jm * M = Jm ∧ (∀ x : Lt m, x.1 ≠ s → q x = 0) ∧ ∀ w, Qs q₀ (M *ᵥ w) = Qs q w := by
  obtain ⟨h, h', hh, hh', hB, hα⟩ := exists_helper h2 q₀ s
  choose c hc using fun i : Fin m => hsq (q₀ (i, false) / Qs q₀ h)
  have hc' : ∀ i, i ≠ s → c i ^ 2 * Qs q₀ h = q₀ (i, false) := fun i _ => by
    rw [hc i, div_mul_cancel₀ _ hα]
  set d : Fin m → K := fun i => q₀ (i, true)
  set M := MB s c h h' d with hMdef
  have hMJ : Mᵀ * Jm * M = Jm := by
    ext x y
    refine (mat_entry _ x y).trans (Eq.trans ?_ (mat_entry _ x y).symm)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← dot_transpose, MB_ev, MB_ev,
      dot_Jm h2, dot_Jm h2, pairU h2 hh hh' hB]
  set M' := Jm * Mᵀ * Jm
  have hM'M : M' * M = 1 := by
    calc M' * M = Jm * (Mᵀ * Jm * M) := by simp only [M', Matrix.mul_assoc]
      _ = 1 := by rw [hMJ, Jm_mul_Jm h2]
  refine ⟨M, M', fun x => Qs q₀ (M *ᵥ ev x), mul_eq_one_comm.1 hM'M, hM'M, hMJ,
    fun x hx => ?_, fun w => ?_⟩
  · show Qs q₀ (M *ᵥ ev x) = 0
    rw [MB_ev]; exact qU_good h2 hh hc' (fun i => rfl) hx
  · refine quad_unique Bp (f := fun w => Qs q₀ (M *ᵥ w)) (g := Qs (fun x => Qs q₀ (M *ᵥ ev x)))
      (fun v w => ?_) (fun v w => Qs_add h2 _ v w) (fun t v => ?_) (fun t v => Qs_smul _ v t)
      (fun x => by simp only [Qs_ev]) w
    · rw [Matrix.mulVec_add, Qs_add h2, ← dot_Jm h2, dot_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hMJ, dot_Jm h2]
    · rw [Matrix.mulVec_smul, Qs_smul]

end GroupIso.W21Ax

section Coords

open GroupIso.W14Ax GroupIso.W18Ax GroupIso.W21Ax GroupIso.Classical Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **Standard coordinates for a quadratic form in characteristic two**: a symplectic basis of the
twisted polar form in which the twisted quadratic form `v ↦ vᵀ U^{[b]} v` (`U = qMat Q`) is the
standard form `Qs q` with `q` vanishing off one class `s`. -/
theorem GroupIso.W21Ax.exists_coordsQ2 (hp : p = 2) (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hn : 0 < n) (b : ℕ) :
    ∃ (m : ℕ) (s : Fin m) (q : Lt m → K) (R : Matrix (Fin n) (Lt m) K)
      (R' : Matrix (Lt m) (Fin n) K), 2 * m = n ∧ R * R' = 1 ∧ R' * R = 1 ∧
      Rᵀ * GroupIso.W13Ax.twM (p := p) b (polarMat Q) * R = Jm ∧
      (∀ x : Lt m, x.1 ≠ s → q x = 0) ∧
      ∀ w, (R *ᵥ w) ⬝ᵥ (GroupIso.W13Ax.twM (p := p) b (qMat Q) *ᵥ (R *ᵥ w)) = Qs q w := by
  subst hp
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hsq : ∀ t : K, ∃ r, r ^ 2 = t := fun t => by
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) t
    exact ⟨r, by rw [hr, sq]⟩
  set Bb := GroupIso.W13Ax.twM (p := 2) b (polarMat Q) with hBb
  set Ub := GroupIso.W13Ax.twM (p := 2) b (qMat Q) with hUb
  have hUB : Ub + Ubᵀ = Bb := by
    rw [hUb, hBb, ← W14Ax.twM_transpose, ← qMat_add_transpose Q]
    ext i j; simp [GroupIso.W13Ax.twM]
  have hBsym : Bbᵀ = Bb := by rw [hBb, ← W14Ax.twM_transpose, polarMat_transpose]
  have hBt : Bbᵀ = -Bb := by rw [hBsym, neg_eq_of_add_eq_zero_left (add_self_vec h2 Bb)]
  have hBd : ∀ i, Bb i i = 0 := fun i => by
    simp [hBb, GroupIso.W13Ax.twM, polarMat_diag]
  have hBu : IsUnit Bb.det := by
    rw [hBb, GroupIso.W13Ax.twM_det]; exact (isUnit_polarMat_det Q hV).map _
  obtain ⟨m, R₀, R₀', hn2, h₁, h₂, hRJ⟩ := exists_stdCoords hBt hBd hBu
  have hm : 0 < m := by omega
  set s : Fin m := ⟨0, hm⟩
  set q₀ : Lt m → K := fun x => (R₀ *ᵥ ev x) ⬝ᵥ (Ub *ᵥ (R₀ *ᵥ ev x))
  have key : ∀ w, (R₀ *ᵥ w) ⬝ᵥ (Ub *ᵥ (R₀ *ᵥ w)) = Qs q₀ w := by
    intro w
    refine quad_unique Bp (f := fun w => (R₀ *ᵥ w) ⬝ᵥ (Ub *ᵥ (R₀ *ᵥ w))) (g := Qs q₀)
      (fun v w => ?_) (fun v w => Qs_add h2 _ v w) (fun t v => ?_) (fun t v => Qs_smul _ v t)
      (fun x => by simp only [Qs_ev, q₀]) w
    · have e1 : (R₀ *ᵥ w) ⬝ᵥ (Ub *ᵥ (R₀ *ᵥ v)) = (R₀ *ᵥ v) ⬝ᵥ (Ubᵀ *ᵥ (R₀ *ᵥ w)) := by
        rw [dotProduct_comm, dot_transpose]
      have e2 : (R₀ *ᵥ v) ⬝ᵥ (Ub *ᵥ (R₀ *ᵥ w)) + (R₀ *ᵥ v) ⬝ᵥ (Ubᵀ *ᵥ (R₀ *ᵥ w)) = Bp v w := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, hUB, ← dot_Jm h2, ← hRJ, dot_transpose,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        e1, ← e2]
      ring
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      ring
  obtain ⟨M, M', q, hMM', hM'M, hMJ, hq, hQ⟩ := exists_normalQ h2 hsq q₀ s
  refine ⟨m, s, q, R₀ * M, M' * R₀', hn2, ?_, ?_, ?_, hq, fun w => ?_⟩
  · calc R₀ * M * (M' * R₀') = R₀ * (M * M') * R₀' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMM', Matrix.mul_one, h₁]
  · calc M' * R₀' * (R₀ * M) = M' * (R₀' * R₀) * M := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₂, Matrix.mul_one, hM'M]
  · calc (R₀ * M)ᵀ * Bb * (R₀ * M) = Mᵀ * (R₀ᵀ * Bb * R₀) * M := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jm := by rw [hRJ, hMJ]
  · rw [← Matrix.mulVec_mulVec, key, hQ]

end Coords
