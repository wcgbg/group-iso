import GroupIso.ThreeTensor.Alg3.W15Ax.OWeights

/-!
# The weights `3ε_a`, `2ε_a + ε_b`, `ε_a + ε_b + ε_c` of the orthogonal cube

For the three weights of `cubic:weight-multiplicities` (`a = 3ε_1`, `b = 2ε_1 + ε_2`, `c = ε_1 + ε_2 + ε_3`,
for hyperbolic letters of distinct classes), in the orthogonal cube:

* the derivation of a root vector in coordinates (`dvR_apply`);
* a vector of weight `ε_a + ε_b + ε_c` killed by the raising root vectors `R a b`, `R b c` is a
  multiple of the alternating tensor (`lowO_C`); a vector of weight `2ε_a + ε_b` killed by `R a b`
  has coefficient sum zero (`lowO_B`); the weight space of `3ε_a` is a line (`lowO_A`);
* root vectors move between these weights (`suppO_T2_of_T1`, …).

These are the multiplicity computations `(***)` of `cubic:weight-multiplicities` for the orthogonal
groups. All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

theorem sum_R (x y u : OL m k) (F : OL m k → K) :
    ∑ s, (R d x y : Matrix (OL m k) (OL m k) K) u s * F s =
      (if u = x then F y else 0) - gs d x / gs d y * (if u = ptO y then F (ptO x) else 0) := by
  simp only [R_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  · by_cases h : u = x
    · subst h; simp
    · have h' : x ≠ u := fun e => h e.symm
      simp [h, h']
  · congr 1
    by_cases h : u = ptO y
    · subst h; simp
    · have h' : ptO y ≠ u := fun e => h e.symm
      simp [h, h']

/-- **The derivation of a root vector in coordinates.** -/
theorem dvR_apply (x y : OL m k) (w : I3 (OL m k) → K) (u v t : OL m k) :
    (dv (R d x y) *ᵥ w) (u, v, t) =
      ((if u = x then w (y, v, t) else 0) -
          gs d x / gs d y * (if u = ptO y then w (ptO x, v, t) else 0)) +
        ((if v = x then w (u, y, t) else 0) -
          gs d x / gs d y * (if v = ptO y then w (u, ptO x, t) else 0)) +
        ((if t = x then w (u, v, y) else 0) -
          gs d x / gs d y * (if t = ptO y then w (u, v, ptO x) else 0)) := by
  rw [dv_apply, sum_R, sum_R, sum_R]

/-- The alternating tensor of three hyperbolic letters. -/
def altO (a b c : Lt m) : I3 (OL m k) → K :=
  bv (.inl a, .inl b, .inl c) - bv (.inl a, .inl c, .inl b) - bv (.inl b, .inl a, .inl c) +
    bv (.inl b, .inl c, .inl a) + bv (.inl c, .inl a, .inl b) - bv (.inl c, .inl b, .inl a)

theorem altO_ne_zero {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    (altO a b c : I3 (OL m k) → K) ≠ 0 := by
  have nab : a ≠ b := ne_of_fst_ne hab
  have nac : a ≠ c := ne_of_fst_ne hac
  have nbc : b ≠ c := ne_of_fst_ne hbc
  intro h
  have := congrFun h (.inl a, .inl b, .inl c)
  simp [altO, nab, nac, nbc, Ne.symm nab, Ne.symm nac, Ne.symm nbc] at this

/-- A vector of weight `ε_a + ε_b + ε_c` killed by `R a b` and `R b c` is alternating. -/
theorem lowO_C {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    {w : I3 (OL m k) → K} (hw : SuppO (fun i => wz a i + wz b i + wz c i) w)
    (h1 : dv (R d (.inl a) (.inl b)) *ᵥ w = 0) (h2 : dv (R d (.inl b) (.inl c)) *ᵥ w = 0) :
    w = w (.inl a, .inl b, .inl c) • altO a b c := by
  have nab : a ≠ b := ne_of_fst_ne hab
  have nac : a ≠ c := ne_of_fst_ne hac
  have nbc : b ≠ c := ne_of_fst_ne hbc
  have pab : a ≠ pt b := ne_pt_of_fst_ne hab
  have pac : a ≠ pt c := ne_pt_of_fst_ne hac
  have pbc : b ≠ pt c := ne_pt_of_fst_ne hbc
  have pba : b ≠ pt a := ne_pt_of_fst_ne (Ne.symm hab)
  have pca : c ≠ pt a := ne_pt_of_fst_ne (Ne.symm hac)
  have pcb : c ≠ pt b := ne_pt_of_fst_ne (Ne.symm hbc)
  have r1 := congrFun h1 (.inl a, .inl a, .inl c)
  have r2 := congrFun h1 (.inl a, .inl c, .inl a)
  have r3 := congrFun h1 (.inl c, .inl a, .inl a)
  have r4 := congrFun h2 (.inl a, .inl b, .inl b)
  have r5 := congrFun h2 (.inl b, .inl a, .inl b)
  have r6 := congrFun h2 (.inl b, .inl b, .inl a)
  simp only [dvR_apply, Pi.zero_apply] at r1 r2 r3 r4 r5 r6
  simp [nab, pab, pac, pbc, pcb, Ne.symm nac] at r1 r2 r3 r4 r5 r6
  funext ι
  by_cases hι : wtO ι = fun i => wz a i + wz b i + wz c i
  · rcases eqO_T1 hab hac hbc hι with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [altO, nab, nac, nbc, Ne.symm nab, Ne.symm nac, Ne.symm nbc] <;>
      first
        | linear_combination r1 | linear_combination r4 | linear_combination r2 - r4
        | linear_combination r5 - r1 | linear_combination r3 - r5 + r1
  · have hne : ∀ σ : I3 (OL m k), wtO σ = (fun i => wz a i + wz b i + wz c i) → ι ≠ σ :=
      fun σ hσ e => hι (e ▸ hσ)
    have e1 := hne (.inl a, .inl b, .inl c) (by funext i; simp [wtO])
    have e2 := hne (.inl a, .inl c, .inl b) (by funext i; simp [wtO]; ring)
    have e3 := hne (.inl b, .inl a, .inl c) (by funext i; simp [wtO]; ring)
    have e4 := hne (.inl b, .inl c, .inl a) (by funext i; simp [wtO]; ring)
    have e5 := hne (.inl c, .inl a, .inl b) (by funext i; simp [wtO]; ring)
    have e6 := hne (.inl c, .inl b, .inl a) (by funext i; simp [wtO]; ring)
    rw [hw ι hι]
    simp [altO, e1, e2, e3, e4, e5, e6]

theorem lowO_B {a b : Lt m} (hab : a.1 ≠ b.1) {w : I3 (OL m k) → K}
    (h : dv (R d (.inl a) (.inl b)) *ᵥ w = 0) :
    w (.inl b, .inl a, .inl a) + w (.inl a, .inl b, .inl a) + w (.inl a, .inl a, .inl b) = 0 := by
  have r := congrFun h (.inl a, .inl a, .inl a)
  simp only [dvR_apply, Pi.zero_apply] at r
  simpa [ne_pt_of_fst_ne hab] using r

theorem lowO_A {a : Lt m} {w : I3 (OL m k) → K} (hw : SuppO (fun i => 3 * wz a i) w) :
    w = w (.inl a, .inl a, .inl a) • bv (.inl a, .inl a, .inl a) := by
  funext ι
  by_cases hι : wtO ι = fun i => 3 * wz a i
  · rw [eqO_T3 hι]; simp
  · have hne : ι ≠ (.inl a, .inl a, .inl a) := fun e => hι (by rw [e]; funext i; simp [wtO]; ring)
    rw [hw ι hι]; simp [hne]

theorem decompO_T2 {a b : Lt m} (hab : a.1 ≠ b.1) {w : I3 (OL m k) → K}
    (hw : SuppO (fun i => 2 * wz a i + wz b i) w) :
    w = w (.inl a, .inl a, .inl b) • bv (.inl a, .inl a, .inl b) +
      w (.inl a, .inl b, .inl a) • bv (.inl a, .inl b, .inl a) +
      w (.inl b, .inl a, .inl a) • bv (.inl b, .inl a, .inl a) := by
  have nab : a ≠ b := ne_of_fst_ne hab
  funext ι
  by_cases h : wtO ι = fun i => 2 * wz a i + wz b i
  · rcases eqO_T2 hab h with rfl | rfl | rfl <;> simp [nab, Ne.symm nab]
  · have e1 : ι ≠ (.inl a, .inl a, .inl b) := fun e => h (by rw [e]; funext i; simp [wtO]; ring)
    have e2 : ι ≠ (.inl a, .inl b, .inl a) := fun e => h (by rw [e]; funext i; simp [wtO]; ring)
    have e3 : ι ≠ (.inl b, .inl a, .inl a) := fun e => h (by rw [e]; funext i; simp [wtO]; ring)
    rw [hw ι h]; simp [e1, e2, e3]

theorem suppO_congr {μ ν : Fin m → ℤ} {f : I3 (OL m k) → K} (h : SuppO μ f) (e : μ = ν) :
    SuppO ν f := e ▸ h

/-! ## Root vectors between the weights -/

theorem suppO_T2_of_T1 {a b c : Lt m} {w : I3 (OL m k) → K}
    (hw : SuppO (fun i => wz a i + wz b i + wz c i) w) :
    SuppO (fun i => 2 * wz a i + wz c i) (dv (R d (.inl a) (.inl b)) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp; ring)

theorem suppO_T2_of_T1' {a b c : Lt m} {w : I3 (OL m k) → K}
    (hw : SuppO (fun i => wz a i + wz b i + wz c i) w) :
    SuppO (fun i => 2 * wz b i + wz a i) (dv (R d (.inl b) (.inl c)) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp; ring)

theorem suppO_T3_of_T2 {a b : Lt m} {w : I3 (OL m k) → K}
    (hw : SuppO (fun i => 2 * wz a i + wz b i) w) :
    SuppO (fun i => 3 * wz a i) (dv (R d (.inl a) (.inl b)) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp; ring)

theorem suppO_T1_of_C {a b e : Lt m} {w : I3 (OL m k) → K} (hw : SuppO (wz a) w) :
    SuppO (fun i => wz a i + wz b i + wz e i) (dv (R d (.inl b) (.inl (pt e))) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp [wz_pt]; ring)

theorem suppO_T2_of_C {a b : Lt m} {w : I3 (OL m k) → K} (hw : SuppO (wz a) w) :
    SuppO (fun i => 2 * wz a i + wz b i) (dv (R d (.inl a) (.inl (pt b))) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp [wz_pt]; ring)

theorem suppO_B_of_C {a c : Lt m} (z : Fin k) {w : I3 (OL m k) → K} (hw : SuppO (wz a) w) :
    SuppO (fun i => wz a i + wz c i) (dv (R d (.inl c) (.inr z)) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp)

theorem suppO_B_of_D {b e : Lt m} {w : I3 (OL m k) → K} (hw : SuppO 0 w) :
    SuppO (fun i => wz b i + wz e i) (dv (R d (.inl b) (.inl (pt e))) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp [wz_pt])

theorem suppO_B_of_DD {b c : Lt m} (z z' : Fin k) {w : I3 (OL m k) → K} (hw : SuppO 0 w) :
    SuppO (fun i => wz b i + wz c i)
      (dv (R d (.inl c) (.inr z')) *ᵥ (dv (R d (.inl b) (.inr z)) *ᵥ w)) :=
  suppO_congr (suppO_dv_R _ _ (suppO_dv_R _ _ hw)) (by funext i; simp [add_comm])

theorem suppO_T_of_B {μ : Fin m → ℤ} {c : Lt m} (z : Fin k) {w : I3 (OL m k) → K}
    (hw : SuppO μ w) : SuppO (μ + wz c) (dv (R d (.inl c) (.inr z)) *ᵥ w) :=
  suppO_congr (suppO_dv_R _ _ hw) (by funext i; simp)

end GroupIso.W15Ax
