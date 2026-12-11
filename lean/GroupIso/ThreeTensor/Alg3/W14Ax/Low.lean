import GroupIso.ThreeTensor.Alg3.W14Ax.Contract

/-!
# The weights `3ε_a`, `2ε_a + ε_b`, `ε_a + ε_b + ε_c` of the symplectic cube

For the three weights of `cubic:weight-multiplicities` (`a = 3ε_1`, `b = 2ε_1 + ε_2`, `c = ε_1 + ε_2 + ε_3`,
here for arbitrary letters of distinct classes):

* a vector of weight `ε_a + ε_b + ε_c` killed by the raising root vectors `rv a b`, `rv b c` is a
  multiple of the alternating tensor `alt a b c` (`low_C`);
* a vector of weight `2ε_a + ε_b` killed by `rv a b` has coefficient sum zero (`low_B`);
* the weight space of `3ε_a` is the line of `e_a ⊗ e_a ⊗ e_a` (`low_A`);
* the triples without partners are of these three kinds (`noPair_cases`), and the root vectors
  move between the kinds (`supp_T1_of_T4`, …).

These are the multiplicity computations `(***)` of `cubic:weight-multiplicities` in the symplectic case.
All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The alternating tensor `Σ_σ sgn σ e_{σa} ⊗ e_{σb} ⊗ e_{σc}`. -/
def alt (a b c : Lt m) : I3 (Lt m) → K :=
  bv (a, b, c) - bv (a, c, b) - bv (b, a, c) + bv (b, c, a) + bv (c, a, b) - bv (c, b, a)

theorem supp_congr {μ ν : Fin m → ℤ} {f : I3 (Lt m) → K} (h : Supp μ f) (e : μ = ν) :
    Supp ν f := e ▸ h

/-- A vector of weight `ε_a + ε_b + ε_c` killed by `rv a b` and `rv b c` is alternating. -/
theorem low_C {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    {w : I3 (Lt m) → K} (hw : Supp (fun i => wz a i + wz b i + wz c i) w)
    (h1 : dv (rv a b) *ᵥ w = 0) (h2 : dv (rv b c) *ᵥ w = 0) : w = w (a, b, c) • alt a b c := by
  have nab : a ≠ b := ne_of_fst_ne hab
  have nac : a ≠ c := ne_of_fst_ne hac
  have nbc : b ≠ c := ne_of_fst_ne hbc
  have pab : a ≠ pt b := ne_pt_of_fst_ne hab
  have pac : a ≠ pt c := ne_pt_of_fst_ne hac
  have pbc : b ≠ pt c := ne_pt_of_fst_ne hbc
  have pba : b ≠ pt a := ne_pt_of_fst_ne (Ne.symm hab)
  have pca : c ≠ pt a := ne_pt_of_fst_ne (Ne.symm hac)
  have pcb : c ≠ pt b := ne_pt_of_fst_ne (Ne.symm hbc)
  have r1 := congrFun h1 (a, a, c)
  have r2 := congrFun h1 (a, c, a)
  have r3 := congrFun h1 (c, a, a)
  have r4 := congrFun h2 (a, b, b)
  have r5 := congrFun h2 (b, a, b)
  have r6 := congrFun h2 (b, b, a)
  simp only [dv_rv_apply, Pi.zero_apply] at r1 r2 r3 r4 r5 r6
  simp [nab, pab, pac, pbc, pcb, Ne.symm nac] at r1 r2 r3 r4 r5 r6
  funext ι
  by_cases hι : wt ι = fun i => wz a i + wz b i + wz c i
  · rcases eq_of_wt_T1 hab hac hbc hι with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [alt, nab, nac, nbc, Ne.symm nab, Ne.symm nac, Ne.symm nbc] <;>
      first
        | linear_combination r1 | linear_combination r4 | linear_combination r2 - r4
        | linear_combination r5 - r1 | linear_combination r3 - r5 + r1
  · have hne : ∀ σ : I3 (Lt m), wt σ = (fun i => wz a i + wz b i + wz c i) → ι ≠ σ :=
      fun σ hσ e => hι (e ▸ hσ)
    have e1 := hne (a, b, c) (by funext i; simp [wt])
    have e2 := hne (a, c, b) (by funext i; simp [wt]; ring)
    have e3 := hne (b, a, c) (by funext i; simp [wt]; ring)
    have e4 := hne (b, c, a) (by funext i; simp [wt]; ring)
    have e5 := hne (c, a, b) (by funext i; simp [wt]; ring)
    have e6 := hne (c, b, a) (by funext i; simp [wt]; ring)
    rw [hw ι hι]
    simp [alt, e1, e2, e3, e4, e5, e6]

theorem low_B {a b : Lt m} (hab : a.1 ≠ b.1) {w : I3 (Lt m) → K}
    (h : dv (rv a b) *ᵥ w = 0) : w (b, a, a) + w (a, b, a) + w (a, a, b) = 0 := by
  have r := congrFun h (a, a, a)
  simp only [dv_rv_apply, Pi.zero_apply] at r
  simpa [ne_pt_of_fst_ne hab] using r

theorem low_A {a : Lt m} {w : I3 (Lt m) → K} (hw : Supp (fun i => 3 * wz a i) w) :
    w = w (a, a, a) • bv (a, a, a) := by
  funext ι
  by_cases hι : wt ι = fun i => 3 * wz a i
  · rw [eq_of_wt_T3 hι]; simp
  · have hne : ι ≠ (a, a, a) := fun e => hι (by rw [e]; funext i; simp [wt]; ring)
    rw [hw ι hι]; simp [hne]

/-! ## The kinds of triples without partners -/

theorem noPair_cases {ι : I3 (Lt m)} (h : NoPair ι) :
    (ι.1.1 ≠ ι.2.1.1 ∧ ι.1.1 ≠ ι.2.2.1 ∧ ι.2.1.1 ≠ ι.2.2.1) ∨
    (ι.2.1 = ι.1 ∧ ι.1.1 ≠ ι.2.2.1) ∨ (ι.2.2 = ι.1 ∧ ι.1.1 ≠ ι.2.1.1) ∨
    (ι.2.2 = ι.2.1 ∧ ι.2.1.1 ≠ ι.1.1) ∨ (ι.2.1 = ι.1 ∧ ι.2.2 = ι.1) := by
  obtain ⟨x, y, z⟩ := ι
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3 ⊢
  by_cases e1 : x.1 = y.1 <;> by_cases e2 : x.1 = z.1 <;> by_cases e3 : y.1 = z.1
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨eq_of_same_class e1.symm h1, eq_of_same_class e2.symm h2⟩)))
  · exact absurd (e1.symm.trans e2) e3
  · exact absurd (e1.trans e3) e2
  · exact Or.inr (Or.inl ⟨eq_of_same_class e1.symm h1, e2⟩)
  · exact absurd (e2.trans e3.symm) e1
  · exact Or.inr (Or.inr (Or.inl ⟨eq_of_same_class e2.symm h2, e1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eq_of_same_class e3.symm h3, fun e => e1 e.symm⟩)))
  · exact Or.inl ⟨e1, e2, e3⟩

theorem wt_T1 (x y z : Lt m) : wt (x, y, z) = fun i => wz x i + wz y i + wz z i := rfl

theorem wt_T2a (x z : Lt m) : wt (x, x, z) = fun i => 2 * wz x i + wz z i := by
  funext i; simp [wt]; ring

theorem wt_T2b (x y : Lt m) : wt (x, y, x) = fun i => 2 * wz x i + wz y i := by
  funext i; simp [wt]; ring

theorem wt_T2c (x y : Lt m) : wt (x, y, y) = fun i => 2 * wz y i + wz x i := by
  funext i; simp [wt]; ring

theorem wt_T3 (x : Lt m) : wt (x, x, x) = fun i => 3 * wz x i := by
  funext i; simp [wt]; ring

/-! ## Root vectors between the kinds of weights -/

theorem supp_T1_of_T4 {a b d : Lt m} {w : I3 (Lt m) → K} (hw : Supp (wz a) w) :
    Supp (fun i => wz a i + wz b i + wz d i) (dv (rv b (pt d)) *ᵥ w) :=
  supp_congr (supp_dv (rv_shift b (pt d)) hw) (by funext i; simp [wz_pt]; ring)

theorem supp_T2_of_T4 {a b : Lt m} {w : I3 (Lt m) → K} (hw : Supp (wz a) w) :
    Supp (fun i => 2 * wz a i + wz b i) (dv (rv a (pt b)) *ᵥ w) :=
  supp_congr (supp_dv (rv_shift a (pt b)) hw) (by funext i; simp [wz_pt]; ring)

theorem supp_T2_of_T1 {a b c : Lt m} {w : I3 (Lt m) → K}
    (hw : Supp (fun i => wz a i + wz b i + wz c i) w) :
    Supp (fun i => 2 * wz a i + wz c i) (dv (rv a b) *ᵥ w) :=
  supp_congr (supp_dv (rv_shift a b) hw) (by funext i; simp; ring)

theorem supp_T2_of_T1' {a b c : Lt m} {w : I3 (Lt m) → K}
    (hw : Supp (fun i => wz a i + wz b i + wz c i) w) :
    Supp (fun i => 2 * wz b i + wz a i) (dv (rv b c) *ᵥ w) :=
  supp_congr (supp_dv (rv_shift b c) hw) (by funext i; simp; ring)

theorem supp_T3_of_T2 {a b : Lt m} {w : I3 (Lt m) → K}
    (hw : Supp (fun i => 2 * wz a i + wz b i) w) :
    Supp (fun i => 3 * wz a i) (dv (rv a b) *ᵥ w) :=
  supp_congr (supp_dv (rv_shift a b) hw) (by funext i; simp; ring)

end GroupIso.W14Ax
