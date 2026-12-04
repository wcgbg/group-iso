import GroupIso.ThreeTensor.Alg3.W20Ax.Gen
import GroupIso.ThreeTensor.Alg3.W15Ax.OGen

/-!
# Root elements of `Ω` on the orthogonal cube, as group elements

In the standard orthogonal coordinates of `GroupIso.W15Ax` (letters `OL m k = Lt m ⊕ Fin k`, the
standard symmetric form `Go d`), over a field with `2 ≠ 0` (so in characteristic three, where the
truncated exponentials of `GroupIso.W15Ax` do not give the root vectors):

* `xR d a b = 1 + R d a b` for hyperbolic letters `a`, `b` of different classes; it maps `e_b` to
  `e_b + e_a` and `e_{a'}` to `e_{a'} - e_{b'}` (`xR_ev`); its rows other than `a`, `b'` are the
  identity rows (`rowId_xR`), and `Σ_u xR_{xu} F(u)` is `F x + [x = a] F b - [x = b'] F a'`
  (`sum_xR`);
* `xZ d c e z = 1 + R d c z + R d c e' - (2 d_z)⁻¹ R d c e` for a hyperbolic letter `c`, a
  hyperbolic letter `e` of another class and an anisotropic letter `z` (square-zero: `e_z = s + s'`
  with singular `s`, `s'`, as in `GroupIso.W15Ax.pres_R_hz`), with the analogous formulas
  (`xZ_ev`, `rowId_xZ`, `sum_xZ`);
* both are commutators of isometries (conjugation by the diagonal isometry `hs c 2` doubles the
  nilpotent part, `GroupIso.W15Ax.comm_one_add`), so they preserve every subspace of the cube
  invariant under `Ω = [O, O]` (`pres_xR`, `pres_xZ`).

These are the root elements used for the simple layers of the orthogonal cube in characteristic
three (`cubic:ternary-pure-powers`). All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-! ## Rows of the root vectors -/

theorem sum_R (x₀ y x : OL m k) (F : OL m k → K) :
    ∑ u, R d x₀ y x u * F u =
      (if x = x₀ then F y else 0) - gs d x₀ / gs d y * (if x = ptO y then F (ptO x₀) else 0) := by
  simp only [R_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  · by_cases h : x = x₀
    · subst h; simp
    · simp [h, Ne.symm h]
  · congr 1
    by_cases h : x = ptO y
    · subst h; simp
    · have : ¬ptO y = x := fun e => h e.symm
      simp [this, h]

/-- The nontrivial part of a root element: `kr M M M f - f`. -/
noncomputable def nop (M : Matrix (OL m k) (OL m k) K) (f : I3 (OL m k) → K) : I3 (OL m k) → K :=
  kr M M M *ᵥ f - f

theorem nop_mem {Y : Submodule K (I3 (OL m k) → K)} {M : Matrix (OL m k) (OL m k) K}
    (hM : Pres Y (kr M M M)) {f : I3 (OL m k) → K} (hf : f ∈ Y) : nop M f ∈ Y :=
  Y.sub_mem (hM f hf) hf

/-! ## The root elements `xR` -/

/-- The root element `1 + R d a b` (`a`, `b` hyperbolic). -/
noncomputable def xR (d : Fin k → K) (a b : Lt m) : Matrix (OL m k) (OL m k) K :=
  1 + R d (.inl a) (.inl b)

theorem sum_xR (a b : Lt m) (x : OL m k) (F : OL m k → K) :
    ∑ u, xR d a b x u * F u = F x + ((if x = .inl a then F (.inl b) else 0) -
      (if x = .inl (pt b) then F (.inl (pt a)) else 0)) := by
  simp only [xR, Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_R, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, gs_inl, ptO_inl]
  by_cases h1 : x = .inl a <;> by_cases h2 : x = .inl (pt b) <;> simp [h1, h2]

theorem xR_apply (a b : Lt m) (x u : OL m k) :
    xR d a b x u = (if x = u then 1 else 0) + ((if x = .inl a ∧ u = .inl b then 1 else 0) -
      (if x = .inl (pt b) ∧ u = .inl (pt a) then 1 else 0)) := by
  simp only [xR, Matrix.add_apply, Matrix.one_apply, R_apply, gs_inl, ptO_inl, div_one, one_mul]
  congr 2
  · simp only [eq_comm]
  · by_cases h1 : x = .inl (pt b) <;> by_cases h2 : u = .inl (pt a) <;> simp [h1, h2, eq_comm]

theorem rowId_xR {a b : Lt m} {x : OL m k} (h1 : x ≠ .inl a) (h2 : x ≠ .inl (pt b)) :
    RowId (xR d a b) x := fun u => by
  rw [xR_apply]; simp [h1, h2]

theorem col_xR {a b : Lt m} {c : OL m k} (h1 : c ≠ .inl b) (h2 : c ≠ .inl (pt a)) :
    ∀ x, x ≠ c → xR d a b x c = 0 := fun x hx => by
  rw [xR_apply]; simp [hx, h1, h2]

theorem rowvhas_xR (a b : Lt m) : ∀ x : OL m k, x ≠ .inl a → ∀ u, u ≠ .inl (pt a) →
    xR d a b x u = if x = u then 1 else 0 := fun x hx u hu => by
  rw [xR_apply]; simp [hx, hu]

theorem xR_ev (a b : Lt m) (u : OL m k) :
    xR d a b *ᵥ (ev u : OL m k → K) = ev u + ((if u = .inl b then ev (.inl a) else 0) -
      (if u = .inl (pt a) then ev (.inl (pt b)) else 0)) := by
  rw [xR, Matrix.add_mulVec, Matrix.one_mulVec, R_ev]
  by_cases h1 : u = .inl b <;> by_cases h2 : u = .inl (pt a) <;> simp [h1, h2]

theorem sq_R_hh {a b : Lt m} (hab : a.1 ≠ b.1) :
    R d (.inl a : OL m k) (.inl b) * R d (.inl a) (.inl b) = 0 := by
  have hb : clO (.inl b : OL m k) ≠ clO (.inl a : OL m k) := by simpa using Ne.symm hab
  have hx : (Sum.inl a : OL m k) ≠ ptO (.inl a) := by simp [ne_pt]
  have hy : (Sum.inl b : OL m k) ≠ .inl a := ne_of_clO_ne hb
  rw [R_mul_R hx hy hy]
  simp [ne_pt]

/-- A square-zero element of the Lie algebra doubled by an isometry gives root elements in the
derived group. -/
theorem pres_one_add {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
    {N h h' : Matrix (OL m k) (OL m k) K} (hNL : IsLieO d N) (hN2 : N * N = 0) (hO : IsO d h)
    (hh : h * h' = 1) (hN : h * N * h' = (2 : K) • N) :
    Pres Y (kr (1 + N) (1 + N) (1 + N)) := by
  have e : (1 + (1 : K) • N) * (1 - (1 : K) • N) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hN2, smul_zero]
    module
  have := hY h (1 + (1 : K) • N) h' (1 - (1 : K) • N) hO (isO_one_add d hNL hN2 1) hh e
  rwa [comm_one_add hh hN hN2, one_smul] at this

/-- **The root elements `xR` lie in `Ω`.** -/
theorem pres_xR {Y : Submodule K (I3 (OL m k) → K)} (hd : ∀ z, d z ≠ 0) (hY : OmInv d Y)
    (h2 : (2 : K) ≠ 0) {a b : Lt m} (hab : a.1 ≠ b.1) :
    Pres Y (kr (xR d a b) (xR d a b) (xR d a b)) := by
  have hb : clO (.inl b : OL m k) ≠ clO (.inl a : OL m k) := by simpa using Ne.symm hab
  exact pres_one_add hY (isLie_R hd _ _) (sq_R_hh hab) (isO_hs h2) (hs_mul_hs h2) (hs_R_hs hb)

/-- Hyperbolic letters of different classes are different letters. -/
theorem nL {a b : Lt m} (h : a.1 ≠ b.1) : (Sum.inl a : OL m k) ≠ .inl b := fun e =>
  h (by rw [Sum.inl.injEq] at e; rw [e])

theorem exists_fresh {m : ℕ} (s : Finset (Fin m)) (h : s.card < m) : ∃ j, j ∉ s := by
  by_contra hc
  push Not at hc
  have : (Finset.univ : Finset (Fin m)) ⊆ s := fun j _ => hc j
  have := Finset.card_le_card this
  simp at this
  omega

/-! ## The root elements `xZ` through an anisotropic letter -/

/-- The coefficient `-(2 d_z)⁻¹`. -/
noncomputable def gz (d : Fin k → K) (z : Fin k) : K := -(2 * d z)⁻¹

/-- The root element `1 + R d c z + R d c e' + gz R d c e`. -/
noncomputable def xZ (d : Fin k → K) (c e : Lt m) (z : Fin k) : Matrix (OL m k) (OL m k) K :=
  1 + ((1 : K) • R d (.inl c) (.inr z) + (1 : K) • R d (.inl c) (.inl (pt e)) +
    gz d z • R d (.inl c) (.inl e))

theorem sum_xZ_gen (c e : Lt m) (z : Fin k) (x : OL m k) (F : OL m k → K) :
    ∑ u, xZ d c e z x u * F u = F x + (∑ u, R d (.inl c) (.inr z) x u * F u +
      ∑ u, R d (.inl c) (.inl (pt e)) x u * F u + gz d z * ∑ u, R d (.inl c) (.inl e) x u * F u) := by
  simp only [xZ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {c e : Lt m} {z : Fin k}

theorem sum_xZ_c (hce : e.1 ≠ c.1) (F : OL m k → K) :
    ∑ u, xZ d c e z (.inl c) u * F u =
      F (.inl c) + F (.inr z) + F (.inl (pt e)) + gz d z * F (.inl e) := by
  have h1 : (Sum.inl c : OL m k) ≠ .inl (pt e) := by
    simp only [ne_eq, Sum.inl.injEq]; exact fun h => hce (by rw [h]; rfl)
  have h2 : (Sum.inl c : OL m k) ≠ .inl e := by
    simp only [ne_eq, Sum.inl.injEq]; exact fun h => hce (by rw [h])
  rw [sum_xZ_gen, sum_R, sum_R, sum_R]
  simp [h1, h2, pt_pt]
  ring

theorem sum_xZ_z (F : OL m k → K) :
    ∑ u, xZ d c e z (.inr z) u * F u = F (.inr z) - (d z)⁻¹ * F (.inl (pt c)) := by
  rw [sum_xZ_gen, sum_R, sum_R, sum_R]
  simp
  ring

theorem rowId_xZ {x : OL m k} (h1 : x ≠ .inl c) (h2 : x ≠ .inr z) (h3 : x ≠ .inl e)
    (h4 : x ≠ .inl (pt e)) : RowId (xZ d c e z) x := fun u => by
  simp only [xZ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, R_apply, Matrix.one_apply,
    ptO_inl, ptO_inr, pt_pt]
  have a1 : ¬(Sum.inl c : OL m k) = x := fun h => h1 h.symm
  have a2 : ¬(Sum.inr z : OL m k) = x := fun h => h2 h.symm
  have a3 : ¬(Sum.inl e : OL m k) = x := fun h => h3 h.symm
  have a4 : ¬(Sum.inl (pt e) : OL m k) = x := fun h => h4 h.symm
  simp [a1, a2, a3, a4]

theorem xZ_ev (u : OL m k) :
    xZ d c e z *ᵥ (ev u : OL m k → K) = ev u + (R d (.inl c) (.inr z) *ᵥ ev u +
      R d (.inl c) (.inl (pt e)) *ᵥ ev u + gz d z • R d (.inl c) (.inl e) *ᵥ ev u) := by
  simp only [xZ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, one_smul]

theorem sq_xZ (hce : e.1 ≠ c.1) (hdz : d z ≠ 0) (h2 : (2 : K) ≠ 0) :
    ((1 : K) • R d (.inl c) (.inr z) + (1 : K) • R d (.inl c) (.inl (pt e)) +
      gz d z • R d (.inl c) (.inl e) : Matrix (OL m k) (OL m k) K) *
    ((1 : K) • R d (.inl c) (.inr z) + (1 : K) • R d (.inl c) (.inl (pt e)) +
      gz d z • R d (.inl c) (.inl e)) = 0 :=
  sq_comb_hz hce z (by unfold gz; field_simp; ring)

/-- **The root elements `xZ` lie in `Ω`.** -/
theorem pres_xZ {Y : Submodule K (I3 (OL m k) → K)} (hd : ∀ z, d z ≠ 0) (hY : OmInv d Y)
    (h2 : (2 : K) ≠ 0) (hce : e.1 ≠ c.1) : Pres Y (kr (xZ d c e z) (xZ d c e z) (xZ d c e z)) := by
  have hZ : clO (.inr z : OL m k) ≠ clO (.inl c : OL m k) := by simp
  have hC : clO (.inl e : OL m k) ≠ clO (.inl c : OL m k) := by simpa using hce
  have hP : clO (.inl (pt e) : OL m k) ≠ clO (.inl c : OL m k) := by simpa [pt] using hce
  exact pres_one_add hY (lie_comb hd _ _ _ _ _ _ _) (sq_xZ hce (hd z) h2) (isO_hs h2)
    (hs_mul_hs h2) (hs_comb hZ hP hC _ _ _)

end GroupIso.W20Ax
