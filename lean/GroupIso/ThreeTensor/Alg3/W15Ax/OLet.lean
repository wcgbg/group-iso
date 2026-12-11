import GroupIso.ThreeTensor.Alg3.W15Ax.Pos
import GroupIso.ThreeTensor.Alg3.W14Ax.Proj

/-!
# The orthogonal group in standard coordinates: letters, the form and root vectors

Letters `OL m k = Lt m ⊕ Fin k`: the hyperbolic letters `inl (i, false) = e_i`,
`inl (i, true) = e_{i'}` and the anisotropic letters `inr z`. The standard symmetric form `Go d`
has `B(e_a, e_{a'}) = 1` on hyperbolic pairs and `B(e_z, e_z) = d z` (`d z ≠ 0`), all other
products of basis vectors zero. Uniformly: every letter `x` has a partner `ptO x` (`a'` for a
hyperbolic letter, `x` itself for an anisotropic one) and a scale `gs d x` (`1`, resp. `d z`), and
`B(e_x, e_y) = [y = ptO x] gs d x`.

* `IsO d g`: `gᵀ B g = B`; `IsLieO d X`: `Xᵀ B + B X = 0`.
* The root vectors `R d x y = E_{xy} - (gs x / gs y) E_{y' x'}` lie in the Lie algebra. When `x`
  and `y` are hyperbolic letters of different classes, `R d x y` is square-zero and conjugated to
  `2 R d x y` by a diagonal isometry `hs a`; when `x` is hyperbolic and `y` anisotropic, `R d x y`
  is the sum of two such square-zero elements (`e_z = s + s'` with singular `s, s'`). Hence
  `1 + t N` is a commutator of two isometries for these square-zero `N`, and a subspace of the
  cube invariant under the commutators of isometries (`OmInv`, the derived group `Ω = [O, O]`)
  is invariant under the derivations `dv (R d x y)` when `12 ≠ 0` (`pres_R`).

This is the orthogonal analogue of `W14Ax/Sp.lean`, for the highest-weight construction of
`cubic:detection` for the groups `Ω(Q)` in characteristic `p > 3`.
All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ}

/-- Letters of the orthogonal coordinates: hyperbolic `Lt m` and anisotropic `Fin k`. -/
abbrev OL (m k : ℕ) := Lt m ⊕ Fin k

/-- The partner letter. -/
def ptO : OL m k → OL m k
  | .inl a => .inl (pt a)
  | .inr z => .inr z

/-- The class of a letter. -/
def clO : OL m k → Fin m ⊕ Fin k
  | .inl a => .inl a.1
  | .inr z => .inr z

/-- The letter is anisotropic. -/
def IsZ : OL m k → Prop
  | .inl _ => False
  | .inr _ => True

@[simp] theorem ptO_inl (a : Lt m) : (ptO (.inl a : OL m k)) = .inl (pt a) := rfl
@[simp] theorem ptO_inr (z : Fin k) : (ptO (.inr z : OL m k)) = .inr z := rfl
@[simp] theorem clO_inl (a : Lt m) : (clO (.inl a : OL m k)) = .inl a.1 := rfl
@[simp] theorem clO_inr (z : Fin k) : (clO (.inr z : OL m k)) = .inr z := rfl

@[simp] theorem ptO_ptO (x : OL m k) : ptO (ptO x) = x := by
  cases x <;> simp

@[simp] theorem clO_ptO (x : OL m k) : clO (ptO x) = clO x := by
  cases x <;> simp [pt]

theorem ptO_eq_iff {x y : OL m k} : ptO x = y ↔ x = ptO y :=
  ⟨fun h => by rw [← h, ptO_ptO], fun h => by rw [h, ptO_ptO]⟩

theorem eq_ptO_comm {x y : OL m k} : x = ptO y ↔ y = ptO x :=
  ⟨fun h => by rw [h, ptO_ptO], fun h => by rw [h, ptO_ptO]⟩

@[simp] theorem ptO_inj {x y : OL m k} : ptO x = ptO y ↔ x = y :=
  ⟨fun h => by rw [← ptO_ptO x, h, ptO_ptO], fun h => h ▸ rfl⟩

theorem ne_of_clO_ne {x y : OL m k} (h : clO x ≠ clO y) : x ≠ y := fun e => h (e ▸ rfl)

theorem ne_ptO_of_clO_ne {x y : OL m k} (h : clO x ≠ clO y) : x ≠ ptO y := fun e =>
  h (by rw [e, clO_ptO])

/-- Two letters of the same class are equal or partners. -/
theorem eq_or_eq_ptO {x y : OL m k} (h : clO x = clO y) : x = y ∨ x = ptO y := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [clO_inl, Sum.inl.injEq] at h
      rcases eq_or_eq_pt h with h' | h' <;> simp [h']
    | inr z => simp at h
  | inr z =>
    cases y with
    | inl b => simp at h
    | inr w => simp only [clO_inr, Sum.inr.injEq] at h; simp [h]

/-- The scale of a letter: `B(e_x, e_{x'}) = gs d x`. -/
def gs (d : Fin k → K) : OL m k → K
  | .inl _ => 1
  | .inr z => d z

@[simp] theorem gs_inl (d : Fin k → K) (a : Lt m) : gs d (.inl a : OL m k) = 1 := rfl
@[simp] theorem gs_inr (d : Fin k → K) (z : Fin k) : gs d (.inr z : OL m k) = d z := rfl

@[simp] theorem gs_ptO (d : Fin k → K) (x : OL m k) : gs d (ptO x) = gs d x := by
  cases x <;> simp

theorem gs_ne_zero {d : Fin k → K} (hd : ∀ z, d z ≠ 0) (x : OL m k) : gs d x ≠ 0 := by
  cases x <;> simp [hd]

variable (d : Fin k → K)

/-- The standard symmetric form `B(e_x, e_y) = [y = x'] gs x`. -/
def Go : Matrix (OL m k) (OL m k) K := Matrix.of fun x y => if y = ptO x then gs d x else 0

theorem Go_apply (x y : OL m k) : Go d x y = if y = ptO x then gs d x else 0 := rfl

theorem Go_symm (x y : OL m k) : Go d y x = Go d x y := by
  simp only [Go_apply]
  by_cases h : y = ptO x
  · subst h; simp
  · have h' : ¬x = ptO y := fun e => h (by rw [e, ptO_ptO])
    simp [h, h']

theorem Go_transpose : (Go d : Matrix (OL m k) (OL m k) K)ᵀ = Go d := by
  ext x y; rw [Matrix.transpose_apply, Go_symm]

/-- `g` preserves the standard form. -/
def IsO (g : Matrix (OL m k) (OL m k) K) : Prop := gᵀ * Go d * g = Go d

/-- `X` lies in the orthogonal Lie algebra. -/
def IsLieO (X : Matrix (OL m k) (OL m k) K) : Prop := Xᵀ * Go d + Go d * X = 0

theorem sum_eq_ptO {M : Type*} [AddCommMonoid M] (y : OL m k) (F : OL m k → M) :
    (∑ j, if y = ptO j then F j else 0) = F (ptO y) := by
  rw [Finset.sum_eq_single (ptO y)]
  · simp
  · intro b _ hb
    have : ¬y = ptO b := fun h => hb (by rw [h, ptO_ptO])
    simp [this]
  · simp

theorem mul_Go_apply (M : Matrix (OL m k) (OL m k) K) (x y : OL m k) :
    (M * Go d : Matrix (OL m k) (OL m k) K) x y = M x (ptO y) * gs d y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ptO y)]
  · simp [Go_apply]
  · intro b _ hb
    have : ¬y = ptO b := fun h => hb (by rw [h, ptO_ptO])
    simp [Go_apply, this]
  · simp

theorem Go_mul_apply (M : Matrix (OL m k) (OL m k) K) (x y : OL m k) :
    (Go d * M : Matrix (OL m k) (OL m k) K) x y = gs d x * M (ptO x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ptO x)]
  · simp [Go_apply]
  · intro b _ hb
    simp [Go_apply, hb]
  · simp

theorem isLieO_iff (X : Matrix (OL m k) (OL m k) K) :
    IsLieO d X ↔ ∀ x y, X (ptO y) x * gs d y + gs d x * X (ptO x) y = 0 := by
  constructor
  · intro h x y
    have := congrFun (congrFun h x) y
    rwa [Matrix.add_apply, mul_Go_apply, Go_mul_apply, Matrix.transpose_apply] at this
  · intro h
    ext x y
    rw [Matrix.add_apply, mul_Go_apply, Go_mul_apply, Matrix.transpose_apply]
    exact h x y

theorem isO_one_add {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X) (h2 : X * X = 0)
    (t : K) : IsO d (1 + t • X) := by
  have h1 : Xᵀ * Go d = -(Go d * X) := eq_neg_of_add_eq_zero_left hX
  unfold IsO
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h1]
  have h3 : -(Go d * X) * X = 0 := by rw [Matrix.neg_mul, Matrix.mul_assoc, h2]; simp
  rw [h3]
  simp only [smul_zero, add_zero, smul_neg]
  abel

/-! ## Root vectors -/

/-- The root vector `E_{xy} - (gs x / gs y) E_{y'x'}`. -/
def R (x y : OL m k) : Matrix (OL m k) (OL m k) K :=
  single x y 1 - (gs d x / gs d y) • single (ptO y) (ptO x) 1

theorem R_apply (x y u v : OL m k) : R d x y u v =
    (if x = u ∧ y = v then 1 else 0) - gs d x / gs d y * (if ptO y = u ∧ ptO x = v then 1 else 0) :=
  by simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]

variable {d}

theorem isLie_R (hd : ∀ z, d z ≠ 0) (x y : OL m k) : IsLieO d (R d x y) := by
  rw [isLieO_iff]
  intro u v
  have hx := gs_ne_zero hd x
  have hy := gs_ne_zero hd y
  simp only [R_apply, ptO_inj]
  by_cases h1 : x = ptO v <;> by_cases h2 : y = u <;> by_cases h3 : x = ptO u <;>
    by_cases h4 : y = v <;>
    simp only [h1, h2, h3, h4, true_and, and_true, and_self, ite_true, ite_false, and_false,
      false_and]
  all_goals simp_all [ptO_eq_iff, eq_ptO_comm]
  field_simp; ring

/-- The product of two root vectors with the same first letter. -/
theorem R_mul_R {x y y' : OL m k} (hx : x ≠ ptO x) (hy : y ≠ x) (hy' : y' ≠ x) :
    R d x y * R d x y' = -(if y = ptO y' then gs d x / gs d y' else 0) • single x (ptO x) 1 := by
  have h1 : ptO x ≠ x := fun e => hx e.symm
  have h2 : ptO x ≠ ptO y' := by rw [Ne, ptO_inj]; exact fun e => hy' e.symm
  simp only [R, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.single_mul_single_of_ne _ _ _ _ hy, Matrix.single_mul_single_of_ne _ _ _ _ h1,
    Matrix.single_mul_single_of_ne _ _ _ _ h2, smul_zero, sub_zero, zero_sub]
  by_cases h : y = ptO y'
  · subst h; simp [Matrix.single_mul_single_same]
  · simp [h, Matrix.single_mul_single_of_ne _ _ _ _ h]

/-- `R d x y = -(gs x / gs y) R d y' x'`. -/
theorem R_swap (hd : ∀ z, d z ≠ 0) (x y : OL m k) :
    R d x y = -(gs d x / gs d y) • R d (ptO y) (ptO x) := by
  have hx := gs_ne_zero hd x
  have hy := gs_ne_zero hd y
  ext u v
  simp only [R_apply, Matrix.smul_apply, smul_eq_mul, ptO_ptO, gs_ptO]
  field_simp
  ring

/-! ## Diagonal isometries -/

/-- The diagonal isometry scaling `e_a` by `c` and `e_{a'}` by `c⁻¹`. -/
def hs (a : Lt m) (c : K) : Matrix (OL m k) (OL m k) K :=
  diagonal fun x => if x = .inl a then c else if x = .inl (pt a) then c⁻¹ else 1

theorem hs_mul_hs {a : Lt m} {c : K} (hc : c ≠ 0) :
    (hs a c : Matrix (OL m k) (OL m k) K) * hs a c⁻¹ = 1 := by
  rw [hs, hs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x
  by_cases h1 : x = .inl a
  · subst h1; simp [hc]
  · by_cases h2 : x = .inl (pt a)
    · subst h2
      have : (Sum.inl (pt a) : OL m k) ≠ .inl a := by simp [pt_ne]
      simp [this, hc]
    · simp [h1, h2]

theorem isO_hs {a : Lt m} {c : K} (hc : c ≠ 0) : IsO d (hs a c : Matrix (OL m k) (OL m k) K) := by
  unfold IsO hs
  rw [Matrix.diagonal_transpose]
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Go_apply]
  by_cases h : v = ptO u
  · subst h
    have hpa : (Sum.inl (pt a) : OL m k) ≠ .inl a := by simp [pt_ne]
    rcases u with u | u
    · by_cases h1 : u = a
      · subst h1; simp [hpa, hc]
      · by_cases h2 : u = pt a
        · subst h2; simp [hpa, hc]
        · have h3 : pt u ≠ a := fun e => h2 (by rw [← e, pt_pt])
          have h4 : pt u ≠ pt a := fun e => h1 (by rwa [pt_inj] at e)
          simp [h1, h2, h3, h4]
    · simp
  · simp [h]

theorem hs_R_hs {a : Lt m} {c : K} {y : OL m k}
    (hy : clO y ≠ clO (.inl a : OL m k)) :
    (hs a c : Matrix (OL m k) (OL m k) K) * R d (.inl a) y * hs a c⁻¹ = c • R d (.inl a) y := by
  have hy1 : y ≠ .inl a := ne_of_clO_ne hy
  have hy2 : y ≠ .inl (pt a) := fun e => hy (by rw [e]; rfl)
  have hy3 : ptO y ≠ .inl a := fun e => hy2 (by rw [ptO_eq_iff.1 e]; rfl)
  have hy4 : ptO y ≠ .inl (pt a) := fun e => hy1 (by rw [← ptO_ptO y, e]; simp)
  have hpa : (Sum.inl (pt a) : OL m k) ≠ .inl a := by simp [pt_ne]
  ext u v
  rw [hs, hs, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : R d (.inl a) y u v = 0
  · rw [h0]; simp
  · have hcase : (u = .inl a ∧ v = y) ∨ (u = ptO y ∧ v = .inl (pt a)) := by
      rw [R_apply] at h0
      by_contra hcn
      push Not at hcn
      apply h0
      have e1 : ¬((Sum.inl a : OL m k) = u ∧ y = v) := fun h => hcn.1 h.1.symm h.2.symm
      have e2 : ¬(ptO y = u ∧ (Sum.inl (pt a) : OL m k) = v) := fun h =>
        hcn.2 h.1.symm h.2.symm
      simp [e1, e2]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hy1, hy2, ite_true, ite_false]; ring
    · simp only [hy3, hy4, hpa, ite_true, ite_false, inv_inv]; ring

/-! ## The derived group and root elements -/

/-- A subspace of the cube invariant under the commutators of isometries, i.e. under the
derived group `Ω = [O, O]` (in coordinates). -/
def OmInv (d : Fin k → K) (Y : Submodule K (I3 (OL m k) → K)) : Prop :=
  ∀ g h g' h' : Matrix (OL m k) (OL m k) K, IsO d g → IsO d h → g * g' = 1 → h * h' = 1 →
    Pres Y (kr (g * h * g' * h') (g * h * g' * h') (g * h * g' * h'))

theorem comm_one_add {N h h' : Matrix (OL m k) (OL m k) K} (hh : h * h' = 1)
    (hN : h * N * h' = (2 : K) • N) (hN2 : N * N = 0) (t : K) :
    h * (1 + t • N) * h' * (1 - t • N) = 1 + t • N := by
  have e1 : h * (1 + t • N) * h' = 1 + (2 * t) • N := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hh, Matrix.mul_smul, Matrix.smul_mul, hN,
      smul_smul, mul_comm]
  rw [e1]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hN2, smul_zero]
  module

/-- **Root vectors from root elements in `Ω`**: a square-zero element `N` of the Lie algebra
conjugated to `2N` by an isometry gives `Pres Y (dv N)` for `Ω`-invariant `Y` (`12 ≠ 0`). -/
theorem pres_dv_of_conj {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) (h12 : (12 : K) ≠ 0)
    {N h h' : Matrix (OL m k) (OL m k) K} (hNL : IsLieO d N) (hN2 : N * N = 0) (hO : IsO d h)
    (hh : h * h' = 1) (hN : h * N * h' = (2 : K) • N) : Pres Y (dv N) := by
  refine pres_dv_of_pres h12 fun t _ => ?_
  have e : (1 + t • N) * (1 - t • N) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hN2, smul_zero]
    module
  have := hY h (1 + t • N) h' (1 - t • N) hO (isO_one_add d hNL hN2 t) hh e
  rwa [comm_one_add hh hN hN2] at this

theorem two_ne_zero_of_12 (h12 : (12 : K) ≠ 0) : (2 : K) ≠ 0 := by
  intro h; apply h12; rw [show (12 : K) = 2 * 6 by norm_num, h, zero_mul]

theorem pres_R_hh {Y : Submodule K (I3 (OL m k) → K)} (hd : ∀ z, d z ≠ 0) (hY : OmInv d Y)
    (h12 : (12 : K) ≠ 0) {a b : Lt m} (hab : a.1 ≠ b.1) :
    Pres Y (dv (R d (.inl a) (.inl b))) := by
  have h2 := two_ne_zero_of_12 h12
  have hb : clO (.inl b : OL m k) ≠ clO (.inl a : OL m k) := by simpa using Ne.symm hab
  refine pres_dv_of_conj hY h12 (isLie_R hd _ _) ?_ (isO_hs h2) (hs_mul_hs h2)
    (hs_R_hs hb)
  have hx : (Sum.inl a : OL m k) ≠ ptO (.inl a) := by simp [ne_pt]
  have hy : (Sum.inl b : OL m k) ≠ .inl a := ne_of_clO_ne hb
  rw [R_mul_R hx hy hy]
  simp [ne_pt]

theorem exists_other (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩

theorem lie_comb (hd : ∀ z, d z ≠ 0) (x y₁ y₂ y₃ : OL m k) (α β γ : K) :
    IsLieO d (α • R d x y₁ + β • R d x y₂ + γ • R d x y₃) := by
  have h1 := isLie_R hd x y₁
  have h2' := isLie_R hd x y₂
  have h3 := isLie_R hd x y₃
  unfold IsLieO at *
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul]
  calc _ = α • ((R d x y₁)ᵀ * Go d + Go d * R d x y₁) + β • ((R d x y₂)ᵀ * Go d + Go d * R d x y₂) +
        γ • ((R d x y₃)ᵀ * Go d + Go d * R d x y₃) := by module
    _ = 0 := by rw [h1, h2', h3]; simp

theorem hs_comb {a : Lt m} {y₁ y₂ y₃ : OL m k} (h₁ : clO y₁ ≠ clO (.inl a : OL m k))
    (h₂ : clO y₂ ≠ clO (.inl a : OL m k)) (h₃ : clO y₃ ≠ clO (.inl a : OL m k)) (α β γ : K) :
    (hs a 2 : Matrix (OL m k) (OL m k) K) *
      (α • R d (.inl a) y₁ + β • R d (.inl a) y₂ + γ • R d (.inl a) y₃) * hs a 2⁻¹ =
      (2 : K) • (α • R d (.inl a) y₁ + β • R d (.inl a) y₂ + γ • R d (.inl a) y₃) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hs_R_hs h₁, hs_R_hs h₂, hs_R_hs h₃]
  module

theorem sq_comb_hz {a c : Lt m} (hac : c.1 ≠ a.1) (z : Fin k) {α β γ : K}
    (hαβγ : α * α * (d z)⁻¹ + 2 * β * γ = 0) :
    (α • R d (.inl a) (.inr z) + β • R d (.inl a) (.inl (pt c)) + γ • R d (.inl a) (.inl c)) *
      (α • R d (.inl a) (.inr z) + β • R d (.inl a) (.inl (pt c)) + γ • R d (.inl a) (.inl c)) =
      (0 : Matrix (OL m k) (OL m k) K) := by
  have hx : (Sum.inl a : OL m k) ≠ ptO (.inl a) := by simp [ne_pt]
  have nZ : (Sum.inr z : OL m k) ≠ .inl a := by simp
  have nC : (Sum.inl c : OL m k) ≠ .inl a := fun e => hac (by rw [Sum.inl.injEq] at e; rw [e])
  have nP : (Sum.inl (pt c) : OL m k) ≠ .inl a := fun e =>
    hac (by rw [Sum.inl.injEq] at e; rw [← e]; rfl)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    R_mul_R hx nZ nZ, R_mul_R hx nZ nP, R_mul_R hx nZ nC, R_mul_R hx nP nZ, R_mul_R hx nP nP,
    R_mul_R hx nP nC, R_mul_R hx nC nZ, R_mul_R hx nC nP, R_mul_R hx nC nC]
  simp only [ptO_inl, ptO_inr, pt_pt, Sum.inl.injEq, reduceCtorEq, ne_pt, pt_ne, ite_true,
    ite_false, gs_inl, gs_inr, neg_zero, zero_smul, smul_zero, add_zero, zero_add,
    smul_smul, ← add_smul]
  rw [show α * (α * -(1 / d z)) + β * (γ * -(1 / 1)) + γ * (β * -(1 / 1)) = 0 by
    linear_combination (-1 : K) * hαβγ]
  simp

theorem pres_R_hz {Y : Submodule K (I3 (OL m k) → K)} (hd : ∀ z, d z ≠ 0) (hY : OmInv d Y)
    (h12 : (12 : K) ≠ 0) (hm : 2 ≤ m) (a : Lt m) (z : Fin k) :
    Pres Y (dv (R d (.inl a) (.inr z))) := by
  have h2 := two_ne_zero_of_12 h12
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hz := hd z
  obtain ⟨j, hj⟩ := exists_other hm a.1
  have hac : (j, false).1 ≠ a.1 := hj
  have hZ : clO (.inr z : OL m k) ≠ clO (.inl a : OL m k) := by simp
  have hC : clO (.inl (j, false) : OL m k) ≠ clO (.inl a : OL m k) := by simpa using hj
  have hP : clO (.inl (pt (j, false)) : OL m k) ≠ clO (.inl a : OL m k) := by
    simpa [pt] using hj
  have hsum : R d (.inl a) (.inr z) =
      ((2 : K)⁻¹ • R d (.inl a) (.inr z) + (d z)⁻¹ • R d (.inl a) (.inl (pt (j, false))) +
        (-(8 : K)⁻¹) • R d (.inl a) (.inl (j, false))) +
      ((2 : K)⁻¹ • R d (.inl a) (.inr z) + (-(d z)⁻¹) • R d (.inl a) (.inl (pt (j, false))) +
        (8 : K)⁻¹ • R d (.inl a) (.inl (j, false))) := by
    have e2 : (2 : K)⁻¹ + 2⁻¹ = 1 := by field_simp; norm_num
    calc R d (.inl a) (.inr z) = ((2 : K)⁻¹ + 2⁻¹) • R d (.inl a) (.inr z) := by
          rw [e2, one_smul]
      _ = _ := by module
  rw [hsum, dv_add]
  refine pres_add ?_ ?_
  · refine pres_dv_of_conj hY h12 (lie_comb hd _ _ _ _ _ _ _) (sq_comb_hz hac z ?_)
      (isO_hs h2) (hs_mul_hs h2) (hs_comb hZ hP hC _ _ _)
    field_simp; ring
  · refine pres_dv_of_conj hY h12 (lie_comb hd _ _ _ _ _ _ _) (sq_comb_hz hac z ?_)
      (isO_hs h2) (hs_mul_hs h2) (hs_comb hZ hP hC _ _ _)
    field_simp; ring

/-- **Root vectors preserve `Ω`-invariant subspaces** (`12 ≠ 0`, at least two hyperbolic
classes): `R d x y` for letters of different classes, not both anisotropic. -/
theorem pres_R {Y : Submodule K (I3 (OL m k) → K)} (hd : ∀ z, d z ≠ 0) (hY : OmInv d Y)
    (h12 : (12 : K) ≠ 0) (hm : 2 ≤ m) {x y : OL m k} (hxy : clO x ≠ clO y)
    (hz : ¬(IsZ x ∧ IsZ y)) : Pres Y (dv (R d x y)) := by
  rcases x with a | z <;> rcases y with b | w
  · exact pres_R_hh hd hY h12 (by simpa using hxy)
  · exact pres_R_hz hd hY h12 hm a w
  · rw [R_swap hd, dv_smul]
    exact pres_smul _ (pres_R_hz hd hY h12 hm (pt b) z)
  · exact absurd ⟨trivial, trivial⟩ hz

end GroupIso.W15Ax
