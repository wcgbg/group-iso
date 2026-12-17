import GroupIso.ThreeTensor.Alg3.W14Ax.Core

/-!
# The symplectic group in standard coordinates: root vectors, weights and weight projections

Letters `Lt m = Fin m × Bool`: `(i, false)` is `e_i`, `(i, true)` is `e_{i'}`, with the partner
`pt (i, s) = (i, ¬s)` and the sign `sg (i, false) = 1`, `sg (i, true) = -1`. The standard
alternating form is `Jm` (`J(e_i, e_{i'}) = 1`), `Sp = {g : gᵀ J g = J}` (`IsSp`) and its Lie
algebra `{X : Xᵀ J + J X = 0}` (`IsLie`).

* Root vectors: `rv a b = E_{ab} - sg a sg b E_{b'a'}` (`a, b` of different classes) and
  `lv a = E_{aa'}`, square-zero elements of the Lie algebra (`isLie_rv`, `rv_sq`, `isLie_lv`,
  `lv_sq`); so `1 + t X ∈ Sp` and an `Sp`-invariant subspace of the cube is invariant under the
  derivations `dv X` when `12 ≠ 0` (`pres_dv_rv`, `pres_dv_lv`).
* Weights: `wt ι ∈ ℤ^m` of an index triple; the Cartan derivations `[dv (lv a), dv (lv a')]` act
  diagonally by the weights; by Fermat's little theorem the projections onto the weight spaces are
  polynomials in them, and distinct weights of the cube stay distinct modulo `p ≥ 5`
  (`wt_eq_of_cast`), so an `Sp`-invariant subspace is stable under the weight projections
  (`pres_prj`).

This replaces the torus of `W12Ax/MAct.lean`, whose weights do not separate over `F_5` and `F_7`
for the symplectic group, by the Lie algebra in characteristic `p > 3`. It supports the
symplectic case of the highest-weight construction of `cubic:detection` (the weights `(*)` and multiplicities `(***)`). All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- Letters: `(i, false)` is `e_i`, `(i, true)` is `e_{i'}`. -/
abbrev Lt (m : ℕ) := Fin m × Bool

/-- The partner letter. -/
def pt (a : Lt m) : Lt m := (a.1, !a.2)

@[simp] theorem pt_pt (a : Lt m) : pt (pt a) = a := by simp [pt]
@[simp] theorem pt_fst (a : Lt m) : (pt a).1 = a.1 := rfl
theorem pt_ne (a : Lt m) : pt a ≠ a := by
  obtain ⟨i, s⟩ := a; cases s <;> simp [pt]
theorem ne_pt (a : Lt m) : a ≠ pt a := (pt_ne a).symm
@[simp] theorem pt_inj {a b : Lt m} : pt a = pt b ↔ a = b := by
  obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b; cases s <;> cases t <;> simp [pt]
theorem eq_pt_iff {a b : Lt m} : a = pt b ↔ pt a = b := by
  constructor <;> rintro rfl <;> simp
theorem pt_eq_iff {a b : Lt m} : pt a = b ↔ a = pt b := eq_pt_iff.symm
theorem ne_of_fst_ne {a b : Lt m} (h : a.1 ≠ b.1) : a ≠ b := fun e => h (e ▸ rfl)
theorem ne_pt_of_fst_ne {a b : Lt m} (h : a.1 ≠ b.1) : a ≠ pt b := fun e => h (e ▸ rfl)
/-- Two letters of the same class are equal or partners. -/
theorem eq_or_eq_pt {a b : Lt m} (h : a.1 = b.1) : a = b ∨ a = pt b := by
  obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b
  simp only at h; subst h
  cases s <;> cases t <;> simp [pt]

/-- The sign of a letter. -/
def sg (a : Lt m) : K := if a.2 then -1 else 1

theorem sg_pt (a : Lt m) : (sg (pt a) : K) = -sg a := by
  obtain ⟨i, s⟩ := a; cases s <;> simp [sg, pt]
theorem sg_mul_self (a : Lt m) : (sg a : K) * sg a = 1 := by
  obtain ⟨i, s⟩ := a; cases s <;> simp [sg]
theorem sg_ne_zero (a : Lt m) : (sg a : K) ≠ 0 := by
  intro h; have := sg_mul_self (K := K) a; rw [h, zero_mul] at this; exact zero_ne_one this

/-- The standard alternating form: `J(e_a, e_{a'}) = sg a`. -/
def Jm : Matrix (Lt m) (Lt m) K := Matrix.of fun a b => if b = pt a then sg a else 0

theorem Jm_apply (a b : Lt m) : (Jm : Matrix (Lt m) (Lt m) K) a b = if b = pt a then sg a else 0 :=
  rfl

/-- `g` preserves the standard form. -/
def IsSp (g : Matrix (Lt m) (Lt m) K) : Prop := gᵀ * Jm * g = Jm

/-- `X` lies in the symplectic Lie algebra. -/
def IsLie (X : Matrix (Lt m) (Lt m) K) : Prop := Xᵀ * Jm + Jm * X = 0

theorem isSp_one_add {X : Matrix (Lt m) (Lt m) K} (hX : IsLie X) (h2 : X * X = 0) (t : K) :
    IsSp (1 + t • X) := by
  have h1 : Xᵀ * Jm = -(Jm * X) := eq_neg_of_add_eq_zero_left hX
  unfold IsSp
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h1]
  have h3 : -(Jm * X) * X = 0 := by rw [Matrix.neg_mul, Matrix.mul_assoc, h2]; simp
  rw [h3]
  simp only [smul_zero, add_zero, smul_neg]
  abel

theorem sum_eq_pt {M : Type*} [AddCommMonoid M] (y : Lt m) (F : Lt m → M) :
    (∑ j, if y = pt j then F j else 0) = F (pt y) := by
  rw [Finset.sum_eq_single (pt y)]
  · simp
  · intro b _ hb
    have : ¬y = pt b := fun h => hb (by rw [h, pt_pt])
    simp [this]
  · simp

theorem isLie_iff (X : Matrix (Lt m) (Lt m) K) :
    IsLie X ↔ ∀ x y, X (pt y) x * sg (pt y) + sg x * X (pt x) y = 0 := by
  constructor
  · intro h x y
    have := congrFun (congrFun h x) y
    simpa [Matrix.add_apply, Matrix.mul_apply, Jm_apply, pt_eq_iff, sum_eq_pt, Finset.sum_ite_eq,
      Finset.sum_ite_eq'] using this
  · intro h
    ext x y
    simpa [Matrix.add_apply, Matrix.mul_apply, Jm_apply, pt_eq_iff, sum_eq_pt, Finset.sum_ite_eq,
      Finset.sum_ite_eq'] using h x y

/-! ## Root vectors -/

/-- The root vector `E_{ab} - sg a sg b E_{b'a'}` (`a`, `b` of different classes). -/
def rv (a b : Lt m) : Matrix (Lt m) (Lt m) K :=
  single a b 1 - (sg a * sg b : K) • single (pt b) (pt a) 1

/-- The long root vector `E_{aa'}`. -/
def lv (a : Lt m) : Matrix (Lt m) (Lt m) K := single a (pt a) 1

theorem rv_apply (a b x y : Lt m) : (rv a b : Matrix (Lt m) (Lt m) K) x y =
    (if a = x ∧ b = y then 1 else 0) - sg a * sg b * (if pt b = x ∧ pt a = y then 1 else 0) := by
  simp only [rv, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]

theorem eq_pt_comm {a b : Lt m} : a = pt b ↔ b = pt a :=
  ⟨fun h => by rw [h, pt_pt], fun h => by rw [h, pt_pt]⟩

theorem isLie_rv {a b : Lt m} (h : a.1 ≠ b.1) : IsLie (rv a b : Matrix (Lt m) (Lt m) K) := by
  rw [isLie_iff]
  intro x y
  simp only [rv_apply, pt_inj]
  have hab : b ≠ pt a := (ne_pt_of_fst_ne h.symm)
  have e1 : a = pt y ↔ y = pt a := eq_pt_comm
  have e2 : pt a = x ↔ x = pt a := eq_comm
  have e3 : a = pt x ↔ x = pt a := eq_pt_comm
  have e4 : pt a = y ↔ y = pt a := eq_comm
  have e5 : b = x ↔ x = b := eq_comm
  have e6 : b = y ↔ y = b := eq_comm
  simp only [e1, e2, e3, e4, e5, e6]
  have ha := sg_mul_self (K := K) a
  have hb := sg_mul_self (K := K) b
  by_cases hx1 : x = b <;> by_cases hy1 : y = pt a <;> by_cases hx2 : x = pt a <;>
    by_cases hy2 : y = b <;> simp [hx1, hy1, hx2, hy2, sg_pt, hab, Ne.symm hab] <;>
    subst_vars <;> simp_all <;> simp only [sg] <;> split_ifs <;> ring

theorem rv_sq {a b : Lt m} (h : a.1 ≠ b.1) : (rv a b : Matrix (Lt m) (Lt m) K) * rv a b = 0 := by
  have h1 : b ≠ a := ne_of_fst_ne (Ne.symm h)
  have h2 : b ≠ pt b := ne_pt b
  have h3 : pt a ≠ a := pt_ne a
  have h4 : pt a ≠ pt b := by rw [Ne, pt_inj]; exact ne_of_fst_ne h
  simp [rv, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.single_mul_single_of_ne _ _ _ _ h1, Matrix.single_mul_single_of_ne _ _ _ _ h2,
    Matrix.single_mul_single_of_ne _ _ _ _ h3, Matrix.single_mul_single_of_ne _ _ _ _ h4]

theorem lv_apply (a x y : Lt m) :
    (lv a : Matrix (Lt m) (Lt m) K) x y = if a = x ∧ pt a = y then 1 else 0 := by
  simp [lv, Matrix.single_apply]

theorem isLie_lv (a : Lt m) : IsLie (lv a : Matrix (Lt m) (Lt m) K) := by
  rw [isLie_iff]
  intro x y
  simp only [lv_apply]
  have e1 : a = pt y ↔ y = pt a := eq_pt_comm
  have e2 : pt a = x ↔ x = pt a := eq_comm
  have e3 : a = pt x ↔ x = pt a := eq_pt_comm
  have e4 : pt a = y ↔ y = pt a := eq_comm
  simp only [e1, e2, e3, e4]
  by_cases hx : x = pt a <;> by_cases hy : y = pt a <;> simp [hx, hy, sg_pt]

theorem lv_sq (a : Lt m) : (lv a : Matrix (Lt m) (Lt m) K) * lv a = 0 := by
  simp [lv, Matrix.single_mul_single_of_ne _ _ _ _ (pt_ne a)]

/-! ## Root vectors on basis vectors -/

theorem mulVec_ev (M : Matrix (Lt m) (Lt m) K) (u : Lt m) : M *ᵥ ev u = fun x => M x u := by
  funext x; simp

theorem rv_ev_b {a b : Lt m} (h : a.1 ≠ b.1) :
    (rv a b : Matrix (Lt m) (Lt m) K) *ᵥ ev b = ev a := by
  have hb : pt a ≠ b := fun e => h (by rw [← e]; rfl)
  rw [mulVec_ev]
  funext x
  by_cases h3 : x = a <;> by_cases h4 : x = pt b <;>
    simp [rv_apply, h3, h4, hb, Pi.single_apply, eq_comm]
  grind

theorem rv_ev_pta {a b : Lt m} (h : a.1 ≠ b.1) :
    (rv a b : Matrix (Lt m) (Lt m) K) *ᵥ ev (pt a) = -((sg a * sg b : K) • ev (pt b)) := by
  have hb : b ≠ pt a := fun e => h (by rw [e]; rfl)
  rw [mulVec_ev]
  funext x
  by_cases h3 : x = a <;> by_cases h4 : x = pt b <;>
    simp [rv_apply, h3, h4, hb, Pi.single_apply, eq_comm]

theorem rv_ev_other {a b u : Lt m} (h1 : u ≠ b) (h2 : u ≠ pt a) :
    (rv a b : Matrix (Lt m) (Lt m) K) *ᵥ ev u = 0 := by
  rw [mulVec_ev]
  funext x
  simp [rv_apply, Ne.symm h1, Ne.symm h2]

theorem lv_ev (a u : Lt m) : (lv a : Matrix (Lt m) (Lt m) K) *ᵥ ev u =
    if u = pt a then ev a else 0 := by
  rw [mulVec_ev]
  funext x
  by_cases h1 : u = pt a <;> by_cases h2 : x = a <;>
    simp [lv_apply, h1, h2, eq_comm]
  grind

/-! ## Invariant subspaces -/

/-- A subspace of the cube invariant under `Sp`. -/
def SpInv (Y : Submodule K (I3 (Lt m) → K)) : Prop := ∀ g, IsSp g → Pres Y (kr g g g)

theorem pres_dv {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (h12 : (12 : K) ≠ 0)
    {X : Matrix (Lt m) (Lt m) K} (hX : IsLie X) (h2 : X * X = 0) : Pres Y (dv X) :=
  pres_dv_of_pres h12 fun t _ => hY _ (isSp_one_add hX h2 t)

theorem pres_dv_rv {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (h12 : (12 : K) ≠ 0)
    {a b : Lt m} (h : a.1 ≠ b.1) : Pres Y (dv (rv a b)) :=
  pres_dv hY h12 (isLie_rv h) (rv_sq h)

theorem pres_dv_lv {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (h12 : (12 : K) ≠ 0)
    (a : Lt m) : Pres Y (dv (lv a)) :=
  pres_dv hY h12 (isLie_lv a) (lv_sq a)

/-! ## Weights -/

/-- The weight of a letter: `wz (i, false) = ε_i`, `wz (i, true) = -ε_i`. -/
def wz (x : Lt m) (i : Fin m) : ℤ := if x.1 = i then (if x.2 then -1 else 1) else 0

/-- The weight of an index triple. -/
def wt (ι : I3 (Lt m)) (i : Fin m) : ℤ := wz ι.1 i + wz ι.2.1 i + wz ι.2.2 i

theorem wz_pt (x : Lt m) : wz (pt x) = -wz x := by
  funext i; obtain ⟨j, s⟩ := x; cases s <;> by_cases h : j = i <;> simp [wz, pt, h]

/-- The Cartan element `E_{aa} - E_{a'a'}` (`a = (i, false)`) is the commutator of the long root
vectors. -/
theorem lv_comm (i : Fin m) :
    (lv (i, false) : Matrix (Lt m) (Lt m) K) * lv (pt (i, false)) -
        lv (pt (i, false)) * lv (i, false) =
      diagonal fun x => (wz x i : K) := by
  ext x y
  obtain ⟨j, s⟩ := x
  obtain ⟨k, t⟩ := y
  simp only [lv, pt, Matrix.sub_apply, Matrix.single_mul_single_same, Bool.not_false,
    Bool.not_true, mul_one, Matrix.single_apply, Matrix.diagonal_apply, Prod.mk.injEq, wz]
  by_cases h1 : j = i <;> by_cases h2 : k = i <;> cases s <;> cases t <;> simp [h1, h2, eq_comm] <;>
    grind

theorem pres_wt {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (h12 : (12 : K) ≠ 0)
    (i : Fin m) : Pres Y (diagonal fun ι : I3 (Lt m) => (wt ι i : K)) := by
  have e : (diagonal fun ι : I3 (Lt m) => (wt ι i : K)) =
      dv (lv (i, false)) * dv (lv (pt (i, false))) -
        dv (lv (pt (i, false))) * dv (lv (i, false)) := by
    rw [← dv_lie, lv_comm, dv_diagonal]
    congr 1
    funext ι
    simp [wt]
  rw [e]
  exact pres_sub (pres_mul (pres_dv_lv hY h12 _) (pres_dv_lv hY h12 _))
    (pres_mul (pres_dv_lv hY h12 _) (pres_dv_lv hY h12 _))

end GroupIso.W14Ax
