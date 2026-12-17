import GroupIso.ThreeTensor.Alg3.W20Ax.Gen
import GroupIso.ThreeTensor.Alg3.W18Ax.E1Half

/-!
# Root elements of `Ω` in characteristic two, in symplectic coordinates

For a field with `2 = 0`, the letters `Lt m` (classes `i`, partners `(i, false)`, `(i, true)`)
and values `q : Lt m → K`, the *standard quadratic form* is
`Qs q v = Σ_x q_x v_x² + Σ_i v_{(i,0)} v_{(i,1)}`; its polar form is the standard alternating form
`Jm`, so every quadratic form with polar form `Jm` is some `Qs q`. Its isometries (`IsOq q`) are
symplectic. This file provides the root elements used for the simple layers of the orthogonal
cube in characteristic two (`cubic:binary-pure-powers`, "even orthogonal type alike"):

* `xG q c a = 1 + rv c a + q_c E_{a'a}` (letters `c`, `a` of different classes): it maps `e_a` to
  `e_a + e_c + q_c e_{a'}` and `e_{c'}` to `e_{c'} + e_{a'}` (`xG_ev_a`, `xG_ev_ptc`); it is the
  Eichler transformation `E(e_{a'}, e_c)`, an isometry of `Qs q` when `q_{a'} = 0`
  (`isOq_xG`); for `q_c = 0` it is the short root element `xS c a` of `Sp` (`xG_of_zero`);
* the commutator identities `[x_t(a, d), x(d, b)] = x_t(a, b)` (`comm_xT`) and
  `[x(a, c), xG(z, c')] = xG(z, a') x_{q_z}(a, c')` (`comm_xG`);
* if `q` vanishes off one class `s`, every subspace of the cube invariant under the commutators of
  isometries (`OmInvQ q`, the derived group `Ω = [O, O]`) is invariant under all `xG q c a` with
  `a` outside the class `s` (`gInv_of_omInv`);
* the products `tw c a = xS c a · xS a c · xS c a` exchange `e_a` and `e_c` (`tw_ev_a`,
  `tw_ev_c`), and transport the basic tensors at three letters of distinct classes outside `s`
  (`transport3`).

No weights, no torus and no Lie algebra are used, so this holds over `F_2` as well. All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## The standard quadratic form -/

/-- The standard quadratic form with the values `q` on the basis and polar form `Jm`. -/
def Qs (q : Lt m → K) (v : Lt m → K) : K :=
  ∑ x, q x * v x ^ 2 + ∑ i : Fin m, v (i, false) * v (i, true)

/-- The polar form of `Qs q` (in characteristic two). -/
def Bp (v w : Lt m → K) : K := ∑ i : Fin m, (v (i, false) * w (i, true) + v (i, true) * w (i, false))

/-- Isometries of `Qs q` (symplectic, and preserving `Qs q`). -/
def IsOq (q : Lt m → K) (g : Matrix (Lt m) (Lt m) K) : Prop :=
  IsSp g ∧ ∀ v, Qs q (g *ᵥ v) = Qs q v

/-- A subspace of the cube invariant under the commutators of isometries of `Qs q`. -/
def OmInvQ (q : Lt m → K) (Y : Submodule K (I3 (Lt m) → K)) : Prop :=
  ∀ g h g' h' : Matrix (Lt m) (Lt m) K, IsOq q g → IsOq q h → g * g' = 1 → h * h' = 1 →
    Pres Y (kr (g * h * g' * h') (g * h * g' * h') (g * h * g' * h'))

section Two

variable (h2 : (2 : K) = 0)
include h2

theorem add_self_vec {M : Type*} [AddCommGroup M] [Module K M] (x : M) : x + x = 0 := by
  rw [← two_smul K x, h2, zero_smul]

theorem Qs_add (q v w : Lt m → K) : Qs q (v + w) = Qs q v + Qs q w + Bp v w := by
  unfold Qs Bp
  have e1 : ∑ x, q x * (v + w) x ^ 2 = ∑ x, q x * v x ^ 2 + ∑ x, q x * w x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.add_apply]
    linear_combination (q x * v x * w x) * h2
  have e2 : ∑ i : Fin m, (v + w) (i, false) * (v + w) (i, true) =
      ∑ i : Fin m, v (i, false) * v (i, true) + ∑ i : Fin m, w (i, false) * w (i, true) +
        ∑ i : Fin m, (v (i, false) * w (i, true) + v (i, true) * w (i, false)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [e1, e2]
  ring

omit h2 in
theorem Bp_ev (v : Lt m → K) (x : Lt m) : Bp v (ev x) = v (pt x) := by
  unfold Bp
  obtain ⟨j, b⟩ := x
  rw [Finset.sum_eq_single j]
  · cases b <;> simp [pt]
  · intro i _ hij
    have h1 : ((i, true) : Lt m) ≠ (j, b) := fun e => hij (congrArg Prod.fst e)
    have h3 : ((i, false) : Lt m) ≠ (j, b) := fun e => hij (congrArg Prod.fst e)
    simp [h1, h3]
  · simp

omit h2 in
theorem Bp_add (v w w' : Lt m → K) : Bp v (w + w') = Bp v w + Bp v w' := by
  unfold Bp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

omit h2 in
theorem Bp_smul (v w : Lt m → K) (c : K) : Bp v (c • w) = c * Bp v w := by
  unfold Bp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit h2 in
theorem Qs_two (q : Lt m → K) {x y : Lt m} (hxy : x.1 ≠ y.1) (α β : K) :
    Qs q (α • ev x + β • ev y) = q x * α ^ 2 + q y * β ^ 2 := by
  have hne : x ≠ y := ne_of_fst_ne hxy
  unfold Qs
  set w : Lt m → K := α • (ev x : Lt m → K) + β • (ev y : Lt m → K) with hw
  have e1 : ∀ z, q z * w z ^ 2 =
      (if z = x then q x * α ^ 2 else 0) + (if z = y then q y * β ^ 2 else 0) := by
    intro z
    by_cases hx : z = x
    · subst hx; simp [hw, hne]
    · by_cases hy : z = y
      · subst hy; simp [hw, hx]
      · simp [hw, hx, hy]
  have e2 : ∀ i : Fin m, w (i, false) * w (i, true) = 0 := by
    intro i
    by_cases hi : x.1 = i
    · have h1 : ((i, false) : Lt m) ≠ y := fun e => hxy (by rw [hi, ← e])
      have h3 : ((i, true) : Lt m) ≠ y := fun e => hxy (by rw [hi, ← e])
      by_cases hb : x = (i, false)
      · have : ((i, true) : Lt m) ≠ x := by rw [hb]; simp
        simp [hw, Pi.single_apply, h3, this]
      · simp [hw, Pi.single_apply, h1, Ne.symm hb]
    · have h1 : ((i, false) : Lt m) ≠ x := fun e => hi (by rw [← e])
      have h3 : ((i, true) : Lt m) ≠ x := fun e => hi (by rw [← e])
      by_cases hy : y = (i, false)
      · have : ((i, true) : Lt m) ≠ y := by rw [hy]; simp
        simp [hw, Pi.single_apply, h3, this]
      · simp [hw, Pi.single_apply, h1, Ne.symm hy]
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, add_zero]

/-! ## The root elements `xG` -/

end Two

/-- The root element `1 + rv c a + q_c E_{a'a}` (the Eichler transformation `E(e_{a'}, e_c)`). -/
noncomputable def xG (q : Lt m → K) (c a : Lt m) : Matrix (Lt m) (Lt m) K :=
  1 + (rv c a + q c • single (pt a) a 1)

/-- The scaled short root element `1 + t rv c a`. -/
noncomputable def xT (t : K) (c a : Lt m) : Matrix (Lt m) (Lt m) K := 1 + t • rv c a

theorem xG_of_zero {q : Lt m → K} {c : Lt m} (hc : q c = 0) (a : Lt m) : xG q c a = xS c a := by
  simp [xG, xS, hc]

theorem xT_one (c a : Lt m) : xT (1 : K) c a = xS c a := by simp [xT, xS]

section Two

variable (h2 : (2 : K) = 0)
include h2

theorem rv_two (c a : Lt m) :
    (rv c a : Matrix (Lt m) (Lt m) K) = single c a 1 + single (pt a) (pt c) 1 := by
  rw [rv, sg_two h2, sg_two h2, mul_one, one_smul, sub_eq_add_neg,
    neg_eq_of_add_eq_zero_left (add_self_vec h2 _)]

theorem sum_xG (q : Lt m → K) (c a x : Lt m) (F : Lt m → K) :
    ∑ u, xG q c a x u * F u = F x + ((if x = c then F a else 0) +
      (if x = pt a then F (pt c) + q c * F a else 0)) := by
  have e : ∀ u, xG q c a x u * F u = (if x = u then F u else 0) +
      ((rv c a : Matrix (Lt m) (Lt m) K) x u * F u +
        (if x = pt a ∧ u = a then q c * F a else 0)) := by
    intro u
    simp only [xG, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply,
      smul_eq_mul, add_mul]
    congr 1
    · split_ifs <;> simp
    · congr 1
      by_cases h : x = pt a ∧ u = a
      · obtain ⟨rfl, rfl⟩ := h; simp
      · have : ¬(pt a = x ∧ a = u) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
        simp [h, this]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_rv,
    sg_two h2, mul_one, one_mul]
  have e3 : (∑ u, if x = pt a ∧ u = a then q c * F a else 0) =
      if x = pt a then q c * F a else 0 := by
    by_cases hx : x = pt a
    · simp [hx]
    · simp [hx]
  rw [e3, sub_eq_add_neg, neg_two h2]
  by_cases hx : x = pt a
  · simp [hx]; ring
  · simp [hx]

theorem xG_mulVec (q : Lt m → K) (c a : Lt m) (v : Lt m → K) :
    xG q c a *ᵥ v = v + (v a • ev c + (v (pt c) + q c * v a) • ev (pt a)) := by
  funext x
  have : (xG q c a *ᵥ v) x = ∑ u, xG q c a x u * v u := rfl
  rw [this, sum_xG h2]
  by_cases h1 : x = c <;> by_cases h3 : x = pt a <;> simp [Pi.single_apply, h1, h3]

theorem xT_mulVec (t : K) {c a : Lt m} (hca : c.1 ≠ a.1) (v : Lt m → K) :
    xT t c a *ᵥ v = v + ((t * v a) • ev c + (t * v (pt c)) • ev (pt a)) := by
  have hc : c ≠ pt a := fun e => hca (by rw [e, pt_fst])
  funext x
  have : (xT t c a *ᵥ v) x = v x + t * ∑ u, (rv c a : Matrix (Lt m) (Lt m) K) x u * v u := by
    simp only [xT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rfl
  rw [this, sum_rv]
  simp only [sg_two h2, mul_one, one_mul]
  rw [sub_eq_add_neg, neg_two h2]
  by_cases h1 : x = c
  · subst h1; simp [hc]
  · by_cases h3 : x = pt a
    · subst h3; simp [h1]
    · simp [h1, h3]

theorem xG_ev_a (q : Lt m → K) {c a : Lt m} (hca : c.1 ≠ a.1) :
    xG q c a *ᵥ ev a = ev a + ev c + q c • ev (pt a) := by
  have h1 : pt c ≠ a := fun e => hca (by rw [← e]; rfl)
  rw [xG_mulVec h2]
  simp [Ne.symm h1, add_assoc]

theorem xG_ev_ptc (q : Lt m → K) {c a : Lt m} (hca : c.1 ≠ a.1) :
    xG q c a *ᵥ ev (pt c) = ev (pt c) + ev (pt a) := by
  have h1 : pt c ≠ a := fun e => hca (by rw [← e]; rfl)
  rw [xG_mulVec h2]
  simp [h1]

theorem xG_ev_other (q : Lt m → K) {c a u : Lt m} (h1 : u ≠ a) (h3 : u ≠ pt c) :
    xG q c a *ᵥ ev u = ev u := by
  rw [xG_mulVec h2]
  have e1 : (ev u : Lt m → K) a = 0 := by simp [Ne.symm h1]
  have e2 : (ev u : Lt m → K) (pt c) = 0 := by simp [Ne.symm h3]
  simp [e1, e2]

/-! ## Isometries -/

omit h2 in
theorem isLie_add {X X' : Matrix (Lt m) (Lt m) K} (hX : IsLie X) (hX' : IsLie X') :
    IsLie (X + X') := by
  unfold IsLie at *
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  calc Xᵀ * Jm + X'ᵀ * Jm + (Jm * X + Jm * X') = (Xᵀ * Jm + Jm * X) + (X'ᵀ * Jm + Jm * X') := by
        abel
    _ = 0 := by rw [hX, hX', add_zero]

omit h2 in
theorem isLie_smul (t : K) {X : Matrix (Lt m) (Lt m) K} (hX : IsLie X) : IsLie (t • X) := by
  unfold IsLie at *
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

theorem nG_sq (q : Lt m → K) {c a : Lt m} (hca : c.1 ≠ a.1) :
    (rv c a + q c • single (pt a) a 1 : Matrix (Lt m) (Lt m) K) *
      (rv c a + q c • single (pt a) a 1) = 0 := by
  have n1 : a ≠ pt a := ne_pt a
  have n2 : pt c ≠ pt a := fun e => hca (by rw [← pt_fst c, e, pt_fst])
  have n3 : a ≠ c := fun e => hca (by rw [e])
  have n4 : pt c ≠ c := pt_ne c
  rw [rv_two h2]
  simp [Matrix.add_mul, Matrix.mul_add, n1, n2, n3, n4]

theorem isOq_xG (q : Lt m → K) {c a : Lt m} (hca : c.1 ≠ a.1) (hq : q (pt a) = 0) :
    IsOq q (xG q c a) := by
  refine ⟨?_, fun v => ?_⟩
  · have hL : IsLie (rv c a + q c • single (pt a) a 1 : Matrix (Lt m) (Lt m) K) := by
      refine isLie_add (isLie_rv hca) (isLie_smul _ ?_)
      have := isLie_lv (K := K) (pt a)
      rwa [lv, pt_pt] at this
    have := isSp_one_add hL (nG_sq h2 q hca) 1
    rwa [one_smul] at this
  · have hpa : c.1 ≠ (pt a).1 := hca
    rw [xG_mulVec h2, Qs_add h2, Qs_two q hpa, Bp_add, Bp_smul, Bp_smul, Bp_ev, Bp_ev, pt_pt,
      hq]
    linear_combination (v a * v (pt c) + q c * v a ^ 2) * h2

theorem isOq_xT (q : Lt m → K) (t : K) {c a : Lt m} (hca : c.1 ≠ a.1) (hc : q c = 0)
    (hq : q (pt a) = 0) : IsOq q (xT t c a) := by
  refine ⟨isSp_one_add (isLie_rv hca) (rv_sq hca) t, fun v => ?_⟩
  have hpa : c.1 ≠ (pt a).1 := hca
  rw [xT_mulVec h2 t hca, Qs_add h2, Qs_two q hpa, Bp_add, Bp_smul, Bp_smul, Bp_ev, Bp_ev, pt_pt,
    hq, hc]
  linear_combination (t * v a * v (pt c)) * h2

theorem xT_sq (t : K) {c a : Lt m} (hca : c.1 ≠ a.1) : xT t c a * xT t c a = 1 := by
  simp only [xT, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, rv_sq hca, smul_zero, add_zero]
  rw [add_assoc, add_self_vec h2, add_zero]

theorem xG_sq (q : Lt m → K) {c a : Lt m} (hca : c.1 ≠ a.1) : xG q c a * xG q c a = 1 := by
  set N : Matrix (Lt m) (Lt m) K := rv c a + q c • single (pt a) a 1 with hN
  have e : (1 + N) * (1 + N) = 1 + (N + N) + N * N := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
  change (1 + N) * (1 + N) = 1
  rw [e, nG_sq h2 q hca, add_self_vec h2, add_zero, add_zero]

/-! ## Commutator identities -/

theorem comm_expand {A B : Matrix (Lt m) (Lt m) K} (hA : A * A = 0) (hB : B * B = 0) :
    (1 + A) * (1 + B) * (1 + A) * (1 + B) =
      1 + (A * B + B * A + A * (B * A) + B * (A * B) + A * (B * (A * B))) := by
  have key : (1 + A) * (1 + B) * (1 + A) * (1 + B) =
      1 + (A * B + B * A + A * (B * A) + B * (A * B) + A * (B * (A * B))) +
        (2 : K) • (A + B + A * B) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      hA, hB, Matrix.mul_zero, add_zero, two_smul]
    abel
  rw [key, h2, zero_smul, add_zero]

theorem comm_xT {a d b : Lt m} (had : a.1 ≠ d.1) (hab : a.1 ≠ b.1) (hdb : d.1 ≠ b.1) (t : K) :
    xT t a d * xS d b * xT t a d * xS d b = xT t a b := by
  have hA : (t • rv a d : Matrix (Lt m) (Lt m) K) * (t • rv a d) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rv_sq had, smul_zero, smul_zero]
  rw [xT, xS, comm_expand h2 hA (rv_sq hdb), xT]
  congr 1
  have n1 : d ≠ pt b := fun e => hdb (by rw [e, pt_fst])
  have n2 : pt a ≠ d := fun e => had (by rw [← e, pt_fst])
  have n3 : pt a ≠ pt b := fun e => hab (by rw [← pt_fst a, e, pt_fst])
  have n4 : b ≠ a := fun e => hab (by rw [e])
  have n5 : b ≠ pt d := fun e => hdb (by rw [e, pt_fst])
  have n6 : pt d ≠ a := fun e => had (by rw [← e, pt_fst])
  simp [rv_two h2, Matrix.add_mul, Matrix.mul_add, n1, n2, n3, n4, n5, n6]

theorem comm_xG (q : Lt m → K) {a c z : Lt m} (hac : a.1 ≠ c.1) (hza : z.1 ≠ a.1)
    (hzc : z.1 ≠ c.1) :
    xS a c * xG q z (pt c) * xS a c * xG q z (pt c) = xG q z (pt a) * xT (q z) a (pt c) := by
  have hB := nG_sq h2 q (c := z) (a := pt c) hzc
  rw [xS, xG, comm_expand h2 (rv_sq hac) hB, xG, xT]
  have n1 : c ≠ z := fun e => hzc (by rw [e])
  have n2 : pt a ≠ z := fun e => hza (by rw [← e, pt_fst])
  have n3 : pt a ≠ c := fun e => hac (by rw [← e, pt_fst])
  have n4 : c ≠ a := fun e => hac (by rw [e])
  have n5 : pt c ≠ a := fun e => hac (by rw [← e, pt_fst])
  have n6 : pt z ≠ a := fun e => hza (by rw [← e, pt_fst])
  have n7 : pt z ≠ pt c := fun e => hzc (by rw [← pt_fst z, e, pt_fst])
  have n9 : pt a ≠ a := pt_ne a
  have n10 : pt z ≠ c := fun e => hzc (by rw [← e, pt_fst])
  simp [rv_two h2, Matrix.add_mul, Matrix.mul_add, n1, n2, n3, n5, n6, n7, n9, n10]
  abel

end Two

/-! ## Invariance under the root elements -/

/-- Invariance under the root elements `xG q c a` with `a` outside the class `s`. -/
def GInv (s : Fin m) (q : Lt m → K) (Y : Submodule K (I3 (Lt m) → K)) : Prop :=
  ∀ c a : Lt m, c.1 ≠ a.1 → a.1 ≠ s → Pres Y (kr (xG q c a) (xG q c a) (xG q c a))

theorem exists_fresh_cls (l : List (Fin m)) (hl : l.length < m) : ∃ j : Fin m, j ∉ l := by
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ l.toFinset := fun j _ => List.mem_toFinset.2 (hc j)
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le l)
  simp at this
  omega

theorem pres_kr_mul {Y : Submodule K (I3 (Lt m) → K)} {A B : Matrix (Lt m) (Lt m) K}
    (hA : Pres Y (kr A A A)) (hB : Pres Y (kr B B B)) : Pres Y (kr (A * B) (A * B) (A * B)) := by
  rw [← kr_mul]; exact pres_mul hA hB

/-- **Root elements of `Ω` from commutators of isometries** (`2 = 0`, `q` vanishing off the class
`s`). -/
theorem gInv_of_omInv (h2 : (2 : K) = 0) (hm : 4 ≤ m) {s : Fin m} {q : Lt m → K}
    (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : OmInvQ q Y) :
    GInv s q Y := by
  intro c a hca has
  have hqa : q (pt a) = 0 := hq _ has
  have hqa' : q a = 0 := hq _ has
  by_cases hcs : c.1 = s
  · -- through a good class `e` and the commutator identity `comm_xG`
    obtain ⟨e, he⟩ := exists_fresh_cls [a.1, s] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    obtain ⟨hea, hes⟩ := he
    obtain ⟨d, hd⟩ := exists_fresh_cls [a.1, e, s] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    obtain ⟨hda, hde, hds⟩ := hd
    have hce : c.1 ≠ e := fun h => hes (h ▸ hcs)
    have hqe' : ∀ x : Lt m, x.1 = e → q x = 0 := fun x hx => hq x (hx ▸ hes)
    have hqd : ∀ x : Lt m, x.1 = d → q x = 0 := fun x hx => hq x (hx ▸ hds)
    set eL : Lt m := (e, false)
    set dL : Lt m := (d, false)
    have h1 : (pt a).1 ≠ eL.1 := fun h => hea (h.symm.trans (pt_fst a))
    have h3 : c.1 ≠ (pt eL).1 := hce
    have C1 := hY (xS (pt a) eL) (xG q c (pt eL)) (xS (pt a) eL) (xG q c (pt eL))
      (by rw [← xT_one]; exact isOq_xT h2 q 1 h1 hqa (hqe' _ rfl))
      (isOq_xG h2 q h3 (by rw [pt_pt]; exact hqe' _ rfl))
      (by rw [← xT_one]; exact xT_sq h2 1 h1) (xG_sq h2 q h3)
    rw [comm_xG h2 q h1 (by rw [pt_fst]; exact hca) h3, pt_pt] at C1
    have h4 : (pt a).1 ≠ dL.1 := fun h => hda (h.symm.trans (pt_fst a))
    have h5 : dL.1 ≠ (pt eL).1 := hde
    have h6 : (pt a).1 ≠ (pt eL).1 := h1
    have C2 := hY (xT (q c) (pt a) dL) (xS dL (pt eL)) (xT (q c) (pt a) dL) (xS dL (pt eL))
      (isOq_xT h2 q _ h4 hqa (hqd _ rfl))
      (by rw [← xT_one]; exact isOq_xT h2 q 1 h5 (hqd _ rfl) (by rw [pt_pt]; exact hqe' _ rfl))
      (xT_sq h2 _ h4) (by rw [← xT_one]; exact xT_sq h2 1 h5)
    rw [comm_xT h2 h4 h6 h5] at C2
    have key : xG q c a = xG q c a * xT (q c) (pt a) (pt eL) * xT (q c) (pt a) (pt eL) := by
      rw [Matrix.mul_assoc, xT_sq h2 _ h6, Matrix.mul_one]
    rw [key]
    exact pres_kr_mul C1 C2
  · -- a short root element: a commutator of two short root elements
    have hqc : q c = 0 := hq _ hcs
    rw [xG_of_zero hqc]
    obtain ⟨d, hd⟩ := exists_fresh_cls [c.1, a.1, s] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    obtain ⟨hdc, hda, hds⟩ := hd
    set dL : Lt m := (d, false)
    have hqd : ∀ x : Lt m, x.1 = d → q x = 0 := fun x hx => hq x (hx ▸ hds)
    have h1 : c.1 ≠ dL.1 := Ne.symm hdc
    have h3 : dL.1 ≠ a.1 := hda
    have C := hY (xT 1 c dL) (xS dL a) (xT 1 c dL) (xS dL a)
      (isOq_xT h2 q 1 h1 hqc (hqd _ rfl))
      (by rw [← xT_one]; exact isOq_xT h2 q 1 h3 (hqd _ rfl) hqa)
      (xT_sq h2 1 h1) (by rw [← xT_one]; exact xT_sq h2 1 h3)
    rwa [comm_xT h2 h1 hca h3, xT_one] at C

/-! ## Transport of basic tensors -/

/-- `xS c a · xS a c · xS c a`, exchanging `e_a` and `e_c` (and `e_{a'}`, `e_{c'}`). -/
noncomputable def tw (c a : Lt m) : Matrix (Lt m) (Lt m) K := xS c a * xS a c * xS c a

section Two

variable (h2 : (2 : K) = 0)
include h2

theorem tw_ev_a {c a : Lt m} (hca : c.1 ≠ a.1) : (tw c a : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev c := by
  have n1 : a ≠ c := fun e => hca (by rw [e])
  have n2 : a ≠ pt a := ne_pt a
  have n3 : c ≠ a := fun e => hca (by rw [e])
  have n4 : c ≠ pt c := ne_pt c
  rw [tw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, xS_ev_a hca, Matrix.mulVec_add,
    xS_ev_other n1 n2, xS_ev_a (Ne.symm hca), ← add_assoc, add_comm (ev a) (ev c), add_assoc,
    add_self_vec h2, add_zero, xS_ev_other n3 n4]

theorem tw_ev_c {c a : Lt m} (hca : c.1 ≠ a.1) : (tw c a : Matrix (Lt m) (Lt m) K) *ᵥ ev c = ev a := by
  have n1 : a ≠ c := fun e => hca (by rw [e])
  have n2 : a ≠ pt a := ne_pt a
  have n3 : c ≠ a := fun e => hca (by rw [e])
  have n4 : c ≠ pt c := ne_pt c
  rw [tw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, xS_ev_other n3 n4,
    xS_ev_a (Ne.symm hca), Matrix.mulVec_add, xS_ev_other n3 n4, xS_ev_a hca, add_comm (ev a) (ev c),
    ← add_assoc, add_self_vec h2, zero_add]

omit h2 in
theorem tw_ev_other {c a u : Lt m} (h₁ : u.1 ≠ a.1) (h₃ : u.1 ≠ c.1) :
    (tw c a : Matrix (Lt m) (Lt m) K) *ᵥ ev u = ev u := by
  have n1 : u ≠ a := ne_of_fst_ne h₁
  have n2 : u ≠ pt c := fun e => h₃ (by rw [e, pt_fst])
  have n3 : u ≠ c := ne_of_fst_ne h₃
  have n4 : u ≠ pt a := fun e => h₁ (by rw [e, pt_fst])
  rw [tw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, xS_ev_other n1 n2, xS_ev_other n3 n4,
    xS_ev_other n1 n2]

end Two

section Transport

variable (h2 : (2 : K) = 0) {s : Fin m} {q : Lt m → K} (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0)
  {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
  (F : (Lt m → K) → (Lt m → K) → (Lt m → K) → (I3 (Lt m) → K))
  (hF : ∀ (A : Matrix (Lt m) (Lt m) K) u v w, kr A A A *ᵥ F u v w = F (A *ᵥ u) (A *ᵥ v) (A *ᵥ w))
include h2 hq hY hF

omit h2 hF in
theorem pres_tw {c a : Lt m} (hca : c.1 ≠ a.1) (hc : c.1 ≠ s) (ha : a.1 ≠ s) :
    Pres Y (kr (tw c a) (tw c a) (tw c a)) := by
  have e1 := hY c a hca ha
  have e2 := hY a c (Ne.symm hca) hc
  rw [xG_of_zero (hq c hc)] at e1
  rw [xG_of_zero (hq a ha)] at e2
  exact pres_kr_mul (pres_kr_mul e1 e2) e1

omit hq hY in
theorem tw_F {c a y z : Lt m} (hca : c.1 ≠ a.1) (hy₁ : y.1 ≠ a.1) (hy₂ : y.1 ≠ c.1)
    (hz₁ : z.1 ≠ a.1) (hz₂ : z.1 ≠ c.1) :
    kr (tw c a) (tw c a) (tw c a) *ᵥ F (ev a) (ev y) (ev z) = F (ev c) (ev y) (ev z) ∧
    kr (tw c a) (tw c a) (tw c a) *ᵥ F (ev y) (ev a) (ev z) = F (ev y) (ev c) (ev z) ∧
    kr (tw c a) (tw c a) (tw c a) *ᵥ F (ev y) (ev z) (ev a) = F (ev y) (ev z) (ev c) := by
  simp only [hF, tw_ev_a h2 hca, tw_ev_other hy₁ hy₂, tw_ev_other hz₁ hz₂, and_self]

/-- **Transport of basic tensors** between triples of letters of distinct classes outside `s`. -/
theorem transport3 (hm : 10 ≤ m) {a₁ a₂ a₃ b₁ b₂ b₃ : Lt m} (ha₁₂ : a₁.1 ≠ a₂.1)
    (ha₁₃ : a₁.1 ≠ a₃.1) (ha₂₃ : a₂.1 ≠ a₃.1) (hb₁₂ : b₁.1 ≠ b₂.1) (hb₁₃ : b₁.1 ≠ b₃.1)
    (hb₂₃ : b₂.1 ≠ b₃.1) (sa₁ : a₁.1 ≠ s) (sa₂ : a₂.1 ≠ s) (sa₃ : a₃.1 ≠ s) (sb₁ : b₁.1 ≠ s)
    (sb₂ : b₂.1 ≠ s) (sb₃ : b₃.1 ≠ s) (h : F (ev a₁) (ev a₂) (ev a₃) ∈ Y) :
    F (ev b₁) (ev b₂) (ev b₃) ∈ Y := by
  obtain ⟨j₁, hj₁⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, b₁.1, b₂.1, b₃.1, s] (by simp; omega)
  obtain ⟨j₂, hj₂⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, b₁.1, b₂.1, b₃.1, s, j₁]
    (by simp; omega)
  obtain ⟨j₃, hj₃⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, b₁.1, b₂.1, b₃.1, s, j₁, j₂]
    (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj₁ hj₂ hj₃
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hj₁
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hj₂
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hj₃
  set f₁ : Lt m := (j₁, false)
  set f₂ : Lt m := (j₂, false)
  set f₃ : Lt m := (j₃, false)
  have e1 : f₁.1 = j₁ := rfl
  have e2 : f₂.1 = j₂ := rfl
  have e3 : f₃.1 = j₃ := rfl
  -- `a₁ ↦ f₁`
  have s1 : F (ev f₁) (ev a₂) (ev a₃) ∈ Y := by
    have := pres_tw hq hY (c := f₁) (a := a₁) p1 p7 sa₁ _ h
    rwa [(tw_F h2 F hF p1 ha₁₂.symm (Ne.symm p2) ha₁₃.symm (Ne.symm p3)).1] at this
  have s2 : F (ev f₁) (ev f₂) (ev a₃) ∈ Y := by
    have := pres_tw hq hY (c := f₂) (a := a₂) r2 r7 sa₂ _ s1
    rwa [(tw_F h2 F hF r2 (by rw [e1]; exact p2) (by rw [e1]; exact Ne.symm r8) ha₂₃.symm
      (Ne.symm r3)).2.1] at this
  have s3 : F (ev f₁) (ev f₂) (ev f₃) ∈ Y := by
    have := pres_tw hq hY (c := f₃) (a := a₃) t3 t7 sa₃ _ s2
    rwa [(tw_F h2 F hF t3 (by rw [e1]; exact p3) (by rw [e1]; exact Ne.symm t8)
      (by rw [e2]; exact r3) (by rw [e2]; exact Ne.symm t9)).2.2] at this
  have s4 : F (ev b₁) (ev f₂) (ev f₃) ∈ Y := by
    have := pres_tw hq hY (c := b₁) (a := f₁) (Ne.symm p4) sb₁ p7 _ s3
    rwa [(tw_F h2 F hF (Ne.symm p4) (by rw [e2, e1]; exact r8) (by rw [e2]; exact r4)
      (by rw [e3, e1]; exact t8) (by rw [e3]; exact t4)).1] at this
  have s5 : F (ev b₁) (ev b₂) (ev f₃) ∈ Y := by
    have := pres_tw hq hY (c := b₂) (a := f₂) (Ne.symm r5) sb₂ r7 _ s4
    rwa [(tw_F h2 F hF (Ne.symm r5) (by rw [e2]; exact Ne.symm r4) hb₁₂ (by rw [e3, e2]; exact t9)
      (by rw [e3]; exact t5)).2.1] at this
  have := pres_tw hq hY (c := b₃) (a := f₃) (Ne.symm t6) sb₃ t7 _ s5
  rwa [(tw_F h2 F hF (Ne.symm t6) (by rw [e3]; exact Ne.symm t4) hb₁₃ (by rw [e3]; exact Ne.symm t5)
    hb₂₃).2.2] at this

end Transport

end GroupIso.W21Ax
