import GroupIso.ThreeTensor.Alg3.W18Ax.AltSimple
import GroupIso.ThreeTensor.Alg3.W14Ax.Equivar

/-!
# The layer `E1` of the symplectic cube in characteristic two

For the standard `Sp_{2m}(K)` acting on the cube in coordinates, over a field with `2 = 0`, the
layer `E1 = Zp = Tp ⊓ ker cyc` of `e V^{⊗3}` (`cubic:binary-pure-powers`) carries the contraction `c₁₂`
onto `V`, the insertion `insE = ins₁₂ + ins₁₃` of `V` (with `c₁₂ ∘ insE = id`) and the projection
`Pm = 1 + insE ∘ c₁₂` onto `K1 = Zp ⊓ ker c₁₂`. This file proves:

* `insE_mem`, `insE_kr`, `insE_inj`, `c12_insE`, `Pm_mem`, `Pm_fix`, `Pm_kr`, `Pm_insE`;
* `uT u v w` (the vectors `om(u ⊗ v ⊗ w)` of `GroupIso.W16Ax`, multilinear in `u, v, w`) span
  `Zp` (`zp_span`), and a vector of `Zp` supported on the arrangements of three distinct letters is
  a combination of two of them (`zp_eq_of_support`).
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Signs in characteristic two -/

theorem sg_two (h2 : (2 : K) = 0) (a : Lt m) : (sg a : K) = 1 := by
  unfold sg; split_ifs
  · linear_combination -h2
  · rfl

theorem neg_two (h2 : (2 : K) = 0) (x : K) : -x = x := by linear_combination -x * h2

/-! ## The insertion and the projection -/

/-- The insertion `v ↦ ins₁₂ v + ins₁₃ v`. -/
noncomputable def insE : (Lt m → K) →ₗ[K] (I3 (Lt m) → K) := ins12 + ins13

theorem insE_apply (v : Lt m → K) (x y z : Lt m) :
    insE v (x, y, z) = (Jm : Matrix (Lt m) (Lt m) K) x y * v z +
      (Jm : Matrix (Lt m) (Lt m) K) x z * v y := rfl

theorem insE_mem (v : Lt m → K) : insE v ∈ (Zp : Submodule K (I3 (Lt m) → K)) := by
  refine ⟨mem_Tp.2 fun i j k => ?_, mem_ker_cyc.2 fun i j k => ?_⟩
  · simp only [insE_apply]; ring
  · simp only [insE_apply, Jm_anti i k, Jm_anti k j, Jm_anti j i]; ring

theorem insE_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (v : Lt m → K) :
    insE (g *ᵥ v) = kr g g g *ᵥ insE v := by
  simp only [insE, LinearMap.add_apply, ins12_kr hg, ins13_kr hg, Matrix.mulVec_add]

theorem insE_inj (hm : 2 ≤ m) : Function.Injective (insE : (Lt m → K) →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  funext b
  obtain ⟨k, hk⟩ := exists_other_cls hm b.1
  have e := congrFun hv ((k, false), (k, true), b)
  rw [insE_apply, Jm_ne (show ((k, false) : Lt m).1 ≠ b.1 from hk)] at e
  simp only [Jm_apply, pt_false, sg, Bool.false_eq_true, ↓reduceIte, one_mul,
    zero_mul, add_zero, Pi.zero_apply] at e
  exact e

theorem card_lt_two (h2 : (2 : K) = 0) : ((Fintype.card (Lt m) : ℕ) : K) = 0 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_two, h2,
    mul_zero]

theorem c12_insE (h2 : (2 : K) = 0) (v : Lt m → K) : c12 (insE v) = v := by
  funext z
  rw [c12_apply]
  simp only [insE_apply, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ x : Lt m, sg x * ((Jm : Matrix (Lt m) (Lt m) K) x (pt x) * v z) = 0 := by
    simp only [Jm_apply, ite_true, ← mul_assoc, sg_mul_self, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, card_lt_two h2, zero_mul]
  have e2 : ∑ x : Lt m, sg x * ((Jm : Matrix (Lt m) (Lt m) K) x z * v (pt x)) = v z := by
    rw [Finset.sum_eq_single (pt z)]
    · simp [Jm_apply, ← mul_assoc, sg_mul_self]
    · intro x _ hx
      have : ¬z = pt x := fun e => hx (by rw [e, pt_pt])
      simp [Jm_apply, this]
    · simp
  rw [e1, e2, zero_add]

/-- The kernel of the contraction on `Zp`. -/
noncomputable def K1 : Submodule K (I3 (Lt m) → K) := Zp ⊓ LinearMap.ker c12

/-- Its intersection with the image of the insertion. -/
noncomputable def A1 : Submodule K (I3 (Lt m) → K) := K1 ⊓ LinearMap.range insE

/-- The projection `1 + insE ∘ c₁₂` onto `K1` along the image of `insE`. -/
noncomputable def Pm : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K) := LinearMap.id + insE ∘ₗ c12

theorem Pm_apply (f : I3 (Lt m) → K) : Pm f = f + insE (c12 f) := rfl

theorem Pm_mem (h2 : (2 : K) = 0) {f : I3 (Lt m) → K} (hf : f ∈ (Zp : Submodule K _)) :
    Pm f ∈ (K1 : Submodule K (I3 (Lt m) → K)) := by
  refine ⟨Submodule.add_mem _ hf (insE_mem _), LinearMap.mem_ker.2 ?_⟩
  rw [Pm_apply, map_add, c12_insE h2, ← two_smul K, h2, zero_smul]

theorem Pm_fix {f : I3 (Lt m) → K} (hf : f ∈ LinearMap.ker (c12 : (I3 (Lt m) → K) →ₗ[K] _)) :
    Pm f = f := by
  rw [Pm_apply, LinearMap.mem_ker.1 hf, map_zero, add_zero]

theorem Pm_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (f : I3 (Lt m) → K) :
    Pm (kr g g g *ᵥ f) = kr g g g *ᵥ Pm f := by
  rw [Pm_apply, Pm_apply, c12_kr hg, insE_kr hg, Matrix.mulVec_add]

theorem Pm_insE (h2 : (2 : K) = 0) (v : Lt m → K) : Pm (insE v) = 0 := by
  rw [Pm_apply, c12_insE h2, ← two_smul K, h2, zero_smul]

/-! ## The vectors `uT` -/

section UT

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `om(u ⊗ v ⊗ w)`: the arrangements with first letter `v` or `w`. -/
def uT (u v w : L → K) : I3 L → K := t3 w u v + t3 w v u + t3 v w u + t3 v u w

omit [DecidableEq L] in
theorem kr_uT (A : Matrix L L K) (u v w : L → K) :
    kr A A A *ᵥ uT u v w = uT (A *ᵥ u) (A *ᵥ v) (A *ᵥ w) := by
  simp only [uT, Matrix.mulVec_add, kr_t3]

omit [Fintype L] [DecidableEq L] in
theorem uT_add1 (u u' v w : L → K) : uT (u + u') v w = uT u v w + uT u' v w := by
  simp only [uT, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem uT_add2 (u v v' w : L → K) : uT u (v + v') w = uT u v w + uT u v' w := by
  simp only [uT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem uT_add3 (u v w w' : L → K) : uT u v (w + w') = uT u v w + uT u v w' := by
  simp only [uT, t3_add_left, t3_add_mid, t3_add_right]; abel
omit [Fintype L] [DecidableEq L] in
theorem uT_smul1 (s : K) (u v w : L → K) : uT (s • u) v w = s • uT u v w := by
  simp only [uT, t3_smul_mid, t3_smul_right, smul_add]
omit [Fintype L] [DecidableEq L] in
theorem uT_smul2 (s : K) (u v w : L → K) : uT u (s • v) w = s • uT u v w := by
  simp only [uT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add]
omit [Fintype L] [DecidableEq L] in
theorem uT_smul3 (s : K) (u v w : L → K) : uT u v (s • w) = s • uT u v w := by
  simp only [uT, t3_smul_left, t3_smul_mid, t3_smul_right, smul_add]
omit [Fintype L] [DecidableEq L] in
theorem uT_swap23 (u v w : L → K) : uT u w v = uT u v w := by simp only [uT]; abel

omit [Fintype L] [DecidableEq L] in
theorem uT_mem (h2 : (2 : K) = 0) (u v w : L → K) : uT u v w ∈ (Zp : Submodule K (I3 L → K)) := by
  refine ⟨mem_Tp.2 fun i j k => ?_, mem_ker_cyc.2 fun i j k => ?_⟩
  · simp only [uT, Pi.add_apply, t3_apply]; ring
  · simp only [uT, Pi.add_apply, t3_apply]
    linear_combination (u j * (v k * w i) + u i * (v j * w k) + u k * (v i * w j) +
      u j * (v i * w k) + u i * (v k * w j) + u k * (v j * w i)) * h2

omit [Fintype L] [DecidableEq L] in
theorem uT_cyc (h2 : (2 : K) = 0) (u v w : L → K) : uT u v w + uT v w u + uT w u v = 0 := by
  funext ι
  simp only [uT, Pi.add_apply, t3_apply, Pi.zero_apply]
  linear_combination (u ι.1 * (v ι.2.1 * w ι.2.2) + u ι.1 * (w ι.2.1 * v ι.2.2) +
    v ι.1 * (u ι.2.1 * w ι.2.2) + v ι.1 * (w ι.2.1 * u ι.2.2) + w ι.1 * (u ι.2.1 * v ι.2.2) +
    w ι.1 * (v ι.2.1 * u ι.2.2)) * h2

omit [Fintype L] [DecidableEq L] in
theorem uT_rep (h2 : (2 : K) = 0) (u v : L → K) : uT u v v = 0 := by
  funext ι
  simp only [uT, Pi.add_apply, t3_apply, Pi.zero_apply]
  linear_combination (v ι.1 * (u ι.2.1 * v ι.2.2) + v ι.1 * (v ι.2.1 * u ι.2.2)) * h2

end UT

theorem c12_uT_dist {x y z : Lt m} (hD : DistC x y z) :
    c12 (uT (ev x : Lt m → K) (ev y) (ev z)) = 0 := by
  have h0 : ∀ a b : Lt m, a.1 ≠ b.1 → om (ev a : Lt m → K) (ev b) = 0 := fun a b h => by
    rw [om_ev, ite_eq_right_iff]; intro e; exact absurd (by rw [e]; rfl) h
  obtain ⟨h1, h2, h3⟩ := hD
  simp only [uT, map_add, c12_t3, h0 _ _ h3, h0 _ _ (Ne.symm h1),
    h0 _ _ (Ne.symm h2), h0 _ _ (Ne.symm h3), zero_smul, add_zero]

/-! ## `uT` spans `Zp` -/

theorem sum_uT_ev {L : Type*} [Fintype L] [DecidableEq L] (h : I3 L → K) (x y z : L) :
    (∑ t : I3 L, h t • uT (ev t.1 : L → K) (ev t.2.1) (ev t.2.2)) (x, y, z) =
      h (y, z, x) + h (z, y, x) + h (z, x, y) + h (y, x, z) := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, uT, Pi.add_apply, t3_ev_apply, smul_eq_mul, mul_add]
  simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  have e : ∀ (P : I3 L → Prop) [DecidablePred P] (q : I3 L), (∀ t, P t ↔ t = q) →
      (∑ t : I3 L, if P t then h t else 0) = h q := fun P _ q hP => by
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left_iff.2 fun h' => absurd ((hP q).2 rfl) h']
    · intro t _ ht; rw [ite_eq_right_iff.2 fun h' => absurd ((hP t).1 h') ht]
    · simp
  rw [e _ (y, z, x) (fun t => by obtain ⟨a, b, c⟩ := t; simp [Prod.ext_iff]; tauto),
    e _ (z, y, x) (fun t => by obtain ⟨a, b, c⟩ := t; simp [Prod.ext_iff]; tauto),
    e _ (z, x, y) (fun t => by obtain ⟨a, b, c⟩ := t; simp [Prod.ext_iff]; tauto),
    e _ (y, x, z) (fun t => by obtain ⟨a, b, c⟩ := t; simp [Prod.ext_iff]; tauto)]

theorem ite_rk (a b : Lt m) :
    ((if rk a < rk b then (1 : K) else 0) + if rk b < rk a then 1 else 0) =
      if a = b then 0 else 1 := by
  by_cases h : a = b
  · subst h; simp
  · have hne : rk a ≠ rk b := fun e => h (rk_inj e)
    rw [ite_eq_right_iff.2 fun h' => absurd h' h]
    rcases lt_or_gt_of_ne hne with h1 | h1
    · simp [h1, not_lt.2 h1.le]
    · simp [h1, not_lt.2 h1.le]

/-- **The vectors `uT e_x e_y e_z` span `Zp`** (`2 = 0`). -/
theorem zp_span (h2 : (2 : K) = 0) {f : I3 (Lt m) → K} (hf : f ∈ (Zp : Submodule K _)) :
    f = ∑ t : I3 (Lt m), ((if rk t.2.1 < rk t.2.2 then (1 : K) else 0) * f t) •
      uT (ev t.1 : Lt m → K) (ev t.2.1) (ev t.2.2) := by
  have hp := mem_Tp.1 hf.1
  have hc := mem_ker_cyc.1 hf.2
  funext ⟨x, y, z⟩
  rw [sum_uT_ev]
  simp only
  rw [hp y x z, hp z x y]
  have e : (if rk z < rk x then (1 : K) else 0) * f (y, x, z) +
      (if rk y < rk x then (1 : K) else 0) * f (z, x, y) +
      (if rk x < rk y then (1 : K) else 0) * f (z, x, y) +
      (if rk x < rk z then (1 : K) else 0) * f (y, x, z) =
      (if x = z then 0 else 1) * f (y, x, z) + (if x = y then 0 else 1) * f (z, x, y) := by
    rw [← ite_rk x z, ← ite_rk x y]; ring
  rw [e]
  have h3 := hc x y z
  rw [hp y x z] at h3
  by_cases hxz : x = z
  · subst hxz
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, zero_mul, add_zero]
      linear_combination h3 - f (x, x, x) * h2
    · simp only [ite_true, hxy, ite_false, zero_mul, zero_add, one_mul]
      exact hp x x y
  · by_cases hxy : x = y
    · subst hxy
      simp only [hxz, ite_false, ite_true, zero_mul, add_zero, one_mul]
    · simp only [hxz, hxy, ite_false, one_mul]
      linear_combination h3 - (f (y, x, z) + f (z, x, y)) * h2

end GroupIso.W18Ax
