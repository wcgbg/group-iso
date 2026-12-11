import GroupIso.ThreeTensor.Alg3.W16Ax.Pos

/-!
# Position operators on the tensor cube in characteristic two

In characteristic `2` the element `e = (123) + (132)` of the position algebra is idempotent with
`1 - e = 1 + (123) + (132) = cyc` (`cubic:binary-pure-powers`: "put `e = (123)+(132)` in the position
algebra. Then `e² = e`"). So the tensor cube splits as `ker cyc ⊕ im cyc`, the first summand being
`e V^{⊗3}` and the second `(1 - e) V^{⊗3}`, the rotation-invariant tensors. This file defines the
subspaces used for the pure cube in characteristic `2` (`cubic:binary-pure-powers`):

* `E2 = ker cyc` (`= e V^{⊗3}`) with the simple layer `E1 = om(T)`, `om = (1 + sw)(1 + cyc)`;
  `1 + sw` maps `E2` into `E1` with kernel `E2 ∩ Tp3 = E1` (`e2tp_le_e1`);
* `R2 = im cyc` (`= (1 - e) V^{⊗3}`) `⊇ Gam3 ⊇ Lam2`, with `Lam2 = (1 + sw)(im cyc)` the image of
  the alternating insertion `Λ³V → V^{⊗3}`, the symmetric tensors vanishing at index triples with a
  repeated letter (`gamZero_le_lam2`); `1 + sw` maps `R2` into `Lam2` with kernel `Gam3`.
-/

namespace GroupIso.W16Ax

open GroupIso.W11Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- `1 + sw`. -/
def ps2 : (Idx n → K) →ₗ[K] (Idx n → K) := LinearMap.id + sw

/-- `om = (1 + sw)(1 + cyc)`. -/
def om : (Idx n → K) →ₗ[K] (Idx n → K) := ps2 ∘ₗ (LinearMap.id + cyc)

@[simp] theorem ps2_apply (f : Idx n → K) (i j k : Fin n) :
    ps2 f (i, j, k) = f (i, j, k) + f (i, k, j) := rfl

theorem om_apply (f : Idx n → K) (i j k : Fin n) :
    om f (i, j, k) = (f (i, j, k) + (f (i, j, k) + f (k, i, j) + f (j, k, i))) +
      (f (i, k, j) + (f (i, k, j) + f (j, i, k) + f (k, j, i))) := rfl

theorem ps2_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) : ps2 (act h f) = act h (ps2 f) := by
  simp only [ps2, LinearMap.add_apply, LinearMap.id_apply, sw_act, map_add]

theorem om_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) : om (act h f) = act h (om f) := by
  simp only [om, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, cyc_act, map_add,
    ps2_act]

theorem ps2cyc_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    (ps2 ∘ₗ cyc) (act h f) = act h ((ps2 ∘ₗ cyc) f) := by
  simp only [LinearMap.comp_apply, cyc_act, ps2_act]

/-- `ker cyc = e V^{⊗3}`. -/
def E2 : Submodule K (Idx n → K) := LinearMap.ker cyc

/-- `im cyc = (1 - e) V^{⊗3}`. -/
def R2 : Submodule K (Idx n → K) := LinearMap.range cyc

/-- The simple layer `om(T)` of `E2`. -/
def E1 : Submodule K (Idx n → K) := LinearMap.range om

/-- `(1 + sw)(im cyc)`: the image of the alternating insertion. -/
def Lam2 : Submodule K (Idx n → K) := LinearMap.range (ps2 ∘ₗ cyc)

theorem allInv_E2 : AllInv (E2 : Submodule K (Idx n → K)) := allInv_ker cyc_act

theorem allInv_range {F : (Idx n → K) →ₗ[K] (Idx n → K)}
    (hF : ∀ h f, F (act h f) = act h (F f)) : AllInv (LinearMap.range F) := by
  rintro h _ ⟨f, rfl⟩
  exact ⟨act h f, hF h f⟩

theorem allInv_R2 : AllInv (R2 : Submodule K (Idx n → K)) := allInv_range cyc_act

theorem allInv_E1 : AllInv (E1 : Submodule K (Idx n → K)) := allInv_range om_act

theorem allInv_Lam2 : AllInv (Lam2 : Submodule K (Idx n → K)) := allInv_range ps2cyc_act

section Two

variable (h2 : (2 : K) = 0)
include h2

theorem om_mem_E2 (g : Idx n → K) : om g ∈ E2 := by
  rw [E2, LinearMap.mem_ker]
  funext ⟨i, j, k⟩
  simp only [cyc_apply, om_apply, Pi.zero_apply]
  linear_combination (2 * (g (i, j, k) + g (k, i, j) + g (j, k, i) + g (i, k, j) + g (j, i, k) +
    g (k, j, i))) * h2

omit h2 in
theorem om_mem_Tp3 (g : Idx n → K) : om g ∈ Tp3 :=
  mem_Tp3.2 fun i j k => by simp only [om_apply]; ring

theorem e1_le : (E1 : Submodule K (Idx n → K)) ≤ E2 ⊓ Tp3 := by
  rintro _ ⟨g, rfl⟩
  exact ⟨om_mem_E2 h2 g, om_mem_Tp3 g⟩

omit h2 in
theorem ps2_mem_E1 {f : Idx n → K} (hf : f ∈ E2) : ps2 f ∈ E1 := by
  refine ⟨f, ?_⟩
  rw [E2, LinearMap.mem_ker] at hf
  simp only [om, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hf, add_zero]

theorem tp3_of_ps2 {f : Idx n → K} (h0 : ps2 f = 0) : f ∈ Tp3 :=
  mem_Tp3.2 fun i j k => by
    have := congrFun h0 (i, j, k)
    simp only [ps2_apply, Pi.zero_apply] at this
    linear_combination this - f (i, j, k) * h2

/-- Rotation-invariant tensors lie in `im cyc` (`3 = 1`). -/
theorem rot_le_R2 {f : Idx n → K} (hf : ∀ i j k, f (k, i, j) = f (i, j, k)) : f ∈ R2 := by
  refine ⟨f, ?_⟩
  funext ⟨i, j, k⟩
  simp only [cyc_apply]
  rw [hf i j k, show f (j, k, i) = f (i, j, k) from (hf j k i).symm]
  linear_combination f (i, j, k) * h2

theorem gam3_le_R2 : (Gam3 : Submodule K (Idx n → K)) ≤ R2 := fun _ hf =>
  rot_le_R2 h2 (mem_Gam3.1 hf).2

omit h2 in
theorem R2_rot {f : Idx n → K} (hf : f ∈ R2) : ∀ i j k, f (k, i, j) = f (i, j, k) := by
  obtain ⟨g, rfl⟩ := hf
  intro i j k
  simp only [cyc_apply]
  ring

theorem gam3_of_R2 {f : Idx n → K} (hf : f ∈ R2) (h0 : ps2 f = 0) : f ∈ Gam3 :=
  mem_Gam3.2 ⟨mem_Tp3.1 (tp3_of_ps2 h2 h0), R2_rot hf⟩

omit h2 in
theorem ps2_mem_Lam2 {f : Idx n → K} (hf : f ∈ R2) : ps2 f ∈ Lam2 := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨g, rfl⟩

omit h2 in
theorem lam2_le_gam3 : (Lam2 : Submodule K (Idx n → K)) ≤ Gam3 := by
  rintro _ ⟨g, rfl⟩
  refine mem_Gam3.2 ⟨fun i j k => ?_, fun i j k => ?_⟩ <;>
  · simp only [LinearMap.comp_apply, ps2_apply, cyc_apply]; ring

/-- The values of a vector of `E2 ∩ Tp3` at index triples with a repeated letter. -/
theorem e2tp_rep {f : Idx n → K} (hE : f ∈ E2) (hT : f ∈ Tp3) (a b : Fin n) :
    f (b, a, a) = 0 ∧ f (a, b, a) = f (a, a, b) := by
  rw [E2, LinearMap.mem_ker] at hE
  have hT' := mem_Tp3.1 hT
  have c := congrFun hE (a, a, b)
  simp only [cyc_apply, Pi.zero_apply] at c
  have e : f (a, b, a) = f (a, a, b) := hT' a a b
  refine ⟨?_, e⟩
  rw [e] at c
  linear_combination c - f (a, a, b) * h2

theorem e2_diag {f : Idx n → K} (hE : f ∈ E2) (a : Fin n) : f (a, a, a) = 0 := by
  rw [E2, LinearMap.mem_ker] at hE
  have c := congrFun hE (a, a, a)
  simp only [cyc_apply, Pi.zero_apply] at c
  linear_combination c - f (a, a, a) * h2

/-- The rotation class of the increasing arrangement. -/
def O1 (i j k : Fin n) : Prop :=
  (i < j ∧ j < k) ∨ (k < i ∧ i < j) ∨ (j < k ∧ k < i)

instance (i j k : Fin n) : Decidable (O1 i j k) := by unfold O1; infer_instance

/-- The preimage of a vector of `E2 ∩ Tp3` under `om`. -/
def preE (f : Idx n → K) (ι : Idx n) : K :=
  if ι.2.1 = ι.2.2 then (if ι.1 = ι.2.1 then 0 else f (ι.2.1, ι.2.1, ι.1))
  else if ι.1 = ι.2.1 then f ι
  else if ι.1 = ι.2.2 then 0
  else if O1 ι.1 ι.2.1 ι.2.2 then f ι else 0

/-- **`E2 ∩ Tp3 = om(T)`.** -/
theorem e2tp_le_e1 {f : Idx n → K} (hE : f ∈ E2) (hT : f ∈ Tp3) : f ∈ E1 := by
  have hT' := mem_Tp3.1 hT
  have hc : ∀ i j k, f (i, j, k) + f (k, i, j) + f (j, k, i) = 0 := fun i j k => by
    rw [E2, LinearMap.mem_ker] at hE
    exact congrFun hE (i, j, k)
  have rep := e2tp_rep h2 hE hT
  have dg := e2_diag h2 hE
  set g := preE f with hg
  -- `g` lies in `E2`
  have hgc : cyc g = 0 := by
    funext ⟨i, j, k⟩
    simp only [cyc_apply, Pi.zero_apply, hg, preE]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
        linear_combination f (i, i, k) * h2
    by_cases hjk : j = k
    · subst hjk
      simp [hij, Ne.symm hij]
      linear_combination f (j, j, i) * h2
    by_cases hik : i = k
    · subst hik
      simp [hij, Ne.symm hij]
      linear_combination f (i, i, j) * h2
    simp only [hij, hjk, hik, Ne.symm hij, Ne.symm hjk, Ne.symm hik, ite_false]
    have r1 : O1 k i j ↔ O1 i j k := by unfold O1; tauto
    have r2 : O1 j k i ↔ O1 i j k := by unfold O1; tauto
    simp only [r1, r2]
    split_ifs
    · exact hc i j k
    · ring
  have hgs : ps2 g = f := by
    funext ⟨i, j, k⟩
    simp only [ps2_apply, hg, preE]
    by_cases hjk : j = k
    · subst hjk
      by_cases hij : i = j
      · subst hij; simp [dg]
      · simp only [hij, ite_true, ite_false]
        rw [(rep j i).1]
        linear_combination f (j, j, i) * h2
    by_cases hij : i = j
    · subst hij
      simp [hjk, Ne.symm hjk]
    by_cases hik : i = k
    · subst hik
      simp [hij, hjk]
      exact ((rep i j).2).symm
    simp only [hij, hjk, hik, Ne.symm hjk, ite_false]
    rw [hT' i j k]
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    unfold O1
    simp only [Fin.lt_def]
    split_ifs <;> first | omega | ring1
  refine ⟨g, ?_⟩
  simp only [om, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hgc, add_zero, hgs]

omit h2 in
/-- A symmetric tensor vanishes at the index triples with a repeated letter as soon as it vanishes
at those of the form `(i, i, j)`. -/
theorem gam_zero_rep {f : Idx n → K} (hf : f ∈ Gam3) (hz : ∀ i j, f (i, i, j) = 0) (a b : Fin n) :
    f (a, b, b) = 0 ∧ f (b, a, b) = 0 := by
  have h := mem_Gam3.1 hf
  refine ⟨?_, ?_⟩
  · rw [h.2 b b a]; exact hz b a
  · rw [h.1 b b a]; exact hz b a

omit h2 in
/-- **Symmetric tensors vanishing on repeated letters lie in `Lam2`.** -/
theorem gamZero_le_lam2 {f : Idx n → K} (hf : f ∈ Gam3) (hz : ∀ i j, f (i, i, j) = 0) :
    f ∈ Lam2 := by
  have h := mem_Gam3.1 hf
  have zr := gam_zero_rep hf hz
  refine ⟨fun ι => if ι.1 < ι.2.1 ∧ ι.2.1 < ι.2.2 then f ι else 0, ?_⟩
  funext ⟨i, j, k⟩
  simp only [LinearMap.comp_apply, ps2_apply, cyc_apply]
  have e1 : f (k, i, j) = f (i, j, k) := h.2 i j k
  have e2 : f (j, k, i) = f (i, j, k) := (h.2 j k i).symm
  have e3 : f (i, k, j) = f (i, j, k) := h.1 i j k
  have e4 : f (j, i, k) = f (i, j, k) := by rw [h.1 j k i, e2]
  have e5 : f (k, j, i) = f (i, j, k) := by rw [h.1 k i j, e1]
  rw [e1, e2, e3, e4, e5]
  by_cases hij : i = j
  · subst hij; rw [hz]; simp
  by_cases hjk : j = k
  · subst hjk; rw [(zr i j).1]; simp
  by_cases hik : i = k
  · subst hik; rw [(zr j i).2]; simp
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
  have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
  simp only [Fin.lt_def]
  split_ifs <;> first | omega | ring1

end Two

end GroupIso.W16Ax
