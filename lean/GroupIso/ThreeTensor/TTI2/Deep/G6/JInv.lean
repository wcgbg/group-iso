import GroupIso.ThreeTensor.TTI2.Deep.G6.Pair
import GroupIso.ThreeTensor.TTI2.Deep.G6.Solve

/-!
# Step G6: the pairing submodule is `H`-invariant, and the translations lie in it for all of `H`

The pairing submodule `J(Z) = Σ_i κ_i(V_i ⊗ B_i)` of the construction of
`tensor:affine-normalization` (`tensor:pairing-map-its-parameters`, `W9Deep.jBasis`): "The insertion maps commute
with these induced actions, so `𝒥` is `H`-equivariant"; and the conclusion of `tensor:change-origin-h` and of Step G6 (`tensor:G6`) for all of `H`: once the listed translations of
the translated comparison lie in `J(Z)`, "the cocycle identity shows that `c_h^b = c_h + b - ρ_h(b)`
belongs to `J(Z)` for every `h ∈ H`", which is the input of Step G7 (`tensor:G7`).

* `ins0`, `ins1`, `ins2`: the insertions `κ_i(e_a ⊗ η)` in the coordinates `eG` of
  `Z = V_0 ⊗ V_1 ⊗ V_2`; `mulVec_ins0` etc.: they intertwine the actions,
  `ρ_h κ_i(e_a ⊗ η) = Σ_{a'} ρ_i(h)_{a' a} κ_i(e_{a'} ⊗ (ρ_j(h) ⊗ ρ_l(h)) η)`;
* `decVec_insG0` etc.: the listed insertions (`W9Deep.insG`) decode to them;
* `jSpan_inv`: on the calls with irreducible arguments, for `C ≥ W9Deep.lcC1`, the span `J(Z)`
  of `W9Deep.jBasis C` is preserved by `ρ_h` for every `h ∈ H`;
* `cocycle_mem_of_gens`: for an invariant subspace and a translation cocycle (with `P = 0`)
  whose listed generator values lie in it, all values lie in it;
* `tCall_cocycle_mem`: hence, when every listed translation of the call is zero or the system of
  Step G6 is solvable, every translation `c_h^b` (`h ∈ H`) of the translated comparison
  `W9Deep.tCall C f` lies in `J(Z)`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W10Deep

open Matrix
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin)
open GroupIso.Deg2.Alg (CallSt pOf L_one L_mul)
open GroupIso.Deg2.Alg2.FpA (elt vel md decFp_singleton getD_map_range cast_md)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (Tri eG eG_val eG_apply mulVec_root)
open GroupIso.W9Deep
open GroupIso.W9Deep (cocycleOK_tInst Psp_tInst tCall_c_mem_span)

/-! ### Insertions in coordinates -/

section Ins

variable {K : Type*} [CommRing K] (d : ℕ → ℕ)

/-- The insertion `κ_0(e_a ⊗ η)`, `η ∈ V_1 ⊗ V_2`. -/
noncomputable def ins0 (a : Fin (d 0)) (η : Fin (d 1 * d 2) → K) : Fin (shapeDim d rootShape) → K :=
  fun z => if ((eG d).symm z).1 = a then
    η (finProdFinEquiv (((eG d).symm z).2.1, ((eG d).symm z).2.2)) else 0

/-- The insertion `κ_1(e_a ⊗ η)`, `η ∈ V_0 ⊗ V_2`. -/
noncomputable def ins1 (a : Fin (d 1)) (η : Fin (d 0 * d 2) → K) : Fin (shapeDim d rootShape) → K :=
  fun z => if ((eG d).symm z).2.1 = a then
    η (finProdFinEquiv (((eG d).symm z).1, ((eG d).symm z).2.2)) else 0

/-- The insertion `κ_2(e_a ⊗ η)`, `η ∈ V_0 ⊗ V_1`. -/
noncomputable def ins2 (a : Fin (d 2)) (η : Fin (d 0 * d 1) → K) : Fin (shapeDim d rootShape) → K :=
  fun z => if ((eG d).symm z).2.2 = a then
    η (finProdFinEquiv (((eG d).symm z).1, ((eG d).symm z).2.1)) else 0

/-- The insertion `κ_0(e_a ⊗ -)` as a linear map. -/
noncomputable def insL0 (a : Fin (d 0)) : (Fin (d 1 * d 2) → K) →ₗ[K] (Fin (shapeDim d rootShape) → K) where
  toFun := ins0 d a
  map_add' u v := by funext z; simp only [ins0, Pi.add_apply]; split_ifs <;> simp
  map_smul' c u := by funext z; simp only [ins0, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- The insertion `κ_1(e_a ⊗ -)` as a linear map. -/
noncomputable def insL1 (a : Fin (d 1)) : (Fin (d 0 * d 2) → K) →ₗ[K] (Fin (shapeDim d rootShape) → K) where
  toFun := ins1 d a
  map_add' u v := by funext z; simp only [ins1, Pi.add_apply]; split_ifs <;> simp
  map_smul' c u := by funext z; simp only [ins1, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- The insertion `κ_2(e_a ⊗ -)` as a linear map. -/
noncomputable def insL2 (a : Fin (d 2)) : (Fin (d 0 * d 1) → K) →ₗ[K] (Fin (shapeDim d rootShape) → K) where
  toFun := ins2 d a
  map_add' u v := by funext z; simp only [ins2, Pi.add_apply]; split_ifs <;> simp
  map_smul' c u := by funext z; simp only [ins2, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem kron_mulVec_apply {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (η : Fin (a * b) → K) (x : Fin a) (y : Fin b) :
    (GroupIso.kron A B *ᵥ η) (finProdFinEquiv (x, y)) =
      ∑ u : Fin a, ∑ v : Fin b, A x u * B y v * η (finProdFinEquiv (u, v)) := by
  simp only [mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [GroupIso.ThreeTensor.TTI.kron_apply]

variable (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

/-- **The insertion `κ_0` intertwines the actions.** -/
theorem mulVec_ins0 (a : Fin (d 0)) (η : Fin (d 1 * d 2) → K) :
    shapeMat p d M rootShape *ᵥ ins0 d a η =
      ∑ a' : Fin (d 0), M 0 a' a • ins0 d a' (GroupIso.kron (M 1) (M 2) *ᵥ η) := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  rw [mulVec_root, Finset.sum_apply]
  simp only [ins0, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, kron_mulVec_apply, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **The insertion `κ_1` intertwines the actions.** -/
theorem mulVec_ins1 (a : Fin (d 1)) (η : Fin (d 0 * d 2) → K) :
    shapeMat p d M rootShape *ᵥ ins1 d a η =
      ∑ a' : Fin (d 1), M 1 a' a • ins1 d a' (GroupIso.kron (M 0) (M 2) *ᵥ η) := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  rw [mulVec_root, Finset.sum_apply]
  simp only [ins1, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, kron_mulVec_apply, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **The insertion `κ_2` intertwines the actions.** -/
theorem mulVec_ins2 (a : Fin (d 2)) (η : Fin (d 0 * d 1) → K) :
    shapeMat p d M rootShape *ᵥ ins2 d a η =
      ∑ a' : Fin (d 2), M 2 a' a • ins2 d a' (GroupIso.kron (M 0) (M 1) *ᵥ η) := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  rw [mulVec_root, Finset.sum_apply]
  simp only [ins2, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, kron_mulVec_apply, Fintype.sum_prod_type,
    Finset.sum_ite_eq']
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

end Ins

/-! ### The listed insertions -/

section Decode

theorem tri_arith {d1 d2 t0 t1 t2 : ℕ} (h1 : t1 < d1) (h2 : t2 < d2) :
    (t2 + d2 * t1 + d1 * d2 * t0) / (d1 * d2) = t0 ∧
      (t2 + d2 * t1 + d1 * d2 * t0) % (d1 * d2) = t2 + d2 * t1 ∧
      (t2 + d2 * t1 + d1 * d2 * t0) / d2 = t1 + d1 * t0 ∧
      (t2 + d2 * t1 + d1 * d2 * t0) % d2 = t2 := by
  have hd2 : 0 < d2 := by omega
  have hlt : t2 + d2 * t1 < d1 * d2 := by
    calc t2 + d2 * t1 < d2 + d2 * t1 := by omega
      _ = d2 * (t1 + 1) := by ring
      _ ≤ d2 * d1 := Nat.mul_le_mul_left _ h1
      _ = d1 * d2 := by ring
  have hpos : 0 < d1 * d2 := by omega
  have e1 : t2 + d2 * t1 + d1 * d2 * t0 = t2 + d2 * (t1 + d1 * t0) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [e1, Nat.add_mul_div_left _ _ hd2, Nat.div_eq_of_lt h2, zero_add]
  · rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

variable {p : ℕ} (d : ℕ → ℕ)

theorem eG_lt (t : Tri d) : (eG d t : ℕ) < d 0 * d 1 * d 2 := by
  exact lt_of_lt_of_eq (eG d t).2 (GroupIso.W4Deep.shapeDim_root d)

theorem decFp_vel {n : ℕ} (η : FVec) (k : ℕ) (hk : k < n) :
    decFp p [vel η k] = decVec (decFp p) n η ⟨k, hk⟩ := rfl

/-- The listed insertion `κ_0(e_a ⊗ η)` decodes to `ins0`. -/
theorem decVec_insG0 (η : FVec) {a : ℕ} (ha : a < d 0) :
    decVec (decFp p) (shapeDim d rootShape) (insG 0 (d 0 * d 1 * d 2) (d 1) (d 2) a η) =
      ins0 d ⟨a, ha⟩ (decVec (decFp p) (d 1 * d 2) η) := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  obtain ⟨e1, e2, -, -⟩ := tri_arith (t0 := t.1) t.2.1.2 t.2.2.2
  simp only [decVec, insG, ins0, Equiv.symm_apply_apply]
  rw [getD_map_range _ _ (eG_lt d t), eG_val, e1, e2]
  by_cases h : (t.1 : ℕ) = a
  · have h' : t.1 = ⟨a, ha⟩ := Fin.ext h
    rw [ite_eq_left (by simpa using h), ite_eq_left h']
    have hk : t.2.2.val + d 2 * t.2.1.val < d 1 * d 2 := by
      have := (finProdFinEquiv (t.2.1, t.2.2)).2
      rwa [finProdFinEquiv_apply_val] at this
    exact decFp_vel η _ hk |>.trans (congrArg _ (Fin.ext (by rw [finProdFinEquiv_apply_val])))
  · have h' : t.1 ≠ ⟨a, ha⟩ := fun e => h (congrArg Fin.val e)
    rw [ite_eq_right (by simpa using h), ite_eq_right h']
    exact Nat.cast_zero

/-- The listed insertion `κ_1(e_a ⊗ η)` decodes to `ins1`. -/
theorem decVec_insG1 (η : FVec) {a : ℕ} (ha : a < d 1) :
    decVec (decFp p) (shapeDim d rootShape) (insG 1 (d 0 * d 1 * d 2) (d 1) (d 2) a η) =
      ins1 d ⟨a, ha⟩ (decVec (decFp p) (d 0 * d 2) η) := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  obtain ⟨e1, -, e3, e4⟩ := tri_arith (t0 := t.1) t.2.1.2 t.2.2.2
  have e5 : (t.2.1.val + d 1 * t.1.val) % d 1 = t.2.1.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2.1.2]
  simp only [decVec, insG, ins1, Equiv.symm_apply_apply]
  rw [getD_map_range _ _ (eG_lt d t), eG_val, e1, e3, e4, e5]
  by_cases h : (t.2.1 : ℕ) = a
  · have h' : t.2.1 = ⟨a, ha⟩ := Fin.ext h
    rw [ite_eq_left (by simpa using h), ite_eq_left h']
    have hk : t.2.2.val + d 2 * t.1.val < d 0 * d 2 := by
      have := (finProdFinEquiv (t.1, t.2.2)).2
      rwa [finProdFinEquiv_apply_val] at this
    refine (congrArg (fun k => decFp p [vel η k]) (by ring : t.1.val * d 2 + t.2.2.val =
      t.2.2.val + d 2 * t.1.val)).trans ((decFp_vel η _ hk).trans (congrArg _ (Fin.ext ?_)))
    rw [finProdFinEquiv_apply_val]
  · have h' : t.2.1 ≠ ⟨a, ha⟩ := fun e => h (congrArg Fin.val e)
    rw [ite_eq_right (by simpa using h), ite_eq_right h']
    exact Nat.cast_zero

/-- The listed insertion `κ_2(e_a ⊗ η)` decodes to `ins2`. -/
theorem decVec_insG2 (η : FVec) {a : ℕ} (ha : a < d 2) :
    decVec (decFp p) (shapeDim d rootShape) (insG 2 (d 0 * d 1 * d 2) (d 1) (d 2) a η) =
      ins2 d ⟨a, ha⟩ (decVec (decFp p) (d 0 * d 1) η) := by
  funext z
  obtain ⟨t, rfl⟩ := (eG d).surjective z
  obtain ⟨-, -, e3, e4⟩ := tri_arith (t0 := t.1) t.2.1.2 t.2.2.2
  simp only [decVec, insG, ins2, Equiv.symm_apply_apply]
  rw [getD_map_range _ _ (eG_lt d t), eG_val, e3, e4]
  by_cases h : (t.2.2 : ℕ) = a
  · have h' : t.2.2 = ⟨a, ha⟩ := Fin.ext h
    rw [ite_eq_left (by simpa using h), ite_eq_left h']
    have hk : t.2.1.val + d 1 * t.1.val < d 0 * d 1 := by
      have := (finProdFinEquiv (t.1, t.2.1)).2
      rwa [finProdFinEquiv_apply_val] at this
    exact decFp_vel η _ hk |>.trans (congrArg _ (Fin.ext (by rw [finProdFinEquiv_apply_val])))
  · have h' : t.2.2 ≠ ⟨a, ha⟩ := fun e => h (congrArg Fin.val e)
    rw [ite_eq_right (by simpa using h), ite_eq_right h']
    exact Nat.cast_zero

/-- The image of a listed insertion `κ_0(e_a ⊗ η)` lies in the span of the insertions of the
listed vectors `Bs`, if `(M_1 ⊗ M_2) η` lies in the span of `Bs`. -/
theorem gen_mem0 (q : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) {a : ℕ}
    (ha : a < d 0) (η : FVec) (Bs : List FVec)
    (hK : GroupIso.kron (M 1) (M 2) *ᵥ decVec (decFp p) (d 1 * d 2) η ∈
      spanVecs (decFp p) (d 1 * d 2) Bs) :
    shapeMat q d M rootShape *ᵥ
        decVec (decFp p) (shapeDim d rootShape) (insG 0 (d 0 * d 1 * d 2) (d 1) (d 2) a η) ∈
      spanVecs (decFp p) (shapeDim d rootShape)
        (Bs.flatMap fun η' => (List.range (d 0)).map fun a' =>
          insG 0 (d 0 * d 1 * d 2) (d 1) (d 2) a' η') := by
  rw [decVec_insG0 d η ha, mulVec_ins0]
  refine Submodule.sum_mem _ fun a' _ => Submodule.smul_mem _ _ ?_
  have hmap : (spanVecs (decFp p) (d 1 * d 2) Bs).map (insL0 d a') ≤
      spanVecs (decFp p) (shapeDim d rootShape)
        (Bs.flatMap fun η' => (List.range (d 0)).map fun a' =>
          insG 0 (d 0 * d 1 * d 2) (d 1) (d 2) a' η') := by
    rw [spanVecs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨η', hη', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨_, List.mem_flatMap.2 ⟨η', hη',
      List.mem_map.2 ⟨a'.1, List.mem_range.2 a'.2, rfl⟩⟩, ?_⟩
    exact decVec_insG0 d η' a'.2
  exact hmap ⟨_, hK, rfl⟩

/-- The image of a listed insertion `κ_1(e_a ⊗ η)` lies in the span of the insertions of the
listed vectors `Bs`, if `(M_0 ⊗ M_2) η` lies in the span of `Bs`. -/
theorem gen_mem1 (q : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) {a : ℕ}
    (ha : a < d 1) (η : FVec) (Bs : List FVec)
    (hK : GroupIso.kron (M 0) (M 2) *ᵥ decVec (decFp p) (d 0 * d 2) η ∈
      spanVecs (decFp p) (d 0 * d 2) Bs) :
    shapeMat q d M rootShape *ᵥ
        decVec (decFp p) (shapeDim d rootShape) (insG 1 (d 0 * d 1 * d 2) (d 1) (d 2) a η) ∈
      spanVecs (decFp p) (shapeDim d rootShape)
        (Bs.flatMap fun η' => (List.range (d 1)).map fun a' =>
          insG 1 (d 0 * d 1 * d 2) (d 1) (d 2) a' η') := by
  rw [decVec_insG1 d η ha, mulVec_ins1]
  refine Submodule.sum_mem _ fun a' _ => Submodule.smul_mem _ _ ?_
  have hmap : (spanVecs (decFp p) (d 0 * d 2) Bs).map (insL1 d a') ≤
      spanVecs (decFp p) (shapeDim d rootShape)
        (Bs.flatMap fun η' => (List.range (d 1)).map fun a' =>
          insG 1 (d 0 * d 1 * d 2) (d 1) (d 2) a' η') := by
    rw [spanVecs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨η', hη', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨_, List.mem_flatMap.2 ⟨η', hη',
      List.mem_map.2 ⟨a'.1, List.mem_range.2 a'.2, rfl⟩⟩, ?_⟩
    exact decVec_insG1 d η' a'.2
  exact hmap ⟨_, hK, rfl⟩

/-- The image of a listed insertion `κ_2(e_a ⊗ η)` lies in the span of the insertions of the
listed vectors `Bs`, if `(M_0 ⊗ M_1) η` lies in the span of `Bs`. -/
theorem gen_mem2 (q : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) {a : ℕ}
    (ha : a < d 2) (η : FVec) (Bs : List FVec)
    (hK : GroupIso.kron (M 0) (M 1) *ᵥ decVec (decFp p) (d 0 * d 1) η ∈
      spanVecs (decFp p) (d 0 * d 1) Bs) :
    shapeMat q d M rootShape *ᵥ
        decVec (decFp p) (shapeDim d rootShape) (insG 2 (d 0 * d 1 * d 2) (d 1) (d 2) a η) ∈
      spanVecs (decFp p) (shapeDim d rootShape)
        (Bs.flatMap fun η' => (List.range (d 2)).map fun a' =>
          insG 2 (d 0 * d 1 * d 2) (d 1) (d 2) a' η') := by
  rw [decVec_insG2 d η ha, mulVec_ins2]
  refine Submodule.sum_mem _ fun a' _ => Submodule.smul_mem _ _ ?_
  have hmap : (spanVecs (decFp p) (d 0 * d 1) Bs).map (insL2 d a') ≤
      spanVecs (decFp p) (shapeDim d rootShape)
        (Bs.flatMap fun η' => (List.range (d 2)).map fun a' =>
          insG 2 (d 0 * d 1 * d 2) (d 1) (d 2) a' η') := by
    rw [spanVecs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨η', hη', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨_, List.mem_flatMap.2 ⟨η', hη',
      List.mem_map.2 ⟨a'.1, List.mem_range.2 a'.2, rfl⟩⟩, ?_⟩
    exact decVec_insG2 d η' a'.2
  exact hmap ⟨_, hK, rfl⟩

end Decode

/-! ### The pairing submodule is `H`-invariant -/

section Inv

variable {p : ℕ}

theorem L_insV_mem0 {I : QTMTInst} (hs : I.shape = rootShape)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) (h : I.H) {a : ℕ}
    (ha : a < I.d 0) (η : FVec) (Bs : List FVec)
    (hK : GroupIso.kron (ρ 1 h) (ρ 2 h) *ᵥ decVec (decFp p) (I.d 1 * I.d 2) η ∈
      spanVecs (decFp p) (I.d 1 * I.d 2) Bs) :
    I.L ρ h *ᵥ decVec (decFp p) I.D (insV I 0 a η) ∈
      spanVecs (decFp p) I.D (Bs.flatMap fun η' => (List.range (I.d 0)).map fun a' =>
        insV I 0 a' η') := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  exact gen_mem0 _ _ (fun i => ρ i h) ha η Bs hK

theorem L_insV_mem1 {I : QTMTInst} (hs : I.shape = rootShape)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) (h : I.H) {a : ℕ}
    (ha : a < I.d 1) (η : FVec) (Bs : List FVec)
    (hK : GroupIso.kron (ρ 0 h) (ρ 2 h) *ᵥ decVec (decFp p) (I.d 0 * I.d 2) η ∈
      spanVecs (decFp p) (I.d 0 * I.d 2) Bs) :
    I.L ρ h *ᵥ decVec (decFp p) I.D (insV I 1 a η) ∈
      spanVecs (decFp p) I.D (Bs.flatMap fun η' => (List.range (I.d 1)).map fun a' =>
        insV I 1 a' η') := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  exact gen_mem1 _ _ (fun i => ρ i h) ha η Bs hK

theorem L_insV_mem2 {I : QTMTInst} (hs : I.shape = rootShape)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) (h : I.H) {a : ℕ}
    (ha : a < I.d 2) (η : FVec) (Bs : List FVec)
    (hK : GroupIso.kron (ρ 0 h) (ρ 1 h) *ᵥ decVec (decFp p) (I.d 0 * I.d 1) η ∈
      spanVecs (decFp p) (I.d 0 * I.d 1) Bs) :
    I.L ρ h *ᵥ decVec (decFp p) I.D (insV I 2 a η) ∈
      spanVecs (decFp p) I.D (Bs.flatMap fun η' => (List.range (I.d 2)).map fun a' =>
        insV I 2 a' η') := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  exact gen_mem2 _ _ (fun i => ρ i h) ha η Bs hK

/-- The span `J(Z)` of the listed vectors `W9Deep.jBasis C` of the pairing submodule. -/
noncomputable def jSpan (C : ℕ) (f : CallSt) : Submodule (ZMod (pOf f)) (Fin f.1.D → ZMod (pOf f)) :=
  spanVecs (decFp (pOf f)) f.1.D (jBasis C f.1)

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k)
include hf hC hρ hirr

/-- **The pairing submodule is `H`-invariant** (`tensor:pairing-map-its-parameters`): on a call with irreducible
arguments, for `C ≥ W9Deep.lcC1`, the span `J(Z)` of `W9Deep.jBasis C` is preserved by `ρ_h` for
every `h ∈ H`. -/
theorem jSpan_inv (h : f.1.H) : (jSpan C f).map (Matrix.toLin' (f.1.L ρ h)) ≤ jSpan C f := by
  rw [Submodule.map_le_iff_le_comap, jSpan, spanVecs, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply]
  have hsub : ∀ i < 3, spanVecs (decFp f.1.field.p) f.1.D (jPart C f.1 i) ≤
      spanVecs (decFp f.1.field.p) f.1.D (jBasis C f.1) := fun i hi => by
    refine Submodule.span_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, ?_, rfl⟩
    simp only [jBasis, List.mem_append]
    interval_cases i
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv
  simp only [jBasis, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · obtain ⟨η, hη, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    refine hsub 0 (by norm_num) (L_insV_mem0 hf.shape ρ h (List.mem_range.1 ha) η (bSp C f.1 1 2) ?_)
    exact bSp_inv hf hC hρ hirr (j := 1) (l := 2) (by norm_num) (by norm_num) h
      (Submodule.subset_span ⟨η, hη, rfl⟩)
  · obtain ⟨η, hη, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    refine hsub 1 (by norm_num) (L_insV_mem1 hf.shape ρ h (List.mem_range.1 ha) η (bSp C f.1 0 2) ?_)
    exact bSp_inv hf hC hρ hirr (j := 0) (l := 2) (by norm_num) (by norm_num) h
      (Submodule.subset_span ⟨η, hη, rfl⟩)
  · obtain ⟨η, hη, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    refine hsub 2 (by norm_num) (L_insV_mem2 hf.shape ρ h (List.mem_range.1 ha) η (bSp C f.1 0 1) ?_)
    exact bSp_inv hf hC hρ hirr (j := 0) (l := 1) (by norm_num) (by norm_num) h
      (Submodule.subset_span ⟨η, hη, rfl⟩)

end Inv

/-! ### The translations for all of `H` -/

section AllH

/-- **The cocycle identity extends membership from the generators** (`tensor:change-origin-h`): for
a subspace `J` preserved by every `ρ_h`, and a translation cocycle `ĉ` of an instance with `P = 0`
whose listed generator values lie in `J`, every value `ĉ_h` (`h ∈ H`) lies in `J`. -/
theorem cocycle_mem_of_gens {I : QTMTInst} {p : ℕ} [Fact p.Prime] (hp : I.field.p = p)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (J : Submodule (ZMod p) (Fin I.D → ZMod p))
    (hJ : ∀ h, J.map (Matrix.toLin' (I.L ρ h)) ≤ J) {ch : I.H → Fin I.D → ZMod p}
    (hch : I.CocycleOK (decFp p) ρ ch) (hP : I.Psp (decFp p) = ⊥)
    (hgen : ∀ j < I.gens.length, decVec (decFp p) I.D (I.c.getD j []) ∈ J) (h : I.H) :
    ch h ∈ J := by
  have hmul : ∀ g h, ch (g * h) = ch g + I.L ρ g *ᵥ ch h := by
    intro g h
    have := hch.2.1 g h
    rwa [hP, Submodule.mem_bot, sub_eq_zero] at this
  have h1 : ch 1 = 0 := by
    have := hmul 1 1
    rw [mul_one, L_one I ρ hp, one_mulVec] at this
    simpa using this
  have hinv : ∀ g, ch g⁻¹ = -(I.L ρ g⁻¹ *ᵥ ch g) := by
    intro g
    have := hmul g⁻¹ g
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hJv : ∀ g v, v ∈ J → I.L ρ g *ᵥ v ∈ J := fun g v hv => by
    have := hJ g ⟨v, hv, rfl⟩
    rwa [Matrix.toLin'_apply] at this
  let T : Subgroup I.H :=
    { carrier := {g | ch g ∈ J}
      mul_mem' := fun {a b} ha hb => by
        show ch (a * b) ∈ J
        rw [hmul]; exact J.add_mem ha (hJv a _ hb)
      one_mem' := by show ch 1 ∈ J; rw [h1]; exact J.zero_mem
      inv_mem' := fun {a} ha => by
        show ch a⁻¹ ∈ J
        rw [hinv]; exact J.neg_mem (hJv _ _ ha) }
  obtain ⟨x, hx⟩ := h
  show (⟨x, hx⟩ : I.H) ∈ T
  induction hx using Subgroup.closure_induction with
  | mem x hx' =>
    obtain ⟨l, hl, hxl⟩ := hx'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have := hch.2.2 j hj x hxl
    rw [hP, Submodule.mem_bot, sub_eq_zero] at this
    show ch _ ∈ J
    rw [this]
    exact hgen j hj
  | one => exact T.one_mem
  | mul x y _ _ ihx ihy => exact T.mul_mem ihx ihy
  | inv x _ ih => exact T.inv_mem ih

/-- Listed vectors all of whose entries vanish modulo `p` decode to zero. -/
theorem decVec_eq_zero_of_allZero {p : ℕ} {cs : List FVec} (hc : allZero cs p = true) (n j : ℕ) :
    decVec (decFp p) n (cs.getD j []) = 0 := by
  funext z
  simp only [decVec, Pi.zero_apply, decFp]
  by_cases hj : j < cs.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hv := List.all_eq_true.1 hc _ (List.getElem_mem hj)
    by_cases hz : (z : ℕ) < cs[j].length
    · rw [List.getD_eq_getElem _ _ hz]
      have he := List.all_eq_true.1 hv _ (List.getElem_mem hz)
      simp only [beq_iff_eq] at he
      rw [← ZMod.natCast_mod, he, Nat.cast_zero]
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hz)]; simp
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
include hf hC

omit hC in
/-- **The listed translations of the translated comparison lie in `J(Z)`** when every listed
translation of the call is zero (then `b = 0`) or the system of Step G6 is solvable
(`W9Deep.tCall_c_mem_span`). -/
theorem tCall_gen_mem [Fact f.1.field.p.Prime]
    (hsolv : zeroC f.1 = true ∨ (FpLA.solve f.1.field.p (f.1.gens.length * f.1.x.length)
      (f.1.x.length + f.1.gens.length * (jBasis C f.1).length) (sysMat C f.1)
      (sysRhs f.1)).isSome)
    {j : ℕ} (hj : j < f.1.gens.length) :
    decVec (decFp f.1.field.p) f.1.D ((tCall C f).1.c.getD j []) ∈ jSpan C f := by
  have hv := hf.ok.1.2.2
  by_cases hz : zeroC f.1 = true
  · -- `b = 0`, and the translations of the translated comparison are those of the call
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    have hct := cocycleOK_tInst hv rfl hρ hch hf.P_nil (bVec C f.1)
    obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hj)
    have e1 := hct.2.2 j hj σ hσ
    rw [Psp_tInst hf.P_nil, Submodule.mem_bot] at e1
    replace e1 := sub_eq_zero.1 e1
    have e2 := hch.2.2 j hj σ hσ
    rw [GroupIso.W4Deep.Psp_eq_bot hf.P_nil, Submodule.mem_bot] at e2
    replace e2 := sub_eq_zero.1 e2
    have hb : decVec (decFp f.1.field.p) f.1.D (bVec C f.1) = 0 := by
      rw [bVec, ite_eq_left hz]
      funext k
      simp only [decVec, zeroZ, Pi.zero_apply]
      by_cases hk : (k : ℕ) < f.1.x.length
      · rw [getD_map_range _ _ hk, decFp_singleton, Nat.cast_zero]
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hk)]; simp [decFp]
    have e1' : decVec (decFp f.1.field.p) f.1.D ((tInst f.1 (bVec C f.1)).c.getD j []) = _ :=
      e1.symm
    show decVec (decFp f.1.field.p) f.1.D ((tInst f.1 (bVec C f.1)).c.getD j []) ∈ jSpan C f
    rw [e1']
    simp only
    rw [hb, mulVec_zero, add_zero, sub_zero]
    erw [e2, decVec_eq_zero_of_allZero hz]
    exact Submodule.zero_mem _
  · have hz' : zeroC f.1 = false := by simpa using hz
    have hs := hsolv.resolve_left hz
    exact tCall_c_mem_span hv rfl hf.P_nil (bk := f.2) hz' hs hj

/-- **After Step G6, every translation lies in `J(Z)`** (`tensor:change-origin-h`, and the input of
Step G7, `tensor:G7`): on a call with irreducible arguments, for `C ≥ W9Deep.lcC1`, if
every listed translation is zero or the system of Step G6 is solvable, then for every
translation cocycle `ĉ` of the translated comparison `W9Deep.tCall C f`, `ĉ_h ∈ J(Z)` for every
`h ∈ H`. -/
theorem tCall_cocycle_mem (hirr : ∀ k < 3, IrredArg f k)
    (hsolv : zeroC f.1 = true ∨ (FpLA.solve f.1.field.p (f.1.gens.length * f.1.x.length)
      (f.1.x.length + f.1.gens.length * (jBasis C f.1).length) (sysMat C f.1)
      (sysRhs f.1)).isSome)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) {ch : f.1.H → Fin f.1.D → ZMod (pOf f)}
    (hch : (tCall C f).1.CocycleOK (decFp (pOf f)) ρ ch) (h : f.1.H) : ch h ∈ jSpan C f := by
  have : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  exact cocycle_mem_of_gens (I := (tCall C f).1) (p := f.1.field.p) rfl (jSpan C f)
    (fun g => jSpan_inv hf hC hρ hirr g) hch (Psp_tInst hf.P_nil _)
    (fun j hj => tCall_gen_mem hf hsolv hj) h

end AllH

/-! ### The input of Step G7 -/

/-- **The system of Step G6 is solvable** (`tensor:G6`, `tensor:affine-normalization`): every listed translation is zero (then `b = 0`), or the linear system
`(ρ_s - 1) b - c_s ∈ J(Z)` on the listed generators (`W9Deep.sysMat`, `W9Deep.sysRhs`) has a
solution. -/
def G6Solvable (C : ℕ) (f : CallSt) : Prop :=
  zeroC f.1 = true ∨ (FpLA.solve f.1.field.p (f.1.gens.length * f.1.x.length)
    (f.1.x.length + f.1.gens.length * (jBasis C f.1).length) (sysMat C f.1) (sysRhs f.1)).isSome

/-- **The input of Step G7** (`tensor:G7`: "The input is the comparison produced by Step G6,
with its argument modules, pairing map `𝒥`, reference dimensions `a_i`, and `c_h ∈ J(Z)`
(`h ∈ H`)"), for the call `f` and the threshold constant `C`: the span `J(Z)` of
`W9Deep.jBasis C` is preserved by `ρ_h` for every `h ∈ H`, and every translation `c_h`
(`h ∈ H`) of the translated comparison `W9Deep.tCall C f` lies in `J(Z)`. -/
def G7Input (C : ℕ) (f : CallSt) : Prop :=
  (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ h, (jSpan C f).map (Matrix.toLin' (f.1.L ρ h)) ≤ jSpan C f) ∧
    ∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ ch, (tCall C f).1.CocycleOK (decFp (pOf f)) ρ ch →
      ∀ h, ch h ∈ jSpan C f

/-- **The input of Step G7 holds after the construction of Step G6** on a call with irreducible
arguments, for `C ≥ W9Deep.lcC1`, when every listed translation is zero or the system of Step G6
is solvable (`tensor:pairing-map-its-parameters`, `tensor:change-origin-h`). -/
theorem g7Input_of {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
    (hirr : ∀ k < 3, IrredArg f k) (hsolv : G6Solvable C f) : G7Input C f := by
  have : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  exact ⟨fun ρ hρ h => jSpan_inv hf hC hρ hirr h,
    fun ρ hρ ch hch h => tCall_cocycle_mem hf hC hirr hsolv hρ hch h⟩

end GroupIso.W10Deep
