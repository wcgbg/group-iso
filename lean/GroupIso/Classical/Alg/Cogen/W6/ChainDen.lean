import GroupIso.Classical.Alg.Cogen.W5.UnivEmbM
import GroupIso.Classical.Alg.Cogen.W6.ChainLin

/-!
# The chain injectives in the universal model: the denominator of the chain components

Helpers for `W5Cogen.univEmb_chain` (`family:representation-reduction`, with the chain injectives of
`family:chain-injectives`), namespace `GroupIso.W6Cogen`.

The denominator `univPI` of the universal model `I` (`W5Cogen.univOut`) is spanned by `θ_m^s` in
the chain component `m < t`, by `θ_i^s - (θ_i^s)_{00} I` in the chain components `t + i` and by
`I_{d_{i+1}} - I_{d_0}` in the components `t + i + 1`, `t`. Hence (with every `d_i > 0`):

* `univPI_le_chainGood`: every chain block of a denominator vector lies in the span `thSpan` of
  the powers of `θ`, and `Σ_i (X_{t+i})_{00} = 0` (`tr00`);
* `den1_mem`: a matrix of `thSpan m` placed in the chain component `m < t` lies in `univPI`;
* `den_trace_mem`: matrices `X_k ∈ thSpan` placed in distinct components `t + ι k` with
  `Σ_k (X_k)_{00} = 0` sum to a vector of `univPI`;
* `placedX_equiv`, `act_eq`: the listed generator matrices of `I` act on a placed matrix by
  conjugation in its component.
-/

namespace GroupIso.W6Cogen

open Matrix GroupIso.Classical GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.MatrixGroup.Alg GroupIso.W4Cogen GroupIso.MatrixGroup

/-- The `(0,0)` entry of a square matrix (`0` for the empty matrix). -/
def e00 {R : Type*} [Zero R] {d : ℕ} (X : Matrix (Fin d) (Fin d) R) : R :=
  if h : 0 < d then X ⟨0, h⟩ ⟨0, h⟩ else 0

theorem e00_of_pos {R : Type*} [Zero R] {d : ℕ} (hd : 0 < d) (X : Matrix (Fin d) (Fin d) R) :
    e00 X = X ⟨0, hd⟩ ⟨0, hd⟩ := dite_eq_left hd

/-- `e00` as an additive map. -/
def e00Hom {R : Type*} [AddCommGroup R] (d : ℕ) : Matrix (Fin d) (Fin d) R →+ R where
  toFun := e00
  map_zero' := by unfold e00; split <;> rfl
  map_add' X Y := by unfold e00; split <;> simp

variable (I : ReprRedInst) [Fact I.p.Prime]

/-! ### Chain blocks -/

/-- `unvecM` as an additive map. -/
def unvecHom (d n : ℕ) : (Fin n → ZMod I.p) →+ Matrix (Fin d) (Fin d) (ZMod I.p) where
  toFun := unvecM I d
  map_zero' := by ext a b; simp [unvecM, vget_zero]
  map_add' u v := by ext a b; simp [unvecM, vget_add]

/-- The block of the chain component `m`, as a `d_i × d_i` matrix (`i = m mod t`). -/
noncomputable def chBlk {m : ℕ} (hm : m < 2 * I.t) :
    (Fin (shapeDim I.d (extZ I)) → ZMod I.p) →+
      Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t))) (ZMod I.p) :=
  (unvecHom I _ _).comp (blkHom (extZ I) (jm I hm) (extZ_idx I _))

theorem vecU_add {P : ℕ} (d n : ℕ) (X Y : Matrix (Fin d) (Fin d) (ZMod P)) :
    vecU d n (X + Y) = vecU d n X + vecU d n Y := by
  funext k; simp only [vecU, Pi.add_apply]; split_ifs <;> simp

theorem vecU_smul {P : ℕ} (d n : ℕ) (c : ZMod P) (X : Matrix (Fin d) (Fin d) (ZMod P)) :
    vecU d n (c • X) = c • vecU d n X := by
  funext k; simp only [vecU, Pi.smul_apply]; split_ifs <;> simp

/-- `placedX` as an additive map. -/
noncomputable def placedXHom {m : ℕ} (hm : m < 2 * I.t) (i : ℕ) :
    Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p) →+ (Fin (shapeDim I.d (extZ I)) → ZMod I.p) where
  toFun := placedX I hm i
  map_zero' := by
    simp only [placedX]
    rw [show vecU (I.d i) _ (0 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) = 0 by
      funext k; simp [vecU], placeV_zero]
  map_add' X Y := by simp only [placedX]; rw [vecU_add, placeV_add]

theorem placedX_smul {m : ℕ} (hm : m < 2 * I.t) (i : ℕ) (c : ZMod I.p)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    placedX I hm i (c • X) = c • placedX I hm i X := by
  simp only [placedX]; rw [vecU_smul, placeV_smul]

theorem chBlk_placedX_self {m : ℕ} (hm : m < 2 * I.t)
    (X : Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t))) (ZMod I.p)) :
    chBlk I hm (placedX I hm (m % I.t) X) = X := by
  change unvecM I _ (blkV (extZ I) (jm I hm) (extZ_idx I _)
    (placeV (extZ I) (jm I hm) (extZ_idx I _) _)) = X
  rw [blkV_placeV_self]
  exact unvecM_vecU I _ _ (compDim_jm I hm).ge X

theorem chBlk_placedX_ne {m m' : ℕ} (hm : m < 2 * I.t) (hm' : m' < 2 * I.t) (h : m ≠ m') (i : ℕ)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) : chBlk I hm (placedX I hm' i X) = 0 := by
  change unvecM I _ (blkV (extZ I) (jm I hm) (extZ_idx I _)
    (placeV (extZ I) (jm I hm') (extZ_idx I _) _)) = 0
  rw [blkV_placeV_ne _ _ _ (by simp only [jm]; omega)]
  exact map_zero (unvecHom I _ _)

theorem mem_of_chBlk {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i)
    {X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)}
    (h : chBlk I hm (placedX I hm i X) ∈ thSpan I (m % I.t)) : X ∈ thSpan I i := by
  subst hi; rwa [chBlk_placedX_self] at h

theorem chBlk_placedX_mem {m m' : ℕ} (hm : m < 2 * I.t) (hm' : m' < 2 * I.t) {i : ℕ}
    (hi : m % I.t = i) {X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)} (hX : X ∈ thSpan I i) :
    chBlk I hm' (placedX I hm i X) ∈ thSpan I (m' % I.t) := by
  by_cases h : m' = m
  · subst h hi; rw [chBlk_placedX_self]; exact hX
  · rw [chBlk_placedX_ne I hm' hm h]; exact zero_mem _

theorem e00_chBlk_placedX {m m' : ℕ} (hm : m < 2 * I.t) (hm' : m' < 2 * I.t) (h : m = m') {i : ℕ}
    (hi : m % I.t = i) (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    e00 (chBlk I hm' (placedX I hm i X)) = e00 X := by
  subst h hi; rw [chBlk_placedX_self]

/-- `Σ_i (X_{t+i})_{00}` over the chain components `t + i`. -/
noncomputable def tr00 : (Fin (shapeDim I.d (extZ I)) → ZMod I.p) →+ ZMod I.p :=
  ∑ i : Fin I.t, (e00Hom _).comp (chBlk I (m := I.t + i) (by have := i.2; omega))

theorem tr00_placedX {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    tr00 I (placedX I hm i X) = if I.t ≤ m then e00 X else 0 := by
  simp only [tr00, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
  split_ifs with ht
  · rw [Fintype.sum_eq_single ⟨m - I.t, by omega⟩]
    · exact e00_chBlk_placedX I hm _ (by simp only; omega) hi X
    · intro i' hi'
      rw [chBlk_placedX_ne I _ hm (fun h => hi' (Fin.ext (by simp only; omega)))]
      exact map_zero (e00Hom _)
  · refine Finset.sum_eq_zero fun i' _ => ?_
    rw [chBlk_placedX_ne I _ hm (by have := i'.2; omega)]
    exact map_zero (e00Hom _)

/-! ### Decoding the denominator vectors -/

section Decode

variable (hI : I.Valid)
include hI

theorem dec1 {m : ℕ} (hm : m < I.t) (s : ℕ) :
    decVec (decFp I.p) (shapeDim I.d (extZ I))
      (placeL (colOffL I.dims (extShape I.dims.length (shapeT I.shape))
        ((shapeT I.shape).length + m)) (vecPowL I.p (I.d m) (thetaL I.p I.dims I.gens I.budget m) s)) =
      placedX I (by omega : m < 2 * I.t) m (decMat (decFp I.p) (I.d m) (I.d m) (iθ I m) ^ s) := by
  have := univ_instP I hI
  have := univ_instIrr I hI
  have hm2 : m < 2 * I.t := by omega
  have hmod : m % I.t = m := Nat.mod_eq_of_lt hm
  have hlen : (vecPowL I.p (I.d m) (thetaL I.p I.dims I.gens I.budget m) s).length =
      I.d (m % I.t) * I.d (m % I.t) := by rw [hmod]; simp [vecPowL]
  rw [decVec_placed I hI hm2 _ hlen]
  simp only [placedX]
  congr 1
  exact decode_vecPowL I _ _ (by rw [compDim_jm, hmod]) _ s

theorem dec2 {i : ℕ} (hi : i < I.t) (s : ℕ) (hd : 0 < I.d i) :
    decVec (decFp I.p) (shapeDim I.d (extZ I))
      (placeL (colOffL I.dims (extShape I.dims.length (shapeT I.shape))
        ((shapeT I.shape).length + I.dims.length + i))
        (vecPowCL I.p (I.d i) (thetaL I.p I.dims I.gens I.budget i) s)) =
      placedX I (by omega : I.t + i < 2 * I.t) i
        (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s -
          (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s) ⟨0, hd⟩ ⟨0, hd⟩ •
            (1 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) := by
  have := univ_instP I hI
  have := univ_instIrr I hI
  have hm2 : I.t + i < 2 * I.t := by omega
  have hmod : (I.t + i) % I.t = i := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hlen : (vecPowCL I.p (I.d i) (thetaL I.p I.dims I.gens I.budget i) s).length =
      I.d ((I.t + i) % I.t) * I.d ((I.t + i) % I.t) := by rw [hmod]; simp [vecPowCL]
  have := decVec_placed I hI hm2 _ hlen
  rw [show (shapeT I.shape).length + (I.t + i) = (shapeT I.shape).length + I.dims.length + i by
    simp [ReprRedInst.t]; omega] at this
  rw [this]
  simp only [placedX]
  congr 1
  exact decode_vecPowCL I _ _ (by rw [compDim_jm, hmod]) _ s hd

theorem dec3 {i : ℕ} (hi : i + 1 < I.t) :
    decVec (decFp I.p) (shapeDim I.d (extZ I)) (den3L I.p I.dims (shapeT I.shape) i) =
      placedX I (by omega : I.t + (i + 1) < 2 * I.t) (i + 1)
          (((1 : ℕ) : ZMod I.p) • (1 : Matrix (Fin (I.d (i + 1))) (Fin (I.d (i + 1))) (ZMod I.p))) +
        placedX I (by omega : I.t + 0 < 2 * I.t) 0
          (((I.p - 1 : ℕ) : ZMod I.p) • (1 : Matrix (Fin (I.d 0)) (Fin (I.d 0)) (ZMod I.p))) := by
  have := univ_instP I hI
  have := univ_instIrr I hI
  have hm1 : I.t + (i + 1) < 2 * I.t := by omega
  have hm0 : I.t + 0 < 2 * I.t := by omega
  have hmod1 : (I.t + (i + 1)) % I.t = i + 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hmod0 : (I.t + 0) % I.t = 0 := by simp
  have hlen1 : (vecScalL (I.dims.getD (i + 1) 0) 1).length =
      I.d ((I.t + (i + 1)) % I.t) * I.d ((I.t + (i + 1)) % I.t) := by rw [hmod1]; simp [vecScalL]
  have hlen0 : (vecScalL (I.dims.getD 0 0) (I.p - 1)).length =
      I.d ((I.t + 0) % I.t) * I.d ((I.t + 0) % I.t) := by rw [hmod0]; simp [vecScalL]
  have h1 := decVec_placed I hI hm1 _ hlen1
  have h0 := decVec_placed I hI hm0 _ hlen0
  rw [show (shapeT I.shape).length + (I.t + (i + 1)) =
    (shapeT I.shape).length + I.dims.length + (i + 1) by simp [ReprRedInst.t]; omega] at h1
  rw [show (shapeT I.shape).length + (I.t + 0) =
    (shapeT I.shape).length + I.dims.length by simp [ReprRedInst.t]] at h0
  simp only [den3L]
  rw [dimIL_eq I hI, decVec_addVL, h1, h0]
  congr 1
  · simp only [placedX]
    congr 1
    exact decode_vecScalL I _ _ (by rw [compDim_jm, hmod1]) 1
  · simp only [placedX]
    congr 1
    exact decode_vecScalL I _ _ (by rw [compDim_jm, hmod0]) (I.p - 1)

omit hI in
theorem mem_univPI {v : FVec} (hv : v ∈ denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget) :
    decVec (decFp I.p) (shapeDim I.d (extZ I)) v ∈ univPI I :=
  Submodule.subset_span ⟨v, hv, rfl⟩

end Decode

/-! ### The chain conditions on the denominator -/

/-- The chain conditions: every chain block lies in the span of the powers of `θ`, and the trace
sum `tr00` vanishes. -/
def chainGood : AddSubgroup (Fin (shapeDim I.d (extZ I)) → ZMod I.p) where
  carrier := {x | (∀ m (hm : m < 2 * I.t), chBlk I hm x ∈ thSpan I (m % I.t)) ∧ tr00 I x = 0}
  zero_mem' := ⟨fun m hm => by rw [map_zero]; exact zero_mem _, map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun m hm => by rw [map_add]; exact add_mem (hx1 m hm) (hy1 m hm),
      by rw [map_add, hx2, hy2, add_zero]⟩
  neg_mem' := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨fun m hm => by rw [map_neg]; exact neg_mem (hx1 m hm), by rw [map_neg, hx2, neg_zero]⟩

theorem one_mem_thSpan {i : ℕ} (hd : 0 < I.d i) :
    (1 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) ∈ thSpan I i :=
  Submodule.subset_span ⟨⟨0, hd⟩, pow_zero _⟩

theorem pow_mem_thSpan {i s : ℕ} (hs : s < I.d i) :
    decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s ∈ thSpan I i :=
  Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem smul_one_mem_thSpan {i : ℕ} (hd : 0 < I.d i) (c : ZMod I.p) :
    c • (1 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) ∈ thSpan I i :=
  Submodule.smul_mem _ c (one_mem_thSpan I hd)

theorem placedX_blocks {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i)
    {X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)} (hX : X ∈ thSpan I i) :
    ∀ m' (hm' : m' < 2 * I.t), chBlk I hm' (placedX I hm i X) ∈ thSpan I (m' % I.t) :=
  fun _ hm' => chBlk_placedX_mem I hm hm' hi hX

/-- **The denominator satisfies the chain conditions** (with every `d_i > 0`). -/
theorem univPI_le_chainGood (hI : I.Valid) (hpos : ∀ i < I.t, 0 < I.d i) :
    univPI I ≤ chainGood I := by
  refine span_le_addSubgroup _ _ ?_
  rintro _ ⟨v, hv, rfl⟩
  simp only [denVecsL, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  rcases hv with (⟨m, hm, hv⟩ | ⟨i, hi, hv⟩) | ⟨i, hi, rfl⟩
  · simp only [den1L, powVecsL, List.mem_map, List.mem_range, Bool.false_eq_true, ite_false] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    have hm' : m < I.t := hm
    rw [dec1 I hI hm' s]
    have hmod : m % I.t = m := Nat.mod_eq_of_lt hm'
    refine ⟨placedX_blocks I _ hmod (pow_mem_thSpan I hs), ?_⟩
    rw [tr00_placedX I _ hmod, ite_eq_right (by omega)]
  · simp only [den2L, powVecsL, List.mem_map, List.mem_range, ite_true] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    have hi' : i < I.t := hi
    have hd : 0 < I.d i := hpos i hi'
    rw [dec2 I hI hi' s hd]
    have hmod : (I.t + i) % I.t = i := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi']
    refine ⟨placedX_blocks I _ hmod (sub_mem (pow_mem_thSpan I hs) (smul_one_mem_thSpan I hd _)),
      ?_⟩
    rw [tr00_placedX I _ hmod, ite_eq_left (by omega), e00_of_pos hd]
    simp
  · have hi' : i + 1 < I.t := by change i < I.dims.length - 1 at hi; change _ < I.dims.length; omega
    rw [dec3 I hI hi']
    have hmod1 : (I.t + (i + 1)) % I.t = i + 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi']
    have hmod0 : (I.t + 0) % I.t = 0 := by simp
    have hd1 := hpos (i + 1) hi'
    have hd0 := hpos 0 (by omega)
    refine ⟨fun m' hm' => by
      rw [map_add]
      exact add_mem (placedX_blocks I _ hmod1 (smul_one_mem_thSpan I hd1 _) m' hm')
        (placedX_blocks I _ hmod0 (smul_one_mem_thSpan I hd0 _) m' hm'), ?_⟩
    rw [map_add, tr00_placedX I _ hmod1, tr00_placedX I _ hmod0, ite_eq_left (by omega),
      ite_eq_left (by omega), e00_of_pos hd1, e00_of_pos hd0]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [← Nat.cast_add, Nat.add_sub_cancel' (Fact.out : I.p.Prime).one_le, ZMod.natCast_self]

/-! ### Membership in the denominator -/

theorem placedX_mem_univPI_span {m : ℕ} (hm : m < 2 * I.t) (i : ℕ)
    (Ψ : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p) →ₗ[ZMod I.p]
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hgen : ∀ s < I.d i, placedX I hm i (Ψ (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s)) ∈
      univPI I) {X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)} (hX : X ∈ thSpan I i) :
    placedX I hm i (Ψ X) ∈ univPI I := by
  induction hX using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨s, hs⟩, rfl⟩ := hy
    exact hgen s hs
  | zero =>
    rw [map_zero]
    show placedXHom I hm i 0 ∈ _
    rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    show placedXHom I hm i (_ + _) ∈ _
    rw [map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [map_smul, placedX_smul]
    exact Submodule.smul_mem (spanVecs (decFp I.p) (shapeDim I.d (extZ I))
      (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)) c hy

/-- **Powers of `θ_m` in the chain component `m < t` lie in the denominator.** -/
theorem den1_mem (hI : I.Valid) {m : ℕ} (hm : m < I.t) {X : Matrix (Fin (I.d m)) (Fin (I.d m)) (ZMod I.p)}
    (hX : X ∈ thSpan I m) : placedX I (by omega : m < 2 * I.t) m X ∈ univPI I := by
  have := placedX_mem_univPI_span I (by omega : m < 2 * I.t) m LinearMap.id (fun s hs => by
    rw [LinearMap.id_apply, ← dec1 I hI hm s]
    refine mem_univPI I ?_
    simp only [denVecsL, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    refine Or.inl (Or.inl ⟨m, hm, ?_⟩)
    simp only [den1L, powVecsL, List.mem_map, List.mem_range, Bool.false_eq_true, ite_false]
    exact ⟨s, hs, rfl⟩) hX
  simpa using this

/-- The map `X ↦ X - X_{00} I`. -/
noncomputable def subE00 (d : ℕ) :
    Matrix (Fin d) (Fin d) (ZMod I.p) →ₗ[ZMod I.p] Matrix (Fin d) (Fin d) (ZMod I.p) where
  toFun X := X - e00 X • (1 : Matrix (Fin d) (Fin d) (ZMod I.p))
  map_add' X Y := by
    rw [show e00 (X + Y) = e00 X + e00 Y from map_add (e00Hom d) X Y, add_smul]; abel
  map_smul' c X := by
    have : e00 (c • X) = c * e00 X := by unfold e00; split <;> simp
    rw [this, smul_sub, mul_smul]; rfl

theorem den2_mem (hI : I.Valid) {i : ℕ} (hi : i < I.t) (hd : 0 < I.d i)
    {X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)} (hX : X ∈ thSpan I i) :
    placedX I (by omega : I.t + i < 2 * I.t) i (subE00 I (I.d i) X) ∈ univPI I := by
  refine placedX_mem_univPI_span I _ i (subE00 I (I.d i)) (fun s hs => ?_) hX
  have e : subE00 I (I.d i) (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s) =
      decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s -
        (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s) ⟨0, hd⟩ ⟨0, hd⟩ • 1 := by
    simp only [subE00, LinearMap.coe_mk, AddHom.coe_mk, e00_of_pos hd]
  rw [e, ← dec2 I hI hi s hd]
  refine mem_univPI I ?_
  simp only [denVecsL, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
  simp only [den2L, powVecsL, List.mem_map, List.mem_range, ite_true]
  exact ⟨s, hs, rfl⟩

theorem den3_mem (hI : I.Valid) {i : ℕ} (hi : i < I.t) :
    placedX I (by omega : I.t + i < 2 * I.t) i 1 - placedX I (by omega : I.t + 0 < 2 * I.t) 0 1 ∈
      univPI I := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [sub_self]; exact zero_mem _
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h := mem_univPI I (v := den3L I.p I.dims (shapeT I.shape) i') (by
      simp only [denVecsL, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inr ⟨i', by change i' + 1 < I.dims.length at hi; omega,
        rfl⟩)
    rw [dec3 I hI hi] at h
    have e : ((I.p - 1 : ℕ) : ZMod I.p) = -1 := by
      rw [Nat.cast_sub (Fact.out : I.p.Prime).one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [Nat.cast_one, one_smul, e, placedX_smul, neg_one_smul, ← sub_eq_add_neg] at h
    exact h

/-- **Matrices of `thSpan` in distinct components `t + ι k` with vanishing trace sum lie in the
denominator** (the trace denominator of the chain injective `(⊕_i M_i)/P_*`). -/
theorem den_trace_mem (hI : I.Valid) (hpos : ∀ i < I.t, 0 < I.d i) {r : ℕ} (ι : Fin r → Fin I.t)
    (X : ∀ k, Matrix (Fin (I.d (ι k))) (Fin (I.d (ι k))) (ZMod I.p))
    (hX : ∀ k, X k ∈ thSpan I (ι k)) (hs : ∑ k, e00 (X k) = 0) :
    ∑ k, placedX I (by have := (ι k).2; omega : I.t + ι k < 2 * I.t) (ι k) (X k) ∈ univPI I := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Finset.univ_eq_empty, Finset.sum_empty]; exact zero_mem _
  have ht : 0 < I.t := Nat.lt_of_le_of_lt (Nat.zero_le _) (ι ⟨0, hr⟩).2
  have key : ∀ k, placedX I (by have := (ι k).2; omega : I.t + ι k < 2 * I.t) (ι k) (X k) =
      placedX I (by have := (ι k).2; omega : I.t + ι k < 2 * I.t) (ι k) (subE00 I _ (X k)) +
        e00 (X k) • (placedX I (by have := (ι k).2; omega : I.t + ι k < 2 * I.t) (ι k) 1 -
          placedX I (by omega : I.t + 0 < 2 * I.t) 0 1) +
        e00 (X k) • placedX I (by omega : I.t + 0 < 2 * I.t) 0 1 := by
    intro k
    have e : X k = subE00 I _ (X k) + e00 (X k) • 1 := by
      simp only [subE00, LinearMap.coe_mk, AddHom.coe_mk, sub_add_cancel]
    conv_lhs => rw [e]
    rw [smul_sub, add_assoc, sub_add_cancel, ← placedX_smul]
    exact map_add (placedXHom I _ _) _ _
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, hs, zero_smul, add_zero]
  refine add_mem (AddSubgroup.sum_mem _ fun k _ => den2_mem I hI (ι k).2 (hpos _ (ι k).2) (hX k))
    (AddSubgroup.sum_mem _ fun k _ => addSubgroup_smul_mem _ _ (den3_mem I hI (ι k).2))

/-! ### The action on placed matrices -/

/-- **The action on a placed matrix**: `g` acts on the chain component `m` (of the factor `i`) by
conjugation with its matrix on the `i`-th natural module. -/
theorem placedX_equiv {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) (g : I.grp) :
    rhoExt I g *ᵥ placedX I hm i X = placedX I hm i
      (((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * X *
        ((I.natGL i g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p))) := by
  subst hi
  refine ext_blkV (extZ I) fun j hj r => ?_
  have hj' : j < (univM I).s := by rw [univM_s]; exact hj
  have := univ_hρ I g (placedX I hm (m % I.t) X) ⟨j, hj'⟩
  change blkV (extZ I) j hj (rhoExt I g *ᵥ _) = univC I ⟨j, hj'⟩ g *ᵥ blkV (extZ I) j hj _ at this
  rw [this]
  by_cases hjj : j = (jm I hm : ℕ)
  · subst hjj
    simp only [placedX]
    rw [blkV_placeV_self, blkV_placeV_self]
    have hcd := compDim_jm I hm
    have e : univC I (jm I hm) g *ᵥ vecU (I.d (m % I.t)) _ X =
        vecU (I.d (m % I.t)) _ (((I.natGL (m % I.t) g : GL _ _) : Matrix _ _ (ZMod I.p)) * X *
          ((I.natGL (m % I.t) g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p))) := by
      rw [← vecU_unvecM I _ _ hcd (univC I (jm I hm) g *ᵥ _), univC_jm,
        unvecM_vecU I _ _ hcd.ge]
    exact congrFun e r
  · simp only [placedX]
    rw [blkV_placeV_ne _ _ _ hjj, blkV_placeV_ne _ _ _ hjj, Matrix.mulVec_zero]

/-- **The listed generator matrices of `I`** are the action of a preimage in the product. -/
theorem act_eq (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp} {j : ℕ}
    (hj : j < I.gens.length) {g : ClProd Fs} (hg : IsGen I Φ j g) :
    decMat (decFp I.p) (shapeDim I.d (extZ I)) (shapeDim I.d (extZ I))
      ((Alg.genMatsL I.p (shapeDim I.d (extZ I)) I.dims I.gens
        (extShape I.dims.length (shapeT I.shape))).getD j []) = rhoExt I (Φ g) := by
  rw [show I.dims.length = I.t from rfl, extShape_eq, genMatsL_ext I hI hj, rhoExt_gen I hg]

end GroupIso.W6Cogen
