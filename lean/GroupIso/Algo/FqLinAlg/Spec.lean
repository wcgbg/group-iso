import GroupIso.Algo.FqLinAlg.Defs
import GroupIso.Algo.FpLinAlg.Spec
import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Field.ZMod

/-!
# Linear algebra over `F_q`: correctness

Specifications of the algorithms of `Defs.lean` against Mathlib, for a valid presentation
`F : FieldPres` (`F.Valid`). Inputs are read through `F.dec`, `decVec` and `decMat`
(`Repr/LinAlg.lean`), so no well-formedness hypothesis is needed; outputs are well formed
(`WellFormedVec F.p F.deg`).

The proofs go through the power basis `1, θ, …, θ ^ (f - 1)` of `F.K` over `F_p`
(`FqLA.powBasis`): `red` computes coordinates in it (`FqLA.coord_dec`), and the expansion of a
vector over `F_q` is its image under the `F_p`-linear isomorphism `FqLA.flat` onto `F_p^{n f}`.
-/

namespace GroupIso

open Polynomial Module Matrix Finset
open scoped Pointwise

/-! ### The defining polynomial -/

theorem FieldPres.toPoly_coeff (F : FieldPres) (k : ℕ) :
    F.toPoly.coeff k = (F.poly.getD k 0 : ZMod F.p) := by
  unfold FieldPres.toPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl (g := fun i : Fin F.poly.length =>
      if k = (i : ℕ) then (F.poly.getD i 0 : ZMod F.p) else 0) fun i _ => by
    rw [List.getD_eq_getElem _ _ i.isLt]; rfl,
    Fin.sum_univ_eq_sum_range (fun i => if k = i then (F.poly.getD i 0 : ZMod F.p) else 0),
    Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.mp (Finset.mem_range.not.mp hk)), Nat.cast_zero]

namespace FieldPres.Valid

variable {F : FieldPres} (hF : F.Valid)
include hF

theorem length_poly : F.poly.length = F.deg + 1 := by
  have := hF.deg_pos; unfold FieldPres.deg at *; omega

theorem p_pos : 0 < F.p := hF.prime.pos

theorem getD_poly_deg : F.poly.getD F.deg 0 = 1 := by
  have hl := hF.length_poly
  have hm := hF.monic
  rw [List.getLast?_eq_getElem?] at hm
  rw [List.getD_eq_getElem?_getD, show F.poly.length - 1 = F.deg by omega] at *
  rw [hm]; rfl

theorem natDegree_toPoly : F.toPoly.natDegree = F.deg := by
  have := Fact.mk hF.prime
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [toPoly_coeff, List.getD_eq_default _ _ (by have := hF.length_poly; omega),
      Nat.cast_zero]
  · rw [toPoly_coeff, hF.getD_poly_deg, Nat.cast_one]; exact one_ne_zero

theorem monic_toPoly : F.toPoly.Monic := by
  rw [Monic, leadingCoeff, hF.natDegree_toPoly, toPoly_coeff, hF.getD_poly_deg, Nat.cast_one]

end FieldPres.Valid

namespace FqLA

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-! ### The power basis -/

/-- The power basis `1, θ, …, θ ^ (f - 1)` of `F.K` over `F_p`. -/
noncomputable def powBasis (hF : F.Valid) : Basis (Fin F.deg) (ZMod F.p) F.K :=
  (AdjoinRoot.powerBasis' hF.monic_toPoly).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hF.natDegree_toPoly]))

theorem powBasis_apply (hF : F.Valid) (k : Fin F.deg) : powBasis hF k = θ ^ (k : ℕ) := by
  simp [powBasis, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]

/-- Coordinates in the power basis. -/
noncomputable def coord (hF : F.Valid) : F.K ≃ₗ[ZMod F.p] (Fin F.deg → ZMod F.p) :=
  (powBasis hF).equivFun

/-! ### Decoding field elements -/

theorem natCast_K (a : ℕ) : (((a : ZMod F.p) : F.K)) = (a : F.K) := map_natCast _ a

theorem natCast_p : ((F.p : ℕ) : F.K) = 0 := by
  rw [← natCast_K, ZMod.natCast_self, map_zero]

theorem natCast_mod_p (a : ℕ) : ((a % F.p : ℕ) : F.K) = (a : F.K) := by
  conv_rhs => rw [← Nat.mod_add_div a F.p]
  rw [Nat.cast_add, Nat.cast_mul, natCast_p, zero_mul, add_zero]

theorem dec_eq_sum_range (e : FElt) {N : ℕ} (hN : e.length ≤ N) :
    F.dec e = ∑ k ∈ range N, (e.getD k 0 : F.K) * θ ^ k := by
  have h1 : F.dec e = ∑ k ∈ range e.length, (e.getD k 0 : F.K) * θ ^ k := by
    unfold FieldPres.dec
    rw [← Fin.sum_univ_eq_sum_range (fun k => (e.getD k 0 : F.K) * θ ^ k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [natCast_K, List.getD_eq_getElem _ _ i.isLt]; rfl
  rw [h1, ← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_eq_zero (s := Ico e.length N)
    fun k hk => by rw [List.getD_eq_default _ _ (Finset.mem_Ico.mp hk).1, Nat.cast_zero, zero_mul],
    add_zero]

@[simp] theorem dec_nil : F.dec [] = 0 := by simp [FieldPres.dec]

theorem dec_cons (c : ℕ) (e : FElt) : F.dec (c :: e) = (c : F.K) + θ * F.dec e := by
  rw [dec_eq_sum_range _ le_rfl, dec_eq_sum_range e le_rfl, List.length_cons,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
  rw [add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

theorem dec_replicate_append (k : ℕ) (e : FElt) :
    F.dec (List.replicate k 0 ++ e) = θ ^ k * F.dec e := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, dec_cons, ih]; push_cast; ring

/-! ### Horner's rule -/

@[simp] theorem length_hornerStep (r : List ℕ) (c : ℕ) : (hornerStep F r c).length = F.deg := by
  simp [hornerStep]

theorem lt_of_mem_hornerStep (hF : F.Valid) {r : List ℕ} {c a : ℕ}
    (ha : a ∈ hornerStep F r c) : a < F.p := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ hF.p_pos

/-- The root `θ` satisfies `θ ^ f = -∑ i < f, g_i θ ^ i`. -/
theorem root_pow_deg (hF : F.Valid) :
    θ ^ F.deg = -∑ i ∈ range F.deg, (F.poly.getD i 0 : F.K) * θ ^ i := by
  have h := AdjoinRoot.eval₂_root F.toPoly
  have hsum : F.toPoly.eval₂ (AdjoinRoot.of F.toPoly) θ =
      ∑ i ∈ range (F.deg + 1), (F.poly.getD i 0 : F.K) * θ ^ i := by
    rw [eval₂_eq_sum_range, hF.natDegree_toPoly]
    exact Finset.sum_congr rfl fun i _ => by rw [F.toPoly_coeff, natCast_K]
  rw [hsum, Finset.sum_range_succ, hF.getD_poly_deg, Nat.cast_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Shifting coordinates and subtracting the top one times the lower coefficients of the
polynomial is multiplication by its root. -/
private theorem shift_sub_mul_sum {R : Type*} [CommRing R] (r c : R) (cs fs : ℕ → R) (e : ℕ)
    (hroot : r ^ (e + 1) = -∑ i ∈ range (e + 1), fs i * r ^ i) :
    ∑ i ∈ range (e + 1), ((if i = 0 then c else cs (i - 1)) - cs e * fs i) * r ^ i =
      c + r * ∑ i ∈ range (e + 1), cs i * r ^ i := by
  simp only [sub_mul, sum_sub_distrib]
  rw [sum_range_succ' (fun i => (if i = 0 then c else cs (i - 1)) * r ^ i)]
  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, ite_true, pow_zero, mul_one]
  rw [mul_sum, sum_range_succ (fun i => r * (cs i * r ^ i)),
    show r * (cs e * r ^ e) = cs e * r ^ (e + 1) by ring, hroot, mul_neg, mul_sum]
  have h1 : ∑ i ∈ range e, cs i * r ^ (i + 1) = ∑ i ∈ range e, r * (cs i * r ^ i) :=
    sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ range (e + 1), cs e * fs i * r ^ i =
      ∑ i ∈ range (e + 1), cs e * (fs i * r ^ i) :=
    sum_congr rfl fun i _ => by ring
  rw [h1, h2]; ring

theorem dec_hornerStep (hF : F.Valid) {r : List ℕ} (hr : r.length = F.deg) (c : ℕ) :
    F.dec (hornerStep F r c) = (c : F.K) + θ * F.dec r := by
  obtain ⟨e, he⟩ : ∃ e, F.deg = e + 1 := ⟨F.deg - 1, by have := hF.deg_pos; omega⟩
  have hcoord (k : ℕ) (hk : k < F.deg) : (((hornerStep F r c).getD k 0 : ℕ) : F.K) =
      (if k = 0 then (c : F.K) else (r.getD (k - 1) 0 : F.K)) -
        (r.getD (F.deg - 1) 0 : F.K) * (F.poly.getD k 0 : F.K) := by
    rw [hornerStep, List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range, natCast_mod_p, Nat.cast_add, Nat.cast_mul]
    rw [Nat.cast_sub (Nat.mod_lt _ hF.p_pos).le, natCast_p, natCast_mod_p]
    split_ifs <;> ring
  rw [dec_eq_sum_range (N := F.deg) _ (by simp), dec_eq_sum_range r hr.le,
    Finset.sum_congr rfl fun k hk => by rw [hcoord k (Finset.mem_range.mp hk)]]
  have hroot := root_pow_deg hF
  rw [he] at hroot ⊢
  simp only [Nat.add_sub_cancel] at *
  exact shift_sub_mul_sum θ (c : F.K) (fun i => (r.getD i 0 : F.K))
    (fun i => (F.poly.getD i 0 : F.K)) e hroot

theorem red_nil : red F [] = List.replicate F.deg 0 := rfl

theorem red_cons (c : ℕ) (e : FElt) : red F (c :: e) = hornerStep F (red F e) c := by
  simp [red, List.foldl_append]

@[simp] theorem length_red (e : FElt) : (red F e).length = F.deg := by
  cases e with
  | nil => simp [red_nil]
  | cons c e => rw [red_cons, length_hornerStep]

theorem lt_of_mem_red (hF : F.Valid) {e : FElt} {a : ℕ} (ha : a ∈ red F e) : a < F.p := by
  cases e with
  | nil => rw [red_nil, List.mem_replicate] at ha; rw [ha.2]; exact hF.p_pos
  | cons c e => rw [red_cons] at ha; exact lt_of_mem_hornerStep hF ha

/-- **`red` preserves the decoded value.** -/
theorem dec_red (hF : F.Valid) (e : FElt) : F.dec (red F e) = F.dec e := by
  induction e with
  | nil => rw [red_nil, dec_eq_sum_range _ (by simp : _ ≤ F.deg)]; simp
  | cons c e ih => rw [red_cons, dec_hornerStep hF (length_red e), ih, dec_cons]

/-- The coordinates of a short coefficient list are its entries. -/
theorem coord_dec_of_length_le (hF : F.Valid) {e : FElt} (he : e.length ≤ F.deg) :
    coord hF (F.dec e) = fun k : Fin F.deg => (e.getD k 0 : ZMod F.p) := by
  rw [coord, ← LinearEquiv.eq_symm_apply, Basis.equivFun_symm_apply,
    dec_eq_sum_range e he, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [powBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq, natCast_K]

/-- **The coordinates of a field element are its reduced form.** -/
theorem coord_dec (hF : F.Valid) (e : FElt) :
    coord hF (F.dec e) = fun k : Fin F.deg => ((red F e).getD k 0 : ZMod F.p) := by
  rw [← dec_red hF, coord_dec_of_length_le hF (length_red e).le]

/-! ### Vectors over `F_q` as vectors over `F_p` -/

theorem getD_map_range {α : Type*} (N : ℕ) (g : ℕ → α) (d : α) {i : ℕ} (hi : i < N) :
    ((List.range N).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- The `F_p`-coordinates of a vector over `F_q`, flattened: entry `i f + k` is the coordinate `k`
of entry `i`. -/
noncomputable def flat (hF : F.Valid) (n : ℕ) :
    (Fin n → F.K) ≃ₗ[ZMod F.p] (Fin (n * F.deg) → ZMod F.p) :=
  (LinearEquiv.piCongrRight fun _ => coord hF).trans
    ((LinearEquiv.curry (ZMod F.p) (ZMod F.p) (Fin n) (Fin F.deg)).symm.trans
      (LinearEquiv.funCongrLeft (ZMod F.p) (ZMod F.p) finProdFinEquiv.symm))

theorem flat_apply (hF : F.Valid) (n : ℕ) (x : Fin n → F.K) (s : Fin (n * F.deg)) :
    flat hF n x s = coord hF (x s.divNat) s.modNat := rfl

theorem flat_symm_apply (hF : F.Valid) (n : ℕ) (y : Fin (n * F.deg) → ZMod F.p) (i : Fin n) :
    (flat hF n).symm y i = ∑ k : Fin F.deg, y (finProdFinEquiv (i, k)) • θ ^ (k : ℕ) := by
  change (coord hF).symm (fun k => y (finProdFinEquiv (i, k))) = _
  rw [coord, Basis.equivFun_symm_apply]
  simp only [powBasis_apply]

theorem divNat_finProdFinEquiv {m n : ℕ} (j : Fin m) (k : Fin n) :
    (finProdFinEquiv (j, k)).divNat = j := by
  simpa using congrArg Prod.fst (finProdFinEquiv_symm_apply (finProdFinEquiv (j, k))).symm

theorem modNat_finProdFinEquiv {m n : ℕ} (j : Fin m) (k : Fin n) :
    (finProdFinEquiv (j, k)).modNat = k := by
  simpa using congrArg Prod.snd (finProdFinEquiv_symm_apply (finProdFinEquiv (j, k))).symm

theorem decFp_singleton (a : ℕ) : decFp F.p [a] = (a : ZMod F.p) := rfl

/-- **The expansion of a vector is its flattened coordinate vector.** -/
theorem decVec_expandVec (hF : F.Valid) (n : ℕ) (v : FVec) :
    decVec (decFp F.p) (n * F.deg) (expandVec F n v) = flat hF n (decVec F.dec n v) := by
  funext s
  rw [flat_apply]
  simp only [decVec, expandVec]
  rw [coord_dec hF]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, decFp_singleton]
  rfl

theorem decVec_shiftVec (n k : ℕ) (v : FVec) :
    decVec F.dec n (shiftVec k v) = θ ^ k • decVec F.dec n v := by
  funext i
  simp only [decVec, shiftVec, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) < v.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi, dec_replicate_append]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (not_lt.mp hi),
      dec_nil, mul_zero]

/-- **Reading back inverts the expansion.** -/
theorem decVec_collapse (hF : F.Valid) (m : ℕ) (u : FVec) :
    decVec F.dec m (collapse F m u) = (flat hF m).symm (decVec (decFp F.p) (m * F.deg) u) := by
  funext j
  rw [flat_symm_apply, decVec]
  simp only [collapse]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    dec_eq_sum_range _ (N := F.deg) (by simp), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, natCast_mod_p,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq, decVec, decFp, natCast_K, finProdFinEquiv_apply_val,
    show (k : ℕ) + F.deg * j = j * F.deg + k by ring]

theorem decVec_normVec (hF : F.Valid) (n : ℕ) (v : FVec) :
    decVec F.dec n (normVec F n v) = decVec F.dec n v := by
  funext i
  simp only [decVec, normVec]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, dec_red hF]

theorem wellFormed_normVec (hF : F.Valid) (n : ℕ) (v : FVec) :
    WellFormedVec F.p F.deg n (normVec F n v) := by
  refine ⟨by simp [normVec], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
  exact ⟨length_red _, fun a ha => lt_of_mem_red hF ha⟩

theorem wellFormed_collapse (hF : F.Valid) (m : ℕ) (u : FVec) :
    WellFormedVec F.p F.deg m (collapse F m u) := by
  refine ⟨by simp [collapse], fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ hF.p_pos

/-! ### Spans -/

theorem spanVecs_cons {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ) (v : FVec)
    (vs : List FVec) :
    spanVecs dec n (v :: vs) = K ∙ decVec dec n v ⊔ spanVecs dec n vs := by
  unfold spanVecs
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu | hu, rfl⟩
    · exact Or.inl (by rw [hu])
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨v, Or.inl rfl, rfl⟩
    · exact ⟨u, Or.inr hu, rfl⟩

theorem span_range_eq_spanVecs {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ)
    (L : List FVec) :
    Submodule.span K (Set.range fun i : Fin L.length => decVec dec n L[i]) = spanVecs dec n L := by
  unfold spanVecs
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, i.isLt, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- **The span over `F_p` of the generators is the flattened span over `F_q`.** -/
theorem spanVecs_spanGens (hF : F.Valid) (n : ℕ) (vs : List FVec) :
    spanVecs (decFp F.p) (n * F.deg) (spanGens F n vs) =
      ((spanVecs F.dec n vs).restrictScalars (ZMod F.p)).map
        (flat hF n : (Fin n → F.K) →ₗ[ZMod F.p] (Fin (n * F.deg) → ZMod F.p)) := by
  have hset : {w | ∃ g ∈ spanGens F n vs, decVec (decFp F.p) (n * F.deg) g = w} =
      (flat hF n) '' (Set.range (powBasis hF) • {w | ∃ v ∈ vs, decVec F.dec n v = w}) := by
    ext w
    simp only [spanGens, List.mem_flatMap, List.mem_map, List.mem_range, Set.mem_ofPred_eq,
      Set.mem_image, Set.mem_smul, Set.mem_range]
    constructor
    · rintro ⟨g, ⟨v, hv, k, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨k, hk⟩, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩,
        by rw [decVec_expandVec hF, decVec_shiftVec, powBasis_apply]⟩
    · rintro ⟨x, ⟨a, ⟨k, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, k, k.isLt, rfl⟩,
        by rw [decVec_expandVec hF, decVec_shiftVec, powBasis_apply]⟩
  rw [spanVecs, hset, ← LinearEquiv.coe_coe, Submodule.span_image, spanVecs,
    Submodule.span_smul_of_span_eq_top (powBasis hF).span_eq]

/-- **`memSpan` decides membership in the span.** -/
theorem memSpan_iff (hF : F.Valid) (n : ℕ) (vs : List FVec) (w : FVec) :
    memSpan F n vs w = true ↔ decVec F.dec n w ∈ spanVecs F.dec n vs := by
  have := Fact.mk hF.prime
  rw [memSpan, FpLA.memSpan_iff, spanVecs_spanGens hF, decVec_expandVec hF, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply, Submodule.restrictScalars_mem]

/-! ### Bases of spans -/

theorem spanBasis_nil (n : ℕ) : spanBasis F n [] = [] := rfl

theorem spanBasis_cons (n : ℕ) (v : FVec) (vs : List FVec) :
    spanBasis F n (v :: vs) =
      if memSpan F n vs v then spanBasis F n vs else normVec F n v :: spanBasis F n vs := by
  unfold spanBasis
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, Function.comp_def,
    Nat.succ_eq_add_one, List.getD_cons_succ]
  cases memSpan F n vs v <;> simp [List.map_map, Function.comp_def]

theorem spanBasis_wellFormed (hF : F.Valid) (n : ℕ) (vs : List FVec) :
    ∀ v ∈ spanBasis F n vs, WellFormedVec F.p F.deg n v := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
  exact wellFormed_normVec hF n _

theorem spanBasis_span (hF : F.Valid) (n : ℕ) (vs : List FVec) :
    spanVecs F.dec n (spanBasis F n vs) = spanVecs F.dec n vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [spanBasis_cons]
    split_ifs with h
    · rw [ih, spanVecs_cons, sup_eq_right.mpr
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ((memSpan_iff hF n vs v).mp h))]
    · rw [spanVecs_cons, spanVecs_cons, ih, decVec_normVec hF]

theorem linearIndependent_cons_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (g : FVec → V) (a : FVec) (L : List FVec) :
    (LinearIndependent K fun i : Fin (a :: L).length => g (a :: L)[i]) ↔
      (LinearIndependent K fun i : Fin L.length => g L[i]) ∧
        g a ∉ Submodule.span K (Set.range fun i : Fin L.length => g L[i]) := by
  have h : (fun i : Fin (a :: L).length => g (a :: L)[i]) =
      (Fin.cons (g a) (fun i : Fin L.length => g L[i]) : Fin (L.length + 1) → V) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h, linearIndependent_finCons]

theorem spanBasis_linearIndependent (hF : F.Valid) (n : ℕ) (vs : List FVec) :
    LinearIndependent F.K fun i : Fin (spanBasis F n vs).length =>
      decVec F.dec n (spanBasis F n vs)[i] := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  suffices ∀ L : List FVec, L = spanBasis F n vs →
      LinearIndependent F.K fun i : Fin L.length => decVec F.dec n L[i] from this _ rfl
  induction vs with
  | nil =>
    rintro L hL
    rw [spanBasis_nil] at hL
    subst hL
    have : IsEmpty (Fin ([] : List FVec).length) := Fin.isEmpty'
    exact linearIndependent_empty_type
  | cons v vs ih =>
    rintro L hL
    rw [spanBasis_cons] at hL
    split_ifs at hL with h
    · exact ih _ hL
    · subst hL
      rw [linearIndependent_cons_iff (decVec F.dec n), span_range_eq_spanVecs, spanBasis_span hF,
        decVec_normVec hF, ← memSpan_iff hF]
      exact ⟨ih _ rfl, by simpa using h⟩

/-! ### Rank -/

theorem span_cols (n m : ℕ) (A : FMat) :
    Submodule.span F.K (Set.range (decMat F.dec n m A).col) = spanVecs F.dec n (cols n m A) := by
  have hcol (j : Fin m) : decVec F.dec n ((cols n m A).getD j []) = (decMat F.dec n m A).col j := by
    funext i
    rw [Matrix.col_apply, cols, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getElem_range, decVec, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getElem_range, decMat]
  unfold spanVecs
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(cols n m A).getD j [], ?_, hcol j⟩
    rw [List.getD_eq_getElem _ _ (by simp [cols])]
    exact List.getElem_mem _
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    refine ⟨⟨j, List.mem_range.mp hj⟩, ?_⟩
    rw [← hcol, cols, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getElem_range]

/-- **`rank` is the rank of the decoded matrix.** -/
theorem rank_eq (hF : F.Valid) (n m : ℕ) (A : FMat) :
    rank F n m A = (decMat F.dec n m A).rank := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  rw [Matrix.rank_eq_finrank_span_cols, span_cols, ← spanBasis_span hF,
    ← span_range_eq_spanVecs, finrank_span_eq_card (spanBasis_linearIndependent hF n _),
    Fintype.card_fin, rank]

/-! ### Linear systems -/

theorem decMat_expandMat (hF : F.Valid) (n m : ℕ) (A : FMat) (s : Fin (n * F.deg))
    (t : Fin (m * F.deg)) :
    decMat (decFp F.p) (n * F.deg) (m * F.deg) (expandMat F n m A) s t =
      coord hF (θ ^ (t.modNat : ℕ) * decMat F.dec n m A s.divNat t.divNat) s.modNat := by
  simp only [decMat]
  rw [← dec_replicate_append, coord_dec hF]
  simp only [expandMat]
  rw [getD_map_range _ _ _ s.isLt, getD_map_range _ _ _ t.isLt, decFp_singleton]
  rfl

/-- The expanded matrix acts on flattened vectors as the matrix does on vectors over `F_q`. -/
theorem decMat_expandMat_mulVec (hF : F.Valid) (n m : ℕ) (A : FMat)
    (y : Fin (m * F.deg) → ZMod F.p) :
    decMat (decFp F.p) (n * F.deg) (m * F.deg) (expandMat F n m A) *ᵥ y =
      flat hF n (decMat F.dec n m A *ᵥ (flat hF m).symm y) := by
  funext s
  simp only [mulVec, dotProduct, decMat_expandMat hF, flat_apply, flat_symm_apply, Finset.mul_sum,
    map_sum, Finset.sum_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, mul_smul_comm, map_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm (decMat F.dec n m A s.divNat j)]
  exact mul_comm _ _

/-- **A returned solution solves the system, and is well formed.** -/
theorem solve_some (hF : F.Valid) {n m : ℕ} {A : FMat} {b x : FVec}
    (h : solve F n m A b = some x) :
    decMat F.dec n m A *ᵥ decVec F.dec m x = decVec F.dec n b ∧
      WellFormedVec F.p F.deg m x := by
  have := Fact.mk hF.prime
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, wellFormed_collapse hF m y⟩
  have h1 := (FpLA.solve_some hy).1
  rw [decMat_expandMat_mulVec hF, decVec_expandVec hF] at h1
  rw [decVec_collapse hF]
  exact (flat hF n).injective h1

/-- **`solve` fails exactly when the system has no solution.** -/
theorem solve_eq_none_iff (hF : F.Valid) (n m : ℕ) (A : FMat) (b : FVec) :
    solve F n m A b = none ↔
      ¬∃ x : Fin m → F.K, decMat F.dec n m A *ᵥ x = decVec F.dec n b := by
  have := Fact.mk hF.prime
  rw [solve, Option.map_eq_none_iff, FpLA.solve_eq_none_iff, decVec_expandVec hF]
  refine not_congr ⟨fun ⟨y, hy⟩ => ⟨(flat hF m).symm y, (flat hF n).injective ?_⟩,
    fun ⟨x, hx⟩ => ⟨flat hF m x, ?_⟩⟩
  · rw [← hy, decMat_expandMat_mulVec hF]
  · rw [decMat_expandMat_mulVec hF, LinearEquiv.symm_apply_apply, hx]

/-! ### Kernel -/

theorem kernel_wellFormed (hF : F.Valid) (n m : ℕ) (A : FMat) :
    ∀ v ∈ kernel F n m A, WellFormedVec F.p F.deg m v :=
  spanBasis_wellFormed hF m _

theorem kernel_linearIndependent (hF : F.Valid) (n m : ℕ) (A : FMat) :
    LinearIndependent F.K fun i : Fin (kernel F n m A).length =>
      decVec F.dec m (kernel F n m A)[i] :=
  spanBasis_linearIndependent hF m _

theorem kernel_span (hF : F.Valid) (n m : ℕ) (A : FMat) :
    spanVecs F.dec m (kernel F n m A) = LinearMap.ker (decMat F.dec n m A).mulVecLin := by
  have := Fact.mk hF.prime
  rw [kernel, spanBasis_span hF]
  have hK := FpLA.kernel_span (p := F.p) (n * F.deg) (m * F.deg) (expandMat F n m A)
  have hmem (y : Fin (m * F.deg) → ZMod F.p) :
      y ∈ LinearMap.ker
          (decMat (decFp F.p) (n * F.deg) (m * F.deg) (expandMat F n m A)).mulVecLin ↔
        (flat hF m).symm y ∈ LinearMap.ker (decMat F.dec n m A).mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, decMat_expandMat_mulVec hF]
    exact (flat hF n).map_eq_zero_iff
  apply le_antisymm
  · rw [spanVecs, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    rw [decVec_collapse hF]
    exact (hmem _).mp (hK ▸ Submodule.subset_span ⟨y, hy, rfl⟩)
  · intro x hx
    have hy : flat hF m x ∈ spanVecs (decFp F.p) (m * F.deg)
        (FpLA.kernel F.p (n * F.deg) (m * F.deg) (expandMat F n m A)) :=
      hK ▸ (hmem _).mpr (by rwa [LinearEquiv.symm_apply_apply])
    have h2 := Submodule.mem_map_of_mem
      (f := ((flat hF m).symm : (Fin (m * F.deg) → ZMod F.p) →ₗ[ZMod F.p] (Fin m → F.K))) hy
    rw [spanVecs, Submodule.map_span, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h2
    refine Submodule.span_le_restrictScalars (ZMod F.p) F.K _ (Submodule.span_mono ?_ h2)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨collapse F m u, List.mem_map_of_mem hu, by rw [decVec_collapse hF]⟩

end FqLA

end GroupIso
