import GroupIso.ThreeTensor.Deg3
import GroupIso.Algo.FpLinAlg.Spec

/-!
# Computing the detection map of `cubic:head-detection`, the computational clause: "The maps and this
kernel are computed by linear algebra in polynomial time in their explicit sizes"
(`cubic:head-detection`, proof of `cubic:head-detection`). The modules are explicit: `M = F_p^d` and the targets
`C_j = F_p^{c_j}` are given by the matrices of the group generators.

* `homRows`: the linear equations `f ρ_M(s) = ρ_{C_j}(s) f` on the generators, for the unknown
  `c_j × d` matrix `f`, flattened (`homRow_dot`).
* `homBasis`: a basis of `Hom_D(M, C_j)` (the kernel of the system, `FpLA.kernel`), as matrices.
* `kerOut`: a basis of `ker F`, the kernel of the matrix stacking all computed maps.

`headDet_spec`: the computed maps form a basis of `Hom_D(M, C_j)` (`homSp`) for every `j`, and the
kernel output spans `⋂_j ⋂_{f ∈ Hom_D(M, C_j)} ker f`. The polynomial-time certificate is in
`HeadDetPoly.lean`, and `HeadDetMain.lean` combines these with `cubic_head_detection`.
-/

namespace GroupIso.ThreeTensor.F1Tens

open GroupIso Matrix Module Turing.MultiTapeTM

/-! ### Instances -/

/-- An instance of the detection map: `p`, `d = dim M`, the generator matrices on `M`, and the
targets `C_j`, each given by its dimension and the generator matrices on it. -/
structure HeadDetInst where
  /-- The prime `p`. -/
  p : ℕ
  /-- `d = dim M`. -/
  d : ℕ
  /-- The matrices of the generators on `M`. -/
  gens : List FMat
  /-- The targets: `dim C_j` and the matrices of the generators on `C_j`. -/
  tgts : List (ℕ × List FMat)

namespace HeadDetInst

/-- Instances as tuples. -/
def equivTuple : HeadDetInst ≃ ℕ × ℕ × List FMat × List (ℕ × List FMat) where
  toFun I := (I.p, I.d, I.gens, I.tgts)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : HeadDetInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encList (encPair encUnary (encList QTMTInst.encFMat))))))

/-- The encoding of answers: the bases of the Hom spaces and a basis of the kernel. -/
abbrev encOut : List (List FMat) × List FVec ↪ List Bool :=
  encPair (encList (encList QTMTInst.encFMat)) (encList QTMTInst.encFVec)

end HeadDetInst

/-- **`Hom_D(M, C)`** for generator matrices `A_t` on `M = F_p^d` and `C_t` on `C = F_p^c`: the
`c × d` matrices `f` with `f A_t = C_t f` for every generator `t`. -/
def homSp (p d c : ℕ) (gens Cs : List FMat) : Submodule (ZMod p) (Matrix (Fin c) (Fin d) (ZMod p)) where
  carrier := {F | ∀ t < gens.length, F * decMat (decFp p) d d (gens.getD t []) =
    decMat (decFp p) c c (Cs.getD t []) * F}
  add_mem' {F G} hF hG t ht := by
    simp only [Set.mem_ofPred_eq] at hF hG ⊢
    rw [Matrix.add_mul, Matrix.mul_add, hF t ht, hG t ht]
  zero_mem' t _ := by simp
  smul_mem' a F hF t ht := by
    simp only [Set.mem_ofPred_eq] at hF ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, hF t ht]

namespace HeadDetInst

variable (I : HeadDetInst)

/-- `Hom_D(M, C_j)`. -/
def homSpJ (j : Fin I.tgts.length) :
    Submodule (ZMod I.p) (Matrix (Fin (I.tgts.get j).1) (Fin I.d) (ZMod I.p)) :=
  homSp I.p I.d (I.tgts.get j).1 I.gens (I.tgts.get j).2

/-- Validity: `p` is prime. -/
def Valid : Prop := I.p.Prime

/-- The specification: for every target, the `j`-th list is a basis of `Hom_D(M, C_j)`, and the
last list spans `ker F = ⋂_j ⋂_{f ∈ Hom_D(M, C_j)} ker f`. -/
def Spec (out : List (List FMat) × List FVec) : Prop :=
  (∀ j : Fin I.tgts.length,
    LinearIndependent (ZMod I.p) (fun i : Fin (out.1.getD j []).length =>
      decMat (decFp I.p) (I.tgts.get j).1 I.d (out.1.getD j [])[i]) ∧
    Submodule.span (ZMod I.p)
        {F | ∃ f ∈ out.1.getD j [], decMat (decFp I.p) (I.tgts.get j).1 I.d f = F} =
      I.homSpJ j) ∧
  spanVecs (decFp I.p) I.d out.2 =
    ⨅ j : Fin I.tgts.length, ⨅ F ∈ I.homSpJ j, LinearMap.ker F.mulVecLin

end HeadDetInst

/-! ### The algorithm -/

/-- The coefficient of `f_{v / d, v % d}` in `(f A)_{a b'}`. -/
def cA (p d a b' : ℕ) (A : FMat) (v : ℕ) : ℕ := if v / d = a then FpLA.entry p A (v % d) b' else 0

/-- The coefficient of `f_{v / d, v % d}` in `-(C f)_{a b'}` (the factor `p - 1` is `-1`). -/
def cC (p d a b' : ℕ) (C : FMat) (v : ℕ) : ℕ :=
  if v % d = b' then (p - 1) * FpLA.entry p C a (v / d) else 0

/-- The equation `(f A)_{a b'} - (C f)_{a b'} = 0` as a row over the flattened unknown `f`
(index `v`, entry `(v / d, v % d)`). -/
def homRow (p d c : ℕ) (A C : FMat) (a b' : ℕ) : FVec :=
  (List.range (c * d)).map fun v => [cA p d a b' A v + cC p d a b' C v]

/-- All equations, over the generators `t` and the entries `(a, b')`. -/
def homRows (p d c : ℕ) (gens Cs : List FMat) : FMat :=
  (List.range gens.length).flatMap fun t => (List.range c).flatMap fun a =>
    (List.range d).map fun b' => homRow p d c (gens.getD t []) (Cs.getD t []) a b'

/-- A vector of length `c d` as a `c × d` matrix. -/
def unflatR (c d : ℕ) (v : FVec) : FMat :=
  (List.range c).map fun a => (List.range d).map fun b => v.getD (d * a + b) []

/-- A basis of `Hom_D(M, C)`. -/
def homBasis (p d c : ℕ) (gens Cs : List FMat) : List FMat :=
  (FpLA.kernel p (homRows p d c gens Cs).length (c * d) (homRows p d c gens Cs)).map (unflatR c d)

/-- The bases of all Hom spaces. -/
def homsAll (I : HeadDetInst) : List (List FMat) :=
  I.tgts.map fun T => homBasis I.p I.d T.1 I.gens T.2

/-- The rows of all computed maps. -/
def rowsAll (I : HeadDetInst) : List FVec :=
  (homsAll I).flatMap fun L => L.flatMap fun f => f

/-- **The detection map**: the Hom bases and a basis of `ker F`. -/
def headDet (I : HeadDetInst) : List (List FMat) × List FVec :=
  (homsAll I, FpLA.kernel I.p (rowsAll I).length I.d (rowsAll I))

/-! ### Decoding -/

section Decode

variable {p : ℕ} [Fact p.Prime]

/-- Flattening of `c × d` matrices, `F ↦ (F_{v / d, v % d})_v`. -/
noncomputable def flatR (c d : ℕ) : Matrix (Fin c) (Fin d) (ZMod p) ≃ₗ[ZMod p] (Fin (c * d) → ZMod p) :=
  (LinearEquiv.curry (ZMod p) (ZMod p) (Fin c) (Fin d)).symm.trans
    (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) finProdFinEquiv.symm)

theorem flatR_apply {c d : ℕ} (F : Matrix (Fin c) (Fin d) (ZMod p)) (v : Fin (c * d)) :
    flatR c d F v = F (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 := rfl

theorem decMat_unflatR (c d : ℕ) (v : FVec) :
    decMat (decFp p) c d (unflatR c d v) = (flatR c d).symm (decVec (decFp p) (c * d) v) := by
  rw [LinearEquiv.eq_symm_apply]
  funext s
  rw [flatR_apply]
  simp only [decVec, unflatR, decMat]
  have h1 : ((finProdFinEquiv.symm s).1 : ℕ) = s / d := by
    simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]
  have h2 : ((finProdFinEquiv.symm s).2 : ℕ) = s % d := by
    simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]
  rw [FqLA.getD_map_range _ _ _ (finProdFinEquiv.symm s).1.2,
    FqLA.getD_map_range _ _ _ (finProdFinEquiv.symm s).2.2, h1, h2, Nat.div_add_mod]

/-- The dot product of a row with a vector. -/
def rowDot (m : ℕ) (r : FVec) (x : Fin m → ZMod p) : ZMod p :=
  ∑ j : Fin m, decFp p (r.getD j []) * x j

/-- A vector lies in the kernel of a listed matrix iff it is orthogonal to every listed row. -/
theorem mem_ker_iff_rows (m : ℕ) (L : List FVec) (x : Fin m → ZMod p) :
    x ∈ LinearMap.ker (decMat (decFp p) L.length m L).mulVecLin ↔ ∀ r ∈ L, rowDot m r x = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have := congrFun h ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply] at this
    rw [List.getD_eq_getElem _ _ hi] at this
    exact this
  · intro h
    funext i
    simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ i.2]
    exact h _ (List.getElem_mem _)

theorem natCast_pred_eq : (((p - 1 : ℕ)) : ZMod p) = -1 := by
  have hp := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem natCast_entry (A : FMat) (i j : ℕ) :
    ((FpLA.entry p A i j : ℕ) : ZMod p) = decFp p ((A.getD i []).getD j []) := by
  simp [FpLA.entry, decFp, ZMod.natCast_mod]

/-- **The row of the equation `(f A)_{a b'} = (C f)_{a b'}`.** -/
theorem homRow_dot {d c : ℕ} (A C : FMat) {a b' : ℕ} (ha : a < c) (hb : b' < d)
    (X : Matrix (Fin c) (Fin d) (ZMod p)) :
    rowDot (c * d) (homRow p d c A C a b') (flatR c d X) =
      (X * decMat (decFp p) d d A) ⟨a, ha⟩ ⟨b', hb⟩ -
        (decMat (decFp p) c c C * X) ⟨a, ha⟩ ⟨b', hb⟩ := by
  classical
  simp only [rowDot]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hv : ∀ (x : Fin c) (y : Fin d),
      ((finProdFinEquiv (x, y) : Fin (c * d)) : ℕ) / d = x ∧
        ((finProdFinEquiv (x, y) : Fin (c * d)) : ℕ) % d = y := by
    intro x y
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => by have := y.2; omega
    simp only [finProdFinEquiv_apply_val]
    constructor
    · rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt y.2, zero_add]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
  obtain ⟨a0, rfl⟩ : ∃ a0 : Fin c, a0.1 = a := ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨b0, rfl⟩ : ∃ b0 : Fin d, b0.1 = b' := ⟨⟨b', hb⟩, rfl⟩
  simp only [Fin.eta]
  have hterm : ∀ (x : Fin c) (y : Fin d),
      decFp p ((homRow p d c A C a0 b0).getD (finProdFinEquiv (x, y)) []) *
          flatR c d X (finProdFinEquiv (x, y)) =
        (if x = a0 then X x y * decMat (decFp p) d d A y b0 else 0) -
          (if y = b0 then decMat (decFp p) c c C a0 x * X x y else 0) := by
    intro x y
    obtain ⟨h1, h2⟩ := hv x y
    have ex : ((x : ℕ) = a0 ↔ x = a0) := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    have ey : ((y : ℕ) = b0 ↔ y = b0) := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    rw [homRow, FqLA.getD_map_range _ _ _ (finProdFinEquiv (x, y)).2, flatR_apply,
      Equiv.symm_apply_apply]
    simp only [cA, cC]
    rw [h1, h2]
    simp only [decFp, List.headD_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ite,
      Nat.cast_zero, natCast_pred_eq, ex, ey]
    by_cases hx : x = a0 <;> by_cases hy : y = b0 <;>
      simp only [hx, hy, ↓reduceIte, natCast_entry, decMat, zero_mul,
        add_zero, zero_add, sub_zero, zero_sub] <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have e1 : ∑ x : Fin c, ∑ y : Fin d, (if x = a0 then X x y * decMat (decFp p) d d A y b0 else 0) =
      ∑ y, X a0 y * decMat (decFp p) d d A y b0 := by
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ x : Fin c, ∑ y : Fin d,
      (if y = b0 then decMat (decFp p) c c C a0 x * X x y else 0) =
      ∑ x, decMat (decFp p) c c C a0 x * X x b0 := by
    simp
  rw [e1, e2, Matrix.mul_apply, Matrix.mul_apply]

/-- **The equations cut out `Hom_D(M, C)`**: `x` solves the system iff the matrix `x` intertwines
the generators. -/
theorem mem_ker_homRows_iff {d c : ℕ} (gens Cs : List FMat) (x : Fin (c * d) → ZMod p) :
    x ∈ LinearMap.ker (decMat (decFp p) (homRows p d c gens Cs).length (c * d)
      (homRows p d c gens Cs)).mulVecLin ↔ (flatR c d).symm x ∈ homSp p d c gens Cs := by
  rw [mem_ker_iff_rows]
  obtain ⟨X, rfl⟩ : ∃ X, flatR c d X = x := ⟨(flatR c d).symm x, by simp⟩
  rw [LinearEquiv.symm_apply_apply]
  change _ ↔ ∀ t < gens.length, _ = _
  constructor
  · intro h t ht
    ext a b'
    have := h _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, List.mem_flatMap.2 ⟨a, List.mem_range.2 a.2,
      List.mem_map.2 ⟨b', List.mem_range.2 b'.2, rfl⟩⟩⟩)
    rw [homRow_dot _ _ a.2 b'.2] at this
    exact sub_eq_zero.1 this
  · intro h r hr
    simp only [homRows, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, a, ha, b', hb, rfl⟩ := hr
    rw [homRow_dot _ _ ha hb, h t ht, sub_self]

/-- Kernels of the matrices of a span. -/
theorem iInf_ker_span {K : Type*} [Field K] {c d : ℕ} (B : Set (Matrix (Fin c) (Fin d) K)) :
    (⨅ F ∈ Submodule.span K B, LinearMap.ker F.mulVecLin) = ⨅ F ∈ B, LinearMap.ker F.mulVecLin := by
  apply le_antisymm
  · exact le_iInf₂ fun F hF => iInf₂_le F (Submodule.subset_span hF)
  · refine le_iInf₂ fun F hF => ?_
    intro x hx
    simp only [Submodule.mem_iInf] at hx
    induction hF using Submodule.span_induction with
    | mem F hF => exact hx F hF
    | zero => simp
    | add F G _ _ hF hG =>
      rw [LinearMap.mem_ker] at hF hG ⊢
      rw [Matrix.mulVecLin_apply] at hF hG ⊢
      rw [Matrix.add_mulVec, hF, hG, add_zero]
    | smul a F _ hF =>
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hF ⊢
      rw [Matrix.smul_mulVec, hF, smul_zero]

/-- **The Hom basis spans `Hom_D(M, C)`.** -/
theorem span_homBasis {d c : ℕ} (gens Cs : List FMat) :
    Submodule.span (ZMod p) {F | ∃ f ∈ homBasis p d c gens Cs, decMat (decFp p) c d f = F} =
      homSp p d c gens Cs := by
  have h1 : {F | ∃ f ∈ homBasis p d c gens Cs, decMat (decFp p) c d f = F} =
      (flatR c d).symm '' {w | ∃ v ∈ FpLA.kernel p (homRows p d c gens Cs).length (c * d)
        (homRows p d c gens Cs), decVec (decFp p) (c * d) v = w} := by
    ext F
    simp only [homBasis, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (decMat_unflatR c d v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, decMat_unflatR c d v⟩
  rw [h1, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span]
  change Submodule.map _ (spanVecs (decFp p) (c * d) _) = _
  rw [FpLA.kernel_span]
  ext F
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_ker_homRows_iff gens Cs x).1 hx
  · intro hF
    exact ⟨flatR c d F, (mem_ker_homRows_iff gens Cs _).2 (by simpa using hF), by simp⟩

/-- **The Hom basis is linearly independent.** -/
theorem linearIndependent_homBasis {d c : ℕ} (gens Cs : List FMat) :
    LinearIndependent (ZMod p) fun i : Fin (homBasis p d c gens Cs).length =>
      decMat (decFp p) c d (homBasis p d c gens Cs)[i] := by
  set L := FpLA.kernel p (homRows p d c gens Cs).length (c * d) (homRows p d c gens Cs)
  have h := (FpLA.kernel_linearIndependent (p := p) (homRows p d c gens Cs).length (c * d)
    (homRows p d c gens Cs)).map' (flatR c d).symm.toLinearMap (LinearEquiv.ker _)
  have hl : (homBasis p d c gens Cs).length = L.length := by simp [homBasis, L]
  have key : (fun i : Fin (homBasis p d c gens Cs).length =>
      decMat (decFp p) c d (homBasis p d c gens Cs)[i]) =
      (⇑(flatR c d).symm.toLinearMap ∘ fun i => decVec (decFp p) (c * d) L[i]) ∘ Fin.cast hl := by
    funext i
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← decMat_unflatR]
    simp only [homBasis]
    exact congrArg (decMat (decFp p) c d) (List.getElem_map _)
  rw [key]
  exact h.comp _ (Fin.cast_injective hl)

theorem length_unflatR (c d : ℕ) (v : FVec) : (unflatR c d v).length = c := by simp [unflatR]

/-- The rows of a computed map: orthogonality to all of them is membership in its kernel. -/
theorem rows_unflatR_iff {d c : ℕ} (v : FVec) (x : Fin d → ZMod p) :
    (∀ r ∈ unflatR c d v, rowDot d r x = 0) ↔
      x ∈ LinearMap.ker (decMat (decFp p) c d (unflatR c d v)).mulVecLin := by
  have := mem_ker_iff_rows (p := p) d (unflatR c d v) x
  rw [length_unflatR] at this
  exact this.symm

/-- **Correctness of the detection map.** -/
theorem headDet_spec (I : HeadDetInst) (hI : I.Valid) : I.Spec (headDet I) := by
  have : Fact I.p.Prime := ⟨hI⟩
  have hget : ∀ j : Fin I.tgts.length, (headDet I).1.getD j [] =
      homBasis I.p I.d (I.tgts.get j).1 I.gens (I.tgts.get j).2 := fun j => by
    simp [headDet, homsAll]
  refine ⟨fun j => ?_, ?_⟩
  · have key : ∀ L : List FMat, L = homBasis I.p I.d (I.tgts.get j).1 I.gens (I.tgts.get j).2 →
        (LinearIndependent (ZMod I.p) fun i : Fin L.length =>
          decMat (decFp I.p) (I.tgts.get j).1 I.d L[i]) ∧
        Submodule.span (ZMod I.p) {F | ∃ f ∈ L, decMat (decFp I.p) (I.tgts.get j).1 I.d f = F} =
          I.homSpJ j := by
      rintro L rfl
      exact ⟨linearIndependent_homBasis _ _, span_homBasis _ _⟩
    exact key _ (hget j)
  · ext x
    simp only [headDet]
    rw [FpLA.kernel_span, mem_ker_iff_rows, Submodule.mem_iInf]
    simp only [HeadDetInst.homSpJ]
    constructor
    · intro h j
      rw [← span_homBasis, iInf_ker_span]
      simp only [Submodule.mem_iInf]
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
      refine (rows_unflatR_iff v x).1 fun r hr => h r ?_
      simp only [rowsAll, homsAll, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨I.tgts.get j, List.get_mem _ _, rfl⟩, _, hf, hr⟩
    · intro h r hr
      simp only [rowsAll, homsAll, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, hr⟩ := hr
      obtain ⟨j, rfl⟩ := List.get_of_mem hT
      have hj := h j
      rw [← span_homBasis, iInf_ker_span] at hj
      simp only [Submodule.mem_iInf] at hj
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
      exact (rows_unflatR_iff v x).2 (hj _ ⟨_, hf, rfl⟩) r hr

end Decode

end GroupIso.ThreeTensor.F1Tens
