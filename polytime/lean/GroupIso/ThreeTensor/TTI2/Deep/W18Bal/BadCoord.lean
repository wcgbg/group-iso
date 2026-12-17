import GroupIso.ThreeTensor.TTI2.Deep.T.T23Inst
import GroupIso.ThreeTensor.TTI2.Deep.G6.Defs

/-!
# The bad-tuple family: coordinates of the observation module

Coordinates for the degree-2 module of the bad-tuple family of `tensor:affine-reduction`
(`tensor:affine-reduction`): one copy of `V_a^* ⊕ (V_b ⊗ V_c)` (marks of the unpaired argument `a`, and
contractions in the paired arguments `b`, `c`), followed by a tensor module `Z`. This generalizes
the coordinates of `TTI2/Deep/T/T23Inst.lean` (where `a, b, c = 0, 1, 2`) to arbitrary indices.

* `shB a b c`: the shape `V_a^* ⊕ (V_b ⊗ V_c)`; `eB`, `tB`: the coordinates of the copy and of
  `Z` in `shB a b c ++ Z`;
* `mulVecB_inl`, `mulVecB_inr`, `mulVecB_tl`: the action on them;
* `flatM`: a list matrix as a listed vector of `V_b ⊗ V_c`; `decVec_eB_inl`, `decVec_eB_inr`,
  `decVec_tB`: the decoding of a listed vector `(w, flatM C) ++ r`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix
open GroupIso.ThreeTensor.TTI (kron_apply blockSum_castAdd)
open GroupIso.W11DeepT (vec2 blockSum_cast_nat blockSum_nat_cast blockSum_natAdd)
open GroupIso.W14T23 (blockSum_mulVec_castAdd blockSum_mulVec_natAdd kron1_mulVec kron2_mulVec)
open GroupIso.GroupIsoSec.ModAlg (getD_map_range)

/-- **One copy of the observation module** `V_a^* ⊕ (V_b ⊗ V_c)`. -/
def shB (a b c : ℕ) : TensorShape := [[⟨a, true, 0⟩], [⟨b, false, 0⟩, ⟨c, false, 0⟩]]

variable (a b c : ℕ) (d : ℕ → ℕ)

theorem shapeDim_shB (Z : TensorShape) :
    shapeDim d (shB a b c ++ Z) = d a * 1 + (d b * (d c * 1) + shapeDim d Z) := rfl

/-- The coordinates of the copy `V_a^* ⊕ (V_b ⊗ V_c)` in `shB a b c ++ Z`. -/
def eB (Z : TensorShape) : Fin (d a) ⊕ (Fin (d b) × Fin (d c)) → Fin (shapeDim d (shB a b c ++ Z))
  | .inl x => Fin.castAdd (d b * (d c * 1) + shapeDim d Z) (finProdFinEquiv (x, (0 : Fin 1)))
  | .inr y => Fin.natAdd (d a * 1)
      (Fin.castAdd (shapeDim d Z) (finProdFinEquiv (y.1, finProdFinEquiv (y.2, (0 : Fin 1)))))

/-- The coordinates of `Z` in `shB a b c ++ Z`. -/
def tB (Z : TensorShape) (t : Fin (shapeDim d Z)) : Fin (shapeDim d (shB a b c ++ Z)) :=
  Fin.natAdd (d a * 1) (Fin.natAdd (d b * (d c * 1)) t)

theorem eB_inl_val (Z : TensorShape) (x : Fin (d a)) : (eB a b c d Z (.inl x) : ℕ) = x := by
  show ((finProdFinEquiv (x, (0 : Fin 1)) : Fin (d a * 1)) : ℕ) = x
  rw [finProdFinEquiv_apply_val]; simp

theorem eB_inr_val (Z : TensorShape) (y1 : Fin (d b)) (y2 : Fin (d c)) :
    (eB a b c d Z (.inr (y1, y2)) : ℕ) = d a + (y2 + d c * y1) := by
  show d a * 1 + ((finProdFinEquiv (y1, finProdFinEquiv (y2, (0 : Fin 1))) :
    Fin (d b * (d c * 1))) : ℕ) = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]; simp

theorem tB_val (Z : TensorShape) (t : Fin (shapeDim d Z)) :
    (tB a b c d Z t : ℕ) = d a + d b * d c + t := by
  simp only [tB]
  have : d a * 1 + (d b * (d c * 1) + (t : ℕ)) = d a + d b * d c + t := by ring
  exact this

variable {a b c d}

/-- Two vectors of `shB a b c ++ Z` agree when they agree on the copy and on `Z`. -/
theorem vecB_ext {K : Type*} (Z : TensorShape) {z z' : Fin (shapeDim d (shB a b c ++ Z)) → K}
    (h0 : ∀ x, z (eB a b c d Z x) = z' (eB a b c d Z x))
    (h1 : ∀ t, z (tB a b c d Z t) = z' (tB a b c d Z t)) : z = z' := by
  funext t
  refine Fin.addCases (fun t0 => ?_) (fun t1 => ?_) t
  · obtain ⟨⟨x, j⟩, rfl⟩ := (finProdFinEquiv (m := d a) (n := 1)).surjective t0
    rw [Fin.fin_one_eq_zero j]
    exact h0 (.inl x)
  · refine Fin.addCases (fun t2 => ?_) (fun t3 => h1 t3) t1
    obtain ⟨⟨y1, u⟩, rfl⟩ := (finProdFinEquiv (m := d b) (n := d c * 1)).surjective t2
    obtain ⟨⟨y2, j⟩, rfl⟩ := (finProdFinEquiv (m := d c) (n := 1)).surjective u
    rw [Fin.fin_one_eq_zero j]
    exact h0 (.inr (y1, y2))

variable {K : Type*} [CommRing K] (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

theorem factorMat_dualB : factorMat p d M ⟨a, true, 0⟩ = (M a)⁻¹ᵀ := by
  simp [factorMat]

theorem factorMat_natB (i : ℕ) : factorMat p d M ⟨i, false, 0⟩ = M i := by
  simp [factorMat]

/-- **The action on the marks of the copy.** -/
theorem mulVecB_inl (Z : TensorShape) (z : Fin (shapeDim d (shB a b c ++ Z)) → K) (x : Fin (d a)) :
    (shapeMat p d M (shB a b c ++ Z) *ᵥ z) (eB a b c d Z (.inl x)) =
      ((M a)⁻¹ᵀ *ᵥ fun x' => z (eB a b c d Z (.inl x'))) x := by
  have h := blockSum_mulVec_castAdd (kron (factorMat p d M ⟨a, true, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (shapeMat p d M ([⟨b, false, 0⟩, ⟨c, false, 0⟩] :: Z)) z
    (finProdFinEquiv (x, 0))
  rw [kron1_mulVec] at h
  refine h.trans ?_
  rw [factorMat_dualB]
  rfl

/-- **The action on the contraction part of the copy.** -/
theorem mulVecB_inr (Z : TensorShape) (z : Fin (shapeDim d (shB a b c ++ Z)) → K) (y1 : Fin (d b))
    (y2 : Fin (d c)) :
    (shapeMat p d M (shB a b c ++ Z) *ᵥ z) (eB a b c d Z (.inr (y1, y2))) =
      (M b * Matrix.of (fun b' c' => z (eB a b c d Z (.inr (b', c')))) * (M c)ᵀ) y1 y2 := by
  have h := blockSum_mulVec_natAdd (kron (factorMat p d M ⟨a, true, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (blockSum (kron (factorMat p d M ⟨b, false, 0⟩)
      (kron (factorMat p d M ⟨c, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (shapeMat p d M Z)) z
    (Fin.castAdd (shapeDim d Z) (finProdFinEquiv (y1, finProdFinEquiv (y2, 0))))
  rw [blockSum_mulVec_castAdd, kron2_mulVec] at h
  refine h.trans ?_
  rw [factorMat_natB, factorMat_natB]
  rfl

/-- **The action on `Z`.** -/
theorem mulVecB_tl (Z : TensorShape) (z : Fin (shapeDim d (shB a b c ++ Z)) → K)
    (t : Fin (shapeDim d Z)) :
    (shapeMat p d M (shB a b c ++ Z) *ᵥ z) (tB a b c d Z t) =
      (shapeMat p d M Z *ᵥ (z ∘ tB a b c d Z)) t := by
  have h := blockSum_mulVec_natAdd (kron (factorMat p d M ⟨a, true, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (blockSum (kron (factorMat p d M ⟨b, false, 0⟩)
      (kron (factorMat p d M ⟨c, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (shapeMat p d M Z)) z
    (Fin.natAdd (d b * (d c * 1)) t)
  rw [blockSum_mulVec_natAdd] at h
  exact h

/-! ### Listed vectors -/

/-- **A list matrix as a listed vector of `V_b ⊗ V_c`** (entry `(y₁, y₂)` at `y₂ + n_c y₁`), with
entries reduced modulo `p`. -/
def flatM (p nb nc : ℕ) (Mx : FMat) : FVec :=
  (List.range nb).flatMap fun b => (List.range nc).map fun c =>
    [GroupIso.Deg2.Alg2.FpA.md p (((Mx.getD b []).getD c []).headD 0)]

theorem length_flatMap_range {α : Type*} (nb nc : ℕ) (g : ℕ → ℕ → α) :
    ((List.range nb).flatMap fun b => (List.range nc).map (g b)).length = nb * nc := by
  induction nb with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; ring

theorem getD_flatMap_range {α : Type*} (nb nc : ℕ) (g : ℕ → ℕ → α) (dflt : α) {b c : ℕ}
    (hb : b < nb) (hc : c < nc) :
    ((List.range nb).flatMap fun b => (List.range nc).map (g b)).getD (c + nc * b) dflt = g b c := by
  induction nb with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb' | rfl
    · have hlt : c + nc * b < (((List.range n).flatMap fun b => (List.range nc).map (g b))).length := by
        rw [length_flatMap_range]
        have : c + nc * b < nc * (b + 1) := by nlinarith
        have h2 : nc * (b + 1) ≤ n * nc := by nlinarith
        omega
      rw [List.getD_append _ _ _ _ hlt, ih hb']
    · rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_range]; nlinarith),
        length_flatMap_range]
      have e : c + nc * b - b * nc = c := by rw [Nat.mul_comm nc b]; omega
      rw [e]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.getD_eq_getElem _ _ (by simp; exact hc)]
      simp

theorem length_flatM (p nb nc : ℕ) (Mx : FMat) : (flatM p nb nc Mx).length = nb * nc :=
  length_flatMap_range _ _ _

theorem wf_flatM {p : ℕ} (hp : 0 < p) (nb nc : ℕ) (Mx : FMat) :
    ∀ e ∈ flatM p nb nc Mx, e.length = 1 ∧ ∀ x ∈ e, x < p := by
  intro e he
  simp only [flatM, List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨b, -, c, -, rfl⟩ := he
  exact ⟨rfl, fun x hx => by
    rw [List.mem_singleton.1 hx]; unfold GroupIso.Deg2.Alg2.FpA.md; simp only [hp, ite_true]; exact Nat.mod_lt _ hp⟩

theorem decFp_flatM {p : ℕ} [Fact p.Prime] (nb nc : ℕ) (Mx : FMat) (y1 : Fin nb) (y2 : Fin nc) :
    decFp p ((flatM p nb nc Mx).getD (y2 + nc * y1) []) = decMat (decFp p) nb nc Mx y1 y2 := by
  rw [flatM, getD_flatMap_range _ _ _ _ y1.2 y2.2]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  simp only [decFp, decMat, List.headD_cons, GroupIso.Deg2.Alg2.FpA.md, hp, ite_true,
    ZMod.natCast_mod]

/-- The marks of a listed vector `(w, C) ++ r` of `shB a b c ++ Z`. -/
theorem decVec_eB_inl {p : ℕ} (Z : TensorShape) (w C r : FVec) (x : Fin (d a)) :
    decVec (decFp p) (shapeDim d (shB a b c ++ Z)) (vec2 p (d a) w C ++ r) (eB a b c d Z (.inl x)) =
      decVec (decFp p) (d a) w x := by
  simp only [decVec, eB_inl_val, vec2]
  rw [List.append_assoc, List.getD_append _ _ _ _ (by simp [FpLA.toFVec, FpLA.vecN])]
  simp only [FpLA.toFVec, FpLA.vecN, List.map_map]
  rw [getD_map_range _ _ _ x.2]
  simp [decFp, ZMod.natCast_mod]

/-- The contraction part of a listed vector `(w, C) ++ r` of `shB a b c ++ Z`. -/
theorem decVec_eB_inr {p : ℕ} (Z : TensorShape) (w C r : FVec) (hC : C.length = d b * d c)
    (y1 : Fin (d b)) (y2 : Fin (d c)) :
    decVec (decFp p) (shapeDim d (shB a b c ++ Z)) (vec2 p (d a) w C ++ r)
        (eB a b c d Z (.inr (y1, y2))) = decFp p (C.getD (y2 + d c * y1) []) := by
  have hz : (y2 : ℕ) + d c * y1 < d b * d c := by
    have := y1.2; have := y2.2; nlinarith
  simp only [decVec, eB_inr_val, vec2]
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp [FpLA.toFVec, FpLA.vecN])]
  have hl : (FpLA.toFVec (FpLA.vecN p (d a) w)).length = d a := by
    simp [FpLA.toFVec, FpLA.vecN]
  rw [hl, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by rw [hC]; exact hz)]

/-- The `Z`-part of a listed vector `(w, C) ++ r` of `shB a b c ++ Z`. -/
theorem decVec_tB {p : ℕ} (Z : TensorShape) (w C r : FVec) (hC : C.length = d b * d c)
    (t : Fin (shapeDim d Z)) :
    decVec (decFp p) (shapeDim d (shB a b c ++ Z)) (vec2 p (d a) w C ++ r) (tB a b c d Z t) =
      decVec (decFp p) (shapeDim d Z) r t := by
  simp only [decVec, tB_val, vec2]
  have hl : (FpLA.toFVec (FpLA.vecN p (d a) w) ++ C).length = d a + d b * d c := by
    simp [FpLA.toFVec, FpLA.vecN, hC]
  rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
  congr 2
  omega

/-- The zero mark list has length `n`. -/
theorem length_vec2 (p n : ℕ) (w C : FVec) : (vec2 p n w C).length = n + C.length := by
  simp [vec2, FpLA.toFVec, FpLA.vecN]

/-! ### Three copies -/

section Three

variable (d) (i : ℕ)

/-- One copy `V_i^* ⊕ (V_j ⊗ V_l)` for the unpaired argument `i`. -/
abbrev sh1 : TensorShape := shB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i)

/-- **The observation module of a triple**: three copies of `V_i^* ⊕ (V_j ⊗ V_l)`. -/
abbrev shB3 : TensorShape := sh1 i ++ (sh1 i ++ (sh1 i ++ []))

/-- The index set of one copy. -/
abbrev IxB : Type := Fin (d i) ⊕ (Fin (d (GroupIso.W9Deep.othJ i)) × Fin (d (GroupIso.W9Deep.othL i)))

/-- **The coordinates of the three copies.** -/
def cB : Fin 3 → IxB d i → Fin (shapeDim d (shB3 i)) :=
  ![eB _ _ _ d (sh1 i ++ (sh1 i ++ [])),
    fun x => tB _ _ _ d (sh1 i ++ (sh1 i ++ [])) (eB _ _ _ d (sh1 i ++ []) x),
    fun x => tB _ _ _ d (sh1 i ++ (sh1 i ++ [])) (tB _ _ _ d (sh1 i ++ []) (eB _ _ _ d [] x))]

variable {K : Type*}

/-- The marks of the copy `k` of a vector. -/
def mkB (z : Fin (shapeDim d (shB3 i)) → K) (k : Fin 3) : Fin (d i) → K :=
  fun x => z (cB d i k (.inl x))

/-- The contraction part of the copy `k` of a vector. -/
def mtB (z : Fin (shapeDim d (shB3 i)) → K) (k : Fin 3) :
    Matrix (Fin (d (GroupIso.W9Deep.othJ i))) (Fin (d (GroupIso.W9Deep.othL i))) K :=
  Matrix.of fun y1 y2 => z (cB d i k (.inr (y1, y2)))

variable {d i}

/-- **A vector of the observation module is determined by its copies.** -/
theorem vecB3_ext {z z' : Fin (shapeDim d (shB3 i)) → K}
    (h : ∀ k, mkB d i z k = mkB d i z' k ∧ mtB d i z k = mtB d i z' k) : z = z' := by
  have hc : ∀ k x, z (cB d i k x) = z' (cB d i k x) := by
    intro k x
    rcases x with x | ⟨y1, y2⟩
    · exact congrFun (h k).1 x
    · exact congrFun (congrFun (h k).2 y1) y2
  refine vecB_ext _ (fun x => hc 0 x) fun t => ?_
  have e1 : (z ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ []))) = z' ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ [])) := by
    refine vecB_ext _ (fun x => hc 1 x) fun t' => ?_
    have e2 : (z ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ [])) ∘ tB _ _ _ d (sh1 i ++ [])) =
        z' ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ [])) ∘ tB _ _ _ d (sh1 i ++ []) := by
      refine vecB_ext _ (fun x => hc 2 x) fun t'' => t''.elim0
    exact congrFun e2 t'
  exact congrFun e1 t

variable [CommRing K] (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

/-- **The action on the marks of each copy.** -/
theorem mkB_mulVec (z : Fin (shapeDim d (shB3 i)) → K) (k : Fin 3) :
    mkB d i (shapeMat p d M (shB3 i) *ᵥ z) k = (M i)⁻¹ᵀ *ᵥ mkB d i z k := by
  funext x
  fin_cases k
  · exact mulVecB_inl p M _ z x
  · show (shapeMat p d M (shB3 i) *ᵥ z) (tB _ _ _ d _ (eB _ _ _ d _ (.inl x))) = _
    rw [mulVecB_tl, mulVecB_inl]
    rfl
  · show (shapeMat p d M (shB3 i) *ᵥ z) (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inl x)))) = _
    rw [mulVecB_tl, mulVecB_tl, mulVecB_inl]
    rfl

/-- **The action on the contraction part of each copy.** -/
theorem mtB_mulVec (z : Fin (shapeDim d (shB3 i)) → K) (k : Fin 3) :
    mtB d i (shapeMat p d M (shB3 i) *ᵥ z) k =
      M (GroupIso.W9Deep.othJ i) * mtB d i z k * (M (GroupIso.W9Deep.othL i))ᵀ := by
  ext y1 y2
  fin_cases k
  · exact mulVecB_inr p M _ z y1 y2
  · show (shapeMat p d M (shB3 i) *ᵥ z) (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2)))) = _
    rw [mulVecB_tl, mulVecB_inr]
    rfl
  · show (shapeMat p d M (shB3 i) *ᵥ z)
      (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2))))) = _
    rw [mulVecB_tl, mulVecB_tl, mulVecB_inr]
    rfl

/-- A listed vector of the observation module: three copies `(wₖ, Cₖ)`. -/
def vB3 (p n : ℕ) (w : Fin 3 → FVec) (C : Fin 3 → FVec) : FVec :=
  vec2 p n (w 0) (C 0) ++ (vec2 p n (w 1) (C 1) ++ (vec2 p n (w 2) (C 2) ++ []))

/-- **The marks of a listed vector of the observation module.** -/
theorem mkB_vB3 {p : ℕ} (w C : Fin 3 → FVec)
    (hC : ∀ k, (C k).length = d (GroupIso.W9Deep.othJ i) * d (GroupIso.W9Deep.othL i))
    (k : Fin 3) :
    mkB d i (decVec (decFp p) (shapeDim d (shB3 i)) (vB3 p (d i) w C)) k =
      decVec (decFp p) (d i) (w k) := by
  funext x
  fin_cases k
  · exact decVec_eB_inl _ _ _ _ x
  · show decVec _ _ (vB3 p (d i) w C) (tB _ _ _ d _ (eB _ _ _ d _ (.inl x))) = _
    rw [vB3, decVec_tB _ _ _ _ (hC 0), decVec_eB_inl]
    rfl
  · show decVec _ _ (vB3 p (d i) w C) (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inl x)))) = _
    rw [vB3, decVec_tB _ _ _ _ (hC 0), decVec_tB _ _ _ _ (hC 1), decVec_eB_inl]
    rfl

/-- **The contraction parts of a listed vector of the observation module.** -/
theorem mtB_vB3 {p : ℕ} (w C : Fin 3 → FVec)
    (hC : ∀ k, (C k).length = d (GroupIso.W9Deep.othJ i) * d (GroupIso.W9Deep.othL i))
    (k : Fin 3) :
    mtB d i (decVec (decFp p) (shapeDim d (shB3 i)) (vB3 p (d i) w C)) k =
      Matrix.of fun (y1 : Fin (d (GroupIso.W9Deep.othJ i))) (y2 : Fin (d (GroupIso.W9Deep.othL i))) =>
        decFp p ((C k).getD (y2 + d (GroupIso.W9Deep.othL i) * y1) []) := by
  ext y1 y2
  simp only [mtB, Matrix.of_apply]
  fin_cases k
  · exact decVec_eB_inr _ _ _ _ (hC 0) y1 y2
  · show decVec _ _ (vB3 p (d i) w C) (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2)))) = _
    rw [vB3, decVec_tB _ _ _ _ (hC 0), decVec_eB_inr _ _ _ _ (hC 1)]
    rfl
  · show decVec _ _ (vB3 p (d i) w C)
      (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2))))) = _
    rw [vB3, decVec_tB _ _ _ _ (hC 0), decVec_tB _ _ _ _ (hC 1), decVec_eB_inr _ _ _ _ (hC 2)]
    rfl

end Three

end GroupIso.W18Bal
