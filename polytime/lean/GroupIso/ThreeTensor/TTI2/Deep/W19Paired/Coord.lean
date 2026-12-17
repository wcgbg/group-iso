import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadCoord

/-!
# The bad-tuple family with at least two pairs: coordinates of the observation module

Coordinates for the degree-2 module of the bad-tuple family of `tensor:affine-reduction`
(`tensor:affine-reduction`) in the self-dual and mixed general-linear patterns: six copies of
`V_i^* ⊕ (V_j ⊗ V_l)` (the shape `W18Bal.sh1 i` of `TTI2/Deep/W18Bal/BadCoord.lean`). The first
three copies carry the first vectors `ξₖ` of the marks `vₖ = (ξₖ, ηₖ)` with their projected
observations; the last three (the shape `W18Bal.shB3 i`) carry the second vectors `ηₖ`, with zero
contraction parts.

* `sh6 i`, `cA`, `t3`: the shape and the coordinates of the first three copies and of the last
  three;
* `mkA`, `mtA`, `tl3`: the marks and the contraction parts of the first three copies, and the
  vector of the last three; `mkA_mulVec`, `mtA_mulVec`, `tl3_mulVec`: the action on them;
  `vec6_ext`: a vector is determined by them;
* `v6`: a listed vector; `mkA_v6`, `mtA_v6`, `tl3_v6`: its decoding.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19Paired

open Matrix
open GroupIso.W18Bal (shB eB tB sh1 shB3 IxB vecB_ext mulVecB_inl mulVecB_inr mulVecB_tl vB3
  decVec_eB_inl decVec_eB_inr decVec_tB)
open GroupIso.W11DeepT (vec2)

section Six

variable (d : ℕ → ℕ) (i : ℕ)

/-- **The observation module of a triple of marks**: six copies of `V_i^* ⊕ (V_j ⊗ V_l)`. -/
abbrev sh6 : TensorShape := sh1 i ++ (sh1 i ++ (sh1 i ++ shB3 i))

/-- The coordinates of the first three copies. -/
def cA : Fin 3 → IxB d i → Fin (shapeDim d (sh6 i)) :=
  ![eB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i)),
    fun x => tB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i)) (eB _ _ _ d (sh1 i ++ shB3 i) x),
    fun x => tB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i)) (tB _ _ _ d (sh1 i ++ shB3 i)
      (eB _ _ _ d (shB3 i) x))]

/-- The coordinates of the last three copies. -/
def t3 (x : Fin (shapeDim d (shB3 i))) : Fin (shapeDim d (sh6 i)) :=
  tB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i)) (tB _ _ _ d (sh1 i ++ shB3 i) (tB _ _ _ d (shB3 i) x))

variable {K : Type*}

/-- The marks of the copy `k < 3` of a vector. -/
def mkA (z : Fin (shapeDim d (sh6 i)) → K) (k : Fin 3) : Fin (d i) → K :=
  fun x => z (cA d i k (.inl x))

/-- The contraction part of the copy `k < 3` of a vector. -/
def mtA (z : Fin (shapeDim d (sh6 i)) → K) (k : Fin 3) :
    Matrix (Fin (d (GroupIso.W9Deep.othJ i))) (Fin (d (GroupIso.W9Deep.othL i))) K :=
  Matrix.of fun y1 y2 => z (cA d i k (.inr (y1, y2)))

/-- The last three copies of a vector. -/
def tl3 (z : Fin (shapeDim d (sh6 i)) → K) : Fin (shapeDim d (shB3 i)) → K := z ∘ t3 d i

variable {d i}

/-- **A vector of the observation module is determined by its copies.** -/
theorem vec6_ext {z z' : Fin (shapeDim d (sh6 i)) → K}
    (h : ∀ k, mkA d i z k = mkA d i z' k ∧ mtA d i z k = mtA d i z' k)
    (h3 : tl3 d i z = tl3 d i z') : z = z' := by
  have hc : ∀ k x, z (cA d i k x) = z' (cA d i k x) := by
    intro k x
    rcases x with x | ⟨y1, y2⟩
    · exact congrFun (h k).1 x
    · exact congrFun (congrFun (h k).2 y1) y2
  refine vecB_ext _ (fun x => hc 0 x) fun t => ?_
  have e1 : (z ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i))) =
      z' ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i)) := by
    refine vecB_ext _ (fun x => hc 1 x) fun t' => ?_
    have e2 : (z ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i)) ∘ tB _ _ _ d (sh1 i ++ shB3 i)) =
        z' ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shB3 i)) ∘ tB _ _ _ d (sh1 i ++ shB3 i) := by
      refine vecB_ext _ (fun x => hc 2 x) fun t'' => ?_
      exact congrFun h3 t''
    exact congrFun e2 t'
  exact congrFun e1 t

variable [CommRing K] (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

omit [CommRing K] in
theorem mkA0 (z : Fin (shapeDim d (sh6 i)) → K) :
    mkA d i z 0 = fun x => z (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ (sh1 i ++ shB3 i)) (.inl x)) := rfl

omit [CommRing K] in
theorem mtA0 (z : Fin (shapeDim d (sh6 i)) → K) :
    mtA d i z 0 = Matrix.of fun y1 y2 => z (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ (sh1 i ++ shB3 i)) (.inr (y1, y2))) := rfl

omit [CommRing K] in
theorem mkA1 (z : Fin (shapeDim d (sh6 i)) → K) :
    mkA d i z 1 = fun x => z (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ (sh1 i ++ shB3 i)) (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ shB3 i) (.inl x))) := rfl

omit [CommRing K] in
theorem mtA1 (z : Fin (shapeDim d (sh6 i)) → K) :
    mtA d i z 1 = Matrix.of fun y1 y2 => z (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ (sh1 i ++ shB3 i)) (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ shB3 i) (.inr (y1, y2)))) := rfl

omit [CommRing K] in
theorem mkA2 (z : Fin (shapeDim d (sh6 i)) → K) :
    mkA d i z 2 = fun x => z (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ (sh1 i ++ shB3 i)) (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ shB3 i) (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (shB3 i) (.inl x)))) := rfl

omit [CommRing K] in
theorem mtA2 (z : Fin (shapeDim d (sh6 i)) → K) :
    mtA d i z 2 = Matrix.of fun y1 y2 => z (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ (sh1 i ++ shB3 i)) (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ shB3 i) (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (shB3 i) (.inr (y1, y2))))) := rfl

theorem mkA_mulVec0 (z : Fin (shapeDim d (sh6 i)) → K) :
    mkA d i (shapeMat p d M (sh6 i) *ᵥ z) 0 = (M i)⁻¹ᵀ *ᵥ mkA d i z 0 := by
  rw [mkA0, mkA0]
  funext x
  rw [mulVecB_inl]

theorem mtA_mulVec0 (z : Fin (shapeDim d (sh6 i)) → K) :
    mtA d i (shapeMat p d M (sh6 i) *ᵥ z) 0 =
      M (GroupIso.W9Deep.othJ i) * mtA d i z 0 * (M (GroupIso.W9Deep.othL i))ᵀ := by
  rw [mtA0, mtA0]
  ext y1 y2
  rw [Matrix.of_apply, mulVecB_inr]

theorem mkA_mulVec1 (z : Fin (shapeDim d (sh6 i)) → K) :
    mkA d i (shapeMat p d M (sh6 i) *ᵥ z) 1 = (M i)⁻¹ᵀ *ᵥ mkA d i z 1 := by
  rw [mkA1, mkA1]
  funext x
  rw [mulVecB_tl, mulVecB_inl]
  rfl

theorem mtA_mulVec1 (z : Fin (shapeDim d (sh6 i)) → K) :
    mtA d i (shapeMat p d M (sh6 i) *ᵥ z) 1 =
      M (GroupIso.W9Deep.othJ i) * mtA d i z 1 * (M (GroupIso.W9Deep.othL i))ᵀ := by
  rw [mtA1, mtA1]
  ext y1 y2
  rw [Matrix.of_apply, mulVecB_tl, mulVecB_inr]
  rfl

theorem mkA_mulVec2 (z : Fin (shapeDim d (sh6 i)) → K) :
    mkA d i (shapeMat p d M (sh6 i) *ᵥ z) 2 = (M i)⁻¹ᵀ *ᵥ mkA d i z 2 := by
  rw [mkA2, mkA2]
  funext x
  rw [mulVecB_tl, mulVecB_tl, mulVecB_inl]
  rfl

theorem mtA_mulVec2 (z : Fin (shapeDim d (sh6 i)) → K) :
    mtA d i (shapeMat p d M (sh6 i) *ᵥ z) 2 =
      M (GroupIso.W9Deep.othJ i) * mtA d i z 2 * (M (GroupIso.W9Deep.othL i))ᵀ := by
  rw [mtA2, mtA2]
  ext y1 y2
  rw [Matrix.of_apply, mulVecB_tl, mulVecB_tl, mulVecB_inr]
  rfl

/-- **The action on the marks of the first three copies.** -/
theorem mkA_mulVec (z : Fin (shapeDim d (sh6 i)) → K) (k : Fin 3) :
    mkA d i (shapeMat p d M (sh6 i) *ᵥ z) k = (M i)⁻¹ᵀ *ᵥ mkA d i z k := by
  fin_cases k
  · exact mkA_mulVec0 p M z
  · exact mkA_mulVec1 p M z
  · exact mkA_mulVec2 p M z

/-- **The action on the contraction parts of the first three copies.** -/
theorem mtA_mulVec (z : Fin (shapeDim d (sh6 i)) → K) (k : Fin 3) :
    mtA d i (shapeMat p d M (sh6 i) *ᵥ z) k =
      M (GroupIso.W9Deep.othJ i) * mtA d i z k * (M (GroupIso.W9Deep.othL i))ᵀ := by
  fin_cases k
  · exact mtA_mulVec0 p M z
  · exact mtA_mulVec1 p M z
  · exact mtA_mulVec2 p M z

omit [CommRing K] in
theorem tl3_def (z : Fin (shapeDim d (sh6 i)) → K) :
    tl3 d i z = fun t => z (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ (sh1 i ++ shB3 i)) (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (sh1 i ++ shB3 i) (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d (shB3 i) t))) := rfl

/-- **The action on the last three copies.** -/
theorem tl3_mulVec (z : Fin (shapeDim d (sh6 i)) → K) :
    tl3 d i (shapeMat p d M (sh6 i) *ᵥ z) = shapeMat p d M (shB3 i) *ᵥ tl3 d i z := by
  rw [tl3_def, tl3_def]
  funext t
  rw [mulVecB_tl, mulVecB_tl, mulVecB_tl]
  rfl

end Six

/-! ### Listed vectors -/

section Listed

variable {d : ℕ → ℕ} {i : ℕ}

/-- **A listed vector of the observation module**: the first three copies `(wₖ, Oₖ)`, and the last
three copies `(ηₖ, Eₖ)`. -/
def v6 (p n : ℕ) (w O η E : Fin 3 → FVec) : FVec :=
  vec2 p n (w 0) (O 0) ++ (vec2 p n (w 1) (O 1) ++ (vec2 p n (w 2) (O 2) ++ vB3 p n η E))

variable {p : ℕ} (w O η E : Fin 3 → FVec)
  (hO : ∀ k, (O k).length = d (GroupIso.W9Deep.othJ i) * d (GroupIso.W9Deep.othL i))
include hO

/-- **The marks of the first three copies of a listed vector.** -/
theorem mkA_v6 (k : Fin 3) :
    mkA d i (decVec (decFp p) (shapeDim d (sh6 i)) (v6 p (d i) w O η E)) k =
      decVec (decFp p) (d i) (w k) := by
  funext x
  fin_cases k
  · exact decVec_eB_inl _ _ _ _ x
  · show decVec _ _ (v6 p (d i) w O η E) (tB _ _ _ d _ (eB _ _ _ d _ (.inl x))) = _
    rw [v6, decVec_tB _ _ _ _ (hO 0), decVec_eB_inl]
    rfl
  · show decVec _ _ (v6 p (d i) w O η E) (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inl x)))) = _
    rw [v6, decVec_tB _ _ _ _ (hO 0), decVec_tB _ _ _ _ (hO 1), decVec_eB_inl]
    rfl

/-- **The contraction parts of the first three copies of a listed vector.** -/
theorem mtA_v6 (k : Fin 3) :
    mtA d i (decVec (decFp p) (shapeDim d (sh6 i)) (v6 p (d i) w O η E)) k =
      Matrix.of fun (y1 : Fin (d (GroupIso.W9Deep.othJ i))) (y2 : Fin (d (GroupIso.W9Deep.othL i))) =>
        decFp p ((O k).getD (y2 + d (GroupIso.W9Deep.othL i) * y1) []) := by
  ext y1 y2
  simp only [mtA, Matrix.of_apply]
  fin_cases k
  · exact decVec_eB_inr _ _ _ _ (hO 0) y1 y2
  · show decVec _ _ (v6 p (d i) w O η E) (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2)))) = _
    rw [v6, decVec_tB _ _ _ _ (hO 0), decVec_eB_inr _ _ _ _ (hO 1)]
    rfl
  · show decVec _ _ (v6 p (d i) w O η E)
      (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2))))) = _
    rw [v6, decVec_tB _ _ _ _ (hO 0), decVec_tB _ _ _ _ (hO 1), decVec_eB_inr _ _ _ _ (hO 2)]
    rfl

/-- **The last three copies of a listed vector.** -/
theorem tl3_v6 :
    tl3 d i (decVec (decFp p) (shapeDim d (sh6 i)) (v6 p (d i) w O η E)) =
      decVec (decFp p) (shapeDim d (shB3 i)) (vB3 p (d i) η E) := by
  funext t
  show decVec _ _ (v6 p (d i) w O η E) (tB _ _ _ d _ (tB _ _ _ d _ (tB _ _ _ d _ t))) = _
  rw [v6, decVec_tB _ _ _ _ (hO 0), decVec_tB _ _ _ _ (hO 1), decVec_tB _ _ _ _ (hO 2)]

end Listed

end GroupIso.W19Paired
