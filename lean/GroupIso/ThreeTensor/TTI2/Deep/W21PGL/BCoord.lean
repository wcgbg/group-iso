import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadCoord

/-!
# The mixed general-linear pattern: coordinates of the observation module

Coordinates for the degree-2 module of the bad-tuple family of `tensor:affine-reduction`
(`tensor:affine-reduction`) in the mixed general-linear pattern, with the marks `v = (ξ, u, ψ)` of
`TTI2/Deep/W21PGL/GMath.lean` (`ξ ∈ V_i^*`, `u ∈ V_j`, `ψ ∈ V_j^*`, `j = othJ i`): three copies of
`V_i^* ⊕ (V_j ⊗ V_l)` (the shape `W18Bal.sh1 i`) carrying the vectors `ξₖ` with their projected
observations, followed by three copies of `V_j ⊕ V_j^*` (`shU j`) carrying `(uₖ, ψₖ)`.

* `shU a`, `eU`, `tU`: the shape `V_a ⊕ V_a^*` and the coordinates of the copy and of `Z` in
  `shU a ++ Z`; `mulVecU_inl`, `mulVecU_inr`, `mulVecU_tl`: the action on them; `vecU_ext`;
* `uL`, `decVec_eU_inl`, `decVec_eU_inr`, `decVec_tU`: a listed vector `(u, ψ) ++ r` and its
  decoding;
* `sh6G i`, `obK`, `obM`, `obU`, `obP`: the observation module and the four parts of a copy `k`;
  `obK_mulVec`, `obM_mulVec`, `obU_mulVec`, `obP_mulVec`: the action; `vec6G_ext`;
* `v6G`: a listed vector; `obK_v6G`, `obM_v6G`, `obU_v6G`, `obP_v6G`: its decoding.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix
open GroupIso.W18Bal (shB eB tB sh1 IxB vecB_ext mulVecB_inl mulVecB_inr mulVecB_tl
  decVec_eB_inl decVec_eB_inr decVec_tB factorMat_dualB factorMat_natB)
open GroupIso.W11DeepT (vec2)
open GroupIso.W14T23 (blockSum_mulVec_castAdd blockSum_mulVec_natAdd kron1_mulVec)
open GroupIso.GroupIsoSec.ModAlg (getD_map_range)

/-! ### One copy `V_a ⊕ V_a^*` -/

/-- **One copy `V_a ⊕ V_a^*`.** -/
def shU (a : ℕ) : TensorShape := [[⟨a, false, 0⟩], [⟨a, true, 0⟩]]

variable (a : ℕ) (d : ℕ → ℕ)

theorem shapeDim_shU (Z : TensorShape) :
    shapeDim d (shU a ++ Z) = d a * 1 + (d a * 1 + shapeDim d Z) := rfl

/-- The coordinates of the copy `V_a ⊕ V_a^*` in `shU a ++ Z`. -/
def eU (Z : TensorShape) : Fin (d a) ⊕ Fin (d a) → Fin (shapeDim d (shU a ++ Z))
  | .inl x => Fin.castAdd (d a * 1 + shapeDim d Z) (finProdFinEquiv (x, (0 : Fin 1)))
  | .inr x => Fin.natAdd (d a * 1) (Fin.castAdd (shapeDim d Z) (finProdFinEquiv (x, (0 : Fin 1))))

/-- The coordinates of `Z` in `shU a ++ Z`. -/
def tU (Z : TensorShape) (t : Fin (shapeDim d Z)) : Fin (shapeDim d (shU a ++ Z)) :=
  Fin.natAdd (d a * 1) (Fin.natAdd (d a * 1) t)

theorem eU_inl_val (Z : TensorShape) (x : Fin (d a)) : (eU a d Z (.inl x) : ℕ) = x := by
  show ((finProdFinEquiv (x, (0 : Fin 1)) : Fin (d a * 1)) : ℕ) = x
  rw [finProdFinEquiv_apply_val]; simp

theorem eU_inr_val (Z : TensorShape) (x : Fin (d a)) : (eU a d Z (.inr x) : ℕ) = d a + x := by
  show d a * 1 + ((finProdFinEquiv (x, (0 : Fin 1)) : Fin (d a * 1)) : ℕ) = _
  rw [finProdFinEquiv_apply_val]; simp

theorem tU_val (Z : TensorShape) (t : Fin (shapeDim d Z)) :
    (tU a d Z t : ℕ) = d a + d a + t := by
  simp only [tU]
  have : d a * 1 + (d a * 1 + (t : ℕ)) = d a + d a + t := by ring
  exact this

variable {a d}

/-- Two vectors of `shU a ++ Z` agree when they agree on the copy and on `Z`. -/
theorem vecU_ext {K : Type*} (Z : TensorShape) {z z' : Fin (shapeDim d (shU a ++ Z)) → K}
    (h0 : ∀ x, z (eU a d Z x) = z' (eU a d Z x))
    (h1 : ∀ t, z (tU a d Z t) = z' (tU a d Z t)) : z = z' := by
  funext t
  refine Fin.addCases (fun t0 => ?_) (fun t1 => ?_) t
  · obtain ⟨⟨x, j⟩, rfl⟩ := (finProdFinEquiv (m := d a) (n := 1)).surjective t0
    rw [Fin.fin_one_eq_zero j]
    exact h0 (.inl x)
  · refine Fin.addCases (fun t2 => ?_) (fun t3 => h1 t3) t1
    obtain ⟨⟨x, j⟩, rfl⟩ := (finProdFinEquiv (m := d a) (n := 1)).surjective t2
    rw [Fin.fin_one_eq_zero j]
    exact h0 (.inr x)

variable {K : Type*} [CommRing K] (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

/-- **The action on the natural part of the copy.** -/
theorem mulVecU_inl (Z : TensorShape) (z : Fin (shapeDim d (shU a ++ Z)) → K) (x : Fin (d a)) :
    (shapeMat p d M (shU a ++ Z) *ᵥ z) (eU a d Z (.inl x)) =
      (M a *ᵥ fun x' => z (eU a d Z (.inl x'))) x := by
  have h := blockSum_mulVec_castAdd (kron (factorMat p d M ⟨a, false, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (shapeMat p d M ([⟨a, true, 0⟩] :: Z)) z
    (finProdFinEquiv (x, 0))
  rw [kron1_mulVec] at h
  refine h.trans ?_
  rw [factorMat_natB]
  rfl

/-- **The action on the dual part of the copy.** -/
theorem mulVecU_inr (Z : TensorShape) (z : Fin (shapeDim d (shU a ++ Z)) → K) (x : Fin (d a)) :
    (shapeMat p d M (shU a ++ Z) *ᵥ z) (eU a d Z (.inr x)) =
      ((M a)⁻¹ᵀ *ᵥ fun x' => z (eU a d Z (.inr x'))) x := by
  have h := blockSum_mulVec_natAdd (kron (factorMat p d M ⟨a, false, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (blockSum (kron (factorMat p d M ⟨a, true, 0⟩)
      (1 : Matrix (Fin 1) (Fin 1) K)) (shapeMat p d M Z)) z
    (Fin.castAdd (shapeDim d Z) (finProdFinEquiv (x, 0)))
  rw [blockSum_mulVec_castAdd, kron1_mulVec] at h
  refine h.trans ?_
  rw [factorMat_dualB]
  rfl

/-- **The action on `Z`.** -/
theorem mulVecU_tl (Z : TensorShape) (z : Fin (shapeDim d (shU a ++ Z)) → K)
    (t : Fin (shapeDim d Z)) :
    (shapeMat p d M (shU a ++ Z) *ᵥ z) (tU a d Z t) =
      (shapeMat p d M Z *ᵥ (z ∘ tU a d Z)) t := by
  have h := blockSum_mulVec_natAdd (kron (factorMat p d M ⟨a, false, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (blockSum (kron (factorMat p d M ⟨a, true, 0⟩)
      (1 : Matrix (Fin 1) (Fin 1) K)) (shapeMat p d M Z)) z
    (Fin.natAdd (d a * 1) t)
  rw [blockSum_mulVec_natAdd] at h
  exact h

/-! ### Listed vectors of one copy -/

/-- **A listed vector of `V_a ⊕ V_a^*`**: `(u, ψ)`, each reduced to length `n`. -/
def uL (p n : ℕ) (u ψ : FVec) : FVec := vec2 p n u (vec2 p n ψ [])

theorem length_uL (p n : ℕ) (u ψ : FVec) : (uL p n u ψ).length = n + n := by
  simp [uL, vec2, FpLA.toFVec, FpLA.vecN]

/-- The natural part of a listed vector `(u, ψ) ++ r` of `shU a ++ Z`. -/
theorem decVec_eU_inl {p : ℕ} (Z : TensorShape) (u ψ r : FVec) (x : Fin (d a)) :
    decVec (decFp p) (shapeDim d (shU a ++ Z)) (uL p (d a) u ψ ++ r) (eU a d Z (.inl x)) =
      decVec (decFp p) (d a) u x := by
  simp only [decVec, eU_inl_val, uL, vec2]
  rw [List.append_assoc, List.getD_append _ _ _ _ (by simp [FpLA.toFVec, FpLA.vecN])]
  simp only [FpLA.toFVec, FpLA.vecN, List.map_map]
  rw [getD_map_range _ _ _ x.2]
  simp [decFp, ZMod.natCast_mod]

/-- The dual part of a listed vector `(u, ψ) ++ r` of `shU a ++ Z`. -/
theorem decVec_eU_inr {p : ℕ} (Z : TensorShape) (u ψ r : FVec) (x : Fin (d a)) :
    decVec (decFp p) (shapeDim d (shU a ++ Z)) (uL p (d a) u ψ ++ r) (eU a d Z (.inr x)) =
      decVec (decFp p) (d a) ψ x := by
  simp only [decVec, eU_inr_val, uL, vec2]
  have hl : (FpLA.toFVec (FpLA.vecN p (d a) u)).length = d a := by
    simp [FpLA.toFVec, FpLA.vecN]
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl,
    Nat.add_sub_cancel_left, List.append_nil,
    List.getD_append _ _ _ _ (by simp [FpLA.toFVec, FpLA.vecN])]
  simp only [FpLA.toFVec, FpLA.vecN, List.map_map]
  rw [getD_map_range _ _ _ x.2]
  simp [decFp, ZMod.natCast_mod]

/-- The `Z`-part of a listed vector `(u, ψ) ++ r` of `shU a ++ Z`. -/
theorem decVec_tU {p : ℕ} (Z : TensorShape) (u ψ r : FVec) (t : Fin (shapeDim d Z)) :
    decVec (decFp p) (shapeDim d (shU a ++ Z)) (uL p (d a) u ψ ++ r) (tU a d Z t) =
      decVec (decFp p) (shapeDim d Z) r t := by
  simp only [decVec, tU_val]
  rw [List.getD_append_right _ _ _ _ (by rw [length_uL]; omega), length_uL]
  congr 2
  omega

/-! ### The observation module -/

section Six

variable (d) (i : ℕ)

/-- Three copies of `V_j ⊕ V_j^*`. -/
abbrev shU3 (j : ℕ) : TensorShape := shU j ++ (shU j ++ (shU j ++ []))

/-- **The observation module of a triple of marks `(ξ, u, ψ)`**: three copies of
`V_i^* ⊕ (V_j ⊗ V_l)` followed by three copies of `V_j ⊕ V_j^*`. -/
abbrev sh6G : TensorShape := sh1 i ++ (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)))

/-- The coordinates of the first three copies. -/
def cAG : Fin 3 → IxB d i → Fin (shapeDim d (sh6G i)) :=
  ![eB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))),
    fun x => tB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)))
      (eB _ _ _ d (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)) x),
    fun x => tB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)))
      (tB _ _ _ d (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))
        (eB _ _ _ d (shU3 (GroupIso.W9Deep.othJ i)) x))]

/-- The coordinates of the last three copies inside `shU3 j`. -/
def cU (j : ℕ) : Fin 3 → Fin (d j) ⊕ Fin (d j) → Fin (shapeDim d (shU3 j)) :=
  ![eU j d (shU j ++ (shU j ++ [])),
    fun x => tU j d (shU j ++ (shU j ++ [])) (eU j d (shU j ++ []) x),
    fun x => tU j d (shU j ++ (shU j ++ [])) (tU j d (shU j ++ []) (eU j d [] x))]

/-- The coordinates of `shU3 j` inside the observation module. -/
def tG (x : Fin (shapeDim d (shU3 (GroupIso.W9Deep.othJ i)))) : Fin (shapeDim d (sh6G i)) :=
  tB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)))
    (tB _ _ _ d (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))
      (tB _ _ _ d (shU3 (GroupIso.W9Deep.othJ i)) x))

variable {K : Type*}

/-- The vector `ξ` of the copy `k` of a vector. -/
def obK (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) : Fin (d i) → K :=
  fun x => z (cAG d i k (.inl x))

/-- The contraction part of the copy `k` of a vector. -/
def obM (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) :
    Matrix (Fin (d (GroupIso.W9Deep.othJ i))) (Fin (d (GroupIso.W9Deep.othL i))) K :=
  Matrix.of fun y1 y2 => z (cAG d i k (.inr (y1, y2)))

/-- The vector `u` of the copy `k` of a vector. -/
def obU (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) :
    Fin (d (GroupIso.W9Deep.othJ i)) → K :=
  fun x => z (tG d i (cU d (GroupIso.W9Deep.othJ i) k (.inl x)))

/-- The functional `ψ` of the copy `k` of a vector. -/
def obP (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) :
    Fin (d (GroupIso.W9Deep.othJ i)) → K :=
  fun x => z (tG d i (cU d (GroupIso.W9Deep.othJ i) k (.inr x)))

variable {d i}

/-- **A vector of the observation module is determined by its parts.** -/
theorem vec6G_ext {z z' : Fin (shapeDim d (sh6G i)) → K}
    (h : ∀ k, obK d i z k = obK d i z' k ∧ obM d i z k = obM d i z' k ∧
      obU d i z k = obU d i z' k ∧ obP d i z k = obP d i z' k) : z = z' := by
  have hc : ∀ k x, z (cAG d i k x) = z' (cAG d i k x) := by
    intro k x
    rcases x with x | ⟨y1, y2⟩
    · exact congrFun (h k).1 x
    · exact congrFun (congrFun (h k).2.1 y1) y2
  have hu : ∀ k x, z (tG d i (cU d (GroupIso.W9Deep.othJ i) k x)) =
      z' (tG d i (cU d (GroupIso.W9Deep.othJ i) k x)) := by
    intro k x
    rcases x with x | x
    · exact congrFun (h k).2.2.1 x
    · exact congrFun (h k).2.2.2 x
  refine vecB_ext _ (fun x => hc 0 x) fun t => ?_
  have e1 : (z ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)))) =
      z' ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))) := by
    refine vecB_ext _ (fun x => hc 1 x) fun t' => ?_
    have e2 : (z ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))) ∘
        tB _ _ _ d (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))) =
        z' ∘ tB _ _ _ d (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))) ∘
          tB _ _ _ d (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)) := by
      refine vecB_ext _ (fun x => hc 2 x) fun t'' => ?_
      -- the last three copies
      have e3 : (fun s => z (tG d i s)) = fun s => z' (tG d i s) := by
        refine vecU_ext _ (fun x => hu 0 x) fun s => ?_
        have e4 : (fun s' => z (tG d i (tU _ d _ s'))) = fun s' => z' (tG d i (tU _ d _ s')) := by
          refine vecU_ext _ (fun x => hu 1 x) fun s' => ?_
          have e5 : (fun s'' => z (tG d i (tU _ d _ (tU _ d _ s'')))) =
              fun s'' => z' (tG d i (tU _ d _ (tU _ d _ s''))) := by
            refine vecU_ext _ (fun x => hu 2 x) fun s'' => s''.elim0
          exact congrFun e5 s'
        exact congrFun e4 s
      exact congrFun e3 t''
    exact congrFun e2 t'
  exact congrFun e1 t

variable [CommRing K] (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

/-- **The action on the vectors `ξ` of the first three copies.** -/
theorem obK_mulVec (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) :
    obK d i (shapeMat p d M (sh6G i) *ᵥ z) k = (M i)⁻¹ᵀ *ᵥ obK d i z k := by
  funext x
  fin_cases k
  · exact mulVecB_inl p M _ z x
  · show (shapeMat p d M (sh6G i) *ᵥ z) (tB _ _ _ d _ (eB _ _ _ d _ (.inl x))) = _
    rw [mulVecB_tl, mulVecB_inl]
    rfl
  · show (shapeMat p d M (sh6G i) *ᵥ z) (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inl x)))) = _
    rw [mulVecB_tl, mulVecB_tl, mulVecB_inl]
    rfl

omit [CommRing K] in
theorem obM0 (z : Fin (shapeDim d (sh6G i)) → K) :
    obM d i z 0 = Matrix.of fun y1 y2 => z (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d
      (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))) (.inr (y1, y2))) := rfl

omit [CommRing K] in
theorem obM1 (z : Fin (shapeDim d (sh6G i)) → K) :
    obM d i z 1 = Matrix.of fun y1 y2 => z (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d
      (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)))
      (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d
        (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)) (.inr (y1, y2)))) := rfl

omit [CommRing K] in
theorem obM2 (z : Fin (shapeDim d (sh6G i)) → K) :
    obM d i z 2 = Matrix.of fun y1 y2 => z (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d
      (sh1 i ++ (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i)))
      (tB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d
        (sh1 i ++ shU3 (GroupIso.W9Deep.othJ i))
        (eB i (GroupIso.W9Deep.othJ i) (GroupIso.W9Deep.othL i) d
          (shU3 (GroupIso.W9Deep.othJ i)) (.inr (y1, y2))))) := rfl

theorem obM_mulVec0 (z : Fin (shapeDim d (sh6G i)) → K) :
    obM d i (shapeMat p d M (sh6G i) *ᵥ z) 0 =
      M (GroupIso.W9Deep.othJ i) * obM d i z 0 * (M (GroupIso.W9Deep.othL i))ᵀ := by
  rw [obM0, obM0]
  ext y1 y2
  rw [Matrix.of_apply, mulVecB_inr]

theorem obM_mulVec1 (z : Fin (shapeDim d (sh6G i)) → K) :
    obM d i (shapeMat p d M (sh6G i) *ᵥ z) 1 =
      M (GroupIso.W9Deep.othJ i) * obM d i z 1 * (M (GroupIso.W9Deep.othL i))ᵀ := by
  rw [obM1, obM1]
  ext y1 y2
  rw [Matrix.of_apply, mulVecB_tl, mulVecB_inr]
  rfl

theorem obM_mulVec2 (z : Fin (shapeDim d (sh6G i)) → K) :
    obM d i (shapeMat p d M (sh6G i) *ᵥ z) 2 =
      M (GroupIso.W9Deep.othJ i) * obM d i z 2 * (M (GroupIso.W9Deep.othL i))ᵀ := by
  rw [obM2, obM2]
  ext y1 y2
  rw [Matrix.of_apply, mulVecB_tl, mulVecB_tl, mulVecB_inr]
  rfl

/-- **The action on the contraction parts of the first three copies.** -/
theorem obM_mulVec (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) :
    obM d i (shapeMat p d M (sh6G i) *ᵥ z) k =
      M (GroupIso.W9Deep.othJ i) * obM d i z k * (M (GroupIso.W9Deep.othL i))ᵀ := by
  fin_cases k
  · exact obM_mulVec0 p M z
  · exact obM_mulVec1 p M z
  · exact obM_mulVec2 p M z

theorem tG_mulVec (z : Fin (shapeDim d (sh6G i)) → K)
    (t : Fin (shapeDim d (shU3 (GroupIso.W9Deep.othJ i)))) :
    (shapeMat p d M (sh6G i) *ᵥ z) (tG d i t) =
      (shapeMat p d M (shU3 (GroupIso.W9Deep.othJ i)) *ᵥ fun s => z (tG d i s)) t := by
  show (shapeMat p d M (sh6G i) *ᵥ z) (tB _ _ _ d _ (tB _ _ _ d _ (tB _ _ _ d _ t))) = _
  rw [mulVecB_tl, mulVecB_tl, mulVecB_tl]
  rfl

/-- **The action on the vectors `u` of the last three copies.** -/
theorem obU_mulVec (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) :
    obU d i (shapeMat p d M (sh6G i) *ᵥ z) k =
      M (GroupIso.W9Deep.othJ i) *ᵥ obU d i z k := by
  funext x
  simp only [obU]
  rw [tG_mulVec]
  fin_cases k
  · exact mulVecU_inl p M _ _ x
  · show (shapeMat p d M (shU3 _) *ᵥ _) (tU _ d _ (eU _ d _ (.inl x))) = _
    rw [mulVecU_tl, mulVecU_inl]
    rfl
  · show (shapeMat p d M (shU3 _) *ᵥ _) (tU _ d _ (tU _ d _ (eU _ d _ (.inl x)))) = _
    rw [mulVecU_tl, mulVecU_tl, mulVecU_inl]
    rfl

/-- **The action on the functionals `ψ` of the last three copies.** -/
theorem obP_mulVec (z : Fin (shapeDim d (sh6G i)) → K) (k : Fin 3) :
    obP d i (shapeMat p d M (sh6G i) *ᵥ z) k =
      (M (GroupIso.W9Deep.othJ i))⁻¹ᵀ *ᵥ obP d i z k := by
  funext x
  simp only [obP]
  rw [tG_mulVec]
  fin_cases k
  · exact mulVecU_inr p M _ _ x
  · show (shapeMat p d M (shU3 _) *ᵥ _) (tU _ d _ (eU _ d _ (.inr x))) = _
    rw [mulVecU_tl, mulVecU_inr]
    rfl
  · show (shapeMat p d M (shU3 _) *ᵥ _) (tU _ d _ (tU _ d _ (eU _ d _ (.inr x)))) = _
    rw [mulVecU_tl, mulVecU_tl, mulVecU_inr]
    rfl

end Six

/-! ### Listed vectors of the observation module -/

section Listed

variable {d : ℕ → ℕ} {i : ℕ}

/-- The last three copies of a listed vector: `(Uₖ, Ψₖ)`. -/
def vU3 (p n : ℕ) (U Ψ : Fin 3 → FVec) : FVec :=
  uL p n (U 0) (Ψ 0) ++ (uL p n (U 1) (Ψ 1) ++ (uL p n (U 2) (Ψ 2) ++ []))

/-- **A listed vector of the observation module**: the first three copies `(wₖ, Oₖ)`, and the
last three copies `(Uₖ, Ψₖ)`. -/
def v6G (p n nj : ℕ) (w O U Ψ : Fin 3 → FVec) : FVec :=
  vec2 p n (w 0) (O 0) ++ (vec2 p n (w 1) (O 1) ++ (vec2 p n (w 2) (O 2) ++ vU3 p nj U Ψ))

variable {p : ℕ} (w O U Ψ : Fin 3 → FVec)
  (hO : ∀ k, (O k).length = d (GroupIso.W9Deep.othJ i) * d (GroupIso.W9Deep.othL i))
include hO

/-- **The vectors `ξ` of a listed vector.** -/
theorem obK_v6G (k : Fin 3) :
    obK d i (decVec (decFp p) (shapeDim d (sh6G i))
        (v6G p (d i) (d (GroupIso.W9Deep.othJ i)) w O U Ψ)) k =
      decVec (decFp p) (d i) (w k) := by
  funext x
  fin_cases k
  · exact decVec_eB_inl _ _ _ _ x
  · show decVec _ _ (v6G p (d i) _ w O U Ψ) (tB _ _ _ d _ (eB _ _ _ d _ (.inl x))) = _
    rw [v6G, decVec_tB _ _ _ _ (hO 0), decVec_eB_inl]
    rfl
  · show decVec _ _ (v6G p (d i) _ w O U Ψ)
      (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inl x)))) = _
    rw [v6G, decVec_tB _ _ _ _ (hO 0), decVec_tB _ _ _ _ (hO 1), decVec_eB_inl]
    rfl

/-- **The contraction parts of a listed vector.** -/
theorem obM_v6G (k : Fin 3) :
    obM d i (decVec (decFp p) (shapeDim d (sh6G i))
        (v6G p (d i) (d (GroupIso.W9Deep.othJ i)) w O U Ψ)) k =
      Matrix.of fun (y1 : Fin (d (GroupIso.W9Deep.othJ i)))
        (y2 : Fin (d (GroupIso.W9Deep.othL i))) =>
        decFp p ((O k).getD (y2 + d (GroupIso.W9Deep.othL i) * y1) []) := by
  ext y1 y2
  simp only [obM, Matrix.of_apply]
  fin_cases k
  · exact decVec_eB_inr _ _ _ _ (hO 0) y1 y2
  · show decVec _ _ (v6G p (d i) _ w O U Ψ) (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2)))) = _
    rw [v6G, decVec_tB _ _ _ _ (hO 0), decVec_eB_inr _ _ _ _ (hO 1)]
    rfl
  · show decVec _ _ (v6G p (d i) _ w O U Ψ)
      (tB _ _ _ d _ (tB _ _ _ d _ (eB _ _ _ d _ (.inr (y1, y2))))) = _
    rw [v6G, decVec_tB _ _ _ _ (hO 0), decVec_tB _ _ _ _ (hO 1), decVec_eB_inr _ _ _ _ (hO 2)]
    rfl

theorem tG_v6G (t : Fin (shapeDim d (shU3 (GroupIso.W9Deep.othJ i)))) :
    decVec (decFp p) (shapeDim d (sh6G i)) (v6G p (d i) (d (GroupIso.W9Deep.othJ i)) w O U Ψ)
        (tG d i t) =
      decVec (decFp p) (shapeDim d (shU3 (GroupIso.W9Deep.othJ i)))
        (vU3 p (d (GroupIso.W9Deep.othJ i)) U Ψ) t := by
  show decVec _ _ (v6G p (d i) _ w O U Ψ) (tB _ _ _ d _ (tB _ _ _ d _ (tB _ _ _ d _ t))) = _
  rw [v6G, decVec_tB _ _ _ _ (hO 0), decVec_tB _ _ _ _ (hO 1), decVec_tB _ _ _ _ (hO 2)]

/-- **The vectors `u` of a listed vector.** -/
theorem obU_v6G (k : Fin 3) :
    obU d i (decVec (decFp p) (shapeDim d (sh6G i))
        (v6G p (d i) (d (GroupIso.W9Deep.othJ i)) w O U Ψ)) k =
      decVec (decFp p) (d (GroupIso.W9Deep.othJ i)) (U k) := by
  funext x
  simp only [obU]
  rw [tG_v6G w O U Ψ hO]
  fin_cases k
  · exact decVec_eU_inl _ _ _ _ x
  · show decVec _ _ (vU3 p _ U Ψ) (tU _ d _ (eU _ d _ (.inl x))) = _
    rw [vU3, decVec_tU, decVec_eU_inl]
    rfl
  · show decVec _ _ (vU3 p _ U Ψ) (tU _ d _ (tU _ d _ (eU _ d _ (.inl x)))) = _
    rw [vU3, decVec_tU, decVec_tU, decVec_eU_inl]
    rfl

/-- **The functionals `ψ` of a listed vector.** -/
theorem obP_v6G (k : Fin 3) :
    obP d i (decVec (decFp p) (shapeDim d (sh6G i))
        (v6G p (d i) (d (GroupIso.W9Deep.othJ i)) w O U Ψ)) k =
      decVec (decFp p) (d (GroupIso.W9Deep.othJ i)) (Ψ k) := by
  funext x
  simp only [obP]
  rw [tG_v6G w O U Ψ hO]
  fin_cases k
  · exact decVec_eU_inr _ _ _ _ x
  · show decVec _ _ (vU3 p _ U Ψ) (tU _ d _ (eU _ d _ (.inr x))) = _
    rw [vU3, decVec_tU, decVec_eU_inr]
    rfl
  · show decVec _ _ (vU3 p _ U Ψ) (tU _ d _ (tU _ d _ (eU _ d _ (.inr x)))) = _
    rw [vU3, decVec_tU, decVec_tU, decVec_eU_inr]
    rfl

end Listed

end GroupIso.W21PGL
