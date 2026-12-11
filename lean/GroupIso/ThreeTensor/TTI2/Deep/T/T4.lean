import GroupIso.ThreeTensor.TTI2.Deep.T.T1
import GroupIso.ThreeTensor.TTI2.Deep.T.Canon
import GroupIso.ThreeTensor.TTI2.Deep.T.SubTr
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Math

/-!
# Step T4: matching a canonical subspace

Step T4 of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`) and `tensor:zero-block-reduction`
(`tensor:T4-proof`), on an ordinary comparison `C(gH; A; Z, ρ; Z; 0; T, T')` whose
contractions have small rank. The contraction `C_v(F)` (`W11DeepT.contr`, a `d₁ × d₂` matrix)
is read as a map `F_p^{d₂} → F_p^{d₁}`; an element `h` of `H` acts on it by
`C ↦ ρ₁(h) C ρ₂(h)^T` (`tensor:ordinary-contraction`). For `F ∈ {T, T'}`:

* `𝓛_F = {C_v(F) : v ∈ A₁}` (`contrS`), spanned by the contractions at the unit vectors (`cMs`);
* the canonical pair `(X, E)` of `tensor:g7-canonical-boundary`: `X ≤ F_p^{d₂}`
  the smallest minimizer of `b_𝓛` (`xB`, computed by `W12T.canon` on the square matrices
  `ι C_a π` of size `d₂ + d₁`, `padM`) and `E = 𝓛(X) ≤ F_p^{d₁}` (`eB`);
* if `X` is proper (`X^⊥ ≠ 0`, `xPerp`), the subspace `X^⊥ ≤ V₂` is matched to `X'^⊥` (`X` lives in
  the dual of `V₂`, and `(ρ₂(h)^{-T} X)^⊥ = ρ₂(h) X^⊥`); otherwise `E ≤ V₁` is matched to `E'`;
  both by `transport:frames` (`W12T.subTr`).

The answer of the match is emptiness or one coset `u K` with `K` the stabilizer of the matched
subspace (`t4With`). Correctness (`t4_spec`): by covariance of contraction and canonicity, every
tensor solution matches the subspaces, so the coset covers the transporter; under the rank
bound `4 rank C_v(T) < min(d₁, d₂)` the matched subspace is nonzero and proper (`tensor:zero-block-reduction`), so with `V₁`, `V₂` irreducible its stabilizer is a proper subgroup, of at most half
the order on the original spaces when the action on `V₁`, `V₂` is determined by the action on the
original spaces (`ArgFactorAt`).

The paper's rank hypothesis is `rank C_v ≤ min(dim A₂, dim A₃)/32` (`tensor:T5`); the weaker
`4 rank C_v < min(d₁, d₂)` suffices here, since the canonical pair has
`codim X + dim E ≤ 4 max rank` (`ThreeTensor.tensor_g7_canonical_boundary`).
-/

namespace GroupIso.W12T

open Matrix Module
open GroupIso.ThreeTensor (img bnum IsSmallestMin conjMap)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt grp tr pOf instM compress compress_spec permsOK_of_forall₂
  closure_eq_genGroup)
open GroupIso.Deg2.Alg2.FpA (elt vel unitV dotP getD_map_range)
open GroupIso.ThreeTensor.W3Deep (imgCard origCard origRep)
open GroupIso.W11DeepT (Ordinary TCore CoreOK CoverOK cM decMat_cM contr contr_add_left contr_zero_left
  actA actC contr_actA inv_rho trans_root two_mul_imgCard_le)
open GroupIso.W5Deep (sgT sgT_ok)

/-! ### The algorithm -/

/-- The contractions of the listed tensor `T` at the unit vectors of `A₁`. -/
def cMs (p d0 d1 d2 : ℕ) (T : FVec) : List FMat :=
  (List.range d0).map fun a => cM p d0 d1 d2 (unitV d0 a) T

/-- A `d₁ × d₂` matrix as the `n × n` matrix `ι C π` (`n = d₂ + d₁`): the entry `(i, j)` is
`C_{ij}` for `i < d₁`, `j < d₂`, and `0` otherwise. -/
def padM (n d1 d2 : ℕ) (C : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    [if i < d1 && j < d2 then elt C i j else 0]

/-- The product of a `d₁ × d₂` matrix and a vector of length `d₂`. -/
def mvR (p d1 d2 : ℕ) (C : FMat) (x : FVec) : FVec :=
  (List.range d1).map fun i => [dotP p d2 (C.getD i []) x]

/-- **The subspace `X`** of the canonical pair of the contractions of `T`: the first `d₂`
coordinates of the canonical subspace of the padded space, computed by `can`. -/
noncomputable def xB (can : ℕ × ℕ × ℕ × List FMat → List FVec) (I : QTMTInst) (T : FVec) :
    List FVec :=
  (can (I.field.p, I.d 2 + I.d 1, I.budget,
    (cMs I.field.p (I.d 0) (I.d 1) (I.d 2) T).map (padM (I.d 2 + I.d 1) (I.d 1) (I.d 2)))).map
      (List.take (I.d 2))

/-- A basis of `X^⊥ ≤ V₂`. -/
noncomputable def xPerp (p d2 : ℕ) (X : List FVec) : List FVec := FpLA.kernel p X.length d2 X

/-- Vectors spanning **`E = 𝓛(X)`**. -/
def eB (p d1 d2 : ℕ) (Cs : List FMat) (X : List FVec) : List FVec :=
  Cs.flatMap fun C => X.map (mvR p d1 d2 C)

/-- The outcome of a subspace match: emptiness, or the coset `u K` with a succinct generating set
of `K`. -/
noncomputable def coreOf (m : ℕ) (a : TransOut) : TCore :=
  a.elim (some none, [], []) fun r => (none, [r.1], compress sgT m r.2)

/-- **Step T4** (`tensor:tensor-reductions`): the match of the canonical subspaces, for an algorithm
`can` of the canonical subspace and an algorithm `fr` of `transport:frames`. -/
noncomputable def t4With (can : ℕ × ℕ × ℕ × List FMat → List FVec) (fr : FramesInst → TransOut)
    (f : CallSt) : TCore :=
  if (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x)).isEmpty then
    coreOf f.1.m (subTr fr f.1 1
      (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x)
        (xB can f.1 f.1.x))
      (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y)
        (xB can f.1 f.1.y)))
  else
    coreOf f.1.m (subTr fr f.1 2 (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x))
      (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.y)))

/-! ### The space of contractions -/

section Contr

variable {K : Type*} [Field K] (d : ℕ → ℕ)

theorem contr_smul_left (c : K) (v : Fin (d 0) → K) (T : Fin (shapeDim d rootShape) → K) :
    contr d (c • v) T = c • contr d v T := by
  ext b e
  simp [contr, Finset.mul_sum, mul_assoc]

/-- Contraction as a linear map `v ↦ C_v(T) : F^{d₂} → F^{d₁}`. -/
noncomputable def contrL (T : Fin (shapeDim d rootShape) → K) :
    (Fin (d 0) → K) →ₗ[K] ((Fin (d 2) → K) →ₗ[K] (Fin (d 1) → K)) where
  toFun v := Matrix.toLin' (contr d v T)
  map_add' v w := by rw [contr_add_left, map_add]
  map_smul' c v := by rw [contr_smul_left, map_smul]; rfl

/-- **The space of contractions** `𝓛_T = {C_v(T) : v ∈ A₁}` (`tensor:T5`). -/
noncomputable def contrS (T : Fin (shapeDim d rootShape) → K) :
    Submodule K ((Fin (d 2) → K) →ₗ[K] (Fin (d 1) → K)) :=
  LinearMap.range (contrL d T)

theorem contrS_eq_span (T : Fin (shapeDim d rootShape) → K) :
    contrS d T = Submodule.span K
      (Set.range fun a : Fin (d 0) => Matrix.toLin' (contr d (Pi.single a 1) T)) := by
  rw [contrS, LinearMap.range_eq_map, ← (Pi.basisFun K (Fin (d 0))).span_eq, Submodule.map_span,
    ← Set.range_comp]
  congr 1
  ext a
  simp [contrL]

theorem rank_le_of_mem_contrS {T : Fin (shapeDim d rootShape) → K}
    {B : (Fin (d 2) → K) →ₗ[K] (Fin (d 1) → K)} (hB : B ∈ contrS d T) :
    ∃ v, finrank K (LinearMap.range B) = (contr d v T).rank := by
  obtain ⟨v, rfl⟩ := hB
  exact ⟨v, rfl⟩

end Contr

theorem matEquiv_apply {K : Type*} [CommRing K] {n : ℕ} (A A' : Matrix (Fin n) (Fin n) K)
    (h1 : A * A' = 1) (h2 : A' * A = 1) (x : Fin n → K) : matEquiv A A' h1 h2 x = A *ᵥ x := rfl

theorem matEquiv_symm_apply {K : Type*} [CommRing K] {n : ℕ} (A A' : Matrix (Fin n) (Fin n) K)
    (h1 : A * A' = 1) (h2 : A' * A = 1) (x : Fin n → K) :
    (matEquiv A A' h1 h2).symm x = A' *ᵥ x := rfl

section Cov

variable {p : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {G : Type*} [Group G]
  (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (h : G)

/-- `s = ρ₂(h)^{-T}` on `F_p^{d₂}`, the dual of `V₂`. -/
noncomputable def sEq : (Fin (d 2) → ZMod p) ≃ₗ[ZMod p] (Fin (d 2) → ZMod p) :=
  matEquiv (ρ 2 h⁻¹)ᵀ (ρ 2 h)ᵀ
    (by rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one])
    (by rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one])

/-- `t = ρ₁(h)` on `V₁`. -/
noncomputable def tEq : (Fin (d 1) → ZMod p) ≃ₗ[ZMod p] (Fin (d 1) → ZMod p) :=
  matEquiv (ρ 1 h) (ρ 1 h⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
    (by rw [← map_mul, inv_mul_cancel, map_one])

theorem actA_mul_eq (w : Fin (d 0) → ZMod p) : w = actA ρ h (actA ρ h⁻¹ w) := by
  rw [← GroupIso.W11DeepT.actA_mul, mul_inv_cancel, GroupIso.W11DeepT.actA_one]

theorem conjMap_toLin' (C : Matrix (Fin (d 1)) (Fin (d 2)) (ZMod p)) :
    conjMap (sEq ρ h) (tEq ρ h) (Matrix.toLin' C) = Matrix.toLin' (actC ρ h C) := by
  refine LinearMap.ext fun x => ?_
  rw [GroupIso.ThreeTensor.conjMap_apply]
  simp only [sEq, tEq, matEquiv_apply, matEquiv_symm_apply, Matrix.toLin'_apply, actC,
    mulVec_mulVec, Matrix.mul_assoc]

/-- **Covariance of the space of contractions** (`tensor:ordinary-contraction`): if `h` maps `T` to `T'`, then
`𝓛_{T'} = t 𝓛_T s⁻¹` with `t = ρ₁(h)` and `s⁻¹ = ρ₂(h)^T`. -/
theorem contrS_cov {T T' : Fin (shapeDim d rootShape) → ZMod p}
    (hT : shapeMat p d (fun i => ρ i h) rootShape *ᵥ T = T') :
    contrS d T' = (contrS d T).map (conjMap (sEq ρ h) (tEq ρ h)) := by
  ext B
  simp only [contrS, LinearMap.mem_range, Submodule.mem_map, contrL, LinearMap.coe_mk,
    AddHom.coe_mk]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨actA ρ h⁻¹ w, rfl⟩, ?_⟩
    rw [conjMap_toLin', ← contr_actA ρ h hT, ← actA_mul_eq ρ h w]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨actA ρ h v, by rw [conjMap_toLin', contr_actA ρ h hT]⟩

end Cov


/-! ### Decoding -/

section Dec

variable {p : ℕ} [Fact p.Prime]

/-- `F^{d₂ + d₁} → F^{d₂}`, the first `d₂` coordinates. -/
def πL (d2 d1 : ℕ) : (Fin (d2 + d1) → ZMod p) →ₗ[ZMod p] (Fin d2 → ZMod p) where
  toFun x j := x (Fin.castAdd d1 j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `F^{d₁} → F^{d₂ + d₁}`, the first `d₁` coordinates. -/
def ιL (d2 d1 : ℕ) : (Fin d1 → ZMod p) →ₗ[ZMod p] (Fin (d2 + d1) → ZMod p) where
  toFun y i := if h : (i : ℕ) < d1 then y ⟨i, h⟩ else 0
  map_add' y z := by funext i; by_cases h : (i : ℕ) < d1 <;> simp [h]
  map_smul' c y := by funext i; by_cases h : (i : ℕ) < d1 <;> simp [h]

theorem πL_surjective (d2 d1 : ℕ) : Function.Surjective (πL (p := p) d2 d1) := by
  intro y
  refine ⟨fun i => if h : (i : ℕ) < d2 then y ⟨i, h⟩ else 0, ?_⟩
  funext j
  simp [πL]

theorem ιL_injective (d2 d1 : ℕ) : Function.Injective (ιL (p := p) d2 d1) := by
  intro y z h
  funext j
  have := congrFun h ⟨j, by omega⟩
  simpa [ιL, j.2] using this

/-- **The padded matrix is `ι C π`.** -/
theorem toLin'_padM (d2 d1 : ℕ) (C : FMat) :
    Matrix.toLin' (decMat (decFp p) (d2 + d1) (d2 + d1) (padM (d2 + d1) d1 d2 C)) =
      ιL d2 d1 ∘ₗ Matrix.toLin' (decMat (decFp p) d1 d2 C) ∘ₗ πL d2 d1 := by
  refine LinearMap.ext fun x => ?_
  funext i
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, ιL, πL, LinearMap.coe_mk, AddHom.coe_mk,
    mulVec, dotProduct, decMat, padM]
  rw [getD_map_range _ _ i.2, Fin.sum_univ_add]
  have h2 : ∀ j : Fin d1, decFp p
      ((((List.range (d2 + d1)).map fun j => [if (i : ℕ) < d1 && j < d2 then elt C i j else 0]).getD
        (Fin.natAdd d2 j) [])) = 0 := by
    intro j
    rw [getD_map_range _ _ (Fin.natAdd d2 j).2]
    simp [decFp]
  simp only [h2, zero_mul, Finset.sum_const_zero, add_zero]
  by_cases hi : (i : ℕ) < d1
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getD_map_range _ _ (Fin.castAdd d1 j).2]
    simp [decFp, elt]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [getD_map_range _ _ (Fin.castAdd d1 j).2]
    simp [decFp]

/-- The decoded contractions at the unit vectors. -/
theorem decMat_cMs (d : ℕ → ℕ) (T : FVec) :
    {M | ∃ C ∈ cMs p (d 0) (d 1) (d 2) T, decMat (decFp p) (d 1) (d 2) C = M} =
      Set.range fun a : Fin (d 0) =>
        contr d (Pi.single a 1) (decVec (decFp p) (shapeDim d rootShape) T) := by
  ext M
  simp only [cMs, List.mem_map, List.mem_range, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [decMat_cM, GroupIso.Deg2.Alg2.FpA.decVec_unitV _ _ ha]
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨a, a.2, rfl⟩, ?_⟩
    rw [decMat_cM, GroupIso.Deg2.Alg2.FpA.decVec_unitV _ _ a.2]

omit [Fact p.Prime] in
theorem decVec_take (n d2 : ℕ) (v : FVec) (h : d2 ≤ n) :
    decVec (decFp p) d2 (v.take d2) = fun j => decVec (decFp p) n v (Fin.castLE h j) := by
  funext j
  simp only [decVec, List.getD_eq_getElem?_getD, List.getElem?_take, j.2, ite_true, Fin.val_castLE]

theorem spanVecs_take (d2 d1 : ℕ) (out : List FVec) :
    spanVecs (decFp p) d2 (out.map (List.take d2)) =
      (spanVecs (decFp p) (d2 + d1) out).map (πL d2 d1) := by
  rw [spanVecs, spanVecs, Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [decVec_take (d2 + d1) d2 v (by omega)]
    rfl
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [decVec_take (d2 + d1) d2 v (by omega)]
    rfl

/-- **The padded space is `ι 𝓛_T π`.** -/
theorem matS_padM (d : ℕ → ℕ) (T : FVec) :
    matS (decSet p (d 2 + d 1) ((cMs p (d 0) (d 1) (d 2) T).map (padM (d 2 + d 1) (d 1) (d 2)))) =
      postS (compS (contrS d (decVec (decFp p) (shapeDim d rootShape) T)) (πL (d 2) (d 1)))
        (ιL (d 2) (d 1)) := by
  set F := (LinearMap.llcomp (ZMod p) (Fin (d 2 + d 1) → ZMod p) (Fin (d 1) → ZMod p) _
    (ιL (d 2) (d 1))).comp (LinearMap.lcomp (ZMod p) (Fin (d 1) → ZMod p) (πL (d 2) (d 1)))
  have hpost : postS (compS (contrS d (decVec (decFp p) (shapeDim d rootShape) T)) (πL (d 2) (d 1)))
      (ιL (d 2) (d 1)) = (contrS d (decVec (decFp p) (shapeDim d rootShape) T)).map F := by
    rw [postS, compS, Submodule.map_comp]
  rw [hpost, contrS_eq_span, Submodule.map_span, matS]
  congr 1
  ext A
  simp only [Set.mem_image, decSet, Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨_, ⟨C, hC, rfl⟩, rfl⟩, rfl⟩
    have hC' : decMat (decFp p) (d 1) (d 2) C ∈ {M | ∃ C ∈ cMs p (d 0) (d 1) (d 2) T,
        decMat (decFp p) (d 1) (d 2) C = M} := ⟨C, hC, rfl⟩
    rw [decMat_cMs] at hC'
    obtain ⟨a, ha⟩ := hC'
    refine ⟨_, ⟨a, rfl⟩, ?_⟩
    rw [toLin'_padM, ← ha]
    rfl
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    have ha : contr d (Pi.single a 1) (decVec (decFp p) (shapeDim d rootShape) T) ∈
        {M | ∃ C ∈ cMs p (d 0) (d 1) (d 2) T, decMat (decFp p) (d 1) (d 2) C = M} := by
      rw [decMat_cMs]; exact ⟨a, rfl⟩
    obtain ⟨C, hC, hCe⟩ := ha
    refine ⟨_, ⟨_, ⟨C, hC, rfl⟩, rfl⟩, ?_⟩
    rw [toLin'_padM, hCe]
    rfl

/-- **`X` is the canonical subspace of `𝓛_T`** (`tensor:g7-canonical-boundary`),
for an algorithm `can` of the canonical subspace and `p^{d₁ + d₂} ≤ budget`. -/
theorem xB_spec {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ∀ (q n budget : ℕ) (Ms : List FMat) [Fact q.Prime], q ^ n ≤ budget →
      IsSmallestMin (matS (decSet q n Ms)) (spanVecs (decFp q) n (can (q, n, budget, Ms))))
    {I : QTMTInst} (hp : I.field.p = p) (hb : p ^ (I.d 2 + I.d 1) ≤ I.budget) (T : FVec) :
    IsSmallestMin (contrS I.d (decVec (decFp p) (shapeDim I.d rootShape) T))
      (spanVecs (decFp p) (I.d 2) (xB can I T)) := by
  subst hp
  have h := hcan _ _ _ ((cMs I.field.p (I.d 0) (I.d 1) (I.d 2) T).map
    (padM (I.d 2 + I.d 1) (I.d 1) (I.d 2))) hb
  rw [matS_padM, isSmallestMin_post (ιL_injective _ _)] at h
  have h2 := isSmallestMin_comp_surj (πL_surjective _ _) h
  rw [xB, spanVecs_take (I.d 2) (I.d 1)]
  exact h2

/-- The product of a `d₁ × d₂` matrix and a vector, decoded. -/
theorem decVec_mvR (d1 d2 : ℕ) (C : FMat) (x : FVec) :
    decVec (decFp p) d1 (mvR p d1 d2 C x) = decMat (decFp p) d1 d2 C *ᵥ decVec (decFp p) d2 x := by
  funext i
  simp only [decVec, mvR, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ i.2, GroupIso.Deg2.Alg2.FpA.decFp_singleton,
    GroupIso.Deg2.Alg2.FpA.cast_dotP]
  rfl

/-- **`E = 𝓛_T(X)`.** -/
theorem eB_spec (d : ℕ → ℕ) (T : FVec) (X : List FVec) :
    spanVecs (decFp p) (d 1) (eB p (d 1) (d 2) (cMs p (d 0) (d 1) (d 2) T) X) =
      img (contrS d (decVec (decFp p) (shapeDim d rootShape) T)) (spanVecs (decFp p) (d 2) X) := by
  have hL : contrS d (decVec (decFp p) (shapeDim d rootShape) T) =
      matS {M | ∃ C ∈ cMs p (d 0) (d 1) (d 2) T, decMat (decFp p) (d 1) (d 2) C = M} := by
    rw [contrS_eq_span, decMat_cMs, matS, ← Set.range_comp]
    rfl
  rw [hL, spanVecs, spanVecs, img_matS]
  congr 1
  ext w
  simp only [eB, List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨C, hC, x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, _, ⟨x, hx, rfl⟩, (decVec_mvR _ _ C x).symm⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨C, hC, x, hx, rfl⟩, decVec_mvR _ _ C x⟩

/-- **`X^⊥`.** -/
theorem xPerp_spec (d2 : ℕ) (X : List FVec) :
    spanVecs (decFp p) d2 (xPerp p d2 X) = perp (spanVecs (decFp p) d2 X) := by
  ext y
  rw [xPerp, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_perp]
  constructor
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have := congrFun h ⟨i, hi⟩
      rwa [mulVec_rows] at this
    | zero => exact zero_dotProduct _
    | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  · intro h
    funext i
    rw [mulVec_rows]
    exact h _ (Submodule.subset_span ⟨_, List.getElem_mem i.2, rfl⟩)

theorem isEmpty_xPerp (d2 : ℕ) (X : List FVec) :
    (xPerp p d2 X).isEmpty = true ↔ perp (spanVecs (decFp p) d2 X) = ⊥ := by
  rw [← xPerp_spec, List.isEmpty_iff]
  constructor
  · intro h; rw [h]; simp [spanVecs]
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hli := FpLA.kernel_linearIndependent (p := p) X.length d2 X
    have hz := hli.ne_zero ⟨i, hi⟩
    apply hz
    have : decVec (decFp p) d2 (xPerp p d2 X)[i] ∈ spanVecs (decFp p) d2 (xPerp p d2 X) :=
      Submodule.subset_span ⟨_, List.getElem_mem hi, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this

end Dec

/-! ### The outcome of a subspace match -/

/-- **The action on the argument `k` is determined by the action on the original spaces**
(`tensor:state`; `W11DeepT.ArgFactor` for the argument `k`). -/
def ArgFactorAt (R : TRoot) (f : CallSt) (k : ℕ) : Prop :=
  ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ σ τ : grp f R.m,
    origRep R f σ = origRep R f τ → ρ k σ = ρ k τ

section Core

variable {R : TRoot} {f : CallSt}

/-- **A subspace match gives a correct outcome** (`tensor:tensor-reductions`, `tensor:T4-proof`): if the answer
`a` is the transporter of a subspace `W` of the argument `k` to `W'`, every tensor solution
transports `W` to `W'`, some element of `H` moves `W`, and the action on the argument `k` is
determined by the action on the original spaces, then `coreOf m a` is a correct outcome:
emptiness is the transporter, and otherwise the coset `u K` covers it with `K = Stab_H(W)` of at
most half the order on the original spaces. -/
theorem coreOf_ok (hf : TInv R f) {k : ℕ} (hfac : ArgFactorAt R f k)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ)
    {W W' : Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f))} {a : TransOut}
    (ha : TransOutSpec f.1.H {σ | ∃ h : f.1.H, h.1 = σ ∧ W.map (Matrix.toLin' (ρ k h)) = W'} a)
    (hcov : ∀ g ∈ tr f f.1.m, ∃ h : f.1.H, h.1 = g ∧ W.map (Matrix.toLin' (ρ k h)) = W')
    (hprop : ∃ σ : f.1.H, W.map (Matrix.toLin' (ρ k σ)) ≠ W) :
    CoreOK R f (coreOf f.1.m a) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hmL : R.m ≤ R.L := hf.m_le
  obtain ⟨Rm, RL⟩ := R
  have hm : f.1.m = Rm := hf.ok.2
  dsimp only at hmL
  subst hm
  -- the action of a product
  have hmap : ∀ g h : f.1.H, W.map (Matrix.toLin' (ρ k (g * h))) =
      (W.map (Matrix.toLin' (ρ k h))).map (Matrix.toLin' (ρ k g)) := by
    intro g h
    rw [← Submodule.map_comp, map_mul, Matrix.toLin'_mul]
  have hinj : ∀ g : f.1.H, Function.Injective (Matrix.toLin' (ρ k g)) := fun g =>
    (matEquiv (ρ k g) (ρ k g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
      (by rw [← map_mul, inv_mul_cancel, map_one])).injective
  rcases a with _ | ⟨u, gs⟩
  · refine ⟨fun a ha' => ?_, fun h => by simp [coreOf] at h, fun h => by simp [coreOf] at h⟩
    simp only [coreOf, Option.elim_none, Option.some.injEq] at ha'
    subst ha'
    refine ⟨fun g _ hg => ?_, fun w gs h => by simp at h⟩
    obtain ⟨h, rfl, hW⟩ := hcov g hg
    exact ha _ h.2 ⟨h, rfl, hW⟩
  · obtain ⟨u', hu', huH, ⟨h0, hh0, hW0⟩, gs', hgs', hgsH, hcl⟩ := ha
    have hgsP : PermsOK f.1.m gs := permsOK_of_forall₂ hgs'
    obtain ⟨hcm, hcg, hcl'⟩ := compress_spec sgT_ok hgsP
    have hcl2 : genGroup f.1.m gs = Subgroup.closure {g | g ∈ gs'} :=
      (closure_eq_genGroup hgs').symm
    -- the group of the coset is the stabilizer of `W`
    have hstab : ∀ τ : f.1.H, τ.1 ∈ genGroup f.1.m (compress sgT f.1.m gs) →
        W.map (Matrix.toLin' (ρ k τ)) = W := by
      intro τ hτ
      rw [hcg, hcl2, hcl] at hτ
      obtain ⟨h1, hh1, hW1⟩ := hτ.2
      have e : h1 = h0 * τ := Subtype.ext (by rw [hh1, ← hh0]; rfl)
      subst e
      rw [hmap] at hW1
      exact Submodule.map_injective_of_injective (hinj h0) (hW1.trans hW0.symm)
    refine ⟨fun a ha' => by simp [coreOf] at ha', fun _ => ?_, fun _ => ?_⟩
    · refine ⟨fun w hw => ?_, fun l hl => hgsP l (hcm l hl), fun l hl σ hσ => ?_,
        le_trans hcl' (Nat.mul_le_mul hmL hmL), fun g hg => ?_⟩
      · simp only [coreOf, Option.elim_some, List.mem_singleton] at hw
        subst hw
        exact ⟨u', hu', huH⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hcm l hl)
        have := List.Forall₂.get hgs' hi (hgs'.length_eq ▸ hi)
        exact (hσ.unique this) ▸ hgsH _ (List.getElem_mem _)
      · obtain ⟨h, rfl, hW⟩ := hcov g hg
        refine ⟨u, by simp [coreOf], u', hu', ?_⟩
        show u'⁻¹ * h.1 ∈ genGroup f.1.m (compress sgT f.1.m gs)
        rw [hcg, hcl2, hcl]
        refine ⟨f.1.H.mul_mem (f.1.H.inv_mem huH) h.2, h, ?_, hW⟩
        group
    · obtain ⟨σ, hσ⟩ := hprop
      refine two_mul_imgCard_le hf.ok _ ⟨σ, fun τ hτ he => ?_⟩
      have e2 := hfac ρ hρ τ σ he
      apply hσ
      convert hstab τ hτ using 3
      exact e2.symm

end Core

/-! ### Correctness -/

section Spec

variable {R : TRoot} {f : CallSt}

/-- A nonzero proper subspace of an irreducible argument is moved by some element of `H`. -/
theorem exists_move [Fact (pOf f).Prime] {k : ℕ} (hirr : IrredArg f k)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) {W : Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f))}
    (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) : ∃ σ : f.1.H, W.map (Matrix.toLin' (ρ k σ)) ≠ W := by
  by_contra hc
  push Not at hc
  rcases hirr ρ hρ W (fun h => (hc h).le) with h | h
  · exact h0 h
  · exact h1 h

/-- A tensor all of whose contractions vanish is zero. -/
theorem eq_zero_of_img_top {p : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {T : Fin (shapeDim d rootShape) → ZMod p}
    (h : img (contrS d T) ⊤ = ⊥) : T = 0 := by
  funext t
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (GroupIso.W4Deep.eG d).surjective t
  have hA : Matrix.toLin' (contr d (Pi.single a 1) T) ∈ contrS d T := ⟨Pi.single a 1, rfl⟩
  have hle : (⊤ : Submodule (ZMod p) (Fin (d 2) → ZMod p)).map
      (Matrix.toLin' (contr d (Pi.single a 1) T)) ≤ img (contrS d T) ⊤ :=
    le_iSup (fun A : contrS d T => (⊤ : Submodule (ZMod p) (Fin (d 2) → ZMod p)).map
      (A : (Fin (d 2) → ZMod p) →ₗ[ZMod p] (Fin (d 1) → ZMod p))) ⟨_, hA⟩
  rw [h] at hle
  have hm : Matrix.toLin' (contr d (Pi.single a 1) T) (Pi.single c 1) = 0 :=
    (Submodule.mem_bot _).1 (hle ⟨_, trivial, rfl⟩)
  have := congrFun hm b
  simp only [Matrix.toLin'_apply, mulVec_single_one, Matrix.col_apply, contr, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  simpa using this

/-- **Step T4 is correct** (`tensor:tensor-reductions`, `tensor:zero-block-reduction`, `tensor:T4-proof`): on an
ordinary comparison satisfying the invariant whose arguments `V₁`, `V₂` (the modules `1`, `2`) are
irreducible with their actions determined by the action on the original spaces, with `T ≠ 0` and
every contraction of `T` of rank `r` with `4 r < min(d₁, d₂)`, the outcome of `t4With` is correct
(`CoreOK`): emptiness is the transporter, and otherwise the coset `u K` covers it, with
`K = Stab_H(X^⊥)` or `Stab_H(E)` of at most half the order on the original spaces. The algorithm
`can` is any algorithm of the canonical subspace (`W12T.canon_spec`) and `fr` any algorithm of
`transport:frames` with `r = 2`, `κ = β = 0`, `c = 1` and threshold constant `C`. -/
theorem t4_spec {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ∀ (q n budget : ℕ) (Ms : List FMat) [Fact q.Prime], q ^ n ≤ budget →
      IsSmallestMin (matS (decSet q n Ms)) (spanVecs (decFp q) n (can (q, n, budget, Ms))))
    {C : ℕ} {fr : FramesInst → TransOut} (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C → J.Spec (fr J))
    (hf : TInv R f) (hord : Ordinary f) (hirr1 : IrredArg f 1) (hirr2 : IrredArg f 2)
    (hfac1 : ArgFactorAt R f 1) (hfac2 : ArgFactorAt R f 2)
    (hx : decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0)
    (hrk : ∀ a : Fin (f.1.d 0) → ZMod (pOf f),
      4 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank < f.1.d 1 ∧
      4 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank <
        f.1.d 2) :
    CoreOK R f (t4With can fr f) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hI : f.1.ValidFp 3 := hf.ok.1
  have hs3 : 3 ≤ f.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hdeg : f.1.field.deg = 1 := by rw [hf.ok.1.2.1]; rfl
  have hbud : pOf f ^ (f.1.d 2 + f.1.d 1) ≤ f.1.budget := by
    have hb := hv.budget
    rw [hdeg, one_mul] at hb
    refine le_trans (Nat.pow_le_pow_right hf.ok.1.1.pos ?_) hb
    have := sum3_le_sum f.1.dims
    simp only [QTMTInst.d]
    omega
  obtain ⟨ρ, hρ⟩ := hv.rep
  set dT := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x with hdT
  set dT' := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y with hdT'
  set X := spanVecs (decFp (pOf f)) (f.1.d 2) (xB can f.1 f.1.x) with hXdef
  set X' := spanVecs (decFp (pOf f)) (f.1.d 2) (xB can f.1 f.1.y) with hX'def
  have hX : IsSmallestMin (contrS f.1.d dT) X := xB_spec hcan rfl hbud f.1.x
  have hX' : IsSmallestMin (contrS f.1.d dT') X' := xB_spec hcan rfl hbud f.1.y
  -- the transporter and the covariance of the canonical pair
  have htr : ∀ g ∈ tr f f.1.m, ∃ h : f.1.H, h.1 = g ∧
      shapeMat (pOf f) f.1.d (fun i => ρ i h) rootShape *ᵥ dT = dT' :=
    fun g hg => (trans_root hv hf.shape hf.P_nil hord hρ g).1 hg
  have hcov : ∀ h : f.1.H, shapeMat (pOf f) f.1.d (fun i => ρ i h) rootShape *ᵥ dT = dT' →
      X' = X.map (Matrix.toLin' (ρ 2 h⁻¹)ᵀ) ∧
        img (contrS f.1.d dT') X' = (img (contrS f.1.d dT) X).map (Matrix.toLin' (ρ 1 h)) := by
    intro h hT
    have hL := contrS_cov ρ h hT
    have h1 := GroupIso.ThreeTensor.isSmallestMin_map (contrS f.1.d dT) (sEq ρ h) (tEq ρ h) hX
    rw [← hL] at h1
    have e : X' = X.map (sEq ρ h : (Fin (f.1.d 2) → ZMod (pOf f)) →ₗ[ZMod (pOf f)] _) :=
      GroupIso.ThreeTensor.IsSmallestMin.unique _ hX' h1
    refine ⟨e, ?_⟩
    rw [e, hL, GroupIso.ThreeTensor.img_map]
    rfl
  -- the bound on the canonical pair
  have hpos := hrk 0
  rw [contr_zero_left, Matrix.rank_zero] at hpos
  set Rr := (min (f.1.d 1) (f.1.d 2) - 1) / 4 with hRr
  have h4R : 4 * Rr < f.1.d 1 ∧ 4 * Rr < f.1.d 2 := by
    have := Nat.mul_div_le (min (f.1.d 1) (f.1.d 2) - 1) 4
    constructor <;> omega
  have hR : ∀ B ∈ contrS f.1.d dT, finrank (ZMod (pOf f)) (LinearMap.range B) ≤ Rr := by
    intro B hB
    obtain ⟨v, hv'⟩ := rank_le_of_mem_contrS f.1.d hB
    rw [hv', hRr, Nat.le_div_iff_mul_le (by norm_num)]
    have := hrk v
    omega
  obtain ⟨U, hU⟩ := GroupIso.ThreeTensor.tensor_g7_canonical_boundary_bound (contrS f.1.d dT) Rr hR
  have hbX : bnum (contrS f.1.d dT) X ≤ 4 * Rr := (hX.1 U).trans hU
  have hT0 : dT ≠ 0 := by
    intro h0
    apply hx
    apply GroupIso.W4Deep.castL_injective (GroupIso.W4Deep.D_root hf.shape)
    rw [map_zero, GroupIso.W11DeepT.castL_decVec hf.shape]
    exact h0
  unfold t4With
  split_ifs with hE
  · -- `X = A₂`: match `E` in `V₁`
    have hXtop : X = ⊤ := (perp_eq_bot_iff X).1 ((isEmpty_xPerp _ _).1 hE)
    have hEe := eB_spec (p := pOf f) f.1.d f.1.x (xB can f.1 f.1.x)
    have hE'e := eB_spec (p := pOf f) f.1.d f.1.y (xB can f.1 f.1.y)
    refine coreOf_ok hf hfac1 hρ (subTr_spec hfr hI (by omega) ρ hρ _ _) ?_ ?_
    · intro g hg
      obtain ⟨h, rfl, hT⟩ := htr g hg
      refine ⟨h, rfl, ?_⟩
      rw [hEe, hE'e, ← hXdef, ← hX'def, (hcov h hT).2]
    · apply exists_move hirr1 hρ
      · rw [hEe, ← hXdef, hXtop]
        intro h0
        exact hT0 (eq_zero_of_img_top h0)
      · intro htop
        rw [hEe, ← hXdef] at htop
        have hb := hbX
        unfold bnum at hb
        rw [htop, hXtop, finrank_top, finrank_top, Module.finrank_fin_fun,
          Module.finrank_fin_fun] at hb
        omega
  · -- `X < A₂`: match `X^⊥` in `V₂`
    have hperp : perp X ≠ ⊥ := fun h => hE ((isEmpty_xPerp _ _).2 h)
    refine coreOf_ok hf hfac2 hρ (subTr_spec hfr hI (by omega) ρ hρ _ _) ?_ ?_
    · intro g hg
      obtain ⟨h, rfl, hT⟩ := htr g hg
      refine ⟨h, rfl, ?_⟩
      rw [xPerp_spec, xPerp_spec, ← hXdef, ← hX'def, (hcov h hT).1]
      exact (perp_map (ρ 2 h) (ρ 2 h⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
        (by rw [← map_mul, inv_mul_cancel, map_one]) X).symm
    · rw [xPerp_spec, ← hXdef]
      refine exists_move hirr2 hρ hperp fun htop => ?_
      have hXbot : X = ⊥ := (perp_eq_top_iff X).1 htop
      have hb := hbX
      unfold bnum at hb
      rw [hXbot, finrank_bot, Module.finrank_fin_fun] at hb
      omega

end Spec

end GroupIso.W12T
