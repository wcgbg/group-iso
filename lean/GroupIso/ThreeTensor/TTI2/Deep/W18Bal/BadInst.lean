import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadCoord
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.ZCall

/-!
# The bad-tuple family: the degree-2 comparison of the observations

The degree-2 comparison of the bad-tuple family of `tensor:affine-reduction` ("Fix this source tuple and enumerate its possible images in `H`. [...] match the
complete operator tuple under `H_0`, modulo its scalar projection subspaces. [...] Compare `ε(x)`
with `ε(α_{r^{-1}}(y))`. This is a degree-2 comparison: fixing the contracted arguments leaves two
active factors; the invariant scalar subspaces are its explicit relations. Pairing translations
map into those relations, so the induced observation action is linear"), in the balanced one-pair
pattern with unpaired argument `i` (`j`, `l` the paired arguments).

For a source triple `S = (ξ₁, ξ₂, ξ₃)` of marks and a candidate image `S'`, the instance
`instB C I i S S'` of `quadratic:evaluation-problem` has the group, the modules and the matrices of
the call, the module `(V_i^* ⊕ (V_j ⊗ V_l))^3`, the subspace `P` of the invariant scalar pairings
`𝕂 N₀` in the contraction part of each copy (`pB3`), no translations, source
`((ξₖ, T_x(ξₖ)))ₖ` and target `((ξ'ₖ, T_y(ξ'ₖ)))ₖ`. One comparison per candidate image gives the
mark transporter followed by the comparison of the observations of the paper (the same cosets).

* `mem_PspB_iff`: `P` is the space of vectors with zero marks and contraction parts in the
  invariant pairings `𝕂 N₀ = W16Jz.pairSp`;
* `validB`: the instance is valid for every catalogue constant and threshold;
* `transB_iff`: its transporter is the set of `h ∈ H` with `ρ_i(h)^{-ᵀ} ξₖ = ξ'ₖ` and
  `ρ_j(h) T_x(ξₖ) ρ_l(h)ᵀ - T_y(ξ'ₖ) ∈ 𝕂 N₀` (`MapB`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix
open GroupIso.W17Bal
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.W11DeepT (vec2 zeroV cat0)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (pairSp commSub)
open GroupIso.GroupIsoSec.ModAlg (getD_map_range)

/-! ### The invariant pairings are invariant -/

section Pair

variable {K : Type*} [Field K] {G : Type*} [Group G] {a b : ℕ} {D : Subgroup G}
  {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {N₀ : Matrix (Fin a) (Fin b) K}

/-- **The invariant pairings are preserved by the action** `X ↦ A(h) X B(h)ᵀ`. -/
theorem pair_act (hS : Setting D A B N₀) (h : G) {X : Matrix (Fin a) (Fin b) K}
    (hX : X ∈ pairSp D A B) : A h * X * (B h)ᵀ ∈ pairSp D A B := by
  obtain ⟨s, hs, rfl⟩ := exists_scalar hS hX
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  have e2 : A h * (s * N₀) * (B h)ᵀ = A h * s * A h⁻¹ * κ * N₀ := by
    rw [Matrix.mul_assoc (A h * s * A h⁻¹) κ N₀, ← e]
    calc A h * (s * N₀) * (B h)ᵀ = A h * s * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
          rw [GroupIso.W16Jz.inv_mul_hom, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e2]
  exact GroupIso.W16Jz.mul_mem_pair hS.mem ((commSub D A).mul_mem (conj_mem_comm hS h hs) hκ)

/-- **The invariant pairings are preserved exactly**: `A(h) X B(h)ᵀ` is one iff `X` is. -/
theorem pair_act_iff (hS : Setting D A B N₀) (h : G) (X : Matrix (Fin a) (Fin b) K) :
    A h * X * (B h)ᵀ ∈ pairSp D A B ↔ X ∈ pairSp D A B := by
  refine ⟨fun hX => ?_, pair_act hS h⟩
  have := pair_act hS h⁻¹ hX
  have hB : (B h)ᵀ * (B h⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, GroupIso.W16Jz.inv_mul_hom, Matrix.transpose_one]
  rwa [show A h⁻¹ * (A h * X * (B h)ᵀ) * (B h⁻¹)ᵀ = (A h⁻¹ * A h) * X * ((B h)ᵀ * (B h⁻¹)ᵀ) by
    simp only [Matrix.mul_assoc], GroupIso.W16Jz.inv_mul_hom, hB, Matrix.one_mul,
    Matrix.mul_one] at this

end Pair

/-! ### The instance -/

section Inst

variable (C : ℕ) (I : QTMTInst) (i : ℕ)

/-- **The listed contraction** `T_t(ξ)` of the listed tensor `t` at the mark `ξ`, as a listed vector
of `V_j ⊗ V_l`. -/
noncomputable def obsL (t ξ : FVec) : FVec :=
  flatM I.field.p (I.d (othJ i)) (I.d (othL i)) (resI C I i ξ t [])

/-- The listed vector `((ξₖ, T_t(ξₖ)))ₖ` of the observation module. -/
noncomputable def xB3 (t : FVec) (S : FVec × FVec × FVec) : FVec :=
  vB3 I.field.p (I.d i) ![S.1, S.2.1, S.2.2] ![obsL C I i t S.1, obsL C I i t S.2.1, obsL C I i t S.2.2]

/-- The listed vector `-c N₀` of `V_j ⊗ V_l`. -/
noncomputable def pzL (c : FMat) : FVec :=
  flatM I.field.p (I.d (othJ i)) (I.d (othL i)) (resI C I i (zeroV (I.d i)) I.x c)

/-- The listed vector with `-c N₀` in the copy `k` and zero elsewhere. -/
noncomputable def pvL (c : FMat) (k : ℕ) : FVec :=
  vB3 I.field.p (I.d i) (fun _ => zeroV (I.d i)) fun k' =>
    if (k' : ℕ) = k then pzL C I i c else zeroV (I.d (othJ i) * I.d (othL i))

/-- **The relations `P`**: the invariant scalar pairings `c N₀`, `c ∈ 𝕂`, in each copy. -/
noncomputable def pB3 : List FVec :=
  (kAll C I i).flatMap fun c => (List.range 3).map fun k => pvL C I i c k

/-- The dimension of the observation module. -/
def dB (I : QTMTInst) (i : ℕ) : ℕ := 3 * (I.d i + I.d (othJ i) * I.d (othL i))

/-- **The degree-2 instance of a triple of marks** (`tensor:affine-reduction`). -/
noncomputable def instB (S S' : FVec × FVec × FVec) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := shB3 i
  P := pB3 C I i
  N := unitRows (dB I i)
  c := I.gens.map fun _ => zeroV (dB I i)
  x := xB3 C I i I.x S
  y := xB3 C I i I.y S'
  budget := I.budget

/-- **The degree-2 instance of a triple of marks with the empty catalogue.** -/
noncomputable def evalB (S S' : FVec × FVec × FVec) : EvalQTMTInst :=
  ⟨instB C I i S S', I.dims.length, cat0⟩

theorem instB_D (S S' : FVec × FVec × FVec) : (instB C I i S S').D = dB I i := by
  show shapeDim I.d (shB3 i) = _
  simp only [shB3, sh1, shapeDim_shB, dB]
  show I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) + (I.d i * 1 + (I.d (othJ i) *
    (I.d (othL i) * 1) + (I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) + 0))))) = _
  ring

end Inst

/-! ### Decoding -/

section Dec

variable {p : ℕ} [Fact p.Prime]

theorem length_obsL (C : ℕ) (I : QTMTInst) (i : ℕ) (t ξ : FVec) :
    (obsL C I i t ξ).length = I.d (othJ i) * I.d (othL i) := length_flatM _ _ _ _

theorem length_pzL (C : ℕ) (I : QTMTInst) (i : ℕ) (c : FMat) :
    (pzL C I i c).length = I.d (othJ i) * I.d (othL i) := length_flatM _ _ _ _

theorem length_zeroV (n : ℕ) : (zeroV n).length = n := by simp [zeroV]

theorem decFp_zeroV (n z : ℕ) : decFp p ((zeroV n).getD z []) = 0 := by
  simp only [zeroV]
  by_cases hz : z < n
  · rw [getD_map_range _ _ _ hz]; simp [decFp]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [decFp]

theorem decMat_nilB (m n : ℕ) : decMat (decFp p) m n ([] : FMat) = 0 := by
  ext a b; simp [decMat, decFp]

end Dec

/-! ### The relations -/

section Rel

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hi

/-- The listed contraction decodes to `T_t(ξ)`. -/
theorem obsL_dec (t ξ : FVec) :
    (Matrix.of fun (y1 : Fin (g.1.d (othJ i))) (y2 : Fin (g.1.d (othL i))) =>
        decFp g.1.field.p ((obsL C g.1 i t ξ).getD (y2 + g.1.d (othL i) * y1) [])) =
      con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (decVec (decFp g.1.field.p) (g.1.d i) ξ) := by
  ext y1 y2
  rw [Matrix.of_apply, obsL, decFp_flatM]
  have := decMat_resL (p := g.1.field.p) g.1.d hi (D_eq hg.shape) ξ t ([] : FMat) (n0L C g.1 i)
  rw [resI, this, decMat_nilB, Matrix.zero_mul, sub_zero]

/-- The listed `-c N₀` decodes to `-(c N₀)`. -/
theorem pzL_dec (c : FMat) :
    (Matrix.of fun (y1 : Fin (g.1.d (othJ i))) (y2 : Fin (g.1.d (othL i))) =>
        decFp g.1.field.p ((pzL C g.1 i c).getD (y2 + g.1.d (othL i) * y1) [])) =
      -(decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) := by
  ext y1 y2
  rw [Matrix.of_apply, pzL, decFp_flatM]
  have := decMat_resL (p := g.1.field.p) g.1.d hi (D_eq hg.shape) (zeroV (g.1.d i)) g.1.x c
    (n0L C g.1 i)
  rw [resI, this, GroupIso.W11DeepT.decVec_zeroV, n0L, decMat_matV]
  have h0 : con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x))
      (0 : Fin (g.1.d i) → ZMod g.1.field.p) = 0 := by simp [con]
  rw [h0, zero_sub]

omit hg hi in
/-- The zero listed vector decodes to zero. -/
theorem zeroV_dec (n : ℕ) :
    (Matrix.of fun (y1 : Fin (g.1.d (othJ i))) (y2 : Fin (g.1.d (othL i))) =>
        decFp g.1.field.p ((zeroV n).getD (y2 + g.1.d (othL i) * y1) [])) = 0 := by
  ext y1 y2; rw [Matrix.of_apply, decFp_zeroV]; rfl

include hC hρ hirr hS

/-- **The relations are the invariant scalar pairings in the contraction parts** (`tensor:affine-reduction`). -/
theorem mem_PspB_iff
    (z : Fin (shapeDim g.1.d (shB3 i)) → ZMod g.1.field.p) :
    z ∈ spanVecs (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pB3 C g.1 i) ↔
      ∀ k, mkB g.1.d i z k = 0 ∧
        mtB g.1.d i z k ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) := by
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  have hlen : ∀ (c : FMat) (k : ℕ) (k' : Fin 3),
      ((fun k' : Fin 3 => if (k' : ℕ) = k then pzL C g.1 i c else
        zeroV (g.1.d (othJ i) * g.1.d (othL i))) k').length = g.1.d (othJ i) * g.1.d (othL i) := by
    intro c k k'
    dsimp only
    split_ifs
    · exact length_pzL _ _ _ _
    · exact length_zeroV _
  -- the decoded relation vectors
  have hmk : ∀ (c : FMat) (k : ℕ) (k' : Fin 3),
      mkB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i c k)) k' = 0 := by
    intro c k k'
    rw [pvL, mkB_vB3 _ _ (hlen c k)]
    exact GroupIso.W11DeepT.decVec_zeroV _
  have hmt : ∀ (c : FMat) (k : ℕ) (k' : Fin 3),
      mtB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i c k)) k' =
        if (k' : ℕ) = k then -(decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c * N₀)
        else 0 := by
    intro c k k'
    rw [pvL, mtB_vB3 _ _ (hlen c k)]
    split_ifs
    · exact pzL_dec hg hi c
    · exact zeroV_dec _
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      obtain ⟨c, hc, hw'⟩ := List.mem_flatMap.1 hw
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw'
      intro k'
      refine ⟨hmk c k k', ?_⟩
      rw [hmt c k k']
      split_ifs
      · exact Submodule.neg_mem _ (GroupIso.W16Jz.mul_mem_pair hS.mem (kAll_mem hg hC hρ hirr hc))
      · exact Submodule.zero_mem _
    | zero => exact fun k => ⟨rfl, by
        show (Matrix.of fun _ _ => (0 : ZMod g.1.field.p)) ∈ _
        exact Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      intro k
      refine ⟨?_, ?_⟩
      · show (fun t => x _ + y _) = 0
        funext t
        have e1 := congrFun (hx k).1 t
        have e2 := congrFun (hy k).1 t
        simp only [mkB, Pi.zero_apply] at e1 e2 ⊢
        rw [e1, e2, add_zero]
      · have : mtB g.1.d i (x + y) k = mtB g.1.d i x k + mtB g.1.d i y k := by
          ext; rfl
        rw [this]
        exact Submodule.add_mem _ (hx k).2 (hy k).2
    | smul r x _ hx =>
      intro k
      refine ⟨?_, ?_⟩
      · funext t
        have e1 := congrFun (hx k).1 t
        simp only [mkB, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
        rw [e1, mul_zero]
      · have : mtB g.1.d i (r • x) k = r • mtB g.1.d i x k := by
          ext; rfl
        rw [this]
        exact Submodule.smul_mem _ r (hx k).2
  · intro hz
    -- the scalars of the three copies
    have hc : ∀ k : Fin 3, ∃ c ∈ kAll C g.1 i,
        -(decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c * N₀) = mtB g.1.d i z k := by
      intro k
      obtain ⟨s, hs, e⟩ := exists_scalar hS (hz k).2
      obtain ⟨c, hcm, hce⟩ := kAll_complete hg hC hρ hirr hS (Subalgebra.neg_mem (commSub (Dh C g ρ) (ρ (othJ i))) hs)
      exact ⟨c, hcm, by rw [hce, e, Matrix.neg_mul, neg_neg]⟩
    choose c hcm hce using hc
    have hsum : z = decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 0) 0) +
        (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 1) 1) +
          decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 2) 2)) := by
      refine vecB3_ext fun k => ⟨?_, ?_⟩
      · have : mkB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
            (pvL C g.1 i (c 0) 0) + (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
              (pvL C g.1 i (c 1) 1) + decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
                (pvL C g.1 i (c 2) 2))) k =
            mkB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 0) 0)) k +
              (mkB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 1) 1)) k +
                mkB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 2) 2)) k) := rfl
        rw [this, hmk, hmk, hmk, (hz k).1]
        simp
      · have : mtB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
            (pvL C g.1 i (c 0) 0) + (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
              (pvL C g.1 i (c 1) 1) + decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
                (pvL C g.1 i (c 2) 2))) k =
            mtB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 0) 0)) k +
              (mtB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 1) 1)) k +
                mtB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c 2) 2)) k) := by ext; rfl
        rw [this, hmt, hmt, hmt]
        fin_cases k <;> simp [hce]
    rw [hsum]
    have hm : ∀ k : Fin 3, decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pvL C g.1 i (c k) k) ∈
        spanVecs (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (pB3 C g.1 i) := fun k =>
      Submodule.subset_span ⟨_, List.mem_flatMap.2 ⟨c k, hcm k,
        List.mem_map.2 ⟨k, List.mem_range.2 k.2, rfl⟩⟩, rfl⟩
    exact Submodule.add_mem _ (hm 0) (Submodule.add_mem _ (hm 1) (hm 2))

end Rel

end GroupIso.W18Bal
