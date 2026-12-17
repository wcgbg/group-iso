import GroupIso.ThreeTensor.TTI2.Deep.T.Inst2
import GroupIso.Deg2.Frames

/-!
# Step T4: transporting a subspace of an argument

Step T4 of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`) matches the canonical subspaces of
the two tensors "by Corollary `transport:frames`" (`transport:frames`, `Deg2.transport_frames`). This
file builds the instance of `transport:frames` for a subspace of one module `V_k` of a call: the
group, the modules and the matrices of the call (all modules original, the empty catalogue),
`M = C₀ = F_p` (the trivial controlled subquotient presentation) and the injective maps
`E → V_k` given by bases of the two subspaces.

* `frI I k B B'`: the instance, for bases `B`, `B'` of the two subspaces.
* `frI_valid`: it is valid (`FramesInst.Valid 2 κ β 1 C`) for linearly independent `B`, `B'` of
  the same length.
* `subTr fr I k Y Y'`: bases of the spans of `Y` and `Y'` (`FpLA.spanBasis`), emptiness when their
  dimensions differ, otherwise the answer of an algorithm `fr` of `transport:frames`.
* `subTr_spec`: the answer is the transporter `{h ∈ H : ρ_k(h) ⟨Y⟩ = ⟨Y'⟩}`.
-/

namespace GroupIso.W12T

open Matrix Module
open GroupIso.Deg2 (FramesInst CataloguePres)
open GroupIso.Deg2.Alg2.FpA (vel getD_map_range)
open GroupIso.W11DeepT (cat0 catalogueOK_cat0)

/-- The `d × e` matrix whose columns are the listed vectors. -/
def colsR (d : ℕ) (B : List FVec) : FMat :=
  (List.range d).map fun i => (List.range B.length).map fun j => [vel (B.getD j []) i]

/-- The vector `1` of `C₀ = F_p`. -/
def u0 : List FVec := [[[1]]]

/-- **The instance of `transport:frames`** for subspaces of the module `k` of the call `I` with
bases `B` and `B'`. -/
def frI (I : QTMTInst) (k : ℕ) (B B' : List FVec) : FramesInst :=
  ⟨I.field.p, I.m, I.gens, I.dims, I.reps, I.dims.length, cat0, k, [[]], u0, [], B.length,
    colsR (I.d k) B, colsR (I.d k) B', I.budget⟩

/-- **Subspace transport in the module `k`**: emptiness when the spans of `Y` and `Y'` have
different dimensions, otherwise the answer of `fr` for their bases. -/
noncomputable def subTr (fr : FramesInst → TransOut) (I : QTMTInst) (k : ℕ) (Y Y' : List FVec) :
    TransOut :=
  if (FpLA.spanBasis I.field.p (I.d k) Y).length == (FpLA.spanBasis I.field.p (I.d k) Y').length then
    fr (frI I k (FpLA.spanBasis I.field.p (I.d k) Y) (FpLA.spanBasis I.field.p (I.d k) Y'))
  else none

/-! ### Coordinates -/

section Coord

variable {K : Type*} [CommRing K]

/-- `V ≅ V ⊗ F_p`, `x ↦ x ⊗ 1`. -/
def ιv (d : ℕ) : (Fin d → K) →ₗ[K] (Fin (d * 1) → K) where
  toFun x i := x (finProdFinEquiv.symm i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ιv_injective (d : ℕ) : Function.Injective (ιv (K := K) d) := by
  intro x y h
  funext a
  have := congrFun h (finProdFinEquiv (a, 0))
  simp only [ιv, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] at this
  exact this

theorem kron_one_mulVec_ιv {d : ℕ} (A : Matrix (Fin d) (Fin d) K) (x : Fin d → K) :
    kron A (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ ιv d x = ιv d (A *ᵥ x) := by
  funext i
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [ιv, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp]
  simp only [kron, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hb : b = 0 := Subsingleton.elim _ _
  subst hb
  simp

end Coord

/-! ### The instance -/

section Inst

variable {I : QTMTInst} {k : ℕ} {B B' : List FVec}

theorem val_symm_fst1 {d : ℕ} (i : Fin (d * 1)) : ((finProdFinEquiv.symm i).1 : ℕ) = i := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem frI_col (j : Fin B.length) :
    (decMat (decFp I.field.p) (I.d k * 1) B.length (colsR (I.d k) B)).col j =
      ιv (I.d k) (decVec (decFp I.field.p) (I.d k) B[j]) := by
  funext i
  simp only [Matrix.col_apply, decMat, colsR, ιv, LinearMap.coe_mk, AddHom.coe_mk, decVec]
  have hi : (i : ℕ) < I.d k := by have := i.2; omega
  rw [getD_map_range _ _ hi, getD_map_range _ _ j.2, val_symm_fst1, List.getD_eq_getElem _ _ j.2]
  rfl

theorem range_colsR :
    LinearMap.range (Matrix.toLin' (decMat (decFp I.field.p) (I.d k * 1) B.length (colsR (I.d k) B))) =
      (spanVecs (decFp I.field.p) (I.d k) B).map (ιv (I.d k)) := by
  rw [Matrix.toLin'_apply', Matrix.range_mulVecLin, spanVecs, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨_, List.getElem_mem j.2, rfl⟩, (frI_col j).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨j, hj⟩, frI_col ⟨j, hj⟩⟩

theorem colsR_mulVec_eq_zero' (hB : LinearIndependent (ZMod I.field.p)
      fun i : Fin B.length => decVec (decFp I.field.p) (I.d k) B[i])
    (v : Fin B.length → ZMod I.field.p)
    (h : decMat (decFp I.field.p) (I.d k * 1) B.length (colsR (I.d k) B) *ᵥ v = 0) : v = 0 := by
  have e : decMat (decFp I.field.p) (I.d k * 1) B.length (colsR (I.d k) B) *ᵥ v =
      ιv (I.d k) (∑ j, v j • decVec (decFp I.field.p) (I.d k) B[j]) := by
    funext i
    have hc := fun j => congrFun (frI_col (I := I) (k := k) (B := B) j) i
    simp only [Matrix.col_apply] at hc
    simp only [mulVec, dotProduct, hc, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  rw [e, ← map_zero (ιv (K := ZMod I.field.p) (I.d k))] at h
  have h2 := ιv_injective _ h
  funext j
  exact Fintype.linearIndependent_iff.1 hB v h2 j

theorem colsR_mulVec_eq_zero {e : ℕ} (he : B.length = e) (hB : LinearIndependent (ZMod I.field.p)
      fun i : Fin B.length => decVec (decFp I.field.p) (I.d k) B[i])
    (v : Fin e → ZMod I.field.p)
    (h : decMat (decFp I.field.p) (I.d k * 1) e (colsR (I.d k) B) *ᵥ v = 0) : v = 0 := by
  subst he
  exact colsR_mulVec_eq_zero' hB v h

theorem wf_colsR {p d : ℕ} {B : List FVec} (hB : ∀ v ∈ B, WellFormedVec p 1 d v) :
    WellFormedMat p 1 (d * 1) B.length (colsR d B) := by
  refine ⟨by simp [colsR], fun r hr => ?_⟩
  simp only [colsR, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  rw [List.getD_eq_getElem _ _ hj]
  obtain ⟨hl, hw⟩ := hB _ (List.getElem_mem hj)
  have hi' : i < B[j].length := by rw [hl]; omega
  simp only [vel, List.getD_eq_getElem _ _ hi']
  obtain ⟨hl1, hlt⟩ := hw _ (List.getElem_mem hi')
  match h : B[j][i], hl1, hlt with
  | [x], _, hx => exact hx x (by simp)

/-- `U₀ = C₀ = F_p` and `K₀ = 0`. -/
theorem frI_U₀sp : (frI I k B B').U₀sp = ⊤ := by
  show spanVecs (decFp I.field.p) 1 u0 = ⊤
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = x 0 • (fun _ => 1 : Fin 1 → ZMod I.field.p) := by
    funext i; have : i = 0 := Subsingleton.elim _ _; subst this; simp
  rw [hx]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨[[1]], List.mem_singleton_self _, ?_⟩)
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [decVec, decFp]

theorem frI_K₀sp : (frI I k B B').K₀sp = ⊥ := by
  show spanVecs _ _ [] = ⊥
  simp [spanVecs]

theorem tensorLeft_bot (a : ℕ) {b : ℕ} :
    GroupIso.Deg2.tensorLeft (K := ZMod I.field.p) a (⊥ : Submodule (ZMod I.field.p) (Fin b → _)) = ⊥ := by
  rw [GroupIso.Deg2.tensorLeft, Submodule.span_eq_bot]
  rintro _ ⟨v, u, hu, rfl⟩
  rw [Submodule.mem_bot] at hu
  subst hu
  funext k; simp

theorem frI_VK₀ : (frI I k B B').VK₀ = ⊥ := by
  rw [FramesInst.VK₀, frI_K₀sp]
  exact tensorLeft_bot _

theorem tensorLeft_top (a : ℕ) :
    GroupIso.Deg2.tensorLeft (K := ZMod I.field.p) a (⊤ : Submodule (ZMod I.field.p) (Fin 1 → _)) = ⊤ := by
  refine eq_top_iff.2 fun w _ => Submodule.subset_span ?_
  refine ⟨fun i => w (finProdFinEquiv (i, 0)), fun _ => 1, trivial, ?_⟩
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  have : j = 0 := Subsingleton.elim _ _
  subst this
  simp

/-- `shapeMat` of `C₀ = F_p` is `1`. -/
theorem shapeMat_c0 {K : Type*} [CommRing K] (q : ℕ) (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) :
    shapeMat q d M [[]] = (1 : Matrix (Fin 1) (Fin 1) K) := by
  simp only [shapeMat, compMat]
  exact blockSum_one

/-- **The instance of `transport:frames` is valid** for linearly independent well-formed bases of
equal length, with `r = 2`, `c = 1` and every catalogue constant and threshold. -/
theorem frI_valid (hI : I.ValidFp 3) (hk : k < I.dims.length)
    (hBw : ∀ v ∈ B, WellFormedVec I.field.p 1 (I.d k) v)
    (hB'w : ∀ v ∈ B', WellFormedVec I.field.p 1 (I.d k) v)
    (hB : LinearIndependent (ZMod I.field.p)
      fun i : Fin B.length => decVec (decFp I.field.p) (I.d k) B[i])
    (hB' : LinearIndependent (ZMod I.field.p)
      fun i : Fin B'.length => decVec (decFp I.field.p) (I.d k) B'[i])
    (hl : B'.length = B.length) (κ β C : ℕ) : (frI I k B B').Valid 2 κ β 1 C := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hpr⟩
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  have hBle : B.length ≤ I.d k := by
    have := hB.fintype_card_le_finrank
    simpa using this
  refine
    { prime := hpr
      perms := hv.perms
      reps_len := hv.reps_len
      reps_wf := fun r hr => ⟨(hv.reps_wf r hr).1, fun i hi => by
        have := (hv.reps_wf r hr).2 i hi; rwa [hdeg] at this⟩
      rep := hv.rep
      vIdx := hk
      factors := fun c hc => by
        simp only [frI, List.mem_singleton] at hc; subst hc; simp
      vecs_wf := fun v hv' => by
        simp only [frI, u0, List.append_nil, List.mem_singleton] at hv'
        subst hv'
        refine ⟨rfl, fun e he => ?_⟩
        rw [List.mem_singleton.1 he]
        exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact hpr.one_lt⟩
      maps_wf := ⟨wf_colsR hBw, by
        have := wf_colsR hB'w; rw [hl] at this; exact this⟩
      presentation := fun ρ _ => ⟨Representation.trivial _ _ _, ?_⟩
      catalogue := fun ρ _ => catalogueOK_cat0 hpr.pos _ _ _ ρ κ β C
      range_f := by rw [frI_U₀sp]; exact (tensorLeft_top (I := I) _).symm ▸ le_top
      range_g := by rw [frI_U₀sp]; exact (tensorLeft_top (I := I) _).symm ▸ le_top
      inj_f := fun v hv' => by
        rw [frI_VK₀, Submodule.mem_bot] at hv'
        exact colsR_mulVec_eq_zero rfl hB v hv'
      inj_g := fun v hv' => by
        rw [frI_VK₀, Submodule.mem_bot] at hv'
        exact colsR_mulVec_eq_zero hl hB' v hv'
      dimE := by
        show B.length ≤ 1 * (I.dims.take I.dims.length).sum
        rw [List.take_length, one_mul]
        exact hBle.trans (GroupIso.W4DMisc.getD_le_sum _ _)
      budget := by
        have := hv.budget
        rwa [hdeg, one_mul] at this }
  have hsh : ∀ h : (frI I k B B').H, shapeMat (frI I k B B').p (frI I k B B').d
      (fun i => ρ i h) (frI I k B B').C₀ = 1 := fun h => shapeMat_c0 _ _ _
  refine ⟨fun c hc f hf => by simp [frI] at hc; subst hc; simp at hf, by rw [frI_K₀sp]; exact bot_le,
    fun h => ⟨by rw [frI_U₀sp]; exact le_top, by rw [frI_K₀sp, Submodule.map_bot]⟩,
    fun h u v huv => ?_⟩
  rw [hsh h, one_mulVec] at huv
  have : u = v := Subtype.ext huv
  subst this
  rfl

end Inst

/-! ### The transporter -/

section Spec

variable {I : QTMTInst} {k : ℕ}

theorem finrank_spanVecs_spanBasis [Fact I.field.p.Prime] (d : ℕ) (Y : List FVec) :
    finrank (ZMod I.field.p) (spanVecs (decFp I.field.p) d Y) =
      (FpLA.spanBasis I.field.p d Y).length := by
  rw [← FpLA.spanBasis_span (p := I.field.p) d Y, spanVecs,
    FpLA.setOf_mem_eq_range _ (decVec (decFp I.field.p) d),
    finrank_span_eq_card (FpLA.spanBasis_linearIndependent d Y), Fintype.card_fin]

/-- An invertible matrix as a linear equivalence. -/
noncomputable def matEquiv {K : Type*} [CommRing K] {n : ℕ} (A A' : Matrix (Fin n) (Fin n) K)
    (h1 : A * A' = 1) (h2 : A' * A = 1) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' A')
    (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])

theorem finrank_map_rho [Fact I.field.p.Prime]
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) (h : I.H)
    (S : Submodule (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p)) :
    finrank (ZMod I.field.p) (S.map (Matrix.toLin' (ρ k h))) = finrank (ZMod I.field.p) S := by
  have e := LinearEquiv.finrank_map_eq (matEquiv (ρ k h) (ρ k h⁻¹)
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])) S
  exact e

/-- **Subspace transport in the module `k` is correct** (`transport:frames`): for an
algorithm `fr` of `transport:frames` (`r = 2`, `κ = β = 0`, `c = 1`, threshold constant `C`) the
answer is the transporter `{h ∈ H : ρ_k(h) ⟨Y⟩ = ⟨Y'⟩}`. -/
theorem subTr_spec {C : ℕ} {fr : FramesInst → TransOut}
    (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C → J.Spec (fr J)) (hI : I.ValidFp 3)
    (hk : k < I.dims.length)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (hρ : I.RepOK (decFp I.field.p) ρ) (Y Y' : List FVec) :
    TransOutSpec I.H {σ | ∃ h : I.H, h.1 = σ ∧
      (spanVecs (decFp I.field.p) (I.d k) Y).map (Matrix.toLin' (ρ k h)) =
        spanVecs (decFp I.field.p) (I.d k) Y'} (subTr fr I k Y Y') := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  set B := FpLA.spanBasis I.field.p (I.d k) Y with hBdef
  set B' := FpLA.spanBasis I.field.p (I.d k) Y' with hB'def
  unfold subTr
  rw [← hBdef, ← hB'def]
  split_ifs with hl
  · have hl' : B'.length = B.length := (beq_iff_eq.1 hl).symm
    have hv := frI_valid hI hk (FpLA.spanBasis_wellFormed _ _) (FpLA.spanBasis_wellFormed _ _)
      (FpLA.spanBasis_linearIndependent _ _) (FpLA.spanBasis_linearIndependent _ _) hl' 0 0 C
    have hsp := hfr _ hv ρ hρ
    have hT : {σ | ∃ h : I.H, h.1 = σ ∧
        (spanVecs (decFp I.field.p) (I.d k) Y).map (Matrix.toLin' (ρ k h)) =
          spanVecs (decFp I.field.p) (I.d k) Y'} =
        {σ | ∃ h : (frI I k B B').H, h.1 = σ ∧ (frI I k B B').imF.map
          (Matrix.toLin' ((frI I k B B').act ρ h)) = (frI I k B B').imG} := by
      ext σ
      refine exists_congr fun h => and_congr_right fun _ => ?_
      have hF : (frI I k B B').imF = (spanVecs (decFp I.field.p) (I.d k) Y).map (ιv (I.d k)) := by
        rw [FramesInst.imF, frI_VK₀, sup_bot_eq, ← FpLA.spanBasis_span (p := I.field.p) (I.d k) Y]
        exact range_colsR
      have hG : (frI I k B B').imG = (spanVecs (decFp I.field.p) (I.d k) Y').map (ιv (I.d k)) := by
        rw [FramesInst.imG, frI_VK₀, sup_bot_eq, ← FpLA.spanBasis_span (p := I.field.p) (I.d k) Y']
        have := range_colsR (I := I) (k := k) (B := B')
        rw [hl'] at this
        exact this
      have hA : (frI I k B B').act ρ h = kron (ρ k h) (1 : Matrix (Fin 1) (Fin 1) _) := by
        show kron (ρ k h) (shapeMat _ _ _ [[]]) = _
        exact congrArg _ (shapeMat_c0 _ _ _)
      have hmap : ∀ S : Submodule (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p),
          (S.map (ιv (I.d k))).map (Matrix.toLin' ((frI I k B B').act ρ h)) =
            (S.map (Matrix.toLin' (ρ k h))).map (ιv (I.d k)) := by
        have hpt : ∀ y, (frI I k B B').act ρ h *ᵥ ιv (I.d k) y = ιv (I.d k) (ρ k h *ᵥ y) := by
          intro y
          have := kron_one_mulVec_ιv (ρ k h) y
          rw [← hA] at this
          exact this
        intro S
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨_, ⟨y, hy, rfl⟩, (hpt y).symm⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨_, ⟨y, hy, rfl⟩, hpt y⟩
      rw [hF, hG, hmap]
      exact (Submodule.map_injective_of_injective (ιv_injective (I.d k))).eq_iff.symm
    rw [hT]
    exact hsp
  · intro σ _ hσ
    obtain ⟨h, -, he⟩ := hσ
    have := congrArg (fun S : Submodule (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p) =>
      finrank (ZMod I.field.p) S) he
    rw [finrank_map_rho, finrank_spanVecs_spanBasis, finrank_spanVecs_spanBasis] at this
    exact hl (beq_iff_eq.2 this)

end Spec

end GroupIso.W12T
