import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Alg
import GroupIso.MatrixGroup.LC.LocalCoords

/-!
# The balanced one-pair pattern: the list algorithm decides the domain

Correctness of the list algorithm of `TTI2/Deep/W17Bal/Alg.lean` on a call with irreducible
arguments in the one-pair pattern with unpaired argument `i` (`tensor:affine-reduction`, with
`tensor:balanced-pairing-contractions`), for the setting of `W17Bal.Bridge`
(`D̂ = W12Cubic.Dh`, `N₀` the first listed basis vector of `B_i`):

* `mem_comm_iff`: the commutant `𝕂` of `ρ_j(D̂)` is the commutant of the blocks of the listed lifts
  of generators of `D` (as `W15T23.mem_endD_iff`);
* `kAll_mem`, `kAll_complete`: the listed scalars are the elements of `𝕂` (`dim 𝕂 ≤ d_j`, since
  `X ↦ X N₀` embeds `𝕂` in the invariant pairings, `W16Jz.finrank_pairSp_le`);
* `goodB_iff`: the test of a scalar decides `W17Bal.Good`;
* `inOm_iff`: the test of the domain decides `W17Bal.Om`;
* `decVec_piL`: the listed scalar pairing parameter decodes to `W17Bal.piT`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL dG blkJ lcC1 bSp zDim)
open GroupIso.W10Deep (GJ rhoJ rhoJ_apply lift_blocks mem_jInst_iff opc_blocks rhoJ_blocks dims3)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (IrrOn pairSp commSub)
open GroupIso.MatrixGroup (liftGroup matLin)
open GroupIso.MatrixGroup.Alg (interBasis vecToMatR unvecR vecR unvecRLin)
open GroupIso.GroupIsoSec.ModAlg (allVecs combo)
open GroupIso.Deg2.Alg2.FpA (elt dotP colL md vel unitV getD_map_range decFp_singleton cast_md
  cast_dotP)

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ)

/-! ### The commutant -/

section Comm

include hg hC hρ in
/-- **The preimage `D̂` lies in a subgroup determined by `ρ_k`** that contains the listed lifts and
the elements acting trivially on `V_k` (as `W15T23.Dh_le`, for any argument `k`). -/
theorem dh_le_k {k : ℕ} (hk : k < 3) (hirr : IrredArg g k) (T : Subgroup g.1.H)
    (hT : ∀ z z', ρ k z = ρ k z' → z ∈ T → z' ∈ T) (h1 : ∀ z, ρ k z = 1 → z ∈ T)
    (hl : ∀ M ∈ dG C g.1, ∀ y : g.1.H,
      decMat (decFp g.1.field.p) (g.1.d k) (g.1.d k) (blkJ g.1 k M) = ρ k y → y ∈ T) :
    Dh C g ρ ≤ T := by
  intro w hw
  have hv := hg.ok.1.2.2
  have h3 := dims3 hg
  have hS : liftGroup (GJ g.1) (dG C g.1) ≤ T.map (rhoJ ρ) := by
    refine sup_le ((Subgroup.closure_le _).2 ?_) ?_
    · rintro x ⟨M, hM, hxM⟩
      obtain ⟨y, hyM, hblk⟩ := lift_blocks hg hC hρ hM
      refine ⟨y, hl M hM y (hblk k hk), Units.ext ?_⟩
      rw [rhoJ_apply, hxM, matLin, hyM]
    · intro x hx
      have hxH : x ∈ GJ g.1 := by
        obtain ⟨q, -, rfl⟩ := hx; exact q.2
      obtain ⟨z, rfl⟩ := (mem_jInst_iff hρ hv.reps_len hv.perms h3 x).1 hxH
      exact ⟨z, h1 z (opc_blocks hρ hv.reps_len hv.perms h3 hk (hirr ρ hρ) hx), rfl⟩
  obtain ⟨z, hz, e⟩ := hS hw
  exact hT z w (rhoJ_blocks ρ e hk) hz

include hg hC hρ in
/-- **The commutant of `ρ_k(D̂)` is the commutant of the listed blocks.** -/
theorem mem_comm_iff {k : ℕ} (hk : k < 3) (hirr : IrredArg g k)
    (X : Matrix (Fin (g.1.d k)) (Fin (g.1.d k)) (ZMod g.1.field.p)) :
    X ∈ commSub (Dh C g ρ) (ρ k) ↔
      ∀ M ∈ dG C g.1, decMat (decFp g.1.field.p) (g.1.d k) (g.1.d k) (blkJ g.1 k M) * X =
        X * decMat (decFp g.1.field.p) (g.1.d k) (g.1.d k) (blkJ g.1 k M) := by
  constructor
  · intro hX M hM
    obtain ⟨y, hyM, hblk⟩ := lift_blocks hg hC hρ hM
    have hy : y ∈ Dh C g ρ :=
      Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM, by rw [rhoJ_apply, matLin, hyM]⟩)
    rw [hblk k hk]
    exact hX y hy
  · intro hX
    let T : Subgroup g.1.H :=
      { carrier := {z | ρ k z * X = X * ρ k z}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_mul] at *
          rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at *
          have e1 : ρ k a⁻¹ * ρ k a = 1 := GroupIso.W16Jz.inv_mul_hom (ρ k) a
          have e2 : ρ k a * ρ k a⁻¹ = 1 := GroupIso.W16Jz.mul_inv_hom (ρ k) a
          calc ρ k a⁻¹ * X = ρ k a⁻¹ * X * (ρ k a * ρ k a⁻¹) := by rw [e2, Matrix.mul_one]
            _ = ρ k a⁻¹ * (ρ k a * X) * ρ k a⁻¹ := by rw [ha]; simp only [Matrix.mul_assoc]
            _ = X * ρ k a⁻¹ := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul] }
    have hle : Dh C g ρ ≤ T := dh_le_k hg hC hρ hk hirr T
      (fun z z' e hz => by show _ = _; rw [← e]; exact hz)
      (fun z hz => by show _ = _; rw [hz]; simp)
      (fun M hM y hy => by show _ = _; rw [← hy]; exact hX M hM)
    intro δ hδ
    exact hle hδ

variable {i : ℕ} (hirr : ∀ k < 3, IrredArg g k)
include hg hC hρ hirr

/-- The decoded basis vectors of `𝕂` span the commutant, in vector form. -/
theorem mem_kSpan_iff (y : Fin (g.1.d (othJ i) * g.1.d (othJ i)) → ZMod g.1.field.p) :
    y ∈ spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othJ i)) (kBas C g.1 i) ↔
      unvecR y ∈ commSub (Dh C g ρ) (ρ (othJ i)) := by
  rw [kBas, GroupIso.MatrixGroup.Alg.mem_interBasis_span,
    mem_comm_iff hg hC hρ (GroupIso.W16Jz.othJ_lt' i) (hirr _ (GroupIso.W16Jz.othJ_lt' i))]
  simp only [kPairs, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- **The listed scalars lie in `𝕂`.** -/
theorem kAll_mem {c : FMat} (hc : c ∈ kAll C g.1 i) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c ∈
      commSub (Dh C g ρ) (ρ (othJ i)) := by
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc
  rw [GroupIso.MatrixGroup.Alg.vecToMatR_dec]
  exact (mem_kSpan_iff hg hC hρ hirr _).1 (GroupIso.MatrixGroup.LCLinks.combo_mem_span _ _ _)

/-- **`dim 𝕂 ≤ d_j`**: the listed basis of `𝕂` has at most `d_j` vectors. -/
theorem length_kBas_le (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))) :
    (kBas C g.1 i).length ≤ g.1.d (othJ i) := by
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  set v : Fin (kBas C g.1 i).length → (Fin (g.1.d (othJ i) * g.1.d (othJ i)) → ZMod g.1.field.p) :=
    fun t => decVec (decFp g.1.field.p) _ (kBas C g.1 i)[t]
  have hli : LinearIndependent (ZMod g.1.field.p) v := by
    have := FpLA.kernel_linearIndependent (p := g.1.field.p)
      (GroupIso.MatrixGroup.Alg.interRows g.1.field.p (g.1.d (othJ i)) (g.1.d (othJ i))
        (kPairs C g.1 i)).length (g.1.d (othJ i) * g.1.d (othJ i))
      (GroupIso.MatrixGroup.Alg.interRows g.1.field.p (g.1.d (othJ i)) (g.1.d (othJ i))
        (kPairs C g.1 i))
    exact this
  have hspan : ∀ y ∈ Submodule.span (ZMod g.1.field.p) (Set.range v),
      unvecR y ∈ commSub (Dh C g ρ) (ρ (othJ i)) := by
    intro y hy
    refine (mem_kSpan_iff hg hC hρ hirr y).1 ?_
    refine (Submodule.span_le.2 ?_ : _ ≤ spanVecs (decFp g.1.field.p) _ (kBas C g.1 i)) hy
    rintro _ ⟨t, rfl⟩
    exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩
  let φ : (Fin (g.1.d (othJ i) * g.1.d (othJ i)) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
      Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p) :=
    { toFun := fun y => unvecR y * N₀
      map_add' := fun y y' => Matrix.add_mul _ _ _
      map_smul' := fun c y => Matrix.smul_mul c (unvecR y) N₀ }
  have hdisj : Disjoint (Submodule.span (ZMod g.1.field.p) (Set.range v)) (LinearMap.ker φ) := by
    rw [Submodule.disjoint_def]
    intro y hy hk
    have hc := hspan y hy
    have h0 : unvecR y * N₀ = 0 := hk
    have hinj := (GroupIso.W16Jz.mulRight_bijective hS.irrA hS.irrB hS.mem hS.ne).1
      (a₁ := ⟨unvecR y, hc⟩) (a₂ := ⟨0, (commSub (Dh C g ρ) (ρ (othJ i))).zero_mem⟩)
      (Subtype.ext (by simp only [h0, Matrix.zero_mul]))
    have hy0 : unvecR y = 0 := congrArg Subtype.val hinj
    rw [← GroupIso.MatrixGroup.Alg.vecR_unvecR y, hy0]
    rfl
  have hli2 := hli.map hdisj
  let w : Fin (kBas C g.1 i).length → pairSp (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) :=
    fun t => ⟨φ (v t), GroupIso.W16Jz.mul_mem_pair hS.mem (hspan _ (Submodule.subset_span ⟨t, rfl⟩))⟩
  have hw : LinearIndependent (ZMod g.1.field.p) w :=
    LinearIndependent.of_comp (pairSp (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))).subtype hli2
  have := hw.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this.trans (GroupIso.W16Jz.finrank_pairSp_le hS.irrA hS.irrB)

/-- **Every element of `𝕂` is listed.** -/
theorem kAll_complete (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
    {X : Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)}
    (hX : X ∈ commSub (Dh C g ρ) (ρ (othJ i))) :
    ∃ c ∈ kAll C g.1 i, decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c = X := by
  have hb : g.1.field.p ^ (kBas C g.1 i).length ≤ g.1.budget :=
    le_trans (Nat.pow_le_pow_right (Fact.out : g.1.field.p.Prime).pos
      (length_kBas_le hg hC hρ hirr hS))
      (GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i))
  have hy : vecR X ∈ spanVecs (decFp g.1.field.p) _ (kBas C g.1 i) :=
    (mem_kSpan_iff hg hC hρ hirr _).2 (by rw [GroupIso.MatrixGroup.Alg.unvecR_vecR]; exact hX)
  rw [show spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othJ i)) (kBas C g.1 i) =
      Submodule.span (ZMod g.1.field.p) (Set.range fun k : Fin (kBas C g.1 i).length =>
        decVec (decFp g.1.field.p) _ (kBas C g.1 i)[k]) from
    GroupIso.MatrixGroup.LC.vecSpan_eq_span_range (p := g.1.field.p) _ _,
    Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨cf, hcf⟩ := hy
  obtain ⟨w, hw, hwc⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb cf
  refine ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
  rw [GroupIso.MatrixGroup.Alg.vecToMatR_dec, GroupIso.GroupIsoSec.ModAlg.combo_dec, hwc, hcf,
    GroupIso.MatrixGroup.Alg.unvecR_vecR]

omit hirr hC hρ in
/-- **The test of a scalar decides `Good`.** -/
theorem goodB_iff (hi : i < 3) (t ξ : FVec) (c : FMat) :
    goodB C g.1 i t ξ c = true ↔
      Good (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (decVec (decFp g.1.field.p) (g.1.d i) ξ)
        (decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c) := by
  rw [goodB, decide_eq_true_iff, FpLA.rank_eq, resI,
    decMat_resL g.1.d hi (D_eq hg.shape), n0L, decMat_matV]
  rfl

end Comm

/-! ### The domain and the scalar pairing parameter -/

section Dom

variable {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hi hirr hS

/-- **The test of the domain decides `Om`.** -/
theorem inOm_iff (t : FVec) :
    inOm C g.1 i t = true ↔
      slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t) ∈ Om (ρ (othJ i)) (Dh C g ρ)
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) := by
  have hb := GroupIso.W4Deep.pd_le_budget hg hi
  rw [inOm, List.all_eq_true]
  constructor
  · intro h ξ
    obtain ⟨w, hw, rfl⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb ξ
    obtain ⟨c, hc, hgc⟩ := List.any_eq_true.1 (h w hw)
    exact ⟨_, kAll_mem hg hC hρ hirr hc, (goodB_iff hg hi t w c).1 hgc⟩
  · intro h w _
    obtain ⟨c, hc, hgc⟩ := h (decVec (decFp g.1.field.p) (g.1.d i) w)
    obtain ⟨c', hc', rfl⟩ := kAll_complete hg hC hρ hirr hS hc
    exact List.any_eq_true.2 ⟨c', hc', (goodB_iff hg hi t w c').2 hgc⟩

/-- **The listed scalar of a mark is the scalar part** `c_T(ξ)`. -/
theorem decMat_cL (t ξ : FVec)
    (hT : slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t) ∈ Om (ρ (othJ i)) (Dh C g ρ)
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (cL C g.1 i t ξ) =
      cOf (Dh C g ρ) (ρ (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (decVec (decFp g.1.field.p) (g.1.d i) ξ) := by
  obtain ⟨hc, hgc⟩ := cOf_spec hT (decVec (decFp g.1.field.p) (g.1.d i) ξ)
  obtain ⟨c', hc', e⟩ := kAll_complete hg hC hρ hirr hS hc
  have hsome : ((kAll C g.1 i).find? (goodB C g.1 i t ξ)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c', hc', (goodB_iff hg hi t ξ c').2 (by rw [e]; exact hgc)⟩
  obtain ⟨c'', hc''⟩ := Option.isSome_iff_exists.1 hsome
  have hg'' := List.find?_some hc''
  have hm'' := List.mem_of_find?_eq_some hc''
  rw [cL, hc'', Option.getD_some]
  exact (cOf_eq hS hT (kAll_mem hg hC hρ hirr hm'') ((goodB_iff hg hi t ξ c'').1 hg'')).symm

/-- **The listed scalar pairing parameter decodes to `piT`.** -/
theorem decVec_piL (t : FVec)
    (hT : slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t) ∈ Om (ρ (othJ i)) (Dh C g ρ)
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))) :
    decVec (decFp g.1.field.p) g.1.D (piL C g.1 i t) =
      unslcN g.1.d i g.1.D (piT (Dh C g ρ) (ρ (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))) := by
  have hD := D_eq hg.shape
  funext z
  obtain ⟨h1, h2, h3, -⟩ := dig_spec g.1.d hi (z := z) (hD ▸ z.2)
  have hz : (z : ℕ) < zDim g.1 := by rw [GroupIso.W9Deep.zDim]; exact hD ▸ z.2
  simp only [decVec, piL, unslcN]
  rw [getD_map_range _ _ hz, decFp_singleton, dite_eq_left ⟨h1, h2, h3⟩, cast_dotP, piT,
    Matrix.mul_apply]
  have hc := decMat_cL hg hC hρ hi hirr hS t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z)) hT
  have hc' : cOf (Dh C g ρ) (ρ (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
      (Pi.single (⟨kD g.1.d i z, h1⟩ : Fin (g.1.d i)) 1) =
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
        (cL C g.1 i t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z))) := by
    rw [hc, GroupIso.Deg2.Alg2.FpA.decVec_unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z) h1]
    rfl
  rw [hc']
  refine Finset.sum_congr rfl fun u _ => ?_
  have e1 : ((vel (colL (g.1.d (othJ i)) (sDN i (g.1.d 1) (g.1.d 2) z) (n0L C g.1 i)) u : ℕ) :
      ZMod g.1.field.p) = decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othL i))
        (n0L C g.1 i) u ⟨sD g.1.d i z, h3⟩ := by
    simp only [vel, colL, decMat]
    rw [getD_map_range _ _ u.2]
    rfl
  have e2 : ((vel ((cL C g.1 i t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z))).getD
      (rDN i (g.1.d 1) (g.1.d 2) z) []) u : ℕ) : ZMod g.1.field.p) =
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
        (cL C g.1 i t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z))) ⟨rD g.1.d i z, h2⟩ u := rfl
  rw [e1, e2, n0L, decMat_matV]

end Dom

end GroupIso.W17Bal
