import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupExit
import GroupIso.ThreeTensor.TTI2.Deep.T.T4

/-!
# The patterns with at least two pairs: a proper nonzero span of the marks with a scalar

The first case of `tensor:g7-field-value-exits` (proof of `tensor:g7-field-value-exits`: "every
solution carries `ker λ_x` to `ker λ_y`. A dimension mismatch rejects the comparison. If
`0 < ker λ_x < A_i`, compute their complete subspace transporter using Corollary
`transport:frames`. [...] The subgroup `K = Stab_H(ker λ_x)` is proper because `A_i` is
irreducible. This is one coset"), in the self-dual and mixed general-linear patterns of
`tensor:affine-reduction`, on the comparison `g = W9Deep.tCall C f` of a
call `f` on which Step G7 runs, for each orientation `i` with `B_i ≠ 0`.

The set `zSet2` consists of marks `ξ` admitting a scalar `c ∈ 𝕂` with
`3 defect(T(ξ) - c N₀) < d_j` (`W18Paired.Good2`). Every solution carries this set
(`zSet2_act`, `zSet2_addJ`), hence also its span. Different source and target span dimensions give
emptiness, and a proper nonzero span yields a restricted comparison. The marks transform by
`ξ ↦ ρ_i(h⁻¹)ᵀ ξ`, so the transporter is computed for the orthogonal complements in `V_i`
(`W12T.xPerp`, `W12T.perp_map`). In the self-dual case with a compatible field-value system,
`W20PNoFail.lam_of_good2` and `W20PNoFail.good2_of_lam` identify these scalar marks with the kernel
modulo `𝕂`.

* `zSet2`, `zSet2_act`, `zSet2_addJ`, `finrank_zSet2_act`: the abstract set and its covariance;
* `zL2 C I i t`: the listed marks with a listed scalar; `zD C I i t`: the dimension of their span;
  `span_zL2`, `zD_eq`: they span `zSet2`;
* `kerB C I i`: the exit applies at `i` (`B_i ≠ 0`, and the dimensions differ or
  `0 < zD x < d_i`); `kerO fr C i g`: its outcome, emptiness or the subspace transporter of the
  complements (`W12T.subTr`, `W12T.coreOf`);
* `kerO_ok`: when `kerB` holds, `kerO` meets `W16Pair.ExtOK` with at most one candidate coset.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Matrix Module
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W12T (perp xPerp coreOf subTr ArgFactorAt)
open GroupIso.W14G7P (G7Charge)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (ExtOut ExtOK pairB)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.W17Bal (Ten con act Setting InJ mark_surj exists_kappa conj_mem_comm slcN slcN_L
  slcN_add kAll emptyExt emptyExt_of_post)

/-! ### The marks with a scalar -/

section Abs

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}
  {Cm : G →* Matrix (Fin m) (Fin m) K} {A : G →* Matrix (Fin a) (Fin a) K}
  {B : G →* Matrix (Fin b) (Fin b) K} {D : Subgroup G} {N₀ : Matrix (Fin a) (Fin b) K}
  {Jl Jj : Set (Ten K m a b)}

/-- **The marks with a scalar**: the marks `ξ` with a scalar `c ∈ 𝕂` such that
`3 defect(T(ξ) - c N₀) < a` (`Good2`). -/
def zSet2 (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) : Set (Fin m → K) :=
  {ξ | ∃ c ∈ commSub D A, Good2 Jl Jj N₀ T ξ c}

variable (hS : Setting D A B N₀)
  (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)
include hS hJl hJj

/-- A mark with a scalar is carried to a mark with a scalar by the action. -/
theorem zSet2_act_mem (h : G) {T : Ten K m a b} {ξ : Fin m → K}
    (hξ : ξ ∈ zSet2 D A Jl Jj N₀ T) : (Cm h⁻¹)ᵀ *ᵥ ξ ∈ zSet2 D A Jl Jj N₀ (act Cm A B h T) := by
  obtain ⟨c, hc, hg⟩ := hξ
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  exact ⟨A h * c * A h⁻¹ * κ, (commSub D A).mul_mem (conj_mem_comm hS h hc) hκ,
    conj_good2 (Cm := Cm) hJl hJj h e hg⟩

/-- **The marks with a scalar are covariant**: those of `h·T` are the images `Cm(h⁻¹)ᵀ ξ` of
those of `T`. -/
theorem zSet2_act (h : G) (T : Ten K m a b) :
    zSet2 D A Jl Jj N₀ (act Cm A B h T) = (fun ξ => (Cm h⁻¹)ᵀ *ᵥ ξ) '' zSet2 D A Jl Jj N₀ T := by
  ext η
  constructor
  · intro hη
    refine ⟨(Cm h)ᵀ *ᵥ η, ?_, mark_surj Cm h η⟩
    have := zSet2_act_mem (Cm := Cm) hS hJl hJj h⁻¹ hη
    rwa [inv_inv, act_mul, inv_mul_cancel, act_one] at this
  · rintro ⟨ξ, hξ, rfl⟩
    exact zSet2_act_mem hS hJl hJj h hξ

/-- **The dimension of the span of the marks with a scalar is invariant under the action.** -/
theorem finrank_zSet2_act (h : G) (T : Ten K m a b) :
    finrank K (Submodule.span K (zSet2 D A Jl Jj N₀ (act Cm A B h T))) =
      finrank K (Submodule.span K (zSet2 D A Jl Jj N₀ T)) := by
  rw [zSet2_act hS hJl hJj h T]
  have e : (fun ξ => (Cm h⁻¹)ᵀ *ᵥ ξ) = ⇑((Cm h⁻¹)ᵀ).mulVecLin := by
    funext ξ; rfl
  rw [e, Submodule.span_image]
  refine finrank_map_inj (P' := (Cm h)ᵀ) ?_ _
  rw [← Matrix.transpose_mul, GroupIso.W16Jz.inv_mul_hom, Matrix.transpose_one]

omit hJl hJj

/-- A mark with a scalar keeps one after adding an element of the pairing submodule. -/
theorem zSet2_addJ_mem {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) {ξ : Fin m → K}
    (hξ : ξ ∈ zSet2 D A Jl Jj N₀ T) : ξ ∈ zSet2 D A Jl Jj N₀ (T + j) := by
  obtain ⟨s, hs, N, hN, e⟩ := con_inJ2 hS hj ξ
  obtain ⟨c, hc, hg⟩ := hξ
  exact ⟨c + s, (commSub D A).add_mem hc hs, good2_add hN e hg⟩

/-- **The marks with a scalar are unchanged by the pairing submodule.** -/
theorem zSet2_addJ {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) :
    zSet2 D A Jl Jj N₀ (T + j) = zSet2 D A Jl Jj N₀ T := by
  ext ξ
  refine ⟨fun h => ?_, zSet2_addJ_mem hS hj⟩
  have := zSet2_addJ_mem hS (inJ2_neg hj) h
  rwa [add_neg_cancel_right] at this

end Abs

/-! ### The algorithm -/

/-- **The listed marks with a scalar**: the marks `ξ` of `V_i` (all of them when `p^{d_i}` is
within the budget) with a listed scalar `c ∈ 𝕂` such that `3 defect(T(ξ) - c N₀) < d_j`. -/
noncomputable def zL2 (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : List FVec :=
  (allVecs I.field.p (I.d i) I.budget).filter fun ξ => (kAll C I i).any fun c => goodP C I i t ξ c

/-- **The dimension of the span of the marks with a scalar.** -/
noncomputable def zD (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : ℕ :=
  FpLA.rank I.field.p (zL2 C I i t).length (I.d i) (zL2 C I i t)

/-- **The exit of the marks with a scalar applies at the orientation `i`**: `B_i ≠ 0`, and the
spans of the source and the target have different dimensions or the span of the source is proper
and nonzero. -/
noncomputable def kerB (C : ℕ) (I : QTMTInst) (i : ℕ) : Bool :=
  pairB C I i && (!(zD C I i I.x == zD C I i I.y) ||
    (decide (0 < zD C I i I.x) && decide (zD C I i I.x < I.d i)))

/-- **The outcome of the exit at `i`** (`tensor:g7-field-value-exits`): emptiness on a dimension mismatch,
otherwise the subspace transporter of the orthogonal complements in `V_i` of the spans of the
marks with a scalar of the source and the target, as one candidate coset or emptiness. -/
noncomputable def kerO (fr : FramesInst → TransOut) (C i : ℕ) (g : CallSt) : ExtOut :=
  if zD C g.1 i g.1.x == zD C g.1 i g.1.y then
    (some (none, coreOf g.1.m (subTr fr g.1 i (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.x))
      (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.y)))), false, [], [])
  else emptyExt

/-! ### The listed spans -/

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C g i))
include hg hC hρ hi hirr hS

/-- **The listed marks with a scalar span the span of `zSet2`.** -/
theorem span_zL2 (t : FVec) :
    spanVecs (decFp g.1.field.p) (g.1.d i) (zL2 C g.1 i t) =
      Submodule.span (ZMod g.1.field.p) (zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
        (jSl C g i (othJ i)) (nZ C g i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))) := by
  have hb := GroupIso.W4Deep.pd_le_budget hg hi
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨-, hany⟩ := List.mem_filter.1 hv
    obtain ⟨c, hc, hgc⟩ := List.any_eq_true.1 hany
    exact Submodule.subset_span
      ⟨_, GroupIso.W17Bal.kAll_mem hg hC hρ hirr hc, (goodP_iff hg hi t v c).1 hgc⟩
  · refine Submodule.span_le.2 ?_
    intro ξ hξ
    obtain ⟨c, hc, hgood⟩ := hξ
    obtain ⟨w, hw, rfl⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb ξ
    obtain ⟨c', hc', e⟩ := GroupIso.W17Bal.kAll_complete hg hC hρ hirr hS hc
    have hmem : w ∈ zL2 C g.1 i t := List.mem_filter.2 ⟨hw, List.any_eq_true.2
      ⟨c', hc', (goodP_iff hg hi t w c').2 (by rw [e]; exact hgood)⟩⟩
    exact Submodule.subset_span ⟨w, hmem, rfl⟩

/-- **The listed dimension is the dimension of the span of `zSet2`.** -/
theorem zD_eq (t : FVec) :
    zD C g.1 i t = finrank (ZMod g.1.field.p) (Submodule.span (ZMod g.1.field.p)
      (zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)))) := by
  rw [zD, rank_eq_finrank_spanVecs, span_zL2 hg hC hρ hi hirr hS]

omit hS in
/-- The invariance of the insertions of the other pairs. -/
theorem jSl_inv (i' : ℕ) (hi' : i' < 3) : ∀ h, ∀ T ∈ jSl C g i i',
    act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i i' :=
  fun h _ hT => jSl_act hg hC hρ hirr hi hi' h hT

/-- **Every solution carries the marks with a scalar** (`tensor:g7-field-value-exits`): `zSet2` of
`ρ_h u + j`, `j ∈ J(Z)`, is the image of `zSet2` of `u` under `ξ ↦ ρ_i(h⁻¹)ᵀ ξ`. -/
theorem zC_sol (h : g.1.H) (u j : Fin g.1.D → ZMod g.1.field.p) (hj : j ∈ jSpan C g) :
    zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (g.1.L ρ h *ᵥ u + j)) =
      (fun ξ => (ρ i h⁻¹)ᵀ *ᵥ ξ) '' zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
        (jSl C g i (othJ i)) (nZ C g i) (slcN g.1.d i u) := by
  rw [slcN_add, zSet2_addJ hS (inJ2_of_jSpan hg hC hρ hirr hi hj), slcN_L hg.shape hi ρ h,
    zSet2_act hS (jSl_inv hg hC hρ hi hirr _ (GroupIso.W16Jz.othL_lt' i))
      (jSl_inv hg hC hρ hi hirr _ (GroupIso.W16Jz.othJ_lt' i))]

/-- **The dimension of the span is invariant under the action.** -/
theorem finrank_zC_act (h : g.1.H) (u : Fin g.1.D → ZMod g.1.field.p) :
    finrank (ZMod g.1.field.p) (Submodule.span (ZMod g.1.field.p)
      (zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (g.1.L ρ h *ᵥ u)))) =
    finrank (ZMod g.1.field.p) (Submodule.span (ZMod g.1.field.p)
      (zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i u))) := by
  rw [slcN_L hg.shape hi ρ h]
  exact finrank_zSet2_act hS (jSl_inv hg hC hρ hi hirr _ (GroupIso.W16Jz.othL_lt' i))
    (jSl_inv hg hC hρ hi hirr _ (GroupIso.W16Jz.othJ_lt' i)) h _

/-- **The span is unchanged by `J(Z)`.** -/
theorem zC_add (u j : Fin g.1.D → ZMod g.1.field.p) (hj : j ∈ jSpan C g) :
    zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i (u + j)) =
      zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (slcN g.1.d i u) := by
  rw [slcN_add, zSet2_addJ hS (inJ2_of_jSpan hg hC hρ hirr hi hj)]

/-- **The listed spans of the complements are carried by `ρ_i(h)`** for a solution
`ρ_h x + j = y`, `j ∈ J(Z)`. -/
theorem perp_sol2 (h : g.1.H) (j : Fin g.1.D → ZMod g.1.field.p) (hj : j ∈ jSpan C g)
    (hT : g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + j =
      decVec (decFp g.1.field.p) g.1.D g.1.y) :
    (spanVecs (decFp g.1.field.p) (g.1.d i) (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.x))).map
        (Matrix.toLin' (ρ i h)) =
      spanVecs (decFp g.1.field.p) (g.1.d i) (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.y)) := by
  rw [GroupIso.W12T.xPerp_spec, GroupIso.W12T.xPerp_spec, span_zL2 hg hC hρ hi hirr hS,
    span_zL2 hg hC hρ hi hirr hS, ← hT, zC_sol hg hC hρ hi hirr hS h _ j hj]
  have e : (fun ξ => (ρ i h⁻¹)ᵀ *ᵥ ξ) = ⇑(Matrix.toLin' (ρ i h⁻¹)ᵀ) := by
    funext ξ; rw [Matrix.toLin'_apply]
  rw [e, Submodule.span_image]
  exact (GroupIso.W12T.perp_map (ρ i h) (ρ i h⁻¹)
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
    _).symm

end Spec

/-! ### Correctness -/

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- **A subspace match has at most one candidate coset.** -/
theorem charge_coreOf2 (C : ℕ) (g : CallSt) (a : TransOut) :
    G7Charge C g (locOf g (coreOf g.1.m a)) := by
  intro pl hpl
  obtain ⟨h1, -, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  left
  rcases a with _ | ⟨u, gs⟩
  · simp [coreOf] at h1
  · simp [coreOf, GroupIso.W11DeepT.planT]

/-- **The exit of the marks with a scalar is correct** (`tensor:g7-field-value-exits`): on the comparison
of Step G7, if `B_i ≠ 0` and the spans of the marks with a scalar of the source and the target have
different dimensions, emptiness is correct; if they have the same dimension and the span of the
source is proper and nonzero, the subspace transporter of the complements is one coset of a proper
subgroup (or emptiness), since every solution carries the span of the source to that of the target
(`perp_sol2`) and `V_i` is irreducible. The algorithm `fr` is any algorithm of `transport:frames`
with `r = 2`, `κ = β = 0`, `c = 1`. -/
theorem kerO_ok {C₀ : ℕ} {fr : FramesInst → TransOut}
    (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C₀ → J.Spec (fr J))
    (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ} (hi : i < 3)
    (hk : kerB C (tCall C f).1 i = true) :
    ExtOK R C f (kerO fr C i (tCall C f)) := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hSa⟩ := setup_all hC hf
  have hirr : ∀ k < 3, IrredArg g k := fun k hk => hf.irr k hk
  simp only [kerB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decide_eq_true_eq] at hk
  obtain ⟨hpi, hk⟩ := hk
  have hS := hSa i hi hpi
  have hI : g.1.ValidFp 3 := hg.ok.1
  have h3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  by_cases hxy : zD C g.1 i g.1.x = zD C g.1 i g.1.y
  · -- the subspace transporter
    have hk' : 0 < zD C g.1 i g.1.x ∧ zD C g.1 i g.1.x < g.1.d i := by
      rcases hk with hk | hk
      · exact absurd hxy hk
      · exact hk
    have ho : kerO fr C i g = (some (none, coreOf g.1.m (subTr fr g.1 i
        (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.x))
        (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.y)))), false, [], []) := by
      simp [kerO, hxy]
    have hcov : ∀ σ ∈ GroupIso.Deg2.Alg.tr g g.1.m, ∃ h : g.1.H, h.1 = σ ∧
        (spanVecs (decFp g.1.field.p) (g.1.d i)
          (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.x))).map (Matrix.toLin' (ρ i h)) =
        spanVecs (decFp g.1.field.p) (g.1.d i)
          (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.y)) := by
      intro σ hσ
      obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
      obtain ⟨h, rfl, hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
      exact ⟨h, rfl, perp_sol2 hg hC hρ hi hirr hS h (ch h) (hf.input.2 ρ hρ ch hch h) hT⟩
    have hX : finrank (ZMod g.1.field.p)
        (spanVecs (decFp g.1.field.p) (g.1.d i) (zL2 C g.1 i g.1.x)) = zD C g.1 i g.1.x :=
      (rank_eq_finrank_spanVecs _ _).symm
    have hprop : ∃ σ : g.1.H, (spanVecs (decFp g.1.field.p) (g.1.d i)
        (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.x))).map (Matrix.toLin' (ρ i σ)) ≠
        spanVecs (decFp g.1.field.p) (g.1.d i)
          (xPerp g.1.field.p (g.1.d i) (zL2 C g.1 i g.1.x)) := by
      refine GroupIso.W12T.exists_move (hirr i hi) hρ ?_ ?_
      · rw [GroupIso.W12T.xPerp_spec, Ne, GroupIso.W12T.perp_eq_bot_iff]
        intro htop
        rw [htop, finrank_top, finrank_fin_fun] at hX
        omega
      · rw [GroupIso.W12T.xPerp_spec, Ne, GroupIso.W12T.perp_eq_top_iff]
        intro hbot
        rw [hbot, finrank_bot] at hX
        omega
    have hfac : ArgFactorAt R g i := fun ρ' hρ' σ τ he => hf.args ρ' hρ' σ τ he i hi
    rw [ho]
    refine ⟨fun o ho' => ?_, fun h => by simp at h⟩
    simp only [Option.some.injEq] at ho'
    subst ho'
    refine ⟨⟨fun g' h => by simp at h, fun _ => ?_⟩, fun _ => charge_coreOf2 C g _⟩
    exact GroupIso.W12T.coreOf_ok hg hfac hρ
      (GroupIso.W12T.subTr_spec hfr hI (by omega) ρ hρ _ _) hcov hprop
  · -- a dimension mismatch
    have ho : kerO fr C i g = emptyExt := by simp [kerO, hxy]
    rw [ho]
    refine emptyExt_of_post (empty_inv hg hρ
      (fun u => finrank (ZMod g.1.field.p) (Submodule.span (ZMod g.1.field.p)
        (zSet2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
          (slcN g.1.d i u))) = zD C g.1 i g.1.x)
      (fun h u => by rw [finrank_zC_act hg hC hρ hi hirr hS h u])
      (fun u j hj => by rw [zC_add hg hC hρ hi hirr hS u j hj])
      (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h) ?_)
    rw [← zD_eq hg hC hρ hi hirr hS, ← zD_eq hg hC hρ hi hirr hS]
    exact fun h => hxy (h.1 rfl).symm

end GroupIso.W18Paired
