import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.ZMath
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupExit
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.ZeroCall
import GroupIso.ThreeTensor.TTI2.Deep.T.T4

/-!
# The balanced one-pair pattern: a proper nonzero kernel of the field-value map

The first case of `tensor:g7-field-value-exits` (proof of `tensor:g7-field-value-exits`: "every
solution carries `ker λ_x` to `ker λ_y`. A dimension mismatch rejects the comparison. If
`0 < ker λ_x < A_i`, compute their complete subspace transporter using Corollary
`transport:frames`. [...] The subgroup `K = Stab_H(ker λ_x)` is proper because `A_i` is
irreducible. This is one coset") in the balanced one-pair pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`), on the comparison `g = W9Deep.tCall C f` of a call `f` on which Step G7
runs, with unpaired argument `i` and no failing triple.

The kernel of the field-value map modulo `𝕂` on the marks is the set `W18Bal.zSet` of marks with
a scalar (`TTI2/Deep/W18Bal/ZMath.lean`); it is computed from the scalar tests of
`TTI2/Deep/W17Bal/Alg.lean`, without constructing the common field. The marks transform by
`ξ ↦ ρ_i(h⁻¹)ᵀ ξ`, so the transporter is computed for the orthogonal complements in `V_i`
(`W12T.xPerp`, `W12T.perp_map`), which `ρ_i(h)` carries.

* `zL C I i t`: the listed marks with a listed scalar passing the test; `span_zL`: they span
  `zSet`;
* `z0 C I i t`: they span zero; `z0_iff`: this holds iff every mark with a scalar is zero;
* `kerOut fr C i g`: the outcome of the subspace transporter of the complements
  (`W12T.subTr`, `W12T.coreOf`);
* `kerOut_ok`: when no triple of the source fails, the source lies outside the explicitly tested
  domain, and some nonzero mark of the source has a scalar, the outcome is correct with at most one
  candidate coset (emptiness on a dimension mismatch, otherwise one coset of the stabilizer of
  the kernel, a proper subgroup since `V_i` is irreducible);
* `zEmpty_ok`: if every mark of the source with a scalar is zero and some nonzero mark of the target
  has one, the transporter is empty.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix Module
open GroupIso.W17Bal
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
open GroupIso.W16Pair (ExtOut ExtOK pairB)
open GroupIso.GroupIsoSec.ModAlg (allVecs)

/-! ### The algorithm -/

/-- **The listed marks with a scalar**: the marks `ξ` of `V_i` (all of them when `p^{d_i}` is
within the budget) with a listed scalar `c ∈ 𝕂` such that `3 rank(T(ξ) - c N₀) < d_j`. -/
noncomputable def zL (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : List FVec :=
  (allVecs I.field.p (I.d i) I.budget).filter fun ξ => (kAll C I i).any fun c => goodB C I i t ξ c

/-- **The marks with a scalar span zero.** -/
noncomputable def z0 (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : Bool :=
  (FpLA.spanBasis I.field.p (I.d i) (zL C I i t)).isEmpty

/-- **The kernel case** (`tensor:g7-field-value-exits`): the subspace transporter of the orthogonal
complements in `V_i` of the spans of the marks with a scalar of the source and the target, as one
candidate coset or emptiness. -/
noncomputable def kerOut (fr : FramesInst → TransOut) (C i : ℕ) (g : CallSt) : ExtOut :=
  (some (none, coreOf g.1.m (subTr fr g.1 i (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.x))
    (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.y)))), false, [], [])

/-! ### Listed spans -/

/-- The computed basis of a span is empty iff the span is zero. -/
theorem isEmpty_spanBasis {p : ℕ} [Fact p.Prime] (n : ℕ) (X : List FVec) :
    (FpLA.spanBasis p n X).isEmpty = true ↔ spanVecs (decFp p) n X = ⊥ := by
  rw [← FpLA.spanBasis_span (p := p) n X, List.isEmpty_iff]
  constructor
  · intro h; rw [h]; simp [spanVecs]
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hli := FpLA.spanBasis_linearIndependent (p := p) n X
    apply hli.ne_zero ⟨i, hi⟩
    have : decVec (decFp p) n (FpLA.spanBasis p n X)[i] ∈
        spanVecs (decFp p) n (FpLA.spanBasis p n X) :=
      Submodule.subset_span ⟨_, List.getElem_mem hi, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hi hirr hS

/-- **The listed marks with a scalar span the span of `zSet`.** -/
theorem span_zL (t : FVec) :
    spanVecs (decFp g.1.field.p) (g.1.d i) (zL C g.1 i t) =
      Submodule.span (ZMod g.1.field.p) (zSet (Dh C g ρ) (ρ (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))) := by
  have hb := GroupIso.W4Deep.pd_le_budget hg hi
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨-, hany⟩ := List.mem_filter.1 hv
    obtain ⟨c, hc, hgc⟩ := List.any_eq_true.1 hany
    exact Submodule.subset_span ⟨_, kAll_mem hg hC hρ hirr hc, (goodB_iff hg hi t v c).1 hgc⟩
  · refine Submodule.span_le.2 ?_
    intro ξ hξ
    obtain ⟨c, hc, hgood⟩ := hξ
    obtain ⟨w, hw, rfl⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb ξ
    obtain ⟨c', hc', e⟩ := kAll_complete hg hC hρ hirr hS hc
    have hmem : w ∈ zL C g.1 i t := List.mem_filter.2 ⟨hw, List.any_eq_true.2
      ⟨c', hc', (goodB_iff hg hi t w c').2 (by rw [e]; exact hgood)⟩⟩
    exact Submodule.subset_span ⟨w, hmem, rfl⟩

/-- **The test `z0` decides whether every mark with a scalar is zero.** -/
theorem z0_iff (t : FVec) :
    z0 C g.1 i t = true ↔ ∀ ξ ∈ zSet (Dh C g ρ) (ρ (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)), ξ = 0 := by
  rw [z0, isEmpty_spanBasis, span_zL hg hC hρ hi hirr hS, Submodule.span_eq_bot]

end Spec

/-! ### Covariance at the call -/

section Cov

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  {i : ℕ} (hi : i < 3) (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hirr hi hpo hS

/-- **Every solution carries the marks with a scalar of the source to those of the target**
(`tensor:g7-field-value-exits`): for `ρ_h x + c(h) = y` with `c(h) ∈ J(Z)`, `zSet` of the target is the image
of `zSet` of the source under `ξ ↦ ρ_i(h⁻¹)ᵀ ξ`. -/
theorem zSet_sol {ch : g.1.H → Fin g.1.D → ZMod g.1.field.p} (h : g.1.H)
    (hc : ch h ∈ jSpan C g)
    (hT : g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + ch h =
      decVec (decFp g.1.field.p) g.1.D g.1.y) :
    zSet (Dh C g ρ) (ρ (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y)) =
      (fun ξ => (ρ i h⁻¹)ᵀ *ᵥ ξ) '' zSet (Dh C g ρ) (ρ (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) := by
  have hJ := (mem_jSpan_iff hg hC hρ hirr hi hpo (ch h)).1 hc
  rw [← hT, slcN_add, zSet_addJ hS hJ, slcN_L hg.shape hi ρ h, zSet_act hS]

/-- **The listed spans of the complements are carried by `ρ_i(h)`.** -/
theorem perp_sol {ch : g.1.H → Fin g.1.D → ZMod g.1.field.p} (h : g.1.H)
    (hc : ch h ∈ jSpan C g)
    (hT : g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + ch h =
      decVec (decFp g.1.field.p) g.1.D g.1.y) :
    (spanVecs (decFp g.1.field.p) (g.1.d i) (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.x))).map
        (Matrix.toLin' (ρ i h)) =
      spanVecs (decFp g.1.field.p) (g.1.d i) (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.y)) := by
  rw [GroupIso.W12T.xPerp_spec, GroupIso.W12T.xPerp_spec, span_zL hg hC hρ hi hirr hS,
    span_zL hg hC hρ hi hirr hS, zSet_sol hg hC hρ hirr hi hpo hS h hc hT]
  have e : (fun ξ => (ρ i h⁻¹)ᵀ *ᵥ ξ) = ⇑(Matrix.toLin' (ρ i h⁻¹)ᵀ) := by
    funext ξ; rw [Matrix.toLin'_apply]
  rw [e, Submodule.span_image]
  exact (GroupIso.W12T.perp_map (ρ i h) (ρ i h⁻¹)
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
    _).symm

end Cov

/-! ### Correctness -/

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- **A subspace match has at most one candidate coset.** -/
theorem charge_coreOf' (C : ℕ) (g : CallSt) (a : TransOut) :
    G7Charge C g (locOf g (coreOf g.1.m a)) := by
  intro pl hpl
  obtain ⟨h1, -, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  left
  rcases a with _ | ⟨u, gs⟩
  · simp [coreOf] at h1
  · simp [coreOf, GroupIso.W11DeepT.planT]

/-- **The kernel case is correct** (`tensor:g7-field-value-exits`): on the comparison of Step G7 in the
balanced one-pair pattern with unpaired argument `i`, if no triple of marks of the source fails
the test, the source lies outside the explicitly tested domain, and some nonzero mark of the source
has a scalar (`z0 = false`), then `kerOut` meets `W16Pair.ExtOK` with at most one candidate coset:
the marks with a scalar form a proper nonzero subspace of `V_i^*` (`W18Bal.zSub`), carried by every
solution to that of the target (`perp_sol`), and its complement in `V_i` is moved by some
element of `H` (`V_i` is irreducible). The algorithm `fr` is any algorithm of `transport:frames`
with `r = 2`, `κ = β = 0`, `c = 1`. -/
theorem kerOut_ok {C₀ : ℕ} {fr : FramesInst → TransOut}
    (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C₀ → J.Spec (fr J))
    (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C (tCall C f).1 i' = false)
    (hox : inOm C (tCall C f).1 i (tCall C f).1.x = false)
    (htx : tupB C (tCall C f).1 i (tCall C f).1.x = false)
    (hzx : z0 C (tCall C f).1 i (tCall C f).1.x = false) :
    ExtOK R C f (kerOut fr C i (tCall C f)) := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup hC hf hpi
  have hirr : ∀ k < 3, IrredArg g k := fun k hk => hf.irr k hk
  have hI : g.1.ValidFp 3 := hg.ok.1
  have h3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hneed := three_sub_needT_lt hg hC hρ hirr hS
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  set Tx := slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)
  -- every triple of the source passes
  have hall : ∀ S, TPass (Dh C g ρ) (ρ (othJ i)) N₀ (needT C g.1 i) Tx S := by
    intro S
    by_contra hn
    have := (tupB_iff hg hC hρ hi hirr hS g.1.x).2 ⟨S, hn⟩
    rw [htx] at this
    exact Bool.false_ne_true this
  have hspan : spanVecs (decFp g.1.field.p) (g.1.d i) (zL C g.1 i g.1.x) =
      zSub (Dh C g ρ) (ρ (othJ i)) N₀ hS hneed Tx hall :=
    (span_zL hg hC hρ hi hirr hS g.1.x).trans (span_zSet hS hneed Tx hall)
  -- the transporter maps the complements
  have hcov : ∀ σ ∈ GroupIso.Deg2.Alg.tr g g.1.m, ∃ h : g.1.H, h.1 = σ ∧
      (spanVecs (decFp g.1.field.p) (g.1.d i)
        (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.x))).map (Matrix.toLin' (ρ i h)) =
      spanVecs (decFp g.1.field.p) (g.1.d i) (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.y)) := by
    intro σ hσ
    obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
    obtain ⟨h, rfl, hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
    exact ⟨h, rfl, perp_sol hg hC hρ hirr hi hpo hS h (hf.input.2 ρ hρ ch hch h) hT⟩
  -- the complement of the source is moved by some element
  have hprop : ∃ σ : g.1.H, (spanVecs (decFp g.1.field.p) (g.1.d i)
      (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.x))).map (Matrix.toLin' (ρ i σ)) ≠
      spanVecs (decFp g.1.field.p) (g.1.d i) (xPerp g.1.field.p (g.1.d i) (zL C g.1 i g.1.x)) := by
    refine GroupIso.W12T.exists_move (hirr i hi) hρ ?_ ?_
    · rw [GroupIso.W12T.xPerp_spec, Ne, GroupIso.W12T.perp_eq_bot_iff, hspan]
      intro htop
      have hom : Tx ∈ Om (ρ (othJ i)) (Dh C g ρ) N₀ := fun ξ => by
        have : ξ ∈ zSub (Dh C g ρ) (ρ (othJ i)) N₀ hS hneed Tx hall := by rw [htop]; trivial
        exact this
      have := (inOm_iff hg hC hρ hi hirr hS g.1.x).2 hom
      rw [hox] at this
      exact Bool.false_ne_true this
    · rw [GroupIso.W12T.xPerp_spec, Ne, GroupIso.W12T.perp_eq_top_iff]
      intro hbot
      have := (isEmpty_spanBasis (p := g.1.field.p) (g.1.d i) (zL C g.1 i g.1.x)).2 hbot
      rw [← z0, hzx] at this
      exact Bool.false_ne_true this
  have hfac : ArgFactorAt R g i := fun ρ' hρ' σ τ he => hf.args ρ' hρ' σ τ he i hi
  refine ⟨fun o ho => ?_, fun h => by simp [kerOut] at h⟩
  simp only [kerOut, Option.some.injEq] at ho
  subst ho
  refine ⟨⟨fun g' h => by simp at h, fun _ => ?_⟩, fun _ => charge_coreOf' C g _⟩
  exact GroupIso.W12T.coreOf_ok hg hfac hρ
    (GroupIso.W12T.subTr_spec hfr hI (by omega) ρ hρ _ _) hcov hprop

/-- **Emptiness when only the target has a nonzero mark with a scalar** (`tensor:g7-field-value-exits`:
every solution carries `ker λ_x` to `ker λ_y`; a dimension mismatch rejects the comparison). -/
theorem zEmpty_ok (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C (tCall C f).1 i' = false)
    (hzx : z0 C (tCall C f).1 i (tCall C f).1.x = true)
    (hzy : z0 C (tCall C f).1 i (tCall C f).1.y = false) :
    ExtOK R C f emptyExt := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup hC hf hpi
  have hirr : ∀ k < 3, IrredArg g k := fun k hk => hf.irr k hk
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  refine emptyExt_of_post (empty_pred hg hC hρ hirr hi hpo
    (fun X => ∀ ξ ∈ zSet (Dh C g ρ) (ρ (othJ i)) N₀ X, ξ = 0) (fun h X => ?_)
    (fun X j hj => by rw [zSet_addJ hS hj]) ?_
    (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h))
  · rw [zSet_act hS]
    constructor
    · intro hz ξ hξ
      have h0 : (ρ i h⁻¹)ᵀ *ᵥ ξ = 0 := hz _ ⟨ξ, hξ, rfl⟩
      rw [← mark_surj (ρ i) h⁻¹ ξ, inv_inv, h0, Matrix.mulVec_zero]
    · rintro hz _ ⟨ξ, hξ, rfl⟩
      show (ρ i h⁻¹)ᵀ *ᵥ ξ = 0
      rw [hz ξ hξ, Matrix.mulVec_zero]
  · rw [← z0_iff hg hC hρ hi hirr hS, ← z0_iff hg hC hρ hi hirr hS, hzx, hzy]
    simp

end GroupIso.W18Bal
