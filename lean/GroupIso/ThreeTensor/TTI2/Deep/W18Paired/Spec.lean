import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Alg

/-!
# The patterns with at least two pairs: the list algorithm decides the domain

Correctness of the list algorithm of `TTI2/Deep/W18Paired/Alg.lean` on a call with irreducible
arguments and a paired argument pair `(j, l)` with slices along `i` (`tensor:affine-reduction`), for the setting of `W17Bal.Bridge` (`D̂ = W12Cubic.Dh`, `N₀` the first listed basis
vector of `B_i`) and the insertions of the other pairs of `W18Paired.Bridge`:

* `decMat_conI`: the listed contraction decodes to `T(ξ)`;
* `spanVecs_uGen`: the listed columns span `U_ξ` (`W18Paired.Uof`);
* `wOf_eq_ker`, `spanVecs_wKer`: `W_ξ` (`W18Paired.Wof`) is the kernel of the listed rows, spanned
  by the listed kernel basis;
* `defL_eq`: the listed defect is `W18Paired.defect`;
* `goodP_iff`, `inOmP_iff`: the tests decide `W18Paired.Good2` and `W18Paired.Om2`;
* `decMat_cLP`, `decVec_piLP`: the listed scalar of a mark and the listed scalar pairing parameter
  decode to `W18Paired.cOf2` and `W18Paired.piT2`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Matrix Module
open GroupIso.Deg2.Alg (CallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL jPart zDim lcC1)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (commSub)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.Deg2.Alg2.FpA (dotP colL vel unitV getD_map_range decFp_singleton cast_dotP)
open GroupIso.W17Bal (Ten con slcN unslcN D_eq slcN_add slcN_smul resL resI kAll n0L kDN rDN sDN
  decMat_resL decMat_matV eta0 Setting kAll_mem kAll_complete con_add dig_spec kD rD sD)

/-! ### Lists of vectors -/

section Lists

variable {p : ℕ} [Fact p.Prime]

theorem decMat_nil (n m : ℕ) : decMat (decFp p) n m ([] : FMat) = 0 := by
  ext r s; simp [decMat, decFp]

/-- The product of a decoded matrix with a vector, row by row. -/
theorem decMat_mulVec_apply (n m : ℕ) (L : FMat) (v : Fin m → ZMod p) (z : Fin n) :
    (decMat (decFp p) n m L *ᵥ v) z = decVec (decFp p) m (L.getD z []) ⬝ᵥ v := rfl

/-- **A vector is in the kernel of the decoded rows** iff it is orthogonal to every row. -/
theorem decMat_mulVec_eq_zero_iff (m : ℕ) (L : FMat) (v : Fin m → ZMod p) :
    decMat (decFp p) L.length m L *ᵥ v = 0 ↔ ∀ r ∈ L, decVec (decFp p) m r ⬝ᵥ v = 0 := by
  constructor
  · intro h r hr
    obtain ⟨z, hz, rfl⟩ := List.getElem_of_mem hr
    have := congrFun h ⟨z, hz⟩
    rw [decMat_mulVec_apply, List.getD_eq_getElem _ _ hz] at this
    exact this
  · intro h
    funext z
    rw [decMat_mulVec_apply, List.getD_eq_getElem _ _ z.2]
    exact h _ (List.getElem_mem _)

/-- **The rank of a list of rows is the dimension of their span.** -/
theorem rank_eq_finrank_spanVecs (m : ℕ) (L : FMat) :
    FpLA.rank p L.length m L = finrank (ZMod p) (spanVecs (decFp p) m L) := by
  rw [FpLA.rank_eq, Matrix.rank_eq_finrank_span_row,
    show spanVecs (decFp p) m L = _ from GroupIso.MatrixGroup.LC.vecSpan_eq_span_range (p := p) m L]
  have e : (decMat (decFp p) L.length m L) = fun k : Fin L.length => decVec (decFp p) m L[k] := by
    funext z c
    show decFp p ((L.getD z []).getD c []) = _
    rw [List.getD_eq_getElem _ _ z.2]
    rfl
  rw [← e]
  rfl

theorem spanVecs_append (m : ℕ) (L L' : List FVec) :
    spanVecs (decFp p) m (L ++ L') = spanVecs (decFp p) m L ⊔ spanVecs (decFp p) m L' := by
  rw [spanVecs, spanVecs, spanVecs, ← Submodule.span_union]
  congr 1
  ext v
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨w, hw | hw, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨w, Or.inl hw, rfl⟩
    · exact ⟨w, Or.inr hw, rfl⟩

theorem decVec_mulVL (n m : ℕ) (X : FMat) (q : FVec) :
    decVec (decFp p) n (mulVL p n m X q) = decMat (decFp p) n m X *ᵥ decVec (decFp p) m q := by
  funext r
  simp only [decVec, mulVL]
  rw [getD_map_range _ _ r.2, decFp_singleton, cast_dotP]
  rfl

theorem spanVecs_map_mulVL (n m : ℕ) (X : FMat) (L : List FVec) :
    spanVecs (decFp p) n (L.map (mulVL p n m X)) =
      (spanVecs (decFp p) m L).map (decMat (decFp p) n m X).mulVecLin := by
  rw [spanVecs, spanVecs, Submodule.map_span]
  congr 1
  ext v
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (decVec_mulVL n m X q).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, decVec_mulVL n m X q⟩

theorem decVec_colL (n m : ℕ) (M : FMat) {s : ℕ} (hs : s < m) :
    decVec (decFp p) n (colL n s M) = decMat (decFp p) n m M *ᵥ Pi.single ⟨s, hs⟩ 1 := by
  funext r
  rw [Matrix.mulVec_single_one]
  simp only [decVec, colL]
  rw [getD_map_range _ _ r.2]
  rfl

end Lists

/-! ### The contractions -/

theorem con_smul_ten {K : Type*} [Field K] {m a b : ℕ} (c : K) (T : Ten K m a b)
    (ξ : Fin m → K) : con (c • T) ξ = c • con T ξ := by
  simp [con, Finset.smul_sum, smul_smul, mul_comm]

theorem con_zero_ten {K : Type*} [Field K] {m a b : ℕ} (ξ : Fin m → K) :
    con (0 : Ten K m a b) ξ = 0 := by
  simp [con]

theorem length_conI (I : QTMTInst) (i : ℕ) (ξ t : FVec) :
    (conI I i ξ t).length = I.d (othJ i) := by
  simp [conI, resL]

/-- **The listed contraction decodes to `T(ξ)`.** -/
theorem decMat_conI {I : QTMTInst} [Fact I.field.p.Prime] (hD : I.D = I.d 0 * I.d 1 * I.d 2)
    {i : ℕ} (hi : i < 3) (ξ t : FVec) :
    decMat (decFp I.field.p) (I.d (othJ i)) (I.d (othL i)) (conI I i ξ t) =
      con (slcN I.d i (decVec (decFp I.field.p) I.D t)) (decVec (decFp I.field.p) (I.d i) ξ) := by
  rw [conI, decMat_resL I.d hi hD, decMat_nil, Matrix.zero_mul, sub_zero]

/-! ### The subspaces at a call -/

variable {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) [Fact g.1.field.p.Prime]

section Sub

variable {i : ℕ} (hi : i < 3)
include hg hi

/-- **The listed columns span `U_ξ`.** -/
theorem spanVecs_uGen (ξ : FVec) :
    spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (uGen C g.1 i ξ) =
      Uof (jSl C g i (othL i)) (decVec (decFp g.1.field.p) (g.1.d i) ξ) := by
  have hD := D_eq hg.shape
  set ξ' := decVec (decFp g.1.field.p) (g.1.d i) ξ
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht, hr'⟩ := List.mem_flatMap.1 hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr'
    rw [SetLike.mem_coe, decVec_colL _ _ _ (List.mem_range.1 hs), decMat_conI hD hi]
    exact Submodule.subset_span ⟨_, ⟨_, Submodule.subset_span ⟨t, ht, rfl⟩, rfl⟩, _, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨T, ⟨t', ht', rfl⟩, v, rfl⟩
    rw [SetLike.mem_coe]
    revert v
    refine Submodule.span_induction (p := fun t' _ => ∀ v, con (slcN g.1.d i t') ξ' *ᵥ v ∈
      spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (uGen C g.1 i ξ)) ?_ ?_ ?_ ?_ ht'
    · rintro _ ⟨t, ht, rfl⟩ v
      rw [← decMat_conI hD hi, ← Finset.univ_sum_single v, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [show (Pi.single s (v s) : Fin (g.1.d (othL i)) → ZMod g.1.field.p) =
        v s • Pi.single s 1 by ext k; simp [Pi.single_apply], Matrix.mulVec_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨colL (g.1.d (othJ i)) s
        (conI g.1 i ξ t), ?_, decVec_colL _ _ _ s.2⟩)
      exact List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨s, List.mem_range.2 s.2, rfl⟩⟩
    · intro v
      rw [GroupIso.W18Paired.slcN_zero, con_zero_ten, Matrix.zero_mulVec]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy v
      rw [slcN_add, con_add, Matrix.add_mulVec]
      exact Submodule.add_mem _ (hx v) (hy v)
    · intro c x _ hx v
      rw [slcN_smul, con_smul_ten, Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (hx v)

/-- **`W_ξ` is the kernel of the listed rows.** -/
theorem wOf_eq_ker (ξ : FVec) :
    Wof (jSl C g i (othJ i)) (decVec (decFp g.1.field.p) (g.1.d i) ξ) =
      LinearMap.ker (decMat (decFp g.1.field.p) (wRows C g.1 i ξ).length (g.1.d (othL i))
        (wRows C g.1 i ξ)).mulVecLin := by
  have hD := D_eq hg.shape
  set ξ' := decVec (decFp g.1.field.p) (g.1.d i) ξ
  have hgen : ∀ v : Fin (g.1.d (othL i)) → ZMod g.1.field.p,
      decMat (decFp g.1.field.p) (wRows C g.1 i ξ).length (g.1.d (othL i)) (wRows C g.1 i ξ) *ᵥ v
        = 0 ↔ ∀ t ∈ jPart C g.1 (othJ i),
          con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) ξ' *ᵥ v = 0 := by
    intro v
    rw [decMat_mulVec_eq_zero_iff]
    constructor
    · intro h t ht
      rw [← decMat_conI hD hi, ← length_conI g.1 i ξ t, decMat_mulVec_eq_zero_iff]
      exact fun r hr => h r (List.mem_flatMap.2 ⟨t, ht, hr⟩)
    · intro h r hr
      obtain ⟨t, ht, hr'⟩ := List.mem_flatMap.1 hr
      have := h t ht
      rw [← decMat_conI hD hi, ← length_conI g.1 i ξ t, decMat_mulVec_eq_zero_iff] at this
      exact this r hr'
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hgen, mem_Wof]
  constructor
  · intro h t ht
    exact h _ ⟨_, Submodule.subset_span ⟨t, ht, rfl⟩, rfl⟩
  · rintro h _ ⟨t', ht', rfl⟩
    refine Submodule.span_induction (p := fun t' _ => con (slcN g.1.d i t') ξ' *ᵥ v = 0)
      ?_ ?_ ?_ ?_ ht'
    · rintro _ ⟨t, ht, rfl⟩; exact h t ht
    · rw [GroupIso.W18Paired.slcN_zero, con_zero_ten, Matrix.zero_mulVec]
    · intro x y _ _ hx hy
      rw [slcN_add, con_add, Matrix.add_mulVec, hx, hy, add_zero]
    · intro c x _ hx
      rw [slcN_smul, con_smul_ten, Matrix.smul_mulVec, hx, smul_zero]

/-- **The listed defect is the defect** of the decoded residual. -/
theorem defL_eq (t ξ : FVec) (c : FMat) :
    defL C g.1 i t ξ c = defect (Uof (jSl C g i (othL i)) (decVec (decFp g.1.field.p) (g.1.d i) ξ))
      (Wof (jSl C g i (othJ i)) (decVec (decFp g.1.field.p) (g.1.d i) ξ))
      (decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othL i)) (resI C g.1 i ξ t c)) := by
  have hW := wOf_eq_ker hg hi (C := C) ξ
  have hK : spanVecs (decFp g.1.field.p) (g.1.d (othL i)) (wKer C g.1 i ξ) =
      Wof (jSl C g i (othJ i)) (decVec (decFp g.1.field.p) (g.1.d i) ξ) := by
    rw [hW, wKer, FpLA.kernel_span]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (decMat (decFp g.1.field.p) (wRows C g.1 i ξ).length (g.1.d (othL i))
      (wRows C g.1 i ξ)).mulVecLin
  rw [finrank_fin_fun] at hrn
  have hr2 : FpLA.rank g.1.field.p (wRows C g.1 i ξ).length (g.1.d (othL i)) (wRows C g.1 i ξ) =
      finrank (ZMod g.1.field.p) (LinearMap.range (decMat (decFp g.1.field.p)
        (wRows C g.1 i ξ).length (g.1.d (othL i)) (wRows C g.1 i ξ)).mulVecLin) :=
    FpLA.rank_eq _ _ _
  unfold defL defect
  rw [rank_eq_finrank_spanVecs, xuL, spanVecs_append, spanVecs_map_mulVL, hK,
    spanVecs_uGen hg hi, hr2]
  rw [hW]
  omega

end Sub

/-! ### The tests -/

section Tests

variable {i : ℕ} (hi : i < 3)
include hg hi

/-- **The test of a scalar decides `Good2`.** -/
theorem goodP_iff (t ξ : FVec) (c : FMat) :
    goodP C g.1 i t ξ c = true ↔
      Good2 (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (decVec (decFp g.1.field.p) (g.1.d i) ξ)
        (decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c) := by
  rw [goodP, decide_eq_true_iff, defL_eq hg hi, resI,
    decMat_resL g.1.d hi (D_eq hg.shape), n0L, decMat_matV]
  rfl

variable {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hC hρ hirr hS

/-- **The test of the domain decides `Om2`.** -/
theorem inOmP_iff (t : FVec) :
    inOmP C g.1 i t = true ↔
      slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t) ∈ Om2 (Dh C g ρ) (ρ (othJ i))
        (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) := by
  have hb := GroupIso.W4Deep.pd_le_budget hg hi
  rw [inOmP, List.all_eq_true]
  constructor
  · intro h ξ
    obtain ⟨w, hw, rfl⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb ξ
    obtain ⟨c, hc, hgc⟩ := List.any_eq_true.1 (h w hw)
    exact ⟨_, kAll_mem hg hC hρ hirr hc, (goodP_iff hg hi t w c).1 hgc⟩
  · intro h w _
    obtain ⟨c, hc, hgc⟩ := h (decVec (decFp g.1.field.p) (g.1.d i) w)
    obtain ⟨c', hc', rfl⟩ := kAll_complete hg hC hρ hirr hS hc
    exact List.any_eq_true.2 ⟨c', hc', (goodP_iff hg hi t w c').2 hgc⟩

/-- **The listed scalar of a mark is the scalar part** `c_T(ξ)`. -/
theorem decMat_cLP (t ξ : FVec)
    (hT : slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t) ∈ Om2 (Dh C g ρ) (ρ (othJ i))
      (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (cLP C g.1 i t ξ) =
      cOf2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (decVec (decFp g.1.field.p) (g.1.d i) ξ) := by
  obtain ⟨hc, hgc⟩ := cOf2_spec hT (decVec (decFp g.1.field.p) (g.1.d i) ξ)
  obtain ⟨c', hc', e⟩ := kAll_complete hg hC hρ hirr hS hc
  have hsome : ((kAll C g.1 i).find? (goodP C g.1 i t ξ)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c', hc', (goodP_iff hg hi t ξ c').2 (by rw [e]; exact hgc)⟩
  obtain ⟨c'', hc''⟩ := Option.isSome_iff_exists.1 hsome
  have hg'' := List.find?_some hc''
  have hm'' := List.mem_of_find?_eq_some hc''
  rw [cLP, hc'', Option.getD_some]
  exact (cOf2_eq hS hT (kAll_mem hg hC hρ hirr hm'') ((goodP_iff hg hi t ξ c'').1 hg'')).symm

/-- **The listed scalar pairing parameter decodes to `piT2`.** -/
theorem decVec_piLP (t : FVec)
    (hT : slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t) ∈ Om2 (Dh C g ρ) (ρ (othJ i))
      (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))) :
    decVec (decFp g.1.field.p) g.1.D (piLP C g.1 i t) =
      unslcN g.1.d i g.1.D (piT2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))) := by
  have hD := D_eq hg.shape
  funext z
  obtain ⟨h1, h2, h3, -⟩ := dig_spec g.1.d hi (z := z) (hD ▸ z.2)
  have hz : (z : ℕ) < zDim g.1 := by rw [GroupIso.W9Deep.zDim]; exact hD ▸ z.2
  simp only [decVec, piLP, unslcN]
  rw [getD_map_range _ _ hz, decFp_singleton, dite_eq_left ⟨h1, h2, h3⟩, cast_dotP, piT2,
    Matrix.mul_apply]
  have hc := decMat_cLP hg hi hC hρ hirr hS t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z)) hT
  have hc' : cOf2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
      (Pi.single (⟨kD g.1.d i z, h1⟩ : Fin (g.1.d i)) 1) =
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
        (cLP C g.1 i t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z))) := by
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
  have e2 : ((vel ((cLP C g.1 i t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z))).getD
      (rDN i (g.1.d 1) (g.1.d 2) z) []) u : ℕ) : ZMod g.1.field.p) =
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
        (cLP C g.1 i t (unitV (g.1.d i) (kDN i (g.1.d 1) (g.1.d 2) z))) ⟨rD g.1.d i z, h2⟩ u := rfl
  rw [e1, e2, n0L, decMat_matV]

end Tests

end GroupIso.W18Paired
