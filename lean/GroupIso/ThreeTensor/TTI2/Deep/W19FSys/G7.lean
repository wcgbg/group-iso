import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.Spec
import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.Poly
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupPoly
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.ZeroCall
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.ZMath
import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Kap

/-!
# The compatible field-value systems of Step G7 from the generic construction

The construction of `tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`) applied to the
operators `O_T(ξ) = T(ξ) N₀^{-1}` of `tensor:balanced-pairing-contractions` in the balanced one-pair pattern of `tensor:affine-reduction`,
for the unpaired argument `i` (paired arguments `j = othJ i`, `l = othL i`):

* `g7In`: the instance of `W19FSys.fsGen`: `p`, `n = d_j`, `d₀ = d_i`, the budget, the threshold
  `need = f (a - ⌊a/32⌋)` (`W17Bal.needT`), the listed basis of `𝕂 = End_D̂(V_j)` (`W17Bal.kBas`,
  in normal form) and the listed operators `T(e_t) N₀^{-1}` of the unit vectors of `V_i^*` for the
  source and the target (`W17Bal.opBL`);
* `esL`: the images of all elements of `𝕂` (the combinations of the images of the basis, listed by
  enumeration, `p^{dim 𝕂} ≤ p^{d_j} ≤ budget`), `esL_spec`;
* `fsI`, `fsG7`: the algorithm for the argument `i`, and for the unpaired argument;
  `fsG7_polyTime`;
* `g7_FdHyp`, `g7_OpHyp`, `tAlg_eq_bAlg`, `allPass_of_tupB`: the hypotheses of `fsGen_spec` at a
  call of Step G7 (`𝕂` is a field, the operators decode to `T(ξ) N'` for the inverse `N'` of `N₀`,
  the tuple algebras of `W17Bal` are the algebras `𝓑_S`, and no failing triple means that every
  triple has a field quotient with a large annihilator);
* `fsI_spec`: the conclusion of `W18Bal.g7_field_sys` for the argument `i`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19FSys

open Matrix Module Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 qp_polyTime qdk_polyTime qx_polyTime qbudget_polyTime)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (IrrOn commSub)
open GroupIso.W16Pair (pairB)
open GroupIso.W17Bal (kBas needT opBL tupB tupA eta0 Setting con slcN tAlg TPass TFail QPass opSet
  Ten)
open GroupIso.W17FMaps (bAlg CompSys kapL)
open GroupIso.ThreeTensor.Alg2 (unflatM flatM matOfVec decMat_unflatM unflatM_polyTime)
open GroupIso.GroupIsoSec.CohomAlg2 (unitV)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.MatrixGroup.Alg (unvecR vecR unvecRLin)
open GroupIso.FqLA (getD_map_range)

/-! ### The algorithm -/

/-- **The instance of the generic construction** at a call, for the unpaired argument `i`. -/
noncomputable abbrev g7In (C i : ℕ) (g : CallSt) : FSIn where
  p := g.1.field.p
  n := g.1.d (othJ i)
  d0 := g.1.d i
  budget := g.1.budget
  need := needT C g.1 i
  bF := (kBas C g.1 i).map (unflatM g.1.field.p (g.1.d (othJ i)))
  ox := (List.range (g.1.d i)).map fun k => opBL C g.1 i g.1.x (unitV (g.1.d i) k)
  oy := (List.range (g.1.d i)).map fun k => opBL C g.1 i g.1.y (unitV (g.1.d i) k)

/-- **The images of all elements of `𝕂`**: the combinations `Σ cₜ εₜ` of the listed images of the
basis for the nonzero coefficient vectors (`W17FMaps.kapL`), and `0`. -/
def esL (p L f b : ℕ) (εs : List FMat) : List FMat := kapL p L f b εs ++ [[]]

/-- **The algorithm for the argument `i`.** -/
noncomputable def fsI (C i : ℕ) (g : CallSt) : ℕ × List FMat × List FMat × List FMat :=
  ((fsGen (g7In C i g)).1,
    esL g.1.field.p (fsGen (g7In C i g)).1 (kBas C g.1 i).length g.1.budget
      (fsGen (g7In C i g)).2.1,
    (fsGen (g7In C i g)).2.2.1, (fsGen (g7In C i g)).2.2.2)

/-- **The algorithm for the unpaired argument.** -/
noncomputable def fsG7 (C : ℕ) (g : CallSt) : ℕ × List FMat × List FMat × List FMat :=
  if pairB C g.1 0 then fsI C 0 g else if pairB C g.1 1 then fsI C 1 g else fsI C 2 g

theorem fsG7_eq {C : ℕ} {g : CallSt} {i : ℕ} (hi : i < 3) (hpi : pairB C g.1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false) : fsG7 C g = fsI C i g := by
  interval_cases i
  · simp [fsG7, hpi]
  · simp [fsG7, hpi, hpo 0 (by norm_num) (by norm_num)]
  · simp [fsG7, hpo 0 (by norm_num) (by norm_num), hpo 1 (by norm_num) (by norm_num)]

theorem tupA_eq {C : ℕ} {I : QTMTInst} {i : ℕ} (hi : i < 3) (hpi : pairB C I i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C I i' = false) (t : FVec) : tupA C I t = tupB C I i t := by
  interval_cases i
  · simp [tupA, hpi]
  · simp [tupA, hpi, hpo 0 (by norm_num) (by norm_num)]
  · simp [tupA, hpo 0 (by norm_num) (by norm_num), hpo 1 (by norm_num) (by norm_num)]

/-! ### Polynomial time -/

section Poly

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem g7In_polyTime (i : ℕ) : ComputableInPolyTime (g7In C i) encCallSt FSIn.enc := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hn := (qdk_polyTime (othJ i)).comp hI
  have hd := (qdk_polyTime i).comp hI
  have hb := qbudget_polyTime.comp hI
  have hc := (GroupIso.W17Bal.needT_polyTime hC i).comp hI
  have hk := (GroupIso.W17Bal.kBas_polyTime hC i).comp hI
  simp only [Function.comp_def] at hp hn hd hb hc hk
  have hF : ComputableInPolyTime (fun g : CallSt =>
      (kBas C g.1 i).map (unflatM g.1.field.p (g.1.d (othJ i)))) encCallSt
      (encList QTMTInst.encFMat) :=
    mapWithInput (f := fun (g : CallSt) v => unflatM g.1.field.p (g.1.d (othJ i)) v) hk
      (unflatM_polyTime.comp (g := fun q : CallSt × FVec => (q.1.1.field.p, q.1.1.d (othJ i), q.2))
        ((hp.comp (fst _ _)).prod ((hn.comp (fst _ _)).prod (snd _ _))))
  have hO : ∀ (t : CallSt → FVec), ComputableInPolyTime t encCallSt QTMTInst.encFVec →
      ComputableInPolyTime (fun g : CallSt =>
        (List.range (g.1.d i)).map fun k => opBL C g.1 i (t g) (unitV (g.1.d i) k)) encCallSt
        (encList QTMTInst.encFMat) := by
    intro t ht
    refine mapWithInput (f := fun (g : CallSt) k => opBL C g.1 i (t g) (unitV (g.1.d i) k))
      (show ComputableInPolyTime (fun g : CallSt => List.range (g.1.d i)) encCallSt
        (encList encUnary) by clear hF ht; polytime) ?_
    exact GroupIso.W17Bal.opBL_polyTime' hC i (hI.comp (fst _ _)) (ht.comp (fst _ _))
      (GroupIso.GroupIsoSec.CohomAlg2.unitV_polyTime' (hd.comp (fst _ _)) (snd _ _))
  have hx := hO _ (GroupIso.W9Deep.qx_polyTime.comp hI)
  have hy := hO _ (GroupIso.W18FMaps.qy_polyTime.comp hI)
  exact fsIn_polyTime' hp hn hd hb hc hF hx hy

theorem fsI_polyTime (i : ℕ) : ComputableInPolyTime (fsI C i) encCallSt
    (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) := by
  have hG := fsGen_polyTime.comp (g7In_polyTime hC i)
  simp only [Function.comp_def] at hG
  have hL : ComputableInPolyTime (fun g : CallSt => (fsGen (g7In C i g)).1) encCallSt encUnary :=
    (fst _ _).comp hG
  have hes : ComputableInPolyTime (fun g : CallSt => (fsGen (g7In C i g)).2.1) encCallSt
      (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp hG)
  have hlx : ComputableInPolyTime (fun g : CallSt => (fsGen (g7In C i g)).2.2.1) encCallSt
      (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hG))
  have hly : ComputableInPolyTime (fun g : CallSt => (fsGen (g7In C i g)).2.2.2) encCallSt
      (encList QTMTInst.encFMat) := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hG))
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hb := qbudget_polyTime.comp hI
  have hf := (length_list _).comp ((GroupIso.W17Bal.kBas_polyTime hC i).comp hI)
  simp only [Function.comp_def] at hp hb hf
  have hk := GroupIso.W17FMaps.kapL_polyTime.comp (g := fun g : CallSt =>
    (g.1.field.p, (fsGen (g7In C i g)).1, (kBas C g.1 i).length, g.1.budget,
      (fsGen (g7In C i g)).2.1)) (hp.prod (hL.prod (hf.prod (hb.prod hes))))
  simp only [Function.comp_def] at hk
  have hE : ComputableInPolyTime (fun g : CallSt => esL g.1.field.p (fsGen (g7In C i g)).1
      (kBas C g.1 i).length g.1.budget (fsGen (g7In C i g)).2.1) encCallSt
      (encList QTMTInst.encFMat) := by
    unfold esL
    have := (listAppend QTMTInst.encFMat).comp (hk.prod (const [([] : FMat)]))
    simp only [Function.comp_def] at this
    exact this
  unfold fsI
  exact hL.prod (hE.prod (hlx.prod hly))

/-- **The algorithm runs in polynomial time.** -/
theorem fsG7_polyTime : ComputableInPolyTime (fsG7 C) encCallSt
    (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (GroupIso.W17Bal.pairBal_polyTime hC i).comp hq
  unfold fsG7
  exact ComputableInPolyTime.ite (hp 0) (fsI_polyTime hC 0)
    (ComputableInPolyTime.ite (hp 1) (fsI_polyTime hC 1) (fsI_polyTime hC 2))

end Poly

/-! ### The listed images of `𝕂` -/

section Es

variable {p n L : ℕ} [hp : Fact p.Prime]

theorem ringHom_zmod_smul' {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (φ : A →+* B) (r : ZMod p) (x : A) : φ (r • x) = r • φ x := by
  rw [GroupIso.W15T23.zmod_smul_eq_nsmul, GroupIso.W15T23.zmod_smul_eq_nsmul, map_nsmul]

/-- **The listed images of `𝕂`**: if the `εₜ` are the images under a ring map `ε : 𝔽 → K` of a
listed spanning family of `𝔽` with `p^f ≤ b` elements, `esL` lists exactly the images `ε(c)`. -/
theorem esL_spec {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} (ε : Fd →+* K)
    {bF εs : List FMat} {b : ℕ}
    (hE : Subalgebra.toSubmodule Fd =
      Submodule.span (ZMod p) {M | ∃ N ∈ bF, decMat (decFp p) n n N = M})
    (hb : p ^ bF.length ≤ b)
    (hε : ∀ (x : Fd) (i : ℕ), i < bF.length →
      (x : Matrix (Fin n) (Fin n) (ZMod p)) = decMat (decFp p) n n (bF.getD i []) →
      (ε x : Matrix (Fin L) (Fin L) (ZMod p)) = decMat (decFp p) L L (εs.getD i [])) :
    (∀ c : Fd, ∃ e ∈ esL p L bF.length b εs,
      decMat (decFp p) L L e = ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p))) ∧
    (∀ e ∈ esL p L bF.length b εs, ∃ c : Fd,
      decMat (decFp p) L L e = ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p))) := by
  classical
  set f := bF.length with hf
  have hmem : ∀ i : Fin f, decMat (decFp p) n n (bF.getD i []) ∈ Fd := by
    intro i
    have : decMat (decFp p) n n (bF.getD i []) ∈ Subalgebra.toSubmodule Fd := by
      rw [hE]
      exact Submodule.subset_span ⟨_, GroupIso.W15T23.getD_mem' i.2, rfl⟩
    exact this
  let B : Fin f → Fd := fun i => ⟨_, hmem i⟩
  have hval : ∀ c : FVec, decMat (decFp p) L L (unflatM p L
      (GroupIso.ThreeTensor.W3Cubic.comboP p (L * L)
        (((List.range f).map fun i => εs.getD i []).map (flatM p L)) c)) =
      ((ε (∑ i : Fin f, decVec (decFp p) f c i • B i) : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
    intro c
    rw [GroupIso.W17FMaps.decMat_kapElt]
    show _ = K.val (ε _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ringHom_zmod_smul', map_smul]
    congr 1
    exact (hε (B i) i i.2 rfl).symm
  have hzero : decMat (decFp p) L L ([] : FMat) = ((ε 0 : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
    rw [map_zero, dec_nil]; rfl
  constructor
  · intro c
    by_cases hc : c = 0
    · exact ⟨[], List.mem_append_right _ (List.mem_singleton_self _), by rw [hc]; exact hzero⟩
    have hcs : (c : Matrix (Fin n) (Fin n) (ZMod p)) ∈
        Submodule.span (ZMod p) (Set.range fun i : Fin f => decMat (decFp p) n n (bF.getD i [])) := by
      have h1 : (c : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Subalgebra.toSubmodule Fd := c.2
      rw [hE] at h1
      refine (Submodule.span_le.2 ?_ : _ ≤ _) h1
      rintro _ ⟨N, hN, rfl⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hN
      exact Submodule.subset_span ⟨⟨l, hl⟩, by
        show decMat (decFp p) n n (bF.getD l []) = _
        rw [List.getD_eq_getElem _ _ hl]⟩
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hcs
    have hcx : ∑ i, cf i • B i = c := by
      apply Subtype.ext
      rw [show ((∑ i, cf i • B i : Fd) : Matrix (Fin n) (Fin n) (ZMod p)) =
        ∑ i, cf i • (B i : Matrix (Fin n) (Fin n) (ZMod p)) by simp]
      exact hcf
    obtain ⟨w, hw, hwd⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb cf
    refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, rfl⟩), ?_⟩
    · rw [decide_eq_true_iff, GroupIso.W17FMaps.rank_pos_iff, hwd]
      rintro rfl
      apply hc
      rw [← hcx]; simp
    · rw [hval, hwd, hcx]
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 he
      exact ⟨_, hval w⟩
    · rw [List.mem_singleton] at he
      exact ⟨0, he ▸ hzero⟩

end Es

/-! ### The tuple algebras are the algebras of triples -/

/-- **The tuple algebra of `W17Bal` is `𝓑_S`** for the operators `ξ ↦ T(ξ) N'`, `N'` the inverse
of `N₀`. -/
theorem tAlg_eq_bAlg {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b : ℕ} {D : Subgroup G}
    {A : G →* Matrix (Fin a) (Fin a) (ZMod p)} {N₀ : Matrix (Fin a) (Fin b) (ZMod p)}
    {N' : Matrix (Fin b) (Fin a) (ZMod p)} (hN : N₀ * N' = 1) (hN' : N' * N₀ = 1)
    (T : Ten (ZMod p) m a b) (S : Fin 3 → Fin m → ZMod p) :
    tAlg D A N₀ T S = bAlg (commSub D A) (fun ξ => con T ξ * N') S := by
  unfold tAlg bAlg
  congr 1
  ext M
  simp only [Set.mem_union, SetLike.mem_coe, Set.mem_range, opSet, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ⟨fun ⟨k, hk⟩ => ⟨k, ?_⟩, fun ⟨k, hk⟩ => ⟨k, ?_⟩⟩
  · rw [← hk, Matrix.mul_assoc, hN, Matrix.mul_one]
  · rw [← hk, Matrix.mul_assoc, hN', Matrix.mul_one]

/-- `𝕂 = End_D(V)` is a field for `V` irreducible under `D` (Schur's lemma and Wedderburn's little
theorem). -/
theorem comm_isField {K G : Type*} [Field K] [Finite K] [Group G] {a : ℕ} {D : Subgroup G}
    {A : G →* Matrix (Fin a) (Fin a) K} (hA : IrrOn D A) (ha : 0 < a) : IsField (commSub D A) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nontrivial (commSub D A) := ⟨⟨0, 1, fun h => by
    have h1 := congrArg Subtype.val h
    exact (one_ne_zero (α := Matrix (Fin a) (Fin a) K)) (by simpa using h1.symm)⟩⟩
  let _ : DivisionRing (commSub D A) := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl (GroupIso.W16Jz.isUnit_of_mem_comm hA x h)
  have : Finite (Matrix (Fin a) (Fin a) K) := inferInstanceAs (Finite (Fin a → Fin a → K))
  exact (littleWedderburn _).toIsField

/-! ### The hypotheses at a call of Step G7 -/

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [hp : Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))

include hg hC hρ hirr in
/-- The listed basis spans `𝕂`. -/
theorem g7_E : Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i))) =
    (gfI (g7In C i g)).E := by
  have hK := GroupIso.W17Bal.mem_kSpan_iff (i := i) hg hC hρ hirr
  ext X
  show X ∈ commSub (Dh C g ρ) (ρ (othJ i)) ↔ X ∈ Submodule.span (ZMod g.1.field.p)
    {x | ∃ A ∈ (kBas C g.1 i).map (unflatM g.1.field.p (g.1.d (othJ i))),
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) A = x}
  constructor
  · intro hX
    have hv : vecR X ∈ spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othJ i))
        (kBas C g.1 i) := (hK _).2 (by rw [GroupIso.MatrixGroup.Alg.unvecR_vecR]; exact hX)
    have hle : (spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othJ i)) (kBas C g.1 i)).map
        (unvecRLin (ZMod g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))).toLinearMap ≤
        Submodule.span (ZMod g.1.field.p)
          {x | ∃ A ∈ (kBas C g.1 i).map (unflatM g.1.field.p (g.1.d (othJ i))),
            decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) A = x} := by
      rw [spanVecs, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨unflatM g.1.field.p (g.1.d (othJ i)) v,
        List.mem_map_of_mem hv, by rw [decMat_unflatM]; rfl⟩
    have := hle ⟨vecR X, hv, rfl⟩
    rwa [show (unvecRLin (ZMod g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))).toLinearMap
      (vecR X) = X from GroupIso.MatrixGroup.Alg.unvecR_vecR X] at this
  · intro hX
    refine (Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule
      (commSub (Dh C g ρ) (ρ (othJ i)))) hX
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hA
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, decMat_unflatM]
    exact (hK _).1 (Submodule.subset_span ⟨v, hv, rfl⟩)

include hg hC hρ hirr hS in
/-- **The hypotheses on the scalar field `𝕂`** at a call of Step G7. -/
theorem g7_FdHyp : FdHyp (g7In C i g) (commSub (Dh C g ρ) (ρ (othJ i))) := by
  have hd0 : 0 < g.1.d (othJ i) := Nat.pos_of_ne_zero fun h0 => hS.ne (Matrix.ext fun r _ =>
    absurd r.2 (by have := r.2; omega))
  have h3 := GroupIso.W17Bal.three_sub_needT_lt hg hC hρ hirr hS
  have hle : needT C g.1 i ≤ g.1.d (othJ i) := by
    unfold needT
    calc GroupIso.W17Bal.fK C g.1 i * (g.1.d (othJ i) / GroupIso.W17Bal.fK C g.1 i -
          g.1.d (othJ i) / GroupIso.W17Bal.fK C g.1 i / 32) ≤
        GroupIso.W17Bal.fK C g.1 i * (g.1.d (othJ i) / GroupIso.W17Bal.fK C g.1 i) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ g.1.d (othJ i) := Nat.mul_div_le _ _
  refine ⟨comm_isField hS.irrA hd0, g7_E hg hC hρ hirr, fun A hA => ?_, hd0,
    GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i), ?_, hle⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hA
    refine ⟨by simp [unflatM], fun r hr => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    refine ⟨rfl, fun a ha => ?_⟩
    rw [List.mem_singleton] at ha
    rw [ha, GroupIso.GroupIsoSec.CohomAlg2.md, ite_eq_left hp.out.pos]
    exact Nat.mod_lt _ hp.out.pos
  · show g.1.d (othJ i) < 2 * needT C g.1 i
    omega

include hg hi hS in
/-- **The hypotheses on the listed operators** at a call of Step G7: the listed operator of the
unit vector `e_t` decodes to `T(e_t) N'`. -/
theorem g7_OpHyp (t : FVec)
    {N' : Matrix (Fin (g.1.d (othL i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)}
    (hN : vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) * N' =
      1) :
    OpHyp (g7In C i g) ((List.range (g.1.d i)).map fun k => opBL C g.1 i t (unitV (g.1.d i) k))
      (fun ξ => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) ξ * N') where
  add u v := by
    show con _ (u + v) * N' = con _ u * N' + con _ v * N'
    rw [GroupIso.W17Bal.con_add_left, Matrix.add_mul]
  smul a v := by
    show con _ (a • v) * N' = a • (con _ v * N')
    rw [GroupIso.W17Bal.con_smul_left, Matrix.smul_mul]
  dec k hk := by
    show decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
      (((List.range (g.1.d i)).map fun k => opBL C g.1 i t (unitV (g.1.d i) k)).getD k []) = _
    rw [getD_map_range (g.1.d i) _ _ hk]
    have e := GroupIso.W17Bal.opBL_mul hg hi hS t (unitV (g.1.d i) k)
    rw [GroupIso.GroupIsoSec.CohomAlg2.decVec_unitV _ _ hk] at e
    calc decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
          (opBL C g.1 i t (unitV (g.1.d i) k)) =
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
          (opBL C g.1 i t (unitV (g.1.d i) k)) *
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) *
            N') := by rw [hN, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, e]

include hg hC hρ hi hirr hS in
/-- **No failing triple**: every triple has a field quotient whose kernel annihilates at least
`need` dimensions (`tensor:affine-reduction`). -/
theorem allPass_of_tupB (t : FVec) (ht : tupB C g.1 i t = false)
    {N' : Matrix (Fin (g.1.d (othL i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)}
    (hN : vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) * N' =
      1)
    (hN' : N' * vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) =
      1) :
    ∀ S : Fin 3 → Fin (g.1.d i) → ZMod g.1.field.p, (∃ k, S k ≠ 0) →
      ∃ (L : Type) (_ : Field L) (φ : bAlg (commSub (Dh C g ρ) (ρ (othJ i)))
          (fun ξ => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) ξ * N') S →+* L),
        needT C g.1 i ≤ finrank (ZMod g.1.field.p) (GroupIso.W14T23.annKer
          (bAlg (commSub (Dh C g ρ) (ρ (othJ i)))
            (fun ξ => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) ξ * N') S) φ) := by
  intro S _
  have hnf : ¬ TFail (Dh C g ρ) (ρ (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) := fun hf => by
    rw [(GroupIso.W17Bal.tupB_iff hg hC hρ hi hirr hS t).2 hf] at ht
    exact Bool.noConfusion ht
  have hpass : TPass (Dh C g ρ) (ρ (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) S := by
    by_contra h
    exact hnf ⟨S, h⟩
  unfold TPass QPass at hpass
  rw [tAlg_eq_bAlg hN hN'] at hpass
  exact hpass

include hg hC hρ hi hirr hS in
/-- **The conclusion of `W18Bal.g7_field_sys` for the argument `i`** (`tensor:putting-field-values-one-field` with
`tensor:balanced-pairing-contractions` and `tensor:affine-reduction`). -/
theorem fsI_spec (htx : tupB C g.1 i g.1.x = false) (hty : tupB C g.1 i g.1.y = false) :
    ∃ (K : Subalgebra (ZMod g.1.field.p)
        (Matrix (Fin (fsI C i g).1) (Fin (fsI C i g).1) (ZMod g.1.field.p)))
      (_ : IsField K) (ε : commSub (Dh C g ρ) (ρ (othJ i)) →+* K),
      (∀ c, ∃ e ∈ (fsI C i g).2.1,
        decMat (decFp g.1.field.p) (fsI C i g).1 (fsI C i g).1 e =
          ((ε c : K) : Matrix (Fin (fsI C i g).1) (Fin (fsI C i g).1) (ZMod g.1.field.p))) ∧
      (∀ e ∈ (fsI C i g).2.1, ∃ c,
        decMat (decFp g.1.field.p) (fsI C i g).1 (fsI C i g).1 e =
          ((ε c : K) : Matrix (Fin (fsI C i g).1) (Fin (fsI C i g).1) (ZMod g.1.field.p))) ∧
      ∀ N' : Matrix (Fin (g.1.d (othL i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p),
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) * N' =
          1 →
        N' * vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) =
          1 →
        CompSys (commSub (Dh C g ρ) (ρ (othJ i)))
          (fun ξ => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) ξ * N')
          (needT C g.1 i) K ε
          (GroupIso.W16T3b.lamM g.1.field.p (fsI C i g).1 (g.1.d i) (fsI C i g).2.2.1) ∧
        CompSys (commSub (Dh C g ρ) (ρ (othJ i)))
          (fun ξ => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y)) ξ * N')
          (needT C g.1 i) K ε
          (GroupIso.W16T3b.lamM g.1.field.p (fsI C i g).1 (g.1.d i) (fsI C i g).2.2.2) := by
  obtain ⟨N₁, h1, h2⟩ := GroupIso.W18Bal.exists_inv hS
  have hH := g7_FdHyp hg hC hρ hirr hS
  have hOx := g7_OpHyp hg hi hS g.1.x h1
  have hOy := g7_OpHyp hg hi hS g.1.y h1
  obtain ⟨K, hK, ε, hεb, hsx, hsy⟩ := fsGen_spec hH hOx hOy
  have hb : g.1.field.p ^ (g7In C i g).bF.length ≤ g.1.budget := by
    show g.1.field.p ^ ((kBas C g.1 i).map _).length ≤ g.1.budget
    rw [List.length_map]
    exact le_trans (Nat.pow_le_pow_right hp.out.pos
      (GroupIso.W17Bal.length_kBas_le hg hC hρ hirr hS))
      (GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i))
  have hes := esL_spec ε hH.E hb hεb
  have hlen : (g7In C i g).bF.length = (kBas C g.1 i).length := List.length_map _
  rw [hlen] at hes
  refine ⟨K, hK, ε, hes.1, hes.2, fun N' hN hN' => ?_⟩
  have e : N' = N₁ := by
    calc N' = N' * (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
          (eta0 C g.1 i)) * N₁) := by rw [h1, Matrix.mul_one]
      _ = N₁ := by rw [← Matrix.mul_assoc, hN', Matrix.one_mul]
  subst e
  exact ⟨hsx (allPass_of_tupB hg hC hρ hi hirr hS _ htx h1 h2),
    hsy (allPass_of_tupB hg hC hρ hi hirr hS _ hty h1 h2)⟩

end Spec

end GroupIso.W19FSys
