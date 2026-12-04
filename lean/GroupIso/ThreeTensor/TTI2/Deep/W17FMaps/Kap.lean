import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Conj
import GroupIso.ThreeTensor.TTI2.Deep.T.T2Poly

/-!
# The scalars `ε(𝔽^×)` of Step T3

The list of the scalars `κ ∈ ε(𝔽^×)` of Step T3(b) (`tensor:T3`: "with `κ ∈ 𝔽^×`") from
the images under the embedding `ε : 𝔽 → K` of a basis of `𝔽 = End_D(A₂)`:

* `bF`: the basis of `𝔽` (the echelon basis `FpLA.spanBasis` of the listed commutant `W15T23.fBL`),
  with `f = fdegL` elements; `bm_li`, `span_bm`: its decoding is a basis of `𝔽`;
* `kapL`: the matrices `Σ cᵢ εᵢ` for the nonzero coefficient vectors `c ∈ F_p^f`, listed by
  enumeration (`p^f ≤ p^{dim A₂} ≤ budget`);
* `kap_spec`: if `εᵢ = ε(bᵢ)`, the list consists of nonzero elements of `K` and contains `ε(x)` for
  every nonzero `x ∈ 𝔽`;
* `kapL_polyTime`: polynomial time.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17FMaps

open Matrix Module Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (TIn)
open GroupIso.W14T23 (endD fDeg aDim)
open GroupIso.ThreeTensor.Alg2 (flatM unflatM matOfVec matOfVecL matOfVec_flatM decMat_unflatM)
open GroupIso.ThreeTensor.W3Cubic (comboP)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-! ### The list -/

/-- The echelon basis of the listed commutant `𝔽`, as flattened vectors. -/
noncomputable def sbL (C : ℕ) (I : QTMTInst) : List FVec :=
  FpLA.spanBasis I.field.p (I.d 1 * I.d 1) ((W15T23.fBL C I).map (flatM I.field.p (I.d 1)))

/-- **The basis of `𝔽`** as listed matrices. -/
noncomputable def bF (C : ℕ) (I : QTMTInst) : List FMat := (sbL C I).map (unflatM I.field.p (I.d 1))

/-- **The scalars**: the matrices `Σ cᵢ εᵢ` (`i < f`) for the coefficient vectors `c ≠ 0`. -/
def kapL (p L f b : ℕ) (εs : List FMat) : List FMat :=
  ((allVecs p f b).filter fun c => decide (0 < FpLA.rank p 1 f [c])).map fun c =>
    unflatM p L (comboP p (L * L) (((List.range f).map fun i => εs.getD i []).map (flatM p L)) c)

/-! ### The listed combinations -/

section Comb

variable {p : ℕ} [Fact p.Prime]

theorem decMat_kapElt (L f : ℕ) (εs : List FMat) (c : FVec) :
    decMat (decFp p) L L (unflatM p L (comboP p (L * L)
      (((List.range f).map fun i => εs.getD i []).map (flatM p L)) c)) =
      ∑ i : Fin f, decVec (decFp p) f c i • decMat (decFp p) L L (εs.getD i []) := by
  rw [W15T23.decMat_combo]
  have hl : ((List.range f).map fun i => εs.getD i []).length = f := by simp
  refine (Fin.sum_congr' (fun i : Fin f =>
    decVec (decFp p) f c i • decMat (decFp p) L L (εs.getD i [])) hl).symm.trans ?_ |>.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GroupIso.GroupIsoSec.CohomAlg2.getD_map_range _ _ (lt_of_lt_of_eq i.2 hl)]
  rfl

theorem mrank_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod p)) : M.rank = 0 ↔ M = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  change Matrix.toLin' M = 0 ↔ M = 0
  exact Matrix.toLin'.map_eq_zero_iff

theorem rank_pos_iff (f : ℕ) (c : FVec) :
    0 < FpLA.rank p 1 f [c] ↔ decVec (decFp p) f c ≠ 0 := by
  rw [FpLA.rank_eq, Nat.pos_iff_ne_zero, Ne, mrank_eq_zero]
  constructor
  · intro h hc
    apply h
    ext i j
    rw [Fin.fin_one_eq_zero i]
    have := congrFun hc j
    simpa [decMat, decVec] using this
  · intro h hc
    apply h
    funext j
    have := congrFun (congrFun hc 0) j
    simpa [decMat, decVec] using this

end Comb

/-! ### The basis of `𝔽` -/

section Basis

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

/-- The decoded basis of `𝔽`. -/
noncomputable def bm (C : ℕ) (g : CallSt) (i : Fin (sbL C g.1).length) :
    Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g)) :=
  matOfVec (decVec (decFp (pOf g)) (g.1.d 1 * g.1.d 1) (sbL C g.1)[i])

theorem matOfVecL_injective {p D : ℕ} [Fact p.Prime] :
    Function.Injective (matOfVecL (p := p) (D := D)) := fun v w h => funext fun s => by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective s
  exact congrFun (congrFun h a) b

theorem bm_li : LinearIndependent (ZMod (pOf g)) (bm C g) :=
  (FpLA.spanBasis_linearIndependent (p := pOf g) _ _).map' (matOfVecL (p := pOf g) (D := g.1.d 1))
    (LinearMap.ker_eq_bot.2 matOfVecL_injective)

theorem getD_bF (i : Fin (sbL C g.1).length) :
    decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((bF C g.1).getD i []) = bm C g i := by
  rw [bF, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.2), List.getElem_map,
    decMat_unflatM]
  rfl

theorem span_bm (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    Submodule.span (ZMod (pOf g)) (Set.range (bm C g)) = Subalgebra.toSubmodule (endD g ρ C) := by
  have hE : Subalgebra.toSubmodule (endD g ρ C) = Submodule.span (ZMod (pOf g))
      {M | ∃ N ∈ W15T23.fBL C g.1, decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) N = M} :=
    Submodule.ext fun X => W15T23.mem_endD_iff hT.tinv hC hρ (hT.irr 1 (by norm_num)) X
  have h1 : Submodule.span (ZMod (pOf g))
      {M | ∃ N ∈ W15T23.fBL C g.1, decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) N = M} =
      (spanVecs (decFp (pOf g)) (g.1.d 1 * g.1.d 1)
        ((W15T23.fBL C g.1).map (flatM (pOf g) (g.1.d 1)))).map
        (matOfVecL (p := pOf g) (D := g.1.d 1)) := by
    rw [spanVecs, Submodule.map_span]
    congr 1
    ext M
    constructor
    · rintro ⟨N, hN, rfl⟩
      exact ⟨_, ⟨flatM (pOf g) (g.1.d 1) N, List.mem_map_of_mem hN, rfl⟩, matOfVec_flatM N⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hw
      exact ⟨N, hN, (matOfVec_flatM N).symm⟩
  rw [hE, h1, ← FpLA.spanBasis_span, spanVecs, FpLA.setOf_mem_eq_range, Submodule.map_span,
    ← Set.range_comp]
  rfl

/-- The basis has `f ≤ dim A₂` elements. -/
theorem length_sbL_le (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) : (sbL C g.1).length ≤ g.1.d 1 := by
  have h1 : finrank (ZMod (pOf g)) (Submodule.span (ZMod (pOf g)) (Set.range (bm C g))) =
      (sbL C g.1).length := by
    rw [finrank_span_eq_card bm_li, Fintype.card_fin]
  rw [span_bm hT hC hρ, Subalgebra.finrank_toSubmodule] at h1
  obtain ⟨hf, hfa⟩ := fDeg_mul_aDim (irredD_of_tIn hT hC hρ) (hT.pos 1 (by norm_num))
  have ha : 0 < aDim g ρ C := by
    rcases Nat.eq_zero_or_pos (aDim g ρ C) with h | h
    · have := hT.pos 1 (by norm_num); rw [h, mul_zero] at hfa; omega
    · exact h
  have : fDeg g ρ C ≤ g.1.d 1 := hfa ▸ Nat.le_mul_of_pos_right _ ha
  rw [← h1]
  exact this

theorem bm_mem (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (i : Fin (sbL C g.1).length) : bm C g i ∈ endD g ρ C := by
  have : bm C g i ∈ Subalgebra.toSubmodule (endD g ρ C) := by
    rw [← span_bm hT hC hρ]; exact Submodule.subset_span ⟨i, rfl⟩
  exact this

theorem coe_sum_smul {A : Type*} [Semiring A] [Algebra (ZMod (pOf g)) A]
    (S : Subalgebra (ZMod (pOf g)) A) {ι : Type*} [Fintype ι] (c : ι → ZMod (pOf g)) (x : ι → S) :
    ((∑ i, c i • x i : S) : A) = ∑ i, c i • (x i : A) := by
  simp

/-- A ring map between `F_p`-algebras is `F_p`-linear. -/
theorem ringHom_zmod_smul {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod (pOf g)) A]
    [Algebra (ZMod (pOf g)) B] (φ : A →+* B) (r : ZMod (pOf g)) (x : A) : φ (r • x) = r • φ x := by
  rw [W15T23.zmod_smul_eq_nsmul, W15T23.zmod_smul_eq_nsmul, map_nsmul]

/-- **The scalars of Step T3** (`tensor:T3`): if the listed `εᵢ` are the images under
`ε : 𝔽 → K` of the basis `bF` of `𝔽`, then `kapL` lists nonzero elements of `K` and contains
`ε(x)` for every nonzero `x ∈ 𝔽`. -/
theorem kap_spec (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {L : ℕ}
    {K : Subalgebra (ZMod (pOf g)) (Matrix (Fin L) (Fin L) (ZMod (pOf g)))} (hK : IsField K)
    (ε : endD g ρ C →+* K) {εs : List FMat}
    (hε : ∀ (x : endD g ρ C) (i : ℕ), i < (bF C g.1).length →
      (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
        decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((bF C g.1).getD i []) →
      (ε x : Matrix (Fin L) (Fin L) (ZMod (pOf g))) = decMat (decFp (pOf g)) L L (εs.getD i [])) :
    (∀ x : endD g ρ C, x ≠ 0 → ∃ κ ∈ kapL (pOf g) L (W15T23.fdegL C g.1) g.1.budget εs,
      decMat (decFp (pOf g)) L L κ = (ε x : Matrix (Fin L) (Fin L) (ZMod (pOf g)))) ∧
    (∀ κ ∈ kapL (pOf g) L (W15T23.fdegL C g.1) g.1.budget εs,
      decMat (decFp (pOf g)) L L κ ∈ K ∧ decMat (decFp (pOf g)) L L κ ≠ 0) := by
  classical
  set f := (sbL C g.1).length with hfdef
  have hfL : W15T23.fdegL C g.1 = f := rfl
  let B : Fin f → endD g ρ C := fun i => ⟨bm C g i, bm_mem hT hC hρ i⟩
  -- the value of a listed combination
  have hval : ∀ c : FVec, decMat (decFp (pOf g)) L L (unflatM (pOf g) L (comboP (pOf g) (L * L)
      (((List.range f).map fun i => εs.getD i []).map (flatM (pOf g) L)) c)) =
      (ε (∑ i : Fin f, decVec (decFp (pOf g)) f c i • B i) : Matrix (Fin L) (Fin L) (ZMod (pOf g))) := by
    intro c
    rw [decMat_kapElt]
    show _ = K.val (ε _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ringHom_zmod_smul, map_smul]
    congr 1
    refine (hε (B i) i (by rw [bF, List.length_map]; exact i.2) ?_).symm
    rw [getD_bF]
  -- the coefficients of a combination determine it
  have hcomb0 : ∀ c : Fin f → ZMod (pOf g), ∑ i, c i • B i = 0 → c = 0 := by
    intro c hc
    have := congrArg Subtype.val hc
    rw [coe_sum_smul] at this
    exact funext (Fintype.linearIndependent_iff.1 (bm_li (C := C) (g := g)) c this)
  -- `ε` is injective
  have hεinj : ∀ y : endD g ρ C, y ≠ 0 → ε y ≠ 0 := by
    intro y hy he
    have hy0 : (y : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ≠ 0 := fun e =>
      hy (Subtype.ext e)
    obtain ⟨h1, -, hm⟩ := endD_inv (irredD_of_tIn hT hC hρ) y.2 hy0
    have : ε y * ε ⟨_, hm⟩ = 1 := by rw [← map_mul]; rw [← map_one ε]; congr 1; exact Subtype.ext h1
    rw [he, zero_mul] at this
    let _ : Field K := hK.toField
    exact zero_ne_one this
  have hb : pOf g ^ f ≤ g.1.budget :=
    le_trans (Nat.pow_le_pow_right (Fact.out : (pOf g).Prime).pos (length_sbL_le hT hC hρ))
      (GroupIso.W4Deep.pd_le_budget hT.tinv (by norm_num))
  constructor
  · intro x hx
    have hxs : (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ∈
        Submodule.span (ZMod (pOf g)) (Set.range (bm C g)) := by
      rw [span_bm hT hC hρ]; exact x.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hxs
    have hcx : ∑ i, c i • B i = x := by
      apply Subtype.ext
      rw [coe_sum_smul]
      exact hc
    obtain ⟨w, hw, hwd⟩ := allVecs_complete hb c
    refine ⟨_, List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, rfl⟩, ?_⟩
    · rw [decide_eq_true_iff, hfL, rank_pos_iff, hwd]
      rintro rfl
      apply hx
      rw [← hcx]; simp
    · rw [hfL, hval, hwd, hcx]
  · intro κ hκ
    rw [hfL] at hκ
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hκ
    obtain ⟨-, hr⟩ := List.mem_filter.1 hw
    rw [decide_eq_true_iff, rank_pos_iff] at hr
    rw [hval]
    refine ⟨(ε _).2, fun h0 => hεinj _ ?_ (Subtype.ext h0)⟩
    intro hs
    exact hr (hcomb0 _ hs)

end Basis

/-! ### Polynomial time -/

/-- The encoding of `(p, L, f, budget, εs)`. -/
abbrev encKap : ℕ × ℕ × ℕ × ℕ × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encList QTMTInst.encFMat))))

/-- The flattened `εᵢ`, `i < f`. -/
def epsFlat (z : ℕ × ℕ × ℕ × ℕ × List FMat) : List FVec :=
  ((List.range z.2.2.1).map fun i => z.2.2.2.2.getD i []).map (flatM z.1 z.2.1)

theorem epsFlat_polyTime : ComputableInPolyTime epsFlat encKap (encList QTMTInst.encFVec) := by
  have hf := GroupIso.ThreeTensor.Alg2.flatM_polyTime
  unfold epsFlat
  have h1 : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × List FMat =>
      (List.range z.2.2.1).map fun i => z.2.2.2.2.getD i []) encKap (encList QTMTInst.encFMat) := by
    refine mapWithInput (f := fun (z : ℕ × ℕ × ℕ × ℕ × List FMat) (i : ℕ) => z.2.2.2.2.getD i [])
      (by polytime) ?_
    polytime
  refine mapWithInput (f := fun (z : ℕ × ℕ × ℕ × ℕ × List FMat) (A : FMat) => flatM z.1 z.2.1 A)
    h1 ?_
  exact hf.comp (g := fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FMat => (q.1.1, q.1.2.1, q.2))
    (by polytime)

/-- **The scalars are listed in polynomial time.** -/
theorem kapL_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × ℕ × List FMat => kapL z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    encKap (encList QTMTInst.encFMat) := by
  have hall : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × List FMat =>
      allVecs z.1 z.2.2.1 z.2.2.2.1) encKap (encList QTMTInst.encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' (by polytime) (by polytime) (by polytime)
  have hr := FpLA.rank_polyTime
  have htest : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FVec =>
      decide (0 < FpLA.rank q.1.1 1 q.1.2.2.1 [q.2])) (encPair encKap QTMTInst.encFVec) encBool := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FVec =>
        FpLA.rank q.1.1 1 q.1.2.2.1 [q.2]) (encPair encKap QTMTInst.encFVec) encUnary :=
      hr.comp (g := fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FVec => (q.1.1, 1, q.1.2.2.1, [q.2]))
        (by polytime)
    polytime
  have hfil := filterWithInput (test := fun (z : ℕ × ℕ × ℕ × ℕ × List FMat) (c : FVec) =>
    decide (0 < FpLA.rank z.1 1 z.2.2.1 [c])) hall htest
  have he := epsFlat_polyTime
  have hc := GroupIso.ThreeTensor.W3Cubic.comboP_polyTime
  have hu := GroupIso.ThreeTensor.Alg2.unflatM_polyTime
  have hcomb : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FVec =>
      comboP q.1.1 (q.1.2.1 * q.1.2.1) (epsFlat q.1) q.2) (encPair encKap QTMTInst.encFVec)
      QTMTInst.encFVec :=
    hc.comp (g := fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FVec =>
      (q.1.1, q.1.2.1 * q.1.2.1, epsFlat q.1, q.2)) (by polytime)
  have hfun : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FVec =>
      unflatM q.1.1 q.1.2.1 (comboP q.1.1 (q.1.2.1 * q.1.2.1) (epsFlat q.1) q.2))
      (encPair encKap QTMTInst.encFVec) QTMTInst.encFMat :=
    hu.comp (g := fun q : (ℕ × ℕ × ℕ × ℕ × List FMat) × FVec =>
      (q.1.1, q.1.2.1, comboP q.1.1 (q.1.2.1 * q.1.2.1) (epsFlat q.1) q.2)) (by polytime)
  exact mapWithInput (f := fun (z : ℕ × ℕ × ℕ × ℕ × List FMat) (c : FVec) =>
    unflatM z.1 z.2.1 (comboP z.1 (z.2.1 * z.2.1) (epsFlat z) c)) hfil hfun

end GroupIso.W17FMaps
