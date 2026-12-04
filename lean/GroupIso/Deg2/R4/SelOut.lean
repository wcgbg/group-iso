import GroupIso.Deg2.R4.SelJoint
import GroupIso.Deg2.R4.LiftVec

/-!
# From a joint matrix to the block-diagonal matrix on all factor modules

Step R4(a) of `rewrite:common-algorithm` (`rewrite:step-local`) lifts the generators of the
classical product `D × 1 ≤ J` to the group of the call: an element of `D` acts on the active
factors and trivially on the selected auxiliary modules (`rewrite:step-local`, `transport:joint-core`). The
generators of `D` are computed in the joint matrix image `H_A` on `⊕_a U_a` (`actInst`); this file
converts a joint matrix `M` into the block-diagonal matrix on `V_0 ⊕ ⋯ ⊕ V_{s-1}` (all factor
modules, in index order) acting as `M` on the active factors and as the identity on the others,
the input format of the lift `liftMat` (`Deg2/R4/LiftVec.lean`). Not a numbered environment; all
proved.

* `subBlk`, `idBlk`, `bdMats f M`, `toBd f M`: the blocks of `M` on the active factors, the
  identity blocks, and their block-diagonal sum (`tensorMatP` on the shape `sumShapeT`).
* `actFamP p f x`: the factor matrices of `x ∈ ∏_i GL(V_i)` (`1` beyond the factor modules).
* `decMat_toBd_of_jrel`: if `M` is the matrix of an element `g` of the joint image of the active
  factors and `JRel g x`, then `toBd f M` decodes to the block-diagonal matrix `bdMat` of the
  factor matrices of `x`.
* `toBd_polyTime`.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R2 GroupIso.Deg2.R2bStruct
  GroupIso.Deg2.R4b GroupIso.MatrixGroup Matrix Turing.MultiTapeTM ComputableInPolyTime

/-! ### Definitions -/

/-- The `n × n` block of a listed matrix at the offset `o`. -/
def subBlk (o n : ℕ) (M : FMat) : FMat :=
  (List.range n).map fun k => (List.range n).map fun l => [FpA.elt M (o + k) (o + l)]

/-- The listed `n × n` identity matrix. -/
def idBlk (n : ℕ) : FMat :=
  (List.range n).map fun k => (List.range n).map fun l => [if k == l then 1 else 0]

/-- The factor matrices read from a joint matrix `M`: the block of `M` on each active factor, the
identity on the other factors. -/
def bdMats (f : CallSt) (M : FMat) : List FMat :=
  (List.range f.1.dims.length).map fun i =>
    if 0 < kindOf f i then idBlk (f.1.dims.getD i 0)
    else subBlk (JP.off (jpOf f) i) (f.1.dims.getD i 0) M

/-- **The block-diagonal matrix on all factor modules** of a joint matrix `M`: `M` on the active
factors, the identity on the others. -/
def toBd (f : CallSt) (M : FMat) : FMat :=
  FpA.tensorMatP f.1.field.p (dimSum f.1.dims) f.1.dims (bdMats f M) [] (sumShapeT f.1.dims.length)

/-- The factor matrices of an element of the target of the joint action (`1` beyond the factor
modules); `actFam` with the prime as a parameter. -/
noncomputable def actFamP (p : ℕ) (f : CallSt) (x : ActTgtP p f) (i : ℕ) :
    Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p) :=
  if h : i < nmod f then
    ((x ⟨i, h⟩ : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p))ˣ) :
      Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p))
  else 1

/-! ### Decoding -/

section Decode

variable {p : ℕ}

theorem decMat_subBlk {d o n : ℕ} (h : o + n ≤ d) (M : FMat) (k l : Fin n) :
    decMat (decFp p) n n (subBlk o n M) k l =
      decMat (decFp p) d d M ⟨o + k, by omega⟩ ⟨o + l, by omega⟩ := by
  simp only [decMat, subBlk]
  rw [FpA.getD_map_range _ _ k.2, FpA.getD_map_range _ _ l.2]
  rfl

/-- **The block of a joint matrix on an invariant coordinate block.** If `M` maps the
coordinates `[o, o + n)` into themselves by the matrix `B`, then the listed block of `M` at `o`
decodes to `B`. -/
theorem decMat_subBlk_eq {d o n : ℕ} (h : o + n ≤ d) {M : FMat}
    {B : Matrix (Fin n) (Fin n) (ZMod p)}
    (hB : ∀ v, decMat (decFp p) d d M *ᵥ embed d o n v = embed d o n (B *ᵥ v)) :
    decMat (decFp p) n n (subBlk o n M) = B := by
  ext k l
  rw [decMat_subBlk h]
  have e1 := congrFun (hB (Pi.single l 1)) ⟨o + k, by omega⟩
  rw [embed_apply, dite_eq_left (by simp), Matrix.mulVec_single_one] at e1
  have e2 : embed (p := p) d o n (Pi.single l 1) = Pi.single (⟨o + l, by omega⟩ : Fin d) 1 := by
    funext m
    rw [embed_apply, Pi.single_apply]
    split_ifs with hm hml hml
    · rw [Pi.single_apply, ite_eq_left_iff.2 fun h =>
        absurd (Fin.ext (by simp only [Fin.ext_iff] at hml ⊢; omega)) h]
    · rw [Pi.single_apply, ite_eq_right]
      intro hl
      apply hml
      ext
      have := congrArg Fin.val hl
      simp only at this ⊢
      omega
    · exfalso
      apply hm
      simp only [Fin.ext_iff] at hml
      omega
    · rfl
  rw [e2, Matrix.mulVec_single_one] at e1
  simp only [Matrix.col_apply] at e1
  rw [e1]
  congr 1
  ext
  simp

theorem decMat_idBlk [NeZero p] (n : ℕ) : decMat (decFp p) n n (idBlk n) = 1 := by
  ext k l
  simp only [decMat, idBlk]
  rw [FpA.getD_map_range _ _ k.2, FpA.getD_map_range _ _ l.2, Matrix.one_apply]
  by_cases h : k = l
  · subst h; simp [decFp]
  · have : (k : ℕ) ≠ l := fun e => h (Fin.ext e)
    simp [decFp, this, h]

/-- A listed matrix decoding to a given matrix over `ZMod p`. -/
def matOfZ [NeZero p] {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) : FMat :=
  (List.range n).map fun k => (List.range n).map fun l =>
    [if h : k < n ∧ l < n then (A ⟨k, h.1⟩ ⟨l, h.2⟩).val else 0]

theorem decMat_matOfZ [NeZero p] {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    decMat (decFp p) n n (matOfZ A) = A := by
  ext k l
  simp only [decMat, matOfZ]
  rw [FpA.getD_map_range _ _ k.2, FpA.getD_map_range _ _ l.2, dite_eq_left ⟨k.2, l.2⟩]
  simp [decFp]

end Decode

/-! ### The direct sum of the factor modules does not read the inverses -/

section Indep

open FpA

theorem compEntry_nondual (p : ℕ) (dims : List ℕ) (as ais ais' : List FMat) (i : ℕ) (a b : ℕ) :
    compEntry p dims as ais [(i, false, 0)] a b = compEntry p dims as ais' [(i, false, 0)] a b := by
  simp [compEntry, compStep, facEntry]

theorem shapeFold_nondual (p D : ℕ) (dims : List ℕ) (as ais ais' : List FMat) (a b : ℕ) :
    ∀ (l : List ℕ) (st : ℕ × ℕ),
      (l.map fun i => [(i, false, 0)]).foldl (shapeStep p D dims as ais a b) st =
        (l.map fun i => [(i, false, 0)]).foldl (shapeStep p D dims as ais' a b) st
  | [], _ => rfl
  | i :: l, st => by
    simp only [List.map_cons, List.foldl_cons]
    have : shapeStep p D dims as ais a b st [(i, false, 0)] =
        shapeStep p D dims as ais' a b st [(i, false, 0)] := by
      simp only [shapeStep, compEntry_nondual p dims as ais ais']
    rw [this]
    exact shapeFold_nondual p D dims as ais ais' a b l _

/-- The matrix of the direct sum of the factor modules does not read the listed inverses. -/
theorem tensorMatP_sumShapeT (p D : ℕ) (dims : List ℕ) (as ais ais' : List FMat) (s : ℕ) :
    tensorMatP p D dims as ais (sumShapeT s) = tensorMatP p D dims as ais' (sumShapeT s) := by
  simp only [tensorMatP, shapeEntry, sumShapeT]
  congr 1
  funext a
  congr 1
  funext b
  rw [shapeFold_nondual]

end Indep

/-! ### The block-diagonal matrix of a joint element -/

section Main

variable {p : ℕ} [Fact p.Prime] {f : CallSt}

/-- **The listed block-diagonal matrix decodes to `bdMat`.** If the listed factor matrices of
`M` decode to the factor matrices `N i`, then `toBd f M` decodes to their block-diagonal sum. -/
theorem decMat_toBd (hfp : f.1.field.p = p) {M : FMat}
    {N : (i : ℕ) → Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p)}
    (hN : ∀ i < f.1.dims.length,
      decMat (decFp p) (f.1.d i) (f.1.d i) ((bdMats f M).getD i []) = N i) :
    decMat (decFp p) (dimSum f.1.dims) (dimSum f.1.dims) (toBd f M) = bdMat p f.1 N := by
  subst hfp
  let ais : List FMat := (List.range f.1.dims.length).map fun k => matOfZ (N k)⁻¹
  have hfac : FpA.FacOK f.1.field.p f.1.dims (bdMats f M) ais N := by
    intro k
    by_cases hk : k < f.1.dims.length
    · refine ⟨hN k hk, ?_⟩
      show decMat (decFp f.1.field.p) (f.1.d k) (f.1.d k) (ais.getD k []) = (N k)⁻¹
      rw [FpA.getD_map_range _ _ hk, decMat_matOfZ]
    · have h0 : f.1.dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      exact ⟨matrix_subsingleton' h0 _ _, matrix_subsingleton' h0 _ _⟩
  have key := FpA.decMat_tensorMatP hfac (sumShape f.1.dims.length)
  have e : toBd f M = FpA.tensorMatP f.1.field.p (shapeDim (fun k => f.1.dims.getD k 0)
      (sumShape f.1.dims.length)) f.1.dims (bdMats f M) ais
      (FpA.shapeT (sumShape f.1.dims.length)) := by
    rw [toBd, shapeT_sumShape, tensorMatP_sumShapeT _ _ _ _ [] ais]
    congr 1
    exact (shapeDim_sumShape (I := f.1)).symm
  ext r c
  have := congrFun (congrFun key ((finCongr (shapeDim_sumShape (I := f.1))).symm r))
    ((finCongr (shapeDim_sumShape (I := f.1))).symm c)
  rw [← e] at this
  exact this

variable {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p)}

/-- **The block-diagonal matrix of a joint element.** If `M` is the matrix of `g ∈ H_J` and `g`
acts on the active blocks as `x` (`JRel g x`), then `toBd f M` decodes to the block-diagonal
matrix of the factor matrices of `x`. -/
theorem decMat_toBd_of_jrel (hfp : f.1.field.p = p) {M : FMat}
    {g : GLin (ZMod p) (Vec p (vA f))}
    (hg : (g : Vec p (vA f) →ₗ[ZMod p] Vec p (vA f)) = matLin p (vA f) M)
    {x : ActTgtP p f} (hx : JRel g x) :
    decMat (decFp p) (dimSum f.1.dims) (dimSum f.1.dims) (toBd f M) =
      bdMat p f.1 (actFamP p f x) := by
  refine decMat_toBd hfp fun i hi => ?_
  have hi' : i < nmod f := hi
  rw [bdMats, FpA.getD_map_range _ _ hi]
  by_cases hk : kindOf f i = 0
  · rw [ite_eq_right (by omega)]
    show decMat (decFp p) (f.1.d i) (f.1.d i) (subBlk (JP.off (jpOf f) i) (f.1.d i) M) = _
    refine decMat_subBlk_eq (off_add_le_vA hi' hk) fun v => ?_
    have := (hx ⟨i, hi'⟩).1 hk v
    rw [actFamP, dite_eq_left hi']
    unfold embA at this
    rw [this, hg]
    rfl
  · rw [ite_eq_left (by omega)]
    show decMat (decFp p) (f.1.d i) (f.1.d i) (idBlk (f.1.d i)) = _
    rw [decMat_idBlk, actFamP, dite_eq_left hi', (hx ⟨i, hi'⟩).2 hk]
    rfl

end Main

/-! ### Polynomial time -/

section PolyTime

theorem subBlk_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ) × FMat => subBlk x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) QTMTInst.encFMat) QTMTInst.encFMat := by
  unfold subBlk
  polytime

theorem idBlk_polyTime : ComputableInPolyTime idBlk encUnary QTMTInst.encFMat := by
  unfold idBlk
  polytime

section Comp

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem subBlk_polyTime' {o n : γ → ℕ} {M : γ → FMat} (ho : ComputableInPolyTime o enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun a => subBlk (o a) (n a) (M a)) enc QTMTInst.encFMat :=
  subBlk_polyTime.comp (g := fun a => ((o a, n a), M a)) ((ho.prod hn).prod hM)

@[fun_prop]
theorem idBlk_polyTime' {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => idBlk (n a)) enc QTMTInst.encFMat :=
  idBlk_polyTime.comp hn

end Comp

theorem bdMats_polyTime : ComputableInPolyTime (fun x : CallSt × FMat => bdMats x.1 x.2)
    (encPair encCallSt QTMTInst.encFMat) (encList QTMTInst.encFMat) := by
  have hI : ComputableInPolyTime (fun x : CallSt × FMat => x.1.1)
      (encPair encCallSt QTMTInst.encFMat) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hdims := qdims_polyTime.comp hI
  have hl : ComputableInPolyTime (fun x : CallSt × FMat => List.range x.1.1.dims.length)
      (encPair encCallSt QTMTInst.encFMat) (encList encUnary) := by
    have h1 : ComputableInPolyTime (fun l : List ℕ => l.length) (encList encUnary) encUnary := by
      polytime
    exact range.comp (h1.comp hdims)
  have hbody : ComputableInPolyTime (fun q : (CallSt × FMat) × ℕ =>
      if 0 < kindOf q.1.1 q.2 then idBlk (q.1.1.1.dims.getD q.2 0)
      else subBlk (JP.off (jpOf q.1.1) q.2) (q.1.1.1.dims.getD q.2 0) q.1.2)
      (encPair (encPair encCallSt QTMTInst.encFMat) encUnary) QTMTInst.encFMat := by
    have hjp : ComputableInPolyTime (fun q : (CallSt × FMat) × ℕ => jpOf q.1.1)
        (encPair (encPair encCallSt QTMTInst.encFMat) encUnary) encJP :=
      jpOf_polyTime.comp ((fst _ _).comp (fst _ _))
    have hdq : ComputableInPolyTime (fun q : (CallSt × FMat) × ℕ => q.1.1.1.dims.getD q.2 0)
        (encPair (encPair encCallSt QTMTInst.encFMat) encUnary) encUnary := by
      have h2 : ComputableInPolyTime (fun z : List ℕ × ℕ => z.1.getD z.2 0)
          (encPair (encList encUnary) encUnary) encUnary := by polytime
      exact h2.comp (g := fun q : (CallSt × FMat) × ℕ => (q.1.1.1.dims, q.2))
        ((qdims_polyTime.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod (snd _ _))
    have hk : ComputableInPolyTime (fun q : (CallSt × FMat) × ℕ => kindOf q.1.1 q.2)
        (encPair (encPair encCallSt QTMTInst.encFMat) encUnary) encUnary := by
      unfold kindOf
      polytime
    have hoff : ComputableInPolyTime (fun q : (CallSt × FMat) × ℕ => JP.off (jpOf q.1.1) q.2)
        (encPair (encPair encCallSt QTMTInst.encFMat) encUnary) encUnary :=
      off_polyTime' hjp (snd _ _)
    have hM : ComputableInPolyTime (fun q : (CallSt × FMat) × ℕ => q.1.2)
        (encPair (encPair encCallSt QTMTInst.encFMat) encUnary) QTMTInst.encFMat :=
      (snd _ _).comp (fst _ _)
    have hsb := subBlk_polyTime' hoff hdq hM
    have hid := idBlk_polyTime' hdq
    clear hjp hI hdims hl
    polytime
  unfold bdMats
  exact mapWithInput (f := fun (x : CallSt × FMat) (i : ℕ) =>
    if 0 < kindOf x.1 i then idBlk (x.1.1.dims.getD i 0)
    else subBlk (JP.off (jpOf x.1) i) (x.1.1.dims.getD i 0) x.2) hl hbody

theorem toBd_polyTime : ComputableInPolyTime (fun x : CallSt × FMat => toBd x.1 x.2)
    (encPair encCallSt QTMTInst.encFMat) QTMTInst.encFMat := by
  have hI : ComputableInPolyTime (fun x : CallSt × FMat => x.1.1)
      (encPair encCallSt QTMTInst.encFMat) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hdims := qdims_polyTime.comp hI
  have hlen : ComputableInPolyTime (fun l : List ℕ => l.length) (encList encUnary) encUnary := by
    polytime
  unfold toBd
  exact FpA.tensorMatP_polyTime' (qp_polyTime.comp hI) (dimSum_polyTime.comp hdims) hdims
    bdMats_polyTime (const _) (sumShapeT_polyTime.comp (hlen.comp hdims))

end PolyTime

end GroupIso.Deg2.W3R4
