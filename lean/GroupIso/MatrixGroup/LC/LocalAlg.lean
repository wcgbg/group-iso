import GroupIso.MatrixGroup.LC.LocalSteps
import GroupIso.MatrixGroup.Alg.LayerMain
import GroupIso.MatrixGroup.Alg.HomogMain
import GroupIso.Cited.Algorithmic.Sims71

/-!
# `thm:large-component`, item 1: the local algorithm

`matrix:local-structural-input-its-construction`, `thm:large-component` (the local construction). For a block `s`, with sub-algorithms
for the block action (`blkA`, `block_action`), the components (`layA`, `app_matrix_layer`), the
order of a permutation group (`ordA`, `Cited.sims71_order`), homogeneous coordinates (`homA`,
`app_matrix_homogeneous`) and lifts (`liftA`, `lift_gens`):

1. the block group `P_s` (`blockInst`) and its order; the block is bounded when
   `|P_s| ≤ p^{c₀ d_s}`;
2. the component of `P_s` whose central quotient has order above `p^{5 d_s}` (`compOf`), read
   from the permutation representations of the central quotients (`quotGrp`);
3. its lifts to the stabiliser, and the multiplicity coordinates of `app:matrix-homogeneous`
   lifted to `F_p^d` (`coordsOfHom`, with `liftVecF`).

`locStep_polyTime` (proved): polynomial time.
-/

namespace GroupIso.MatrixGroup.LC

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg

/-- The `d × d_s` matrix whose columns are the basis vectors. -/
def basMat (d : ℕ) (bas : List FVec) : FMat :=
  (List.range d).map fun r => bas.map fun v => [velt v r]

/-- The lift `Σ_k y_k bas_k ∈ F_p^d` of `y ∈ F_p^{d_s}`. -/
def liftVecF (p d : ℕ) (bas : List FVec) (y : FVec) : FVec :=
  (List.range d).map fun r => [dotRow p (basMat d bas) r y bas.length]

/-- The block group `P_s` as a matrix-group instance. -/
def blockInst (J : LargeCompInst) (b : BlockOut) : MatGrpInst :=
  ⟨J.base.p, b.1.length, b.2.2.1, J.base.budget⟩

/-- An entry of the output of `app:matrix-layer`. -/
abbrev LayerEntry : Type := List FMat × List FMat × ℕ × List (List ℕ)

/-- The permutation group presenting the central quotient of a listed component: the images of
its generators. -/
def quotGrp (c : LayerEntry) : PermGrp := ⟨c.2.2.1, c.2.2.2.take c.1.length⟩

section Alg

variable (blkA : LargeCompInst × ℕ → BlockOut) (layA : MatGrpInst → LayerOut)
  (ordA : PermGrp → ℕ) (homA : HomogInst → HomogOut)
  (liftA : ((LargeCompInst × ℕ) × BlockOut) × List FMat → List FMat)

/-- The test for the large component: its central quotient has order above `p^{5 d_s}`. -/
def bigTest (q : LargeCompInst × BlockOut) (c : LayerEntry) : Bool :=
  decide (q.1.base.p ^ (5 * q.2.1.length) < ordA (quotGrp c))

/-- The entry of `app:matrix-layer` for the large component. -/
def compEntry (q : LargeCompInst × BlockOut) : LayerEntry :=
  ((layA (blockInst q.1 q.2)).find? (bigTest ordA q)).getD ([], [], 0, [])

/-- The generators (in `P_s`) of the large component. -/
def compOf (q : LargeCompInst × BlockOut) : List FMat := (compEntry layA ordA q).1

/-- The order `|S_s/Z(S_s)|` of the central quotient of the large component of block `x.2`
(`thm:large-component`). -/
def locOrd (x : LargeCompInst × ℕ) : ℕ := ordA (quotGrp (compEntry layA ordA (x.1, blkA x)))

/-- The multiplicity coordinates `w a k = lift (f_a e_k)`, from the maps `f_a : X → W` of
`app:matrix-homogeneous`. -/
def coordsOfHom (p d : ℕ) (bas : List FVec) (hm : HomogOut) : List (List FVec) :=
  hm.2.2.map fun F => (List.range hm.1.length).map fun k =>
    liftVecF p d bas (Alg.colOfR bas.length F k)

/-- **The local step of `thm:large-component`** for the block `x.2`. -/
def locStep (c₀ : ℕ) (x : LargeCompInst × ℕ) : LocalOut :=
  if decide (x.1.base.p ^ (c₀ * (blkA x).1.length) < (blkA x).2.2.2) then
    some (liftA ((x, blkA x), compOf layA ordA (x.1, blkA x)),
      coordsOfHom x.1.base.p x.1.base.d (blkA x).1
        (homA ⟨blockInst x.1 (blkA x), compOf layA ordA (x.1, blkA x)⟩))
  else none

end Alg

/-! ### Polynomial time -/

section PolyTime

theorem p_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base.p) LargeCompInst.enc
    encUnary :=
  (fst _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime MatGrpInst.equivTuple
    MatGrpInst.enc MatGrpInst.encTuple).comp base_polyTime)

theorem d_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base.d) LargeCompInst.enc
    encUnary :=
  (fst _ _).comp ((snd _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime
    MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple).comp base_polyTime))

theorem budget_polyTime : ComputableInPolyTime (fun J : LargeCompInst => J.base.budget)
    LargeCompInst.enc encUnary :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime
    MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple).comp base_polyTime)))

theorem matGrpInst_polyTime : ComputableInPolyTime MatGrpInst.equivTuple.symm
    MatGrpInst.encTuple MatGrpInst.enc :=
  of_eq fun t => by
    rw [show MatGrpInst.enc (MatGrpInst.equivTuple.symm t) =
      MatGrpInst.encTuple (MatGrpInst.equivTuple (MatGrpInst.equivTuple.symm t)) from rfl,
      Equiv.apply_symm_apply]

theorem blockInst_polyTime : ComputableInPolyTime (fun q : LargeCompInst × BlockOut =>
    blockInst q.1 q.2) (encPair LargeCompInst.enc encBlockOut) MatGrpInst.enc := by
  have h : ComputableInPolyTime (fun q : LargeCompInst × BlockOut =>
      (q.1.base.p, q.2.1.length, q.2.2.2.1, q.1.base.budget))
      (encPair LargeCompInst.enc encBlockOut) MatGrpInst.encTuple :=
    (p_polyTime.comp (fst _ _)).prod
      (((length_list _).comp ((fst _ _).comp (snd _ _))).prod
        (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).prod
          (budget_polyTime.comp (fst _ _))))
  exact matGrpInst_polyTime.comp (g := fun q : LargeCompInst × BlockOut =>
    (q.1.base.p, q.2.1.length, q.2.2.2.1, q.1.base.budget)) h

theorem permGrp_polyTime : ComputableInPolyTime PermGrp.equivTuple.symm
    (encPair encUnary encPermLs) PermGrp.enc :=
  of_eq fun t => by
    rw [show PermGrp.enc (PermGrp.equivTuple.symm t) =
      encPair encUnary encPermLs (PermGrp.equivTuple (PermGrp.equivTuple.symm t)) from rfl,
      Equiv.apply_symm_apply]

theorem quotGrp_polyTime : ComputableInPolyTime quotGrp
    (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
      (encPair encUnary (encList (encList encUnary))))) PermGrp.enc := by
  have h : ComputableInPolyTime (fun c : LayerEntry => (c.2.2.1, c.2.2.2.take c.1.length))
      (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary))))) (encPair encUnary encPermLs) := by
    polytime
  exact permGrp_polyTime.comp (g := fun c : LayerEntry => (c.2.2.1, c.2.2.2.take c.1.length)) h

variable {blkA : LargeCompInst × ℕ → BlockOut} {layA : MatGrpInst → LayerOut}
  {ordA : PermGrp → ℕ} {homA : HomogInst → HomogOut}
  {liftA : ((LargeCompInst × ℕ) × BlockOut) × List FMat → List FMat}

theorem bigTest_polyTime (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (fun x : (LargeCompInst × BlockOut) × LayerEntry =>
      bigTest ordA x.1 x.2) (encPair (encPair LargeCompInst.enc encBlockOut)
        (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
          (encPair encUnary (encList (encList encUnary)))))) encBool := by
  have hp : ComputableInPolyTime (fun x : (LargeCompInst × BlockOut) × LayerEntry =>
      x.1.1.base.p) (encPair (encPair LargeCompInst.enc encBlockOut)
        (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
          (encPair encUnary (encList (encList encUnary)))))) encUnary :=
    p_polyTime.comp ((fst _ _).comp (fst _ _))
  have he : ComputableInPolyTime (fun x : (LargeCompInst × BlockOut) × LayerEntry =>
      5 * x.1.2.1.length) (encPair (encPair LargeCompInst.enc encBlockOut)
        (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
          (encPair encUnary (encList (encList encUnary)))))) encUnary :=
    unary_mul' (const 5) ((length_list _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _))))
  have hpow := binary_pow' (unary_to_binary.comp hp) he
  have hq : ComputableInPolyTime (fun x : (LargeCompInst × BlockOut) × LayerEntry => quotGrp x.2)
      (encPair (encPair LargeCompInst.enc encBlockOut)
        (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
          (encPair encUnary (encList (encList encUnary)))))) PermGrp.enc :=
    quotGrp_polyTime.comp (g := fun x : (LargeCompInst × BlockOut) × LayerEntry => x.2) (snd _ _)
  have hord' := hord.comp (g := fun x : (LargeCompInst × BlockOut) × LayerEntry => quotGrp x.2) hq
  exact binary_lt' hpow hord'

theorem compEntry_polyTime (hlay : ComputableInPolyTime layA MatGrpInst.enc encLayerOut)
    (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (compEntry layA ordA) (encPair LargeCompInst.enc encBlockOut)
      (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary))))) := by
  have hfind : ComputableInPolyTime (fun q : LargeCompInst × BlockOut =>
      (layA (blockInst q.1 q.2)).find? fun c => bigTest ordA q c)
      (encPair LargeCompInst.enc encBlockOut)
      (encOption (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary)))))) :=
    findWith (test := fun x : (LargeCompInst × BlockOut) × LayerEntry => bigTest ordA x.1 x.2)
      (par := fun q => q) (list := fun q => layA (blockInst q.1 q.2)) (bigTest_polyTime hord) id'
      (hlay.comp blockInst_polyTime)
  exact optionGetDWithInput hfind (const ([], [], 0, []))

theorem compOf_polyTime (hlay : ComputableInPolyTime layA MatGrpInst.enc encLayerOut)
    (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (compOf layA ordA) (encPair LargeCompInst.enc encBlockOut)
      (encList QTMTInst.encFMat) :=
  (fst _ _).comp (compEntry_polyTime hlay hord)

theorem locOrd_polyTime
    (hblk : ComputableInPolyTime blkA (encPair LargeCompInst.enc encUnary) encBlockOut)
    (hlay : ComputableInPolyTime layA MatGrpInst.enc encLayerOut)
    (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (locOrd blkA layA ordA) (encPair LargeCompInst.enc encUnary) encNat :=
  hord.comp (g := fun x : LargeCompInst × ℕ => quotGrp (compEntry layA ordA (x.1, blkA x)))
    (quotGrp_polyTime.comp (g := fun x : LargeCompInst × ℕ => compEntry layA ordA (x.1, blkA x))
      ((compEntry_polyTime hlay hord).comp (g := fun x : LargeCompInst × ℕ => (x.1, blkA x))
        ((fst _ _).prod hblk)))

theorem basMat_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => basMat x.1 x.2)
    (encPair encUnary (encList QTMTInst.encFVec)) QTMTInst.encFMat := by
  have hrow : ComputableInPolyTime (fun q : (ℕ × List FVec) × ℕ =>
      q.1.2.map fun v => [velt v q.2]) (encPair (encPair encUnary (encList QTMTInst.encFVec))
        encUnary) QTMTInst.encFVec := by
    have he : ComputableInPolyTime (fun r : ((ℕ × List FVec) × ℕ) × FVec => [velt r.2 r.1.2])
        (encPair (encPair (encPair encUnary (encList QTMTInst.encFVec)) encUnary)
          QTMTInst.encFVec) QTMTInst.encElt :=
      cons' (velt_polyTime' (snd _ _) ((snd _ _).comp (fst _ _))) (const [])
    exact mapWithInput (f := fun (q : (ℕ × List FVec) × ℕ) (v : FVec) => [velt v q.2])
      ((snd _ _).comp (fst _ _)) he
  exact mapWithInput (f := fun (x : ℕ × List FVec) (r : ℕ) => x.2.map fun v => [velt v r])
    (range.comp (fst _ _)) hrow

theorem liftVecF_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × FVec => liftVecF x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec))) QTMTInst.encFVec)
    QTMTInst.encFVec := by
  have hbody : ComputableInPolyTime (fun q : ((ℕ × ℕ × List FVec) × FVec) × ℕ =>
      [dotRow q.1.1.1 (basMat q.1.1.2.1 q.1.1.2.2) q.2 q.1.2 q.1.1.2.2.length])
      (encPair (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec)))
        QTMTInst.encFVec) encUnary) QTMTInst.encElt := by
    have h := dotRow_polyTime' (enc := encPair (encPair (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))) QTMTInst.encFVec) encUnary)
      (p := fun q => q.1.1.1) (A := fun q => basMat q.1.1.2.1 q.1.1.2.2) (i := fun q => q.2)
      (v := fun q => q.1.2) (n := fun q => q.1.1.2.2.length)
      ((fst _ _).comp ((fst _ _).comp (fst _ _)))
      (basMat_polyTime.comp (((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))).prod
        ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))))
      (snd _ _) ((snd _ _).comp (fst _ _))
      ((length_list _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
    exact (cons' h (const []))
  exact mapWithInput (f := fun (x : (ℕ × ℕ × List FVec) × FVec) (r : ℕ) =>
      [dotRow x.1.1 (basMat x.1.2.1 x.1.2.2) r x.2 x.1.2.2.length])
    (range.comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))) hbody

theorem coordsOfHom_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × HomogOut => coordsOfHom x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec))) encHomogOut)
    (encList (encList QTMTInst.encFVec)) := by
  have hinner : ComputableInPolyTime (fun q : ((ℕ × ℕ × List FVec) × HomogOut) × FMat =>
      (List.range q.1.2.1.length).map fun k =>
        liftVecF q.1.1.1 q.1.1.2.1 q.1.1.2.2 (Alg.colOfR q.1.1.2.2.length q.2 k))
      (encPair (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec)))
        encHomogOut) QTMTInst.encFMat) (encList QTMTInst.encFVec) := by
    have hcol : ComputableInPolyTime (fun r : (((ℕ × ℕ × List FVec) × HomogOut) × FMat) × ℕ =>
        Alg.colOfR r.1.1.1.2.2.length r.1.2 r.2)
        (encPair (encPair (encPair (encPair encUnary (encPair encUnary
          (encList QTMTInst.encFVec))) encHomogOut) QTMTInst.encFMat) encUnary)
        QTMTInst.encFVec :=
      Alg.colOfR_polyTime' ((length_list _).comp ((snd _ _).comp ((snd _ _).comp
        ((fst _ _).comp ((fst _ _).comp (fst _ _)))))) ((snd _ _).comp (fst _ _)) (snd _ _)
    have hlv := liftVecF_polyTime.comp (g := fun r : (((ℕ × ℕ × List FVec) × HomogOut) × FMat) ×
        ℕ => ((r.1.1.1.1, r.1.1.1.2.1, r.1.1.1.2.2), Alg.colOfR r.1.1.1.2.2.length r.1.2 r.2))
      (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod hcol)
    exact mapWithInput (f := fun (q : ((ℕ × ℕ × List FVec) × HomogOut) × FMat) (k : ℕ) =>
        liftVecF q.1.1.1 q.1.1.2.1 q.1.1.2.2 (Alg.colOfR q.1.1.2.2.length q.2 k))
      (range.comp ((length_list _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _))))) hlv
  exact mapWithInput (f := fun (x : (ℕ × ℕ × List FVec) × HomogOut) (F : FMat) =>
      (List.range x.2.1.length).map fun k => liftVecF x.1.1 x.1.2.1 x.1.2.2
        (Alg.colOfR x.1.2.2.length F k))
    ((snd _ _).comp ((snd _ _).comp (snd _ _))) hinner

theorem homogInst_polyTime : ComputableInPolyTime HomogInst.equivTuple.symm
    (encPair MatGrpInst.enc (encList QTMTInst.encFMat)) HomogInst.enc :=
  of_eq fun t => by
    rw [show HomogInst.enc (HomogInst.equivTuple.symm t) =
      encPair MatGrpInst.enc (encList QTMTInst.encFMat)
        (HomogInst.equivTuple (HomogInst.equivTuple.symm t)) from rfl,
      Equiv.apply_symm_apply]

/-- **Polynomial time of the local step.** -/
theorem locStep_polyTime (c₀ : ℕ)
    (hblk : ComputableInPolyTime blkA (encPair LargeCompInst.enc encUnary) encBlockOut)
    (hlay : ComputableInPolyTime layA MatGrpInst.enc encLayerOut)
    (hord : ComputableInPolyTime ordA PermGrp.enc encNat)
    (hhom : ComputableInPolyTime homA HomogInst.enc encHomogOut)
    (hlift : ComputableInPolyTime liftA (encPair (encPair (encPair LargeCompInst.enc encUnary)
      encBlockOut) (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (locStep blkA layA ordA homA liftA c₀)
      (encPair LargeCompInst.enc encUnary) encLocalOut := by
  have hJ : ComputableInPolyTime (fun x : LargeCompInst × ℕ => x.1)
      (encPair LargeCompInst.enc encUnary) LargeCompInst.enc := fst _ _
  have hq : ComputableInPolyTime (fun x : LargeCompInst × ℕ => (x.1, blkA x))
      (encPair LargeCompInst.enc encUnary) (encPair LargeCompInst.enc encBlockOut) :=
    hJ.prod hblk
  have hcomp : ComputableInPolyTime (fun x : LargeCompInst × ℕ => compOf layA ordA (x.1, blkA x))
      (encPair LargeCompInst.enc encUnary) (encList QTMTInst.encFMat) :=
    (compOf_polyTime hlay hord).comp hq
  have hds : ComputableInPolyTime (fun x : LargeCompInst × ℕ => (blkA x).1.length)
      (encPair LargeCompInst.enc encUnary) encUnary :=
    (length_list _).comp ((fst _ _).comp hblk)
  have hcond : ComputableInPolyTime (fun x : LargeCompInst × ℕ =>
      decide (x.1.base.p ^ (c₀ * (blkA x).1.length) < (blkA x).2.2.2))
      (encPair LargeCompInst.enc encUnary) encBool :=
    binary_lt' (binary_pow' (unary_to_binary.comp (p_polyTime.comp hJ)) (unary_mul' (const c₀) hds))
      ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hblk)))
  have hlifts : ComputableInPolyTime (fun x : LargeCompInst × ℕ =>
      liftA ((x, blkA x), compOf layA ordA (x.1, blkA x)))
      (encPair LargeCompInst.enc encUnary) (encList QTMTInst.encFMat) :=
    hlift.comp (g := fun x : LargeCompInst × ℕ => ((x, blkA x), compOf layA ordA (x.1, blkA x)))
      ((id'.prod hblk).prod hcomp)
  have hhm : ComputableInPolyTime (fun x : LargeCompInst × ℕ =>
      homA ⟨blockInst x.1 (blkA x), compOf layA ordA (x.1, blkA x)⟩)
      (encPair LargeCompInst.enc encUnary) encHomogOut :=
    hhom.comp (g := fun x : LargeCompInst × ℕ =>
      (⟨blockInst x.1 (blkA x), compOf layA ordA (x.1, blkA x)⟩ : HomogInst))
      (homogInst_polyTime.comp (g := fun x : LargeCompInst × ℕ =>
        (blockInst x.1 (blkA x), compOf layA ordA (x.1, blkA x)))
        ((blockInst_polyTime.comp hq).prod hcomp))
  have hw : ComputableInPolyTime (fun x : LargeCompInst × ℕ =>
      coordsOfHom x.1.base.p x.1.base.d (blkA x).1
        (homA ⟨blockInst x.1 (blkA x), compOf layA ordA (x.1, blkA x)⟩))
      (encPair LargeCompInst.enc encUnary) (encList (encList QTMTInst.encFVec)) :=
    coordsOfHom_polyTime.comp (g := fun x : LargeCompInst × ℕ =>
      ((x.1.base.p, x.1.base.d, (blkA x).1),
        homA ⟨blockInst x.1 (blkA x), compOf layA ordA (x.1, blkA x)⟩))
      (((p_polyTime.comp hJ).prod ((d_polyTime.comp hJ).prod ((fst _ _).comp hblk))).prod hhm)
  exact ite' hcond ((optionSome _).comp (hlifts.prod hw)) (const none)

end PolyTime

end GroupIso.MatrixGroup.LC
