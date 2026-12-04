import GroupIso.MatrixGroup.LC.LinkAlg
import GroupIso.MatrixGroup.LC.LocalAlg
import GroupIso.MatrixGroup.Alg.HomogPolyTime
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# `thm:large-component`, item 4: the diagonal links in polynomial time

`thm:large-component` (running time `p^{O(d)}·poly(insize)`, `thm:large-component`). Certificates for the
pieces of `LinkAlg.lean` and `linkAlg_polyTime` for the algorithm. The candidates `θ'` are at most
`budget` lists (`allVecs`), and every other step is linear algebra over `F_p` or `K_{s'}` on the
input. The Horner loop `sigmaE` keeps its state in normal form (`rd`), so its states are bounded.
-/

namespace GroupIso.MatrixGroup.LCLink

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
open GroupIso.MTC.Alg (rd addE scaleE mulE dotE entry colL length_encFElt_rd)
open GroupIso.FqLA (encField)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem fqKernel_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => FqLA.kernel ⟨p x, poly x⟩ (n x) (m x) (A x)) enc
      (encList QTMTInst.encFVec) :=
  FqLA.kernel_polyTime' hp hpoly hn hm hA

@[fun_prop]
theorem fqRank_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => FqLA.rank ⟨p x, poly x⟩ (n x) (m x) (A x)) enc encUnary :=
  FqLA.rank_polyTime' hp hpoly hn hm hA

end Compositional

/-! ### The block matrices -/

theorem blockIdx_polyTime : ComputableInPolyTime (fun o : FlagOut => FlagOut.blockIdx o)
    encFlagOut (encList (encPair encUnary encUnary)) := by
  have hlist : ComputableInPolyTime (fun o : FlagOut => List.range o.1.length) encFlagOut
      (encList encUnary) :=
    range.comp ((length_list _).comp (fst _ _))
  have hg : ComputableInPolyTime (fun q : FlagOut × ℕ => q.1.2.getD q.2 [])
      (encPair encFlagOut encUnary) (encList (encList QTMTInst.encFVec)) :=
    listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) []
  have hf : ComputableInPolyTime (fun q : FlagOut × ℕ =>
      (List.range (q.1.2.getD q.2 []).length).map fun a => (q.2, a))
      (encPair encFlagOut encUnary) (encList (encPair encUnary encUnary)) := by
    polytime
  exact flatMapWithInput (f := fun (o : FlagOut) (i : ℕ) =>
    (List.range (o.2.getD i []).length).map fun a => (i, a)) hlist hf

theorem lSpan_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => lSpan x.1 x.2)
    (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) := by
  have hb : ComputableInPolyTime (fun x : FlagOut × ℕ => ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1)
      (encPair encFlagOut encUnary) encUnary :=
    (fst _ _).comp (listGetDWithInput (blockIdx_polyTime.comp (fst _ _)) (snd _ _) (0, 0))
  have hg : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      x.1.1.getD (((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 - 1) [])
      (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) :=
    listGetDWithInput ((fst _ _).comp (fst _ _)) (unary_sub' hb (const 1)) []
  unfold lSpan
  exact ite' (encC := encBool) (unary_beq hb (const 0)) (const []) hg

/-- The parameters `(p, d, c₀, L)`. -/
abbrev encBP : ℕ × ℕ × List FVec × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)))

theorem blockCol_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
      blockCol x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2 x.2)
    (encPair (encPair encBP QTMTInst.encFMat) encUnary) QTMTInst.encFVec := by
  have hp : ComputableInPolyTime (fun x : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
      x.1.1.1) (encPair (encPair encBP QTMTInst.encFMat) encUnary) encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hd : ComputableInPolyTime (fun x : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
      x.1.1.2.1) (encPair (encPair encBP QTMTInst.encFMat) encUnary) encUnary :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hc0 : ComputableInPolyTime (fun x : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
      x.1.1.2.2.1) (encPair (encPair encBP QTMTInst.encFMat) encUnary)
      (encList QTMTInst.encFVec) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hL : ComputableInPolyTime (fun x : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
      x.1.1.2.2.2) (encPair (encPair encBP QTMTInst.encFMat) encUnary)
      (encList QTMTInst.encFVec) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hM : ComputableInPolyTime (fun x : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
      x.1.2) (encPair (encPair encBP QTMTInst.encFMat) encUnary) QTMTInst.encFMat :=
    (snd _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun x : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
      x.2) (encPair (encPair encBP QTMTInst.encFMat) encUnary) encUnary := snd _ _
  have happ := listAppend' hc0 hL
  have hv := listGetDWithInput hc0 hk []
  have hA := colsMatR_polyTime' hd happ
  have hb := mulVecF_polyTime' hp hd hM hv
  have hsol := solve_polyTime' hp hd ((length_list _).comp happ) hA hb
  have hget := optionGetDWithInput hsol (const [])
  unfold blockCol
  exact listTakeWithInput hget ((length_list _).comp hc0)

theorem blockMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec × List FVec) × FMat =>
      blockMat x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encBP QTMTInst.encFMat) QTMTInst.encFMat := by
  have hN : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec × List FVec) × FMat =>
      x.1.2.2.1.length) (encPair encBP QTMTInst.encFMat) encUnary :=
    (length_list _).comp ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))
  have hrange := range.comp hN
  have hcols : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec × List FVec) × FMat =>
      (List.range x.1.2.2.1.length).map fun k =>
        blockCol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 k)
      (encPair encBP QTMTInst.encFMat) (encList QTMTInst.encFVec) :=
    mapWith (encA := encUnary) (encB := QTMTInst.encFVec)
      (f := fun q : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
        blockCol q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2)
      (par := fun x : (ℕ × ℕ × List FVec × List FVec) × FMat => x)
      (list := fun x => List.range x.1.2.2.1.length) blockCol_polyTime id' hrange
  -- the entries, as a function of `((x, l), k)`
  set C := fun x : (ℕ × ℕ × List FVec × List FVec) × FMat =>
    (List.range x.1.2.2.1.length).map fun k => blockCol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 k
    with hC
  have hent : ComputableInPolyTime
      (fun q : (((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ) × ℕ =>
        ((C q.1.1).getD q.2 []).getD q.1.2 [])
      (encPair (encPair (encPair encBP QTMTInst.encFMat) encUnary) encUnary)
        QTMTInst.encElt :=
    listGetDWithInput (list := fun q : (((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ) × ℕ =>
        (C q.1.1).getD q.2 []) (index := fun q => q.1.2)
      (listGetDWithInput (list := fun q : (((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ) × ℕ =>
        C q.1.1) (index := fun q => q.2) (hcols.comp ((fst _ _).comp (fst _ _))) (snd _ _) [])
      ((snd _ _).comp (fst _ _)) []
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ =>
        (List.range q.1.1.2.2.1.length).map fun k => ((C q.1).getD k []).getD q.2 [])
      (encPair (encPair encBP QTMTInst.encFMat) encUnary) QTMTInst.encFVec :=
    mapWithInput (f := fun (q : ((ℕ × ℕ × List FVec × List FVec) × FMat) × ℕ) (k : ℕ) =>
        ((C q.1).getD k []).getD q.2 [])
      (list := fun q => List.range q.1.1.2.2.1.length) (hrange.comp (fst _ _)) hent
  have hmat : ComputableInPolyTime
      (fun x : (ℕ × ℕ × List FVec × List FVec) × FMat =>
        (List.range x.1.2.2.1.length).map fun l =>
          (List.range x.1.2.2.1.length).map fun k => ((C x).getD k []).getD l [])
      (encPair encBP QTMTInst.encFMat) QTMTInst.encFMat :=
    mapWithInput (f := fun (x : (ℕ × ℕ × List FVec × List FVec) × FMat) (l : ℕ) =>
        (List.range x.1.2.2.1.length).map fun k => ((C x).getD k []).getD l [])
      (list := fun x => List.range x.1.2.2.1.length) hrange hrow
  convert hmat using 1
  funext x
  unfold blockMat
  refine List.map_congr_left fun l _ => List.map_congr_left fun k hk => ?_
  rw [hC]
  dsimp only
  rw [FqLA.getD_map_range _ _ _ (List.mem_range.1 hk)]

/-! ### Natural matrices -/

/-- The parameters `((p, poly), a, N, ξ)`. -/
abbrev encNP : (ℕ × List ℕ) × ℕ × ℕ × FMat ↪ List Bool :=
  encPair encField (encPair encUnary (encPair encUnary QTMTInst.encFMat))

theorem xiMul_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat =>
      xiMul ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encNP QTMTInst.encFMat) QTMTInst.encFMat := by
  have hent : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ) × ℕ =>
        dotE ⟨q.1.1.1.1.1, q.1.1.1.1.2⟩ q.1.1.1.2.2.1 (q.1.1.1.2.2.2.getD q.1.2 [])
          (colL q.1.1.1.2.2.1 q.2 q.1.1.2))
      (encPair (encPair (encPair encNP QTMTInst.encFMat) encUnary) encUnary)
        QTMTInst.encElt := by
    have h : ComputableInPolyTime
        (fun q : ((((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ) × ℕ =>
          q.1.1.1.2.2.2.getD q.1.2 [])
        (encPair (encPair (encPair encNP QTMTInst.encFMat) encUnary) encUnary)
          QTMTInst.encFVec :=
      listGetDWithInput (list := fun q : ((((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ) × ℕ =>
        q.1.1.1.2.2.2) (index := fun q => q.1.2) (by polytime) (by polytime) []
    polytime
  have hrow : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ =>
        (List.range q.1.1.2.2.1).map fun k =>
          dotE ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.2.1 (q.1.1.2.2.2.getD q.2 []) (colL q.1.1.2.2.1 k q.1.2))
      (encPair (encPair encNP QTMTInst.encFMat) encUnary) QTMTInst.encFVec :=
    mapWithInput (f := fun (q : (((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ) (k : ℕ) =>
        dotE ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.2.1 (q.1.1.2.2.2.getD q.2 []) (colL q.1.1.2.2.1 k q.1.2))
      (list := fun q => List.range q.1.1.2.2.1) (by polytime) hent
  unfold xiMul
  exact mapWithInput (f := fun (x : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) (r : ℕ) =>
      (List.range x.1.2.2.1).map fun k =>
        dotE ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 (x.1.2.2.2.getD r []) (colL x.1.2.2.1 k x.2))
    (list := fun x => List.range x.1.2.1) (by polytime) hrow

theorem transposeL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat => transposeL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat := by
  have hrow : ComputableInPolyTime (fun q : (ℕ × ℕ × FMat) × ℕ =>
      (List.range q.1.1).map fun r => entry q.1.2.2 r q.2)
      (encPair (encPair encUnary (encPair encUnary QTMTInst.encFMat)) encUnary)
      QTMTInst.encFVec :=
    mapWithInput (f := fun (q : (ℕ × ℕ × FMat) × ℕ) (r : ℕ) => entry q.1.2.2 r q.2)
      (list := fun q => List.range q.1.1) (by polytime) (by polytime)
  unfold transposeL
  exact mapWithInput (f := fun (x : ℕ × ℕ × FMat) (l : ℕ) =>
      (List.range x.1).map fun r => entry x.2.2 r l)
    (list := fun x => List.range x.2.1) (by polytime) hrow

theorem natMat_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat =>
      natMat ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encNP QTMTInst.encFMat) QTMTInst.encFMat := by
  have hT : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat =>
      transposeL x.1.2.1 x.1.2.2.1 x.1.2.2.2) (encPair encNP QTMTInst.encFMat) QTMTInst.encFMat :=
    transposeL_polyTime.comp (g := fun x : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat =>
      (x.1.2.1, x.1.2.2.1, x.1.2.2.2)) (by polytime)
  have hX := xiMul_polyTime
  have hrow : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ =>
      (FqLA.solve ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.2.1 q.1.1.2.1
        (transposeL q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2)
        ((xiMul ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2).getD q.2 [])).getD [])
      (encPair (encPair encNP QTMTInst.encFMat) encUnary) QTMTInst.encFVec := by
    have hb : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ =>
        (xiMul ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2).getD q.2 [])
        (encPair (encPair encNP QTMTInst.encFMat) encUnary) QTMTInst.encFVec :=
      listGetDWithInput (list := fun q : (((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ =>
          xiMul ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2)
        (index := fun q => q.2) (hX.comp (fst _ _)) (snd _ _) []
    have hA := hT.comp (fst (encPair encNP QTMTInst.encFMat) encUnary)
    have hsol := FqLA.solve_polyTime' (p := fun q : (((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) × ℕ =>
        q.1.1.1.1) (poly := fun q => q.1.1.1.2) (n := fun q => q.1.1.2.2.1) (m := fun q => q.1.1.2.1)
      (by polytime) (by polytime) (by polytime) (by polytime) hA hb
    exact optionGetDWithInput hsol (const [])
  unfold natMat
  exact mapWithInput (f := fun (x : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FMat) (r : ℕ) =>
      (FqLA.solve ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 x.1.2.1 (transposeL x.1.2.1 x.1.2.2.1 x.1.2.2.2)
        ((xiMul ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2).getD r [])).getD [])
    (list := fun x => List.range x.1.2.1) (by polytime) hrow


/-- The natural matrices of the generators at a block. -/
theorem natsOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × BlkL) × List FMat => natsOf x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair encUnary
      (encPair QTMTInst.encFMat (encPair (encList QTMTInst.encFVec)
        (encList QTMTInst.encFVec))))))) (encList QTMTInst.encFMat))
    (encList QTMTInst.encFMat) := by
  have hbm : ComputableInPolyTime (fun q : (ℕ × ℕ × BlkL) × FMat =>
      blockMat q.1.1 q.1.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair encUnary
        (encPair QTMTInst.encFMat (encPair (encList QTMTInst.encFVec)
          (encList QTMTInst.encFVec))))))) QTMTInst.encFMat) QTMTInst.encFMat :=
    blockMat_polyTime.comp (g := fun q : (ℕ × ℕ × BlkL) × FMat =>
      ((q.1.1, q.1.2.1, q.1.2.2.2.2.2.1, q.1.2.2.2.2.2.2), q.2)) (by polytime)
  have hpar : ComputableInPolyTime (fun q : (ℕ × ℕ × BlkL) × FMat =>
      ((q.1.1, q.1.2.2.1), q.1.2.2.2.1, q.1.2.2.2.2.2.1.length, q.1.2.2.2.2.1))
      (encPair (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair encUnary
        (encPair QTMTInst.encFMat (encPair (encList QTMTInst.encFVec)
          (encList QTMTInst.encFVec))))))) QTMTInst.encFMat) encNP := by
    polytime
  have hf : ComputableInPolyTime (fun q : (ℕ × ℕ × BlkL) × FMat =>
      natMat ⟨q.1.1, q.1.2.2.1⟩ q.1.2.2.2.1 q.1.2.2.2.2.2.1.length q.1.2.2.2.2.1
        (blockMat q.1.1 q.1.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 q.2))
      (encPair (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair encUnary
        (encPair QTMTInst.encFMat (encPair (encList QTMTInst.encFVec)
          (encList QTMTInst.encFVec))))))) QTMTInst.encFMat) QTMTInst.encFMat :=
    natMat_polyTime.comp (g := fun q : (ℕ × ℕ × BlkL) × FMat =>
      (((q.1.1, q.1.2.2.1), q.1.2.2.2.1, q.1.2.2.2.2.2.1.length, q.1.2.2.2.2.1),
        blockMat q.1.1 q.1.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 q.2))
      (hpar.prod hbm)
  unfold natsOf
  exact mapWith (f := fun q : (ℕ × ℕ × BlkL) × FMat =>
      natMat ⟨q.1.1, q.1.2.2.1⟩ q.1.2.2.2.1 q.1.2.2.2.2.2.1.length q.1.2.2.2.2.1
        (blockMat q.1.1 q.1.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 q.2))
    (par := fun x : (ℕ × ℕ × BlkL) × List FMat => x.1) (list := fun x => x.2) hf (fst _ _)
    (snd _ _)

/-! ### Candidates and the field homomorphism -/

theorem cands_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => cands x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList (encList encUnary)) := by
  unfold cands
  polytime

/-- `sigmaE` with its parameters `(field, θ')` as one argument. -/
def sigmaStepP (par : (ℕ × List ℕ) × FElt) (r : FElt) (c : ℕ) : FElt :=
  rd ⟨par.1.1, par.1.2⟩ (addE (mulE ⟨par.1.1, par.1.2⟩ par.2 r) [c])

theorem sigmaStepP_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × FElt) × FElt) × ℕ => sigmaStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encField (encList encUnary)) (encList encUnary)) encUnary)
    (encList encUnary) := by
  unfold sigmaStepP
  polytime

theorem sigmaE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt × FElt => sigmaE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => (x.1, x.2.1))
      (encPair encField (encPair (encList encUnary) (encList encUnary)))
      (encPair encField (encList encUnary)) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => x.2.2.reverse)
      (encPair encField (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => rd ⟨x.1.1, x.1.2⟩ [])
      (encPair encField (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × FElt × FElt =>
      (encPair encField (encPair (encList encUnary) (encList encUnary)) x).length)
      (fun x => (x.1.2.length - 1) * (2 * x.1.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt =>
        (x.1.2.length - 1) * (2 * x.1.1 + 1))
        (encPair encField (encPair (encList encUnary) (encList encUnary))) encUnary := by
      polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary) (encP := encPair encField (encList encUnary)) hpar hlist hinit
    sigmaStepP_polyTime hgrowth fun x state c _ =>
      (length_encFElt_rd ⟨x.1.1, x.1.2⟩ _).trans (Nat.le_add_left _ _)
  exact h

/-! ### The linear system -/

theorem sigmaM_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × FElt × ℕ) × FMat => sigmaM ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encField (encPair (encList encUnary) encUnary)) QTMTInst.encFMat)
    QTMTInst.encFMat := by
  have hent : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × FElt × ℕ) × FMat) × ℕ) × ℕ =>
        sigmaE ⟨q.1.1.1.1.1, q.1.1.1.1.2⟩ q.1.1.1.2.1 (entry q.1.1.2 q.1.2 q.2))
      (encPair (encPair (encPair (encPair encField (encPair (encList encUnary) encUnary))
        QTMTInst.encFMat) encUnary) encUnary) (encList encUnary) :=
    sigmaE_polyTime.comp (g := fun q : ((((ℕ × List ℕ) × FElt × ℕ) × FMat) × ℕ) × ℕ =>
      ((q.1.1.1.1.1, q.1.1.1.1.2), q.1.1.1.2.1, entry q.1.1.2 q.1.2 q.2)) (by polytime)
  have hrow : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × FElt × ℕ) × FMat) × ℕ =>
        (List.range q.1.1.2.2).map fun j => sigmaE ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.1 (entry q.1.2 q.2 j))
      (encPair (encPair (encPair encField (encPair (encList encUnary) encUnary))
        QTMTInst.encFMat) encUnary) QTMTInst.encFVec :=
    mapWithInput (f := fun (q : (((ℕ × List ℕ) × FElt × ℕ) × FMat) × ℕ) (j : ℕ) =>
        sigmaE ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.1 (entry q.1.2 q.2 j))
      (list := fun q => List.range q.1.1.2.2) (by polytime) hent
  unfold sigmaM
  exact mapWithInput (f := fun (x : ((ℕ × List ℕ) × FElt × ℕ) × FMat) (i : ℕ) =>
      (List.range x.1.2.2).map fun j => sigmaE ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 (entry x.2 i j))
    (list := fun x => List.range x.1.2.2) (by polytime) hrow


theorem sysCoef_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × Bool × FMat × FMat) × ℕ × ℕ =>
      sysCoef ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encField (encPair encUnary (encPair encBool (encPair QTMTInst.encFMat
      QTMTInst.encFMat)))) (encPair encUnary encUnary)) (encList encUnary) := by
  unfold sysCoef subE
  polytime

/-- The parameters `((p, poly'), a, a', dual, Hs, G's)` of the system. -/
abbrev encSP : (ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat ↪ List Bool :=
  encPair encField (encPair encUnary (encPair encUnary (encPair encBool
    (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))))

theorem sysL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat =>
      sysL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    encSP QTMTInst.encFMat := by
  have hm : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat =>
      x.2.2.1 * x.2.1) encSP encUnary := by
    polytime
  have hent : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
        sysCoef ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.1 q.1.1.2.2.2.1
          (q.1.1.2.2.2.2.2.getD (q.1.2 / (q.1.1.2.2.1 * q.1.1.2.1)) [])
          (q.1.1.2.2.2.2.1.getD (q.1.2 / (q.1.1.2.2.1 * q.1.1.2.1)) [])
          (q.1.2 % (q.1.1.2.2.1 * q.1.1.2.1)) q.2)
      (encPair (encPair encSP encUnary) encUnary) (encList encUnary) := by
    have hmm : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          q.1.1.2.2.1 * q.1.1.2.1) (encPair (encPair encSP encUnary) encUnary) encUnary :=
      hm.comp ((fst _ _).comp (fst _ _))
    have hj : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          q.1.2 / (q.1.1.2.2.1 * q.1.1.2.1)) (encPair (encPair encSP encUnary) encUnary)
          encUnary :=
      unary_div' ((snd _ _).comp (fst _ _)) hmm
    have hG : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          q.1.1.2.2.2.2.2.getD (q.1.2 / (q.1.1.2.2.1 * q.1.1.2.1)) [])
        (encPair (encPair encSP encUnary) encUnary) QTMTInst.encFMat :=
      listGetDWithInput (list := fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) ×
        ℕ) × ℕ => q.1.1.2.2.2.2.2) (by polytime) hj []
    have hH : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          q.1.1.2.2.2.2.1.getD (q.1.2 / (q.1.1.2.2.1 * q.1.1.2.1)) [])
        (encPair (encPair encSP encUnary) encUnary) QTMTInst.encFMat :=
      listGetDWithInput (list := fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) ×
        ℕ) × ℕ => q.1.1.2.2.2.2.1) (by polytime) hj []
    have hr : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          q.1.2 % (q.1.1.2.2.1 * q.1.1.2.1)) (encPair (encPair encSP encUnary) encUnary)
          encUnary :=
      unary_mod' ((snd _ _).comp (fst _ _)) hmm
    have hfield : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          (q.1.1.1.1, q.1.1.1.2)) (encPair (encPair encSP encUnary) encUnary) encField := by
      polytime
    have ha : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          q.1.1.2.1) (encPair (encPair encSP encUnary) encUnary) encUnary := by
      polytime
    have hdual : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
          q.1.1.2.2.2.1) (encPair (encPair encSP encUnary) encUnary) encBool := by
      polytime
    exact sysCoef_polyTime.comp
      (g := fun q : (((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ) × ℕ =>
        (((q.1.1.1.1, q.1.1.1.2), q.1.1.2.1, q.1.1.2.2.2.1,
          q.1.1.2.2.2.2.2.getD (q.1.2 / (q.1.1.2.2.1 * q.1.1.2.1)) [],
          q.1.1.2.2.2.2.1.getD (q.1.2 / (q.1.1.2.2.1 * q.1.1.2.1)) []),
          q.1.2 % (q.1.1.2.2.1 * q.1.1.2.1), q.2))
      (((hfield.prod (ha.prod (hdual.prod (hG.prod hH))))).prod (hr.prod (snd _ _)))
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ =>
        (List.range (q.1.2.2.1 * q.1.2.1)).map fun c =>
          sysCoef ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.2.2.1
            (q.1.2.2.2.2.2.getD (q.2 / (q.1.2.2.1 * q.1.2.1)) [])
            (q.1.2.2.2.2.1.getD (q.2 / (q.1.2.2.1 * q.1.2.1)) [])
            (q.2 % (q.1.2.2.1 * q.1.2.1)) c)
      (encPair encSP encUnary) QTMTInst.encFVec :=
    mapWithInput (f := fun (q : ((ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat) × ℕ)
        (c : ℕ) => sysCoef ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.2.2.1
          (q.1.2.2.2.2.2.getD (q.2 / (q.1.2.2.1 * q.1.2.1)) [])
          (q.1.2.2.2.2.1.getD (q.2 / (q.1.2.2.1 * q.1.2.1)) [])
          (q.2 % (q.1.2.2.1 * q.1.2.1)) c)
      (list := fun q => List.range (q.1.2.2.1 * q.1.2.1)) (range.comp (hm.comp (fst _ _))) hent
  unfold sysL
  exact mapWithInput (f := fun (x : (ℕ × List ℕ) × ℕ × ℕ × Bool × List FMat × List FMat)
      (i : ℕ) => (List.range (x.2.2.1 * x.2.1)).map fun c =>
        sysCoef ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.2.1 (x.2.2.2.2.2.getD (i / (x.2.2.1 * x.2.1)) [])
          (x.2.2.2.2.1.getD (i / (x.2.2.1 * x.2.1)) []) (i % (x.2.2.1 * x.2.1)) c)
    (list := fun x => List.range (x.2.2.2.2.2.length * (x.2.2.1 * x.2.1)))
    (range.comp (unary_mul' (by polytime) hm)) hrow

theorem vecToMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec => vecToMat x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFVec)) QTMTInst.encFMat := by
  have hrow : ComputableInPolyTime (fun q : (ℕ × ℕ × FVec) × ℕ =>
      (List.range q.1.2.1).map fun v => q.1.2.2.getD (q.2 * q.1.2.1 + v) [])
      (encPair (encPair encUnary (encPair encUnary QTMTInst.encFVec)) encUnary)
      QTMTInst.encFVec :=
    mapWithInput (f := fun (q : (ℕ × ℕ × FVec) × ℕ) (v : ℕ) => q.1.2.2.getD (q.2 * q.1.2.1 + v) [])
      (list := fun q => List.range q.1.2.1) (by polytime)
      (listGetDWithInput (list := fun z : ((ℕ × ℕ × FVec) × ℕ) × ℕ => z.1.1.2.2)
        (index := fun z => z.1.2 * z.1.1.2.1 + z.2) (by polytime) (by polytime) [])
  unfold vecToMat
  exact mapWithInput (f := fun (x : ℕ × ℕ × FVec) (u : ℕ) =>
      (List.range x.2.1).map fun v => x.2.2.getD (u * x.2.1 + v) [])
    (list := fun x => List.range x.1) (by polytime) hrow


/-- The parameters `((p, poly'), a, a', Gs, G's)` of a candidate. -/
abbrev encTP : (ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat ↪ List Bool :=
  encPair encField (encPair encUnary (encPair encUnary
    (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat))))

theorem tryLink_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
      tryLink x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair encTP (encPair (encList encUnary) encBool)) QTMTInst.encFMat := by
  have hHs : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
        x.1.2.2.2.1.map (sigmaM ⟨x.1.1.1, x.1.1.2⟩ x.2.1 x.1.2.1))
      (encPair encTP (encPair (encList encUnary) encBool)) (encList QTMTInst.encFMat) :=
    mapWith (f := fun q : (((ℕ × List ℕ) × FElt × ℕ) × FMat) =>
        sigmaM ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.2 q.2)
      (par := fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
        ((x.1.1.1, x.1.1.2), x.2.1, x.1.2.1))
      (list := fun x => x.1.2.2.2.1) sigmaM_polyTime (by polytime) (by polytime)
  have hsys : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
        sysL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.2.2
          (x.1.2.2.2.1.map (sigmaM ⟨x.1.1.1, x.1.1.2⟩ x.2.1 x.1.2.1)) x.1.2.2.2.2)
      (encPair encTP (encPair (encList encUnary) encBool)) QTMTInst.encFMat := by
    have hpar : ComputableInPolyTime
        (fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
          ((x.1.1.1, x.1.1.2), x.1.2.1, x.1.2.2.1, x.2.2))
        (encPair encTP (encPair (encList encUnary) encBool))
        (encPair encField (encPair encUnary (encPair encUnary encBool))) := by
      polytime
    exact sysL_polyTime.comp
      (g := fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
        ((x.1.1.1, x.1.1.2), x.1.2.1, x.1.2.2.1, x.2.2,
          x.1.2.2.2.1.map (sigmaM ⟨x.1.1.1, x.1.1.2⟩ x.2.1 x.1.2.1), x.1.2.2.2.2))
      (((fst _ _).comp hpar).prod (((fst _ _).comp ((snd _ _).comp hpar)).prod
        (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp hpar))).prod
          (((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpar))).prod
            (hHs.prod (by polytime))))))
  have hker : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
        FqLA.kernel ⟨x.1.1.1, x.1.1.2⟩ (x.1.2.2.2.2.length * (x.1.2.2.1 * x.1.2.1))
          (x.1.2.2.1 * x.1.2.1)
          (sysL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.2.2
            (x.1.2.2.2.1.map (sigmaM ⟨x.1.1.1, x.1.1.2⟩ x.2.1 x.1.2.1)) x.1.2.2.2.2))
      (encPair encTP (encPair (encList encUnary) encBool)) (encList QTMTInst.encFVec) :=
    fqKernel_polyTime' (by polytime) (by polytime) (by polytime) (by polytime) hsys
  have hhead := (ComputableInPolyTime.headD (encA := QTMTInst.encFVec)
    (encL := encList QTMTInst.encFVec) ([] : FVec)).comp hker
  unfold tryLink
  exact vecToMat_polyTime.comp
    (g := fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool =>
      (x.1.2.2.1, x.1.2.1, (FqLA.kernel ⟨x.1.1.1, x.1.1.2⟩
        (x.1.2.2.2.2.length * (x.1.2.2.1 * x.1.2.1)) (x.1.2.2.1 * x.1.2.1)
        (sysL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.2.2
          (x.1.2.2.2.1.map (sigmaM ⟨x.1.1.1, x.1.1.2⟩ x.2.1 x.1.2.1)) x.1.2.2.2.2)).headD []))
    ((by polytime : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool => x.1.2.2.1)
      (encPair encTP (encPair (encList encUnary) encBool)) encUnary).prod
      ((by polytime : ComputableInPolyTime
        (fun x : ((ℕ × List ℕ) × ℕ × ℕ × List FMat × List FMat) × FElt × Bool => x.1.2.1)
        (encPair encTP (encPair (encList encUnary) encBool)) encUnary).prod hhead))


/-! ### The search -/

/-- The encoding of the data of a block. -/
abbrev encBlk : BlkL ↪ List Bool :=
  encPair (encList encUnary) (encPair encUnary (encPair QTMTInst.encFMat
    (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec))))

/-- The parameters `(p, budget, b, b', Gs, G's)` of the search. -/
abbrev encLP : (ℕ × ℕ × BlkL × BlkL × List FMat × List FMat) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBlk (encPair encBlk
    (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))))

theorem linkCands_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat =>
      linkCands x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    encLP (encList LC.encLinkData) := by
  have htp : ComputableInPolyTime (fun x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat =>
      ((x.1, x.2.2.2.1.1), x.2.2.1.2.1, x.2.2.2.1.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) encLP encTP := by
    polytime
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × BlkL × BlkL × List FMat × List FMat) × FElt) × Bool =>
        (q.1.2, q.2, tryLink q.1.1.1 q.1.1.2.2.2.1.1 q.1.1.2.2.1.2.1 q.1.1.2.2.2.1.2.1
          q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2 q.1.2 q.2))
      (encPair (encPair encLP (encList encUnary)) encBool) LC.encLinkData := by
    have ht := tryLink_polyTime.comp
      (g := fun q : ((ℕ × ℕ × BlkL × BlkL × List FMat × List FMat) × FElt) × Bool =>
        (((q.1.1.1, q.1.1.2.2.2.1.1), q.1.1.2.2.1.2.1, q.1.1.2.2.2.1.2.1, q.1.1.2.2.2.2.1,
          q.1.1.2.2.2.2.2), q.1.2, q.2))
      ((htp.comp ((fst _ _).comp (fst _ _))).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
    exact ((snd _ _).comp (fst _ _)).prod ((snd _ _).prod ht)
  have hdual : ComputableInPolyTime
      (fun q : (ℕ × ℕ × BlkL × BlkL × List FMat × List FMat) × FElt =>
        [false, true].map fun dual => (q.2, dual, tryLink q.1.1 q.1.2.2.2.1.1 q.1.2.2.1.2.1
          q.1.2.2.2.1.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2 q.2 dual))
      (encPair encLP (encList encUnary)) (encList LC.encLinkData) :=
    mapWith (f := fun q : ((ℕ × ℕ × BlkL × BlkL × List FMat × List FMat) × FElt) × Bool =>
        (q.1.2, q.2, tryLink q.1.1.1 q.1.1.2.2.2.1.1 q.1.1.2.2.1.2.1 q.1.1.2.2.2.1.2.1
          q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2 q.1.2 q.2))
      (par := fun q => q) (list := fun _ => [false, true]) hinner id' (const _)
  have hc : ComputableInPolyTime (fun x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat =>
      cands x.1 (x.2.2.2.1.1.length - 1) x.2.1) encLP (encList (encList encUnary)) :=
    cands_polyTime.comp (g := fun x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat =>
      (x.1, x.2.2.2.1.1.length - 1, x.2.1)) (by polytime)
  unfold linkCands
  exact flatMapWithInput (f := fun (x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat)
      (θ' : FElt) => [false, true].map fun dual => (θ', dual, tryLink x.1 x.2.2.2.1.1 x.2.2.1.2.1
        x.2.2.2.1.2.1 x.2.2.2.2.1 x.2.2.2.2.2 θ' dual)) hc hdual

theorem accept_polyTime : ComputableInPolyTime
    (fun q : (ℕ × BlkL × BlkL) × LC.LinkData => accept q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encUnary (encPair encBlk encBlk)) LC.encLinkData) encBool := by
  have hz : ComputableInPolyTime (fun q : (ℕ × BlkL × BlkL) × LC.LinkData =>
      rd ⟨q.1.1, q.1.2.2.1⟩ (sigmaE ⟨q.1.1, q.1.2.2.1⟩ q.2.1 q.1.2.1.1))
      (encPair (encPair encUnary (encPair encBlk encBlk)) LC.encLinkData) (encList encUnary) := by
    have hg : ComputableInPolyTime (fun q : (ℕ × BlkL × BlkL) × LC.LinkData =>
        ((q.1.1, q.1.2.2.1), q.2.1, q.1.2.1.1))
        (encPair (encPair encUnary (encPair encBlk encBlk)) LC.encLinkData)
        (encPair encField (encPair (encList encUnary) (encList encUnary))) := by
      polytime
    have hs := sigmaE_polyTime.comp (g := fun q : (ℕ × BlkL × BlkL) × LC.LinkData =>
      ((q.1.1, q.1.2.2.1), q.2.1, q.1.2.1.1)) hg
    polytime
  unfold accept isZeroE
  polytime

theorem linkSearch_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat =>
      linkSearch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    encLP LC.encLinkData := by
  have hfind : ComputableInPolyTime (fun x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat =>
      (linkCands x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).find? fun r =>
        accept x.1 x.2.2.1 x.2.2.2.1 r) encLP (encOption LC.encLinkData) :=
    findWith (test := fun q : (ℕ × BlkL × BlkL) × LC.LinkData => accept q.1.1 q.1.2.1 q.1.2.2 q.2)
      (par := fun x : ℕ × ℕ × BlkL × BlkL × List FMat × List FMat => (x.1, x.2.2.1, x.2.2.2.1))
      (list := fun x => linkCands x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      accept_polyTime (by polytime) linkCands_polyTime
  unfold linkSearch
  exact optionGetDWithInput hfind (const _)

theorem blkOf_polyTime : ComputableInPolyTime
    (fun x : FlagOut × List LocalOut × List CoordOut × ℕ => blkOf x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encFlagOut (encPair (encList LC.encLocalOut) (encPair (encList LC.encCoordOut) encUnary)))
    encBlk := by
  have hc : ComputableInPolyTime (fun x : FlagOut × List LocalOut × List CoordOut × ℕ =>
      (x.2.2.1.getD x.2.2.2 none).getD ([], 0, [], []))
      (encPair encFlagOut (encPair (encList LC.encLocalOut) (encPair (encList LC.encCoordOut) encUnary)))
      (encPair (encList encUnary) (encPair encUnary (encPair QTMTInst.encFMat
        (encList QTMTInst.encFMat)))) :=
    optionGetDWithInput (listGetDWithInput (list := fun x : FlagOut × List LocalOut ×
      List CoordOut × ℕ => x.2.2.1) (index := fun x => x.2.2.2) (by polytime) (by polytime) none)
      (const _)
  have hl : ComputableInPolyTime (fun x : FlagOut × List LocalOut × List CoordOut × ℕ =>
      ((x.2.1.getD x.2.2.2 none).getD ([], [])).2.getD 0 [])
      (encPair encFlagOut (encPair (encList LC.encLocalOut) (encPair (encList LC.encCoordOut) encUnary)))
      (encList QTMTInst.encFVec) :=
    listGetDWithInput (list := fun x : FlagOut × List LocalOut × List CoordOut × ℕ =>
        ((x.2.1.getD x.2.2.2 none).getD ([], [])).2) (index := fun _ => 0)
      ((snd _ _).comp (optionGetDWithInput (listGetDWithInput (list := fun x : FlagOut ×
        List LocalOut × List CoordOut × ℕ => x.2.1) (index := fun x => x.2.2.2) (by polytime)
        (by polytime) none) (const _))) (const 0) []
  have hL : ComputableInPolyTime (fun x : FlagOut × List LocalOut × List CoordOut × ℕ =>
      lSpan x.1 x.2.2.2)
      (encPair encFlagOut (encPair (encList LC.encLocalOut) (encPair (encList LC.encCoordOut) encUnary)))
      (encList QTMTInst.encFVec) :=
    lSpan_polyTime.comp (g := fun x : FlagOut × List LocalOut × List CoordOut × ℕ =>
      (x.1, x.2.2.2)) (by polytime)
  unfold blkOf
  exact ((fst _ _).comp hc).prod (((fst _ _).comp ((snd _ _).comp hc)).prod
    (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp hc))).prod (hl.prod hL)))


/-- The input encoding of `diagonal_link`. -/
noncomputable abbrev encLinkIn : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ ↪
    List Bool :=
  encPair (encPair LargeCompInst.enc (encPair (encList LC.encLocalOut) (encList LC.encCoordOut)))
    (encPair LC.encFactorOut (encPair encUnary encUnary))

/-- **The algorithm of the diagonal links runs in polynomial time.** -/
theorem linkAlg_polyTime : ComputableInPolyTime linkAlg encLinkIn LC.encLinkData := by
  have hJ : ComputableInPolyTime
      (fun x : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ => x.1.1)
      encLinkIn LargeCompInst.enc := (fst _ _).comp (fst _ _)
  have hp := LC.p_polyTime.comp hJ
  have hd := LC.d_polyTime.comp hJ
  have hbud := LC.budget_polyTime.comp hJ
  have ho := LC.flag_polyTime.comp hJ
  have hloc : ComputableInPolyTime
      (fun x : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ => x.1.2.1)
      encLinkIn (encList LC.encLocalOut) := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hco : ComputableInPolyTime
      (fun x : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ => x.1.2.2)
      encLinkIn (encList LC.encCoordOut) := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hgens : ComputableInPolyTime
      (fun x : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ => x.2.1.2.1)
      encLinkIn (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (snd _ _)))
  have hs : ComputableInPolyTime
      (fun x : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ => x.2.2.1)
      encLinkIn encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hs' : ComputableInPolyTime
      (fun x : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ => x.2.2.2)
      encLinkIn encUnary := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hb := blkOf_polyTime.comp (g := fun x : (LargeCompInst × List LocalOut × List CoordOut) ×
    FactorOut × ℕ × ℕ => (x.1.1.flag, x.1.2.1, x.1.2.2, x.2.2.1)) (ho.prod (hloc.prod (hco.prod hs)))
  have hb' := blkOf_polyTime.comp (g := fun x : (LargeCompInst × List LocalOut × List CoordOut) ×
    FactorOut × ℕ × ℕ => (x.1.1.flag, x.1.2.1, x.1.2.2, x.2.2.2)) (ho.prod (hloc.prod (hco.prod hs')))
  have hG := natsOf_polyTime.comp (g := fun x : (LargeCompInst × List LocalOut × List CoordOut) ×
    FactorOut × ℕ × ℕ => ((x.1.1.base.p, x.1.1.base.d, blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.1),
      x.2.1.2.1)) ((hp.prod (hd.prod hb)).prod hgens)
  have hG' := natsOf_polyTime.comp (g := fun x : (LargeCompInst × List LocalOut × List CoordOut) ×
    FactorOut × ℕ × ℕ => ((x.1.1.base.p, x.1.1.base.d, blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.2),
      x.2.1.2.1)) ((hp.prod (hd.prod hb')).prod hgens)
  exact linkSearch_polyTime.comp (g := fun x : (LargeCompInst × List LocalOut × List CoordOut) ×
    FactorOut × ℕ × ℕ => (x.1.1.base.p, x.1.1.base.budget,
      blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.1, blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.2,
      natsOf x.1.1.base.p x.1.1.base.d (blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.1) x.2.1.2.1,
      natsOf x.1.1.base.p x.1.1.base.d (blkOf x.1.1.flag x.1.2.1 x.1.2.2 x.2.2.2) x.2.1.2.1))
    (hp.prod (hbud.prod (hb.prod (hb'.prod (hG.prod hG')))))

end GroupIso.MatrixGroup.LCLink
