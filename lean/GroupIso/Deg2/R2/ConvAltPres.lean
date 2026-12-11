import GroupIso.Deg2.R2.ConvLayer
import GroupIso.Deg2.R2.ConvAltSpec

/-!
# The conversion: the auxiliary permutation module of an alternating factor

`transport:present-each-alternating-dominant-factor-inside-auxiliary-module` (Appendix `rewrite:conversion`, case (iii) of "Present each
alternating-dominant factor inside an auxiliary module"), with `thm:alternating-dominant-actions`
item 2 (`thm:alternating-dominant-actions`) and the axis argument of its proof (`thm:alternating-dominant-actions`).

* `altPAlg`, `conv_altPres` (proved): for a converted factor whose layer is alternating with
  large degrees (`AltLarge`), the restriction of the assembled auxiliary module of
  `thm:alternating-dominant-actions` to the blocks of the layer is an auxiliary presentation with
  summand stabilizer bound `p^{5d}`, and its kernel contains the kernel of the assembled module.
  The algorithm is `GroupIso.W4Convert.altCore` (`Deg2/R2/ConvAltAlg.lean`); its correctness is
  `GroupIso.W4Convert.altOf_correct` (`Deg2/R2/ConvAltSpec.lean`, with the linear algebra in
  `ConvAltLin.lean` and the group action in `ConvAltGrp.lean`).
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix

/-- **The algorithm** (`GroupIso.W4Convert.altOf`). -/
def altPAlg (q : (ConvIn × ℕ) × LayerData) : AuxPres :=
  GroupIso.W4Convert.altOf q.1.1.1 q.1.1.2.1 q.1.1.2.2.2 q.1.2 q.2.1

open ComputableInPolyTime in
theorem altPAlg_polyTime : ComputableInPolyTime altPAlg
    (encPair (encPair encConvIn encUnary) encLayerData) encAuxPres := by
  have hT := tupleC_polyTime.comp (fst encCallSt (encPair encFlagOut (encPair encLargeCompOut
    encAltDomOut)))
  have hq : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1)
      (encPair (encPair encConvIn encUnary) encLayerData) (encPair encConvIn encUnary) := fst _ _
  have hf : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.1.1)
      (encPair (encPair encConvIn encUnary) encLayerData) encCallSt :=
    (fst _ _).comp ((fst _ _).comp hq)
  have hp : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.1.1.1.field.p)
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary := cpOf_polyTime.comp hf
  have hd0 : ComputableInPolyTime origDim encCallSt encUnary := by unfold origDim; polytime
  have hd : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => origDim q.1.1.1)
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary := hd0.comp hf
  have hi : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.2)
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary := (snd _ _).comp hq
  have hoff : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => JP.off (jpOf q.1.1.1) q.1.2)
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary :=
    off_polyTime' (jpOf_polyTime.comp hf) hi
  have he : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.1.1.1.d q.1.2)
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary := by
    have e : (fun q : (ConvIn × ℕ) × LayerData => q.1.1.1.1.d q.1.2) =
        fun q => (QTMTInst.equivTuple q.1.1.1.1).2.2.2.1.getD q.1.2 0 := rfl
    rw [e]
    have := hT.comp ((fst encConvIn encUnary).comp hq)
    polytime
  have ho : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.1.2.1)
      (encPair (encPair encConvIn encUnary) encLayerData) encFlagOut :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hq))
  have halt : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.1.2.2.2)
      (encPair (encPair encConvIn encUnary) encLayerData) encAltDomOut :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp hq)))
  have h5 : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.1.2.2.2.2.2.2.2.1)
      (encPair (encPair encConvIn encUnary) encLayerData) GroupIso.W4Convert.encAltBlocks :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp halt))))
  have h6 : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.1.1.2.2.2.2.2.2.2.2)
      (encPair (encPair encConvIn encUnary) encLayerData) (encList QTMTInst.encFMat) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp halt))))
  have hj : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData => q.2.1)
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary := (fst _ _).comp (snd _ _)
  have hvs : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData =>
      GroupIso.W4Convert.vsOf q.1.1.2.1 q.2.1)
      (encPair (encPair encConvIn encUnary) encLayerData) (encList QTMTInst.encFVec) :=
    GroupIso.W4Convert.vsOf_polyTime' ho hj
  have hblks : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData =>
      GroupIso.W4Convert.blksOf q.1.1.2.1 q.1.1.2.2.2.2.2.2.2.1 q.2.1)
      (encPair (encPair encConvIn encUnary) encLayerData)
      (encList GroupIso.W4Convert.encBlk) :=
    GroupIso.W4Convert.blksOf_polyTime.comp ((ho.prod h5).prod hj)
  have hs0 : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData =>
      GroupIso.W4Convert.s0Of q.1.1.2.1 q.2.1)
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary :=
    GroupIso.W4Convert.s0Of_polyTime.comp (ho.prod hj)
  have hc0 : ComputableInPolyTime (fun q : (ConvIn × ℕ) × LayerData =>
      GroupIso.W4Convert.c0Of q.1.1.2.2.2.2.2.2.2.1 (GroupIso.W4Convert.s0Of q.1.1.2.1 q.2.1))
      (encPair (encPair encConvIn encUnary) encLayerData) encUnary :=
    GroupIso.W4Convert.c0Of_polyTime.comp (h5.prod hs0)
  exact GroupIso.W4Convert.altCore_polyTime.comp
    (g := fun q : (ConvIn × ℕ) × LayerData =>
      ((q.1.1.1.1.field.p, origDim q.1.1.1, JP.off (jpOf q.1.1.1) q.1.2, q.1.1.1.1.d q.1.2,
        GroupIso.W4Convert.vsOf q.1.1.2.1 q.2.1),
        GroupIso.W4Convert.blksOf q.1.1.2.1 q.1.1.2.2.2.2.2.2.2.1 q.2.1,
        GroupIso.W4Convert.c0Of q.1.1.2.2.2.2.2.2.2.1 (GroupIso.W4Convert.s0Of q.1.1.2.1 q.2.1),
        q.1.1.2.2.2.2.2.2.2.2))
    ((hp.prod (hd.prod (hoff.prod (he.prod hvs)))).prod (hblks.prod (hc0.prod h6)))

/-- **The auxiliary permutation module of an alternating factor** (case (iii) of Appendix
`rewrite:conversion`, `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, with `thm:alternating-dominant-actions` item 2,
`thm:alternating-dominant-actions`). Input: a call `f` with irreducible active factors,
the outputs `o`, `comp`, `alt` of `thm:group-1`, `thm:large-component` and
`thm:alternating-dominant-actions` on its joint matrix image, an active factor `U_i` not moved by
the selected classical product `D`, and its layer data `ld` (layer `j`), where every block of the
layer `j` is alternating with an auxiliary permutation module on at least `5` letters. Output: an
auxiliary presentation of `U_i` satisfying `PresOK` with summand stabilizer bound `p^{5d}`, whose
kernel contains the kernel of the assembled auxiliary module `⊕_s A_s` of `alt` (the matrices
`alt.2.2.2.2.2`).

The construction (`GroupIso.W4Convert.altCore`). `R = ⊕_{s} A_s` over the blocks `s` of the layer,
`A_s = F_p^{a_s} ⊗ M_s`, with the restriction of the assembled matrices (the blocks of a layer are
consecutive in the list of all blocks and are permuted among themselves, so this sum is an
invariant coordinate range); the summands are the axes `F_p e_k ⊗ M_s`; `Y = ⊕_s P_aug ⊗ M_s`,
`q(Y_s)_s = π(Σ_s ε_s(Y_s))` where `π : V_{j+1} → U_i` is the projection along `V_j`; the section
and the annihilator of `K = Y ∩ ker q` are computed by linear algebra over `F_p`.

Proof (`GroupIso.W4Convert.altOf_correct`). `q` is equivariant because `ε_s` is equivariant modulo
`V_j` (`DeletedPresentation.equiv` and `item2_assembled`), onto by `DeletedPresentation.onto`, and
its kernel lies in the span of the last letters and the constant tensors
(`DeletedPresentation.ker`), so `dim R = Σ a_s m_s ≤ 3 dim U_i` as `a_s ≥ 5`. If `h` fixes the axis
`k` of `A_s`, it stabilizes the block `s`, and on vectors `e_k ⊗ v - e_l ⊗ v` the assembled matrix
and `perm(π_h) ⊗ μ_h` differ by a vector that is constant along the letters
(`DeletedPresentation.ker`) and supported on at most four letters, hence zero as `a_s ≥ 5`; so `h`
acts on the axis by `μ_h`, and the stabilizer image has order at most `|im μ| ≤ p^{5 d_s} ≤ p^{5d}`
(`GroupIso.W4Convert.grp_rep`). -/
theorem conv_altPres : ∃ altP : (ConvIn × ℕ) × LayerData → AuxPres,
    ComputableInPolyTime altP (encPair (encPair encConvIn encUnary) encLayerData) encAuxPres ∧
      ∀ (c₀ Cstar : ℕ) (R : RootPar), R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → ∀ (o : FlagOut) (comp : LargeCompOut) (alt : AltDomOut),
          FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
          LargeCompSpec (jointInst f).H o c₀ Cstar comp →
          AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt →
          ∀ i < nmod f, kindOf f i = 0 →
            ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i) →
            ∀ ld : LayerData, LayerOK f o i ld → AltLarge o alt ld.1 →
              PresOK R.p f.1.m f.1.gens (f.1.d i) (colOf f i) (R.p ^ (5 * R.d))
                (altP (((f, o, comp, alt), i), ld)) ∧
              matKer R.p f.1.m f.1.gens (altTotal alt.2.2.2.2.1) alt.2.2.2.2.2 ≤
                presKer R.p f.1.m f.1.gens (altP (((f, o, comp, alt), i), ld)) :=
  ⟨altPAlg, altPAlg_polyTime, fun _ _ _ _ hB _ hf _ _ _ _ ho _ halt _ hi hk _ _ hld hAL =>
    GroupIso.W4Convert.altOf_correct hB hf ho halt hi hk hld hAL⟩

end GroupIso.Deg2.W3Convert
