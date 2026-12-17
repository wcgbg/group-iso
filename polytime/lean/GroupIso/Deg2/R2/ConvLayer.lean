import GroupIso.Deg2.R2.ConvPres
import GroupIso.Deg2.R2b.StructJoint
import GroupIso.Deg2.R2.ConvLayerSpec

/-!
# The conversion: the layer of a converted factor and its blocks

`rewrite:step-evaluate` (steps R2(a)–(b) of `rewrite:common-algorithm`: the direct sum of the active
factors is the associated graded representation, and `thm:group-1(2)` gives, for each active
factor, a decomposition `U_a = ⊕_j B_{a,j}` into blocks permuted by `H`) and `transport:separate-actions-current-factors`
(Appendix `rewrite:conversion`, "Separate the actions on the current factors").

In the formalization `thm:group-1` is applied to the joint matrix image `H_J` of the call on
`⊕_a U_a ⊕ F_p^{d - v}` (`jointInst`), and returns an invariant composition flag `V_0 < ⋯ < V_ℓ`
whose layers are decomposed into blocks (`FlagOut`). The block `jBlock f i` of an irreducible
active factor `U_i` lies in a unique smallest flag space `V_{j+1}`; it meets `V_j` trivially, so
it maps isomorphically onto the layer `V_{j+1}/V_j`, and the blocks of that layer give a
decomposition of `U_i` into blocks permuted by `H`.

* `LayerData`: `(j, T, T⁻¹, bs)`, the layer index, a change of basis of `U_i = F_p^e` whose
  consecutive column blocks (of the dimensions `bs`) span the blocks of `U_i`, and its inverse.
* `LayerOK f o i ld`: the specification.
* `layAlg`, `conv_layers` (proved): the layer data are computable in polynomial time, by
  `GroupIso.W4Convert.layCore` (`Deg2/R2/ConvLayerAlg.lean`, correctness in
  `Deg2/R2/ConvLayerSpec.lean`).
* `sIdx o j α`: the index of the block `(j, α)` in the list of all blocks of the flag
  (`FlagOut.blockIdx`).
* `AltLarge o alt j`: every block of the layer `j` is alternating, with an auxiliary
  permutation module on at least `5` letters (`thm:alternating-dominant-actions`, item 2); the
  test `altLargeB`.
* `matKer`: the kernel of the representation of `H` with listed generator matrices.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix
  ComputableInPolyTime

/-! ### Layer data -/

/-- **The layer data of a converted factor**: `(j, T, T⁻¹, bs)`. -/
abbrev LayerData : Type := ℕ × FMat × FMat × List ℕ

/-- The encoding of layer data. -/
noncomputable abbrev encLayerData : LayerData ↪ List Bool :=
  encPair encUnary (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat (encList encUnary)))

/-- **The specification of the layer data** of the active factor `U_i` of the call `f`, for the
output `o` of `thm:group-1` on the joint matrix image (`rewrite:step-evaluate`): `j` is a layer of the
flag with `U_i ≤ V_{j+1}` and `U_i ∩ V_j = 0` (so `U_i ≅ V_{j+1}/V_j`), `T` is invertible with
inverse `T⁻¹`, and the `α`-th block of columns of `T` (of dimension `bs[α]`) spans, modulo `V_j`,
the `α`-th block of the layer. -/
structure LayerOK (f : CallSt) (o : FlagOut) (i : ℕ) (ld : LayerData) : Prop where
  j_lt : ld.1 < FlagOut.len o
  T_wf : WellFormedMat f.1.field.p 1 (f.1.d i) (f.1.d i) ld.2.1
  Tinv_wf : WellFormedMat f.1.field.p 1 (f.1.d i) (f.1.d i) ld.2.2.1
  TT : decMat (decFp f.1.field.p) (f.1.d i) (f.1.d i) ld.2.1 *
    decMat (decFp f.1.field.p) (f.1.d i) (f.1.d i) ld.2.2.1 = 1
  bs_len : ld.2.2.2.length = FlagOut.nblocks o ld.1
  bs_pos : ∀ b ∈ ld.2.2.2, 0 < b
  bs_sum : ld.2.2.2.sum = f.1.d i
  le_flag : jBlock f i ≤ FlagOut.flag f.1.field.p (origDim f) o (ld.1 + 1)
  disj : jBlock f i ⊓ FlagOut.flag f.1.field.p (origDim f) o ld.1 = ⊥
  blocks : ∀ α < FlagOut.nblocks o ld.1,
    FlagOut.flag f.1.field.p (origDim f) o ld.1 ⊔
        (blockSub f.1.field.p (f.1.d i) ld.2.2.2 α).map
          (GroupIso.Deg2.R2bStruct.emb f i (f.1.d i) ∘ₗ
            Matrix.toLin' (decMat (decFp f.1.field.p) (f.1.d i) (f.1.d i) ld.2.1)) =
      FlagOut.block f.1.field.p (origDim f) o ld.1 α

/-- **The layer algorithm**: `layCore` (`Deg2/R2/ConvLayerAlg.lean`) on the coordinates
`[off, off + d_i)` of the active factor `U_i` in the joint module. -/
def layAlg (q : ConvIn × ℕ) : LayerData :=
  GroupIso.W4Convert.layCore q.1.1.1.field.p (origDim q.1.1) (JP.off (jpOf q.1.1) q.2)
    (q.1.1.1.d q.2) q.1.2.1

theorem layAlg_polyTime : ComputableInPolyTime layAlg (encPair encConvIn encUnary) encLayerData := by
  have hT := tupleC_polyTime.comp (fst encCallSt (encPair encFlagOut (encPair encLargeCompOut
    encAltDomOut)))
  have hf : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.1) (encPair encConvIn encUnary)
      encCallSt := (fst _ _).comp (fst _ _)
  have hp : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.1.1.field.p)
      (encPair encConvIn encUnary) encUnary := cpOf_polyTime.comp hf
  have hd0 : ComputableInPolyTime origDim encCallSt encUnary := by unfold origDim; polytime
  have hd : ComputableInPolyTime (fun q : ConvIn × ℕ => origDim q.1.1)
      (encPair encConvIn encUnary) encUnary := hd0.comp hf
  have hoff : ComputableInPolyTime (fun q : ConvIn × ℕ => JP.off (jpOf q.1.1) q.2)
      (encPair encConvIn encUnary) encUnary :=
    off_polyTime' (jpOf_polyTime.comp hf) (snd _ _)
  have he : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.1.1.d q.2)
      (encPair encConvIn encUnary) encUnary := by
    have e : (fun q : ConvIn × ℕ => q.1.1.1.d q.2) =
        fun q => (QTMTInst.equivTuple q.1.1.1).2.2.2.1.getD q.2 0 := rfl
    rw [e]
    have := hT.comp (fst encConvIn encUnary)
    polytime
  have ho : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.2.1) (encPair encConvIn encUnary)
      encFlagOut := (fst _ _).comp ((snd _ _).comp (fst _ _))
  exact GroupIso.W4Convert.layCore_polyTime.comp
    (g := fun q : ConvIn × ℕ => (q.1.1.1.field.p, origDim q.1.1, JP.off (jpOf q.1.1) q.2,
      q.1.1.1.d q.2, q.1.2.1)) (hp.prod (hd.prod (hoff.prod (he.prod ho))))

/-- **The layer of a converted factor and its blocks** (steps R2(a)–(b) of
`rewrite:common-algorithm`, `rewrite:step-evaluate`, and Appendix `rewrite:conversion`, `transport:separate-actions-current-factors`). On a call `f` with irreducible active factors and a correct output `o` of
`thm:group-1` on its joint matrix image, the layer data of every nonzero active factor are
computable in polynomial time.

Proof. Let `V_{j+1}` be the smallest flag space containing the block `U_i = jBlock f i`
(`U_i ≠ 0` and `V_ℓ` is everything; `GroupIso.W4Convert.layJ_spec`). Then `U_i ∩ V_j` is an
`H_J`-invariant proper subspace of the irreducible `U_i` (`emb_irreducible`), hence zero, and
`V_j ⊕ U_i = V_{j+1}` by the irreducibility of the layer (`layer_disj_sup`). The projections to
`U_i` along `V_j` of the lifts of the blocks of the layer span subspaces `S_α` with
`V_j + S_α = B_α` (`block_eq_Sb`), which are independent and span `U_i` by the decomposition of the
layer (`Sb_indep_top`). Bases of the `S_α`, block after block, are the columns of `T`
(`layCore_spec`). Every step is linear algebra over `F_p` on matrices of size at most `d`
(`Algo/FpLinAlg/`; `layCore_polyTime`). -/
theorem conv_layers : ∃ lay : ConvIn × ℕ → LayerData,
    ComputableInPolyTime lay (encPair encConvIn encUnary) encLayerData ∧
      ∀ R : RootPar, R.Bounds → ∀ f, Pre f R → IrredActive f R →
        ∀ (o : FlagOut) (comp : LargeCompOut) (alt : AltDomOut),
          FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
          ∀ i < nmod f, kindOf f i = 0 → 0 < f.1.d i →
            LayerOK f o i (lay ((f, o, comp, alt), i)) := by
  refine ⟨layAlg, layAlg_polyTime, fun R hB f hf hirr o comp alt ho i hi hk he => ?_⟩
  have hvd : vOf f ≤ origDim f := by
    have h1 := hf.dimBudget
    have hd : origDim f = R.d := hf.d_eq
    have h2 : R.kap * vOf f ≤ R.kap * R.d := le_trans (Nat.le_add_left _ _) h1
    rw [hd]
    exact Nat.le_of_mul_le_mul_left h2 (by have := hB.one_le_kap; omega)
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρf, hρf⟩ := hf.valid.rep
  have hoe := GroupIso.Deg2.R2bStruct.off_add_le hvd hi hk
  have hU : jBlock f i = LinearMap.range (GroupIso.Deg2.R2bStruct.emb f i (f.1.d i)) :=
    (GroupIso.Deg2.R2bStruct.range_emb hvd hi hk).symm
  have hspec := GroupIso.W4Convert.layCore_spec (p := f.1.field.p) (H := (jointInst f).H) hoe he ho.isFlag ho.decomp
    (GroupIso.Deg2.R2bStruct.emb_invariant hvd hi hk)
    (fun W hW hWinv => GroupIso.Deg2.R2bStruct.emb_irreducible hvd hρf hf.valid.perms
      hf.valid.reps_len hi hk (hirr ρf hρf i hi hk) W hW hWinv)
  obtain ⟨hj, hT, hTi, hTT, hbl, hbp, hbs, hle, hdisj, hblk⟩ := hspec
  exact ⟨hj, hT, hTi, hTT, hbl, hbp, hbs, hU ▸ hle, hU ▸ hdisj, hblk⟩

/-! ### The global index of a block -/

/-- The index of the block `(j, α)` in the list `FlagOut.blockIdx` of all blocks. -/
def sIdx (o : FlagOut) (j α : ℕ) : ℕ := ((List.range j).map (FlagOut.nblocks o)).sum + α

/-! ### Alternating layers -/

/-- **The layer `j` is alternating with large degrees**: every block of the layer is an
alternating block of `thm:alternating-dominant-actions` (item 2), with an auxiliary permutation
module on at least `5` letters. -/
def AltLarge (o : FlagOut) (alt : AltDomOut) (j : ℕ) : Prop :=
  ∀ α < FlagOut.nblocks o j, ∃ b, alt.2.2.2.2.1.getD (sIdx o j α) none = some b ∧ 5 ≤ b.1

/-- The degree of the auxiliary permutation module of the block `s` (`0` if it is not
alternating). -/
def altDeg (alt : AltDomOut) (s : ℕ) : ℕ := ((alt.2.2.2.2.1.getD s none).map fun b => b.1).getD 0

/-- The test for `AltLarge`. -/
def altLargeB (o : FlagOut) (alt : AltDomOut) (j : ℕ) : Bool :=
  (List.range (FlagOut.nblocks o j)).all fun α => decide (5 ≤ altDeg alt (sIdx o j α))

theorem altDeg_ge_iff {alt : AltDomOut} {s : ℕ} :
    5 ≤ altDeg alt s ↔ ∃ b, alt.2.2.2.2.1.getD s none = some b ∧ 5 ≤ b.1 := by
  unfold altDeg
  cases alt.2.2.2.2.1.getD s none with
  | none => simp
  | some b => simp

theorem altLargeB_iff {o : FlagOut} {alt : AltDomOut} {j : ℕ} :
    altLargeB o alt j = true ↔ AltLarge o alt j := by
  unfold altLargeB AltLarge
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, altDeg_ge_iff]

/-! ### Kernels of listed representations -/

/-- The kernel of the representation of `H = ⟨gens⟩` on `F_p^n` with the listed generator
matrices (`⊤` if there is none). -/
def matKer (p m : ℕ) (gens : List (List ℕ)) (n : ℕ) (mats : List FMat) :
    Subgroup (genGroup m gens) :=
  ⨅ (ρ : genGroup m gens →* Matrix (Fin n) (Fin n) (ZMod p))
    (_ : HomOnGens gens (mats.map (decMat (decFp p) n n)) ρ), ρ.ker

theorem presKer_eq_matKer (p m : ℕ) (gens : List (List ℕ)) (pr : AuxPres) :
    presKer p m gens pr = matKer p m gens pr.n pr.mats := rfl

end GroupIso.Deg2.W3Convert
