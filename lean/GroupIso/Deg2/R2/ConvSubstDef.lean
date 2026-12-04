import GroupIso.Deg2.R2.ConvTensorPT
import GroupIso.Deg2.R2.ConvDrop
import GroupIso.Deg2.Alg3.StabLabels

/-!
# The substitution of the auxiliary presentations: the algorithm

`rewrite:conversion` (Appendix `rewrite:conversion`), with `transport:section` (`transport:substituting-an-auxiliary-presentation`). For a call `f` and presentations `pres` (`pres[i] = some pr` for the converted
modules `i`), with `r` positions:

* the new modules (`dimsN`, `repsN`): a converted module `i` gets the dimension `n` and the
  generator matrices of its auxiliary module `R`;
* the factor maps, as lists indexed by modules: `etaN`/`etaD` (the maps `η` of a factor and of a
  dual factor: `Q` and `Sᵀ` for a converted module, the identity otherwise), `sigN`/`sigD` (the
  sections `σ`: `S` and `Qᵀ`) and `iotN`/`iotD` (the matrices whose columns span `Y` and `K^⊥`);
* their tensor products on the tensor module (`etaM`, `sigM`, `iotM`, by `tensorMatR`), with the
  new dimension `newD` (summand dimensions capped at `3^r · D`, which bounds them on valid
  inputs, as `n ≤ 3 dim B` and summands have at most `r` factors);
* the pulled back data (`instN`): `N`, `P` become bases of `σ(N) + (1 - σ η)(Ẑ₀)` and
  `σ(P) + (1 - σ η)(Ẑ₀)`, with `Ẑ₀` spanned by the columns of `iotM`; `c`, `x`, `y` are mapped by
  `σ`;
* the bookkeeping: converted modules get kind `1`, their summands and a fresh parent (their own
  index; the auxiliary modules of `f` get the first auxiliary index with the same parent), the
  positions and `d` are copied, and `b` is recomputed (`bnumL`);
* `substCall r f pres`, and `substCall_polyTime`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2.FpA Turing.MultiTapeTM ComputableInPolyTime

/-! ### Hypotheses and specification -/

open Classical in
/-- The total dimension `c` of the converted modules. -/
noncomputable def convDim (f : CallSt) (pres : List (Option AuxPres)) : ℕ :=
  ∑ i ∈ (Finset.range (nmod f)).filter (fun i => (pres.getD i none).isSome), f.1.d i

/-- **The hypotheses of the substitution**: `f` satisfies the invariants, the root parameters
satisfy their bounds, `r ≥ 2`, `κ ≥ 3`, every module with a presentation is an active factor
occurring in some tensor summand, its presentation satisfies `PresOK` with the stabilizer bound
`p^{c d}` of the call, and the new auxiliary modules satisfy `transport:hereditary` (`JointOK`)
for `T_cl = p^{C_* d}`. -/
structure SubstHyp (R : RootPar) (f : CallSt) (pres : List (Option AuxPres)) : Prop where
  pre : Pre f R
  bounds : R.Bounds
  two_le_r : 2 ≤ R.r
  kap : 3 ≤ R.kap
  conv : ∀ i pr, pres.getD i none = some pr → i < nmod f ∧ kindOf f i = 0 ∧ usedB f i = true ∧
    PresOK R.p f.1.m f.1.gens (f.1.d i) (colOf f i) (R.p ^ (R.cstab * R.d)) pr
  joint : JointOK R.p f.1.m f.1.gens pres (R.p ^ (R.Cstar * R.d))

/-- **The specification of the substitution** (`rewrite:conversion`): `f'` satisfies the
invariants, has the group, transporter and `m` of `f` and the same number of modules; a module
without presentation is unchanged (kind, dimension, generator matrices), a module with a
presentation becomes auxiliary, `v' + c = v` and `b' ≤ b + 3 r c` for the converted dimension
`c`. -/
structure SubstOK (R : RootPar) (f : CallSt) (pres : List (Option AuxPres)) (f' : CallSt) :
    Prop where
  pre : Pre f' R
  gens_eq : f'.1.gens = f.1.gens
  deg_eq : f'.1.m = f.1.m
  tr_eq : tr f' R.m = tr f R.m
  m_eq : mOf f' = mOf f
  nmod_eq : nmod f' = nmod f
  kept : ∀ i < nmod f, pres.getD i none = none →
    kindOf f' i = kindOf f i ∧ f'.1.d i = f.1.d i ∧
      ∀ j < f.1.gens.length, (f'.1.reps.getD j []).getD i [] = (f.1.reps.getD j []).getD i []
  conv : ∀ i < nmod f, (pres.getD i none).isSome → kindOf f' i = 1
  v_eq : vOf f' + convDim f pres = vOf f
  b_le : bnum f' ≤ bnum f + 3 * R.r * convDim f pres

/-! ### List arithmetic -/

/-- The product of an `R × C` matrix and a vector of length `C`, over `F_p`. -/
def matVecR (p R C : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range R).map fun i => [dotP p C (A.getD i []) v]

/-- The transpose of a matrix with `rows` rows and `cols` columns. -/
def transL (rows cols : ℕ) (A : FMat) : FMat :=
  (List.range cols).map fun j => (List.range rows).map fun i => ent A i j

/-! ### The substituted call -/

section Defs

variable (f : CallSt) (pres : List (Option AuxPres))

/-- The new dimension of the module `i`. -/
def ndim (i : ℕ) : ℕ := (pres.getD i none).elim (f.1.dims.getD i 0) fun pr => pr.1

/-- The new dimensions. -/
def dimsN : List ℕ := (List.range f.1.dims.length).map (ndim f pres)

/-- The new generator matrices. -/
def repsN : List (List FMat) :=
  (List.range f.1.reps.length).map fun j => (List.range f.1.dims.length).map fun i =>
    (pres.getD i none).elim ((f.1.reps.getD j []).getD i []) fun pr => pr.2.2.1.getD j []

/-- The maps `η` of the factors: `Q` for a converted module, the identity otherwise. -/
def etaN : List FMat := (List.range f.1.dims.length).map fun i =>
  (pres.getD i none).elim (idMatP f.1.field.p (f.1.dims.getD i 0)) fun pr => pr.2.2.2.1

/-- The maps `η` of the dual factors: `Sᵀ` for a converted module. -/
def etaD : List FMat := (List.range f.1.dims.length).map fun i =>
  (pres.getD i none).elim (idMatP f.1.field.p (f.1.dims.getD i 0)) fun pr =>
    transL pr.1 (f.1.dims.getD i 0) pr.2.2.2.2.1

/-- The sections `σ` of the factors: `S` for a converted module. -/
def sigN : List FMat := (List.range f.1.dims.length).map fun i =>
  (pres.getD i none).elim (idMatP f.1.field.p (f.1.dims.getD i 0)) fun pr => pr.2.2.2.2.1

/-- The sections `σ` of the dual factors: `Qᵀ` for a converted module. -/
def sigD : List FMat := (List.range f.1.dims.length).map fun i =>
  (pres.getD i none).elim (idMatP f.1.field.p (f.1.dims.getD i 0)) fun pr =>
    transL (f.1.dims.getD i 0) pr.1 pr.2.2.2.1

/-- The matrices whose columns span `Y`, for the factors. -/
def iotN : List FMat := (List.range f.1.dims.length).map fun i =>
  (pres.getD i none).elim (idMatP f.1.field.p (f.1.dims.getD i 0)) fun pr =>
    transL pr.1 pr.1 pr.2.2.2.2.2.1

/-- The matrices whose columns span `K^⊥`, for the dual factors. -/
def iotD : List FMat := (List.range f.1.dims.length).map fun i =>
  (pres.getD i none).elim (idMatP f.1.field.p (f.1.dims.getD i 0)) fun pr =>
    transL pr.1 pr.1 pr.2.2.2.2.2.2

/-- The dimension `D` of the tensor module of `f` (on valid calls). -/
def oldD : ℕ := f.1.x.length

/-- The cap of the new summand dimensions. -/
def capN (r : ℕ) : ℕ := 3 ^ r * oldD f

/-- The dimension of the new tensor module. -/
def newD (r : ℕ) : ℕ :=
  (shapeT f.1.shape).foldl (fun acc c => acc + capDim (capN f r) (dimsN f pres) c) 0

/-- The matrix of `η`. -/
def etaM (r : ℕ) : FMat :=
  tensorMatR f.1.field.p (oldD f) (newD f pres r) f.1.dims (dimsN f pres) (etaN f pres)
    (etaD f pres) (shapeT f.1.shape)

/-- The matrix of `σ`. -/
def sigM (r : ℕ) : FMat :=
  tensorMatR f.1.field.p (newD f pres r) (oldD f) (dimsN f pres) f.1.dims (sigN f pres)
    (sigD f pres) (shapeT f.1.shape)

/-- The matrix whose columns span `Ẑ₀`. -/
def iotM (r : ℕ) : FMat :=
  tensorMatR f.1.field.p (newD f pres r) (newD f pres r) (dimsN f pres) (dimsN f pres)
    (iotN f pres) (iotD f pres) (shapeT f.1.shape)

/-- A vector of the tensor module of `f`, mapped by `σ`. -/
def sigV (r : ℕ) (v : FVec) : FVec :=
  matVecR f.1.field.p (newD f pres r) (oldD f) (sigM f pres r) v

/-- The vector `(1 - σ η) ι e_k`. -/
def kerV (r k : ℕ) : FVec :=
  vecAddP f.1.field.p (newD f pres r) (colL (newD f pres r) k (iotM f pres r))
    (vecNegP f.1.field.p (newD f pres r) (sigV f pres r
      (matVecR f.1.field.p (oldD f) (newD f pres r) (etaM f pres r)
        (colL (newD f pres r) k (iotM f pres r)))))

/-- The spanning vectors `(1 - σ η) ι e_k` of `(1 - σ η)(Ẑ₀)`. -/
def kerVs (r : ℕ) : List FVec := (List.range (newD f pres r)).map (kerV f pres r)

/-- The basis of `η⁻¹(N) = σ(N) + (1 - σ η)(Ẑ₀)`. -/
def NN (r : ℕ) : List FVec :=
  FpLA.spanBasis f.1.field.p (newD f pres r) (f.1.N.map (sigV f pres r) ++ kerVs f pres r)

/-- The basis of `η⁻¹(P) = σ(P) + (1 - σ η)(Ẑ₀)`. -/
def PN (r : ℕ) : List FVec :=
  FpLA.spanBasis f.1.field.p (newD f pres r) (f.1.P.map (sigV f pres r) ++ kerVs f pres r)

/-- **The instance of the substituted call.** -/
def instN (r : ℕ) : QTMTInst :=
  updI f.1 (dimsN f pres) (repsN f pres) (PN f pres r) (NN f pres r)
    (f.1.c.map (sigV f pres r)) (sigV f pres r f.1.x) (sigV f pres r f.1.y)

/-- The first auxiliary module of `f` with the parent `ν`. -/
def firstAux (ν : ℕ) : ℕ :=
  ((List.range f.1.dims.length).filter fun k => f.2.1.getD k 0 == 1 && f.2.2.2.1.getD k 0 == ν).getD 0 0

/-- The new kinds. -/
def kindsN : List ℕ := (List.range f.1.dims.length).map fun i =>
  if (pres.getD i none).isSome then 1 else f.2.1.getD i 0

/-- The new summand dimensions. -/
def blocksN : List (List ℕ) := (List.range f.1.dims.length).map fun i =>
  (pres.getD i none).elim (f.2.2.1.getD i []) fun pr => pr.2.1

/-- The new parents. -/
def parentsN : List ℕ := (List.range f.1.dims.length).map fun i =>
  if (pres.getD i none).isSome then i else
    if f.2.1.getD i 0 == 1 then firstAux f (f.2.2.2.1.getD i 0) else i

/-- `b` of a call, computed: the number of labels in the positions `j < r`. -/
def bnumL (r : ℕ) (g : CallSt) : ℕ := (GroupIso.Deg2.Alg3.Stab.lblsOf r g).flatten.length

theorem bnumL_eq (r : ℕ) (g : CallSt) : bnumL r g = bDef g r := by
  rw [bnumL, List.length_flatten, GroupIso.Deg2.Alg3.Stab.lblsOf_eq, GroupIso.Deg2.Alg2.bDef_eq_sum,
    List.map_map]
  rw [show (List.length ∘ GroupIso.Deg2.Alg3.Stab.lbl g) = GroupIso.Deg2.Alg2.bAt g from
    funext fun j => GroupIso.Deg2.Alg3.Stab.length_lbl g j]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]

/-- The bookkeeping of the substituted call, with `b` still to be computed. -/
def book0 : Book :=
  (kindsN f pres, blocksN f pres, parentsN f pres, f.2.2.2.2.1, 0, f.2.2.2.2.2.2)

/-- **The substituted call.** -/
def substCall (r : ℕ) : CallSt :=
  (instN f pres r, (kindsN f pres, blocksN f pres, parentsN f pres, f.2.2.2.2.1,
    bnumL r (instN f pres r, book0 f pres), f.2.2.2.2.2.2))

end Defs

/-! ### Polynomial time -/

section PolyTime

/-- The encoding of the input of the substitution. -/
noncomputable abbrev encSIn : CallSt × List (Option AuxPres) ↪ List Bool :=
  encPair encCallSt (encList (encOption encAuxPres))

theorem matVecR_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => matVecR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFVec)))) encFVec := by
  unfold matVecR; polytime

@[fun_prop]
theorem matVecR_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p R C : γ → ℕ} {A : γ → FMat}
    {v : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) (hC : ComputableInPolyTime C enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => matVecR (p a) (R a) (C a) (A a) (v a)) enc encFVec :=
  matVecR_polyTime.comp (g := fun a => (p a, R a, C a, A a, v a))
    (hp.prod (hR.prod (hC.prod (hA.prod hv))))

theorem transL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat => transL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold transL; polytime

@[fun_prop]
theorem transL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {r c : γ → ℕ} {A : γ → FMat}
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => transL (r a) (c a) (A a)) enc encFMat :=
  transL_polyTime.comp (g := fun a => (r a, c a, A a)) (hr.prod (hc.prod hA))

theorem getPres_polyTime :
    ComputableInPolyTime (fun x : List (Option AuxPres) × ℕ => x.1.getD x.2 none)
      (encPair (encList (encOption encAuxPres)) encUnary) (encOption encAuxPres) :=
  listGetDWithInput (fst _ _) (snd _ _) none

@[fun_prop]
theorem getPres_polyTime' {γ : Type} {enc : γ ↪ List Bool} {l : γ → List (Option AuxPres)}
    {i : γ → ℕ} (hl : ComputableInPolyTime l enc (encList (encOption encAuxPres)))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => (l a).getD (i a) none) enc (encOption encAuxPres) :=
  getPres_polyTime.comp (g := fun a => (l a, i a)) (hl.prod hi)

theorem isSomePres_polyTime :
    ComputableInPolyTime (fun x : List (Option AuxPres) × ℕ => (x.1.getD x.2 none).isSome)
      (encPair (encList (encOption encAuxPres)) encUnary) encBool :=
  optionIsSome getPres_polyTime

@[fun_prop]
theorem isSomePres_polyTime' {γ : Type} {enc : γ ↪ List Bool} {l : γ → List (Option AuxPres)}
    {i : γ → ℕ} (hl : ComputableInPolyTime l enc (encList (encOption encAuxPres)))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => ((l a).getD (i a) none).isSome) enc encBool :=
  isSomePres_polyTime.comp (g := fun a => (l a, i a)) (hl.prod hi)

theorem nmod_polyTime : ComputableInPolyTime nmod encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.1.length)
    encCallSt encUnary by polytime)

theorem dimsF_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.dims) encCallSt
    (encList encUnary) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.1)
    encCallSt _ by polytime)

theorem repsF_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.reps) encCallSt
    (encList (encList encFMat)) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.1)
    encCallSt _ by polytime)

theorem shapeF_polyTime : ComputableInPolyTime (fun f : CallSt => shapeT f.1.shape) encCallSt
    encShapeT := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.1)
    encCallSt _ by polytime)

theorem PF_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.P) encCallSt
    (encList encFVec) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.1)
    encCallSt _ by polytime)

theorem NF_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.N) encCallSt
    (encList encFVec) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.1)
    encCallSt _ by polytime)

theorem cF_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.c) encCallSt
    (encList encFVec) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.1) encCallSt _ by polytime)

theorem xF_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.x) encCallSt encFVec := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.1) encCallSt _ by polytime)

theorem yF_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt encFVec := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.2.1) encCallSt _ by polytime)

end PolyTime

end GroupIso.Deg2.W3Convert
