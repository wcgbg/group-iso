import GroupIso.Deg2.R2.ConvLayerAlg
import GroupIso.MatrixGroup.Alternating

/-!
# The conversion: the auxiliary permutation module of an alternating factor (algorithm)

`transport:present-each-alternating-dominant-factor-inside-auxiliary-module` (Appendix `rewrite:conversion`, case (iii)), with
`thm:alternating-dominant-actions` item 2 (`thm:alternating-dominant-actions`). The algorithm behind
`GroupIso.Deg2.W3Convert.conv_altPres`. For a converted factor `U_i` whose layer `j` has the
alternating blocks `s_α = s₀ + α`, `α < k`, with auxiliary modules `A_α = F_p^{a_α} ⊗ F_p^{m_α}`
and maps `ε_α` (`blks`: the triples `(a_α, m_α, ε_α)`):

* `R = ⊕_α A_α` is the coordinate range `[c₀, c₀ + n)` of the assembled module `⊕_s A_s`, so the
  generator matrices are the corresponding corners (`corner`) of the assembled matrices;
* the summands are the axes `F_p e_l ⊗ M_α` (`bsB`);
* `Y = ⊕_α P_aug ⊗ M_α` is spanned by the vectors `e_{(l,k)} - e_{(a_α - 1, k)}` (`ybB`), the
  columns of the matrix `Ymat` of the projection to `Y` along the last letters;
* the column `(l, k)` of `Q` is `π ε_α(e_{(l,k)} - e_{(a_α-1,k)})` for `l < a_α - 1` and `0` for
  the last letter (`qcolB`), where `π` is the projection to `U_i` along `V_j` (`projU`);
* the section `S` has the columns `Ymat x_t`, `Q x_t = e_t` (`sB`); `K = Y ∩ ker Q` is spanned by
  `Ymat (ker Q)` (`kmatB`), and its annihilator is a kernel (`wbB`).

`altCore_polyTime`: polynomial time. Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix
  ComputableInPolyTime GroupIso.Deg2.Alg2

/-! ### The data of the alternating blocks -/

/-- A block record `(a, m, ε)`. -/
abbrev Blk : Type := ℕ × ℕ × FMat

/-- The block record of the block `s` of the output of `thm:alternating-dominant-actions`
(`(0, 0, [])` if it is not alternating). -/
def blkOf (alt5 : List (Option AltBlockOut)) (s : ℕ) : Blk :=
  (alt5.getD s none).elim (0, 0, []) fun b => (b.1, b.2.1, b.2.2.1)

/-- The index of the first block of the layer `j` in the list of all blocks. -/
def s0Of (o : FlagOut) (j : ℕ) : ℕ :=
  ((List.range j).flatMap fun j' => List.replicate (FlagOut.nblocks o j') true).length

/-- The block records of the layer `j`. -/
def blksOf (o : FlagOut) (alt5 : List (Option AltBlockOut)) (j : ℕ) : List Blk :=
  (List.range (FlagOut.nblocks o j)).map fun α => blkOf alt5 (s0Of o j + α)

/-- The dimension of the auxiliary module of an optional block. -/
def szO (b : Option AltBlockOut) : ℕ := b.elim 0 fun b => b.1 * b.2.1

/-- The offset of the block `s` in the assembled module (`altOffset`). -/
def c0Of (alt5 : List (Option AltBlockOut)) (s : ℕ) : ℕ :=
  ((alt5.take s).flatMap fun b => List.replicate (szO b) true).length

/-- The dimension `a m` of a block record. -/
def szB (b : Blk) : ℕ := b.1 * b.2.1

/-- The offset of the block `α` in `R`. -/
def offB (blks : List Blk) (α : ℕ) : ℕ :=
  ((blks.take α).flatMap fun b => List.replicate (szB b) true).length

/-- The dimension `n` of `R`. -/
def nB (blks : List Blk) : ℕ := (blks.flatMap fun b => List.replicate (szB b) true).length

/-- The summands of `R`: `a_α` axes of dimension `m_α` for each block. -/
def bsB (blks : List Blk) : List ℕ := blks.flatMap fun b => List.replicate b.1 b.2.1

/-- The corner `[c₀, c₀ + n)²` of a matrix, in normal form. -/
def corner (p c0 n : ℕ) (M : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c => [FpA.md p (FpA.elt M (c0 + r) (c0 + c))]

/-- The column `c` of a matrix with `d` rows. -/
def ecol (d c : ℕ) (E : FMat) : FVec := (List.range d).map fun r => (E.getD r []).getD c []

/-- The column `c = l m + k` of `Q` in the block `b = (a, m, ε)`:
`π ε(e_{(l,k)} - e_{(a-1,k)})` for `l < a - 1`, and `0` otherwise. -/
def qcolB (p d off e : ℕ) (vs : List FVec) (b : Blk) (c : ℕ) : FVec :=
  if c / b.2.1 + 1 < b.1 then
    projU p d off e vs (FpA.vecAddP p d (ecol d c b.2.2)
      (FpA.vecNegP p d (ecol d ((b.1 - 1) * b.2.1 + c % b.2.1) b.2.2)))
  else FpA.normVecP p e []

/-- The columns of `Q`. -/
def qcolsB (p d off e : ℕ) (vs : List FVec) (blks : List Blk) : List FVec :=
  blks.flatMap fun b => (List.range (szB b)).map (qcolB p d off e vs b)

/-- The `r × c` matrix with the listed columns, in normal form. -/
def colMatR (p r c : ℕ) (cols : List FVec) : FMat :=
  (List.range r).map fun i => (List.range c).map fun k => [FpA.md p (FpA.vel (cols.getD k []) i)]

/-- The matrix `Q`. -/
def qB (p d off e : ℕ) (vs : List FVec) (blks : List Blk) : FMat :=
  colMatR p e (nB blks) (qcolsB p d off e vs blks)

/-- `e_x - e_y` in `F_p^n`. -/
def diffV (p n x y : ℕ) : FVec := FpA.vecAddP p n (FpA.unitV n x) (FpA.vecNegP p n (FpA.unitV n y))

/-- The spanning vectors `e_{(l,k)} - e_{(a-1,k)}` of `Y` for the block `b` at the offset `o`. -/
def ybBlk (p n o : ℕ) (b : Blk) : List FVec :=
  (List.range (szB b)).map fun c => diffV p n (o + c) (o + (b.1 - 1) * b.2.1 + c % b.2.1)

/-- The spanning vectors `e_{(l,k)} - e_{(a-1,k)}` of `Y`, one for each coordinate of `R`. -/
def ybB (p : ℕ) (blks : List Blk) : List FVec :=
  (List.range blks.length).flatMap fun α =>
    ybBlk p (nB blks) (offB blks α) (blks.getD α (0, 0, []))

/-- The matrix `Ymat` with the columns `ybB`. -/
def ymB (p : ℕ) (blks : List Blk) : FMat := colMatR p (nB blks) (nB blks) (ybB p blks)

/-- A solution of `Q x = e_t`. -/
def solCol (p e n : ℕ) (Q : FMat) (t : ℕ) : FVec := (FpLA.solve p e n Q (FpA.unitV e t)).getD []

/-- The section `S`: the columns `Ymat x_t`. -/
def sB (p e n : ℕ) (Q Ym : FMat) : FMat :=
  colMatR p n e ((List.range e).map fun t => FpA.matVecP p n Ym (solCol p e n Q t))

/-- Spanning vectors of `K = Y ∩ ker Q`: the vectors `Ymat x`, `x` in a basis of `ker Q`. -/
def kmatB (p e n : ℕ) (Q Ym : FMat) : FMat := (FpLA.kernel p e n Q).map fun x => FpA.matVecP p n Ym x

/-- `n` spanning vectors of the annihilator of the span of the rows of `K`. -/
def wbB (p n : ℕ) (K : FMat) : List FVec :=
  (FpLA.kernel p K.length n K ++ List.replicate n (FpA.normVecP p n [])).take n

/-- **The auxiliary presentation** of the converted factor (case (iii)). -/
def altCore (p d off e : ℕ) (vs : List FVec) (blks : List Blk) (c0 : ℕ) (alt6 : List FMat) :
    ℕ × List ℕ × List FMat × FMat × FMat × List FVec × List FVec :=
  (nB blks, bsB blks, alt6.map (corner p c0 (nB blks)), qB p d off e vs blks,
    sB p e (nB blks) (qB p d off e vs blks) (ymB p blks), ybB p blks,
    wbB p (nB blks) (kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks)))

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The encoding of block records. -/
abbrev encBlk : Blk ↪ List Bool := encPair encUnary (encPair encUnary encFMat)

/-- The encoding of optional alternating blocks. -/
noncomputable abbrev encAltBlocks : List (Option AltBlockOut) ↪ List Bool :=
  encList (encOption (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
    (encPair (encList QTMTInst.encFMat) (encPair (encList (encList encUnary))
      (encList QTMTInst.encFMat)))))))

theorem blkOf_polyTime : ComputableInPolyTime
    (fun x : List (Option AltBlockOut) × ℕ => blkOf x.1 x.2)
    (encPair encAltBlocks encUnary) encBlk := by
  unfold blkOf
  refine optionElimWithInput (listGetDWithInput (by polytime) (snd _ _) none) (const _) ?_
  polytime

theorem s0Of_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => s0Of x.1 x.2)
    (encPair encFlagOut encUnary) encUnary := by
  have ha : ComputableInPolyTime (fun q : (FlagOut × ℕ) × ℕ =>
      List.replicate (FlagOut.nblocks q.1.1 q.2) true)
      (encPair (encPair encFlagOut encUnary) encUnary) (encList encBool) :=
    replicate (nblocks_polyTime' (by polytime) (by polytime)) (const true)
  unfold s0Of
  exact (length_list encBool).comp (flatMapWithInput (range.comp (snd _ _)) ha)

theorem blksOf_polyTime : ComputableInPolyTime
    (fun x : (FlagOut × List (Option AltBlockOut)) × ℕ => blksOf x.1.1 x.1.2 x.2)
    (encPair (encPair encFlagOut encAltBlocks) encUnary) (encList encBlk) := by
  have hs := s0Of_polyTime
  have hb := blkOf_polyTime
  unfold blksOf
  refine mapWithInput (range.comp (nblocks_polyTime' (by polytime) (by polytime))) ?_
  exact hb.comp (g := fun q : ((FlagOut × List (Option AltBlockOut)) × ℕ) × ℕ =>
    (q.1.1.2, s0Of q.1.1.1 q.1.2 + q.2))
    (by
      have h1 : ComputableInPolyTime (fun q : ((FlagOut × List (Option AltBlockOut)) × ℕ) × ℕ =>
          s0Of q.1.1.1 q.1.2) (encPair (encPair (encPair encFlagOut encAltBlocks) encUnary) encUnary)
          encUnary := hs.comp (g := fun q : ((FlagOut × List (Option AltBlockOut)) × ℕ) × ℕ =>
            (q.1.1.1, q.1.2)) (by polytime)
      polytime)

theorem szO_polyTime : ComputableInPolyTime szO
    (encOption (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      (encPair (encList QTMTInst.encFMat) (encPair (encList (encList encUnary))
        (encList QTMTInst.encFMat))))))) encUnary := by
  unfold szO
  refine optionElimWithInput id' (const 0) ?_
  polytime

theorem c0Of_polyTime : ComputableInPolyTime
    (fun x : List (Option AltBlockOut) × ℕ => c0Of x.1 x.2)
    (encPair encAltBlocks encUnary) encUnary := by
  have hs := szO_polyTime
  unfold c0Of
  refine (length_list encBool).comp (flatMapWithInput (by polytime) ?_)
  exact replicate (hs.comp (snd _ _)) (const true)

theorem szB_polyTime : ComputableInPolyTime szB encBlk encUnary := by
  unfold szB; polytime

theorem offB_polyTime : ComputableInPolyTime (fun x : List Blk × ℕ => offB x.1 x.2)
    (encPair (encList encBlk) encUnary) encUnary := by
  have hs := szB_polyTime
  unfold offB
  refine (length_list encBool).comp (flatMapWithInput (by polytime) ?_)
  exact replicate (hs.comp (snd _ _)) (const true)

theorem nB_polyTime : ComputableInPolyTime nB (encList encBlk) encUnary := by
  have hs := szB_polyTime
  unfold nB
  refine (length_list encBool).comp (flatMapWithInput id' ?_)
  exact replicate (hs.comp (snd _ _)) (const true)

theorem bsB_polyTime : ComputableInPolyTime bsB (encList encBlk) (encList encUnary) := by
  unfold bsB
  refine flatMapWithInput id' ?_
  polytime

theorem corner_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × FMat => corner x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encFMat) encFMat := by
  unfold corner; polytime

theorem ecol_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => ecol x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFVec := by
  unfold ecol
  refine mapWithInput (encA := encUnary) (range.comp (fst _ _)) ?_
  exact listGetDWithInput (encA := encFElt)
    (listGetDWithInput (encA := encFVec) (by polytime) (snd _ _) []) (by polytime) []

@[fun_prop]
theorem ecol_polyTime' {d c : γ → ℕ} {E : γ → FMat} (hd : ComputableInPolyTime d enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hE : ComputableInPolyTime E enc encFMat) :
    ComputableInPolyTime (fun a => ecol (d a) (c a) (E a)) enc encFVec :=
  ecol_polyTime.comp (g := fun a => (d a, c a, E a)) (hd.prod (hc.prod hE))

/-- The encoding of `(p, d, off, e, vs)`. -/
noncomputable abbrev encPV : ℕ × ℕ × ℕ × ℕ × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec))))

theorem qcolB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × Blk × ℕ =>
      qcolB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair encPV (encPair encBlk encUnary)) encFVec := by
  unfold qcolB; polytime

theorem qcolsB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk =>
      qcolsB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encPV (encList encBlk)) (encList encFVec) := by
  have hq := qcolB_polyTime
  have hs := szB_polyTime
  unfold qcolsB
  refine flatMapWithInput (snd _ _) ?_
  refine mapWithInput (range.comp (hs.comp (snd _ _))) ?_
  exact hq.comp (g := fun r : (((ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk) × Blk) × ℕ =>
    (r.1.1.1, r.1.2, r.2)) (by polytime)

theorem colMatR_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec => colMatR x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec)))) encFMat := by
  unfold colMatR; polytime

@[fun_prop]
theorem colMatR_polyTime' {p r c : γ → ℕ} {cols : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hcols : ComputableInPolyTime cols enc (encList encFVec)) :
    ComputableInPolyTime (fun a => colMatR (p a) (r a) (c a) (cols a)) enc encFMat :=
  colMatR_polyTime.comp (g := fun a => (p a, r a, c a, cols a)) (hp.prod (hr.prod (hc.prod hcols)))

theorem qB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk =>
      qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encPV (encList encBlk)) encFMat := by
  have hq := qcolsB_polyTime
  have hn := nB_polyTime
  unfold qB
  exact colMatR_polyTime' (by polytime) (by polytime) (hn.comp (snd _ _)) hq

theorem diffV_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ => diffV x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encFVec := by
  unfold diffV; polytime

theorem ybBlk_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × Blk => ybBlk x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encBlk) (encList encFVec) := by
  have hd := diffV_polyTime
  have hs := szB_polyTime
  unfold ybBlk
  refine mapWithInput (range.comp (hs.comp (snd _ _))) ?_
  exact hd.comp (g := fun r : ((ℕ × ℕ × ℕ) × Blk) × ℕ => (r.1.1.1, r.1.1.2.1, r.1.1.2.2 + r.2,
    r.1.1.2.2 + (r.1.2.1 - 1) * r.1.2.2.1 + r.2 % r.1.2.2.1)) (by polytime)

theorem ybB_polyTime : ComputableInPolyTime (fun x : ℕ × List Blk => ybB x.1 x.2)
    (encPair encUnary (encList encBlk)) (encList encFVec) := by
  have hy := ybBlk_polyTime
  have ho := offB_polyTime
  have hn := nB_polyTime
  unfold ybB
  refine flatMapWithInput (range.comp ((length_list _).comp (snd _ _))) ?_
  have hb : ComputableInPolyTime (fun q : (ℕ × List Blk) × ℕ => q.1.2.getD q.2 (0, 0, []))
      (encPair (encPair encUnary (encList encBlk)) encUnary) encBlk :=
    listGetDWithInput (by polytime) (snd _ _) _
  have hoff : ComputableInPolyTime (fun q : (ℕ × List Blk) × ℕ => offB q.1.2 q.2)
      (encPair (encPair encUnary (encList encBlk)) encUnary) encUnary :=
    ho.comp (g := fun q : (ℕ × List Blk) × ℕ => (q.1.2, q.2)) (by polytime)
  exact hy.comp (g := fun q : (ℕ × List Blk) × ℕ => ((q.1.1, nB q.1.2, offB q.1.2 q.2),
    q.1.2.getD q.2 (0, 0, []))) ((((fst _ _).comp (fst _ _)).prod
      ((hn.comp ((snd _ _).comp (fst _ _))).prod hoff)).prod hb)

theorem ymB_polyTime : ComputableInPolyTime (fun x : ℕ × List Blk => ymB x.1 x.2)
    (encPair encUnary (encList encBlk)) encFMat := by
  have hy := ybB_polyTime
  have hn := nB_polyTime
  unfold ymB
  exact colMatR_polyTime' (fst _ _) (hn.comp (snd _ _)) (hn.comp (snd _ _)) hy

theorem solCol_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat) × ℕ => solCol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encUnary) encFVec := by
  unfold solCol; polytime

theorem sB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × FMat × FMat => sB x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFMat encFMat)) encFMat := by
  have hs := solCol_polyTime
  unfold sB
  refine colMatR_polyTime' (by polytime) (by polytime) (by polytime) ?_
  refine mapWithInput (range.comp (by polytime)) ?_
  have h1 : ComputableInPolyTime (fun r : ((ℕ × ℕ × ℕ) × FMat × FMat) × ℕ =>
      solCol r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2.1 r.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFMat encFMat))
        encUnary) encFVec :=
    hs.comp (g := fun r : ((ℕ × ℕ × ℕ) × FMat × FMat) × ℕ =>
      ((r.1.1.1, r.1.1.2.1, r.1.1.2.2, r.1.2.1), r.2)) (by polytime)
  polytime

theorem kmatB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × FMat × FMat => kmatB x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFMat encFMat)) encFMat := by
  have hk := FpLA.kernel_polyTime
  unfold kmatB
  refine mapWithInput (encA := encFVec) (hk.comp (g := fun x : (ℕ × ℕ × ℕ) × FMat × FMat =>
    (x.1.1, x.1.2.1, x.1.2.2, x.2.1)) (by polytime)) ?_
  polytime

theorem wbB_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => wbB x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) (encList encFVec) := by
  have hk := FpLA.kernel_polyTime
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => FpLA.kernel x.1 x.2.2.length x.2.1 x.2.2)
      (encPair encUnary (encPair encUnary encFMat)) (encList encFVec) :=
    hk.comp (g := fun x : ℕ × ℕ × FMat => (x.1, x.2.2.length, x.2.1, x.2.2)) (by polytime)
  unfold wbB
  polytime

/-- The encoding of the inputs of `altCore`. -/
noncomputable abbrev encAltIn :
    (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat ↪ List Bool :=
  encPair encPV (encPair (encList encBlk) (encPair encUnary (encList encFMat)))

/-- **Polynomial time of the presentation.** -/
theorem altCore_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
      altCore x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    encAltIn (encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat)
      (encPair encFMat (encPair encFMat (encPair (encList encFVec) (encList encFVec))))))) := by
  have hn : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat => nB x.2.1) encAltIn
      encUnary := nB_polyTime.comp (by polytime)
  have hbs : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat => bsB x.2.1) encAltIn
      (encList encUnary) := bsB_polyTime.comp (by polytime)
  have hmats : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
        x.2.2.2.map (corner x.1.1 x.2.2.1 (nB x.2.1))) encAltIn (encList encFMat) := by
    refine mapWithInput (encA := encFMat) (by polytime) ?_
    exact corner_polyTime.comp (g := fun r : ((ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ ×
      List FMat) × FMat => ((r.1.1.1, r.1.2.2.1, nB r.1.2.1), r.2))
      (by have := nB_polyTime; polytime)
  have hQ : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
        qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1) encAltIn encFMat :=
    qB_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
      (x.1, x.2.1)) (by polytime)
  have hY : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat => ymB x.1.1 x.2.1)
      encAltIn encFMat :=
    ymB_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
      (x.1.1, x.2.1)) (by polytime)
  have hYb : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat => ybB x.1.1 x.2.1)
      encAltIn (encList encFVec) :=
    ybB_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
      (x.1.1, x.2.1)) (by polytime)
  have hS : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
        sB x.1.1 x.1.2.2.2.1 (nB x.2.1) (qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1)
          (ymB x.1.1 x.2.1)) encAltIn encFMat :=
    sB_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
      ((x.1.1, x.1.2.2.2.1, nB x.2.1),
        qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1, ymB x.1.1 x.2.1))
      (((ComputableInPolyTime.fst _ _).comp (fst _ _)).prod
        (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))).prod hn)
        |>.prod (hQ.prod hY))
  have hK : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
        kmatB x.1.1 x.1.2.2.2.1 (nB x.2.1)
          (qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1) (ymB x.1.1 x.2.1))
      encAltIn encFMat :=
    kmatB_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
      ((x.1.1, x.1.2.2.2.1, nB x.2.1),
        qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1, ymB x.1.1 x.2.1))
      (((ComputableInPolyTime.fst _ _).comp (fst _ _)).prod
        (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))).prod hn)
        |>.prod (hQ.prod hY))
  have hW : ComputableInPolyTime
      (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
        wbB x.1.1 (nB x.2.1) (kmatB x.1.1 x.1.2.2.2.1 (nB x.2.1)
          (qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1) (ymB x.1.1 x.2.1)))
      encAltIn (encList encFVec) :=
    wbB_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × List Blk × ℕ × List FMat =>
      (x.1.1, nB x.2.1, kmatB x.1.1 x.1.2.2.2.1 (nB x.2.1)
          (qB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1) (ymB x.1.1 x.2.1)))
      (((ComputableInPolyTime.fst _ _).comp (fst _ _)).prod (hn.prod hK))
  unfold altCore
  exact hn.prod (hbs.prod (hmats.prod (hQ.prod (hS.prod (hYb.prod hW)))))

end PolyTime

end GroupIso.W4Convert
