import GroupIso.Deg2.R2b.StructJoint
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# The conversion: computing the layer of a converted factor

`rewrite:step-evaluate` (steps R2(a)–(b) of `rewrite:common-algorithm`) and `transport:separate-actions-current-factors` (Appendix
`rewrite:conversion`, "Separate the actions on the current factors"). The algorithm behind
`GroupIso.Deg2.W3Convert.conv_layers`: for the block `U = F_p^e`, embedded in `F_p^d` at the
coordinates `[off, off + e)`, and a flag `V_0 < ⋯ < V_ℓ` with blocks (`FlagOut`),

* `layJ`: the layer index `j`, the number of `k < ℓ` with `U ≰ V_{k+1}` (the flag is increasing,
  so this is the least `k` with `U ≤ V_{k+1}`), tested by span membership (`inFlagB`);
* `projU`: the projection `V_j ⊕ U → U` along `V_j` of a vector, by solving a linear system
  (`sysMat`: the spanning vectors of `V_j` and the unit vectors of `U` as columns);
* `blockBasis`: a basis of the projection of the lifts of a block of the layer;
* `colMat`: the matrix whose columns are these bases, block after block;
* `layCore`: the layer data `(j, T, T⁻¹, bs)`.

`layCore_polyTime`: polynomial time. Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix
  ComputableInPolyTime GroupIso.Deg2.Alg2

/-! ### The algorithm -/

/-- Whether the unit vectors `e_{off + t}`, `t < e`, lie in the span of `vs` in `F_p^d`. -/
def inFlagB (p d off e : ℕ) (vs : List FVec) : Bool :=
  (List.range e).all fun t => FpLA.memSpan p d vs (FpA.unitV d (off + t))

/-- The layer index: the number of `k < ℓ` such that `U` is not contained in `V_{k+1}`. -/
def layJ (p d off e : ℕ) (o : FlagOut) : ℕ :=
  ((List.range o.1.length).filter fun k => !inFlagB p d off e (o.1.getD k [])).length

/-- The spanning vectors of `V_j` (none for `j = 0`). -/
def vsOf (o : FlagOut) (j : ℕ) : List FVec := if 0 < j then o.1.getD (j - 1) [] else []

/-- The row `r` of the system matrix `[vs | e_off, …, e_{off+e-1}]`. -/
def sysRow (off e : ℕ) (vs : List FVec) (r : ℕ) : FVec :=
  vs.map (fun v => v.getD r []) ++ (List.range e).map fun t => [if r == off + t then 1 else 0]

/-- The `d × (|vs| + e)` system matrix whose columns are the vectors `vs` and the unit vectors
`e_{off + t}`, `t < e`. -/
def sysMat (d off e : ℕ) (vs : List FVec) : FMat := (List.range d).map (sysRow off e vs)

/-- The projection of `w ∈ span(vs) ⊕ U` to `U`, in the coordinates of `U = F_p^e`. -/
def projU (p d off e : ℕ) (vs : List FVec) (w : FVec) : FVec :=
  ((FpLA.solve p d (vs.length + e) (sysMat d off e vs) w).getD []).drop vs.length

/-- A basis of the projection to `U` of the lifts of the block `α` of the layer `j`. -/
def blockBasis (p d off e : ℕ) (o : FlagOut) (j α : ℕ) : List FVec :=
  FpLA.spanBasis p e (((o.2.getD j []).getD α []).map (projU p d off e (vsOf o j)))

/-- The bases of all blocks of the layer `j`, block after block. -/
def colsOf (p d off e : ℕ) (o : FlagOut) (j : ℕ) : List FVec :=
  (List.range (FlagOut.nblocks o j)).flatMap (blockBasis p d off e o j)

/-- The `e × e` matrix with the listed columns, in normal form. -/
def colMat (p e : ℕ) (cols : List FVec) : FMat :=
  (List.range e).map fun r => (List.range e).map fun c => [FpA.md p (FpA.vel (cols.getD c []) r)]

/-- The dimensions of the blocks of `U`. -/
def bsOf (p d off e : ℕ) (o : FlagOut) (j : ℕ) : List ℕ :=
  (List.range (FlagOut.nblocks o j)).map fun α => (blockBasis p d off e o j α).length

/-- **The layer data** `(j, T, T⁻¹, bs)` of the block `U` at the coordinates `[off, off + e)`. -/
def layCore (p d off e : ℕ) (o : FlagOut) : ℕ × FMat × FMat × List ℕ :=
  (layJ p d off e o, colMat p e (colsOf p d off e o (layJ p d off e o)),
    FpA.matInvP p e (colMat p e (colsOf p d off e o (layJ p d off e o))),
    bsOf p d off e o (layJ p d off e o))

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem memSpan_polyTime' {p n : γ → ℕ} {vs : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun a => FpLA.memSpan (p a) (n a) (vs a) (w a)) enc encBool :=
  FpLA.memSpan_polyTime.comp (g := fun a => (p a, n a, vs a, w a)) (hp.prod (hn.prod (hvs.prod hw)))

@[fun_prop]
theorem spanBasis_polyTime' {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun a => FpLA.spanBasis (p a) (n a) (vs a)) enc (encList encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun a => (p a, n a, vs a)) (hp.prod (hn.prod hvs))

theorem inFlagB_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × List FVec => inFlagB x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec)))))
    encBool := by
  unfold inFlagB; polytime

@[fun_prop]
theorem inFlagB_polyTime' {p d off e : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary) (he : ComputableInPolyTime e enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun a => inFlagB (p a) (d a) (off a) (e a) (vs a)) enc encBool :=
  inFlagB_polyTime.comp (g := fun a => (p a, d a, off a, e a, vs a))
    (hp.prod (hd.prod (hoff.prod (he.prod hvs))))

/-- The encoding of the inputs `(p, d, off, e, o)`. -/
noncomputable abbrev encLayIn : ℕ × ℕ × ℕ × ℕ × FlagOut ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encFlagOut)))

theorem layJ_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × FlagOut => layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encLayIn encUnary := by
  unfold layJ; polytime

theorem vsOf_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => vsOf x.1 x.2)
    (encPair encFlagOut encUnary) (encList encFVec) := by
  unfold vsOf; polytime

@[fun_prop]
theorem vsOf_polyTime' {o : γ → FlagOut} {j : γ → ℕ}
    (ho : ComputableInPolyTime o enc encFlagOut) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => vsOf (o a) (j a)) enc (encList encFVec) :=
  vsOf_polyTime.comp (g := fun a => (o a, j a)) (ho.prod hj)

theorem sysRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × ℕ => sysRow x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) encUnary))) encFVec := by
  unfold sysRow; polytime

theorem sysMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec => sysMat x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec)))) encFMat := by
  have h := sysRow_polyTime
  unfold sysMat
  exact mapWithInput (f := fun (x : ℕ × ℕ × ℕ × List FVec) r => sysRow x.2.1 x.2.2.1 x.2.2.2 r)
    (by polytime) (h.comp (g := fun q : (ℕ × ℕ × ℕ × List FVec) × ℕ =>
      (q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)) (by polytime))

@[fun_prop]
theorem sysMat_polyTime' {d off e : γ → ℕ} {vs : γ → List FVec}
    (hd : ComputableInPolyTime d enc encUnary) (hoff : ComputableInPolyTime off enc encUnary)
    (he : ComputableInPolyTime e enc encUnary) (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun a => sysMat (d a) (off a) (e a) (vs a)) enc encFMat :=
  sysMat_polyTime.comp (g := fun a => (d a, off a, e a, vs a)) (hd.prod (hoff.prod (he.prod hvs)))

theorem projU_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × List FVec) × FVec =>
      projU x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encList encFVec))))) encFVec) encFVec := by
  unfold projU; polytime

@[fun_prop]
theorem projU_polyTime' {p d off e : γ → ℕ} {vs : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary) (he : ComputableInPolyTime e enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun a => projU (p a) (d a) (off a) (e a) (vs a) (w a)) enc encFVec :=
  projU_polyTime.comp (g := fun a => ((p a, d a, off a, e a, vs a), w a))
    ((hp.prod (hd.prod (hoff.prod (he.prod hvs)))).prod hw)

theorem blockBasis_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × FlagOut) × ℕ × ℕ =>
      blockBasis x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair encLayIn (encPair encUnary encUnary)) (encList encFVec) := by
  unfold blockBasis
  refine spanBasis_polyTime' (by polytime) (by polytime) ?_
  have hl : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × FlagOut) × ℕ × ℕ =>
      (x.1.2.2.2.2.2.getD x.2.1 []).getD x.2.2 []) (encPair encLayIn (encPair encUnary encUnary))
      (encList encFVec) :=
    listGetDWithInput (encA := encList encFVec) (listGetDWithInput (by polytime) (by polytime) [])
      (by polytime) []
  exact mapWithInput (encA := encFVec) (f := fun (x : (ℕ × ℕ × ℕ × ℕ × FlagOut) × ℕ × ℕ) w =>
      projU x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 (vsOf x.1.2.2.2.2 x.2.1) w)
    hl (by polytime)

@[fun_prop]
theorem blockBasis_polyTime' {p d off e : γ → ℕ} {o : γ → FlagOut} {j α : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary) (he : ComputableInPolyTime e enc encUnary)
    (ho : ComputableInPolyTime o enc encFlagOut) (hj : ComputableInPolyTime j enc encUnary)
    (hα : ComputableInPolyTime α enc encUnary) :
    ComputableInPolyTime (fun a => blockBasis (p a) (d a) (off a) (e a) (o a) (j a) (α a)) enc
      (encList encFVec) :=
  blockBasis_polyTime.comp (g := fun a => ((p a, d a, off a, e a, o a), j a, α a))
    ((hp.prod (hd.prod (hoff.prod (he.prod ho)))).prod (hj.prod hα))

@[fun_prop]
theorem nblocks_polyTime' {o : γ → FlagOut} {j : γ → ℕ}
    (ho : ComputableInPolyTime o enc encFlagOut) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => FlagOut.nblocks (o a) (j a)) enc encUnary := by
  unfold FlagOut.nblocks
  exact (length_list _).comp (listGetDWithInput ((snd _ _).comp ho) hj [])

theorem colsOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × FlagOut) × ℕ =>
      colsOf x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encLayIn encUnary) (encList encFVec) := by
  unfold colsOf
  refine flatMapWithInput (range.comp (nblocks_polyTime' (by polytime) (by polytime))) ?_
  polytime

theorem bsOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × FlagOut) × ℕ =>
      bsOf x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encLayIn encUnary) (encList encUnary) := by
  unfold bsOf
  exact mapWithInput (range.comp (nblocks_polyTime' (by polytime) (by polytime))) (by polytime)

theorem colMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => colMat x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) encFMat := by
  unfold colMat; polytime

/-- **Polynomial time of the layer data.** -/
theorem layCore_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × FlagOut => layCore x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encLayIn (encPair encUnary (encPair encFMat (encPair encFMat (encList encUnary)))) := by
  have hj : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × FlagOut => layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      encLayIn encUnary := layJ_polyTime
  have hc : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × FlagOut =>
      colsOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      encLayIn (encList encFVec) :=
    colsOf_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × ℕ × FlagOut =>
      (x, layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) (id'.prod hj)
  have hT : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × FlagOut =>
      colMat x.1 x.2.2.2.1
        (colsOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)))
      encLayIn encFMat :=
    colMat_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × ℕ × FlagOut => (x.1, x.2.2.2.1,
      colsOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)))
      (by polytime)
  have hbs : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × FlagOut =>
      bsOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      encLayIn (encList encUnary) :=
    bsOf_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × ℕ × FlagOut =>
      (x, layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) (id'.prod hj)
  have hTi : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × FlagOut =>
      FpA.matInvP x.1 x.2.2.2.1 (colMat x.1 x.2.2.2.1
        (colsOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (layJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))))
      encLayIn encFMat :=
    FpA.matInvP_polyTime' (by polytime) (by polytime) hT
  unfold layCore
  exact hj.prod (hT.prod (hTi.prod hbs))

end PolyTime

end GroupIso.W4Convert
