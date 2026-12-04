import GroupIso.Deg2.Enc.SymDefs
import GroupIso.MTC.Alg.Deg1Defs

/-!
# Restriction of scalars of a degree-one instance: the list-level construction

Supporting construction for `thm:deg1` (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`) over `F_q`, `q = p^f`, in the original
group encoding with an additive kernel (`prelim:group-encoding`; `QTMTSymInst`,
`Deg2/Enc/SymDefs.lean`).

* `QTMTSymInst.ValidFq`, `QTMTSymInst.SpecFq`: validity and specification over `F_q`
  (`def:QTMT-deg1`, in the original encoding), as `QTMTEncInst.ValidFq` does
  for `a = 0`.
* `resB`: the degree-one tensor data over `F_q` rewritten over `F_p` (`GroupIso/F3Enc/ResMath.lean`
  explains the coordinates): the field `F_p`, the dimensions `f d_i`, the matrices `FqLA.expandMat`
  of the representations, the summands `rc` of each summand, and the vectors mapped entrywise by
  `phiL` (`resVec`); the spanning vectors of `P` and `N` are taken together with their multiples
  by `θ^k`, `k < f`, so that they span the `F_q`-spans over `F_p` (`resSpan`). The group data and
  the budget are unchanged.
* `resI`: the same on a whole instance (the group encoding is unchanged).
-/

namespace GroupIso

open GroupIso.FqLA

namespace QTMTSymInst

variable {S : GrpEncScheme} (I : QTMTSymInst S)

/-- Validity over `F_q` (`def:QTMT-deg1`, in the original encoding with an
additive kernel, `prelim:group-encoding`): a valid presentation of `F_q` and the conditions of
`ValidOver` for its decoding. -/
def ValidFq (k : ℕ) : Prop := I.B.field.Valid ∧ I.ValidOver I.B.field.dec k

/-- The specification over `F_q`: the complete transporter, in the original encoding. -/
def SpecFq (out : Out S) : Prop := I.SpecOver I.B.field.dec out

end QTMTSymInst

namespace F3Enc

/-- A factor in tuple form `(idx, dual, twist)`. -/
abbrev FT : Type := ℕ × Bool × ℕ

/-- The default factor. -/
def ft0 : FT := (0, false, 0)

/-- The tuple form of a factor. -/
def toT (f : Factor) : FT := (f.idx, f.dual, f.twist)

/-- The factor of a tuple. -/
def ofT (t : FT) : Factor := ⟨t.1, t.2.1, t.2.2⟩

/-- The tuple form of a shape. -/
def toShT (Z : TensorShape) : List (List FT) := Z.map (List.map toT)

/-- The shape of a tuple form. -/
def ofShT (sh : List (List FT)) : TensorShape := sh.map (List.map ofT)

/-- Coordinate `k` of the image over `F_p` of an entry `e` of a summand with factor `t`
(`F3Enc.phi`): with `y = e^{p^{(f-1) t}}`, the constant coefficient of `θ^k y` for a dual
factor, the coefficient `k` of `y` otherwise. -/
def phiL (F : FieldPres) (t : FT) (e : FElt) (k : ℕ) : ℕ :=
  if t.2.1 then (red F (List.replicate k 0 ++ MTC.Alg.frobE F e ((F.deg - 1) * t.2.2))).headD 0
  else (red F (MTC.Alg.frobE F e ((F.deg - 1) * t.2.2))).getD k 0

/-- The dimension of a summand of degree at most one. -/
def cdimT (dims : List ℕ) (c : List FT) : ℕ :=
  if 0 < c.length then dims.getD (c.headD ft0).1 0 else 1

/-- The factor read by each coordinate of `Z` (`ft0` on summands of degree zero). -/
def kindsT (dims : List ℕ) (sh : List (List FT)) : List FT :=
  sh.flatMap fun c => List.replicate (cdimT dims c) (c.headD ft0)

/-- **The image over `F_p` of a vector over `F_q`**: coordinate `s f + k` is `phiL` of entry `s`
for the factor read by `s`. -/
def resVec (F : FieldPres) (ks : List FT) (v : FVec) : FVec :=
  (List.range (v.length * F.deg)).map fun u =>
    [phiL F (ks.getD (u / F.deg) ft0) (v.getD (u / F.deg) []) (u % F.deg)]

/-- Spanning vectors over `F_p` of the image of the `F_q`-span of `vs`: the images of the
`θ^k v`, `k < f`. -/
def resSpan (F : FieldPres) (ks : List FT) (vs : List FVec) : List FVec :=
  vs.flatMap fun v => (List.range F.deg).map fun k => resVec F ks (shiftVec k v)

/-- The summands over `F_p` (tuple form): `f` trivial summands for a summand of degree zero, the
untwisted factor otherwise. -/
def resShapeT (f : ℕ) (sh : List (List FT)) : List (List FT) :=
  sh.flatMap fun c =>
    if 0 < c.length then [[((c.headD ft0).1, (c.headD ft0).2.1, 0)]] else List.replicate f []

/-- The representation matrices over `F_p`. -/
def resReps (F : FieldPres) (dims : List ℕ) (reps : List (List FMat)) : List (List FMat) :=
  reps.map fun r => (List.range dims.length).map fun i =>
    expandMat F (dims.getD i 0) (dims.getD i 0) (r.getD i [])

/-- **The degree-one tensor data over `F_q`, restricted to `F_p`.** -/
abbrev resB (B : QTMTInst) : QTMTInst :=
  { B with
    field := ⟨B.field.p, [0, 1]⟩
    dims := B.dims.map (· * B.field.deg)
    reps := resReps B.field B.dims B.reps
    shape := ofShT (resShapeT B.field.deg (toShT B.shape))
    P := resSpan B.field (kindsT B.dims (toShT B.shape)) B.P
    N := resSpan B.field (kindsT B.dims (toShT B.shape)) B.N
    c := B.c.map (resVec B.field (kindsT B.dims (toShT B.shape)))
    x := resVec B.field (kindsT B.dims (toShT B.shape)) B.x
    y := resVec B.field (kindsT B.dims (toShT B.shape)) B.y }

/-- **The instance over `F_p`**: the same group encoding, the tensor data `resB`. -/
abbrev resI {S : GrpEncScheme} (I : QTMTSymInst S) : QTMTSymInst S :=
  { I with enc := { I.enc with base := resB I.B } }

end F3Enc

end GroupIso
