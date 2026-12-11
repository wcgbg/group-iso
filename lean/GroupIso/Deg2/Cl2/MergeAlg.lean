import GroupIso.Deg2.Cl2.MergeDefs
import GroupIso.GroupIsoSec.CohomTransport.Restrict.Tensor

/-!
# The merge of the classical solver: the algorithm

The algorithm of `Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`). Given a degree-2 classical
instance and merge data `md` (triples `(k, i, T)` with `T : V_k → V_i^*` an `F_p H`-isomorphism),
remove every listed argument space `V_k` and rewrite the instance in the new coordinates:

* `keepOf md n`: the kept argument spaces (those that are not a listed `k`), in order; the new
  index of a kept space `a` is `posOf md a`, the number of kept spaces below it;
* `relabT md`: a factor `V_a^{(δ)}` of the tensor shape becomes `V_{pos a}^{(δ)}` if `a` is kept,
  and `V_{pos i}^{(¬δ)}` if `a = k` is removed with partner `i`; twists are kept;
* `chgMat`: the matrix of the change of coordinates of `Z`, the tensor matrix (`tensorMatP`) of
  the factor matrices `T` at each removed `k` and the identity elsewhere; a dual factor `V_k^*`
  uses `T^{-t}` (the inverse `matInvP` is listed for it);
* `mergeQT`: the new degree-2 instance on tuples, with `Z`, `N`, `P`, the translations and the
  points rewritten by `chgMat`, and the dimensions and representation matrices of the kept spaces;
* `mgAlg`: the new classical instance; the central product is unchanged, and the labels, twists
  and coordinate matrices of the kept spaces are kept.

The dimension of `Z` is read off from the length of the source point `x`.
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2

/-- The removed argument spaces: the first entries `k` of the merge data. -/
def ksOf (md : MergeData) : List ℕ := md.map fun e => e.1

/-- Whether the argument space `a` is removed. -/
def remB (md : MergeData) (a : ℕ) : Bool := (ksOf md).contains a

/-- The kept argument spaces below `n`, in order. -/
def keepOf (md : MergeData) (n : ℕ) : List ℕ := (List.range n).filter fun a => !remB md a

/-- The new index of a kept argument space: the number of kept spaces below it. -/
def posOf (md : MergeData) (a : ℕ) : ℕ := (keepOf md a).length

/-- The first merge entry `(k, i, T)` with first entry `k`. -/
def entOf (md : MergeData) (k : ℕ) : ℕ × ℕ × FMat :=
  (md.filter fun e => e.1 == k).headD (0, 0, [])

/-- The relabelled factor `(idx, dual, twist)` of the new tensor shape. -/
def relabT (md : MergeData) (f : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  if remB md f.1 then (posOf md (entOf md f.1).2.1, !f.2.1, f.2.2) else (posOf md f.1, f.2.1, f.2.2)

/-- The factor matrices of the change of coordinates: `T` at a removed `k`, the identity elsewhere. -/
def asOf (p : ℕ) (dims : List ℕ) (md : MergeData) : List FMat :=
  (List.range dims.length).map fun a =>
    if remB md a then (entOf md a).2.2 else idMatP p (dims.getD a 0)

/-- The inverses of the factor matrices `asOf`. -/
def aisOf (p : ℕ) (dims : List ℕ) (md : MergeData) : List FMat :=
  (List.range dims.length).map fun a =>
    if remB md a then matInvP p (dims.getD a 0) (entOf md a).2.2 else idMatP p (dims.getD a 0)

/-- The `D × D` matrix of the change of coordinates of `Z`. -/
def chgMat (p D : ℕ) (dims : List ℕ) (md : MergeData) (sh : List (List (ℕ × Bool × ℕ))) :
    FMat :=
  tensorMatP p D dims (asOf p dims md) (aisOf p dims md) sh

/-- The kept entries of a list indexed by the argument spaces. -/
def keepL {α : Type} (md : MergeData) (n : ℕ) (l : List α) (dflt : α) : List α :=
  (keepOf md n).map fun a => l.getD a dflt

/-- **The merge on the tuple form of the degree-2 instance.** -/
def mergeQT (t : QTMTInst.Tuple) (md : MergeData) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, keepL md t.2.2.2.1.length t.2.2.2.1 0,
    t.2.2.2.2.1.map (fun r => keepL md t.2.2.2.1.length r []),
    t.2.2.2.2.2.1.map (List.map (relabT md)),
    t.2.2.2.2.2.2.1.map (matVecP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length
      (chgMat t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.1 md t.2.2.2.2.2.1)),
    t.2.2.2.2.2.2.2.1.map (matVecP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length
      (chgMat t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.1 md t.2.2.2.2.2.1)),
    t.2.2.2.2.2.2.2.2.1.map (matVecP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length
      (chgMat t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.1 md t.2.2.2.2.2.1)),
    matVecP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length
      (chgMat t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.1 md t.2.2.2.2.2.1) t.2.2.2.2.2.2.2.2.2.1,
    matVecP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length
      (chgMat t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.1 md t.2.2.2.2.2.1)
      t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2)

/-! ### The fields of the result -/

/-- The relabelled factor. -/
def relabF (md : MergeData) (f : Factor) : Factor :=
  ⟨(relabT md (f.idx, f.dual, f.twist)).1, (relabT md (f.idx, f.dual, f.twist)).2.1,
    (relabT md (f.idx, f.dual, f.twist)).2.2⟩

section Fields

variable (I : ClassicalQTMTInst) (md : MergeData)

/-- The change of coordinates of `Z`, as a list matrix. -/
noncomputable abbrev chg : FMat :=
  chgMat I.qtmt.field.p I.qtmt.x.length I.qtmt.dims md (shapeT I.qtmt.shape)

/-- The change of coordinates of a vector. -/
noncomputable abbrev tv (v : FVec) : FVec := matVecP I.qtmt.field.p I.qtmt.x.length (chg I md) v

end Fields

/-- The merged degree-2 instance (its tuple form is `mergeQT`, `mgQ_tuple`). -/
noncomputable abbrev mgQ (z : ClassicalQTMTInst × MergeData) : QTMTInst where
  field := z.1.qtmt.field
  m := z.1.qtmt.m
  gens := z.1.qtmt.gens
  dims := keepL z.2 z.1.qtmt.dims.length z.1.qtmt.dims 0
  reps := z.1.qtmt.reps.map (fun r => keepL z.2 z.1.qtmt.dims.length r [])
  shape := z.1.qtmt.shape.map (List.map (relabF z.2))
  P := z.1.qtmt.P.map (tv z.1 z.2)
  N := z.1.qtmt.N.map (tv z.1 z.2)
  c := z.1.qtmt.c.map (tv z.1 z.2)
  x := tv z.1 z.2 z.1.qtmt.x
  y := tv z.1 z.2 z.1.qtmt.y
  budget := z.1.qtmt.budget

/-- **The merge** (the algorithm of `Cl2.merge_rewrite`). -/
noncomputable abbrev mgAlg (z : ClassicalQTMTInst × MergeData) : ClassicalQTMTInst :=
  ⟨mgQ z, z.1.cp, keepL z.2 z.1.qtmt.dims.length z.1.factorOf (0, false),
    keepL z.2 z.1.qtmt.dims.length z.1.coords (0, [])⟩

theorem mgQ_tuple (z : ClassicalQTMTInst × MergeData) :
    QTMTInst.equivTuple (mgQ z) = mergeQT (QTMTInst.equivTuple z.1.qtmt) z.2 := by
  have hs : (z.1.qtmt.shape.map (List.map (relabF z.2))).map
      (List.map fun f => (f.idx, f.dual, f.twist)) =
      (z.1.qtmt.shape.map (List.map fun f => (f.idx, f.dual, f.twist))).map
        (List.map (relabT z.2)) := by
    simp only [List.map_map]
    congr 1
    funext c
    simp only [Function.comp_apply, List.map_map]
    rfl
  simp only [QTMTInst.equivTuple, mergeQT, Equiv.coe_fn_mk, hs]
  rfl

theorem mgQ_eq (z : ClassicalQTMTInst × MergeData) :
    mgQ z = QTMTInst.equivTuple.symm (mergeQT (QTMTInst.equivTuple z.1.qtmt) z.2) :=
  (QTMTInst.equivTuple.symm_apply_eq.2 (mgQ_tuple z).symm).symm

section Fields

variable (I : ClassicalQTMTInst) (md : MergeData)

theorem mg_shape : (mgAlg (I, md)).qtmt.shape = I.qtmt.shape.map (List.map (relabF md)) := rfl
theorem mg_reps : (mgAlg (I, md)).qtmt.reps =
    I.qtmt.reps.map (fun r => keepL md I.qtmt.dims.length r []) := rfl
theorem mg_P : (mgAlg (I, md)).qtmt.P = I.qtmt.P.map (tv I md) := rfl
theorem mg_N : (mgAlg (I, md)).qtmt.N = I.qtmt.N.map (tv I md) := rfl
theorem mg_c : (mgAlg (I, md)).qtmt.c = I.qtmt.c.map (tv I md) := rfl
theorem mg_x : (mgAlg (I, md)).qtmt.x = tv I md I.qtmt.x := rfl
theorem mg_y : (mgAlg (I, md)).qtmt.y = tv I md I.qtmt.y := rfl
end Fields

end GroupIso.Deg2.W3Cl
