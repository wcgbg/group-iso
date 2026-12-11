import GroupIso.Deg2.R4b.W5Recog
import GroupIso.Deg2.R4b.W5Comp
import GroupIso.Deg2.Ctrl.EvalBasis

/-!
# Step L2: the classical instance from the recognition

`quadratic:step-classical` (Step L2 of `quadratic:completion`), `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`: "Expanding bases of those fixed spaces leaves at most two natural,
dual, or Frobenius-twisted occurrences in each summand … the original numerator and denominator
remain invariant linear constraints in their joint direct sum"), `sec:deg2-classical` (the coordinates and
twists supplied to `prop:deg2-classical`). Not a numbered environment.

From a classical core call `φ` and the output `o` of the recognition (`core_recognition`,
`RecOut`), the classical instance is built as follows (`buildOut`):

* the coordinates of every factor module are changed by `E_i` (identity on the auxiliary ones),
  so that the classical product acts block-diagonally on the pieces (`adOf`; the matrix of this
  change on the tensor module is `R1.tInvOf`);
* every factor module is split into its pieces (`pzOf`): the labelled pieces of an active module
  become the argument spaces of their labels, and an auxiliary module (acted on trivially) is
  expanded in its basis; the tensor module becomes `expS` (`Deg2/R4b/W5Split.lean`), and its
  coordinates are permuted by `srcS`;
* the coordinate change `T` is the product of the two (`Tm`), and moves `N`, `P`, `x`, `y`;
* the group is the image of the classical product on the vectors of the factor modules
  (`vecPerm` of the listed block-diagonal matrices), with the factor generators in order and
  `C = 1`; the argument spaces carry the matrices `Rg` and the coordinates `lcoords`, without
  twist.
-/

namespace GroupIso.W5R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.GroupIsoSec.CohomAlg Matrix

variable (φ : CallSt) (o : RecOut)

/-- The pieces of the factor module `i`: the labelled pieces of an active module, and `d_i`
one-dimensional pieces of an auxiliary module. -/
def pzOf (i : ℕ) : List (Option ℕ × ℕ) :=
  if kindOf φ i = 0 then (o.bl.getD i []).map fun a => (some a, ldimOf o a)
  else List.replicate (φ.1.d i) (none, 1)

/-- The change of basis of the factor modules: `B_i = E_i⁻¹` and `B_i⁻¹ = E_i` on an active
module (in the convention of `R1.bcCall`), the identity on an auxiliary one. -/
def adOf : List (FMat × FMat × List ℕ) :=
  (List.range (nmod φ)).map fun i =>
    if kindOf φ i = 0 then (o.Einv.getD i [], o.E.getD i [], [])
    else (FpA.idMatP φ.1.field.p (φ.1.d i), FpA.idMatP φ.1.field.p (φ.1.d i), [])

/-- The matrix of the change of basis on the tensor module. -/
def T0 : FMat := R1.tInvOf φ (adOf φ o)

/-- The flat data of the pieces (`Deg2/R4b/W5Comp.lean`). -/
def parOf : Par := (φ.1.dims, φ.2.1, o.bl, o.ldims)

/-- The sources of the coordinates of the expanded tensor module (`srcSF`, equal to `srcS` on
calls of degree at most two, `srcSF_eq`). -/
def srcL : List ℕ :=
  (List.range φ.1.x.length).map (srcSF (parOf φ o) (φ.1.shape.map (List.map toTri)))

/-- **The coordinate change `T : Z → Z_I`**: the rows of the change of basis, permuted. -/
def Tm : FMat := (srcL φ o).map fun k => (T0 φ o).getD k []

/-- A vector of `Z` in the coordinates of the classical instance. -/
def mvT (v : FVec) : FVec := FpA.matVecP φ.1.field.p φ.1.x.length (Tm φ o) v

/-- The degree-2 instance underlying the classical instance. -/
def instQ : QTMTInst where
  field := φ.1.field
  m := nVec φ.1 + 0
  gens := o.Xs.map (vecPerm φ.1)
  dims := o.ldims
  reps := o.Rg
  shape := expS (pzOf φ o) φ.1.shape
  P := φ.1.P.map (mvT φ o)
  N := φ.1.N.map (mvT φ o)
  c := []
  x := mvT φ o φ.1.x
  y := mvT φ o φ.1.y
  budget := φ.1.budget

/-- **The classical instance of a core call** (Step L2). -/
def instC : ClassicalQTMTInst := ⟨instQ φ o, o.cp, o.labs, o.lcoords.map fun C => (0, C)⟩

/-- **The output of Step L2 from the recognition**: the instance, the block-diagonal matrices of
the factor generators, and the coordinate change. -/
def buildOut : ClassicalQTMTInst × List FMat × FMat := (instC φ o, o.Xs, Tm φ o)

/-! ### The computable forms -/

section Comp

variable {φ o}

theorem szF_eq (i : ℕ) : szF (parOf φ o) i = szs (pzOf φ o) i := by
  unfold szF szs pzOf parOf kindOf ldimOf QTMTInst.d mapLd
  by_cases hk : φ.2.1.getD i 0 = 0
  · rw [ite_eq_right (by rw [hk]; exact Nat.lt_irrefl 0), ite_eq_left hk]; simp
  · rw [ite_eq_left (by simp only; omega), ite_eq_right hk]; simp

theorem length_pzOf (i : ℕ) : (pzOf φ o i).length = (szF (parOf φ o) i).length := by
  rw [szF_eq, length_szs]

theorem pcT_eq {f : Factor} {t : ℕ} (ht : t < (pzOf φ o f.idx).length) :
    (pcF (pzOf φ o) f t).map toTri = pcT (parOf φ o) (toTri f) t := by
  unfold pcF pcT
  have e : (parOf φ o).2.1.getD (toTri f).1 0 = kindOf φ f.idx := rfl
  rw [e]
  unfold pzOf at ht ⊢
  by_cases hk : kindOf φ f.idx = 0
  · rw [ite_eq_left hk] at ht ⊢
    rw [ite_eq_right (by omega), List.getD_eq_getElem _ _ ht]
    simp only [List.getElem_map]
    show _ = [(labAt o.bl f.idx t, f.dual, 0)]
    unfold labAt
    rw [List.getD_eq_getElem (o.bl.getD f.idx []) 0 (by simpa using ht)]
    rfl
  · rw [ite_eq_right hk] at ht ⊢
    rw [ite_eq_left (by omega), List.getD_eq_getElem _ _ ht, List.getElem_replicate]
    rfl

theorem expCT_eq (c : Component) :
    (expC (pzOf φ o) c).map (List.map toTri) = expCT (parOf φ o) (c.map toTri) := by
  match c with
  | [] => rfl
  | [f] =>
    have e : expCT (parOf φ o) ([f].map toTri) = exp1 (parOf φ o) (toTri f) := rfl
    rw [e]
    simp only [expC, exp1, List.map_map]
    rw [show (toTri f).1 = f.idx from rfl, ← length_pzOf]
    refine List.map_congr_left fun t ht => ?_
    exact pcT_eq (List.mem_range.1 ht)
  | [f, g] =>
    have e : expCT (parOf φ o) ([f, g].map toTri) = exp2 (parOf φ o) (toTri f) (toTri g) := rfl
    rw [e]
    simp only [expC, exp2, List.map_flatMap]
    rw [show (toTri f).1 = f.idx from rfl, ← length_pzOf]
    refine List.flatMap_congr fun t ht => ?_
    unfold exp2r
    rw [show (toTri g).1 = g.idx from rfl, ← length_pzOf, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply, List.map_append]
    rw [pcT_eq (List.mem_range.1 ht), pcT_eq (List.mem_range.1 hs)]
  | _ :: _ :: _ :: _ =>
    simp [expC, expCT]

theorem expST_eq (sh : TensorShape) :
    (expS (pzOf φ o) sh).map (List.map toTri) = expST (parOf φ o) (sh.map (List.map toTri)) := by
  unfold expS expST
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun c _ => expCT_eq c

theorem cdT_eq {c : Component} (hc : c.length ≤ 2) :
    cdT φ.1.dims (c.map toTri) = compDim φ.1.d c := by
  match c, hc with
  | [], _ => rfl
  | [f], _ => simp [cdT, dimAt, facIdx, compDim, toTri, QTMTInst.d]
  | [f, g], _ => simp [cdT, dimAt, facIdx, compDim, toTri, QTMTInst.d]

theorem srcCT_eq (c : Component) (k : ℕ) :
    srcCT (parOf φ o) (c.map toTri) k = srcC (pzOf φ o) φ.1.d c k := by
  match c with
  | [] => rfl
  | [f] => rfl
  | [f, g] =>
    simp only [srcCT, srcC, src2, s2t, s2k1, s2st, s2s, s2r, s2k2, facIdx, dimAt,
      List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.one_lt_ofNat, le_refl,
      ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, offsL_eq, pieceL_eq, szF_eq]
    rfl
  | _ :: _ :: _ :: _ =>
    simp only [srcCT, srcC, List.map_cons, List.length_cons]
    split_ifs <;> first | rfl | omega

theorem srcSF_eq {sh : TensorShape} (hsh : ∀ c ∈ sh, c.length ≤ 2) (k : ℕ) :
    srcSF (parOf φ o) (sh.map (List.map toTri)) k = srcS (pzOf φ o) φ.1.d sh k := by
  have hcd : cdL (parOf φ o).1 (sh.map (List.map toTri)) = sh.map (compDim φ.1.d) := by
    unfold cdL
    rw [List.map_map]
    exact List.map_congr_left fun c hc => cdT_eq (hsh c hc)
  unfold srcSF srcS
  rw [hcd, offsL_eq, pieceL_eq]
  congr 1
  by_cases hc : pieceOf (sh.map (compDim φ.1.d)) k < sh.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map,
      List.getD_eq_getElem _ _ hc, srcCT_eq]
  · rw [List.getD_eq_default _ _ (by simpa using hc), List.getD_eq_default _ _ (by omega)]
    rfl

end Comp

end GroupIso.W5R4
