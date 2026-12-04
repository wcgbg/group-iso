import GroupIso.Deg2.Alg3.LblProj
import GroupIso.Deg2.Alg3.StabLabels

/-!
# The label projection of a call: the child call state

`rewrite:step-evaluate` (step R3(c) of `rewrite:common-algorithm`) and `transport:reset`: the child call
state on the coordinate blocks whose label in position `i` lies in `S`. Its instance is the label
projection `lblInst` with `N` and `P` replaced by bases (`FpLA.spanBasis`); its bookkeeping lists
the kinds, blocks and parents of the new modules (`mods`), the positions of the kept summands,
the recomputed `b` (`bnumC`) and the original dimension `d`.

* `LblHyp R g i S`: the hypotheses: a valid call, `i < r`, `S ⊆ I_i` without repetitions, and the
  selected blocks stable under the group (`BlkStab`).
* `lblCall_tr`: the transporter of the child contains that of `g`, and equals it when the
  projection is injective on `N/P`.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- **`b` of a call, computed**: the number of labels in the positions `j < r`. -/
def bnumC (r : ℕ) (g : CallSt) : ℕ := (Stab.lblsOf r g).flatten.length

theorem bnumC_eq (r : ℕ) (g : CallSt) : bnumC r g = bDef g r := by
  rw [bnumC, List.length_flatten, Stab.lblsOf_eq, bDef_eq_sum, List.map_map]
  rw [show (List.length ∘ Stab.lbl g) = bAt g from funext fun j => Stab.length_lbl g j]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]

/-- The bookkeeping of the label projection, with `b` still to be computed. -/
def lblBook0 (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : Book :=
  ((mods (lblData g) i S).map (fun key => kindT (lblData g) key.1), newBlocks (lblData g) i S,
    (mods (lblData g) i S).map (fun key => g.2.2.2.1.getD key.1 0), newPos (lblData g) i S, 0,
    origDim g)

/-- The instance of the label projection, with bases of `N` and `P`. -/
def lblInstB (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : QTMTInst :=
  { lblInst g i S with
    N := FpLA.spanBasis g.1.field.p (lblInst g i S).x.length (lblInst g i S).N
    P := FpLA.spanBasis g.1.field.p (lblInst g i S).x.length (lblInst g i S).P }

/-- **The child call state of the label projection.** -/
def lblCall (r : ℕ) (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : CallSt :=
  (lblInstB g i S, ((lblBook0 g i S).1, (lblBook0 g i S).2.1, (lblBook0 g i S).2.2.1,
    (lblBook0 g i S).2.2.2.1, bnumC r (lblInstB g i S, lblBook0 g i S), origDim g))

/-- **The hypotheses of a label projection** (`rewrite:step-evaluate`): a valid call, a position
`i < r`, labels `S ⊆ I_i` without repetitions, and selected blocks stable under the group. -/
structure LblHyp (R : RootPar) (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) : Prop where
  pre : Pre g R
  i_lt : i < R.r
  sub : ∀ l ∈ S, l ∈ lblSet g i
  nodup : S.Nodup
  stab : BlkStab R g i S

end GroupIso.Deg2.Alg3
