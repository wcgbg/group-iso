import GroupIso.Deg2.R2.Joint
import GroupIso.MatrixGroup.Alternating

/-!
# Step R2(d)–(e): the conversion, its input and specification

`rewrite:step-evaluate` (steps R2(c)–(e) of `rewrite:common-algorithm`), `rewrite:conversion` (Appendix
`rewrite:conversion`), `transport:structural-guarantees-recursive-data` (`transport:hereditary`, proof of `transport:hereditary`), and the bounds of
`quadratic:presentation-invariants`, `transport:the-recursion-tree-bound`.

Step R2 applies the three §5 algorithms to the joint matrix image `H_J ≤ GL(d, p)` of the call on
`⊕_a U_a ⊕ F_p^{d-v}` (`jointInst`, `Deg2/R2/Joint.lean`): `thm:group-1` gives a composition flag
with blocks `o`, `thm:large-component` the local components, the central product `C` and the
selected product `D` with natural coordinates (`comp`), and `thm:alternating-dominant-actions`
the alternating-dominant actions with their auxiliary presentations (`alt`). The rest of R2 is the
conversion and a structural lemma:

* `convert` (`Deg2/R2/ConvMain.lean`, moved there unchanged; R2(d)–(e) and Appendix
  `rewrite:conversion`): from `(f, o, comp, alt)`, keep the active factors moved by `D`, replace
  every other active factor by an auxiliary presentation with permuted summands, and pull back
  `N`, `P`, `c`, `x`, `y`. The result satisfies the invariants with the same equation, and
  `b' ≤ b + a (v - v')` (`ConvOK`). It is proved from `conv_present` (`Deg2/R2/ConvPresMain.lean`, proved
  from `conv_presentations`, which rests on the proved steps `conv_layers` and
  `conv_altPres`) and the proved steps `conv_drop`
  (`Deg2/R2/ConvDropMain.lean`) and `conv_subst` (`Deg2/R2/ConvSubst.lean`).
* `prepared_of_kept` (`Deg2/R2/Selected.lean`, proved from two mathematical sub-steps,
  `transport:joint-core`, first part): a call keeping exactly the active factors moved by `D` is
  `Prepared`.

## Main definitions

* `ConvIn`: the input of the conversion.
* `jBlock f i`: the coordinates of the active factor `U_i` in the joint module.
* `MovedBy D W`: some element of `D` moves some vector of `W`.
* `Kept f f' D`: the active factors of `f'` are exactly the active factors of `f` moved by `D`,
  with the same dimensions and generator matrices, and the group of `f'` is that of `f`.
* `ConvOK R a f f' D`: the specification of the conversion.
-/

namespace GroupIso.Deg2.R2

open GroupIso.Deg2.Alg GroupIso.MatrixGroup Turing.MultiTapeTM

/-! ### The input of the conversion -/

/-- The input of the conversion: the call, and the outputs of `thm:group-1`,
`thm:large-component` and `thm:alternating-dominant-actions` on its joint matrix image. -/
abbrev ConvIn : Type := CallSt × FlagOut × LargeCompOut × AltDomOut

/-- The encoding of the input of the conversion. -/
noncomputable abbrev encConvIn : ConvIn ↪ List Bool :=
  encPair encCallSt (encPair encFlagOut (encPair encLargeCompOut encAltDomOut))

/-! ### Kept active factors -/

/-- The dimensions of the factor modules in the joint module (`d_i` for the active factors, `0`
for the others), in index order. -/
def jDims (f : CallSt) : List ℕ := (List.range (nmod f)).map (JP.adim (jpOf f))

/-- The coordinates of the active factor `U_i` in the joint module `⊕_a U_a ⊕ F_p^{d-v}` of
`jointInst f`: the vectors supported on the block of `U_i`. -/
def jBlock (f : CallSt) (i : ℕ) : Submodule (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)) :=
  blockSub f.1.field.p (origDim f) (jDims f) i

/-- Some element of `D` moves some vector of `W`: `D` acts nontrivially on `W`. -/
def MovedBy {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (D : Subgroup (GLin K V))
    (W : Submodule K V) : Prop :=
  ∃ g ∈ D, ∃ v ∈ W, (g : V →ₗ[K] V) v ≠ v

/-- **The kept active factors** (`rewrite:step-evaluate`: "keep in `U` the modules on which `D` acts
nontrivially"). The call `f'` has the generators and permutation degree of `f`, and an injective
assignment `κ` of its active factors to active factors of `f`, preserving dimensions and the
generator matrices, whose image is exactly the set of active factors `U_i` of `f` moved by `D`
(a subgroup of the joint matrix image of `f`). -/
def Kept (f f' : CallSt) (D : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)))) :
    Prop :=
  f'.1.gens = f.1.gens ∧ f'.1.m = f.1.m ∧
  ∃ κ : ℕ → ℕ,
    (∀ i < nmod f', kindOf f' i = 0 →
      κ i < nmod f ∧ kindOf f (κ i) = 0 ∧ f'.1.d i = f.1.d (κ i) ∧
      ∀ j < f.1.gens.length,
        decMat (decFp f.1.field.p) (f.1.d (κ i)) (f.1.d (κ i)) ((f'.1.reps.getD j []).getD i []) =
          decMat (decFp f.1.field.p) (f.1.d (κ i)) (f.1.d (κ i))
            ((f.1.reps.getD j []).getD (κ i) [])) ∧
    (∀ i < nmod f', ∀ i' < nmod f', kindOf f' i = 0 → kindOf f' i' = 0 → κ i = κ i' → i = i') ∧
    ∀ i < nmod f, kindOf f i = 0 →
      (MovedBy D (jBlock f i) ↔ ∃ i' < nmod f', kindOf f' i' = 0 ∧ κ i' = i)

variable (R : RootPar)

/-- **The specification of the conversion** with conversion constant `a` (`rewrite:step-evaluate`, `rewrite:conversion`): the new call satisfies the invariants, has the same group, transporter and `m`,
`v' ≤ v` and `b' ≤ b + a (v - v')`, and keeps exactly the active factors moved by `D`. -/
structure ConvOK (a : ℕ) (f f' : CallSt)
    (D : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)))) : Prop where
  pre : Pre f' R
  grp_eq : grp f' R.m = grp f R.m
  tr_eq : tr f' R.m = tr f R.m
  m_eq : mOf f' = mOf f
  v_le : vOf f' ≤ vOf f
  b_le : bnum f' ≤ bnum f + a * (vOf f - vOf f')
  kept : Kept f f' D

-- `convert` (steps R2(d)–(e)) moved, unchanged, to `GroupIso.Deg2.R2.ConvMain`, where it is
-- proved from `conv_present` (`Deg2/R2/ConvPresMain.lean`), `conv_drop` (`ConvDropMain.lean`) and
-- `conv_subst` (`ConvSubst.lean`).

end GroupIso.Deg2.R2
