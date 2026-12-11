import GroupIso.Deg2.Alg.State
import GroupIso.Deg2.Alg.Perm

/-!
# The steps of the recursive transporter, as named sub-steps

`rewrite:common-algorithm`, `quadratic:completion` (`transport:quadratic-terminal`) and
`transport:cost-one-operation` (`transport:local-size`). Algorithm `rewrite:common-algorithm` is assembled in
`Deg2/Alg/Algorithm.lean` from the following steps. Each is stated here in the standard form of an
algorithmic statement, with the specification the recursion uses, for a fixed number `r ≥ 2` of
positions (`r = 2` for `thm:deg2`; the template of `thm:deg3` uses `r = 3`).

* `step_flag` (R1, `rewrite:step-flag`): the induced flag `0 = Q_0 < ⋯ < Q_ℓ = Q`. If `ℓ ≥ 2`,
  a split plan with one coset: the quotient call on `Q/Q_{ℓ-1}` and the fibre call on `Q_{ℓ-1}`
  (`SplitOK`, with both dimensions positive). If `ℓ = 1`, the same call with the active factors
  replaced by their composition factors (`IrredActive`).
* `step_prepare` (R2, `rewrite:step-evaluate`): the structural preparation, giving a `Prepared` state
  with the conversion cost `b' ≤ b + a (v - v')` (`quadratic:running-time`, `transport:the-recursion-tree-bound`).
* `step_split` (R3, `rewrite:step-split`): for `b ≥ 3r`, a set stabilizer `H_A` of index at most
  `2^b`, a transversal, and for each coset the quotient call on `Q_A` and the fibre call on
  `ker q_A`, with `3r b' ≤ (3r - 1) b` in both children (`transport:balanced`).
* `LocalOK` (R4, `rewrite:step-local` and the conditional interface of `transport:tree`): a local step on prepared calls with `b ≤ b_0`, which returns the complete answer or
  a witness and one fibre of smaller dimension. For `r = 2` it is `quadratic_terminal`
  (`transport:quadratic-terminal`), which always completes the answer; it is stated and proved
  in `Deg2/R4/Terminal.lean`, from the sub-steps of `Deg2/R4/Core.lean`.
* `frame_size` (part of `transport:local-size`, proved in `Deg2/Alg/Size.lean`): calls
  satisfying the invariants, their answers and continuations have encodings of size polynomial in
  the input length.

`step_flag` and `step_split` are stated and proved in `Deg2/Alg2/Steps.lean`, from the sub-steps
of `Deg2/Alg2/Flag.lean` and `Deg2/Alg2/Split.lean` (which import the definitions of this file).
`step_prepare` is stated and proved in `Deg2/R2/Steps.lean`, from the §5 algorithms and the
sub-steps of `Deg2/R2/Convert.lean`.

Every call state carries the original dimension `d` of the root (`origDim`, `Pre.d_eq`; `transport:auxiliary-module-presentations`, `transport:structural-guarantees-recursive-data`), and every step copies it to the calls it creates. So the threshold
`T_cl = p^{C_* d}` and the bounds `p^{O(d)}` are functions of the call state, as in the paper.

The answers of recursive calls are complete transporters (`Post`), so the specifications of the
children are statements about transporters of the parent:

* the quotient call for the coset `r_j H'` contains every `h ∈ H'` with `r_j h ∈ Trans`;
* the fibre call after a quotient answer `a K` has group `K` and transporter
  `{k ∈ K : r_j a k ∈ Trans}` (`transport:fiber`, with `y_j = α_{r_j⁻¹}(y)`).
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-! ### Split plans -/

/-- A split plan: the coset representatives `r_j` and two templates for the quotient and fibre
calls (`rewrite:step-split`; for R1, one coset with `r_1 = 1`). -/
abbrev Plan : Type := List (List ℕ) × CallSt × CallSt

/-- The encoding of plans. -/
noncomputable abbrev encPlan : Plan ↪ List Bool := encPair encPermLs (encPair encCallSt encCallSt)

/-- The quotient call for the coset `j` of a plan. -/
abbrev QAlg : Type := CallSt × Plan × ℕ → CallSt

/-- The fibre call for the coset `j`, from the answer `(a, gs)` of the quotient call. -/
abbrev FAlg : Type := CallSt × Plan × ℕ × (List ℕ × List (List ℕ)) → CallSt

/-- The encoding of the inputs of `QAlg`. -/
noncomputable abbrev encQIn : CallSt × Plan × ℕ ↪ List Bool :=
  encPair encCallSt (encPair encPlan encUnary)

/-- The encoding of the inputs of `FAlg`. -/
noncomputable abbrev encFIn : CallSt × Plan × ℕ × (List ℕ × List (List ℕ)) ↪ List Bool :=
  encPair encCallSt (encPair encPlan (encPair encUnary (encPair encPermL encPermLs)))

variable (R : RootPar)

/-- The bounds relating the root parameters to the input length (`quadratic:flow`): `p`, `m`
and `p^d` are at most `L` (they are written in unary), and the budget of the calls lies between
`p^{rκd}` and `(L + 1)^{rκ}`. -/
structure RootPar.Bounds : Prop where
  two_le_p : 2 ≤ R.p
  p_le : R.p ≤ R.L
  m_le : R.m ≤ R.L
  pd_le : R.p ^ R.d ≤ R.L
  fb_le : R.fb ≤ (R.L + 1) ^ (R.r * R.kap)
  pd_fb : R.p ^ (R.r * R.kap * R.d) ≤ R.fb
  one_le_kap : 1 ≤ R.kap

/-- **A correct split** of the call `f` (`rewrite:step-split`, `rewrite:step-flag`): with `H' = ⟨` group of
the quotient call of the first coset `⟩`,

* the representatives `r_j` lie in `H` and cover `H` modulo `H' ≤ H`;
* the quotient call for the coset `j` is valid, has group `H'`, and its transporter contains
  every `h ∈ H'` with `r_j h ∈ Trans(f)`;
* after any complete answer `(a, gs)` of that quotient call, the fibre call is valid, has group
  `K = ⟨gs⟩`, and transporter `{k ∈ K : r_j a k ∈ Trans(f)}`. -/
structure SplitOK (f : CallSt) (pl : Plan) (q : QAlg) (fa : FAlg) : Prop where
  ne : pl.1 ≠ []
  le : grp (q (f, pl, 0)) R.m ≤ grp f R.m
  reps : ∀ j < pl.1.length, ∃ r, PermRep R.m (pl.1.getD j []) r ∧ r ∈ grp f R.m
  cover : ∀ g ∈ grp f R.m, ∃ j < pl.1.length, ∃ r, PermRep R.m (pl.1.getD j []) r ∧
    r⁻¹ * g ∈ grp (q (f, pl, 0)) R.m
  quot : ∀ j < pl.1.length, Pre (q (f, pl, j)) R ∧
    grp (q (f, pl, j)) R.m = grp (q (f, pl, 0)) R.m ∧
    ∀ r, PermRep R.m (pl.1.getD j []) r → ∀ h ∈ grp (q (f, pl, 0)) R.m, r * h ∈ tr f R.m →
      h ∈ tr (q (f, pl, j)) R.m
  fib : ∀ j < pl.1.length, ∀ a gs, Post (q (f, pl, j)) R (some (a, gs)) →
    Pre (fa (f, pl, j, (a, gs))) R ∧ grp (fa (f, pl, j, (a, gs))) R.m = genGroup R.m gs ∧
    ∀ r a', PermRep R.m (pl.1.getD j []) r → PermRep R.m a a' →
      tr (fa (f, pl, j, (a, gs))) R.m = {k | k ∈ genGroup R.m gs ∧ r * a' * k ∈ tr f R.m}

/-- **The parameters of a split**: the quotient calls all have the dimension `m_q ≤ m` of the
first, the fibre calls the complementary dimension `m - m_q`, and in both children
`den · b' ≤ num · b` and `v' ≤ v` (`transport:the-recursion-tree-bound`, `transport:balanced`). -/
structure SplitW (f : CallSt) (pl : Plan) (q : QAlg) (fa : FAlg) (num den : ℕ) : Prop where
  mq : ∀ j < pl.1.length, mOf (q (f, pl, j)) = mOf (q (f, pl, 0))
  mq_le : mOf (q (f, pl, 0)) ≤ mOf f
  mf : ∀ j < pl.1.length, ∀ a gs, Post (q (f, pl, j)) R (some (a, gs)) →
    mOf (fa (f, pl, j, (a, gs))) + mOf (q (f, pl, 0)) = mOf f
  bq : ∀ j < pl.1.length, den * bnum (q (f, pl, j)) ≤ num * bnum f ∧ vOf (q (f, pl, j)) ≤ vOf f
  bf : ∀ j < pl.1.length, ∀ a gs, Post (q (f, pl, j)) R (some (a, gs)) →
    den * bnum (fa (f, pl, j, (a, gs))) ≤ num * bnum f ∧ vOf (fa (f, pl, j, (a, gs))) ≤ vOf f

/-- The single-grade outcome of R1 (`rewrite:step-flag`): the same call, with the active factors
replaced by their composition factors. -/
structure FlagSingle (f f1 : CallSt) : Prop where
  pre : Pre f1 R
  grp_eq : grp f1 R.m = grp f R.m
  tr_eq : tr f1 R.m = tr f R.m
  m_eq : mOf f1 = mOf f
  b_le : bnum f1 ≤ bnum f
  v_le : vOf f1 ≤ vOf f
  irred : IrredActive f1 R

/-- The outcome of the structural preparation R2 with conversion constant `a`. -/
structure PrepOK (a cst : ℕ) (f f' : CallSt) : Prop where
  pre : Pre f' R
  grp_eq : grp f' R.m = grp f R.m
  tr_eq : tr f' R.m = tr f R.m
  m_eq : mOf f' = mOf f
  v_le : vOf f' ≤ vOf f
  b_le : bnum f' ≤ bnum f + a * (vOf f - vOf f')
  prepared : Prepared f' R cst

/-- The specification of a local step at the call `f`: the complete answer (`(none, out)`), or a
witness `w ∈ H` and one remaining fibre `φ` of smaller dimension with `Trans(f) = w · Trans(φ)`
(`transport:tree`, `transport:tree-general`). -/
structure LocSpec (f : CallSt) (o : Option (List ℕ × CallSt) × TransOut) : Prop where
  done : o.1 = none → Post f R o.2
  fibre : ∀ w φ, o.1 = some (w, φ) →
    Pre φ R ∧ mOf φ < mOf f ∧ bnum φ ≤ bnum f ∧ vOf φ ≤ vOf f ∧
      (∃ w', PermRep R.m w w' ∧ w' ∈ grp f R.m) ∧
      ∀ out, Post φ R out → Post f R (mulOut R.m w out)

/-- The encoding of local-step outputs. -/
noncomputable abbrev encLocOut : Option (List ℕ × CallSt) × TransOut ↪ List Bool :=
  encPair (encOption (encPair encPermL encCallSt)) QTMTInst.encOut

/-- **A local step** for `r` positions (R4, `rewrite:step-local`; the hypothesis of
`transport:tree`): polynomial time, and correct on every prepared call with
`b ≤ b_0` and `Q ≠ 0`, for the root constants `κ`, `c`. The step may depend on `C_*`; it reads
`d` from the call state (`origDim`), so it can recompute the data of R2 with the threshold
`T_cl = p^{C_* d}` (`transport:structural-guarantees-recursive-data`). The calls are those of the run of kind `weak`
(`RootPar.weak`): `false` for alternating-dominant auxiliary modules, `true` for the run under the
weaker separation hypothesis of `evaluation:weaker-exclusion`, where
`Pre.hered` carries only that hypothesis. -/
def LocalOKW (weak : Bool) (r b0 cst Cstar kap cstab : ℕ)
    (loc : CallSt → Option (List ℕ × CallSt) × TransOut) : Prop :=
  ComputableInPolyTime loc encCallSt encLocOut ∧
    ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.weak = weak →
      R.Bounds → ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → 1 ≤ mOf f → LocSpec R f (loc f)

/-- **A local step** for `r` positions (R4, `rewrite:step-local`; the hypothesis of
`transport:tree`): `LocalOKW` for the calls of the recursion with
alternating-dominant auxiliary modules (`R.weak = false`). -/
abbrev LocalOK (r b0 cst Cstar kap cstab : ℕ) (loc : CallSt → Option (List ℕ × CallSt) × TransOut) :
    Prop :=
  LocalOKW false r b0 cst Cstar kap cstab loc

/-- The frames of the recursion: a call (`none`) or a continuation `(tag, j, phase, acc)`. -/
abbrev Frame : Type := CallSt × Option (ℕ × ℕ × Option (List ℕ) × TransOut)

/-- The encoding of frames. -/
noncomputable abbrev encFrame : Frame ↪ List Bool :=
  encPair encCallSt (encOption (encPair encUnary (encPair encUnary
    (encPair (encOption encPermL) QTMTInst.encOut))))

/-- Answers listing permutations of `Fin m`, with at most `L²` generators. -/
def SmallAns (out : TransOut) : Prop :=
  ∀ w gs, out = some (w, gs) → (∀ l ∈ w :: gs, ∃ σ, PermRep R.m l σ) ∧ gs.length ≤ R.L * R.L

end GroupIso.Deg2.Alg
