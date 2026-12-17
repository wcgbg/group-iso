import GroupIso.Prelim.QTMT
import GroupIso.Deg2.Classical
import GroupIso.Deg2.Basic
import GroupIso.Deg2.WeakSep
import GroupIso.Repr.PermSLP

/-!
# Call states of the recursive transporter

`transport:group-structure-recursive-data` (the lists `U, R, S`, the tensor module of a call, `transport:state`),
`transport:structural-guarantees-recursive-data` (the structural guarantees) and `sec:deg2` (the parameters `b, v, m` and the bounds used
by the recursion). The recursion runs with a fixed number `r` of tensor positions: `r = 2` for
`thm:deg2`, `r = 3` for the template used by `thm:deg3`.

A call state `CallSt` is a `QTMTInst` (the current group `H` by generators, the factor modules with
their generator matrices, the tensor module, `P ≤ N`, the translations and the two points) with a
`Book` recording how the factor modules arise:

* `kind i`: `0` for an active factor `U_a`, `1` for the selected part `R_ν[S_{j,ν}]` of an
  auxiliary module, the direct sum of its selected summands (`transport:factors-selected-summands-call`);
* `blocks i`: the dimensions of these selected summands, in coordinate order;
* `parent i`: the auxiliary module `R_ν` it comes from (selections of one `R_ν` in different
  positions are different factor modules with the same parent);
* `pos c`: the positions in `[r]` of the factors of the tensor summand `c` (`quadratic:coefficient-layout`);
* `bnum`: the stored number `b` of selected summand indices (`transport:the-induced-flag`);
* `origDim`: the original dimension `d` of the root, which stays fixed in every call (`transport:auxiliary-module-presentations`, `transport:structural-guarantees-recursive-data`, `transport:separate-actions-current-factors`). With the root constant `C_*` it gives the threshold
  `T_cl = p^{C_* d}` and the bounds `p^{O(d)}` that the steps must meet; the current dimensions only
  bound `d` from below.

The multiplier `t` of `transport:state` is not stored: a call returns `Trans_{H,α}(x, y)` itself,
and the caller multiplies (the same coset `t · Trans`). Scalar and semilinear lines `L_ℓ`
(`transport:scalar-and-semilinear-spaces`) are auxiliary modules with one summand.

## Main definitions

* `grp m f`, `tr m f`: the group `H ≤ Sym(m)` and the transporter `Trans_{H,α}(x, y)` of a call,
  read with permutation degree `m`.
* `mOf`, `vOf`, `bDef`: the parameters `m = dim Q`, `v = Σ dim U_a` and `b = Σ_i |I_i|`.
* `RootPar`, `Pre`: the parameters fixed at the root and the invariants of a call: a valid
  instance of degree at most `r`, consistent bookkeeping, auxiliary summands permuted by `H` with
  stabilizer images of order at most `p^{c d}` (`quadratic:flow`), the dimension budget
  (`quadratic:flow`, in the form `auxDim + κ v ≤ κ d`), the uniform size bounds, and the stored
  original dimension `d`.
* `Post`: a complete answer, with at most `L²` stabilizer generators.
* `IrredActive`: the active factors are irreducible (after R1 with `ℓ = 1`, `rewrite:step-flag`).
* `Prepared`: the state after the structural preparation R2 (`rewrite:step-evaluate`, `sec:deg2`): the
  image `A` of `H` on the active factors has a normal subgroup `D` of index at most `p^{c d}`,
  the image of an explicit central product of classical groups in the stable range whose simple
  quotients are nonalternating of order above `T_cl = p^{C_* d}`, acting on each active factor as
  a direct sum of natural and dual modules and trivially on the auxiliary modules.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-! ### Call states -/

/-- The bookkeeping of a call: kinds, selected summand dimensions, parents, positions, the
stored `b` and the original dimension `d`. -/
abbrev Book : Type := List ℕ × List (List ℕ) × List ℕ × List (List ℕ) × ℕ × ℕ

/-- The encoding of the bookkeeping (`b` and `d` in unary). -/
abbrev encBook : Book ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encPair (encList encUnary) (encPair (encList (encList encUnary))
      (encPair encUnary encUnary))))

/-- A call state: the current instance and its bookkeeping. -/
abbrev CallSt : Type := QTMTInst × Book

/-- The encoding of call states. -/
noncomputable abbrev encCallSt : CallSt ↪ List Bool := encPair QTMTInst.enc encBook

variable (f : CallSt)

/-- The number of factor modules. -/
def nmod : ℕ := f.1.dims.length

/-- The kind of the factor module `i`. -/
def kindOf (i : ℕ) : ℕ := f.2.1.getD i 0

/-- The dimensions of the selected summands of the factor module `i`. -/
def blocksOf (i : ℕ) : List ℕ := f.2.2.1.getD i []

/-- The auxiliary module that the factor module `i` comes from. -/
def parentOf (i : ℕ) : ℕ := f.2.2.2.1.getD i 0

/-- The position of the factor `t` of the tensor summand `c`. -/
def posOf (c t : ℕ) : ℕ := (f.2.2.2.2.1.getD c []).getD t 0

/-- The stored number `b`. -/
def bnum : ℕ := f.2.2.2.2.2.1

/-- The stored original dimension `d` of the root (`transport:auxiliary-module-presentations`: "the original dimension
`d` … remain[s] fixed"; `transport:structural-guarantees-recursive-data` and `transport:separate-actions-current-factors`: `T_cl = p^{C_* d}` is fixed throughout the
recursion). -/
def origDim : ℕ := f.2.2.2.2.2.2

/-- The factor `t` of the tensor summand `c`. -/
def facOf (c t : ℕ) : Factor := (f.1.shape.getD c []).getD t ⟨0, false, 0⟩

/-- The number of factors of the tensor summand `c`. -/
def compLen (c : ℕ) : ℕ := (f.1.shape.getD c []).length

/-- The prime. -/
abbrev pOf : ℕ := f.1.field.p

/-! ### Semantics -/

/-- The instance read with permutation degree `m`. -/
def instM (m : ℕ) : QTMTInst := {f.1 with m := m}

/-- The current group `H ≤ Sym(m)`. -/
def grp (m : ℕ) : Subgroup (Equiv.Perm (Fin m)) := genGroup m f.1.gens

/-- The transporter `Trans_{H,α}(x, y)` of the call (`transport:original-invariant`): the common value of the
transporters for all representations and translation lifts consistent with the listed data. -/
def tr (m : ℕ) : Set (Equiv.Perm (Fin m)) :=
  {σ | ∀ ρ ch, (instM f m).RepOK (decFp (pOf f)) ρ → (instM f m).CocycleOK (decFp (pOf f)) ρ ch →
    σ ∈ (instM f m).Trans (decFp (pOf f)) ρ ch}

/-! ### Parameters -/

/-- `m = dim Q = dim N - dim P` (`transport:the-induced-flag`). -/
noncomputable def mOf : ℕ :=
  Module.finrank (ZMod (pOf f)) (f.1.Nsp (decFp (pOf f))) -
    Module.finrank (ZMod (pOf f)) (f.1.Psp (decFp (pOf f)))

open Classical in
/-- `v = Σ_a dim U_a`, the dimensions of the active factors (`transport:the-induced-flag`). -/
noncomputable def vOf : ℕ := ∑ i ∈ (Finset.range (nmod f)).filter (kindOf f · = 0), f.1.d i

/-- The factor module `i` occurs in position `j`. -/
def usedAt (i j : ℕ) : Prop :=
  ∃ c < f.1.shape.length, ∃ t < compLen f c, (facOf f c t).idx = i ∧ posOf f c t = j

/-- The fixed symbol `⊥_j` is present: some tensor summand has no factor or an active factor in
position `j` (`transport:structural-guarantees-recursive-data`). -/
def botAt (j : ℕ) : Prop :=
  ∃ c < f.1.shape.length, (∀ t < compLen f c, posOf f c t ≠ j) ∨
    ∃ t < compLen f c, posOf f c t = j ∧ kindOf f (facOf f c t).idx = 0

open Classical in
/-- `b = Σ_{j < r} |I_j|`: the selected summand indices of the auxiliary factors in each position,
and the fixed symbols (`sec:deg2`). -/
noncomputable def bDef (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r,
    ((∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j),
      (blocksOf f i).length) + if botAt f j then 1 else 0)

open Classical in
/-- The total dimension of the distinct auxiliary modules: for each parent, the largest of its
selected parts (`quadratic:flow`). -/
noncomputable def auxDim : ℕ :=
  ∑ ν ∈ (Finset.range (nmod f)).image (parentOf f),
    ((Finset.range (nmod f)).filter fun i => kindOf f i = 1 ∧ parentOf f i = ν).sup f.1.d

/-! ### Root parameters and invariants -/

/-- The parameters fixed at the root (`transport:structural-guarantees-recursive-data`, `quadratic:flow`): the number `r` of positions,
the prime, the permutation degree, the original dimension `d`, the input length `L`, the budget
`fb` carried by every call, the constants `κ` (dimension budget) and `c` (stabilizer images of
auxiliary summands), and the threshold exponent `C_*`. -/
structure RootPar where
  r : ℕ
  p : ℕ
  m : ℕ
  d : ℕ
  L : ℕ
  fb : ℕ
  kap : ℕ
  cstab : ℕ
  /-- The exponent of the threshold `T_cl = p^{C_* d}` (`transport:structural-guarantees-recursive-data`). -/
  Cstar : ℕ
  /-- The kind of run: `false` for the recursion with alternating-dominant auxiliary modules
  (`transport:structural-guarantees-recursive-data`), `true` for the run under the weaker separation hypothesis of
  `evaluation:weaker-exclusion`. It selects the condition on simple
  sections carried by the calls (`Pre.hered`). -/
  weak : Bool := false

variable (R : RootPar)

/-- The coordinates `k` of the block `α` of a module whose blocks have the dimensions `bs`. -/
def inBlock (bs : List ℕ) (α k : ℕ) : Prop := (bs.take α).sum ≤ k ∧ k < (bs.take (α + 1)).sum

/-- The coordinate subspace of the block `α`. -/
def blockSub (p n : ℕ) (bs : List ℕ) (α : ℕ) : Submodule (ZMod p) (Fin n → ZMod p) :=
  ⨅ (k : Fin n) (_ : ¬ inBlock bs α k), LinearMap.ker (LinearMap.proj k)

open Classical in
/-- A matrix restricted to the block `α`, padded with zeros. -/
noncomputable def blockPart {p n : ℕ} (bs : List ℕ) (α : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  fun k l => if inBlock bs α k ∧ inBlock bs α l then M k l else 0

/-- The bookkeeping is consistent with the instance. -/
structure BookOK : Prop where
  kind_len : f.2.1.length = nmod f
  kind_le : ∀ i < nmod f, kindOf f i ≤ 1
  blocks_len : f.2.2.1.length = nmod f
  active_blocks : ∀ i < nmod f, kindOf f i = 0 → blocksOf f i = []
  parent_len : f.2.2.2.1.length = nmod f
  pos_len : f.2.2.2.2.1.length = f.1.shape.length
  pos_comp : ∀ c < f.1.shape.length, (f.2.2.2.2.1.getD c []).length = compLen f c ∧
    (f.2.2.2.2.1.getD c []).Nodup ∧ ∀ t < compLen f c, posOf f c t < R.r
  /-- Every selected part of an auxiliary module occurs in some position. -/
  used : ∀ i < nmod f, kindOf f i = 1 → ∃ j < R.r, usedAt f i j
  /-- One selection `S_{j,ν}` per position and auxiliary module (`transport:factors-selected-summands-call`). -/
  uniq : ∀ i < nmod f, ∀ i' < nmod f, kindOf f i = 1 → kindOf f i' = 1 →
    parentOf f i = parentOf f i' → ∀ j, usedAt f i j → usedAt f i' j → i = i'

/-- The auxiliary factors: their selected summands are nonzero coordinate blocks permuted by `H`,
and the image of the stabilizer of each summand has order at most `p^{c d}` (`transport:factors-selected-summands-call`, `quadratic:flow`). -/
def AuxOK : Prop :=
  ∀ i < nmod f, kindOf f i = 1 →
    (blocksOf f i).sum = f.1.d i ∧ (∀ s ∈ blocksOf f i, 0 < s) ∧
    ∀ ρ, f.1.RepOK (decFp R.p) ρ →
      (∀ h : f.1.H, ∀ α < (blocksOf f i).length, ∃ β < (blocksOf f i).length,
        (blockSub R.p (f.1.d i) (blocksOf f i) α).map (Matrix.toLin' (ρ i h)) =
          blockSub R.p (f.1.d i) (blocksOf f i) β) ∧
      ∀ α < (blocksOf f i).length,
        Nat.card {M | ∃ h : f.1.H,
          (blockSub R.p (f.1.d i) (blocksOf f i) α).map (Matrix.toLin' (ρ i h)) =
            blockSub R.p (f.1.d i) (blocksOf f i) α ∧ M = blockPart (blocksOf f i) α (ρ i h)} ≤
          R.p ^ (R.cstab * R.d)

/-- The uniform size bounds of a call, measured from the root (`quadratic:running-time`, `transport:local-size`):
succinct generators, spanning lists of `N` and `P` of length at most `dim Z + L` (bases in the
recursive calls, the input lists at the root), and bounded bookkeeping. -/
structure SizeOK : Prop where
  gens : f.1.gens.length ≤ R.L * R.L
  c_len : f.1.c.length ≤ R.L * R.L
  shape : f.1.shape.length ≤ R.L
  nmod : nmod f ≤ R.L + R.r * R.kap * R.d
  twist : ∀ c ∈ f.1.shape, ∀ x ∈ c, x.twist ≤ R.L
  N : f.1.N.length ≤ f.1.D + R.L
  P : f.1.P.length ≤ f.1.D + R.L
  parent : ∀ i ∈ f.2.2.2.1, i ≤ R.L + R.r * R.kap * R.d

/-- The joint action of `H` on the selected auxiliary modules (`ρ_aux`, `transport:structural-guarantees-recursive-data`): the
coordinates of the active factors are replaced by `1`. -/
noncomputable def auxImage (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) :
    f.1.H →* ((i : Fin (nmod f)) → (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :=
  MonoidHom.pi fun i => if kindOf f i = 1 then (ρ i).toHomUnits else 1

/-- **The invariants of a call** (`transport:state` with the bounds of `quadratic:flow`): a
valid instance over `F_p` of degree at most `r` with the root's degree and budget, consistent
bookkeeping, the auxiliary structure, the dimension budget, `transport:hereditary`, the size
bounds, the stored `b`, and the stored original dimension `d` of the root. -/
structure Pre : Prop where
  prime : R.p.Prime
  field : f.1.field = FieldPres.prime R.p
  m_eq : f.1.m = R.m
  budget : f.1.budget = R.fb
  valid : f.1.ValidOver (decFp R.p) R.r
  book : BookOK f R
  aux : AuxOK f R
  dimBudget : auxDim f + R.kap * vOf f ≤ R.kap * R.d
  /-- `transport:hereditary`: the joint image of the auxiliary modules has no
  nonalternating nonabelian simple section of order above `T_cl = p^{C_* d}`; in a run of the
  weaker kind (`R.weak`, `evaluation:weaker-exclusion`), each simple
  section of order above `T_cl` that is nonabelian and nonalternating is at least not a selected
  classical simple group (`HeredGood`). For `R.weak = false` this is exactly
  `SimpleSectionBound (auxImage f R ρ).range (R.p ^ (R.Cstar * R.d))`
  (`secGood_ssbClause_iff`, `heredGood_false_iff`). -/
  hered : ∀ ρ, f.1.RepOK (decFp R.p) ρ →
    GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood R.weak R.p (R.p ^ (R.Cstar * R.d)))
      (auxImage f R ρ).range
  size : SizeOK f R
  bnum_eq : bnum f = bDef f R.r
  /-- The call carries the original dimension `d` of the root (`transport:auxiliary-module-presentations`, `transport:structural-guarantees-recursive-data`, `transport:separate-actions-current-factors`), so that the threshold `T_cl = p^{C_* d}` and the bounds `p^{O(d)}` of the steps
  are determined by the call state. -/
  d_eq : origDim f = R.d

/-- Answers with at most `L²` stabilizer generators. -/
def AnsOK (out : TransOut) : Prop := ∀ w gs, out = some (w, gs) → gs.length ≤ R.L * R.L

/-- **A correct answer** for the call `f`: the complete transporter `Trans_{H,α}(x, y)`, as
emptiness or a witness and generators of the source stabilizer, with at most `L²` generators. -/
def Post (out : TransOut) : Prop := TransOutSpec (grp f R.m) (tr f R.m) out ∧ AnsOK R out

/-- The active factors are irreducible `F_p H`-modules (after R1 with `ℓ = 1`, `rewrite:step-flag`). -/
def IrredActive : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ i < nmod f, kindOf f i = 0 →
    ∀ W : Submodule (ZMod R.p) (Fin (f.1.d i) → ZMod R.p),
      (∀ h : f.1.H, W.map (Matrix.toLin' (ρ i h)) ≤ W) → W = ⊥ ∨ W = ⊤

/-! ### The prepared state -/

/-- The joint action of `H` on the factor modules, as invertible matrices; the coordinates of
the modules that are not active are replaced by `1` (the action on the active factors). -/
noncomputable def actImage (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) :
    f.1.H →* ((i : Fin (nmod f)) → (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :=
  MonoidHom.pi fun i => if kindOf f i = 0 then (ρ i).toHomUnits else 1

/-- The action of `x ∈ ∏ G_i` on the natural module of the factor `j` or on its dual. -/
noncomputable def natActD (cp : CentralProductPres) (j : cp.ι) (dual : Bool) (x : cp.Cover) :
    Matrix (Fin (cp.factors[j]).n) (Fin (cp.factors[j]).n) (cp.factors[j]).K :=
  if dual then Matrix.transpose ((x j).1⁻¹).1 else (x j).1.1

/-- **The prepared state** (after R2, `rewrite:step-evaluate`; the hypotheses of
`transport:joint-core`, `transport:structural-guarantees-recursive-data`): for the image `A` of `H` on the active factors there
is an explicit central product `cp` of classical groups in the stable range, each with
nonalternating simple central quotient of order above `T_cl = p^{C_* d}` (`transport:structural-guarantees-recursive-data`), and
a homomorphism `π` from its cover whose image `D` is normal in `A` of index at most `p^{c d}`,
acting trivially outside the active factors and on each active factor as a direct sum of natural
or dual modules of the factors. -/
def Prepared (cst : ℕ) : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ →
    ∃ (cp : CentralProductPres)
      (π : cp.Cover →* ((i : Fin (nmod f)) → (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ)),
      cp.Valid R.p ∧
      (∀ F ∈ cp.factors, F.Stable ∧
        GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
        R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group)) ∧
      π.range ≤ (actImage f R ρ).range ∧
      (∀ a ∈ (actImage f R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) ∧
      (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (cst * R.d) ∧
      ∀ i : Fin (nmod f), kindOf f i = 0 →
        ∃ (k : ℕ) (fac : Fin k → cp.ι) (dual : Fin k → Bool)
          (e : (Fin (f.1.d i) → ZMod R.p) ≃+
            ((t : Fin k) → Fin (cp.factors[fac t]).n → (cp.factors[fac t]).K)),
          ∀ x v, e (((π x i : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
              Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)).mulVec v) =
            fun t => (natActD cp (fac t) (dual t) x).mulVec (e v t)

end GroupIso.Deg2.Alg
