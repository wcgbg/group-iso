import GroupIso.ThreeTensor.TTI2.Deep.G5.Find
import GroupIso.MatrixGroup.LC.Main
import GroupIso.Deg2.Alg2.FibCall

/-!
# Step G6: the selected classical product, the pairing submodule and the change of origin

Step G6 of Algorithm `tensor:algorithm` (`tensor:G6`) and the construction of
`tensor:affine-normalization` (proof of `tensor:affine-normalization`): "Using the pairing maps
of Definition `tensor:pairing-submodule`, construct an `H`-equivariant map `𝒥 : 𝒮 → Z`, `J(Z) := im 𝒥` ...
Solve `(ρ_s - I) b + J(Z) = c_s + J(Z)` for `b ∈ Z` on the given generators `s` of `H` ... Take
`b = 0` when `c = 0`. With `c_h^b = c_h + b - ρ_h(b)` the translated comparison is
`(tensor:origin-update)` `C(gH; A; Z, ρ; N; c^b; x + b, y + b)`."

The construction, for a call listing the arguments `V_0, V_1, V_2` (`V_i = A_i^*`) and
`Z = V_0 ⊗ V_1 ⊗ V_2` in the Kronecker coordinates of `TTI.rootShape`:

* **The selected classical product `D`** (`thm:large-component`(3), `thm:large-component`; its use
  at `tensor:pairing-map-its-parameters`). `jInst I` is the matrix group of the joint action of `H` on
  `V_0 ⊕ V_1 ⊕ V_2` (the block-diagonal matrices `jGens I` of the listed generators; the direct
  sum is the tensor module of degree one `jShape`, so the matrices are those of `tensorMatP`).
  `thm:large-component` (`MatrixGroup.thm_large_component`, proved) is run on it with the flag of
  `thm:group-1` (`W5Deep.flagA`) and the threshold constant `C` (`lcAlg C`); its item 3 lists
  lifts `dG C I` in the joint matrix group of generators of `D` modulo `O_p(H)`. A lift is the
  joint matrix of an element of `H`, so its diagonal blocks (`blkJ I k`) are the matrices of one
  element of `H` on the three arguments: `D` acts jointly on the current arguments
  (`W10Deep.lift_blocks`, `TTI2/Deep/G6/Joint.lean`). Since the arguments of a call reaching Step
  G6 are irreducible (Step G1), `O_p(H)` acts trivially on them, and the blocks of the lifts give
  the action of `D` on them.
* **The invariant pairings** `B_i = (V_j ⊗ V_l)^D` (`{i, j, l} = {0, 1, 2}`, `j < l`;
  Definition `tensor:pairing-submodule`, and `tensor:pairing-map-its-parameters`): the
  common kernel of `K_δ - 1` over the generators `δ` of `D`, where `K_δ` is the Kronecker
  product of the blocks of `δ` on `V_j` and `V_l` (`kronJ`, coordinates `a_j d_l + a_l`), computed
  by `FpLA.kernel` (`bSp`).
* **The pairing submodule** `J(Z) = im 𝒥` (`tensor:pairing-map-its-parameters`): spanned by the insertions
  `κ_i(v ⊗ η)`, `v` a unit vector of `V_i`, `η` in the listed basis of `B_i` (`insV`, `jBasis`).
* **The change of origin** (`tensor:G6`, `tensor:change-origin-h`): `b` solves
  `(ρ_s - 1) b - c_s ∈ J(Z)` for all listed generators `s` (`bVec`: one linear system in `b` and the coefficients in `J(Z)` of the
  differences, `sysMat`, `sysRhs`, solved by `FpLA.solve`); `b = 0` when every listed translation
  is zero, or when the system has no solution (which `tensor:affine-normalization` excludes on
  the calls reaching Step G6). When the system is solvable, the translated comparison has
  translations in the span of `J(Z)` (`W9Deep.tCall_c_mem_span`, `TTI2/Deep/G6/Solve.lean`).
* **The translated comparison** `tCall C f` (`(tensor:origin-update)`): the same group,
  arguments, tensor module and bookkeeping, translations `c_s^b = c_s + b - ρ_s(b)`, source
  `x + b`, target `y + b`, and `N := Z` (the call format lists `x`, `y` and the translations in
  `N`, and `x + b` need not lie in the old `N`; with `P = 0` the transporter does not depend on
  `N`, `W9Deep.tr_tCall`; `tensor:change-origin-h`).
-/

namespace GroupIso.W9Deep

open GroupIso.MatrixGroup (MatGrpInst LargeCompInst LargeCompOut)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.Deg2.Alg2 (affSub qGenData parQ QData)
open GroupIso.Deg2.Alg2.FpA (tensorMatP md elt vel vecAddP vecNegP unitV)
open GroupIso.W5Deep (flagA)

/-! ### The selected classical product -/

/-- The shape of the direct sum `V_0 ⊕ V_1 ⊕ V_2`: three components of one factor each. -/
def jShape : List (List (ℕ × Bool × ℕ)) := [[(0, false, 0)], [(1, false, 0)], [(2, false, 0)]]

/-- The dimension `d_0 + d_1 + d_2` of `V_0 ⊕ V_1 ⊕ V_2`. -/
def jDim (I : QTMTInst) : ℕ := I.d 0 + I.d 1 + I.d 2

/-- The block-diagonal matrix of the factor matrices `r` on `V_0 ⊕ V_1 ⊕ V_2`. -/
noncomputable def jMat (I : QTMTInst) (r : List FMat) : FMat :=
  tensorMatP I.field.p (jDim I) I.dims r [] jShape

/-- The joint matrices of the listed generators on `V_0 ⊕ V_1 ⊕ V_2`. -/
noncomputable def jGens (I : QTMTInst) : List FMat := I.reps.map (jMat I)

/-- **The joint action of `H` on the three arguments**, as a matrix group with the budget of the
call (`p^{d_0 + d_1 + d_2} ≤ p^{Σ_i d_i} ≤ budget`). -/
noncomputable def jInst (I : QTMTInst) : MatGrpInst := ⟨I.field.p, jDim I, jGens I, I.budget⟩

/-- The instance of `thm:large-component` for the joint action, with the flag of
`thm:group-1`. -/
noncomputable def jLC (I : QTMTInst) : LargeCompInst := ⟨jInst I, flagA (jInst I)⟩

/-- The constant `c₁` of `thm:large-component` (the constant `c₀` of the bounded/unbounded
dichotomy is taken equal to it). -/
noncomputable def lcC0 : ℕ := Classical.choose GroupIso.MatrixGroup.thm_large_component

/-- The threshold constant `C₁` of `thm:large-component` for `c₀ = lcC0`, as asserted by the
theorem. -/
noncomputable def lcC1Thm : ℕ :=
  Classical.choose (Classical.choose_spec GroupIso.MatrixGroup.thm_large_component lcC0 le_rfl)

/-- **The least threshold constant used in Step G6**: at least the threshold constant `C₁` of
`thm:large-component` for `c₀ = lcC0` (`lcC1Thm`), at least `c₀` and at least `68` ("`C_*` fixed
sufficiently large", `tensor:the-group-reductions`; "The fixed threshold ensures the dimension and Witt-index
bounds", `tensor:pairing-map-its-parameters`). With `C ≥ c₀`, a large classical component `S` of an argument
`V_k` (`|S/Z(S)| > p^{C d}`, `d ≥ dim V_k`) makes the block of `V_k` in the joint action unbounded
(`|P| > p^{c₀ dim V_k}`, `matrix:step-2-large-local-components-diagonal-links`), and `C ≥ 68` forces its natural dimension to be at
least `68` (`W13Cover`). -/
noncomputable def lcC1 : ℕ := max lcC1Thm (max lcC0 68)

theorem lcC1Thm_le : lcC1Thm ≤ lcC1 := le_max_left _ _

theorem lcC0_le_lcC1 : lcC0 ≤ lcC1 := le_trans (le_max_left _ _) (le_max_right _ _)

theorem le_lcC1 : 68 ≤ lcC1 := le_trans (le_max_right _ _) (le_max_right _ _)

/-- The trivial output of `thm:large-component` (used below the least threshold constant). -/
def lcNil : LargeCompOut := ([], [], [], [], [])

open Classical in
/-- **The algorithm of `thm:large-component`** with `c₀ = lcC0` and threshold constant `C`
(`T_cl = p^{C d}`), for `C ≥ lcC1`. -/
noncomputable def lcAlg (C : ℕ) : LargeCompInst → LargeCompOut :=
  if h : lcC1 ≤ C then
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec GroupIso.MatrixGroup.thm_large_component lcC0 le_rfl) C
        (le_trans lcC1Thm_le h))
  else fun _ => lcNil

/-- **The lifts of generators of `D`** (item 3 of `thm:large-component`) in the joint matrix
group on `V_0 ⊕ V_1 ⊕ V_2`. -/
noncomputable def dG (C : ℕ) (I : QTMTInst) : List FMat := (lcAlg C (jLC I)).2.2.1

/-- The offset of the argument `k` in `V_0 ⊕ V_1 ⊕ V_2`. -/
def offJ (I : QTMTInst) (k : ℕ) : ℕ := [0, I.d 0, I.d 0 + I.d 1].getD k 0

/-- The `n × n` block of a listed matrix at the offset `o`. -/
def blkG (n o : ℕ) (M : FMat) : FMat :=
  (List.range n).map fun a => (List.range n).map fun b => [elt M (o + a) (o + b)]

/-- The diagonal block of a joint matrix on the argument `k`. -/
def blkJ (I : QTMTInst) (k : ℕ) (M : FMat) : FMat := blkG (I.d k) (offJ I k) M

/-- The three diagonal blocks of a joint matrix. -/
def blks (I : QTMTInst) (M : FMat) : List FMat := [blkJ I 0 M, blkJ I 1 M, blkJ I 2 M]

/-! ### The invariant pairings and the pairing submodule -/

/-- The shape of `V_j ⊗ V_l` (coordinates `a_j d_l + a_l`). -/
def pairShape (j l : ℕ) : List (List (ℕ × Bool × ℕ)) := [[(j, false, 0), (l, false, 0)]]

/-- The Kronecker product of the blocks of a joint matrix on `V_j` and `V_l`. -/
noncomputable def kronJ (I : QTMTInst) (j l : ℕ) (M : FMat) : FMat :=
  tensorMatP I.field.p (I.d j * I.d l) I.dims (blks I M) [] (pairShape j l)

/-- `K - 1` for a listed `n × n` matrix `K` over `F_p`. -/
def subId (p n : ℕ) (K : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c =>
    [md p (elt K r c + (p - if r == c then 1 else 0))]

/-- The rows of the system `(K_δ - 1) η = 0` over the generators `δ` of `D`. -/
noncomputable def bRows (C : ℕ) (I : QTMTInst) (j l : ℕ) : FMat :=
  (dG C I).flatMap fun M => subId I.field.p (I.d j * I.d l) (kronJ I j l M)

/-- **A basis of the invariant pairings** `B = (V_j ⊗ V_l)^D` (`tensor:pairing-map-its-parameters`). -/
noncomputable def bSp (C : ℕ) (I : QTMTInst) (j l : ℕ) : List FVec :=
  FpLA.kernel I.field.p (bRows C I j l).length (I.d j * I.d l) (bRows C I j l)

/-- The first of the two other positions `j < l` of a position `i < 3`. -/
def othJ (i : ℕ) : ℕ := if i = 0 then 1 else 0

/-- The second of the two other positions `j < l` of a position `i < 3`. -/
def othL (i : ℕ) : ℕ := if i = 2 then 1 else 2

/-- The dimension `d_0 d_1 d_2` of `Z`. -/
def zDim (I : QTMTInst) : ℕ := I.d 0 * I.d 1 * I.d 2

/-- **The insertion** `κ_i(e_a ⊗ η)` of the unit vector `e_a` of `V_i` and of `η ∈ V_j ⊗ V_l`
(coordinates `a_j d_l + a_l`) in `Z` (Definition `tensor:pairing-submodule`), in the Kronecker coordinates `z = (a_0 n_1 + a_1) n_2 + a_2` of `Z` of dimension
`D = n_0 n_1 n_2`: the coordinate `z` is the coordinate of `η` at the other two digits of `z` if
the digit `a_i` of `z` is `a`, and `0` otherwise. -/
def insG (i D n1 n2 a : ℕ) (η : FVec) : FVec :=
  match i with
  | 0 => (List.range D).map fun z =>
      if z / (n1 * n2) == a then [vel η (z % (n1 * n2))] else [0]
  | 1 => (List.range D).map fun z =>
      if z / n2 % n1 == a then [vel η (z / (n1 * n2) * n2 + z % n2)] else [0]
  | _ => (List.range D).map fun z => if z % n2 == a then [vel η (z / n2)] else [0]

/-- The insertion `κ_i(e_a ⊗ η)` in `Z = V_0 ⊗ V_1 ⊗ V_2`. -/
def insV (I : QTMTInst) (i a : ℕ) (η : FVec) : FVec := insG i (zDim I) (I.d 1) (I.d 2) a η

/-- The insertions `κ_i(e_a ⊗ η)` for the unit vectors `e_a` of `V_i` and the listed basis of
`B_i = (V_j ⊗ V_l)^D`. -/
noncomputable def jPart (C : ℕ) (I : QTMTInst) (i : ℕ) : List FVec :=
  (bSp C I (othJ i) (othL i)).flatMap fun η => (List.range (I.d i)).map fun a => insV I i a η

/-- **A spanning list of the pairing submodule** `J(Z) = Σ_i κ_i(V_i ⊗ B_i)` (`tensor:pairing-map-its-parameters`). -/
noncomputable def jBasis (C : ℕ) (I : QTMTInst) : List FVec :=
  jPart C I 0 ++ jPart C I 1 ++ jPart C I 2

/-! ### The change of origin -/

/-- The data `(ρ_s, ρ_s⁻¹, c_s)` of the generator `s`. -/
def gData (I : QTMTInst) (s : ℕ) : QData := (qGenData I).getD s ([], [], [])

/-- The matrix of the generator `s` on `Z`, from its data. -/
noncomputable def lZ (I : QTMTInst) (s : ℕ) : FMat :=
  tensorMatP I.field.p I.x.length I.dims (gData I s).1 (gData I s).2.1
    (Deg2.Alg2.FpA.shapeT I.shape)

/-- The entry `(s, z; c)` of the system: the coefficient of the unknown `c` in the coordinate `z`
of `(ρ_s - 1) b - Σ_t λ_{s,t} J_t`, for the unknowns `b` (the first `D` coordinates) and
`λ_{s', t}` (the coordinate `D + s' nJ + t`). -/
def sysEnt (p D nJ : ℕ) (Ls : FMat) (Jb : List FVec) (s z c : ℕ) : FElt :=
  if c < D then [md p (elt Ls z c + (p - if z == c then 1 else 0))]
  else if (c - D) / nJ == s then [md p (p - md p (vel (Jb.getD ((c - D) % nJ) []) z))] else [0]

/-- The row `(s, z)` of the system, with `G` generators. -/
def sysRow (p D nJ G : ℕ) (Ls : FMat) (Jb : List FVec) (s z : ℕ) : FVec :=
  (List.range (D + G * nJ)).map fun c => sysEnt p D nJ Ls Jb s z c

/-- The rows `(s, z)`, `z < D`, of the system for the generator `s`. -/
noncomputable def sysBlk (C : ℕ) (I : QTMTInst) (s : ℕ) : FMat :=
  (List.range I.x.length).map fun z =>
    sysRow I.field.p I.x.length (jBasis C I).length I.gens.length (lZ I s) (jBasis C I) s z

/-- The matrix of the system of Step G6. -/
noncomputable def sysMat (C : ℕ) (I : QTMTInst) : FMat :=
  (List.range I.gens.length).flatMap (sysBlk C I)

/-- The rows of the right-hand side for the translation `c_s` of one generator. -/
def rhsG (p D : ℕ) (cs : FVec) : FVec := (List.range D).map fun z => [md p (vel cs z)]

/-- The right-hand side of the system of Step G6: the listed translations. -/
def sysRhs (I : QTMTInst) : FVec :=
  (List.range I.gens.length).flatMap fun s => rhsG I.field.p I.x.length (I.c.getD s [])

/-- All listed vectors are zero modulo `p`. -/
def allZero (c : List FVec) (p : ℕ) : Bool := c.all fun v => v.all fun e => e.headD 0 % p == 0

/-- All listed translations are zero. -/
def zeroC (I : QTMTInst) : Bool := allZero I.c I.field.p

/-- The zero vector of `Z`. -/
def zeroZ (I : QTMTInst) : FVec := (List.range I.x.length).map fun _ => [0]

/-- **The change of origin `b` of Step G6** (`tensor:G6`, `tensor:change-origin-h`): a solution of
`(ρ_s - 1) b - c_s ∈ J(Z)` for all listed generators `s`; `b = 0` when `c = 0` or when the system
has no solution. -/
noncomputable def bVec (C : ℕ) (I : QTMTInst) : FVec :=
  if zeroC I then zeroZ I else
    (FpLA.solve I.field.p (I.gens.length * I.x.length)
      (I.x.length + I.gens.length * (jBasis C I).length) (sysMat C I) (sysRhs I)).elim
      (zeroZ I) fun u => u.take I.x.length

/-- **The translated comparison** `(tensor:origin-update)` for a change of origin `b`: the
translations `c_s^b = c_s + b - ρ_s(b)` (computed as `α_s(-b) + b`), source `x + b`, target
`y + b`, and `N := Z`; everything else is unchanged. -/
noncomputable def tInst (I : QTMTInst) (b : FVec) : QTMTInst :=
  { I with
    N := (List.range I.x.length).map (unitV I.x.length)
    c := (List.range I.gens.length).map fun s =>
      affSub (parQ I) (gData I s) (vecNegP I.field.p I.x.length b)
        (vecNegP I.field.p I.x.length b)
    x := vecAddP I.field.p I.x.length I.x b
    y := vecAddP I.field.p I.x.length I.y b }

/-- **The comparison after Step G6** for the threshold constant `C`. -/
noncomputable def tCall (C : ℕ) (f : CallSt) : CallSt := (tInst f.1 (bVec C f.1), f.2)

end GroupIso.W9Deep
