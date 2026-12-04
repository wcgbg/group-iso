import GroupIso.MatrixGroup.AltDom.Steps
import GroupIso.MatrixGroup.LC.LocalBlkAlg
import GroupIso.GroupIsoSec.ModuleTransport.ListMat
import GroupIso.MatrixGroup.AltReal.Defs

/-!
# `thm:alternating-dominant-actions`, item 2: the algorithm of the alternating actions

`thm:alternating-dominant-actions`, proof `thm:alternating-dominant-actions`. The list-level algorithm of
`W3AltDom.alternating_actions`, with the block action `ba` (`LC.block_action`), a point
transporter `tr` (`Cited.sims71_transporter`) and the realisation `rz`
(`app:matrix-alternating-realization`) as parameters.

* **Orbits and transversals** (`thm:alternating-dominant-actions`). `H` acts on `F_p^d ⊔ blocks` (`W3Local.stabGrp`);
  the transporter from the point of block `r` to the point of block `s` decides whether the blocks
  lie in one orbit (`sameOrb`) and gives a word, evaluated on the generators of `H` (`trMat`). The
  representative of the orbit of `s` is its first block (`repOf`).
* **Transported coordinates** (`thm:alternating-dominant-actions`). The basis `W3Local.basL` of the
  representative `r`, moved by the transversal element to the block `s` (`basOf`).
* **The realisation** (`thm:alternating-dominant-actions`). For the representative `r`, the matrices on the block
  `U_r/L_r` (in the transported basis) of the lifts of every block `s'` of the orbit (moved back to
  `r` by the transversal) and of the generators `g` between the blocks `s'` and `g s'`
  (`chunk`, `blkMat2`), and the matrices of the local component of `r`, form the instance
  `realInst` of `app:matrix-alternating-realization`.
* **Block data** (`thm:alternating-dominant-actions`): `blockOutR`, read off the realisation of the representative.
* **The assembled matrices** (`thm:alternating-dominant-actions`): the generator `g_j` maps the auxiliary copy of
  block `s` to that of `g_j s` by `perm(π_c) ⊗ μ_c`, where `c` is the listed element of the
  representative's block group for `(g_j, s)` (`entryL`, `rMatL`).
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open LCLinks (matOpsF normF)

/-! ### Two-basis block matrices -/

/-- The matrix, from the basis `bas1` to the basis `bas2` modulo `span Lsp`, of a listed matrix:
column `k` holds the coordinates of `M bas1_k` in `bas2` modulo `span Lsp`. -/
def blkMat2 (p d : ℕ) (bas1 bas2 Lsp : List FVec) (M : FMat) : FMat :=
  (List.range bas2.length).map fun l => (List.range bas1.length).map fun k =>
    [velt (Alg.coefs p d Lsp bas2 (mulVecF p d M (bas1.getD k []))) l]

/-! ### Orbits and transversals -/

section Orbits

variable (tr : PermGrp × ℕ × ℕ → TransOut × SLP) (J : AltDomInst)

/-- The point of block `s` in `F_p^d ⊔ blocks`. -/
def bpt (s : ℕ) : ℕ := (allVecs J.base.base.p J.base.base.d J.base.base.budget).length + s

/-- The transporter from the point of block `r` to that of block `s`. -/
def trAns (r s : ℕ) : TransOut × SLP := tr (stabGrp J.base, bpt J r, bpt J s)

/-- The blocks `r` and `s` lie in one orbit of `H`. -/
def sameOrb (r s : ℕ) : Bool := (trAns tr J r s).1.isSome

/-- The transversal matrix from block `r` to block `s`: the transporter's word, evaluated on the
generators of `H`. -/
def trMat (r s : ℕ) : FMat :=
  normF J.base.base.p J.base.base.d
    ((matOpsF.evalL (J.base.base.p, J.base.base.d) J.base.base.gens (trAns tr J r s).2).getD 0 [])

/-- The representative of the orbit of block `s`: its first block. -/
def repOf (s : ℕ) : ℕ :=
  ((List.range (FlagOut.t J.base.flag)).find? fun r => sameOrb tr J r s).getD s

/-- The basis of `U_s` modulo `L_s`: the basis of the representative `r`, moved by the transversal
matrix from `r` to `s`. -/
def basOfR (r s : ℕ) : List FVec :=
  (basL J.base.base.p J.base.base.d J.base.flag r).map
    (mulVecF J.base.base.p J.base.base.d (trMat tr J r s))

end Orbits

/-! ### The realisation of a representative -/

section Real

variable (ba : LargeCompInst × ℕ → LC.BlockOut) (tr : PermGrp × ℕ × ℕ → TransOut × SLP)
  (J : AltDomInst)

/-- The image block of `s` under a listed matrix. -/
def imgB (M : FMat) (s : ℕ) : ℕ := blkImgL J.base.base.p J.base.base.d J.base.flag M s

/-- The listed matrices of the representative's block group contributed by the block `s'` of the
orbit of `r`: the lifts of `s'` and the generators from `s'` to their image blocks, all on the
transported bases. Empty outside the orbit. -/
def chunk (r s' : ℕ) : List FMat :=
  if sameOrb tr J r s' then
    (ba (J.base, s')).2.1.map (fun M => blkMat2 J.base.base.p J.base.base.d (basOfR tr J r s')
        (basOfR tr J r s') (lSpanL J.base.flag s') M) ++
      J.base.base.gens.map (fun M => blkMat2 J.base.base.p J.base.base.d (basOfR tr J r s')
        (basOfR tr J r (imgB J M s')) (lSpanL J.base.flag (imgB J M s')) M)
  else []

/-- The generators of the representative's block group. -/
def realGens (r : ℕ) : List FMat :=
  ((List.range (FlagOut.t J.base.flag)).map (chunk ba tr J r)).flatten

/-- The listed generators of the local component of block `r`. -/
def locGens (r : ℕ) : List FMat := ((J.comp.1.getD r none).map Prod.fst).getD []

/-- The instance of `app:matrix-alternating-realization` for the representative `r`. -/
def realInst (r : ℕ) : AltRealInst :=
  ⟨⟨J.base.base.p, (basL J.base.base.p J.base.base.d J.base.flag r).length, realGens ba tr J r,
      J.base.base.budget⟩,
    (locGens J r).map (blkMat2 J.base.base.p J.base.base.d (basOfR tr J r r) (basOfR tr J r r)
      (lSpanL J.base.flag r))⟩

/-- The offset of the chunk of block `s` in `realGens`. -/
def chunkOff (r s : ℕ) : ℕ := (((List.range s).map (chunk ba tr J r)).flatten).length

end Real

/-! ### Block data -/

section Data

variable (ba : LargeCompInst × ℕ → LC.BlockOut) (tr : PermGrp × ℕ × ℕ → TransOut × SLP)
  (rz : AltRealInst → AltRealOut) (J : AltDomInst)

/-- The `d × am` matrix of `ε_s = lift_s ∘ ε_r`: column `q` is the combination of the transported
basis with the `q`-th column of the representative's `ε`. -/
def ambMat (p d : ℕ) (bas : List FVec) (n N : ℕ) (E : FMat) : FMat :=
  colsMatR d ((List.range N).map fun q =>
    combo p d ((List.range n).map fun k => [velt (E.getD k []) q]) bas)

/-- The data of the alternating block `s`, from the realisation of the representative `r`. -/
def blockOutR (r s : ℕ) : AltBlockOut :=
  let o := rz (realInst ba tr J r)
  (o.1, o.2.1, ambMat J.base.base.p J.base.base.d (basOfR tr J r s)
      (basL J.base.base.p J.base.base.d J.base.flag r).length (o.1 * o.2.1) o.2.2.2.1,
    (ba (J.base, s)).2.1,
    (o.2.2.2.2.1.drop (chunkOff ba tr J r s)).take (ba (J.base, s)).2.1.length,
    (o.2.2.2.2.2.drop (chunkOff ba tr J r s)).take (ba (J.base, s)).2.1.length)

/-- The alternating blocks and their data. -/
def altList (bits : List Bool) : List (Option AltBlockOut) :=
  (List.range (FlagOut.t J.base.flag)).map fun s =>
    if bits.getD s false then some (blockOutR ba tr rz J (repOf tr J s) s) else none

end Data

/-! ### The assembled matrices -/

section Assemble

/-- The size `dim A_s` of the auxiliary space of block `s`. -/
def szA (alt : List (Option AltBlockOut)) (s : ℕ) : ℕ :=
  match alt.getD s none with
  | none => 0
  | some b => b.1 * b.2.1

/-- The number of letters `a_s` of block `s`. -/
def aA (alt : List (Option AltBlockOut)) (s : ℕ) : ℕ :=
  match alt.getD s none with
  | none => 0
  | some b => b.1

/-- A listed permutation of `Fin a`, replaced by the identity when it is not one. -/
def fixPerm (a : ℕ) (l : List ℕ) : List ℕ := if isPerm a l then l else List.range a

/-- The multiplicity `m_s` of block `s`. -/
def mA (alt : List (Option AltBlockOut)) (s : ℕ) : ℕ :=
  match alt.getD s none with
  | none => 0
  | some b => b.2.1

/-- The offset of block `s` in `⊕ A_s`, as a fold. -/
def offA (alt : List (Option AltBlockOut)) (s : ℕ) : ℕ :=
  (List.range s).foldl (fun acc s' => acc + szA alt s') 0

/-- The index `i` lies in the auxiliary space of block `s`. -/
def inBlk (alt : List (Option AltBlockOut)) (s i : ℕ) : Bool :=
  decide (offA alt s ≤ i) && decide (i < offA alt s + szA alt s)

/-- The block whose auxiliary space contains the index `i`. -/
def ownerA (alt : List (Option AltBlockOut)) (t i : ℕ) : Option ℕ :=
  (List.range t).find? fun s => inBlk alt s i

/-- The entry `(i, i')` of the matrix mapping the copy of block `s` to that of `τ s` by
`perm(σ_s) ⊗ μ_s`, with `σ_s` given by an image list `pis s` (the identity if it does not list a
permutation of the `a_s` letters) and `μ_s` by a listed matrix `mus s`. -/
def entryL (p : ℕ) (alt : List (Option AltBlockOut)) (t : ℕ) (τ : ℕ → ℕ) (pis : ℕ → List ℕ)
    (mus : ℕ → FMat) (i i' : ℕ) : FElt :=
  match ownerA alt t i' with
  | none => [0]
  | some s =>
    if inBlk alt (τ s) i = true ∧
        (i - offA alt (τ s)) / mA alt s =
          (fixPerm (aA alt s) (pis s)).getD ((i' - offA alt s) / mA alt s) 0 then
      [velt ((mus s).getD ((i - offA alt (τ s)) % mA alt s) []) ((i' - offA alt s) % mA alt s)
        % max p 1]
    else [0]

/-- The matrix of total size `T` with entries `entryL`. -/
def rMatL (p : ℕ) (alt : List (Option AltBlockOut)) (t T : ℕ) (τ : ℕ → ℕ) (pis : ℕ → List ℕ)
    (mus : ℕ → FMat) : FMat :=
  (List.range T).map fun i => (List.range T).map fun i' => entryL p alt t τ pis mus i i'

variable (ba : LargeCompInst × ℕ → LC.BlockOut) (tr : PermGrp × ℕ × ℕ → TransOut × SLP)
  (rz : AltRealInst → AltRealOut) (J : AltDomInst)

/-- The index in `realGens` of the element for the generator `j` from block `s`. -/
def cIdx (r s j : ℕ) : ℕ := chunkOff ba tr J r s + (ba (J.base, s)).2.1.length + j

/-- The letter permutation listed for the generator `j` from block `s`. -/
def piC (j s : ℕ) : List ℕ :=
  (rz (realInst ba tr J (repOf tr J s))).2.2.2.2.1.getD (cIdx ba tr J (repOf tr J s) s j) []

/-- The multiplicity matrix listed for the generator `j` from block `s` (the identity when the
list is too short). -/
def muC (j s : ℕ) : FMat :=
  if cIdx ba tr J (repOf tr J s) s j < (rz (realInst ba tr J (repOf tr J s))).2.2.2.2.2.length then
    (rz (realInst ba tr J (repOf tr J s))).2.2.2.2.2.getD (cIdx ba tr J (repOf tr J s) s j) []
  else idMatL (rz (realInst ba tr J (repOf tr J s))).2.1

/-- The matrix of the generator `j` on `⊕ A_s`. -/
def genMat (alt : List (Option AltBlockOut)) (j : ℕ) : FMat :=
  rMatL J.base.base.p alt (FlagOut.t J.base.flag) (offA alt alt.length)
    (imgB J (J.base.base.gens.getD j [])) (piC ba tr rz J j) (muC ba tr rz J j)

/-- **The algorithm of the alternating actions.** -/
def actAlg (x : AltDomInst × List Bool) : List (Option AltBlockOut) × List FMat :=
  (altList ba tr rz x.1 x.2,
    (List.range x.1.base.base.gens.length).map (genMat ba tr rz x.1 (altList ba tr rz x.1 x.2)))

end Assemble

end GroupIso.W4AltDom
