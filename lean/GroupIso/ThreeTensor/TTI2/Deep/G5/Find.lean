import GroupIso.ThreeTensor.TTI2.Deep.G5.Orbit
import GroupIso.MatrixGroup.LC.LocalAlg
import GroupIso.MatrixGroup.LC.Steps
import GroupIso.Cited.Structural.JZP11

/-!
# Step G5: repeated copies of a large natural module

Step G5 of Algorithm `tensor:algorithm` (`tensor:G5`): "If Theorem `thm:large-component`
presents a current argument as `A_k = B ⊗_K K^m` with `m > 1` copies of a large natural module
`B`, take `L = B ⊗_K W`, where `W` is spanned by the first `⌊m/2⌋` coordinate vectors", with the
large classical components of `tensor:the-group-reductions` (`|S/Z(S)| > T_cl = p^{C_* d}`, `d` the stored
original dimension).

On the calls reaching Step G5 every argument is irreducible and has no permuted decomposition
(Steps G1 and G4), so the flag of `thm:group-1` on `V_k` has a single block, `V_k` itself
(`W5Deep.flagA` on `W5Deep.matK`), and its block group is the image of `H` on `V_k`. Item 1 of
`thm:large-component` for this block (the local step `LC.locStep` of the proof of
`thm:large-component`, `app:matrix-components`, `thm:large-component`) gives, for an unbounded block, a normal
quasisimple subgroup `S` of the image of `H` with explicit coordinates `V_k ≅ X^{⊕ m}`, `X` a
standard module for `S`; the classical test (item 4, `LC.classical_coords`) decides whether `X` is
the natural module of a classical group; and the size test reads `|S/Z(S)|` (`LC.locOrd`,
`thm:large-component`) and compares it with `T_cl = p^{C d}`. These are the data of
`thm:large-component` for the block `V_k`: the local component of a block depends only on the
action on the block, and a local classical component with `|S/Z(S)| > T_cl` is the image of a
selected factor of `D` with the same central quotient (item 3, `LargeCompSpec.item3.covers`, and
`LC.centralQuotCard_factor`), so `V_k ≅ X^{⊕ m}` with `m > 1` copies of a large natural module
exactly when these tests pass (`W6Deep.test5_iff`, `TTI2/Deep/G5/Faithful.lean`).

* `blkA`, `layA`, `ordA`, `homA`, `liftA`, `clsA`, `c0`: the sub-algorithms of
  `thm:large-component` and its constant `c₀` (as in the proof of
  `MatrixGroup.thm_large_component`).
* `jK I k`: the instance of `thm:large-component` for the action of `H` on `V_k`; `locK I k`: its
  local output for the block `V_k`; `wK I k`: the coordinates `V_k ≅ X^{⊕ m}` (`m` lists of
  `dim X` vectors); `clsK I k`: the classical test; `ordK I k`: `|S/Z(S)|`.
* `subL5 I k`: a basis of the sum of the first `⌊m/2⌋` copies of `X` (`tensor:G5`).

The paper splits `A_k = B ⊗_K K^m`; the call lists `V_k = A_k^*`, and the coordinates of `V_k` are
those of the dual natural module, which is again natural for the classical group (in the dual
basis), so the copies of `V_k` are used, as in Step G4 (`TTI2/Deep/G4/Find.lean`).
-/

namespace GroupIso.W6Deep

open Turing.MultiTapeTM
open GroupIso.MatrixGroup (MatGrpInst FlagOut LargeCompInst LocalOut CoordOut LayerOut
  HomogInst HomogOut)
open GroupIso.MatrixGroup.LC (BlockOut)
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.W5Deep (matK flagA)

/-! ### The sub-algorithms of `thm:large-component` -/

/-- The block data (`LC.block_action`). -/
noncomputable def blkA : LargeCompInst × ℕ → BlockOut :=
  Classical.choose GroupIso.MatrixGroup.LC.block_action

/-- The components of a layer (`app:matrix-layer`). -/
noncomputable def layA : MatGrpInst → LayerOut :=
  Classical.choose GroupIso.MatrixGroup.app_matrix_layer

/-- The order of a permutation group (`GroupIso.Cited.sims71_order`). -/
noncomputable def ordA : GroupIso.PermGrp → ℕ := Classical.choose GroupIso.Cited.sims71_order

/-- The homogeneous coordinates (`app:matrix-homogeneous`). -/
noncomputable def homA : HomogInst → HomogOut :=
  Classical.choose GroupIso.MatrixGroup.app_matrix_homogeneous

/-- The lifts of generators (`LC.lift_gens`). -/
noncomputable def liftA : ((LargeCompInst × ℕ) × BlockOut) × List GroupIso.FMat →
    List GroupIso.FMat :=
  Classical.choose GroupIso.MatrixGroup.LC.lift_gens

/-- The constant `c₀` of `thm:large-component` (the bounded/unbounded dichotomy, `matrix:step-2-large-local-components-diagonal-links`), large enough for the local structure (`GroupIso.Cited.jzp11_largePrimitive`) and the
natural coordinates (`LC.classical_coords`). -/
noncomputable def c0 : ℕ :=
  max (Classical.choose GroupIso.Cited.jzp11_largePrimitive)
    (max 11 (Classical.choose GroupIso.MatrixGroup.LC.classical_coords))

theorem c0_ge_coords : Classical.choose GroupIso.MatrixGroup.LC.classical_coords ≤ c0 :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- The natural coordinates of a classical local component (`LC.classical_coords`, item 4 of
`thm:large-component`); `none` exactly when the local component is not classical. -/
noncomputable def clsA : (LargeCompInst × List LocalOut) × ℕ → CoordOut :=
  Classical.choose (Classical.choose_spec GroupIso.MatrixGroup.LC.classical_coords c0 c0_ge_coords)

/-! ### The local data of an argument -/

/-- The instance of `thm:large-component` for the action of `H` on `V_k`, with the flag of
`thm:group-1`. -/
noncomputable def jK (I : QTMTInst) (k : ℕ) : LargeCompInst := ⟨matK I k, flagA (matK I k)⟩

/-- **The local output for the block `V_k`** (item 1 of `thm:large-component`): for an unbounded
block, lifts of the local quasisimple component `S` and coordinates `V_k ≅ X^{⊕ m}`. -/
noncomputable def locK (I : QTMTInst) (k : ℕ) : LocalOut :=
  GroupIso.MatrixGroup.LC.locStep blkA layA ordA homA liftA c0 (jK I k, 0)

/-- The coordinates `V_k ≅ X^{⊕ m}`: `m` lists of `dim X` vectors (empty for a bounded block). -/
noncomputable def wK (I : QTMTInst) (k : ℕ) : List (List FVec) := (locK I k).elim [] Prod.snd

/-- **The classical test**: the standard module `X` is the natural module of a classical group
(item 4 of `thm:large-component`). -/
noncomputable def clsK (I : QTMTInst) (k : ℕ) : Bool := (clsA ((jK I k, [locK I k]), 0)).isSome

/-- **The order `|S/Z(S)|`** of the central quotient of the local component (`thm:large-component`). -/
noncomputable def ordK (I : QTMTInst) (k : ℕ) : ℕ :=
  GroupIso.MatrixGroup.LC.locOrd blkA layA ordA (jK I k, 0)

/-- **The balanced subspace of Step G5** (`tensor:G5`): a basis of the sum of the first
`⌊m/2⌋` copies of `X` in the coordinates `V_k ≅ X^{⊕ m}`. -/
noncomputable def subL5 (I : QTMTInst) (k : ℕ) : List FVec :=
  FpLA.spanBasis I.field.p (I.d k) ((wK I k).take ((wK I k).length / 2)).flatten

/-- The dimension test of a balanced split of a space of dimension `d` along a subspace of
dimension `l`: `0 < l`, and both `l` and `d - l` are at most `2d/3`. -/
def dimOK (d l : ℕ) : Bool :=
  decide (0 < l) && decide (3 * l ≤ 2 * d) && decide (3 * (d - l) ≤ 2 * d)

/-- **The test of Step G5 for the argument `k`** with the threshold constant `C`: the local
component is classical, `|S/Z(S)| > T_cl = p^{C d}` with `d` the stored original dimension, there
are `m ≥ 2` copies of `X`, the subspace `L` has the dimensions of a balanced split, and the orbit
search lists at most `budget` representatives. (The last two tests hold whenever the first three
do, by `tensor:balanced-subspace`: `dim L = ⌊m/2⌋ dim X` with
`dim V_k = m dim X`, and `|H · L| ≤ p^{f m²} ≤ p^{f a m} = p^{dim V_k} ≤ budget`, where `f` is the
degree of the defining field and `a > m` the natural dimension of the large component. Testing
them makes the plan correct without these structural facts.) -/
noncomputable def test5 (C : ℕ) (f : CallSt) (k : ℕ) : Bool :=
  clsK f.1 k && decide (pOf f ^ (C * origDim f) < ordK f.1 k) && decide (2 ≤ (wK f.1 k).length) &&
    dimOK (f.1.d k) (subL5 f.1 k).length &&
    decide ((orbL5 f.1 k (subL5 f.1 k)).length ≤ f.1.budget)

/-- **The argument split by Step G5**: the first argument passing the test. -/
noncomputable def findK5 (C : ℕ) (f : CallSt) : Option ℕ :=
  if test5 C f 0 then some 0 else if test5 C f 1 then some 1 else if test5 C f 2 then some 2
  else none

theorem findK5_spec {C : ℕ} {f : CallSt} {k : ℕ} (h : findK5 C f = some k) :
    k < 3 ∧ test5 C f k = true := by
  unfold findK5 at h
  split_ifs at h with h0 h1 h2
  · cases h; exact ⟨by norm_num, h0⟩
  · cases h; exact ⟨by norm_num, h1⟩
  · cases h; exact ⟨by norm_num, h2⟩

theorem test5_dims {C : ℕ} {f : CallSt} {k : ℕ} (h : test5 C f k = true) :
    0 < (subL5 f.1 k).length ∧ (subL5 f.1 k).length < f.1.d k ∧
      3 * (subL5 f.1 k).length ≤ 2 * f.1.d k ∧
      3 * (f.1.d k - (subL5 f.1 k).length) ≤ 2 * f.1.d k ∧ 0 < f.1.d k := by
  simp only [test5, dimOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, ⟨h1, h2⟩, h3⟩, -⟩ := h
  refine ⟨h1, ?_, h2, h3, ?_⟩ <;> omega

theorem test5_orbit {C : ℕ} {f : CallSt} {k : ℕ} (h : test5 C f k = true) :
    (orbL5 f.1 k (subL5 f.1 k)).length ≤ f.1.budget := by
  simp only [test5, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end GroupIso.W6Deep
