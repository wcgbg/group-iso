import GroupIso.Deg2.Alg.Main
import GroupIso.ThreeTensor.Alg.Interface
import GroupIso.Deg2.Alg.BridgePolyTime
import GroupIso.Deg2.Alg.BridgeCore

/-!
# The recursion template with three positions and the local step of `thm:deg3`

`transport:tree-general` and `thm:deg3` (proof of `thm:deg3`). The proof of
`thm:deg3` runs the template of `rewrite:common-algorithm` with three positions and supplies its
local step on the data `ThreeTensor.Alg.LocInst` (the statement `ThreeTensor.Alg.deg3_recursion`).
`Alg.recursion_template` is that template for any number of positions, with local steps at the
level of call states (`LocalOK`). This file connects the two:

* `deg3_local_bridge`: from a local step on `LocInst`, a local step on call states with three
  positions. At a prepared call with `b ≤ b₀` it assembles a valid `LocInst` in the caller's
  presentation (`W3Bridge.locOf`: the kernel `R₀`, the normal classical core `H_D`, a transversal,
  the cover `Ĥ = H_D` and the natural modules), runs the local step, and returns its answer or its
  fibre with the bookkeeping of the call (including the stored original dimension `d`). Proved
  (`Deg2/Alg/Bridge*.lean`) from the steps `W3Bridge.normal_core`
  (`transport:joint-core` with `D ⊴ J`) and `W3Bridge.natural_modules` (the natural coordinates of
  `thm:large-component`(1),(4)).
  It is stated for every threshold constant `C_*` above a universal constant (the paper fixes
  `C_*` sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`), and proved from
  `deg3_local_bridge_of`.
* `deg3_local_bridge_large`: the same statement under its wave-4 name.
* `deg3_recursion_of_template`: the statement of `ThreeTensor.Alg.deg3_recursion`, from
  `recursion_template 3` and `deg3_local_bridge_large`.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- **The local step of the cubic template from a normal classical core** (the body of
`deg3_local_bridge`, `thm:deg3`): given a polynomial-time local step on the data of
`thm:deg3` and a polynomial-time computation of a normal classical core (`W3Bridge.NormalCore`,
the specification of `W3Bridge.normal_core`) for the parameters `b₀, c, C_*, κ, c_stab`, there is
a local step for `rewrite:common-algorithm` with three positions. -/
theorem deg3_local_bridge_of {b0 cst Cstar kap cstab : ℕ} {ng : CallSt → List (List ℕ)}
    (hngPT : ComputableInPolyTime ng encCallSt encPermLs)
    (hng : ∀ R : RootPar, R.r = 3 → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar →
      R.Bounds → ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 →
        W3Bridge.NormalCore R b0 cst f (ng f))
    (loc : ThreeTensor.Alg.LocInst → ThreeTensor.Alg.LocOut)
    (hloc : ThreeTensor.Alg.LocalStepOK loc) :
    ∃ locF : CallSt → Option (List ℕ × CallSt) × TransOut,
      LocalOK 3 b0 cst Cstar kap cstab locF := by
  obtain ⟨hlocPT, hlocS⟩ := hloc
  obtain ⟨cr, hcrPT, hcr⟩ := R4.coset_reps
  obtain ⟨nm, hnmPT, hnm⟩ := W3Bridge.natural_modules
  obtain ⟨pws, hpwsPT, hpws⟩ := Cited.sims71_pointwiseStabilizer
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsgPT' : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  refine ⟨W3Bridge.bridgeF (W3Bridge.locOf ng cr nm pws b0 cst cstab) loc memb sg,
    W3Bridge.bridgeF_polyTime (W3Bridge.locOf_polyTime b0 cst cstab hngPT hcrPT hnmPT hpwsPT)
      hlocPT hmembPT hsgPT', fun R hR hk hc hs _ hB f hf hp hb _ => ?_⟩
  subst hc
  have hngf := hng R hR hk rfl hs hB f hf hp hb
  obtain ⟨hgDp, hgDle⟩ := W3Bridge.jointGens_facts hf hngf.joint
  exact W3Bridge.bridgeF_spec (fun m gens gK N h1 h2 h3 h4 => hcr m gens gK N h1 h2 h3 h4)
    (fun G A hG hA => hpws G A hG hA) (fun G σ hG hσ => hmemb G σ hG hσ)
    (fun m gs h => hsgS ⟨m, gs⟩ h) hlocS hR hB hf hngf
    (hnm R (by omega) f (ng f) hf hgDp hgDle hngf.joint.core)

/-- **The local step of the cubic template on call states** (`thm:deg3`, the local
step of the proof of `thm:deg3`; `transport:joint-core` at `transport:joint-core` and step R4(a) at
`rewrite:step-local`; the fibre convention of `transport:tree-general`, and of the local
step, `tensor:one-remaining-fibre` and `tensor:cost-and-data-size`). Given a polynomial-time local step on the data of `thm:deg3`
(`ThreeTensor.Alg.LocalStepOK`), there is a local step for `rewrite:common-algorithm` with three
positions (`LocalOK 3`). At a prepared call (`Prepared`, with `transport:hereditary` from `Pre`)
with `b ≤ b₀` it builds the local call `W3Bridge.locOf`, whose validity is
`W3Bridge.locOf_valid`:

* the kernel `R₀ = ker θ` of the action on the factor modules (`R4b.kerGens`, by
  `Cited.sims71_pointwiseStabilizer`);
* generators of the full preimage `H_D ⊴ H` of a normal classical subgroup `D × 1 ⊴ J` of index
  `p^{O(d)}`, the selection of R2 being recomputed with `T_cl = p^{C_* d}` from the stored `d`
  (`W3Bridge.normal_core`);
* a transversal of `H_D` in `H` (`R4.coset_reps`);
* the cover `Ĥ = H_D` and the natural modules of `D` on the active factors (step
  `W3Bridge.natural_modules`; the kernel of `Ĥ` on the natural modules lies in `R₀`).

The answer of the local step is returned with its stabilizer generators reduced to a succinct
generating set (`Cited.sims71_succinctGens`). A fibre (same argument spaces, tensor module and
`P`, the restricted representations, `ThreeTensor.Alg.FibreOK`) is returned with the bookkeeping
of the call, after testing that its witness lists a permutation in `H`
(`Cited.sims71_membership`); otherwise the transporter is empty (`W3Bridge.post_none_of_okW`).
Correctness is `W3Bridge.bridgeF_spec`, polynomial time `W3Bridge.bridgeF_polyTime`.

The statement holds for every threshold constant `C_*` above the universal constant `C₂` of
`W3Bridge.normal_core` (the paper fixes `C_*` sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`). -/
theorem deg3_local_bridge : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ b0 cst kap cstab : ℕ,
    ∀ loc : ThreeTensor.Alg.LocInst → ThreeTensor.Alg.LocOut,
    ThreeTensor.Alg.LocalStepOK loc →
    ∃ locF : CallSt → Option (List ℕ × CallSt) × TransOut,
      LocalOK 3 b0 cst Cstar kap cstab locF := by
  obtain ⟨C₂, hC₂⟩ := W3Bridge.normal_core
  refine ⟨C₂, fun Cstar hC b0 cst kap cstab loc hloc => ?_⟩
  obtain ⟨ng, hngPT, hng⟩ := hC₂ Cstar hC 3 b0 cst kap cstab
  exact deg3_local_bridge_of hngPT hng loc hloc

/-- **The local step of the cubic template for a large threshold constant**: the statement of
`deg3_local_bridge` (kept under this name since wave 4). -/
theorem deg3_local_bridge_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ b0 cst kap cstab : ℕ,
    ∀ loc : ThreeTensor.Alg.LocInst → ThreeTensor.Alg.LocOut,
    ThreeTensor.Alg.LocalStepOK loc →
    ∃ locF : CallSt → Option (List ℕ × CallSt) × TransOut,
      LocalOK 3 b0 cst Cstar kap cstab locF :=
  deg3_local_bridge
/-- **`transport:tree-general` with three positions** (`transport:tree-general`): the statement of
`ThreeTensor.Alg.deg3_recursion`, from `recursion_template` with `r = 3` and
`deg3_local_bridge_large` (with `b₀ = 9 - 1`, so that `3r ≤ b₀ + 1`, and the threshold constant
`C_*` large enough for both, as the paper fixes it, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`). -/
theorem deg3_recursion_of_template (loc : ThreeTensor.Alg.LocInst → ThreeTensor.Alg.LocOut)
    (hloc : ThreeTensor.Alg.LocalStepOK loc) :
    ThreeTensor.Alg.SolvesDeg3 fun I => 0 < I.dims.sum := by
  obtain ⟨C₁, h⟩ := recursion_template 3 (by norm_num)
  obtain ⟨C₂, hC₂⟩ := deg3_local_bridge_large
  obtain ⟨cst, kap, cstab, h⟩ := h (max C₁ C₂) (le_max_left _ _)
  obtain ⟨locF, hlocF⟩ := hC₂ (max C₁ C₂) (le_max_right _ _) 8 cst kap cstab loc hloc
  obtain ⟨alg, hpt, hspec⟩ := h 8 (by norm_num) locF hlocF
  exact ⟨alg, hpt, fun I hI _ => hspec I hI⟩

end GroupIso.Deg2.Alg
