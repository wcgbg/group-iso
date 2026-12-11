import GroupIso.Deg2.R4.Restrict
import GroupIso.Deg2.R4.JointAlg
import GroupIso.Deg2.R4.Union
import GroupIso.Deg2.Cl.Main
import GroupIso.Deg2.R4b.Reduce

/-!
# The local step for two positions (`transport:quadratic-terminal`)

`rewrite:common-algorithm` (step R4 of `rewrite:common-algorithm`), `quadratic:completion` (`transport:quadratic-terminal`). On a prepared call `f` with `b ≤ b₀`:

1. `joint_core` (R4(a), `transport:joint-core`): coset representatives `u_j` of the preimage
   `H_D` of the classical core `D × 1 ≤ J` in `H`, and generators of `H_D` (compressed to a
   succinct generating set, `Cited.sims71_succinctGens`);
2. for each `u_j`, the call restricted to `H_D` with target `α_{u_j⁻¹}(y)` (`resCall`, the fibre
   call of `transport:fiber` on the whole quotient), a classical core call (`coreGrp_resCall`),
   solved completely by `core_reduce` and `prop:deg2-classical` (R4(b)–(c), Steps L1–L3);
3. the coset answers reunited by `transport:union` (`unionAns`, R4(d)).

* `termAlg`: the algorithm, from the sub-algorithms.
* `termAlg_polyTime`, `termAlg_post`: polynomial time and correctness, from those of the
  sub-algorithms.
* `GroupIso.Deg2.Alg.quadratic_terminal` (**`transport:quadratic-terminal`**), for every
  threshold constant `C_*` above a universal constant (the paper fixes `C_*` sufficiently large,
  `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`), proved from `joint_core`, `core_reduce` and
  `prop_deg2_classical`; of their sub-steps, `trans_kernel`, `joint_gens` and
  `classical_reduce` are proved (`Deg2/R4b/ReduceBack.lean`, `Deg2/R4b/W5*.lean`, with the
  recognition of the classical factors of a core call `GroupIso.W5R4.core_recognition`, proved in
  `Deg2/W6R4/`). `GroupIso.Deg2.W3R4.quadratic_terminal_large` (`Deg2/R4/TerminalLarge.lean`)
  is the same statement under its wave-3 name.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 Turing.MultiTapeTM

/-- The answers `(u, Trans(resCall (f, u, gD)))` of the cosets `u ⟨gD⟩`, for the listed `u`. -/
def cosetAns (core : CallSt → TransOut) (memb : PermGrp × List ℕ → Option SLP) (f : CallSt)
    (gD reps : List (List ℕ)) : List (List ℕ × TransOut) :=
  reps.map fun u => (u, core (resCall memb (f, u, gD)))

/-- **Step R4 for two positions** (`rewrite:common-algorithm`): the coset representatives and the
compressed generators of `H_D` from `joint`, the complete answer of each coset by the classical
call `core` on the restricted call, and their union. -/
def termAlg (joint : CallSt → List (List ℕ) × List (List ℕ)) (core : CallSt → TransOut)
    (memb : PermGrp × List ℕ → Option SLP) (sg : ℕ × List (List ℕ) → List ℕ) (f : CallSt) :
    TransOut :=
  unionAns sg (cmOf f) (cosetAns core memb f (compress sg (cmOf f) (joint f).2) (joint f).1)

/-! ### Polynomial time -/

section PolyTime

variable {joint : CallSt → List (List ℕ) × List (List ℕ)} {core : CallSt → TransOut}
  {memb : PermGrp × List ℕ → Option SLP} {sg : ℕ × List (List ℕ) → List ℕ}

theorem cosetAns_polyTime (hcore : ComputableInPolyTime core encCallSt QTMTInst.encOut)
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime
      (fun x : CallSt × List (List ℕ) × List (List ℕ) => cosetAns core memb x.1 x.2.1 x.2.2)
      (encPair encCallSt (encPair encPermLs encPermLs))
      (encList (encPair encPermL QTMTInst.encOut)) := by
  have hres := resCall_polyTime hmembPT
  have h1 : ComputableInPolyTime (fun x : (CallSt × List (List ℕ)) × List ℕ =>
      resCall memb (x.1.1, x.2, x.1.2)) (encPair (encPair encCallSt encPermLs) encPermL)
      encCallSt :=
    hres.comp (g := fun x : (CallSt × List (List ℕ)) × List ℕ => (x.1.1, x.2, x.1.2))
      (by clear hres hcore hmembPT; polytime)
  have h2 : ComputableInPolyTime (fun x : (CallSt × List (List ℕ)) × List ℕ =>
      (x.2, core (resCall memb (x.1.1, x.2, x.1.2))))
      (encPair (encPair encCallSt encPermLs) encPermL) (encPair encPermL QTMTInst.encOut) :=
    (ComputableInPolyTime.snd _ _).prod (hcore.comp h1)
  unfold cosetAns
  exact ComputableInPolyTime.mapWith h2
    (par := fun x : CallSt × List (List ℕ) × List (List ℕ) => (x.1, x.2.1))
    (list := fun x : CallSt × List (List ℕ) × List (List ℕ) => x.2.2)
    (by clear h1 h2 hres hcore hmembPT; polytime) (by clear h1 h2 hres hcore hmembPT; polytime)

theorem termAlg_polyTime
    (hjoint : ComputableInPolyTime joint encCallSt (encPair encPermLs encPermLs))
    (hcore : ComputableInPolyTime core encCallSt QTMTInst.encOut)
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime (termAlg joint core memb sg) encCallSt QTMTInst.encOut := by
  have hc := compress_polyTime hsg
  have hca := cosetAns_polyTime hcore hmembPT
  have hu := unionAns_polyTime hsg
  have hm := cmOf_polyTime
  have hgD : ComputableInPolyTime (fun f : CallSt => compress sg (cmOf f) (joint f).2) encCallSt
      encPermLs :=
    hc.comp (g := fun f : CallSt => (cmOf f, (joint f).2))
      (hm.prod ((ComputableInPolyTime.snd _ _).comp hjoint))
  have hargs : ComputableInPolyTime (fun f : CallSt =>
      (f, compress sg (cmOf f) (joint f).2, (joint f).1)) encCallSt
      (encPair encCallSt (encPair encPermLs encPermLs)) :=
    ComputableInPolyTime.id'.prod (hgD.prod ((ComputableInPolyTime.fst _ _).comp hjoint))
  have hans := hca.comp hargs
  exact hu.comp (g := fun f : CallSt =>
    (cmOf f, cosetAns core memb f (compress sg (cmOf f) (joint f).2) (joint f).1))
    (hm.prod hans)

end PolyTime

/-! ### Correctness -/

variable {R : RootPar} {f : CallSt}

/-- **Correctness of step R4 for two positions** (`rewrite:common-algorithm`, `transport:quadratic-terminal`): if `joint`
returns coset representatives and generators of a classical core (`JointOut`), and `core`
completes every classical core call, `termAlg` returns the complete transporter of `f`. -/
theorem termAlg_post {joint : CallSt → List (List ℕ) × List (List ℕ)} {core : CallSt → TransOut}
    {memb : PermGrp × List ℕ → Option SLP} {sg : ℕ × List (List ℕ) → List ℕ}
    (hmemb : MembOK' memb) (hsg : SgOK sg) (hB : R.Bounds) (hf : Pre f R)
    (hjo : JointOut R f (joint f)) (hcore : ∀ φ, Pre φ R → CoreGrp R φ → Post φ R (core φ)) :
    Post f R (termAlg joint core memb sg f) := by
  have hm : cmOf f = R.m := hf.m_eq
  set o := joint f with ho
  set gD := compress sg (cmOf f) o.2 with hgD
  have hcs := compress_spec hsg (m := cmOf f) (hm ▸ hjo.gens)
  have hgen : genGroup R.m gD = genGroup R.m o.2 := hm ▸ hcs.2.1
  have hgen' : genGroup f.1.m gD = genGroup f.1.m o.2 := hcs.2.1
  have hgDperm : PermsOK R.m gD := fun l hl => hjo.gens l (hcs.1 l hl)
  have hgDmem : ∀ l ∈ gD, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m :=
    fun l hl => hjo.gens_mem l (hcs.1 l hl)
  have hgDlen : gD.length ≤ R.L * R.L := by
    have h0 : gD.length ≤ cmOf f * cmOf f := hcs.2.2
    calc gD.length ≤ cmOf f * cmOf f := h0
      _ = R.m * R.m := by rw [hm]
      _ ≤ R.L * R.L := Nat.mul_le_mul hB.m_le hB.m_le
  have hgDle : genGroup R.m gD ≤ grp f R.m := genGroup_le hgDmem
  have hcoreD : CoreSub R f gD := by
    intro ρ hρ
    rw [hgen']
    exact hjo.core ρ hρ
  -- the coset calls
  have hcoset : ∀ u ∈ o.1, ∃ σ, PermRep R.m u σ ∧
      TransOutSpec (genGroup R.m gD) {k | k ∈ genGroup R.m gD ∧ σ * k ∈ tr f R.m}
        (core (resCall memb (f, u, gD))) := by
    intro u hu
    obtain ⟨σ, hσ, hσH⟩ := hjo.reps u hu
    have hFH := fibHyp_nBasis hf ⟨σ, hσ, hσH⟩ hgDperm hgDmem hgDlen
    have hok := fibCall_ok hmemb hf hFH
    have hpost := hcore _ hok.pre (coreGrp_resCall hmemb hf hFH hcoreD)
    refine ⟨σ, hσ, ?_⟩
    have h1 : TransOutSpec (grp (resCall memb (f, u, gD)) R.m) (tr (resCall memb (f, u, gD)) R.m)
        (core (resCall memb (f, u, gD))) := hpost.1
    have hgrp : grp (resCall memb (f, u, gD)) R.m = genGroup R.m gD := hok.grp_eq
    have htr : tr (resCall memb (f, u, gD)) R.m =
        {k | k ∈ genGroup R.m gD ∧ σ * k ∈ tr f R.m} := hok.tr_eq σ hσ
    rw [hgrp, htr] at h1
    exact h1
  have hsols := solsOf_ok (R := R) (f := f) hgDle (ans := cosetAns core memb f gD o.1)
    (fun a ha => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      exact hcoset u hu)
    (fun g hg => by
      obtain ⟨u, hu, σ, hσ, hσg⟩ := hjo.cover g hg
      exact ⟨(u, core (resCall memb (f, u, gD))), List.mem_map.2 ⟨u, hu, rfl⟩, σ, hσ,
        hgen ▸ hσg⟩)
  have hpost := post_unionSols hf hsg hB.m_le hsols.1 hsols.2
  show Post f R (unionSols sg (cmOf f) (solsOf (cmOf f) (cosetAns core memb f gD o.1)))
  rw [hm]
  exact hpost

end GroupIso.Deg2.R4

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- **`transport:quadratic-terminal`** (algorithmic sub-step: `transport:quadratic-terminal`; proof of `transport:quadratic-terminal`;
Steps L1–L3, `quadratic:completion`, and R4 of `rewrite:common-algorithm`).
There is `C₂` such that for every threshold constant `C_* ≥ C₂` (the paper fixes `C_*`
sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`; `T_cl = p^{C_* d}`) the following local
step is computable in polynomial time. For two positions: on a prepared call with `b ≤ b_0` and
`Q ≠ 0`, compute the joint image
`θ : H ↠ J` and the classical subgroup `D ⊴ J` of index `p^{O(d)}` (`transport:joint-core`; as
in R4(a), `rewrite:step-local`, the selected classical product of R2 is recomputed with the
threshold `T_cl = p^{C_* d}` from the stored `d`, `origDim`, and `D × 1 ≤ J` follows from
`transport:hereditary` and the nonalternating factors of `Prepared`), remove the translation image
`Δ = c(ker θ)`, solve every coset of `D` by `prop:deg2-classical`, reunite the coset answers
(`transport:union`) and restore the translations and kernel (`transport:translation-kernel`). The
answer is complete, with at most `L²` generators.

Proved from the sub-steps `GroupIso.Deg2.R4.joint_core` (from `joint_gens` and the proved coset
enumeration `coset_reps`) and `GroupIso.Deg2.R4.core_reduce` (from `trans_kernel` and
`classical_reduce`), the black box `GroupIso.Deg2.prop_deg2_classical`, the fibre call of
`transport:fiber` (`Alg2.fibCall_ok`), and `Cited.sims71_membership`,
`Cited.sims71_succinctGens` (used directly, in `GroupIso.Deg2.R4.termAlg`). Through its sub-steps
it also uses `Cited.sims71_pointwiseStabilizer` (the kernels of the actions on the factor
modules), `Cited.sims71_normalClosure` (`trans_kernel`), `Cited.sims71_order` and
`Cited.steinberg60_out_classical` (the classical product of R4(a), `W3R4.classical_gens`),
`Cited.kleidmanLiebeck90_classical_quasisimple` (`D × 1 ≤ J`), and, through
`prop_deg2_classical`, `Cited.sims71_transporter`. The constant `C₂` is that of
`R4.joint_core` (from `lem:multiplicity-bound`, which makes the threshold `T_cl` separate the
classical product of `Prepared` from the other components of the image on the active factors). -/
theorem quadratic_terminal : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ b0 cst kap cstab : ℕ,
    ∃ loc : CallSt → TransOut, ComputableInPolyTime loc encCallSt QTMTInst.encOut ∧
      ∀ R : RootPar, R.r = 2 → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → 1 ≤ mOf f → Post f R (loc f) := by
  obtain ⟨C₂, hC₂⟩ := R4.joint_core
  refine ⟨C₂, fun Cstar hC b0 cst kap cstab => ?_⟩
  obtain ⟨joint, hjPT, hj⟩ := hC₂ Cstar hC 2 b0 cst kap cstab (by norm_num)
  obtain ⟨red, back, hredPT, hbackPT, hred⟩ := R4.core_reduce
  obtain ⟨cl, hclPT, hcl⟩ := GroupIso.Deg2.prop_deg2_classical
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsg_pt : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  let core : CallSt → TransOut := fun φ => back (φ, cl (red φ))
  have hcore_pt : ComputableInPolyTime core encCallSt QTMTInst.encOut :=
    hbackPT.comp (g := fun φ : CallSt => (φ, cl (red φ)))
      (ComputableInPolyTime.id'.prod (hclPT.comp hredPT))
  refine ⟨R4.termAlg joint core memb sg, R4.termAlg_polyTime hjPT hcore_pt hmembPT hsg_pt,
    fun R hr hk hc hs hB f hf hp hb _ => ?_⟩
  have hred' := hred R hr hB
  exact R4.termAlg_post (fun G σ hG hσ => hmemb G σ hG hσ) (fun m gs h => hsgS ⟨m, gs⟩ h) hB hf
    (hj R hr hk hc hs hB f hf hp hb)
    (fun φ hφ hcg => ((hred' φ hφ hcg).2 _ (hcl _ (hred' φ hφ hcg).1)))

end GroupIso.Deg2.Alg
