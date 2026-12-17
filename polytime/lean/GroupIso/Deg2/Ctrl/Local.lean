import GroupIso.Deg2.Ctrl.ExpandPT
import GroupIso.Deg2.R4.Terminal

/-!
# The local step of controlled degree-2 transport

`transport:degree-two-evaluation` (proof of `transport:degree-two-evaluation`: "We verify the local-solver
hypothesis", `transport:degree-two-evaluation`). On a prepared call `f` with `b ≤ b₀` and at most two active factors per
summand:

1. `R4.joint_core` (`transport:joint-core` with `lem:joint-separation`, `transport:degree-two-evaluation`): coset
   representatives `u_j` of the preimage `H_D` of the classical core `D × 1 ≤ J` in `H`, and
   generators of `H_D`;
2. for each `u_j`, the call restricted to `H_D` with target `α_{u_j⁻¹}(y)` (`R4.resCall`), which
   is a classical core call with the same tensor module, hence again with at most two active
   factors per summand; on it all argument factors are fixed pointwise, and evaluation on their
   bases (`evCall`, `transport:degree-two-evaluation`) gives a classical core call with two positions, solved by
   `R4.core_reduce` (the translation kernel, `transport:translation-kernel`, and the reduction to
   `prop:deg2-classical`, `transport:degree-two-evaluation` and `transport:degree-two-evaluation`) and `prop_deg2_classical`;
3. the coset answers reunited by `transport:union` (`R4.unionAns`, `transport:degree-two-evaluation`).

This is the algorithm `R4.termAlg` of `transport:quadratic-terminal` with the classical call
`coreE` of a coset preceded by `evCall`.

* `termAlg_post_act`: `R4.termAlg_post` for calls with at most two active factors per summand,
  needing the classical call only on such calls and only its complete answer.
* `local_eval`: for every threshold constant `C_*` above a universal constant (the paper fixes
  `C_*` sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`), the local step meets `LocalOK2`;
  it always completes the answer.
-/

namespace GroupIso.Deg2.W3Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 Turing.MultiTapeTM

variable {R : RootPar} {f : CallSt}

/-- The restricted call of a coset has the shape and bookkeeping of the call. -/
theorem activeLe2_resCall {memb : PermGrp × List ℕ → Option SLP} {u : List ℕ}
    {gs : List (List ℕ)} (hact : ActiveLe2 f) : ActiveLe2 (resCall memb (f, u, gs)) := hact

/-- **Correctness of step R4 with the classical call restricted to calls with at most two active
factors per summand** (`transport:degree-two-evaluation`): as `R4.termAlg_post`, where `core` gives the
complete transporter (without the bound on generators) of every classical core call with at most
two active factors per summand. -/
theorem termAlg_post_act {joint : CallSt → List (List ℕ) × List (List ℕ)}
    {core : CallSt → TransOut} {memb : PermGrp × List ℕ → Option SLP}
    {sg : ℕ × List (List ℕ) → List ℕ} (hmemb : MembOK' memb) (hsg : SgOK sg) (hB : R.Bounds)
    (hf : Pre f R) (hact : ActiveLe2 f) (hjo : JointOut R f (joint f))
    (hcore : ∀ φ, Pre φ R → CoreGrp R φ → ActiveLe2 φ →
      TransOutSpec (grp φ R.m) (tr φ R.m) (core φ)) :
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
  have hcoset : ∀ u ∈ o.1, ∃ σ, PermRep R.m u σ ∧
      TransOutSpec (genGroup R.m gD) {k | k ∈ genGroup R.m gD ∧ σ * k ∈ tr f R.m}
        (core (resCall memb (f, u, gD))) := by
    intro u hu
    obtain ⟨σ, hσ, hσH⟩ := hjo.reps u hu
    have hFH := fibHyp_nBasis hf ⟨σ, hσ, hσH⟩ hgDperm hgDmem hgDlen
    have hok := fibCall_ok hmemb hf hFH
    have h1 : TransOutSpec (grp (resCall memb (f, u, gD)) R.m) (tr (resCall memb (f, u, gD)) R.m)
        (core (resCall memb (f, u, gD))) :=
      hcore _ hok.pre (coreGrp_resCall hmemb hf hFH hcoreD) (activeLe2_resCall hact)
    refine ⟨σ, hσ, ?_⟩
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

/-- **The classical call of a coset, with the argument factors evaluated on their bases**
(`transport:degree-two-evaluation`): `evCall`, then the solver `core2` of classical core calls with two
positions. -/
def coreE (core2 : CallSt → TransOut) (φ : CallSt) : TransOut := core2 (evCall φ)

theorem coreE_spec {core2 : CallSt → TransOut}
    (hcore2 : ∀ R' : RootPar, R'.r = 2 → R'.Bounds → ∀ φ, Pre φ R' → CoreGrp R' φ →
      Post φ R' (core2 φ))
    (hB : R.Bounds) (hr : 1 ≤ R.r) {φ : CallSt} (hφ : Pre φ R) (hcg : CoreGrp R φ)
    (hact : ActiveLe2 φ) : TransOutSpec (grp φ R.m) (tr φ R.m) (coreE core2 φ) := by
  obtain ⟨hr2, hB', hpre, hcg', hgrp, htr⟩ := evCall_spec hB hr hφ hcg hact
  have h := (hcore2 _ hr2 hB' _ hpre hcg').1
  rw [hgrp, htr] at h
  exact h

/-- **The local step of `transport:degree-two-evaluation`, for both kinds of run** (`transport:degree-two-evaluation`, `evaluation:weaker-exclusion` for the run under the weaker separation hypothesis of
`evaluation:weaker-exclusion`, where `Pre.hered` carries only that hypothesis and gives
`D × 1 ≤ J` through `R4.quasisimple_sep_good`): there is `C₂` such that for every threshold
constant `C_* ≥ C₂` (the paper fixes `C_*` sufficiently
large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`), any number `r ≥ 1` of positions and any other root
constants, a polynomial-time local step meeting `LocalOK2`; it completes the answer at every
prepared call with `b ≤ b₀` and at most two active factors per summand. Proved from
`R4.joint_core` (whose constant is `C₂`), `R4.core_reduce`, `prop_deg2_classical` and the cited
`sims71_membership`, `sims71_succinctGens`. -/
theorem local_evalW : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ (weak : Bool) (r b0 cst kap cstab : ℕ), 1 ≤ r →
    ∃ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
      LocalOK2W weak r b0 cst Cstar kap cstab loc := by
  obtain ⟨C₂, hC₂⟩ := R4.joint_core
  refine ⟨C₂, fun Cstar hC weak r b0 cst kap cstab hr => ?_⟩
  obtain ⟨joint, hjPT, hj⟩ := hC₂ Cstar hC r b0 cst kap cstab hr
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
  let core2 : CallSt → TransOut := fun φ => back (φ, cl (red φ))
  have hcore2_pt : ComputableInPolyTime core2 encCallSt QTMTInst.encOut :=
    hbackPT.comp (g := fun φ : CallSt => (φ, cl (red φ)))
      (ComputableInPolyTime.id'.prod (hclPT.comp hredPT))
  have hcoreE_pt : ComputableInPolyTime (coreE core2) encCallSt QTMTInst.encOut :=
    hcore2_pt.comp evCall_polyTime
  have hcore2 : ∀ R' : RootPar, R'.r = 2 → R'.Bounds → ∀ φ, Pre φ R' → CoreGrp R' φ →
      Post φ R' (core2 φ) := fun R' hr' hB' φ hφ hcg =>
    ((hred R' hr' hB' φ hφ hcg).2 _ (hcl _ (hred R' hr' hB' φ hφ hcg).1))
  have hT := R4.termAlg_polyTime hjPT hcoreE_pt hmembPT hsg_pt
  refine ⟨fun f => (none, R4.termAlg joint (coreE core2) memb sg f), ?_, ?_⟩
  · clear hcore2 hjPT hredPT hbackPT hclPT hmembPT hsgPT hmkSg hsg_pt hcore2_pt hcoreE_pt
    polytime
  · intro R hR hk hc hs _ hB f hf hp hb _ hact
    refine ⟨⟨fun _ => ?_, fun w φ h => by simp at h⟩, fun w φ h => by simp at h⟩
    exact termAlg_post_act (fun G σ hG hσ => hmemb G σ hG hσ) (fun m gs h => hsgS ⟨m, gs⟩ h) hB hf
      hact (hj R hR hk hc hs hB f hf hp hb)
      (fun φ hφ hcg hact' => coreE_spec hcore2 hB (hR ▸ hr) hφ hcg hact')

/-- **The local step of `transport:degree-two-evaluation`**: `local_evalW`
for the run with alternating-dominant catalogue. -/
theorem local_eval : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ, 1 ≤ r →
    ∃ loc : CallSt → Option (List ℕ × CallSt) × TransOut,
      LocalOK2 r b0 cst Cstar kap cstab loc := by
  obtain ⟨C₂, h⟩ := local_evalW
  exact ⟨C₂, fun Cstar hC r b0 cst kap cstab hr => h Cstar hC false r b0 cst kap cstab hr⟩

end GroupIso.Deg2.W3Eval
