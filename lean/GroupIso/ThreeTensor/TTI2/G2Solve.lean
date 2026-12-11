import GroupIso.ThreeTensor.TTI2.PolyTime
import GroupIso.Deg2.Alg.Sem
import GroupIso.Cited.Algorithmic.Sims71
import GroupIso.Deg2.Ctrl.Main

/-!
# Step G2: solving a degree-2 presentation

`tensor:group-reductions` (Step G2) and the first assertion of `tensor:degree-two-exit` (`tensor:G2-proof`):
given a degree-2 presentation `J` of the current comparison with evaluation arguments (`G2Pres`: a
valid instance of `quadratic:evaluation-problem` with three positions, on the same permutation
group, with the same transporter), `transport:degree-two-evaluation` computes its complete
transporter, which is that of the comparison; the generating set is shortened to at most
`m² ≤ L²` elements by `sims71_succinctGens`.

Black boxes: `GroupIso.Deg2.transport_degree_two_evaluation` (§7, `Deg2/Ctrl/Main.lean`, proved
from `Deg2.W3Eval.tree_general_eval` and the local step `W4R4.local_eval_large`) and the cited
`sims71_succinctGens` (Sims71, no dependence on CFSG).
-/

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf instM compress compress_spec compress_polyTime
  SgOK forall₂_decPerm closure_eq_genGroup decPerm_mem_genGroup permsOK_of_forall₂ trans_unique)
open GroupIso.ThreeTensor.TTI (TRoot PostT)

/-- Shortening the generating set of a complete answer keeps it complete. -/
theorem transOutSpec_compress {sg : ℕ × List (List ℕ) → List ℕ} (hsg : SgOK sg) {m : ℕ}
    {H : Subgroup (Equiv.Perm (Fin m))} {T : Set (Equiv.Perm (Fin m))} {w : List ℕ}
    {gs : List (List ℕ)} (h : TransOutSpec H T (some (w, gs))) :
    TransOutSpec H T (some (w, compress sg m gs)) := by
  obtain ⟨w', hw', hwH, hwT, gs', hgs', hgsH, hcl⟩ := h
  have hpg : PermsOK m gs := permsOK_of_forall₂ hgs'
  obtain ⟨hsub, hgen, -⟩ := compress_spec hsg hpg
  have hpc : PermsOK m (compress sg m gs) := fun l hl => hpg l (hsub l hl)
  have hcl' : genGroup m gs ≤ H := by
    rw [← closure_eq_genGroup hgs', Subgroup.closure_le]
    exact fun g hg => hgsH g hg
  refine ⟨w', hw', hwH, hwT, (compress sg m gs).map (decPerm m), forall₂_decPerm hpc,
    fun g hg => ?_, fun h => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    exact hcl' (decPerm_mem_genGroup (hsub l hl) (hpg l (hsub l hl)))
  · rw [closure_eq_genGroup (forall₂_decPerm hpc), hgen, ← closure_eq_genGroup hgs']
    exact hcl h

/-- The answer of Step G2 from the answer `out` of `transport:degree-two-evaluation` on the
presentation: the generating set shortened by `sg` (the degree of the presentation is that of the
call). -/
def g2Out (sg : ℕ × List (List ℕ) → List ℕ) (m : ℕ) (out : TransOut) : TransOut :=
  out.elim none fun ans => some (ans.1, compress sg m ans.2)

/-- **The solving part of Step G2** (`tensor:group-reductions` and `tensor:degree-two-exit`): for the
catalogue constants `κ`, `β` and every threshold constant `C` large enough for
`transport:degree-two-evaluation` with three positions, a degree-2 presentation of a call with
evaluation arguments gives its complete transporter. -/
theorem step_G2_solve (κ β : ℕ) : ∃ C₀ : ℕ, ∀ C ≥ C₀,
    ∃ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s := by
  obtain ⟨C₀, hC₀⟩ := GroupIso.Deg2.transport_degree_two_evaluation 3 κ β
  refine ⟨C₀, fun C hC => ?_⟩
  obtain ⟨alg, halgPT, halg⟩ := hC₀ C hC
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsgPT' : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  have hsg : SgOK sg := fun m gs h => hsgS ⟨m, gs⟩ h
  refine ⟨fun x => g2Out sg x.2.base.m (alg x.2), ?_, fun R f J hf hJ => ?_⟩
  · have hc := compress_polyTime hsgPT'
    have hm : ComputableInPolyTime (fun I : GroupIso.Deg2.EvalQTMTInst => I.base.m)
        GroupIso.Deg2.EvalQTMTInst.enc encUnary := by
      have h1 : ComputableInPolyTime (fun I : GroupIso.Deg2.EvalQTMTInst => I.base)
          GroupIso.Deg2.EvalQTMTInst.enc QTMTInst.enc :=
        (ComputableInPolyTime.fst _ _).comp (g := GroupIso.Deg2.EvalQTMTInst.equivTuple)
          (ComputableInPolyTime.of_eq fun _ => rfl)
      have h2 := GroupIso.Deg2.Alg.tuple_polyTime
      have h3 : ComputableInPolyTime (fun I : QTMTInst => I.m) QTMTInst.enc encUnary := by
        exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.1)
          QTMTInst.enc encUnary by clear h1; polytime)
      exact h3.comp h1
    have hbody : ComputableInPolyTime
        (fun p : (CallSt × GroupIso.Deg2.EvalQTMTInst) × (List ℕ × List (List ℕ)) =>
          (some (p.2.1, compress sg p.1.2.base.m p.2.2) : TransOut))
        (encPair (encPair encCallSt GroupIso.Deg2.EvalQTMTInst.enc) (encPair encPermL encPermLs))
        QTMTInst.encOut := by
      have hc' : ComputableInPolyTime
          (fun p : (CallSt × GroupIso.Deg2.EvalQTMTInst) × (List ℕ × List (List ℕ)) =>
            compress sg p.1.2.base.m p.2.2)
          (encPair (encPair encCallSt GroupIso.Deg2.EvalQTMTInst.enc) (encPair encPermL encPermLs))
          encPermLs :=
        hc.comp (g := fun p : (CallSt × GroupIso.Deg2.EvalQTMTInst) × (List ℕ × List (List ℕ)) =>
          (p.1.2.base.m, p.2.2)) (by clear hc halgPT hsgPT hmkSg hsgPT'; polytime)
      clear hc halgPT hsgPT hmkSg hsgPT' hm
      polytime
    exact ComputableInPolyTime.optionElimWithInput (encB := encPair encPermL encPermLs)
      (value := fun x : CallSt × GroupIso.Deg2.EvalQTMTInst => alg x.2)
      (fallback := fun _ => (none : TransOut))
      (body := fun x ans => some (ans.1, compress sg x.2.base.m ans.2))
      (halgPT.comp (ComputableInPolyTime.snd _ _)) (by clear hbody; polytime) hbody
  · obtain ⟨hJV, -, hJm, hJgens, hJtr⟩ := hJ
    have hspec := halg J hJV
    have hJv := hJV.base
    have hm : f.1.m = R.m := hf.ok.2
    have hL := hf.m_le
    obtain ⟨⟨fld, mJ, gensJ, dimsJ, repsJ, shJ, PJ, NJ, cJ, xJ, yJ, bJ⟩, sJ, catJ⟩ := J
    obtain ⟨⟨fldf, mf, gensf, dimsf, repsf, shf, Pf, Nf, cf, xf, yf, bf⟩, bk⟩ := f
    obtain ⟨mR, LR⟩ := R
    dsimp only at hJm hJgens hm hJtr hspec hJv hL ⊢
    subst hJm hJgens hm
    obtain ⟨hp, -, hvJ⟩ := hJv
    have : Fact fld.p.Prime := ⟨hp⟩
    obtain ⟨ρ, hρ⟩ := hvJ.rep
    obtain ⟨ch, hch⟩ := hvJ.cocycle ρ hρ
    have hs := hspec ρ hρ ch hch
    have htrJ : tr (⟨fld, mJ, gensJ, dimsJ, repsJ, shJ, PJ, NJ, cJ, xJ, yJ, bJ⟩, bk) mJ =
        QTMTInst.Trans ⟨fld, mJ, gensJ, dimsJ, repsJ, shJ, PJ, NJ, cJ, xJ, yJ, bJ⟩
          (decFp fld.p) ρ ch := by
      ext σ
      refine ⟨fun hσ => hσ ρ ch hρ hch, fun hσ ρ' ch' hρ' hch' => ?_⟩
      exact (trans_unique hvJ rfl hρ hρ' hch hch') ▸ hσ
    have hgrp : grp (⟨fldf, mJ, gensJ, dimsf, repsf, shf, Pf, Nf, cf, xf, yf, bf⟩, bk) mJ =
        QTMTInst.H ⟨fld, mJ, gensJ, dimsJ, repsJ, shJ, PJ, NJ, cJ, xJ, yJ, bJ⟩ := rfl
    rw [← htrJ, hJtr, ← hgrp] at hs
    refine ⟨?_, fun w gs hout => ?_⟩
    · unfold g2Out
      rcases halg' : alg ⟨⟨fld, mJ, gensJ, dimsJ, repsJ, shJ, PJ, NJ, cJ, xJ, yJ, bJ⟩, sJ, catJ⟩ with
        _ | ⟨w, gs⟩
      · rw [halg'] at hs; exact hs
      · rw [halg'] at hs; exact transOutSpec_compress hsg hs
    · unfold g2Out at hout
      rcases halg' : alg ⟨⟨fld, mJ, gensJ, dimsJ, repsJ, shJ, PJ, NJ, cJ, xJ, yJ, bJ⟩, sJ, catJ⟩ with
        _ | ⟨w', gs'⟩
      · rw [halg'] at hout; cases hout
      · rw [halg'] at hout
        simp only [Option.elim_some, Option.some.injEq, Prod.mk.injEq] at hout
        obtain ⟨-, rfl⟩ := hout
        rw [halg'] at hs
        obtain ⟨-, -, -, -, gs'', hgs'', -, -⟩ := hs
        have hle := (compress_spec hsg (permsOK_of_forall₂ hgs'')).2.2
        exact hle.trans (Nat.mul_le_mul hL hL)

end GroupIso.ThreeTensor.TTI2
