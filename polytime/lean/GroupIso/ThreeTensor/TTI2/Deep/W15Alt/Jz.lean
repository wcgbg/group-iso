import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Steps
import GroupIso.ThreeTensor.TTI2.Deep.G4.Orbit

/-!
# Step G7: the comparisons inside the pairing submodule are computable

`jz_transporter`: the comparisons inside `J(Z)` used by exit (i) of `tensor:affine-direct-exits`
(`tensor:affine-direct-exits`) and by the parameter comparison of `tensor:affine-parameter-separation`
(`tensor:affine-parameter-separation`) are solved by `transport:degree-two-evaluation` (`Deg2.transport_degree_two_evaluation`) on their controlled degree-`2` presentation
(`jz_presentation`, from `tensor:affine-normalization`), and the generators of the answer are
replaced by a succinct generating set (at most `m²` of them, `Deg2.Alg.compress` with the cited
`sims71_succinctGens`; `tensor:group-local-bounds`).

* `transOutSpec_compress`: a complete answer stays a complete answer when its generators are
  compressed.

Not a numbered environment; all proved from `jz_presentation` (itself proved in
`TTI2/Deep/W16Jz/`).
-/

namespace GroupIso.W15Alt

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf compress compress_spec closure_eq_genGroup
  permsOK_of_forall₂ forall₂_decPerm)
open GroupIso.ThreeTensor.TTI (TRoot PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (sgT sgT_ok sgT_polyTime)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12G7 (G7Hyp)

/-- The answer with its generators compressed. -/
noncomputable def compressOut (m : ℕ) (o : GroupIso.TransOut) : GroupIso.TransOut :=
  o.map fun q => (q.1, compress sgT m q.2)

/-- **A complete answer stays complete when its generators are compressed**, and then has at most
`m²` generators. -/
theorem transOutSpec_compress {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {T : Set (Equiv.Perm (Fin m))} {o : GroupIso.TransOut} (h : GroupIso.TransOutSpec G T o) :
    GroupIso.TransOutSpec G T (compressOut m o) ∧
      ∀ w gs, compressOut m o = some (w, gs) → gs.length ≤ m * m := by
  rcases o with _ | ⟨w, gs⟩
  · exact ⟨h, fun w gs h' => by simp [compressOut] at h'⟩
  · obtain ⟨w', hw', hwG, hwT, gs', hgs', hgsG, hcl⟩ := h
    have hp : GroupIso.PermsOK m gs := permsOK_of_forall₂ hgs'
    obtain ⟨hcm, hcg, hcl'⟩ := compress_spec sgT_ok hp
    have hpc : GroupIso.PermsOK m (compress sgT m gs) := fun l hl => hp l (hcm l hl)
    have hf := forall₂_decPerm hpc
    refine ⟨⟨w', hw', hwG, hwT, _, hf, fun g hg => ?_, fun h => ?_⟩, fun w0 gs0 he => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      obtain ⟨σ, hσ, hR⟩ := GroupIso.Deg2.Alg2.forall₂_left_mem hgs' (hcm l hl)
      have hd := GroupIso.Deg2.Alg.decPerm_permRep (hpc l hl)
      rw [hd.unique hR]
      exact hgsG σ hσ
    · rw [closure_eq_genGroup hf, hcg, ← closure_eq_genGroup hgs']
      exact hcl h
    · simp only [compressOut, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact hcl'

/-- **The comparisons inside the pairing submodule are computable** (`tensor:affine-normalization`, and `transport:degree-two-evaluation`; used at `tensor:affine-direct-exits`, `tensor:affine-parameter-separation`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algJ` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), and for every comparison `g' = jzC C f t a b` (the comparison
`W9Deep.tCall C f` produced by Step G6 with translations `t`, source `a` and target `b`)
satisfying the invariant of the calls whose translation lifts, source and target lie in the
pairing submodule `J(Z)` (`W10Deep.jSpan C f`), `algJ g'` is the complete transporter of `g'`
with at most `L²` generators (`TTI.PostT`).

Proved from the sub-step `jz_presentation` (the controlled degree-`2` presentation) and
`Deg2.transport_degree_two_evaluation`, with the generators compressed by `Deg2.Alg.compress`. -/
theorem jz_transporter : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algJ : CallSt → GroupIso.TransOut,
    ComputableInPolyTime algJ encCallSt QTMTInst.encOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f → ∀ (t : List FVec) (a b : FVec),
      TInv R (jzC C f t a b) →
      (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ ch,
        (jzC C f t a b).1.CocycleOK (decFp (pOf f)) ρ ch → ∀ h, ch h ∈ jSpan C f) →
      decVec (decFp (pOf f)) f.1.D a ∈ jSpan C f →
      decVec (decFp (pOf f)) f.1.D b ∈ jSpan C f →
      PostT R (jzC C f t a b) (algJ (jzC C f t a b)) := by
  obtain ⟨r, κ, β, C₁, h⟩ := jz_presentation
  refine ⟨C₁, fun C hC => ?_⟩
  obtain ⟨C₂, pres, hpt, hspec⟩ := h C hC
  obtain ⟨C₀, hE⟩ := GroupIso.Deg2.transport_degree_two_evaluation r κ β
  obtain ⟨algE, hEpt, hEspec⟩ := hE (max C₀ C₂) (le_max_left _ _)
  refine ⟨fun g => compressOut g.1.m (algE (pres g)), ?_, fun R f hf t a b hinv hl ha hb => ?_⟩
  · have hc := GroupIso.Deg2.Alg.compress_polyTime sgT_polyTime
    have hm : ComputableInPolyTime (fun g : CallSt => g.1.m) encCallSt encUnary := by
      have h1 : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
      have h2 : ComputableInPolyTime (fun J : QTMTInst => J.m) QTMTInst.enc encUnary := by
        have h := GroupIso.Deg2.Alg.tuple_polyTime
        exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.1) _ _
          by polytime)
      exact h2.comp h1
    have ho : ComputableInPolyTime (fun g : CallSt => algE (pres g)) encCallSt QTMTInst.encOut :=
      hEpt.comp hpt
    unfold compressOut
    refine optionMapWithInput (f := fun (g : CallSt) (q : List ℕ × List (List ℕ)) =>
      (q.1, compress sgT g.1.m q.2)) ho ?_
    let E := encPair encCallSt (encPair encPermL encPermLs)
    have hm' : ComputableInPolyTime (fun z : CallSt × (List ℕ × List (List ℕ)) => z.1.1.m) E
        encUnary := hm.comp (fst _ _)
    have hg : ComputableInPolyTime (fun z : CallSt × (List ℕ × List (List ℕ)) => z.2.2) E
        encPermLs := (snd _ _).comp (snd _ _)
    have hu : ComputableInPolyTime (fun z : CallSt × (List ℕ × List (List ℕ)) => z.2.1) E
        encPermL := (fst _ _).comp (snd _ _)
    exact hu.prod (hc.comp (g := fun z : CallSt × (List ℕ × List (List ℕ)) => (z.1.1.m, z.2.2))
      (hm'.prod hg))
  · obtain ⟨hval, hout⟩ := hspec R f hf t a b hinv hl ha hb
    have hS := hout _ (hEspec _ (hval _ (le_max_right _ _)))
    have hm : (jzC C f t a b).1.m = R.m := hinv.ok.2
    obtain ⟨hT, hlen⟩ := transOutSpec_compress (m := R.m) hS
    refine ⟨?_, fun w gs he => ?_⟩
    · show GroupIso.TransOutSpec _ _ (compressOut (jzC C f t a b).1.m (algE (pres (jzC C f t a b))))
      rw [hm]; exact hT
    · change compressOut (jzC C f t a b).1.m (algE (pres (jzC C f t a b))) = some (w, gs) at he
      rw [hm] at he
      exact le_trans (hlen w gs he) (Nat.mul_le_mul hinv.m_le hinv.m_le)

end GroupIso.W15Alt
