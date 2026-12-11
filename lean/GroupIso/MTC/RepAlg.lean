import GroupIso.F2RepAlg.Transfer
import GroupIso.F2RepAlg.OddMain
import GroupIso.F2RepAlg.Two.NormTwo

/-!
# The represented-algebra outputs

`linear:represented-algebra-outputs` ("The represented-algebra outputs", the paragraph after the proof of
`thm:matrix-tuple-now`). For a unital represented `F_p`-algebra `𝒜 ≤ End_{F_p}(V)`,
`m = dim_{F_p} V`, with an explicitly given `F_p`-linear involution `*`, one computes generators of
`U(𝒜) = {u ∈ 𝒜^× : u^* u = 1}` and, for a given `h ∈ 𝒜^×` with `h^* = h`, either reports that
`x^* x = h` has no solution or returns a solution `x₀` with complete solution coset `U(𝒜) x₀`, in
time `p^{O(m)} poly(L, log p)`, in every characteristic (`represented_algebra_outputs`).

Proof, following the paper:

* `a ↦ (a, (a^*)ᵗ)` identifies `𝒜` with a `*`-stable subalgebra `ι(𝒜)` of `M(m, p) × M(m, p)`
  under the exchange-transpose involution (`linear:represented-algebra-outputs`; `F2RepAlg.iotaA`,
  `F2RepAlg.gvalid_toNorm`).
* Characteristic `2` (`linear:represented-algebra-outputs`): the lifting construction of the proof of
  `thm:matrix-tuple-now` (`lem:semisimple-quotient`, `lem:lifting-to-affine-transport`,
  `lem:obstruction-space-structure`, `prop:affine-transporter-flag`), whose proofs use only the
  represented algebra, its involution, its radical filtration and the faithful dimension bound
  `2m`: `F2RepAlg.norm_coset_twoG`, the correctness of the algorithm of `W6MTC.norm_coset` for an
  arbitrary `*`-stable subalgebra (`F2RepAlg/Two/`).
* Odd characteristic (`linear:represented-algebra-outputs`): the same matrix factors with the odd form reductions
  on the fixed factors, the factor bound `a [K : F_p] ≤ 2m`, and the lifting through the radical
  with `y + J^{i+1} = δ(x)/2`: `F2RepAlg.norm_coset_oddG`, the correctness of the algorithm of
  `W7ClOdd.norm_coset_odd` for an arbitrary `*`-stable subalgebra.
* Generators of `U(𝒜)` come from the run with `h = 1` (`linear:represented-algebra-outputs`); the solution set of
  `x^* x = h` is the coset `U(𝒜) x₀` (`F2RepAlg.specAt_of_gspecN`).

The bound `p^{O(m)} poly(L, log p)` is modelled, as everywhere (`conventions.md`), by a unary
budget `≥ p^m` in the instance.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM GroupIso.F2RepAlg GroupIso.W6MTC GroupIso.MTC.Leaves ComputableInPolyTime

/-- The reduction to the norm equation runs in polynomial time. -/
theorem toNorm_polyTime : ComputableInPolyTime toNorm RepAlgInst.enc NormInst.enc := by
  have hT : ComputableInPolyTime RepAlgInst.equivTuple RepAlgInst.enc RepAlgInst.encTuple :=
    ComputableInPolyTime.of_eq fun _ => by rw [RepAlgInst.enc, encOfEquiv_apply]
  have hs : ComputableInPolyTime NormInst.equivTuple.symm NormInst.encTuple NormInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [NormInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hd : ComputableInPolyTime (fun t : RepAlgInst.Tuple =>
      ((t.1, t.2.1, ([] : List FMat), t.2.2.1.map (fun b => (b.1, transF t.2.1 b.2)),
        (t.2.2.2.1, transF t.2.1 t.2.2.2.1), t.2.2.2.2) : NormInst.Tuple))
      RepAlgInst.encTuple NormInst.encTuple := by
    polytime
  have e : toNorm = fun x => NormInst.equivTuple.symm ((fun t : RepAlgInst.Tuple =>
      ((t.1, t.2.1, ([] : List FMat), t.2.2.1.map (fun b => (b.1, transF t.2.1 b.2)),
        (t.2.2.2.1, transF t.2.1 t.2.2.2.1), t.2.2.2.2) : NormInst.Tuple))
        (RepAlgInst.equivTuple x)) := rfl
  rw [e]
  exact hs.comp (hd.comp hT)

/-- The answer for `(A, σ)` from the answer for `ι(A)`: first components. -/
def repOut (o : Option FPair × List FPair) : RepAlgInst.Out := (o.1.map Prod.fst, o.2.map Prod.fst)

theorem repOut_polyTime : ComputableInPolyTime repOut SSQInst.encOut RepAlgInst.encOut := by
  unfold repOut
  polytime

/-- **The represented-algebra outputs** (`linear:represented-algebra-outputs`). There is an algorithm that, given
a unital represented `F_p`-algebra `𝒜 ≤ End_{F_p}(V) = M(m, p)` by an `F_p`-basis together with
the values of an explicitly given `F_p`-linear involution `*` on it, an element `h`, and a unary
budget `≥ p^m`, computes in time polynomial in the input length and the budget (the paper's
`p^{O(m)} poly(L, log p)`), in every characteristic `p`:

1. either the information that `x^* x = h` has no solution in `𝒜^×`, or a solution `x₀ ∈ 𝒜^×`
   of `x₀^* x₀ = h` whose coset `U(𝒜) x₀` is the complete solution set;
2. a list of units generating `U(𝒜) = {u ∈ 𝒜^× : u^* u = 1}`,

whenever `h ∈ 𝒜^×` and `h^* = h` (`RepAlgInst.Spec`). From `F2RepAlg.norm_coset_twoG`
(characteristic `2`) and `F2RepAlg.norm_coset_oddG` (odd characteristic) applied to the image of
`𝒜` under `a ↦ (a, (a^*)ᵗ)`. -/
theorem represented_algebra_outputs : ∃ alg : RepAlgInst → RepAlgInst.Out,
    ComputableInPolyTime alg RepAlgInst.enc RepAlgInst.encOut ∧
      ∀ x : RepAlgInst, x.Valid → x.Spec (alg x) := by
  obtain ⟨alg2, h2PT, h2S⟩ := norm_coset_twoG
  obtain ⟨algO, hOPT, hOS⟩ := norm_coset_oddG
  have hc : ComputableInPolyTime (fun x : RepAlgInst => x.field.p == 2) RepAlgInst.enc
      encBool := by
    have hT : ComputableInPolyTime RepAlgInst.equivTuple RepAlgInst.enc RepAlgInst.encTuple :=
      ComputableInPolyTime.of_eq fun _ => by rw [RepAlgInst.enc, encOfEquiv_apply]
    have hp : ComputableInPolyTime (fun t : RepAlgInst.Tuple => t.1.1 == 2) RepAlgInst.encTuple
        encBool := by
      polytime
    exact hp.comp hT
  refine ⟨fun x => repOut (if x.field.p == 2 then alg2 (toNorm x) else algO (toNorm x)),
    repOut_polyTime.comp (ComputableInPolyTime.ite hc (h2PT.comp toNorm_polyTime)
      (hOPT.comp toNorm_polyTime)), fun x hx A σ hM hH => ?_⟩
  have hv := gvalid_toNorm hx hM hH
  obtain ⟨hF, hdeg, -, -, hb⟩ := hx
  by_cases hp2 : x.field.p = 2
  · have hif : (x.field.p == 2) = true := by simp [hp2]
    simp only [hif, ite_true]
    refine specAt_of_gspecN hF hH (h2S (toNorm x) (FA σ) ⟨hF, hp2, hv, ?_⟩)
    change x.field.p ^ (x.field.deg * x.m) ≤ x.budget
    rw [hdeg, one_mul]
    exact hb
  · have hif : (x.field.p == 2) = false := by simp [hp2]
    simp only [hif]
    exact specAt_of_gspecN hF hH (hOS (toNorm x) (FA σ) ⟨hF, hp2, hdeg, hv, hb⟩)

end GroupIso.MTC
