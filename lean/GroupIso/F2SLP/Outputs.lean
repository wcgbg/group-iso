import GroupIso.F2SLP.TransSLP
import GroupIso.Deg2.Problem
import GroupIso.Deg2.Ctrl.MainWeak
import GroupIso.Deg2.Alg2.FibPolyTime
import GroupIso.MTC.Deg1
import GroupIso.ThreeTensor.Deg3

/-!
# Transporter answers with straight-line programs

`prelim:group-encoding`: "All subgroup generators, witnesses, and kernel elements are returned in the
original group encoding, with straight-line programs in `𝒮` as defined below" (straight-line
programs: `prelim:permutation-model`).

The transporter theorems of the formalization return the witness and the source-stabilizer
generators as permutations of `H = ⟨𝒮⟩ ≤ Sym(m)` (`TransOut`). Here they are extended to return,
in addition, one straight-line program in `𝒮` for each listed element (`F2SLP.TransSLPSpec`),
still in polynomial time (`F2SLP.with_slp`, from constructive membership
`Cited.sims71_membership`):

* `qtmt_with_slp`: for any polynomial-time algorithm that solves quotient tensor module transporter
  instances on a class of valid inputs;
* `GroupIso.MTC.thm_deg1_slp` (**`thm:deg1`**, `thm:deg1`, with straight-line programs);
* `GroupIso.Deg2.thm_deg2_slp` (**`thm:deg2`**, `thm:deg2`);
* `GroupIso.ThreeTensor.thm_deg3_slp` (**`thm:deg3`**, `tensor:zero-block-reduction`);
* `GroupIso.Deg2.transport_degree_two_evaluation_slp` (**`transport:degree-two-evaluation`**,
  `transport:degree-two-evaluation`) and its variant under the weaker separation hypothesis
  (`transport_degree_two_evaluation_weak_slp`, `evaluation:weaker-exclusion`).

The same composition applies to every other transporter algorithm on permutation-group inputs:
the listed outputs lie in the input group, so constructive membership gives their programs.
-/

namespace GroupIso.F2SLP

open Turing.MultiTapeTM ComputableInPolyTime

/-- **Quotient tensor module transporter answers with straight-line programs** (`prelim:group-encoding`). If `alg` is polynomial-time and, on every input of a class `V`, the instance is valid
over some decoding and `alg` returns a correct answer, then there is a polynomial-time algorithm
returning the same answer together with a straight-line program in the generators of `H` for each
listed element. -/
theorem qtmt_with_slp {alg : QTMTInst → TransOut}
    (halg : ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut) {V : QTMTInst → Prop}
    (hV : ∀ I, V I → ∃ (K : Type) (_ : CommRing K) (dec : FElt → K) (k : ℕ),
      I.ValidOver dec k ∧ I.SpecOver dec (alg I)) :
    ∃ alg' : QTMTInst → TransOut × List SLP,
      ComputableInPolyTime alg' QTMTInst.enc (encPair QTMTInst.encOut (encList SLP.enc)) ∧
        ∀ I, V I → (alg' I).1 = alg I ∧ TransSLPSpec I.m I.gens (alg I) (alg' I).2 :=
  with_slp halg Deg2.Alg2.permGrpOf_polyTime fun I hI => by
    obtain ⟨K, _, dec, k, hv, hs⟩ := hV I hI
    exact mem_of_specOver hv hs

end GroupIso.F2SLP

namespace GroupIso.MTC

open Turing.MultiTapeTM

/-- **`thm:deg1` with straight-line programs** (`thm:deg1` with the output convention
`prelim:group-encoding`): the complete transporter of a degree-1 quotient tensor module transporter instance
over `F_q`, with a straight-line program in the generators of `H` for the witness and each
stabilizer generator, in polynomial time. -/
theorem thm_deg1_slp : ∃ alg : QTMTInst → TransOut × List SLP,
    ComputableInPolyTime alg QTMTInst.enc (encPair QTMTInst.encOut (encList SLP.enc)) ∧
      ∀ x : QTMTInst, x.ValidFq 1 →
        x.SpecFq (alg x).1 ∧ F2SLP.TransSLPSpec x.m x.gens (alg x).1 (alg x).2 := by
  obtain ⟨alg, hpt, hspec⟩ := thm_deg1
  obtain ⟨alg', hpt', h'⟩ := F2SLP.qtmt_with_slp hpt (V := fun x => x.ValidFq 1)
    fun x hx => ⟨_, inferInstance, x.field.dec, 1, hx.2, hspec x hx⟩
  refine ⟨alg', hpt', fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h' x hx
  rw [h1]
  exact ⟨hspec x hx, h2⟩

end GroupIso.MTC

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`thm:deg2` with straight-line programs** (`thm:deg2` with the output convention
`prelim:group-encoding`): the complete transporter of a degree-2 quotient tensor module transporter instance
over `F_p`, with a straight-line program in the generators of `H` for the witness and each
stabilizer generator, in polynomial time (`p^{O(d)} poly(ℓ, log p)` through the unary budget). -/
theorem thm_deg2_slp : ∃ alg : QTMTInst → TransOut × List SLP,
    ComputableInPolyTime alg QTMTInst.enc (encPair QTMTInst.encOut (encList SLP.enc)) ∧
      ∀ I, def_QTMT_deg2 I →
        I.SpecFp (alg I).1 ∧ F2SLP.TransSLPSpec I.m I.gens (alg I).1 (alg I).2 := by
  obtain ⟨alg, hpt, hspec⟩ := thm_deg2
  obtain ⟨alg', hpt', h'⟩ := F2SLP.qtmt_with_slp hpt (V := def_QTMT_deg2)
    fun I hI => ⟨_, inferInstance, decFp I.field.p, 2, hI.2.2, hspec I hI⟩
  refine ⟨alg', hpt', fun I hI => ?_⟩
  obtain ⟨h1, h2⟩ := h' I hI
  rw [h1]
  exact ⟨hspec I hI, h2⟩

/-- Evaluation-problem answers with straight-line programs in the generators of `H`. -/
theorem eval_with_slp {alg : EvalQTMTInst → TransOut}
    (halg : ComputableInPolyTime alg EvalQTMTInst.enc QTMTInst.encOut) {V : EvalQTMTInst → Prop}
    (hV : ∀ I, V I → ∃ r, I.base.ValidFp r ∧ I.base.SpecFp (alg I)) :
    ∃ alg' : EvalQTMTInst → TransOut × List SLP,
      ComputableInPolyTime alg' EvalQTMTInst.enc (encPair QTMTInst.encOut (encList SLP.enc)) ∧
        ∀ I, V I → I.base.SpecFp (alg' I).1 ∧
          F2SLP.TransSLPSpec I.base.m I.base.gens (alg' I).1 (alg' I).2 := by
  obtain ⟨alg', hpt', h'⟩ := F2SLP.with_slp halg (Alg2.permGrpOf_polyTime.comp W4Eval.base_pt)
    (Valid := V) (grpOf := fun I => ⟨I.base.m, I.base.gens⟩) fun I hI => by
      obtain ⟨r, hv, hs⟩ := hV I hI
      exact F2SLP.mem_of_specOver hv.2.2 hs
  refine ⟨alg', hpt', fun I hI => ?_⟩
  obtain ⟨h1, h2⟩ := h' I hI
  rw [h1]
  obtain ⟨r, -, hs⟩ := hV I hI
  exact ⟨hs, h2⟩

/-- **`transport:degree-two-evaluation` with straight-line programs** (`transport:degree-two-evaluation` with the
output convention `prelim:group-encoding`). -/
theorem transport_degree_two_evaluation_slp (r κ β : ℕ) : ∃ C₀ : ℕ, ∀ C ≥ C₀,
    ∃ alg : EvalQTMTInst → TransOut × List SLP,
      ComputableInPolyTime alg EvalQTMTInst.enc (encPair QTMTInst.encOut (encList SLP.enc)) ∧
        ∀ I : EvalQTMTInst, I.Valid r κ β C → I.base.SpecFp (alg I).1 ∧
          F2SLP.TransSLPSpec I.base.m I.base.gens (alg I).1 (alg I).2 := by
  obtain ⟨C₀, h⟩ := transport_degree_two_evaluation r κ β
  refine ⟨C₀, fun C hC => ?_⟩
  obtain ⟨alg, hpt, hspec⟩ := h C hC
  exact eval_with_slp hpt fun I hI => ⟨r, hI.base, hspec I hI⟩

/-- **`transport:degree-two-evaluation` under the weaker separation hypothesis, with
straight-line programs** (`evaluation:weaker-exclusion` with the output convention `prelim:group-encoding`). -/
theorem transport_degree_two_evaluation_weak_slp (r κ β : ℕ) : ∃ C₀ : ℕ, ∀ C ≥ C₀,
    ∃ alg : EvalQTMTInst → TransOut × List SLP,
      ComputableInPolyTime alg EvalQTMTInst.enc (encPair QTMTInst.encOut (encList SLP.enc)) ∧
        ∀ I : EvalQTMTInst, I.ValidW r κ β C → I.base.SpecFp (alg I).1 ∧
          F2SLP.TransSLPSpec I.base.m I.base.gens (alg I).1 (alg I).2 := by
  obtain ⟨C₀, h⟩ := transport_degree_two_evaluation_weak r κ β
  refine ⟨C₀, fun C hC => ?_⟩
  obtain ⟨alg, hpt, hspec⟩ := h C hC
  exact eval_with_slp hpt fun I hI => ⟨r, hI.base, hspec I hI⟩

end GroupIso.Deg2

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM

/-- **`thm:deg3` with straight-line programs** (`tensor:zero-block-reduction` with the output convention
`prelim:group-encoding`): the complete transporter of a degree-3 quotient tensor module transporter instance
over `F_p`, with a straight-line program in the generators of `H` for the witness and each
stabilizer generator, in polynomial time. -/
theorem thm_deg3_slp : ∃ alg : QTMTInst → TransOut × List SLP,
    ComputableInPolyTime alg QTMTInst.enc (encPair QTMTInst.encOut (encList SLP.enc)) ∧
      ∀ I : QTMTInst, def_QTMT_deg3 I →
        I.SpecFp (alg I).1 ∧ F2SLP.TransSLPSpec I.m I.gens (alg I).1 (alg I).2 := by
  obtain ⟨alg, hpt, hspec⟩ := thm_deg3
  obtain ⟨alg', hpt', h'⟩ := F2SLP.qtmt_with_slp hpt (V := def_QTMT_deg3)
    fun I hI => ⟨_, inferInstance, decFp I.field.p, 3, hI.2.2, hspec I hI⟩
  refine ⟨alg', hpt', fun I hI => ?_⟩
  obtain ⟨h1, h2⟩ := h' I hI
  rw [h1]
  exact ⟨hspec I hI, h2⟩

end GroupIso.ThreeTensor
