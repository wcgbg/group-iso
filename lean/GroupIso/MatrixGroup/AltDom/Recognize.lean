import GroupIso.MatrixGroup.AltDom.Item1
import GroupIso.MatrixGroup.LC.Steps

/-!
# `thm:alternating-dominant-actions`: recognising the alternating blocks

`sec:matrix-alternating-dominant` (the alternating blocks), with the type of the standard constituent supplied
by `thm:large-component` (`matrix:local-structural-input-its-construction`). The sub-step `alt_recognize` moved here
unchanged from `GroupIso.MatrixGroup.AltDom.Steps` (its proof uses `W3AltDom.not_alt_of_classical`
and `W3AltDom.classical_of_not_alt` of `GroupIso.MatrixGroup.AltDom.Item1`, which imports that
module, and the recognition of classical blocks `LC.classical_coords`).

* `recAlg`: the algorithm, from the algorithm `cls` of `LC.classical_coords`; `recAlg_polyTime`,
  `recAlg_spec`.
* `alt_recognize`: proved, with `c₁ = max 69 c₁'` (`c₁'` the constant of `LC.classical_coords`).

The proof deviates from the sketch in the docstring of `alt_recognize` (the letter recovery of
`app:matrix-alternating-realization`): by item 1 of `thm:large-component` the standard constituent
of an unbounded block is classical or fully deleted, the two exclude each other for `c₀ ≥ 69`
(`not_alt_of_classical`), and `LC.classical_coords` decides whether it is classical. So a block is
alternating exactly when it is unbounded and `LC.classical_coords` returns no coordinates.
-/

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup

/-- **The recognition of the alternating blocks**: the block has a local component (it is
unbounded) and the recognition `cls` of classical blocks (`LC.classical_coords`) returns no
coordinates. -/
def recAlg (cls : (LargeCompInst × List LocalOut) × ℕ → CoordOut) (q : AltDomInst × ℕ) : Bool :=
  (locGet q.1 q.2).isSome && !(cls ((q.1.base, q.1.comp.1), q.2)).isSome

/-- **`recAlg` runs in polynomial time.** -/
theorem recAlg_polyTime {cls : (LargeCompInst × List LocalOut) × ℕ → CoordOut}
    (hcls : ComputableInPolyTime cls (encPair (encPair LargeCompInst.enc (encList LC.encLocalOut))
      encUnary) LC.encCoordOut) :
    ComputableInPolyTime (recAlg cls) (encPair AltDomInst.enc encUnary) encBool := by
  have hin : ComputableInPolyTime (fun q : AltDomInst × ℕ => ((q.1.base, q.1.comp.1), q.2))
      (encPair AltDomInst.enc encUnary)
      (encPair (encPair LargeCompInst.enc (encList LC.encLocalOut)) encUnary) :=
    ((base_polyTime.comp (fst _ _)).prod ((fst _ _).comp (comp_polyTime.comp (fst _ _)))).prod
      (snd _ _)
  have hc : ComputableInPolyTime (fun q : AltDomInst × ℕ => (cls ((q.1.base, q.1.comp.1), q.2)))
      (encPair AltDomInst.enc encUnary) LC.encCoordOut :=
    hcls.comp (g := fun q : AltDomInst × ℕ => ((q.1.base, q.1.comp.1), q.2)) hin
  have hcs : ComputableInPolyTime (fun q : AltDomInst × ℕ =>
      (cls ((q.1.base, q.1.comp.1), q.2)).isSome) (encPair AltDomInst.enc encUnary) encBool :=
    (by polytime : ComputableInPolyTime (fun x : CoordOut => x.isSome) LC.encCoordOut
      encBool).comp hc
  exact (by polytime : ComputableInPolyTime (fun x : Bool × Bool => x.1 && !x.2)
      (encPair encBool encBool) encBool).comp
    (g := fun q : AltDomInst × ℕ =>
      ((locGet q.1 q.2).isSome, (cls ((q.1.base, q.1.comp.1), q.2)).isSome))
    (locGet_isSome_polyTime.prod hcs)

/-- **Correctness of `recAlg`** for `c₀ ≥ 69`, given the specification of the recognition of
classical blocks. -/
theorem recAlg_spec {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀)
    {cls : (LargeCompInst × List LocalOut) × ℕ → CoordOut}
    (hcls : ∀ J : LargeCompInst, J.Valid → ∀ (loc : List LocalOut) (s : ℕ), s < FlagOut.t J.flag →
      LocalSpec J.base.H J.flag c₀ s (loc.getD s none) →
      (IsClassicalLocal J.base.H J.flag loc s →
        CoordSpec J.base.H J.flag loc s (cls ((J, loc), s))) ∧
      (¬ IsClassicalLocal J.base.H J.flag loc s → cls ((J, loc), s) = none))
    (J : AltDomInst) (hJ : J.Valid c₀ C_star) (s : ℕ) (hs : s < FlagOut.t J.base.flag) :
    (recAlg cls (J, s) = true ↔ IsAltLocal J.base.base.H J.base.flag J.comp.1 s) := by
  obtain ⟨hV, hcomp⟩ := hJ
  have : Fact J.base.base.p.Prime := ⟨hV.1.prime⟩
  have hloc := hcomp.item1 s hs
  obtain ⟨hcl1, hcl2⟩ := hcls J.base hV J.comp.1 s hs hloc
  unfold recAlg locGet
  dsimp only
  cases hsw : J.comp.1.getD s none with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨sg, w, hsw', -⟩
    rw [hsw] at hsw'
    exact absurd hsw' (by simp)
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    simp only [Option.isSome_some, Bool.true_and, Bool.not_eq_true', Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none]
    constructor
    · intro hnone
      by_contra hna
      have hcl := classical_of_not_alt hsw hloc hna
      have hc := hcl1 hcl
      rw [hnone] at hc
      exact hc
    · intro halt
      by_contra hne
      exact not_alt_of_classical hV.2 hc₀ hs hloc
        (by_contra fun hncl => hne (hcl2 hncl)) halt

/-- **Recognising the alternating blocks** (`sec:matrix-alternating-dominant`: "Call an unbounded block `W_i`
alternating if `X_i = U_{a_i}` is the fully deleted permutation module for `Alt_{a_i}`"). For
sufficiently large `c₀`, given `H ≤ GL(d, p)`, the data of `thm:large-component` and a block
index `s`, one can decide in time `p^{O(d)}·poly(insize)` whether the local component of the
block `s` is alternating, i.e. whether its standard constituent `X_s` is a fully deleted
permutation module (`IsAltLocal`).

Moved unchanged from `GroupIso.MatrixGroup.AltDom.Steps`. Proof (`recAlg`): by item 1 of
`thm:large-component` the standard constituent `X_s` of an unbounded block is a natural classical
module or a fully deleted permutation module (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `thm:large-component`); for `c₀ ≥ 69` an
unbounded alternating block is not classical (`not_alt_of_classical`, from
`LCSel.cqNonalt_of_classical` and `LCSel.not_cqNonalt_of_alt`); and `LC.classical_coords`
(`matrix:local-structural-input-its-construction`) decides whether `X_s` is classical. So the block is alternating exactly when
it has a local component and `LC.classical_coords` returns no coordinates. This replaces the letter
recovery of `app:matrix-alternating-realization` as a type test; the paper
treats the type of the standard constituent as known.

Cited input: `Cited.sims71_order`, through `LC.classical_coords`. -/
theorem alt_recognize : ∃ c₁ : ℕ, ∀ c₀ ≥ c₁, ∃ C₁ : ℕ, ∀ C_star ≥ C₁,
    ∃ alg : AltDomInst × ℕ → Bool,
      ComputableInPolyTime alg (encPair AltDomInst.enc encUnary) encBool ∧
      ∀ J : AltDomInst, J.Valid c₀ C_star → ∀ s < FlagOut.t J.base.flag,
        (alg (J, s) = true ↔ IsAltLocal J.base.base.H J.base.flag J.comp.1 s) := by
  obtain ⟨c₁', hcc⟩ := LC.classical_coords
  refine ⟨max 69 c₁', fun c₀ hc₀ => ?_⟩
  obtain ⟨cls, hclsP, hcls⟩ := hcc c₀ (le_trans (le_max_right _ _) hc₀)
  exact ⟨0, fun C_star _ => ⟨recAlg cls, recAlg_polyTime hclsP,
    fun J hJ s hs => recAlg_spec (le_trans (le_max_left _ _) hc₀) hcls J hJ s hs⟩⟩

end GroupIso.MatrixGroup.W3AltDom
