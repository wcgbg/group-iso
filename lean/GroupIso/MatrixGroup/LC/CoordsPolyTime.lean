import GroupIso.MatrixGroup.LC.CoordsAlg
import GroupIso.MatrixGroup.LC.LinkPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision

/-!
# `thm:large-component`, item 4: polynomial time of the coordinate algorithm

`matrix:local-structural-input-its-construction`. The polynomial-time certificate of `W3Coords.coordAlg`, for an order
algorithm `ordA` computable in polynomial time (`coordAlg_polyTime`). The powers `θ^i v` are an
iteration of `mulVecF` with states of bounded size (`powVec_polyTime`); the greedy `K`-basis is a
fold that adds at most `f` vectors per step (`kBasis_polyTime`).
-/

namespace GroupIso.MatrixGroup.W3Coords

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
open QTMTInst (encFVec encFMat)

/-! ### Sizes -/

/-- The bound `n (2 (2 p + 3) + 1)` on the encoded size of a vector of length `n` with entries
`[c]`, `c < max p 1`. -/
def vecBound (p n : ℕ) : ℕ := n * (2 * (2 * p + 3) + 1)

theorem dotRow_lt_max (p : ℕ) (A : FMat) (i : ℕ) (v : FVec) (n : ℕ) :
    dotRow p A i v n < max p 1 := by
  unfold dotRow
  have key : ∀ (l : List ℕ) (init : ℕ), init < max p 1 →
      l.foldl (fun acc j => (acc + FpLA.entry p A i j * velt v j) % max p 1) init < max p 1 := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons j l ih => intro init _; exact ih _ (Nat.mod_lt _ (by omega))
  exact key _ 0 (by omega)

theorem length_mulVecF_le (p n : ℕ) (A : FMat) (v : FVec) :
    (encFVec (mulVecF p n A v)).length ≤ vecBound p n := by
  unfold mulVecF vecBound
  refine (length_encList_le _ _ (b := 2 * p + 3) fun e he => ?_).trans (by simp)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  simp only [encList_cons, encList_nil, List.length_append, length_frame,
    encUnary_apply, List.length_replicate, List.length_nil]
  have := dotRow_lt_max p A i v n
  omega

theorem length_unitVec_le (p n l : ℕ) : (encFVec (unitVec n l)).length ≤ vecBound p n := by
  unfold unitVec vecBound
  refine (length_encList_le _ _ (b := 2 * p + 3) fun e he => ?_).trans (by simp)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  split_ifs <;> simp

theorem length_powVec_le (p n : ℕ) (θ : FMat) (v : FVec) (i : ℕ) :
    (encFVec (powVec p n θ v i)).length ≤ (encFVec v).length + vecBound p n := by
  cases i with
  | zero => simp [powVec]
  | succ i =>
    rw [powVec, Function.iterate_succ_apply']
    exact (length_mulVecF_le p n θ _).trans (by omega)

/-! ### Powers and orbits -/

theorem powVec_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat × FVec) × ℕ => powVec x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encFMat encFVec))) encUnary) encFVec := by
  have h := iterateWith (encIn := encPair (encPair encUnary (encPair encUnary
      (encPair encFMat encFVec))) encUnary) (encState := encFVec)
    (encPar := encPair encUnary (encPair encUnary encFMat))
    (par := fun x : (ℕ × ℕ × FMat × FVec) × ℕ => (x.1.1, x.1.2.1, x.1.2.2.1))
    (count := fun x => x.2) (init := fun x => x.1.2.2.2)
    (step := fun q v => mulVecF q.1 q.2.1 q.2.2 v) (by polytime) (by polytime) (by polytime)
    (by polytime) (bound := fun x => (encFVec x.1.2.2.2).length + vecBound x.1.1 x.1.2.1) ?_ ?_
  · exact h
  · have hv : PolyBounded (fun x : (ℕ × ℕ × FMat × FVec) × ℕ => (encPair (encPair encUnary
        (encPair encUnary (encPair encFMat encFVec))) encUnary x).length)
        (fun x => (encFVec x.1.2.2.2).length) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair]; omega
    have hp : PolyBounded (fun x : (ℕ × ℕ × FMat × FVec) × ℕ => (encPair (encPair encUnary
        (encPair encUnary (encPair encFMat encFVec))) encUnary x).length)
        (fun x => x.1.1) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hn : PolyBounded (fun x : (ℕ × ℕ × FMat × FVec) × ℕ => (encPair (encPair encUnary
        (encPair encUnary (encPair encFMat encFVec))) encUnary x).length)
        (fun x => x.1.2.1) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    unfold vecBound
    exact hv.add (hn.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hp).add
      (PolyBounded.const 3))).add (PolyBounded.const 1)))
  · intro x i _
    exact length_powVec_le _ _ _ _ i

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem powVec_polyTime' {p n i : γ → ℕ} {θ : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hθ : ComputableInPolyTime θ enc encFMat) (hv : ComputableInPolyTime v enc encFVec)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => powVec (p x) (n x) (θ x) (v x) (i x)) enc encFVec :=
  powVec_polyTime.comp (g := fun x => ((p x, n x, θ x, v x), i x))
    ((hp.prod (hn.prod (hθ.prod hv))).prod hi)

end Compositional

theorem orb_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat × FVec) × ℕ => orb x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encFMat encFVec))) encUnary)
    (encList encFVec) := by
  unfold orb
  exact mapWithInput (f := fun (x : (ℕ × ℕ × FMat × FVec) × ℕ) (i : ℕ) =>
    powVec x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 i) (by polytime) (by polytime)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem orb_polyTime' {p n k : γ → ℕ} {θ : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hθ : ComputableInPolyTime θ enc encFMat) (hv : ComputableInPolyTime v enc encFVec)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => orb (p x) (n x) (θ x) (v x) (k x)) enc (encList encFVec) :=
  orb_polyTime.comp (g := fun x => ((p x, n x, θ x, v x), k x))
    ((hp.prod (hn.prod (hθ.prod hv))).prod hk)

theorem fpRank_polyTime' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => FpLA.rank (p x) (n x) (m x) (A x)) enc encUnary :=
  FpLA.rank_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

theorem fpSolve_polyTime' {p n m : γ → ℕ} {A : γ → FMat} {b : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hb : ComputableInPolyTime b enc encFVec) :
    ComputableInPolyTime (fun x => FpLA.solve (p x) (n x) (m x) (A x) (b x)) enc
      (encOption encFVec) :=
  FpLA.solve_polyTime.comp (g := fun x => ((p x, n x, m x, A x), b x))
    ((hp.prod (hn.prod (hm.prod hA))).prod hb)

theorem fpMemSpan_polyTime' {p n : γ → ℕ} {vs : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun x => FpLA.memSpan (p x) (n x) (vs x) (w x)) enc encBool :=
  FpLA.memSpan_polyTime.comp (g := fun x => (p x, n x, vs x, w x)) (hp.prod (hn.prod (hvs.prod hw)))

end Compositional

/-! ### The field -/

theorem thOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × FVec => thOf x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encFMat := by
  unfold thOf
  polytime

theorem isPrim_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × FVec => isPrim x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encBool := by
  unfold isPrim
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × FVec => x.1.1)
      (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encUnary := by
    polytime
  have hn : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × FVec => x.1.2.1)
      (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encUnary := by
    polytime
  have hf : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × FVec => x.1.2.2.length)
      (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encUnary := by
    polytime
  have hM : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × FVec =>
      colsMatR x.1.2.1 (orb x.1.1 x.1.2.1 (thOf x.1.1 x.1.2.1 x.1.2.2 x.2) (unitVec x.1.2.1 0)
        x.1.2.2.length))
      (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encFMat := by
    have ht := thOf_polyTime
    have hu := unitVec_polyTime
    polytime
  have hr := fpRank_polyTime' hp hn hf hM
  polytime

theorem primElt_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec => primElt x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec)))) encFMat := by
  unfold primElt
  have hfind : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FVec =>
      (allVecs x.1 x.2.2.2.length x.2.2.1).find? fun c => isPrim x.1 x.2.1 x.2.2.2 c)
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec))))
      (encOption encFVec) :=
    findWith (test := fun q : (ℕ × ℕ × List FVec) × FVec => isPrim q.1.1 q.1.2.1 q.1.2.2 q.2)
      (par := fun x : ℕ × ℕ × ℕ × List FVec => (x.1, x.2.1, x.2.2.2))
      isPrim_polyTime (by polytime) (by have := allVecs_polyTime; polytime)
  have hc : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FVec =>
      ((allVecs x.1 x.2.2.2.length x.2.2.1).find? fun c => isPrim x.1 x.2.1 x.2.2.2 c).getD [])
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec)))) encFVec :=
    optionGetDWithInput hfind (const _)
  exact thOf_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × List FVec =>
    ((x.1, x.2.1, x.2.2.2),
      ((allVecs x.1 x.2.2.2.length x.2.2.1).find? fun c => isPrim x.1 x.2.1 x.2.2.2 c).getD []))
    (by polytime)

theorem polyCoeffs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => polyCoeffs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFVec := by
  unfold polyCoeffs
  have hu := unitVec_polyTime
  have hs : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat =>
      FpLA.solve x.1 x.2.1 x.2.2.1 (colsMatR x.2.1 (orb x.1 x.2.1 x.2.2.2 (unitVec x.2.1 0) x.2.2.1))
        (powVec x.1 x.2.1 x.2.2.2 (unitVec x.2.1 0) x.2.2.1))
      (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) (encOption encFVec) :=
    fpSolve_polyTime' (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact optionGetDWithInput hs (const _)

theorem polyOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => polyOf x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) (encList encUnary) := by
  unfold polyOf
  have := polyCoeffs_polyTime
  polytime

/-! ### The greedy basis -/

/-- The encoded size of the orbit of a unit vector. -/
theorem length_orb_unit_le (p n f l : ℕ) (θ : FMat) :
    (encList encFVec (orb p n θ (unitVec n l) f)).length ≤ f * (2 * (2 * vecBound p n) + 1) := by
  refine (length_encList_le _ _ (b := 2 * vecBound p n) fun v hv => ?_).trans (by simp [orb])
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
  have := length_powVec_le p n θ (unitVec n l) i
  have := length_unitVec_le p n l
  omega

theorem kStep_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × ℕ × FMat) × (ℕ × List FVec)) × ℕ =>
      kStep x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2 x.2)
    (encPair (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat)))
      (encPair encUnary (encList encFVec))) encUnary) (encPair encUnary (encList encFVec)) := by
  unfold kStep
  have hu := unitVec_polyTime
  refine ite' (fpMemSpan_polyTime' (by polytime) (by polytime) (by polytime) (by polytime))
    (by polytime) ?_
  polytime

theorem kBasis_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => kBasis x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat)))
    (encPair encUnary (encList encFVec)) := by
  unfold kBasis
  refine foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encUnary (encList encFVec))
    (encP := encPair encUnary (encPair encUnary (encPair encUnary encFMat)))
    (par := fun x : ℕ × ℕ × ℕ × FMat => x) (list := fun x => List.range x.2.1)
    (init := fun _ => (0, [])) (step := fun q st l => kStep q.1 q.2.1 q.2.2.1 q.2.2.2 st l)
    id' (by polytime) (by polytime) kStep_polyTime
    (growth := fun x => 2 + x.2.2.1 * (2 * (2 * vecBound x.1 x.2.1) + 1)) ?_ ?_
  · have hp : PolyBounded (fun x : ℕ × ℕ × ℕ × FMat =>
        (encPair encUnary (encPair encUnary (encPair encUnary encFMat)) x).length)
        (fun x => x.1) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hn : PolyBounded (fun x : ℕ × ℕ × ℕ × FMat =>
        (encPair encUnary (encPair encUnary (encPair encUnary encFMat)) x).length)
        (fun x => x.2.1) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hf : PolyBounded (fun x : ℕ × ℕ × ℕ × FMat =>
        (encPair encUnary (encPair encUnary (encPair encUnary encFMat)) x).length)
        (fun x => x.2.2.1) := PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    unfold vecBound
    exact (PolyBounded.const 2).add (hf.mul (((PolyBounded.const 2).mul ((PolyBounded.const 2).mul
      (hn.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hp).add
        (PolyBounded.const 3))).add (PolyBounded.const 1))))).add (PolyBounded.const 1)))
  · intro x st l _
    unfold kStep
    split_ifs
    · omega
    · have := length_orb_unit_le x.1 x.2.1 x.2.2.1 l x.2.2.2
      simp only [length_encPair, length_encList_append, encUnary_apply, List.length_replicate]
      omega

/-! ### Coordinates -/

theorem unitCoords_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => unitCoords x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encFVec) := by
  unfold unitCoords
  have := colsMatR_polyTime
  exact mapWithInput (f := fun (x : ℕ × ℕ × List FVec) (l : ℕ) =>
    solveUnit x.1 x.2.1 (colsMatR x.2.1 x.2.2) l) (by polytime)
    (solveUnit_polyTime.comp (g := fun q : (ℕ × ℕ × List FVec) × ℕ =>
      ((q.1.1, q.1.2.1, colsMatR q.1.2.1 q.1.2.2), q.2)) (by polytime))

theorem xiOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × List FVec => xiOf x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) (encList encFVec))
    encFMat := by
  unfold xiOf
  have := unitCoords_polyTime
  polytime

theorem natCoords_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => natCoords x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat))))
    (encPair (encList encUnary) (encPair encUnary (encPair encFMat (encList encFMat)))) := by
  let E := encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))
  have hp : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat => x.1) E encUnary := by polytime
  have hn : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat => x.2.1) E encUnary := by
    polytime
  have hb : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat => x.2.2.1) E encUnary := by
    polytime
  have hxs : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat => x.2.2.2) E
      (encList encFMat) := by polytime
  have hCb : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))) E (encList encFVec) :=
    interBasis_polyTime' hp hn hn (by polytime)
  have hf : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length) E encUnary :=
    (length_list _).comp hCb
  have hθ : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      primElt x.1 x.2.1 x.2.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X)))) E
      encFMat :=
    primElt_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × List FMat =>
      (x.1, x.2.1, x.2.2.1, interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))
      (hp.prod (hn.prod (hb.prod hCb)))
  have hpoly : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      polyOf x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
        (primElt x.1 x.2.1 x.2.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X)))))
      E (encList encUnary) :=
    polyOf_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × List FMat =>
      (x.1, x.2.1, (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length,
        primElt x.1 x.2.1 x.2.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X)))))
      (hp.prod (hn.prod (hf.prod hθ)))
  have hkb : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
        (primElt x.1 x.2.1 x.2.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X)))))
      E (encPair encUnary (encList encFVec)) :=
    kBasis_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × List FMat =>
      (x.1, x.2.1, (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length,
        primElt x.1 x.2.1 x.2.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X)))))
      (hp.prod (hn.prod (hf.prod hθ)))
  have ha := (fst _ _).comp hkb
  have hSv := (snd _ _).comp hkb
  have hξ : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      xiOf x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
        (kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
          (primElt x.1 x.2.1 x.2.2.1
            (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))).1
        (kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
          (primElt x.1 x.2.1 x.2.2.1
            (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))).2) E encFMat :=
    xiOf_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × List FMat =>
      ((x.1, x.2.1, (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length,
        (kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
          (primElt x.1 x.2.1 x.2.2.1
            (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))).1),
        (kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
          (primElt x.1 x.2.1 x.2.2.1
            (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))).2))
      ((hp.prod (hn.prod (hf.prod ha))).prod hSv)
  have hnat : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      x.2.2.2.map (LCLink.natMat ⟨x.1, polyOf x.1 x.2.1
        (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
        (primElt x.1 x.2.1 x.2.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))⟩
        (kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
          (primElt x.1 x.2.1 x.2.2.1
            (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))).1 x.2.1
        (xiOf x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
          (kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
            (primElt x.1 x.2.1 x.2.2.1
              (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))).1
          (kBasis x.1 x.2.1 (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))).length
            (primElt x.1 x.2.1 x.2.2.1
              (interBasis x.1 x.2.1 x.2.1 (x.2.2.2.map fun X => (X, X))))).2)))
      E (encList encFMat) := by
    have hpar := (hp.prod hpoly).prod (ha.prod (hn.prod hξ))
    exact mapWithInput hxs (LCLink.natMat_polyTime.comp
      (g := fun q : (ℕ × ℕ × ℕ × List FMat) × FMat => (((q.1.1, polyOf q.1.1 q.1.2.1
        (interBasis q.1.1 q.1.2.1 q.1.2.1 (q.1.2.2.2.map fun X => (X, X))).length
        (primElt q.1.1 q.1.2.1 q.1.2.2.1
          (interBasis q.1.1 q.1.2.1 q.1.2.1 (q.1.2.2.2.map fun X => (X, X))))),
        (kBasis q.1.1 q.1.2.1 (interBasis q.1.1 q.1.2.1 q.1.2.1
          (q.1.2.2.2.map fun X => (X, X))).length (primElt q.1.1 q.1.2.1 q.1.2.2.1
            (interBasis q.1.1 q.1.2.1 q.1.2.1 (q.1.2.2.2.map fun X => (X, X))))).1, q.1.2.1,
        xiOf q.1.1 q.1.2.1 (interBasis q.1.1 q.1.2.1 q.1.2.1 (q.1.2.2.2.map fun X => (X, X))).length
          (kBasis q.1.1 q.1.2.1 (interBasis q.1.1 q.1.2.1 q.1.2.1
            (q.1.2.2.2.map fun X => (X, X))).length (primElt q.1.1 q.1.2.1 q.1.2.2.1
              (interBasis q.1.1 q.1.2.1 q.1.2.1 (q.1.2.2.2.map fun X => (X, X))))).1
          (kBasis q.1.1 q.1.2.1 (interBasis q.1.1 q.1.2.1 q.1.2.1
            (q.1.2.2.2.map fun X => (X, X))).length (primElt q.1.1 q.1.2.1 q.1.2.2.1
              (interBasis q.1.1 q.1.2.1 q.1.2.1 (q.1.2.2.2.map fun X => (X, X))))).2), q.2))
      ((hpar.comp (fst _ _)).prod (snd _ _)))
  exact hpoly.prod (ha.prod (hξ.prod hnat))

/-! ### The test and the algorithm -/

theorem permOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => permOf x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) PermGrp.enc := by
  unfold permOf
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      (allVecs x.1 x.2.1 x.2.2.1).length)
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encUnary :=
    (length_list _).comp (allVecs_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × List FMat =>
      (x.1, x.2.1, x.2.2.1)) (by polytime))
  have h2 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      x.2.2.2.map (LCLinks.vecPermL x.1 x.2.1 x.2.2.1))
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encPermLs :=
    mapWithInput (f := fun (x : ℕ × ℕ × ℕ × List FMat) (A : FMat) =>
      LCLinks.vecPermL x.1 x.2.1 x.2.2.1 A) (by polytime)
      (LCLinks.vecPermL_polyTime.comp (g := fun q : (ℕ × ℕ × ℕ × List FMat) × FMat =>
        (q.1.1, q.1.2.1, q.1.2.2.1, q.2)) (by polytime))
  exact LC.permGrp_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × List FMat =>
    ((allVecs x.1 x.2.1 x.2.2.1).length, x.2.2.2.map (LCLinks.vecPermL x.1 x.2.1 x.2.2.1)))
    (h1.prod h2)

variable {ordA : PermGrp → ℕ}

theorem isClassicalTest_polyTime (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat =>
      isClassicalTest ordA x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encBool := by
  unfold isClassicalTest
  have hp : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat => x.1)
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encUnary := by
    polytime
  have he : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List FMat => x.2.1 + 2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encUnary := by
    polytime
  have hN := hord.comp (g := fun x : ℕ × ℕ × ℕ × List FMat => permOf x.1 x.2.1 x.2.2.1 x.2.2.2)
    permOf_polyTime
  exact binary_lt' (binary_mod.comp (hN.prod (binary_pow' (unary_to_binary.comp hp) he)))
    (unary_to_binary.comp (const 1))

theorem coordsOf_polyTime (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat =>
      coordsOf ordA x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encFVec) (encPair (encList encFVec) (encList encFMat))))
      LC.encCoordOut := by
  unfold coordsOf
  let E := encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList encFVec) (encPair (encList encFVec) (encList encFMat)))
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat =>
      x.1.1) E encUnary := by polytime
  have hb : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat =>
      x.1.2.2) E encUnary := by polytime
  have hn : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat =>
      x.2.1.length) E encUnary := by polytime
  have hxs : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat =>
      x.2.2.2.map (LCLink.blockMat x.1.1 x.1.2.1 x.2.1 x.2.2.1)) E (encList encFMat) :=
    mapWithInput (f := fun (x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat) (M : FMat) =>
      LCLink.blockMat x.1.1 x.1.2.1 x.2.1 x.2.2.1 M) (by polytime)
      (LCLink.blockMat_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ) × List FVec × List FVec ×
        List FMat) × FMat => ((q.1.1.1, q.1.1.2.1, q.1.2.1, q.1.2.2.1), q.2)) (by polytime))
  have htest := (isClassicalTest_polyTime hord).comp
    (g := fun x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat =>
      (x.1.1, x.2.1.length, x.1.2.2, x.2.2.2.map (LCLink.blockMat x.1.1 x.1.2.1 x.2.1 x.2.2.1)))
    (hp.prod (hn.prod (hb.prod hxs)))
  have hnc := natCoords_polyTime.comp
    (g := fun x : (ℕ × ℕ × ℕ) × List FVec × List FVec × List FMat =>
      (x.1.1, x.2.1.length, x.1.2.2, x.2.2.2.map (LCLink.blockMat x.1.1 x.1.2.1 x.2.1 x.2.2.1)))
    (hp.prod (hn.prod (hb.prod hxs)))
  exact ite' htest ((optionSome _).comp hnc) (const _)

/-- **The algorithm of `classical_coords` runs in polynomial time.** -/
theorem coordAlg_polyTime (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (coordAlg ordA)
      (encPair (encPair LargeCompInst.enc (encList LC.encLocalOut)) encUnary) LC.encCoordOut := by
  unfold coordAlg
  let E := encPair (encPair LargeCompInst.enc (encList LC.encLocalOut)) encUnary
  have hJ : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × ℕ => x.1.1) E
      LargeCompInst.enc := (fst _ _).comp (fst _ _)
  have hloc : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × ℕ =>
      x.1.2.getD x.2 none) E LC.encLocalOut :=
    listGetDWithInput (list := fun x : (LargeCompInst × List LocalOut) × ℕ => x.1.2)
      (index := fun x => x.2) ((snd _ _).comp (fst _ _)) (snd _ _) none
  have hlw : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × ℕ =>
      (x.1.2.getD x.2 none).getD ([], [])) E
      (encPair (encList encFMat) (encList (encList encFVec))) :=
    optionGetDWithInput hloc (const _)
  have hc0 : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × ℕ =>
      ((x.1.2.getD x.2 none).getD ([], [])).2.getD 0 []) E (encList encFVec) :=
    listGetDWithInput (list := fun x : (LargeCompInst × List LocalOut) × ℕ =>
      ((x.1.2.getD x.2 none).getD ([], [])).2) (index := fun _ => 0) ((snd _ _).comp hlw)
      (const 0) []
  have hL : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × ℕ =>
      LCLink.lSpan x.1.1.flag x.2) E (encList encFVec) :=
    LCLink.lSpan_polyTime.comp (g := fun x : (LargeCompInst × List LocalOut) × ℕ =>
      (x.1.1.flag, x.2)) ((LC.flag_polyTime.comp hJ).prod (snd _ _))
  have hargs : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × ℕ =>
      ((x.1.1.base.p, x.1.1.base.d, x.1.1.base.budget),
        ((x.1.2.getD x.2 none).getD ([], [])).2.getD 0 [], LCLink.lSpan x.1.1.flag x.2,
        ((x.1.2.getD x.2 none).getD ([], [])).1)) E
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encFVec) (encPair (encList encFVec) (encList encFMat)))) :=
    ((LC.p_polyTime.comp hJ).prod ((LC.d_polyTime.comp hJ).prod (LC.budget_polyTime.comp hJ))).prod
      (hc0.prod (hL.prod ((fst _ _).comp hlw)))
  exact ite' (optionIsSome hloc) ((coordsOf_polyTime hord).comp
    (g := fun x : (LargeCompInst × List LocalOut) × ℕ =>
      ((x.1.1.base.p, x.1.1.base.d, x.1.1.base.budget),
        ((x.1.2.getD x.2 none).getD ([], [])).2.getD 0 [], LCLink.lSpan x.1.1.flag x.2,
        ((x.1.2.getD x.2 none).getD ([], [])).1)) hargs) (const _)

end GroupIso.MatrixGroup.W3Coords
