import GroupIso.GroupIsoSec.CohomTransport.SylowAlg.Grow
import GroupIso.GroupIsoSec.CohomTransport.Union

/-!
# The orbit of a Sylow subgroup, its stabilizer and the cosets: definitions

`group:restriction-sylow-subgroup`: "compute the stabilizer `K = {g ∈ Γ : β_g(S) = S}` and representatives of
`Γ/K` by orbit search". `Γ` acts on the subsets of `Q` through `β`; the orbit of the Sylow
subgroup `S` consists of Sylow subgroups, so it has at most `|Q|` elements.

* `orbitL`: the orbit by breadth-first search, as pairs `(β_t(S), t)`; the elements are processed
  in order, each with every generator of `Γ`.
* `kgensL`: the Schreier generators `t_j⁻¹ g_r t_i` of `K`, where `β_{g_r}(β_{t_i}(S)) =
  β_{t_j}(S)`.
* `cosetsAlg`: the Sylow subgroup, the generators of `K` and the representatives `t_i`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable

/-- The image of a listed subset of `Fin n` under the map listed by `b`. -/
def imgB (n : ℕ) (b : List ℕ) (X : List Bool) : List Bool :=
  (List.range n).map fun y => (List.range n).any fun x => memB X x && (b.getD x 0 == y)

/-- An entry of the orbit list. -/
def entE (L : List (List Bool × List ℕ)) (i : ℕ) : List Bool × List ℕ := L.getD i ([], [])

/-- A listed generator. -/
def genD (l : List (List ℕ)) (r : ℕ) : List ℕ := l.getD r []

/-- The parameters `(|Q|, m, Γgens, βgens)`. -/
abbrev OPar := ℕ × ℕ × List (List ℕ) × List (List ℕ)

/-- The image of the `i`-th orbit element under the `r`-th generator. -/
def oImg (par : OPar) (L : List (List Bool × List ℕ)) (ir : ℕ × ℕ) : List Bool :=
  imgB par.1 (genD par.2.2.2 ir.2) (entE L ir.1).1

/-- The representative `g_r t_i` of the image. -/
def oRep (par : OPar) (L : List (List Bool × List ℕ)) (ir : ℕ × ℕ) : List ℕ :=
  pmul par.2.1 (genD par.2.2.1 ir.2) (entE L ir.1).2

/-- One step of the search: the image of the `i`-th element under the `r`-th generator is
appended if it is new. -/
def orbStep (par : OPar) (L : List (List Bool × List ℕ)) (ir : ℕ × ℕ) :
    List (List Bool × List ℕ) :=
  if ir.1 < L.length then
    (if L.any (fun e => e.1 == oImg par L ir) then L else L ++ [(oImg par L ir, oRep par L ir)])
  else L

/-- The pairs `(i, r)` with `i < N`, `r < R`, in lexicographic order. -/
def pairsL (N R : ℕ) : List (ℕ × ℕ) := (List.range (N * R)).map fun k => (k / R, k % R)

/-- **The orbit** of `S₀`, with representatives. -/
def orbitL (par : OPar) (S0 : List Bool) : List (List Bool × List ℕ) :=
  (pairsL par.1 par.2.2.1.length).foldl (orbStep par) [(S0, List.range par.2.1)]

/-- The index of a listed subset in the orbit. -/
def idxOf (L : List (List Bool × List ℕ)) (Y : List Bool) : ℕ :=
  ((List.range L.length).filter fun j => (entE L j).1 == Y).headD 0

/-- The Schreier generator `t_j⁻¹ g_r t_i`. -/
def schreier (par : OPar) (L : List (List Bool × List ℕ)) (ir : ℕ × ℕ) : List ℕ :=
  pmul par.2.1 (permInv par.2.1 (entE L (idxOf L (oImg par L ir))).2) (oRep par L ir)

/-- **The Schreier generators** of the stabilizer. -/
def kgensL (par : OPar) (L : List (List Bool × List ℕ)) : List (List ℕ) :=
  (pairsL L.length par.2.2.1.length).map (schreier par L)

/-- The parameters of an instance. -/
def oparOf (I : CohomTransInst) : OPar := (I.base.Q.length, I.base.m, I.base.Γgens, I.base.βgens)

/-- **The algorithm**: the Sylow subgroup, the generators of its stabilizer, and the coset
representatives. -/
def cosetsAlg (I : CohomTransInst) : List ℕ × List (List ℕ) × List (List ℕ) :=
  (sylowL I.base.Q I.base.p,
    kgensL (oparOf I) (orbitL (oparOf I) (growL I.base.Q I.base.p)),
    (orbitL (oparOf I) (growL I.base.Q I.base.p)).map (·.2))

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

/-- The encoding of the orbit lists. -/
abbrev encOrb : List (List Bool × List ℕ) ↪ List Bool :=
  encList (encPair (encList encBool) (encList encUnary))

/-- The encoding of the parameters. -/
abbrev encOPar : OPar ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encPermLs encPermLs))

@[fun_prop]
theorem entE_polyTime' {γ : Type} {enc : γ ↪ List Bool} {L : γ → List (List Bool × List ℕ)}
    {i : γ → ℕ} (hL : ComputableInPolyTime L enc encOrb) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => entE (L x) (i x)) enc
      (encPair (encList encBool) (encList encUnary)) :=
  listGetDWithInput hL hi _

@[fun_prop]
theorem genD_polyTime' {γ : Type} {enc : γ ↪ List Bool} {l : γ → List (List ℕ)}
    {i : γ → ℕ} (hl : ComputableInPolyTime l enc encPermLs) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => genD (l x) (i x)) enc (encList encUnary) :=
  listGetDWithInput hl hi _

theorem oImg_polyTime : ComputableInPolyTime
    (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ => oImg x.1.1 x.1.2 x.2)
    (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) (encList encBool) := by
  unfold oImg imgB memB
  polytime

theorem oRep_polyTime : ComputableInPolyTime
    (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ => oRep x.1.1 x.1.2 x.2)
    (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) (encList encUnary) := by
  unfold oRep
  polytime

theorem orbStep_polyTime : ComputableInPolyTime
    (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ => orbStep x.1.1 x.1.2 x.2)
    (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) encOrb := by
  have hlt : ComputableInPolyTime
      (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ => decide (x.2.1 < x.1.2.length))
      (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) encBool := by polytime
  have hany : ComputableInPolyTime
      (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ =>
        x.1.2.any fun e => e.1 == oImg x.1.1 x.1.2 x.2)
      (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) encBool := by
    have hc : ComputableInPolyTime (fun x : List (List Bool) × List Bool => x.1.any fun e => e == x.2)
        (encPair (encList (encList encBool)) (encList encBool)) encBool := by polytime
    have hm : ComputableInPolyTime (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ =>
        x.1.2.map (·.1)) (encPair (encPair encOPar encOrb) (encPair encUnary encUnary))
        (encList (encList encBool)) := by polytime
    have h := hc.comp (g := fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ =>
      (x.1.2.map (·.1), oImg x.1.1 x.1.2 x.2)) (hm.prod oImg_polyTime)
    convert h using 2 with x
    simp [List.any_map, Function.comp_def]
  have happ : ComputableInPolyTime
      (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ =>
        x.1.2 ++ [(oImg x.1.1 x.1.2 x.2, oRep x.1.1 x.1.2 x.2)])
      (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) encOrb := by
    have h1 := oImg_polyTime
    have h2 := oRep_polyTime
    polytime
  have hL : ComputableInPolyTime (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ => x.1.2)
      (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) encOrb := by polytime
  have h := ite' hlt (ite' hany hL happ) hL
  convert h using 2 with x
  simp only [orbStep, decide_eq_true_eq]

theorem pairsL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => pairsL x.1 x.2)
    (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
  unfold pairsL
  polytime

theorem imgB_length (n : ℕ) (b : List ℕ) (X : List Bool) : (imgB n b X).length = n := by
  simp [imgB]

theorem size_orbStep (par : OPar) (L : List (List Bool × List ℕ)) (ir : ℕ × ℕ) :
    (encOrb (orbStep par L ir)).length ≤
      (encOrb L).length + (12 * par.1 + 6 * (par.2.1 + 1) ^ 2 + 3) := by
  unfold orbStep
  split_ifs
  · omega
  · have hA : ∀ (L : List (List Bool × List ℕ)) (a : List Bool × List ℕ),
        (encOrb (L ++ [a])).length = (encOrb L).length +
          (2 * (encPair (encList encBool) (encList encUnary) a).length + 1) := by
      intro L a
      simp [length_encList]
    rw [hA, length_encPair]
    have h1 : (encList encBool (oImg par L ir)).length = 3 * par.1 := by
      rw [length_encList]
      simp only [encBool_apply, List.length_singleton]
      rw [List.map_const', List.sum_replicate, oImg, imgB_length]
      ring
    have h2 := size_BL (BL_pmul (le_refl par.2.1) (genD par.2.2.1 ir.2) (entE L ir.1).2)
    simp only [oRep] at h2 ⊢
    omega
  · omega

theorem orbitL_polyTime : ComputableInPolyTime (fun x : OPar × List Bool => orbitL x.1 x.2)
    (encPair encOPar (encList encBool)) encOrb := by
  have hpar : ComputableInPolyTime (fun x : OPar × List Bool => x.1)
      (encPair encOPar (encList encBool)) encOPar := fst _ _
  have hlist : ComputableInPolyTime (fun x : OPar × List Bool => pairsL x.1.1 x.1.2.2.1.length)
      (encPair encOPar (encList encBool)) (encList (encPair encUnary encUnary)) :=
    pairsL_polyTime.comp (g := fun x : OPar × List Bool => (x.1.1, x.1.2.2.1.length))
      (by polytime)
  have hinit : ComputableInPolyTime (fun x : OPar × List Bool => [(x.2, List.range x.1.2.1)])
      (encPair encOPar (encList encBool)) encOrb := by polytime
  have hgrowth : PolyBounded (fun x : OPar × List Bool =>
      (encPair encOPar (encList encBool) x).length)
      (fun x => 12 * x.1.1 + 6 * ((x.1.2.1 + 1) * (x.1.2.1 + 1)) + 3) := by
    have h1 : ComputableInPolyTime (fun x : OPar × List Bool =>
        12 * x.1.1 + 6 * ((x.1.2.1 + 1) * (x.1.2.1 + 1)) + 3)
        (encPair encOPar (encList encBool)) encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encPair encUnary encUnary)
    (encL := encList (encPair encUnary encUnary)) (encB := encOrb) (encP := encOPar)
    (par := fun x : OPar × List Bool => x.1) (list := fun x => pairsL x.1.1 x.1.2.2.1.length)
    (init := fun x => [(x.2, List.range x.1.2.1)]) (step := orbStep)
    hpar hlist hinit orbStep_polyTime hgrowth fun x L ir _ => by
      have := size_orbStep x.1 L ir
      rw [← sq]
      exact this
  exact h

theorem idxOf_polyTime : ComputableInPolyTime
    (fun x : List (List Bool × List ℕ) × List Bool => idxOf x.1 x.2)
    (encPair encOrb (encList encBool)) encUnary := by
  unfold idxOf
  polytime

theorem schreier_polyTime : ComputableInPolyTime
    (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ => schreier x.1.1 x.1.2 x.2)
    (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) (encList encUnary) := by
  have hi := idxOf_polyTime.comp (g := fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ =>
    (x.1.2, oImg x.1.1 x.1.2 x.2))
    ((by polytime : ComputableInPolyTime (fun x : (OPar × List (List Bool × List ℕ)) × ℕ × ℕ =>
      x.1.2) (encPair (encPair encOPar encOrb) (encPair encUnary encUnary)) encOrb).prod
      oImg_polyTime)
  have hr := oRep_polyTime
  unfold schreier
  polytime

theorem kgensL_polyTime : ComputableInPolyTime
    (fun x : OPar × List (List Bool × List ℕ) => kgensL x.1 x.2)
    (encPair encOPar encOrb) encPermLs := by
  have hlist : ComputableInPolyTime (fun x : OPar × List (List Bool × List ℕ) =>
      pairsL x.2.length x.1.2.2.1.length) (encPair encOPar encOrb)
      (encList (encPair encUnary encUnary)) :=
    pairsL_polyTime.comp (g := fun x : OPar × List (List Bool × List ℕ) =>
      (x.2.length, x.1.2.2.1.length)) (by polytime)
  exact mapWithInput (f := fun (x : OPar × List (List Bool × List ℕ)) ir => schreier x.1 x.2 ir)
    hlist schreier_polyTime

theorem oparOf_polyTime : ComputableInPolyTime oparOf CohomTransInst.enc encOPar := by
  have h : ComputableInPolyTime (fun t : CohomTransInst.Tuple =>
      (t.1.2.1.length, t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2)) encCohomT encOPar := by
    polytime
  exact h.comp (g := CohomTransInst.equivTuple) cohomTuple_polyTime

theorem cosetsAlg_polyTime : ComputableInPolyTime cosetsAlg CohomTransInst.enc
    (encPair (encList encUnary) (encPair encPermLs encPermLs)) := by
  have hQ := fQ_polyTime (ComputableInPolyTime.id' (encIn := CohomTransInst.enc))
  have hp := fp_polyTime (ComputableInPolyTime.id' (encIn := CohomTransInst.enc))
  have hS := sylowL_polyTime.comp (g := fun I : CohomTransInst => (I.base.Q, I.base.p)) (hQ.prod hp)
  have hG : ComputableInPolyTime (fun I : CohomTransInst => growL I.base.Q I.base.p)
      CohomTransInst.enc (encList encBool) :=
    growL_polyTime.comp (g := fun I : CohomTransInst => (I.base.Q, I.base.p)) (hQ.prod hp)
  have hO := orbitL_polyTime.comp (g := fun I : CohomTransInst =>
    (oparOf I, growL I.base.Q I.base.p)) (oparOf_polyTime.prod hG)
  have hK := kgensL_polyTime.comp (g := fun I : CohomTransInst =>
    (oparOf I, orbitL (oparOf I) (growL I.base.Q I.base.p))) (oparOf_polyTime.prod hO)
  have hR : ComputableInPolyTime (fun I : CohomTransInst =>
      (orbitL (oparOf I) (growL I.base.Q I.base.p)).map (·.2)) CohomTransInst.enc encPermLs := by
    clear hK hS
    polytime
  exact hS.prod (hK.prod hR)

end PolyTime

end GroupIso.GroupIsoSec.CohomAlg3
