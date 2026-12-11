import GroupIso.GroupIsoSec.SmallSubset.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# `group:small-subset`: polynomial-time certificates

`group:module`. The steps of the algorithm of `Defs.lean` are polynomial-time, given
certificates of the two black boxes `tr` and `sg`.

* The primitives on listed permutations and bit masks are certified by `polytime`; `clr` goes
  through the binary encoding (`M xor 2^j`, capped by `M` in unary).
* Each primitive has a composed `@[fun_prop]` form.
* The glue of the step is certified in separate lemmas, without the black boxes in context:
  `polytime` also searches the local certificates, and an unrelated one can exhaust its search.
* `step_polyTime`: one entry of the table, from the parameters and the earlier entries.
-/

namespace GroupIso.GroupIsoSec.SmallSubsetAlg

open Turing.MultiTapeTM

/-- Transporter answers. -/
abbrev encOut : TransOut ↪ List Bool := QTMTInst.encOut

/-- The parameters `(n, A, B, gens)`. -/
abbrev encPar : Par ↪ List Bool := encPair encUnary (encPair encPermL (encPair encPermL encPermLs))

/-- Cosets. -/
abbrev encCoset : Coset ↪ List Bool := encPair encPermL encPermLs

/-- Inputs of the point transporter. -/
abbrev encTrIn : (ℕ × List (List ℕ)) × ℕ × ℕ ↪ List Bool :=
  encPair (encPair encUnary encPermLs) (encPair encUnary encUnary)

/-- Inputs of the succinct generating set. -/
abbrev encSgIn : ℕ × List (List ℕ) ↪ List Bool := encPair encUnary encPermLs

/-! ### Primitives -/

section Primitives

variable {γ : Type} {enc : γ ↪ List Bool}

theorem mulL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => mulL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermL encPermL)) encPermL := by
  unfold mulL
  polytime

@[fun_prop]
theorem mulL_polyTime' {n : γ → ℕ} {p q : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encPermL)
    (hq : ComputableInPolyTime q enc encPermL) :
    ComputableInPolyTime (fun x => mulL (n x) (p x) (q x)) enc encPermL :=
  mulL_polyTime.comp (g := fun x => (n x, p x, q x)) (hn.prod (hp.prod hq))

theorem preL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ => preL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermL encUnary)) encUnary := by
  unfold preL
  polytime

@[fun_prop]
theorem preL_polyTime' {n : γ → ℕ} {p : γ → List ℕ} {b : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encPermL)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => preL (n x) (p x) (b x)) enc encUnary :=
  preL_polyTime.comp (g := fun x => (n x, p x, b x)) (hn.prod (hp.prod hb))

theorem invL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => invL x.1 x.2)
    (encPair encUnary encPermL) encPermL := by
  unfold invL
  polytime

@[fun_prop]
theorem invL_polyTime' {n : γ → ℕ} {p : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encPermL) :
    ComputableInPolyTime (fun x => invL (n x) (p x)) enc encPermL :=
  invL_polyTime.comp (g := fun x => (n x, p x)) (hn.prod hp)

theorem normL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => normL x.1 x.2)
    (encPair encUnary encPermL) encPermL := by
  unfold normL
  polytime

@[fun_prop]
theorem normL_polyTime' {n : γ → ℕ} {p : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encPermL) :
    ComputableInPolyTime (fun x => normL (n x) (p x)) enc encPermL :=
  normL_polyTime.comp (g := fun x => (n x, p x)) (hn.prod hp)

theorem bitsBelow_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => bitsBelow x.1 x.2)
    (encPair encUnary encUnary) (encList encUnary) := by
  unfold bitsBelow
  polytime

@[fun_prop]
theorem bitsBelow_polyTime' {k M : γ → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun x => bitsBelow (k x) (M x)) enc (encList encUnary) :=
  bitsBelow_polyTime.comp (g := fun x => (k x, M x)) (hk.prod hM)

theorem popc_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => popc x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold popc
  polytime

@[fun_prop]
theorem popc_polyTime' {k M : γ → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun x => popc (k x) (M x)) enc encUnary :=
  popc_polyTime.comp (g := fun x => (k x, M x)) (hk.prod hM)

theorem clr_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => clr x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold clr
  have hx := (ComputableInPolyTime.binary_bitwise bne rfl).comp
    (g := fun x : ℕ × ℕ => (x.1, 2 ^ x.2))
    ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.fst _ _) hx

@[fun_prop]
theorem clr_polyTime' {M j : γ → ℕ}
    (hM : ComputableInPolyTime M enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => clr (M x) (j x)) enc encUnary :=
  clr_polyTime.comp (g := fun x => (M x, j x)) (hM.prod hj)

end Primitives

/-! ### One entry of the table -/

/-- Inputs of `cand`: `(n, T, a, b, j)`. -/
abbrev encCandIn : ℕ × List TransOut × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList encOut) (encPair encUnary (encPair encUnary encUnary)))

/-! The glue of the step, certified without the black boxes in context: `polytime` searches the
local certificates too, and an unrelated one can exhaust its search. -/

theorem candEntry_polyTime : ComputableInPolyTime (fun x : ℕ × List TransOut × ℕ × ℕ × ℕ =>
    x.2.1.getD (clr x.2.1.length x.2.2.2.2) none) encCandIn encOut := by
  polytime

theorem candTrIn_polyTime : ComputableInPolyTime
    (fun p : (ℕ × List TransOut × ℕ × ℕ × ℕ) × Coset =>
      ((p.1.1, p.2.2), p.1.2.2.1, preL p.1.1 p.2.1 p.1.2.2.2.1))
    (encPair encCandIn encCoset) encTrIn := by
  polytime

theorem candInner_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List TransOut × ℕ × ℕ × ℕ) × Coset) × Coset =>
      [(mulL q.1.1.1 q.1.2.1 q.2.1, q.2.2)])
    (encPair (encPair encCandIn encCoset) encCoset) (encList encCoset) := by
  polytime

theorem candsIn_polyTime : ComputableInPolyTime (fun p : (Par × List TransOut) × ℕ =>
    (p.1.1.1, p.1.2, p.1.1.2.1.getD (popc p.1.1.2.1.length p.1.2.length - 1) 0,
      p.1.1.2.2.1.getD p.2 0, p.2)) (encPair (encPair encPar (encList encOut)) encUnary)
    encCandIn := by
  polytime

theorem candsList_polyTime : ComputableInPolyTime
    (fun x : Par × List TransOut => bitsBelow x.1.2.1.length x.2.length)
    (encPair encPar (encList encOut)) (encList encUnary) := by
  polytime

theorem firstRep_polyTime : ComputableInPolyTime firstRep (encList encCoset) encPermL := by
  have h : ComputableInPolyTime (fun cs : List Coset => cs.headD ([], [])) (encList encCoset)
      encCoset := by polytime
  exact (ComputableInPolyTime.fst encPermL encPermLs).comp h

@[fun_prop]
theorem firstRep_polyTime' {γ : Type} {enc : γ ↪ List Bool} {cs : γ → List Coset}
    (hcs : ComputableInPolyTime cs enc (encList encCoset)) :
    ComputableInPolyTime (fun x => firstRep (cs x)) enc encPermL :=
  firstRep_polyTime.comp (g := cs) hcs

theorem unionGens_polyTime : ComputableInPolyTime (fun x : ℕ × List Coset => unionGens x.1 x.2)
    (encPair encUnary (encList encCoset)) encPermLs := by
  unfold unionGens
  polytime

@[fun_prop]
theorem unionGens_polyTime' {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {cs : γ → List Coset}
    (hn : ComputableInPolyTime n enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encCoset)) :
    ComputableInPolyTime (fun x => unionGens (n x) (cs x)) enc encPermLs :=
  unionGens_polyTime.comp (g := fun x => (n x, cs x)) (hn.prod hcs)

theorem combineSgIn_polyTime : ComputableInPolyTime
    (fun x : ℕ × List Coset => (x.1, unionGens x.1 x.2)) (encPair encUnary (encList encCoset))
    encSgIn := by
  polytime

theorem combineGen_polyTime : ComputableInPolyTime
    (fun p : (ℕ × List (List ℕ)) × ℕ => normL p.1.1 (p.1.2.getD p.2 []))
    (encPair (encPair encUnary encPermLs) encUnary) encPermL := by
  polytime

theorem combineRep_polyTime : ComputableInPolyTime
    (fun x : ℕ × List Coset => normL x.1 (firstRep x.2)) (encPair encUnary (encList encCoset))
    encPermL := by
  polytime

theorem combineIsEmpty_polyTime : ComputableInPolyTime
    (fun x : ℕ × List Coset => x.2.isEmpty) (encPair encUnary (encList encCoset)) encBool := by
  polytime

theorem stepBase_polyTime : ComputableInPolyTime
    (fun x : Par × List TransOut => (some (List.range x.1.1, x.1.2.2.2) : TransOut))
    (encPair encPar (encList encOut)) encOut := by
  polytime

theorem stepTest_polyTime : ComputableInPolyTime
    (fun x : Par × List TransOut => decide (0 < popc x.1.2.1.length x.2.length))
    (encPair encPar (encList encOut)) encBool := by
  polytime

section Step

variable {tr : TrAlg} {sg : SgAlg}

theorem cand_polyTime (htr : ComputableInPolyTime tr encTrIn encOut) :
    ComputableInPolyTime (fun x : ℕ × List TransOut × ℕ × ℕ × ℕ =>
      cand tr x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encCandIn (encList encCoset) := by
  have hbody := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (ℕ × List TransOut × ℕ × ℕ × ℕ) × Coset) (r : Coset) =>
      [(mulL p.1.1 p.2.1 r.1, r.2)])
    (htr.comp (g := fun p : (ℕ × List TransOut × ℕ × ℕ × ℕ) × Coset =>
      ((p.1.1, p.2.2), p.1.2.2.1, preL p.1.1 p.2.1 p.1.2.2.2.1)) candTrIn_polyTime)
    (ComputableInPolyTime.const []) candInner_polyTime
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (x : ℕ × List TransOut × ℕ × ℕ × ℕ) (e : Coset) =>
      Option.elim (tr ((x.1, e.2), x.2.2.1, preL x.1 e.1 x.2.2.2.1)) []
        fun r => [(mulL x.1 e.1 r.1, r.2)]) candEntry_polyTime (ComputableInPolyTime.const [])
    hbody

theorem cands_polyTime (htr : ComputableInPolyTime tr encTrIn encOut) :
    ComputableInPolyTime (fun x : Par × List TransOut => cands tr x.1 x.2)
      (encPair encPar (encList encOut)) (encList encCoset) :=
  ComputableInPolyTime.flatMapWith
    ((cand_polyTime htr).comp (g := fun p : (Par × List TransOut) × ℕ =>
      (p.1.1.1, p.1.2, p.1.1.2.1.getD (popc p.1.1.2.1.length p.1.2.length - 1) 0,
        p.1.1.2.2.1.getD p.2 0, p.2)) candsIn_polyTime)
    ComputableInPolyTime.id' candsList_polyTime

theorem combine_polyTime (hsg : ComputableInPolyTime sg encSgIn (encList encUnary)) :
    ComputableInPolyTime (fun x : ℕ × List Coset => combine sg x.1 x.2)
      (encPair encUnary (encList encCoset)) encOut := by
  have hidx : ComputableInPolyTime (fun x : ℕ × List Coset => (sg (x.1, unionGens x.1 x.2)).take
      (x.1 * x.1)) (encPair encUnary (encList encCoset)) (encList encUnary) :=
    ComputableInPolyTime.listTakeWithInput (hsg.comp (g := fun x : ℕ × List Coset =>
      (x.1, unionGens x.1 x.2)) combineSgIn_polyTime)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.fst _ _))
  have hgens := ComputableInPolyTime.mapWith combineGen_polyTime
    (par := fun x : ℕ × List Coset => (x.1, unionGens x.1 x.2))
    (ComputableInPolyTime.of_enc_eq combineSgIn_polyTime fun _ => rfl) hidx
  have hsome : ComputableInPolyTime (fun x : ℕ × List Coset => some (normL x.1 (firstRep x.2),
      ((sg (x.1, unionGens x.1 x.2)).take (x.1 * x.1)).map fun i =>
        normL x.1 ((unionGens x.1 x.2).getD i []))) (encPair encUnary (encList encCoset)) encOut :=
    (ComputableInPolyTime.optionSome _).comp (combineRep_polyTime.prod hgens)
  exact ComputableInPolyTime.ite combineIsEmpty_polyTime (ComputableInPolyTime.const none) hsome

theorem step_polyTime (htr : ComputableInPolyTime tr encTrIn encOut)
    (hsg : ComputableInPolyTime sg encSgIn (encList encUnary)) :
    ComputableInPolyTime (fun x : Par × List TransOut => step tr sg x.1 x.2)
      (encPair encPar (encList encOut)) encOut := by
  have h := ComputableInPolyTime.ite stepTest_polyTime
    ((combine_polyTime hsg).comp (g := fun x : Par × List TransOut => (x.1.1, cands tr x.1 x.2))
      ((ComputableInPolyTime.fst _ _).fst'.prod (cands_polyTime htr)))
    stepBase_polyTime
  convert h using 1
  funext x
  simp only [step, Function.comp_apply, decide_eq_true_eq]

end Step

end GroupIso.GroupIsoSec.SmallSubsetAlg
