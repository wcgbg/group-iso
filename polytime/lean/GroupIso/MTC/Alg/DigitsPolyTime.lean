import GroupIso.MTC.Alg.Digits
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# Points of `F_q^e` as numbers: polynomial-time certificates

The three loops of `Digits.lean` have bounded states: `capPow` and `idxL` keep their value at most
`cap`, and `digitsL` keeps a quotient of `i` and adds one digit, at most `i`, per step. So the fold
rule `ComputableInPolyTime.foldlWith_of_bounded_growth` applies.
-/

namespace GroupIso.MTC.Alg

open Turing.MultiTapeTM GroupIso.FqLA ComputableInPolyTime

theorem capPowStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × ℕ) × ℕ) × ℕ => capPowStep q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  unfold capPowStep
  polytime

theorem capPow_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => capPow x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  have hpar : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (x.1, x.2.2))
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by polytime
  have hlist : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => List.range x.2.1)
      (encPair encUnary (encPair encUnary encUnary)) (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => min x.2.2 1)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
  have hgrowth : PolyBounded (fun x : ℕ × ℕ × ℕ =>
      (encPair encUnary (encPair encUnary encUnary) x).length) (fun x => x.2.2) :=
    (snd _ _).snd'.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (encP := encPair encUnary encUnary) hpar hlist hinit capPowStep_polyTime
    hgrowth fun x acc k _ => by
      simp only [encUnary_apply, List.length_replicate, capPowStep]
      exact (min_le_left _ _).trans (Nat.le_add_left _ _)

theorem digitsStep_polyTime : ComputableInPolyTime
    (fun q : (ℕ × (ℕ × List ℕ)) × ℕ => digitsStep q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary (encPair encUnary (encList encUnary))) encUnary)
    (encPair encUnary (encList encUnary)) := by
  unfold digitsStep
  polytime

theorem div_add_mod_le (q p : ℕ) : q / p + q % p ≤ q := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; simp
  · have h := Nat.div_add_mod q p
    have : q / p ≤ p * (q / p) := Nat.le_mul_of_pos_left _ hp
    omega

theorem digitsL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => digitsL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList encUnary) := by
  have hlist : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => List.range x.2.1)
      (encPair encUnary (encPair encUnary encUnary)) (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => ((x.2.2, []) : ℕ × List ℕ))
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary (encList encUnary)) := by
    polytime
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encUnary (encList encUnary)) (encP := encUnary) (par := fun x => x.1)
    (fst _ _) hlist hinit digitsStep_polyTime (growth := fun _ => 1) (PolyBounded.const 1)
    fun x st k _ => by
      have h := div_add_mod_le st.1 x.1
      simp only [digitsStep, length_encPair, encUnary_apply, List.length_replicate, length_encList,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega
  exact (snd _ _).comp hfold

theorem idxStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × ℕ) × ℕ) × ℕ => idxStep q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  unfold idxStep
  polytime

theorem idxL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => idxL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encUnary := by
  have hpar : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => (x.1, x.2.1))
      (encPair encUnary (encPair encUnary encFVec)) (encPair encUnary encUnary) := by polytime
  have hlist : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => x.2.2.flatten.reverse)
      (encPair encUnary (encPair encUnary encFVec)) (encList encUnary) := by polytime
  have hgrowth : PolyBounded (fun x : ℕ × ℕ × FVec =>
      (encPair encUnary (encPair encUnary encFVec) x).length) (fun x => x.2.1) :=
    (snd _ _).fst'.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (encP := encPair encUnary encUnary) hpar hlist (const 0) idxStep_polyTime
    hgrowth fun x acc d _ => by
      simp only [encUnary_apply, List.length_replicate, idxStep]
      exact (min_le_left _ _).trans (Nat.le_add_left _ _)

theorem ptL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ => ptL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encUnary)) encFVec := by
  have hd : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × ℕ =>
      digitsL x.1.1 (x.2.1 * (x.1.2.length - 1)) x.2.2)
      (encPair encField (encPair encUnary encUnary)) (encList encUnary) :=
    digitsL_polyTime.comp (g := fun x : (ℕ × List ℕ) × ℕ × ℕ =>
      (x.1.1, x.2.1 * (x.1.2.length - 1), x.2.2)) (by polytime)
  have hm : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × ℕ =>
      (digitsL x.1.1 (x.2.1 * (x.1.2.length - 1)) x.2.2).map fun a => [a])
      (encPair encField (encPair encUnary encUnary)) encFVec := by
    exact mapWithInput hd (cons' (snd _ _) (const []))
  exact collapse_polyTime (fst _ _).fst' (fst _ _).snd' (snd _ _).fst' hm

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem capPow_polyTime' {p k cap : α → ℕ} (hp : ComputableInPolyTime p encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hcap : ComputableInPolyTime cap encIn encUnary) :
    ComputableInPolyTime (fun x => capPow (p x) (k x) (cap x)) encIn encUnary :=
  capPow_polyTime.comp (g := fun x => (p x, k x, cap x)) (hp.prod (hk.prod hcap))

@[fun_prop]
theorem idxL_polyTime' {p cap : α → ℕ} {v : α → FVec} (hp : ComputableInPolyTime p encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => idxL (p x) (cap x) (v x)) encIn encUnary :=
  idxL_polyTime.comp (g := fun x => (p x, cap x, v x)) (hp.prod (hcap.prod hv))

@[fun_prop]
theorem ptL_polyTime' {p : α → ℕ} {poly : α → List ℕ} {e i : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (he : ComputableInPolyTime e encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => ptL ⟨p x, poly x⟩ (e x) (i x)) encIn encFVec :=
  ptL_polyTime.comp (g := fun x => ((p x, poly x), e x, i x)) ((hp.prod hpoly).prod (he.prod hi))

end Compositional

end GroupIso.MTC.Alg
