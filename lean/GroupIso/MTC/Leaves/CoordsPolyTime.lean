import GroupIso.MTC.Leaves.Coords
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# Linear combinations and linear systems in coordinates: polynomial time

Polynomial-time certificates for the helpers of `MTC/Leaves/Coords.lean`, in the compositional
form used by the `polytime` tactic (`fun_prop` lemmas taking polynomial-time arguments).
-/

namespace GroupIso.MTC.Leaves

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem foldl_mod_le' (m : ℕ) (hm : 0 < m) (g : ℕ → ℕ → ℕ) (l : List ℕ) (init : ℕ)
    (hinit : init ≤ m) : l.foldl (fun acc j => g acc j % m) init ≤ m := by
  induction l generalizing init with
  | nil => exact hinit
  | cons j l ih => exact ih _ (Nat.mod_lt _ hm).le

theorem dotN_step_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ =>
      (q.1.2 + q.1.1.2.1.getD q.2 0 * q.1.1.2.2.getD q.2 0) % max q.1.1.1 1)
    (encPair (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary)
      encUnary) encUnary := by
  have h1 := fst (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
    encUnary) encUnary
  have hi := snd (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
    encUnary) encUnary
  have hpar := (fst _ _).comp' h1
  have hacc := (snd _ _).comp' h1
  have hp := hpar.fst'
  have hcs := hpar.snd'.fst'
  have hxs := hpar.snd'.snd'
  exact unary_mod' (unary_add' hacc (unary_mul' (listGetDWithInput hcs hi 0)
    (listGetDWithInput hxs hi 0))) (unary_max.comp (hp.prod (const 1)))

theorem dotN_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => dotN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary := by
  unfold dotN
  have hl : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => List.range x.2.1.length)
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) :=
    range.comp' ((length_list _).comp' (snd _ _).fst')
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : ℕ × List ℕ × List ℕ => x) (list := fun x => List.range x.2.1.length)
    (init := fun _ => 0)
    (step := fun q acc i => (acc + q.2.1.getD i 0 * q.2.2.getD i 0) % max q.1 1)
    id' hl (const 0) dotN_step_polyTime
    (B := fun x => x.1 + 1) ?_ ?_
  · refine PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => ?_
    have : x.1 ≤ (encPair encUnary (encPair (encList encUnary) (encList encUnary)) x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    have := foldl_mod_le' (max x.1 1) (by omega)
      (fun acc i => acc + x.2.1.getD i 0 * x.2.2.getD i 0)
      ((List.range x.2.1.length).take i) 0 (by omega)
    have h2 : max x.1 1 ≤ x.1 + 1 := by omega
    exact this.trans h2

@[fun_prop]
theorem dotN_polyTime' {p : γ → ℕ} {cs xs : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encUnary))
    (hxs : ComputableInPolyTime xs enc (encList encUnary)) :
    ComputableInPolyTime (fun x => dotN (p x) (cs x) (xs x)) enc encUnary :=
  dotN_polyTime.comp (g := fun x => (p x, cs x, xs x)) (hp.prod (hcs.prod hxs))

theorem lcElt_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ × List FElt => lcElt x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList (encList encUnary)))))
    (encList encUnary) := by
  unfold lcElt
  fun_prop

@[fun_prop]
theorem lcElt_polyTime' {p d : γ → ℕ} {cs : γ → List ℕ} {es : γ → List FElt}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encUnary))
    (hes : ComputableInPolyTime es enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => lcElt (p x) (d x) (cs x) (es x)) enc (encList encUnary) :=
  lcElt_polyTime.comp (g := fun x => (p x, d x, cs x, es x)) (hp.prod (hd.prod (hcs.prod hes)))

theorem lcMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × List ℕ × List FMat =>
      lcMat x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encList encUnary) (encList encFMat))) encFMat := by
  unfold lcMat
  fun_prop

@[fun_prop]
theorem lcMat_polyTime' {p d a b : γ → ℕ} {cs : γ → List ℕ} {Ms : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encUnary))
    (hMs : ComputableInPolyTime Ms enc (encList encFMat)) :
    ComputableInPolyTime (fun x => lcMat (p x) (d x) (a x) (b x) (cs x) (Ms x)) enc encFMat :=
  lcMat_polyTime.comp (g := fun x => ((p x, d x, a x, b x), cs x, Ms x))
    ((hp.prod (hd.prod (ha.prod hb))).prod (hcs.prod hMs))

theorem idF_polyTime : ComputableInPolyTime idF encUnary encFMat := by
  unfold idF
  fun_prop

@[fun_prop]
theorem idF_polyTime' {a : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => idF (a x)) enc encFMat :=
  idF_polyTime.comp ha

theorem mulF_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FMat => mulF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold mulF FpLA.entry
  fun_prop

@[fun_prop]
theorem mulF_polyTime' {p n : γ → ℕ} {A B : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun x => mulF (p x) (n x) (A x) (B x)) enc encFMat :=
  mulF_polyTime.comp (g := fun x => (p x, n x, A x, B x)) (hp.prod (hn.prod (hA.prod hB)))

theorem eqSolve_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List (FVec × FElt) => eqSolve x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList (encPair encFVec (encList encUnary)))))
    (encOption encFVec) := by
  have h := FpLA.solve_polyTime
  unfold eqSolve
  polytime

@[fun_prop]
theorem eqSolve_polyTime' {p L : γ → ℕ} {E : γ → List (FVec × FElt)}
    (hp : ComputableInPolyTime p enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hE : ComputableInPolyTime E enc (encList (encPair encFVec (encList encUnary)))) :
    ComputableInPolyTime (fun x => eqSolve (p x) (L x) (E x)) enc (encOption encFVec) :=
  eqSolve_polyTime.comp (g := fun x => (p x, L x, E x)) (hp.prod (hL.prod hE))

end PolyTime

end GroupIso.MTC.Leaves
