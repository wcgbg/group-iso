import GroupIso.Deg2.Alg3.ChildPT1

/-!
# The children of step R3: polynomial time

The quotient and fibre children `qsAlg`, `fsAlg` (`rewrite:common-algorithm`) are computed in polynomial
time, given a polynomial-time membership algorithm (`GroupIso.Cited.sims71_membership`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 Turing.MultiTapeTM ComputableInPolyTime

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

/-- The restriction `g1Of` runs in polynomial time, as a function of its inputs. -/
theorem g1Of_pt {γ : Type} {enc : γ ↪ List Bool} {f : γ → CallSt} {gA : γ → List (List ℕ)}
    {rl : γ → List ℕ} (hf : ComputableInPolyTime f enc encCallSt)
    (hgA : ComputableInPolyTime gA enc encPermLs) (hrl : ComputableInPolyTime rl enc encPermL) :
    ComputableInPolyTime (fun a => g1Of memb (f a) (gA a) (rl a)) enc encCallSt :=
  (fibCall_polyTime hmembPT).comp (g := fun a => (f a, nbOf (f a), (rl a, gA a)))
    (hf.prod ((CPT.nbOf_pt.comp hf).prod (hrl.prod hgA)))

/-- **The quotient child runs in polynomial time.** -/
theorem qsAlg_polyTime (r : ℕ) :
    ComputableInPolyTime (qsAlg memb r) (encPair encCallSt (encPair encSel encPermL)) encCallSt := by
  have h1 : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ => g1Of memb x.1 x.2.1.2.2 x.2.2)
      (encPair encCallSt (encPair encSel encPermL)) encCallSt :=
    g1Of_pt hmembPT (fst _ _) ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (snd _ _))))
      ((snd _ _).comp (snd _ _))
  have h2 : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ => (x.2.1.1, x.2.1.2.1))
      (encPair encCallSt (encPair encSel encPermL)) (encPair encUnary LPT.encLbls) := by
    clear h1 hmembPT; polytime
  exact (lblCall_polyTime r).comp (g := fun x : CallSt × SelData × List ℕ =>
    (g1Of memb x.1 x.2.1.2.2 x.2.2, x.2.1.1, x.2.1.2.1)) (h1.prod h2)

/-- **The fibre child runs in polynomial time.** -/
theorem fsAlg_polyTime (r : ℕ) :
    ComputableInPolyTime (fsAlg memb r) (encPair encCallSt (encPair encSel (encPair encPermL
      (encPair encPermL encPermLs)))) encCallSt := by
  set E := encPair encCallSt (encPair encSel (encPair encPermL (encPair encPermL encPermLs)))
  have hf : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) =>
      x.1) E encCallSt := fst _ _
  have hi : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) =>
      x.2.1.1) E encUnary := by clear hmembPT; polytime
  have hA : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) =>
      x.2.1.2.1) E LPT.encLbls := by clear hmembPT; polytime
  have hgA : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) =>
      x.2.1.2.2) E encPermLs := by clear hmembPT; polytime
  have hrl : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) =>
      x.2.2.1) E encPermL := by clear hmembPT; polytime
  have hans : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) =>
      x.2.2.2) E (encPair encPermL encPermLs) := by clear hmembPT; polytime
  have h1 := g1Of_pt hmembPT hf hgA hrl
  have h2 : ComputableInPolyTime (fun x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) =>
      fibCall memb (g1Of memb x.1 x.2.1.2.2 x.2.2.1, faOf x.1 x.2.1.1 x.2.1.2.1, x.2.2.2)) E
      encCallSt :=
    (fibCall_polyTime hmembPT).comp (g := fun x : CallSt × SelData × List ℕ ×
      (List ℕ × List (List ℕ)) => (g1Of memb x.1 x.2.1.2.2 x.2.2.1, faOf x.1 x.2.1.1 x.2.1.2.1,
        x.2.2.2)) (h1.prod ((CPT.faOf_pt' hf hi hA).prod hans))
  have h3 := CPT.corrCall_pt' h2 (CPT.srcAOf_pt' hf hi hA)
  exact (lblCall_polyTime r).comp (g := fun x : CallSt × SelData × List ℕ ×
    (List ℕ × List (List ℕ)) => (corrCall (fibCall memb (g1Of memb x.1 x.2.1.2.2 x.2.2.1,
      faOf x.1 x.2.1.1 x.2.1.2.1, x.2.2.2)) (srcAOf x.1 x.2.1.1 x.2.1.2.1), x.2.1.1,
        compS x.1 x.2.1.1 x.2.1.2.1)) (h3.prod (hi.prod (CPT.compS_pt' hf hi hA)))

end GroupIso.Deg2.Alg3
