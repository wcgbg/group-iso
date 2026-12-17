import GroupIso.Deg2.R2.ConvTensorL

/-!
# Tensor products of linear maps, on lists: polynomial time

Certificates for `tensorMatR` (`Deg2/R2/ConvTensorL.lean`), as for
`GroupIso.Deg2.Alg2.FpA.tensorMatP_polyTime`. The folds use
`ComputableInPolyTime.foldlWith_of_bounded_growth`: every step stores numbers below `p`, `R + 1`
or `C + 1`, or quotients of numbers already stored.
-/

namespace GroupIso.Deg2.W3Convert

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Deg2.Alg2.FpA

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The parameters of the factor entries: `(p, ra, ca, Ms, Mds)`. -/
abbrev encFacParR : ℕ × List ℕ × List ℕ × List FMat × List FMat ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
    (encPair (encList encFMat) (encList encFMat))))

theorem facEntryR_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List ℕ × List FMat × List FMat) × (ℕ × Bool × ℕ) × ℕ × ℕ =>
      facEntryR x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encFacParR (encPair (encPair encUnary (encPair encBool encUnary))
      (encPair encUnary encUnary))) encUnary := by
  unfold facEntryR; polytime

@[fun_prop]
theorem facEntryR_polyTime' {p a b : γ → ℕ} {ra ca : γ → List ℕ} {Ms Mds : γ → List FMat}
    {f : γ → ℕ × Bool × ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hra : ComputableInPolyTime ra enc (encList encUnary))
    (hca : ComputableInPolyTime ca enc (encList encUnary))
    (hMs : ComputableInPolyTime Ms enc (encList encFMat))
    (hMds : ComputableInPolyTime Mds enc (encList encFMat))
    (hf : ComputableInPolyTime f enc (encPair encUnary (encPair encBool encUnary)))
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => facEntryR (p x) (ra x) (ca x) (Ms x) (Mds x) (f x) (a x) (b x))
      enc encUnary :=
  facEntryR_polyTime.comp (g := fun x => ((p x, ra x, ca x, Ms x, Mds x), f x, a x, b x))
    ((hp.prod (hra.prod (hca.prod (hMs.prod hMds)))).prod (hf.prod (ha.prod hb)))

/-- `compStepR` with its parameters as one argument. -/
def compStepRQ (par : ℕ × List ℕ × List ℕ × List FMat × List FMat) (st : ℕ × ℕ × ℕ)
    (f : ℕ × Bool × ℕ) : ℕ × ℕ × ℕ :=
  compStepR par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 st f

theorem compStepRQ_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) × (ℕ × Bool × ℕ) =>
      compStepRQ q.1.1 q.1.2 q.2)
    (encPair (encPair encFacParR (encPair encUnary (encPair encUnary encUnary)))
      (encPair encUnary (encPair encBool encUnary)))
      (encPair encUnary (encPair encUnary encUnary)) := by
  have := facEntryR_polyTime
  unfold compStepRQ compStepR
  polytime

theorem compEntryR_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List ℕ × List FMat × List FMat) × List (ℕ × Bool × ℕ) × ℕ × ℕ =>
      compEntryR x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encFacParR (encPair (encList (encPair encUnary (encPair encBool encUnary)))
      (encPair encUnary encUnary))) encUnary := by
  let E := encPair encFacParR (encPair (encList (encPair encUnary (encPair encBool encUnary)))
      (encPair encUnary encUnary))
  have hfold : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List ℕ × List FMat × List FMat) × List (ℕ × Bool × ℕ) × ℕ × ℕ =>
        x.2.1.reverse.foldl (compStepRQ x.1) (x.2.2.1, x.2.2.2, md x.1.1 1)) E
      (encPair encUnary (encPair encUnary encUnary)) := by
    have hgrowth : PolyBounded (fun x : (ℕ × List ℕ × List ℕ × List FMat × List FMat) ×
        List (ℕ × Bool × ℕ) × ℕ × ℕ => (E x).length) (fun x => x.1.1) := by
      have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ × List ℕ × List FMat × List FMat) ×
          List (ℕ × Bool × ℕ) × ℕ × ℕ => x.1.1) E encUnary := by polytime
      exact h1.polyBounded
    refine foldlWith_of_bounded_growth (encA := encPair encUnary (encPair encBool encUnary))
      (encL := encList (encPair encUnary (encPair encBool encUnary)))
      (encB := encPair encUnary (encPair encUnary encUnary)) (encP := encFacParR)
      (by polytime) (by polytime) (by polytime) compStepRQ_polyTime hgrowth ?_
    intro x st f _
    have h1 : st.1 / x.1.2.1.getD f.1 0 ≤ st.1 := Nat.div_le_self _ _
    have h2 : st.2.1 / x.1.2.2.1.getD f.1 0 ≤ st.2.1 := Nat.div_le_self _ _
    have h3 := md_le x.1.1 (st.2.2 * facEntryR x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 f
      (st.1 % x.1.2.1.getD f.1 0) (st.2.1 % x.1.2.2.1.getD f.1 0))
    simp only [compStepRQ, compStepR, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ × ℕ => st.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
  exact hsnd.comp hfold

@[fun_prop]
theorem compEntryR_polyTime' {p : γ → ℕ} {ra ca : γ → List ℕ} {Ms Mds : γ → List FMat}
    {c : γ → List (ℕ × Bool × ℕ)} {i j : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hra : ComputableInPolyTime ra enc (encList encUnary))
    (hca : ComputableInPolyTime ca enc (encList encUnary))
    (hMs : ComputableInPolyTime Ms enc (encList encFMat))
    (hMds : ComputableInPolyTime Mds enc (encList encFMat))
    (hc : ComputableInPolyTime c enc (encList (encPair encUnary (encPair encBool encUnary))))
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => compEntryR (p a) (ra a) (ca a) (Ms a) (Mds a) (c a) (i a) (j a))
      enc encUnary :=
  compEntryR_polyTime.comp (g := fun a => ((p a, ra a, ca a, Ms a, Mds a), c a, i a, j a))
    ((hp.prod (hra.prod (hca.prod (hMs.prod hMds)))).prod (hc.prod (hi.prod hj)))

theorem compEntryR_le (p : ℕ) (ra ca : List ℕ) (Ms Mds : List FMat) (c : List (ℕ × Bool × ℕ))
    (i j : ℕ) : compEntryR p ra ca Ms Mds c i j ≤ p := by
  have key : ∀ (l : List (ℕ × Bool × ℕ)) (st : ℕ × ℕ × ℕ), st.2.2 ≤ p →
      (l.foldl (compStepR p ra ca Ms Mds) st).2.2 ≤ p := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons f l ih => intro st _; exact ih _ (md_le _ _)
  exact key _ _ (md_le _ _)

/-- `shapeStepR` with its parameters as one argument: `((p, ra, ca, Ms, Mds), R, C, i, j)`. -/
def shapeStepRQ (par : (ℕ × List ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ × ℕ)
    (st : ℕ × ℕ × ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ × ℕ :=
  shapeStepR par.1.1 par.2.1 par.2.2.1 par.1.2.1 par.1.2.2.1 par.1.2.2.2.1 par.1.2.2.2.2
    par.2.2.2.1 par.2.2.2.2 st c

/-- The parameters of the entries: `((p, ra, ca, Ms, Mds), R, C, i, j)`. -/
abbrev encShParR : (ℕ × List ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encFacParR (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

theorem shapeStepRQ_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) ×
        List (ℕ × Bool × ℕ) => shapeStepRQ q.1.1 q.1.2 q.2)
    (encPair (encPair encShParR (encPair encUnary (encPair encUnary encUnary)))
      (encList (encPair encUnary (encPair encBool encUnary))))
      (encPair encUnary (encPair encUnary encUnary)) := by
  unfold shapeStepRQ shapeStepR
  polytime

theorem shapeEntryR_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ × ℕ) ×
        List (List (ℕ × Bool × ℕ)) =>
      shapeEntryR x.1.1.1 x.1.2.1 x.1.2.2.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.2
        x.1.2.2.2.1 x.1.2.2.2.2)
    (encPair encShParR encShapeT) encUnary := by
  let E := encPair encShParR encShapeT
  have hfold : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ × ℕ) ×
          List (List (ℕ × Bool × ℕ)) => x.2.foldl (shapeStepRQ x.1) (0, 0, 0)) E
      (encPair encUnary (encPair encUnary encUnary)) := by
    have hgrowth : PolyBounded (fun x : ((ℕ × List ℕ × List ℕ × List FMat × List FMat) ×
        ℕ × ℕ × ℕ × ℕ) × List (List (ℕ × Bool × ℕ)) => (E x).length)
        (fun x => 2 * (x.1.2.1 + 1) + 2 * (x.1.2.2.1 + 1) + 2 * x.1.1.1) := by
      have h1 : ComputableInPolyTime (fun x : ((ℕ × List ℕ × List ℕ × List FMat × List FMat) ×
          ℕ × ℕ × ℕ × ℕ) × List (List (ℕ × Bool × ℕ)) =>
          2 * (x.1.2.1 + 1) + 2 * (x.1.2.2.1 + 1) + 2 * x.1.1.1) E encUnary := by
        polytime
      exact h1.polyBounded
    refine foldlWith_of_bounded_growth (encA := encList (encPair encUnary (encPair encBool encUnary)))
      (encL := encShapeT) (encB := encPair encUnary (encPair encUnary encUnary))
      (encP := encShParR) (by polytime) (by polytime) (by polytime) shapeStepRQ_polyTime hgrowth ?_
    intro x st c _
    have h1 := capDim_le x.1.2.1 x.1.1.2.1 c
    have h1' := capDim_le x.1.2.2.1 x.1.1.2.2.1 c
    have h2 := compEntryR_le x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 c
      (x.1.2.2.2.1 - st.1) (x.1.2.2.2.2 - st.2.1)
    simp only [shapeStepRQ, shapeStepR, length_encPair, encUnary_apply, List.length_replicate]
    split_ifs <;> omega
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ × ℕ => st.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
  exact hsnd.comp hfold

@[fun_prop]
theorem shapeEntryR_polyTime' {p R C i j : γ → ℕ} {ra ca : γ → List ℕ} {Ms Mds : γ → List FMat}
    {sh : γ → List (List (ℕ × Bool × ℕ))} (hp : ComputableInPolyTime p enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) (hC : ComputableInPolyTime C enc encUnary)
    (hra : ComputableInPolyTime ra enc (encList encUnary))
    (hca : ComputableInPolyTime ca enc (encList encUnary))
    (hMs : ComputableInPolyTime Ms enc (encList encFMat))
    (hMds : ComputableInPolyTime Mds enc (encList encFMat))
    (hsh : ComputableInPolyTime sh enc encShapeT)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => shapeEntryR (p a) (R a) (C a) (ra a) (ca a) (Ms a) (Mds a)
      (sh a) (i a) (j a)) enc encUnary :=
  shapeEntryR_polyTime.comp
    (g := fun a => (((p a, ra a, ca a, Ms a, Mds a), R a, C a, i a, j a), sh a))
    (((hp.prod (hra.prod (hca.prod (hMs.prod hMds)))).prod
      (hR.prod (hC.prod (hi.prod hj)))).prod hsh)

theorem tensorMatR_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List ℕ × List ℕ × List FMat × List FMat × List (List (ℕ × Bool × ℕ)) =>
      tensorMatR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encUnary)
      (encPair (encList encUnary) (encPair (encList encFMat) (encPair (encList encFMat)
        encShapeT))))))) encFMat := by
  unfold tensorMatR; polytime

@[fun_prop]
theorem tensorMatR_polyTime' {p R C : γ → ℕ} {ra ca : γ → List ℕ} {Ms Mds : γ → List FMat}
    {sh : γ → List (List (ℕ × Bool × ℕ))} (hp : ComputableInPolyTime p enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) (hC : ComputableInPolyTime C enc encUnary)
    (hra : ComputableInPolyTime ra enc (encList encUnary))
    (hca : ComputableInPolyTime ca enc (encList encUnary))
    (hMs : ComputableInPolyTime Ms enc (encList encFMat))
    (hMds : ComputableInPolyTime Mds enc (encList encFMat))
    (hsh : ComputableInPolyTime sh enc encShapeT) :
    ComputableInPolyTime (fun a => tensorMatR (p a) (R a) (C a) (ra a) (ca a) (Ms a) (Mds a)
      (sh a)) enc encFMat :=
  tensorMatR_polyTime.comp (g := fun a => (p a, R a, C a, ra a, ca a, Ms a, Mds a, sh a))
    (hp.prod (hR.prod (hC.prod (hra.prod (hca.prod (hMs.prod (hMds.prod hsh)))))))

end Compositional

end GroupIso.Deg2.W3Convert
