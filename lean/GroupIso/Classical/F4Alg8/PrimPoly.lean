import GroupIso.Classical.F4Alg8.PrimAlg
import GroupIso.Classical.F2ClCoh.InsPoly

/-!
# `tensor:cubic-cohomology`: the computation of `b` runs in polynomial time

The encoding of instances (`PrimInst.enc`: the field `(p, poly)`, the dimensions, the generator
matrices and the values of the cocycle, all numbers in unary) and `primAlg_polyTime`: the
algorithm calls the polynomial-time columns of `tensor:insertion-support` (iii)
(`F2ClCoh.insAlg_polyTime`), one kernel and one linear system over `F_q` (`FqLA`), with entries
built by field operations.

Not a numbered environment.
-/

namespace GroupIso.F4Alg8

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA GroupIso.MTC.Alg GroupIso.F2ClCoh

namespace PrimInst

/-- Instances as tuples. -/
def equivTuple : PrimInst ≃
    (ℕ × List ℕ) × (ℕ × ℕ × ℕ) × List (FMat × FMat × FMat) × List FVec where
  toFun I := ((I.p, I.poly), (I.n₁, I.n₂, I.n₃), I.gens, I.cv)
  invFun t := ⟨t.1.1, t.1.2, t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instance tuples. -/
abbrev encT : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) × List (FMat × FMat × FMat) × List FVec ↪ List Bool :=
  encPair encField (encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList (encPair encFMat (encPair encFMat encFMat))) (encList encFVec)))

/-- **The encoding of instances.** -/
noncomputable def enc : PrimInst ↪ List Bool := encOfEquiv equivTuple encT

end PrimInst

theorem primTuple_polyTime : ComputableInPolyTime PrimInst.equivTuple PrimInst.enc PrimInst.encT :=
  of_eq fun _ => rfl

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

theorem cubeM_polyTime' {p n₁ n₂ n₃ : α → ℕ} {poly : α → List ℕ} {g : α → FMat × FMat × FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (h₁ : ComputableInPolyTime n₁ encIn encUnary) (h₂ : ComputableInPolyTime n₂ encIn encUnary)
    (h₃ : ComputableInPolyTime n₃ encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encPair encFMat (encPair encFMat encFMat))) :
    ComputableInPolyTime (fun x => cubeM ⟨p x, poly x⟩ (n₁ x) (n₂ x) (n₃ x) (g x)) encIn
      encFMat := by
  unfold cubeM
  exact kronQ_polyTime' hp hpoly h₁ (unary_mul' h₂ h₃) ((fst _ _).comp hg)
    (kronQ_polyTime' hp hpoly h₂ h₃ ((fst _ _).comp ((snd _ _).comp hg))
      ((snd _ _).comp ((snd _ _).comp hg)))

theorem eqRow_polyTime' {p N : α → ℕ} {poly : α → List ℕ} {M : α → FMat} {y : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hN : ComputableInPolyTime N encIn encUnary) (hM : ComputableInPolyTime M encIn encFMat)
    (hy : ComputableInPolyTime y encIn encFVec) :
    ComputableInPolyTime (fun x => eqRow ⟨p x, poly x⟩ (N x) (M x) (y x)) encIn encFVec := by
  unfold eqRow
  have hl : ComputableInPolyTime (fun x => List.range (N x)) encIn (encList encUnary) := by
    clear hM hy hpoly hp
    polytime
  refine mapWithInput (f := fun x v => subE ⟨p x, poly x⟩
    (dotE ⟨p x, poly x⟩ (N x) (y x) (colL (N x) v (M x))) (vget (y x) v)) hl ?_
  have h1 : ComputableInPolyTime (fun q : α × ℕ => q.1) (encPair encIn encUnary) encIn := fst _ _
  have h2 : ComputableInPolyTime (fun q : α × ℕ => q.2) (encPair encIn encUnary) encUnary :=
    snd _ _
  exact subE_polyTime' (hp.comp h1) (hpoly.comp h1)
    (dotE_polyTime' (hp.comp h1) (hpoly.comp h1) (hN.comp h1) (hy.comp h1)
      (colL_polyTime' (hN.comp h1) h2 (hM.comp h1)))
    (vget_polyTime' (hy.comp h1) h2)

end Compositional

/-- The encoding of the inputs of `eqsL`. -/
abbrev encE : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) × List (FMat × FMat × FMat) × List FVec × List FVec ↪
    List Bool :=
  encPair encField (encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList (encPair encFMat (encPair encFMat encFMat)))
      (encPair (encList encFVec) (encList encFVec))))

theorem eqsL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) × List (FMat × FMat × FMat) × List FVec × List FVec =>
      eqsL ⟨z.1.1, z.1.2⟩ z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    encE (encList (encPair encFVec encFElt)) := by
  unfold eqsL
  have hl : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => List.range z.2.2.1.length) encE
      (encList encUnary) := by
    polytime
  refine flatMapWithInput hl ?_
  -- the inner map over `P`
  have hP : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec) × ℕ => q.1.2.2.2.2)
      (encPair encE encUnary) (encList encFVec) := by
    polytime
  refine mapWithInput hP ?_
  have hz : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec) × ℕ) × FVec => r.1.1)
      (encPair (encPair encE encUnary) encFVec) encE := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec) × ℕ) × FVec => r.1.2)
      (encPair (encPair encE encUnary) encFVec) encUnary := (snd _ _).comp (fst _ _)
  have hy : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec) × ℕ) × FVec => r.2)
      (encPair (encPair encE encUnary) encFVec) encFVec := snd _ _
  have hp : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => z.1.1) encE encUnary := by polytime
  have hpoly : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => z.1.2) encE (encList encUnary) := by
    polytime
  have h₁ : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => z.2.1.1) encE encUnary := by polytime
  have h₂ : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => z.2.1.2.1) encE encUnary := by polytime
  have h₃ : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => z.2.1.2.2) encE encUnary := by polytime
  have hgs : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => z.2.2.1) encE
      (encList (encPair encFMat (encPair encFMat encFMat))) := by polytime
  have hcv : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec => z.2.2.2.1) encE (encList encFVec) := by
    polytime
  have hN := unary_mul' (h₁.comp hz) (unary_mul' (h₂.comp hz) (h₃.comp hz))
  have hg : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec) × ℕ) × FVec =>
        r.1.1.2.2.1.getD r.1.2 ([], [], [])) (encPair (encPair encE encUnary) encFVec)
      (encPair encFMat (encPair encFMat encFMat)) :=
    listGetDWithInput (hgs.comp hz) ht ([], [], [])
  have hc : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × (ℕ × ℕ × ℕ) ×
      List (FMat × FMat × FMat) × List FVec × List FVec) × ℕ) × FVec =>
        r.1.1.2.2.2.1.getD r.1.2 []) (encPair (encPair encE encUnary) encFVec) encFVec :=
    listGetDWithInput (hcv.comp hz) ht []
  exact (eqRow_polyTime' (hp.comp hz) (hpoly.comp hz) hN
    (cubeM_polyTime' (hp.comp hz) (hpoly.comp hz) (h₁.comp hz) (h₂.comp hz) (h₃.comp hz) hg)
    hy).prod (dotE_polyTime' (hp.comp hz) (hpoly.comp hz) hN hy hc)

theorem insOfPrim_polyTime : ComputableInPolyTime (fun I : PrimInst => I.ins) PrimInst.enc
    InsInst.enc := by
  have ht := primTuple_polyTime
  have h : ComputableInPolyTime (fun I : PrimInst =>
      (((PrimInst.equivTuple I).1.1, (PrimInst.equivTuple I).1.2),
        ((PrimInst.equivTuple I).2.1.1, (PrimInst.equivTuple I).2.1.2.1,
          (PrimInst.equivTuple I).2.1.2.2, 0),
        (PrimInst.equivTuple I).2.2.1.map fun g => (g.1, g.2.1, g.2.2, ([] : FMat))))
      PrimInst.enc InsInst.encT := by
    polytime
  exact ComputableInPolyTime.of_enc_eq h fun _ => rfl

theorem prim_fields_polyTime :
    ComputableInPolyTime (fun I : PrimInst => I.p) PrimInst.enc encUnary ∧
    ComputableInPolyTime (fun I : PrimInst => I.poly) PrimInst.enc (encList encUnary) ∧
    ComputableInPolyTime (fun I : PrimInst => I.n₁) PrimInst.enc encUnary ∧
    ComputableInPolyTime (fun I : PrimInst => I.n₂) PrimInst.enc encUnary ∧
    ComputableInPolyTime (fun I : PrimInst => I.n₃) PrimInst.enc encUnary ∧
    ComputableInPolyTime (fun I : PrimInst => I.gens) PrimInst.enc
      (encList (encPair encFMat (encPair encFMat encFMat))) ∧
    ComputableInPolyTime (fun I : PrimInst => I.cv) PrimInst.enc (encList encFVec) := by
  have ht := primTuple_polyTime
  exact ⟨(fst _ _).comp ((fst _ _).comp ht), (snd _ _).comp ((fst _ _).comp ht),
    (fst _ _).comp ((fst _ _).comp ((snd _ _).comp ht)),
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp ht))),
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp ht))),
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ht)),
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht))⟩

theorem js_polyTime : ComputableInPolyTime (fun I : PrimInst => I.js) PrimInst.enc
    (encList encFVec) := by
  have h := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp (insAlg_polyTime.comp insOfPrim_polyTime)))
  exact h

theorem perpL_polyTime : ComputableInPolyTime (fun I : PrimInst => I.perpL) PrimInst.enc
    (encList encFVec) := by
  obtain ⟨hp, hpoly, h₁, h₂, h₃, -, -⟩ := prim_fields_polyTime
  have hjs := js_polyTime
  exact kernel_polyTime' hp hpoly ((length_list _).comp hjs) (unary_mul' h₁ (unary_mul' h₂ h₃)) hjs

theorem eqs_polyTime : ComputableInPolyTime (fun I : PrimInst => I.eqs) PrimInst.enc
    (encList (encPair encFVec encFElt)) := by
  obtain ⟨hp, hpoly, h₁, h₂, h₃, hgs, hcv⟩ := prim_fields_polyTime
  have hP := perpL_polyTime
  exact eqsL_polyTime.comp (g := fun I : PrimInst => ((I.p, I.poly), (I.n₁, I.n₂, I.n₃), I.gens, I.cv,
    I.perpL)) ((hp.prod hpoly).prod ((h₁.prod (h₂.prod h₃)).prod (hgs.prod (hcv.prod hP))))

/-- **`primAlg` runs in polynomial time.** -/
theorem primAlg_polyTime : ComputableInPolyTime primAlg PrimInst.enc (encOption encFVec) := by
  obtain ⟨hp, hpoly, h₁, h₂, h₃, -, -⟩ := prim_fields_polyTime
  have he := eqs_polyTime
  have hA : ComputableInPolyTime (fun I : PrimInst => I.eqs.map Prod.fst) PrimInst.enc encFMat :=
    (map (fst encFVec encFElt)).comp he
  have hb : ComputableInPolyTime (fun I : PrimInst => I.eqs.map Prod.snd) PrimInst.enc encFVec :=
    (map (snd encFVec encFElt)).comp he
  exact solve_polyTime' hp hpoly ((length_list _).comp he) (unary_mul' h₁ (unary_mul' h₂ h₃)) hA hb

end GroupIso.F4Alg8
