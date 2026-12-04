import GroupIso.Classical.F2ClCoh.InsPolyKap
import GroupIso.Classical.F2ClCoh.InsSpec

/-!
# The algorithm of `tensor:insertion-support` (iii) runs in polynomial time

The encodings of instances (`InsInst.enc`: the field `(p, poly)`, the dimensions and the generator
matrices, all numbers in unary) and of answers (`InsInst.encOut`), and `insAlg_polyTime`. Every
step is a kernel or a span basis over `F_q` (`FqLA`) of a matrix built entrywise from the input
by field multiplications (`tensor:insertion-support`: "computable by linear equations on the input
matrices").

Not a numbered environment; all proved.
-/

namespace GroupIso.F2ClCoh

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA GroupIso.MTC.Alg

namespace InsInst

/-- Instances as tuples. -/
def equivTuple : InsInst ≃ (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × List (FMat × FMat × FMat × FMat) where
  toFun I := ((I.p, I.poly), (I.n₁, I.n₂, I.n₃, I.nU), I.gens)
  invFun t := ⟨t.1.1, t.1.2, t.2.1.1, t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instance tuples. -/
abbrev encT : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × List (FMat × FMat × FMat × FMat) ↪ List Bool :=
  encPair encField (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encList (encPair encFMat (encPair encFMat (encPair encFMat encFMat)))))

/-- **The encoding of instances.** -/
noncomputable def enc : InsInst ↪ List Bool := encOfEquiv equivTuple encT

/-- **The encoding of answers.** -/
abbrev encOut : InsOut ↪ List Bool :=
  encPair (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec)))
    (encPair (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec)))
      (encPair (encPair (encList encFVec) (encPair (encList encFVec) (encPair (encList encFVec)
        (encList encFVec)))) (encList encFMat)))

end InsInst

theorem insTuple_polyTime : ComputableInPolyTime InsInst.equivTuple InsInst.enc InsInst.encT :=
  of_eq fun _ => rfl

section Fields

theorem ins_p : ComputableInPolyTime (fun I : InsInst => I.p) InsInst.enc encUnary :=
  (fst _ _).comp ((fst _ _).comp insTuple_polyTime)
theorem ins_poly : ComputableInPolyTime (fun I : InsInst => I.poly) InsInst.enc (encList encUnary) :=
  (snd _ _).comp ((fst _ _).comp insTuple_polyTime)
theorem ins_n₁ : ComputableInPolyTime (fun I : InsInst => I.n₁) InsInst.enc encUnary :=
  (fst _ _).comp ((fst _ _).comp ((snd _ _).comp insTuple_polyTime))
theorem ins_n₂ : ComputableInPolyTime (fun I : InsInst => I.n₂) InsInst.enc encUnary :=
  (fst _ _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp insTuple_polyTime)))
theorem ins_n₃ : ComputableInPolyTime (fun I : InsInst => I.n₃) InsInst.enc encUnary :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp
    insTuple_polyTime))))
theorem ins_nU : ComputableInPolyTime (fun I : InsInst => I.nU) InsInst.enc encUnary :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp
    insTuple_polyTime))))
theorem ins_gens : ComputableInPolyTime (fun I : InsInst => I.gens) InsInst.enc
    (encList (encPair encFMat (encPair encFMat (encPair encFMat encFMat)))) :=
  (snd _ _).comp ((snd _ _).comp insTuple_polyTime)

end Fields

/-! ### The components -/

theorem insB₁_polyTime : ComputableInPolyTime InsInst.B₁ InsInst.enc (encList encFVec) := by
  have hp := ins_p; have hpoly := ins_poly; have h₂ := ins_n₂; have h₃ := ins_n₃
  have hg := ins_gens
  have hCs : ComputableInPolyTime (fun I : InsInst =>
      I.gens.map fun g => kronQ ⟨I.p, I.poly⟩ I.n₂ I.n₃ g.2.1 g.2.2.1) InsInst.enc
      (encList encFMat) := by
    polytime
  exact invQ_polyTime' hp hpoly (unary_mul' h₂ h₃) hCs

theorem insB₂_polyTime : ComputableInPolyTime InsInst.B₂ InsInst.enc (encList encFVec) := by
  have hp := ins_p; have hpoly := ins_poly; have h₁ := ins_n₁; have h₃ := ins_n₃
  have hg := ins_gens
  have hCs : ComputableInPolyTime (fun I : InsInst =>
      I.gens.map fun g => kronQ ⟨I.p, I.poly⟩ I.n₁ I.n₃ g.1 g.2.2.1) InsInst.enc
      (encList encFMat) := by
    polytime
  exact invQ_polyTime' hp hpoly (unary_mul' h₁ h₃) hCs

theorem insB₃_polyTime : ComputableInPolyTime InsInst.B₃ InsInst.enc (encList encFVec) := by
  have hp := ins_p; have hpoly := ins_poly; have h₁ := ins_n₁; have h₂ := ins_n₂
  have hg := ins_gens
  have hCs : ComputableInPolyTime (fun I : InsInst =>
      I.gens.map fun g => kronQ ⟨I.p, I.poly⟩ I.n₁ I.n₂ g.1 g.2.1) InsInst.enc
      (encList encFMat) := by
    polytime
  exact invQ_polyTime' hp hpoly (unary_mul' h₁ h₂) hCs

theorem insH₁_polyTime : ComputableInPolyTime InsInst.H₁ InsInst.enc (encList encFVec) := by
  have hg := ins_gens
  have hACs : ComputableInPolyTime (fun I : InsInst => I.gens.map fun g => (g.2.2.2, g.1))
      InsInst.enc (encList (encPair encFMat encFMat)) := by
    polytime
  exact homQ_polyTime' ins_p ins_poly ins_n₁ ins_nU hACs

theorem insH₂_polyTime : ComputableInPolyTime InsInst.H₂ InsInst.enc (encList encFVec) := by
  have hg := ins_gens
  have hACs : ComputableInPolyTime (fun I : InsInst => I.gens.map fun g => (g.2.2.2, g.2.1))
      InsInst.enc (encList (encPair encFMat encFMat)) := by
    polytime
  exact homQ_polyTime' ins_p ins_poly ins_n₂ ins_nU hACs

theorem insH₃_polyTime : ComputableInPolyTime InsInst.H₃ InsInst.enc (encList encFVec) := by
  have hg := ins_gens
  have hACs : ComputableInPolyTime (fun I : InsInst => I.gens.map fun g => (g.2.2.2, g.2.2.1))
      InsInst.enc (encList (encPair encFMat encFMat)) := by
    polytime
  exact homQ_polyTime' ins_p ins_poly ins_n₃ ins_nU hACs

theorem insHT_polyTime : ComputableInPolyTime InsInst.HT InsInst.enc (encList encFVec) := by
  have hp := ins_p; have hpoly := ins_poly; have h₁ := ins_n₁; have h₂ := ins_n₂
  have h₃ := ins_n₃; have hg := ins_gens
  have hACs : ComputableInPolyTime (fun I : InsInst => I.gens.map fun g =>
      (g.2.2.2, kronQ ⟨I.p, I.poly⟩ I.n₁ (I.n₂ * I.n₃) g.1 (kronQ ⟨I.p, I.poly⟩ I.n₂ I.n₃ g.2.1
        g.2.2.1))) InsInst.enc (encList (encPair encFMat encFMat)) := by
    polytime
  exact homQ_polyTime' hp hpoly (unary_mul' h₁ (unary_mul' h₂ h₃)) ins_nU hACs

theorem insCs_polyTime : ComputableInPolyTime InsInst.cs InsInst.enc (encList encFVec) :=
  jCols_polyTime.comp (g := fun I : InsInst => (I.n₁, I.n₂, I.n₃, I.B₁, I.B₂, I.B₃))
    (ins_n₁.prod (ins_n₂.prod (ins_n₃.prod (insB₁_polyTime.prod (insB₂_polyTime.prod
      insB₃_polyTime)))))

/-- **`insAlg` is polynomial-time.** -/
theorem insAlg_polyTime : ComputableInPolyTime insAlg InsInst.enc InsInst.encOut := by
  have hN := unary_mul' ins_n₁ (unary_mul' ins_n₂ ins_n₃)
  have hImg := spanBasis_polyTime' ins_p ins_poly hN insCs_polyTime
  have hM := colMat_polyTime.comp (g := fun I : InsInst => (I.n₁ * (I.n₂ * I.n₃), I.cs))
    (hN.prod insCs_polyTime)
  have hKer := kernel_polyTime' ins_p ins_poly hN ((length_list _).comp insCs_polyTime) hM
  have hKF := kapAll_polyTime.comp (g := fun I : InsInst =>
    ((I.p, I.poly), (I.n₁, I.n₂, I.n₃, I.nU), (I.B₁, I.B₂, I.B₃), (I.H₁, I.H₂, I.H₃)))
    ((ins_p.prod ins_poly).prod ((ins_n₁.prod (ins_n₂.prod (ins_n₃.prod ins_nU))).prod
      ((insB₁_polyTime.prod (insB₂_polyTime.prod insB₃_polyTime)).prod
        (insH₁_polyTime.prod (insH₂_polyTime.prod insH₃_polyTime)))))
  have h := (insB₁_polyTime.prod (insB₂_polyTime.prod insB₃_polyTime)).prod
    ((insCs_polyTime.prod (hImg.prod hKer)).prod
      ((insH₁_polyTime.prod (insH₂_polyTime.prod (insH₃_polyTime.prod insHT_polyTime))).prod
        hKF))
  unfold insAlg
  exact h

end GroupIso.F2ClCoh
