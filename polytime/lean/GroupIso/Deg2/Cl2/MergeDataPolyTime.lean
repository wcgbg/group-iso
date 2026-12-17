import GroupIso.Deg2.Cl2.MergeData
import GroupIso.Deg2.Cl.Access

/-!
# The merge data in polynomial time

The polynomial-time certificate of `Cl2.mdAlg` (`Cl2/MergeData.lean`): the data read by the merge
(`mTup`) are projections of the encoded instance, and `mdT` is a nested map over the argument
spaces of field arithmetic (`MTC.Alg.frobE`, `MTC.Alg.dotE`), with the field encoded as
`(p, poly)` and all numbers in unary.
-/

namespace GroupIso.Deg2.Cl2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA GroupIso.MTC.Alg

/-- The encoding of the data read by the merge. -/
abbrev encMTup : MTup ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList (encPair encUnary encBool))
    (encPair (encList (encPair encUnary QTMTInst.encFMat)) (encList (encPair encField encUnary))))

theorem colElt_polyTime : ComputableInPolyTime
    (fun x : ℕ × FMat × ℕ × ℕ => colElt x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair QTMTInst.encFMat (encPair encUnary encUnary))) encFElt := by
  unfold colElt entN
  fun_prop

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem colElt_polyTime' {f x a : α → ℕ} {E : α → FMat}
    (hf : ComputableInPolyTime f encIn encUnary) (hE : ComputableInPolyTime E encIn QTMTInst.encFMat)
    (hx : ComputableInPolyTime x encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun y => colElt (f y) (E y) (x y) (a y)) encIn encFElt :=
  colElt_polyTime.comp (g := fun y => (f y, E y, x y, a y)) (hf.prod (hE.prod (hx.prod ha)))

end Compositional

theorem colVecF_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat × ℕ =>
      colVecF ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat encUnary))))
    encFVec := by
  unfold colVecF FieldPres.deg
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem colVecF_polyTime' {p n c x : α → ℕ} {poly : α → List ℕ} {E : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary)
    (hE : ComputableInPolyTime E encIn QTMTInst.encFMat)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun y => colVecF ⟨p y, poly y⟩ (n y) (c y) (E y) (x y)) encIn encFVec :=
  colVecF_polyTime.comp (g := fun y => ((p y, poly y), n y, c y, E y, x y))
    ((hp.prod hpoly).prod (hn.prod (hc.prod (hE.prod hx))))

end Compositional

theorem pairMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × ℕ × ℕ × FMat × FMat =>
      pairMat ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair QTMTInst.encFMat QTMTInst.encFMat)))))) QTMTInst.encFMat := by
  unfold pairMat
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem pairMat_polyTime' {p n di dk c : α → ℕ} {poly : α → List ℕ} {Ei Ek : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hdi : ComputableInPolyTime di encIn encUnary)
    (hdk : ComputableInPolyTime dk encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary)
    (hEi : ComputableInPolyTime Ei encIn QTMTInst.encFMat)
    (hEk : ComputableInPolyTime Ek encIn QTMTInst.encFMat) :
    ComputableInPolyTime (fun y => pairMat ⟨p y, poly y⟩ (n y) (di y) (dk y) (c y) (Ei y) (Ek y))
      encIn QTMTInst.encFMat :=
  pairMat_polyTime.comp (g := fun y => ((p y, poly y), n y, di y, dk y, c y, Ei y, Ek y))
    ((hp.prod hpoly).prod (hn.prod (hdi.prod (hdk.prod (hc.prod (hEi.prod hEk))))))

end Compositional

theorem mdT_polyTime : ComputableInPolyTime mdT encMTup encMD := by
  unfold mdT pairT fieldT natT pairB twC FieldPres.deg
  fun_prop

/-! ### Reading the data from the instance -/

/-- The encoding of the tuple form of a classical factor. -/
abbrev encCFTup : ClassicalFactor.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary
    (encPair (encPair encBool encBool) (encPair QTMTInst.encFMat (encList QTMTInst.encFMat))))

/-- The encoding of the tuple form of an instance. -/
noncomputable abbrev encCQTup : QTMTInst × CentralProductPres × List (ℕ × Bool) × List (ℕ × FMat) ↪ List Bool :=
  encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
    (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))

theorem factors_tup : ComputableInPolyTime
    (fun I : ClassicalQTMTInst => I.cp.factors.map ClassicalFactor.equivTuple)
    ClassicalQTMTInst.enc (encList encCFTup) := by
  have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc encCQTup :=
    of_eq fun _ => rfl
  have h2 : ComputableInPolyTime CentralProductPres.equivTuple CentralProductPres.enc
      (encPair (encList ClassicalFactor.enc) (encList (encList QTMTInst.encFMat))) :=
    of_eq fun _ => rfl
  have h3 : ComputableInPolyTime (fun l : List ClassicalFactor => l.map ClassicalFactor.equivTuple)
      (encList ClassicalFactor.enc) (encList encCFTup) :=
    of_eq fun l => by
      change List.flatMap _ (List.map _ l) = List.flatMap _ l
      rw [List.flatMap_map]
      rfl
  have h4 : ComputableInPolyTime (fun I : ClassicalQTMTInst => I.cp) ClassicalQTMTInst.enc
      CentralProductPres.enc := (fst _ _).comp ((snd _ _).comp h1)
  have h5 : ComputableInPolyTime (fun C : CentralProductPres => C.factors) CentralProductPres.enc
      (encList ClassicalFactor.enc) := (fst _ _).comp h2
  exact h3.comp (h5.comp h4)

theorem mTup_polyTime : ComputableInPolyTime mTup ClassicalQTMTInst.enc encMTup := by
  have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc encCQTup :=
    of_eq fun _ => rfl
  have hq : ComputableInPolyTime (fun I : ClassicalQTMTInst => I.qtmt) ClassicalQTMTInst.enc
      QTMTInst.enc := (fst _ _).comp h1
  have hd : ComputableInPolyTime (fun I : ClassicalQTMTInst => I.qtmt.dims) ClassicalQTMTInst.enc
      (encList encUnary) := Cl.q_dims.comp hq
  have hfo : ComputableInPolyTime (fun I : ClassicalQTMTInst => I.factorOf) ClassicalQTMTInst.enc
      (encList (encPair encUnary encBool)) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp h1))
  have hco : ComputableInPolyTime (fun I : ClassicalQTMTInst => I.coords) ClassicalQTMTInst.enc
      (encList (encPair encUnary QTMTInst.encFMat)) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp h1))
  have hm : ComputableInPolyTime (fun l : List ClassicalFactor.Tuple => l.map fun t => (t.1, t.2.1))
      (encList encCFTup) (encList (encPair encField encUnary)) := by
    polytime
  have hf : ComputableInPolyTime
      (fun I : ClassicalQTMTInst => I.cp.factors.map fun F => ((F.field.p, F.field.poly), F.n))
      ClassicalQTMTInst.enc (encList (encPair encField encUnary)) := by
    have heq : (fun I : ClassicalQTMTInst =>
        I.cp.factors.map fun F => ((F.field.p, F.field.poly), F.n)) =
        (fun l : List ClassicalFactor.Tuple => l.map fun t => (t.1, t.2.1)) ∘
          (fun I : ClassicalQTMTInst => I.cp.factors.map ClassicalFactor.equivTuple) := by
      funext I
      simp only [Function.comp_apply, List.map_map]
      rfl
    rw [heq]
    exact hm.comp factors_tup
  exact hd.prod (hfo.prod (hco.prod hf))

/-- **`mdAlg` runs in polynomial time.** -/
theorem mdAlg_polyTime : ComputableInPolyTime mdAlg ClassicalQTMTInst.enc encMD :=
  mdT_polyTime.comp mTup_polyTime

end GroupIso.Deg2.Cl2
