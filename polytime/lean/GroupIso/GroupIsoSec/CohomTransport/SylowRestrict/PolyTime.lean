import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.Inst

/-!
# The instance restricted to a Sylow subgroup: polynomial time

Certificates for the list computations of `SylowRestrict/Table.lean` and
`SylowRestrict/Inst.lean`: the listed subgroup, positions, the subgroup table, the restricted
automorphisms and cochains, the matrices along straight-line programs (`rhoL`), and the
restricted instance (`sylowRes_polyTime`), through its tuple form (`resT`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg5

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem subL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => subL x.1 x.2)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold subL; polytime

@[fun_prop]
theorem subL_polyTime' {n : γ → ℕ} {S : γ → List ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encUnary)) :
    ComputableInPolyTime (fun a => subL (n a) (S a)) enc (encList encUnary) :=
  subL_polyTime.comp (g := fun a => (n a, S a)) (hn.prod hS)

theorem posIn_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => posIn x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold posIn; polytime

@[fun_prop]
theorem posIn_polyTime' {L : γ → List ℕ} {x : γ → ℕ}
    (hL : ComputableInPolyTime L enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a => posIn (L a) (x a)) enc encUnary :=
  posIn_polyTime.comp (g := fun a => (L a, x a)) (hL.prod hx)

theorem subTable_polyTime : ComputableInPolyTime (fun x : CayleyTable × List ℕ => subTable x.1 x.2)
    (encPair encTable (encList encUnary)) encTable := by
  unfold subTable; polytime

@[fun_prop]
theorem subTable_polyTime' {T : γ → CayleyTable} {L : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hL : ComputableInPolyTime L enc (encList encUnary)) :
    ComputableInPolyTime (fun a => subTable (T a) (L a)) enc encTable :=
  subTable_polyTime.comp (g := fun a => (T a, L a)) (hT.prod hL)

theorem resPerm_polyTime : ComputableInPolyTime (fun x : List ℕ × List ℕ => resPerm x.1 x.2)
    (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  unfold resPerm; polytime

@[fun_prop]
theorem resPerm_polyTime' {L b : γ → List ℕ} (hL : ComputableInPolyTime L enc (encList encUnary))
    (hb : ComputableInPolyTime b enc (encList encUnary)) :
    ComputableInPolyTime (fun a => resPerm (L a) (b a)) enc (encList encUnary) :=
  resPerm_polyTime.comp (g := fun a => (L a, b a)) (hL.prod hb)

theorem resLen_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => resLen x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold resLen; polytime

@[fun_prop]
theorem resLen_polyTime' {s j : γ → ℕ} (hs : ComputableInPolyTime s enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => resLen (s a) (j a)) enc encUnary :=
  resLen_polyTime.comp (g := fun a => (s a, j a)) (hs.prod hj)

theorem resIdx_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ × ℕ => resIdx x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encUnary encUnary))) encUnary := by
  unfold resIdx
  -- `polytime` does not combine the sum directly; certify it with `unary_add'`
  have h1 : ComputableInPolyTime
      (fun x : ℕ × List ℕ × ℕ × ℕ => x.2.1.getD (x.2.2.2 / x.2.1.length) 0 * x.1)
      (encPair encUnary (encPair (encList encUnary) (encPair encUnary encUnary))) encUnary := by
    polytime
  have h2 : ComputableInPolyTime
      (fun x : ℕ × List ℕ × ℕ × ℕ => x.2.1.getD (x.2.2.2 % x.2.1.length) 0)
      (encPair encUnary (encPair (encList encUnary) (encPair encUnary encUnary))) encUnary := by
    polytime
  have h3 := unary_add' h1 h2
  polytime

@[fun_prop]
theorem resIdx_polyTime' {n j t : γ → ℕ} {L : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hL : ComputableInPolyTime L enc (encList encUnary))
    (hj : ComputableInPolyTime j enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => resIdx (n a) (L a) (j a) (t a)) enc encUnary :=
  resIdx_polyTime.comp (g := fun a => (n a, L a, j a, t a)) (hn.prod (hL.prod (hj.prod ht)))

theorem resC_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ × List FVec => resC x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encUnary (encList encFVec))))
    (encList encFVec) := by
  unfold resC; polytime

@[fun_prop]
theorem resC_polyTime' {n j : γ → ℕ} {L : γ → List ℕ} {f : γ → List FVec}
    (hn : ComputableInPolyTime n enc encUnary) (hL : ComputableInPolyTime L enc (encList encUnary))
    (hj : ComputableInPolyTime j enc encUnary) (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun a => resC (n a) (L a) (j a) (f a)) enc (encList encFVec) :=
  resC_polyTime.comp (g := fun a => (n a, L a, j a, f a)) (hn.prod (hL.prod (hj.prod hf)))

end Compositional

/-! ### The restricted instance -/

/-- `sylowResI` on the tuple form of instances. -/
def resT (t : CohomTransInst.Tuple) (S : List ℕ) (rho : List (List FMat)) :
    CohomTransInst.Tuple :=
  ((t.1.1, subTable t.1.2.1 (subL t.1.2.1.length S), List.range (subL t.1.2.1.length S).length,
      t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2.map (resPerm (subL t.1.2.1.length S))),
    t.2.1, t.2.2.1, rho, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.1.map (resC t.1.2.1.length (subL t.1.2.1.length S) t.2.1),
    t.2.2.2.2.2.2.2.2.2.1.map (resC t.1.2.1.length (subL t.1.2.1.length S) t.2.1),
    t.2.2.2.2.2.2.2.2.2.2.1.map (resC t.1.2.1.length (subL t.1.2.1.length S) t.2.1),
    resC t.1.2.1.length (subL t.1.2.1.length S) t.2.1 t.2.2.2.2.2.2.2.2.2.2.2.1,
    resC t.1.2.1.length (subL t.1.2.1.length S) t.2.1 t.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem sylowResI_eq_resT (J : CohomTransInst) (S : List ℕ) (rho : List (List FMat)) :
    sylowResI J S rho = CohomTransInst.equivTuple.symm (resT (CohomTransInst.equivTuple J) S rho) := by
  rcases J with ⟨⟨⟩, j, dims, rhoQ, alphaΓ, shape, PB, NB, N, P, c, x, y, budget⟩
  simp [sylowResI, resT, CohomTransInst.equivTuple, Function.comp_def]

/-- The encoding of the arguments of `resT`. -/
noncomputable abbrev encResTIn : CohomTransInst.Tuple × List ℕ × List (List FMat) ↪ List Bool :=
  encPair encCohomT (encPair (encList encUnary) (encList (encList encFMat)))

theorem resT_polyTime : ComputableInPolyTime
    (fun z : CohomTransInst.Tuple × List ℕ × List (List FMat) => resT z.1 z.2.1 z.2.2)
    encResTIn encCohomT := by
  unfold resT
  polytime

section Memb

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

theorem rhoL_polyTime : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => rhoL memb x.1 x.2)
    (encPair CohomTransInst.enc (encList encUnary)) (encList (encList encFMat)) := by
  let E := encPair CohomTransInst.enc (encList encUnary)
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) E CohomTransInst.enc :=
    fst _ _
  have hn : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1.base.Q.length) E
      encUnary := fn_polyTime hI
  have hL : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      subL x.1.base.Q.length x.2) E (encList encUnary) := subL_polyTime' hn (snd _ _)
  have hbody : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ =>
      (rhoOf memb y.1.1 y.2).1) (encPair E encUnary) (encList encFMat) :=
    (fst _ _).comp ((rhoOf_polyTime hmembPT).comp
      (g := fun y : (CohomTransInst × List ℕ) × ℕ => (y.1.1, y.2))
      (((fst _ _).comp (fst _ _)).prod (snd _ _)))
  exact mapWithInput (f := fun (x : CohomTransInst × List ℕ) a => (rhoOf memb x.1 a).1) hL hbody

/-- **The restriction to a Sylow subgroup is polynomial-time.** -/
theorem sylowRes_polyTime : ComputableInPolyTime (sylowRes memb)
    (encPair CohomTransInst.enc (encList encUnary)) CohomTransInst.enc := by
  have h := cohomOfTuple_polyTime.comp (resT_polyTime.comp
    (g := fun x : CohomTransInst × List ℕ =>
      (CohomTransInst.equivTuple x.1, x.2, rhoL memb x.1 x.2))
    ((cohomTuple_polyTime.comp (fst _ _)).prod ((snd _ _).prod (rhoL_polyTime hmembPT))))
  convert h using 1
  funext x
  exact sylowResI_eq_resT x.1 x.2 _

end Memb

end GroupIso.GroupIsoSec.CohomAlg5
