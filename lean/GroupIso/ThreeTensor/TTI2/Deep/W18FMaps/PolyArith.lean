import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Alg
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# Polynomial time of the field arithmetic of `W18FMaps.Alg`

Certificates for `evalE`, `frobE`, `frobIt` (folds with states in normal form), `combE`, `regL`,
`kronL` and `powL`, each with a composed `@[fun_prop]` form.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA
open GroupIso.MTC.Alg (rd addE mulE length_encFElt_rd rd_polyTime' addE_polyTime' mulE_polyTime')

theorem evalE_steps (F : FieldPres) (y : FElt) :
    ∀ (l : List ℕ) (z : FElt), ∃ z',
      l.foldl (fun acc c => rd F (addE (mulE F acc y) [c])) (rd F z) = rd F z' := by
  intro l
  induction l with
  | nil => intro z; exact ⟨z, rfl⟩
  | cons c l ih => intro z; exact ih _

theorem length_encFElt_evalE (F : FieldPres) (e y : FElt) :
    (encFElt (evalE F e y)).length ≤ (F.poly.length - 1) * (2 * F.p + 1) := by
  obtain ⟨z, hz⟩ := evalE_steps F y e.reverse []
  rw [evalE, hz]
  exact length_encFElt_rd F z

section Base

theorem evalE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt × FElt => evalE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encFElt encFElt)) encFElt := by
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => (x.1, x.2.2))
      (encPair encField (encPair encFElt encFElt)) (encPair encField encFElt) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => x.2.1.reverse)
      (encPair encField (encPair encFElt encFElt)) (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => rd ⟨x.1.1, x.1.2⟩ [])
      (encPair encField (encPair encFElt encFElt)) encFElt := by
    polytime
  have hstep : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × FElt) × FElt) × ℕ =>
      rd ⟨q.1.1.1.1, q.1.1.1.2⟩ (addE (mulE ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.2 q.1.1.2) [q.2]))
      (encPair (encPair (encPair encField encFElt) encFElt) encUnary) encFElt := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × FElt × FElt =>
      (encPair encField (encPair encFElt encFElt) x).length)
      (fun x => (x.1.2.length - 1) * (2 * x.1.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt =>
        (x.1.2.length - 1) * (2 * x.1.1 + 1))
        (encPair encField (encPair encFElt encFElt)) encUnary := by
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encFElt) (encP := encPair encField encFElt)
    (step := fun (par : (ℕ × List ℕ) × FElt) acc c =>
      rd ⟨par.1.1, par.1.2⟩ (addE (mulE ⟨par.1.1, par.1.2⟩ acc par.2) [c]))
    hpar hlist hinit hstep hgrowth
    fun x state c _ => (length_encFElt_rd ⟨x.1.1, x.1.2⟩ _).trans (Nat.le_add_left _ _)

theorem mulE_rd (F : FieldPres) (a b : FElt) : ∃ z, mulE F a b = rd F z := by
  unfold mulE
  have : ∀ (l : List ℕ) (z : FElt), ∃ z',
      l.foldl (GroupIso.MTC.Alg.mulStep F (rd F b)) (rd F z) = rd F z' := by
    intro l
    induction l with
    | nil => intro z; exact ⟨z, rfl⟩
    | cons c l ih => intro z; exact ih _
  exact this _ _

theorem frobE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => frobE ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encFElt) encFElt := by
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => x)
      (encPair encField encFElt) (encPair encField encFElt) := id'
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => List.range x.1.1)
      (encPair encField encFElt) (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => rd ⟨x.1.1, x.1.2⟩ [1])
      (encPair encField encFElt) encFElt := by
    polytime
  have hstep : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × FElt) × FElt) × ℕ =>
      mulE ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.2 q.1.1.2)
      (encPair (encPair (encPair encField encFElt) encFElt) encUnary) encFElt := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × FElt => (encPair encField encFElt x).length)
      (fun x => (x.1.2.length - 1) * (2 * x.1.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt =>
        (x.1.2.length - 1) * (2 * x.1.1 + 1)) (encPair encField encFElt) encUnary := by
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encFElt) (encP := encPair encField encFElt)
    (step := fun (par : (ℕ × List ℕ) × FElt) acc _ => mulE ⟨par.1.1, par.1.2⟩ acc par.2)
    hpar hlist hinit hstep hgrowth fun x state c _ => by
      obtain ⟨z, hz⟩ := mulE_rd ⟨x.1.1, x.1.2⟩ state x.2
      exact hz ▸ (length_encFElt_rd ⟨x.1.1, x.1.2⟩ _).trans (Nat.le_add_left _ _)

theorem frobE_rd (F : FieldPres) (y : FElt) : ∃ z, frobE F y = rd F z := by
  unfold frobE
  have : ∀ (l : List ℕ) (z : FElt), ∃ z',
      l.foldl (fun acc _ => mulE F acc y) (rd F z) = rd F z' := by
    intro l
    induction l with
    | nil => intro z; exact ⟨z, rfl⟩
    | cons c l ih =>
      intro z
      obtain ⟨w, hw⟩ := mulE_rd F (rd F z) y
      rw [List.foldl_cons, hw]
      exact ih _
  exact this _ _

end Base

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem evalE_polyTime' {p : α → ℕ} {poly : α → List ℕ} {e y : α → FElt}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (he : ComputableInPolyTime e encIn encFElt) (hy : ComputableInPolyTime y encIn encFElt) :
    ComputableInPolyTime (fun x => evalE ⟨p x, poly x⟩ (e x) (y x)) encIn encFElt :=
  evalE_polyTime.comp (g := fun x => ((p x, poly x), e x, y x)) ((hp.prod hpoly).prod (he.prod hy))

@[fun_prop]
theorem frobE_polyTime' {p : α → ℕ} {poly : α → List ℕ} {y : α → FElt}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hy : ComputableInPolyTime y encIn encFElt) :
    ComputableInPolyTime (fun x => frobE ⟨p x, poly x⟩ (y x)) encIn encFElt :=
  frobE_polyTime.comp (g := fun x => ((p x, poly x), y x)) ((hp.prod hpoly).prod hy)

end Compositional

theorem frobIt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FElt => frobIt ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFElt)) encFElt := by
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FElt => x.1)
      (encPair encField (encPair encUnary encFElt)) encField := fst _ _
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FElt => List.range x.2.1)
      (encPair encField (encPair encUnary encFElt)) (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FElt => rd ⟨x.1.1, x.1.2⟩ x.2.2)
      (encPair encField (encPair encUnary encFElt)) encFElt := by
    polytime
  have hstep : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × FElt) × ℕ =>
      frobE ⟨q.1.1.1, q.1.1.2⟩ q.1.2)
      (encPair (encPair encField encFElt) encUnary) encFElt := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × ℕ × FElt =>
      (encPair encField (encPair encUnary encFElt) x).length)
      (fun x => (x.1.2.length - 1) * (2 * x.1.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FElt =>
        (x.1.2.length - 1) * (2 * x.1.1 + 1)) (encPair encField (encPair encUnary encFElt))
        encUnary := by
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encFElt) (encP := encField)
    (step := fun (par : ℕ × List ℕ) acc _ => frobE ⟨par.1, par.2⟩ acc)
    hpar hlist hinit hstep hgrowth fun x state c _ => by
      obtain ⟨z, hz⟩ := frobE_rd ⟨x.1.1, x.1.2⟩ state
      exact hz ▸ (length_encFElt_rd ⟨x.1.1, x.1.2⟩ _).trans (Nat.le_add_left _ _)

section Compositional2

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem frobIt_polyTime' {p : α → ℕ} {poly : α → List ℕ} {k : α → ℕ} {y : α → FElt}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hk : ComputableInPolyTime k encIn encUnary) (hy : ComputableInPolyTime y encIn encFElt) :
    ComputableInPolyTime (fun x => frobIt ⟨p x, poly x⟩ (k x) (y x)) encIn encFElt :=
  frobIt_polyTime.comp (g := fun x => ((p x, poly x), k x, y x)) ((hp.prod hpoly).prod (hk.prod hy))

end Compositional2

/-! ### Linear combinations, regular representations, Kronecker products -/

/-- The step of the inner fold of `combE`. -/
def combStep (x : ℕ × FVec × List FElt × ℕ × ℕ × ℕ) : ℕ :=
  (x.2.2.2.2.1 + GroupIso.GroupIsoSec.ModAlg.velt x.2.1 x.2.2.2.2.2 *
    (x.2.2.1.getD x.2.2.2.2.2 []).getD x.2.2.2.1 0) % max x.1 1

theorem combStep_polyTime : ComputableInPolyTime combStep
    (encPair encUnary (encPair QTMTInst.encFVec (encPair (encList encFElt) (encPair encUnary
      (encPair encUnary encUnary))))) encUnary := by
  unfold combStep
  have h1 : ComputableInPolyTime (fun x : ℕ × FVec × List FElt × ℕ × ℕ × ℕ =>
      GroupIso.GroupIsoSec.ModAlg.velt x.2.1 x.2.2.2.2.2)
      (encPair encUnary (encPair QTMTInst.encFVec (encPair (encList encFElt) (encPair encUnary
        (encPair encUnary encUnary))))) encUnary := by polytime
  have h2a : ComputableInPolyTime (fun x : ℕ × FVec × List FElt × ℕ × ℕ × ℕ =>
      x.2.2.1.getD x.2.2.2.2.2 [])
      (encPair encUnary (encPair QTMTInst.encFVec (encPair (encList encFElt) (encPair encUnary
        (encPair encUnary encUnary))))) encFElt := by clear h1; polytime
  have hg : ComputableInPolyTime (fun y : FElt × ℕ => y.1.getD y.2 0)
      (encPair encFElt encUnary) encUnary := by clear h1 h2a; polytime
  have h2 := hg.comp (g := fun x : ℕ × FVec × List FElt × ℕ × ℕ × ℕ =>
    (x.2.2.1.getD x.2.2.2.2.2 [], x.2.2.2.1)) (h2a.prod (by clear h1 h2a hg; polytime))
  clear hg h2a
  simp only [Function.comp_def] at h2
  have ho : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ => (t.1 + t.2.1 * t.2.2.1) % max t.2.2.2 1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by
    clear h1 h2; polytime
  have hp : ComputableInPolyTime (fun x : ℕ × FVec × List FElt × ℕ × ℕ × ℕ => x.1)
      (encPair encUnary (encPair QTMTInst.encFVec (encPair (encList encFElt) (encPair encUnary
        (encPair encUnary encUnary))))) encUnary := fst _ _
  have ha : ComputableInPolyTime (fun x : ℕ × FVec × List FElt × ℕ × ℕ × ℕ => x.2.2.2.2.1)
      (encPair encUnary (encPair QTMTInst.encFVec (encPair (encList encFElt) (encPair encUnary
        (encPair encUnary encUnary))))) encUnary := by clear h1 h2 ho hp; polytime
  exact ho.comp (g := fun x : ℕ × FVec × List FElt × ℕ × ℕ × ℕ =>
    (x.2.2.2.2.1, GroupIso.GroupIsoSec.ModAlg.velt x.2.1 x.2.2.2.2.2,
      (x.2.2.1.getD x.2.2.2.2.2 []).getD x.2.2.2.1 0, x.1)) (ha.prod (h1.prod (h2.prod hp)))

theorem combE_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × List FElt => combE x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt)))) encFElt := by
  unfold combE
  have hl : ComputableInPolyTime (fun x : ℕ × ℕ × FVec × List FElt => List.range x.2.1)
      (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt))))
      (encList encUnary) := by polytime
  refine mapWithInput (f := fun (x : ℕ × ℕ × FVec × List FElt) (k : ℕ) =>
    (List.range x.2.2.2.length).foldl (fun acc i =>
      (acc + GroupIso.GroupIsoSec.ModAlg.velt x.2.2.1 i * (x.2.2.2.getD i []).getD k 0) % max x.1 1) 0)
    hl ?_
  have hpar : ComputableInPolyTime (fun z : (ℕ × ℕ × FVec × List FElt) × ℕ => z)
      (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt))))
        encUnary)
      (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt))))
        encUnary) := id'
  have hl2 : ComputableInPolyTime (fun z : (ℕ × ℕ × FVec × List FElt) × ℕ =>
      List.range z.1.2.2.2.length)
      (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt))))
        encUnary) (encList encUnary) := by clear hl hpar; polytime
  have hinit : ComputableInPolyTime (fun _ : (ℕ × ℕ × FVec × List FElt) × ℕ => (0 : ℕ))
      (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt))))
        encUnary) encUnary := by clear hl hpar hl2; polytime
  have hstep : ComputableInPolyTime (fun q : (((ℕ × ℕ × FVec × List FElt) × ℕ) × ℕ) × ℕ =>
      (q.1.2 + GroupIso.GroupIsoSec.ModAlg.velt q.1.1.1.2.2.1 q.2 *
        (q.1.1.1.2.2.2.getD q.2 []).getD q.1.1.2 0) % max q.1.1.1.1 1)
      (encPair (encPair (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
        (encList encFElt)))) encUnary) encUnary) encUnary) encUnary := by
    clear hl hpar hl2 hinit
    have hg : ComputableInPolyTime (fun q : (((ℕ × ℕ × FVec × List FElt) × ℕ) × ℕ) × ℕ =>
        (q.1.1.1.1, q.1.1.1.2.2.1, q.1.1.1.2.2.2, q.1.1.2, q.1.2, q.2))
        (encPair (encPair (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
          (encList encFElt)))) encUnary) encUnary) encUnary)
        (encPair encUnary (encPair QTMTInst.encFVec (encPair (encList encFElt) (encPair encUnary
          (encPair encUnary encUnary))))) := by polytime
    exact combStep_polyTime.comp hg
  have hgrowth : PolyBounded (fun z : (ℕ × ℕ × FVec × List FElt) × ℕ =>
      (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt))))
        encUnary z).length) (fun z => z.1.1 + 1) := by
    have h1 : ComputableInPolyTime (fun z : (ℕ × ℕ × FVec × List FElt) × ℕ => z.1.1 + 1)
        (encPair (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec (encList encFElt))))
          encUnary) encUnary := by
      clear hl hpar hl2 hinit hstep; polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary)
    (step := fun (z : (ℕ × ℕ × FVec × List FElt) × ℕ) (acc i : ℕ) =>
      (acc + GroupIso.GroupIsoSec.ModAlg.velt z.1.2.2.1 i * (z.1.2.2.2.getD i []).getD z.2 0) %
        max z.1.1 1)
    hpar hl2 hinit hstep hgrowth fun z state c _ => by
      simp only [encUnary_apply, List.length_replicate]
      have := Nat.mod_lt (state + GroupIso.GroupIsoSec.ModAlg.velt z.1.2.2.1 c *
        (z.1.2.2.2.getD c []).getD z.2 0) (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right z.1.1 1))
      omega

attribute [local fun_prop] FqLA.red_polyTime in
theorem regL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => regL ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encFElt) QTMTInst.encFMat := by
  unfold regL FieldPres.deg
  have hl : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => List.range (x.1.2.length - 1))
      (encPair encField encFElt) (encList encUnary) := by polytime
  refine mapWithInput (f := fun (x : (ℕ × List ℕ) × FElt) (k : ℕ) =>
    (List.range (x.1.2.length - 1)).map fun j =>
      [(red ⟨x.1.1, x.1.2⟩ (List.replicate j 0 ++ x.2)).getD k 0]) hl ?_
  have hl2 : ComputableInPolyTime (fun z : ((ℕ × List ℕ) × FElt) × ℕ =>
      List.range (z.1.1.2.length - 1)) (encPair (encPair encField encFElt) encUnary)
      (encList encUnary) := by polytime
  refine mapWithInput (f := fun (z : ((ℕ × List ℕ) × FElt) × ℕ) (j : ℕ) =>
      [(red ⟨z.1.1.1, z.1.1.2⟩ (List.replicate j 0 ++ z.1.2)).getD z.2 0]) hl2 ?_
  polytime

theorem kronL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FMat => kronL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      QTMTInst.encFMat)))) QTMTInst.encFMat := by
  unfold kronL
  polytime

section Compositional3

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem combE_polyTime' {p N : α → ℕ} {cs : α → FVec} {es : α → List FElt}
    (hp : ComputableInPolyTime p encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn QTMTInst.encFVec)
    (hes : ComputableInPolyTime es encIn (encList encFElt)) :
    ComputableInPolyTime (fun x => combE (p x) (N x) (cs x) (es x)) encIn encFElt :=
  combE_polyTime.comp (g := fun x => (p x, N x, cs x, es x)) (hp.prod (hN.prod (hcs.prod hes)))

@[fun_prop]
theorem regL_polyTime' {p : α → ℕ} {poly : α → List ℕ} {e : α → FElt}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (he : ComputableInPolyTime e encIn encFElt) :
    ComputableInPolyTime (fun x => regL ⟨p x, poly x⟩ (e x)) encIn QTMTInst.encFMat :=
  regL_polyTime.comp (g := fun x => ((p x, poly x), e x)) ((hp.prod hpoly).prod he)

@[fun_prop]
theorem kronL_polyTime' {p n1 n2 : α → ℕ} {A B : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary) (h1 : ComputableInPolyTime n1 encIn encUnary)
    (h2 : ComputableInPolyTime n2 encIn encUnary) (hA : ComputableInPolyTime A encIn QTMTInst.encFMat)
    (hB : ComputableInPolyTime B encIn QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => kronL (p x) (n1 x) (n2 x) (A x) (B x)) encIn QTMTInst.encFMat :=
  kronL_polyTime.comp (g := fun x => (p x, n1 x, n2 x, A x, B x))
    (hp.prod (h1.prod (h2.prod (hA.prod hB))))

end Compositional3

theorem tensBasis_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ => tensBasis ⟨x.1, x.2.1⟩ ⟨x.1, x.2.2⟩)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
    (encList QTMTInst.encFMat) := by
  unfold tensBasis
  have hl : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ =>
      List.range (FieldPres.deg ⟨x.1, x.2.1⟩ * FieldPres.deg ⟨x.1, x.2.2⟩))
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
    unfold FieldPres.deg; polytime
  refine mapWithInput (f := fun (x : ℕ × List ℕ × List ℕ) (i : ℕ) =>
    kronL x.1 (FieldPres.deg ⟨x.1, x.2.1⟩) (FieldPres.deg ⟨x.1, x.2.2⟩)
      (regL ⟨x.1, x.2.1⟩ (powL (i / FieldPres.deg ⟨x.1, x.2.2⟩)))
      (regL ⟨x.1, x.2.2⟩ (powL (i % FieldPres.deg ⟨x.1, x.2.2⟩)))) hl ?_
  unfold FieldPres.deg powL
  polytime

end GroupIso.W18FMaps
