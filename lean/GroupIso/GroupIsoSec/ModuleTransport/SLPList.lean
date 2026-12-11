import GroupIso.GroupIsoSec.ModuleTransport.ListMat
import GroupIso.GroupIsoSec.CohomTransport.Union
import GroupIso.Repr.SLP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum

/-!
# Straight-line programs evaluated on listed group elements

`prelim:permutation-model`: "the same instructions evaluate any additional action". Not a numbered
environment: a straight-line program is run on listed elements of a group given by list-level
operations (`LOps`: identity, normal form, product, inverse, all with a parameter such as the
degree or the prime and the dimension).

* `LOps.evalL`: the outputs; `LOps.evalL_spec`: if the listed generators represent group elements
  and the operations are compatible with the representation, the outputs represent the outputs of
  the program in the group.
* `LOps.evalL_polyTime`: polynomial time, when the operations are and the normal forms have
  polynomially bounded size.
* Instances: permutations as image lists (`permOps`) and `a × a` matrices over `F_p` (`matOps`).
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM ComputableInPolyTime

/-- List-level operations of a group, with a parameter. -/
structure LOps (π α : Type) where
  one : π → α
  norm : π → α → α
  mul : π → α → α → α
  inv : π → α → α

namespace LOps

variable {π α : Type} [Inhabited α] (o : LOps π α)

/-- The entry `j` of a list, or the identity when out of range. -/
def getV (par : π) (l : List α) (j : ℕ) : α :=
  if decide (j < l.length) then l.getD j default else o.one par

theorem getV_eq (par : π) (l : List α) (j : ℕ) : o.getV par l j = l.getD j (o.one par) := by
  unfold getV
  by_cases h : j < l.length
  · simp [h]
  · simp [h]

/-- The value of a `mul` or `inv` instruction (`inl (j, k)` or `inr j`). -/
def inner (par : π) (vals : List α) (u : (ℕ × ℕ) ⊕ ℕ) : α :=
  u.getLeft?.elim (u.getRight?.elim (o.one par) fun j => o.inv par (o.getV par vals j))
    fun jk => o.mul par (o.getV par vals jk.1) (o.getV par vals jk.2)

/-- The value of a `gen`, `mul` or `inv` instruction. -/
def mid (par : π) (gens vals : List α) (t : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) : α :=
  t.getLeft?.elim (t.getRight?.elim (o.one par) (o.inner par vals)) fun i => o.getV par gens i

/-- The normal form of the value of one instruction, in the sum form of `SLPInstr.equivSum`. -/
def stepS (par : π) (gens vals : List α) (s : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) : α :=
  o.norm par (s.elim (o.one par) (o.mid par gens vals))

/-- One step of the run: append the value of the instruction. -/
def runStep (q : π × List α) (vals : List α) (ins : SLPInstr) : List α :=
  vals ++ [o.stepS q.1 q.2 vals (SLPInstr.equivSum ins)]

/-- Run the instructions. -/
def runL (par : π) (gens : List α) (instrs : List SLPInstr) : List α :=
  instrs.foldl (o.runStep (par, gens)) []

/-- The outputs of a straight-line program. -/
def evalL (par : π) (gens : List α) (P : SLP) : List α :=
  P.outs.map fun k => o.getV par (o.runL par gens P.instrs) k

/-! ### Correctness -/

section Spec

variable {G : Type*} [Group G] {par : π} {R : α → G → Prop}

omit [Inhabited α] in
theorem forall₂_getD {β : Type*} {S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ S l₁ l₂) {d₁ : α} {d₂ : β} (hd : S d₁ d₂) (i : ℕ) :
    S (l₁.getD i d₁) (l₂.getD i d₂) := by
  induction h generalizing i with
  | nil => simpa using hd
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

variable (hone : R (o.one par) 1) (hnorm : ∀ x g, R x g → R (o.norm par x) g)
  (hmul : ∀ x y g h, R x g → R y h → R (o.mul par x y) (g * h))
  (hinv : ∀ x g, R x g → R (o.inv par x) g⁻¹)
include hone hnorm hmul hinv

theorem stepS_spec {gens vals : List α} {gs vs : List G} (hg : List.Forall₂ R gens gs)
    (hv : List.Forall₂ R vals vs) (ins : SLPInstr) :
    R (o.stepS par gens vals (SLPInstr.equivSum ins)) (ins.step gs vs) := by
  apply hnorm
  cases ins with
  | gen i =>
    show R (o.getV par gens i) (gs.getD i 1)
    rw [getV_eq]
    exact forall₂_getD hg hone i
  | one => exact hone
  | mul j k =>
    show R (o.mul par (o.getV par vals j) (o.getV par vals k)) (vs.getD j 1 * vs.getD k 1)
    rw [getV_eq, getV_eq]
    exact hmul _ _ _ _ (forall₂_getD hv hone j) (forall₂_getD hv hone k)
  | inv j =>
    show R (o.inv par (o.getV par vals j)) (vs.getD j 1)⁻¹
    rw [getV_eq]
    exact hinv _ _ (forall₂_getD hv hone j)

theorem foldl_spec {gens : List α} {gs : List G} (hg : List.Forall₂ R gens gs)
    (instrs : List SLPInstr) : ∀ {vals : List α} {vs : List G}, List.Forall₂ R vals vs →
      List.Forall₂ R (instrs.foldl (o.runStep (par, gens)) vals) (SLP.run gs vs instrs) := by
  induction instrs with
  | nil => intro vals vs hv; exact hv
  | cons ins rest ih =>
    intro vals vs hv
    simp only [List.foldl_cons, SLP.run]
    exact ih (List.rel_append hv (List.Forall₂.cons
      (o.stepS_spec hone hnorm hmul hinv hg hv ins) List.Forall₂.nil))

/-- **Evaluation on listed elements.** The outputs represent the outputs of the program. -/
theorem evalL_spec {gens : List α} {gs : List G} (hg : List.Forall₂ R gens gs) (P : SLP) :
    List.Forall₂ R (o.evalL par gens P) (P.eval gs) := by
  have hrun := o.foldl_spec hone hnorm hmul hinv hg P.instrs List.Forall₂.nil
  rw [evalL, SLP.eval, SLP.values, runL]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun k _ => ?_
  rw [getV_eq]
  exact forall₂_getD hrun hone k

end Spec

end LOps

/-! ### Polynomial time -/

theorem slp_instrs_polyTime : ComputableInPolyTime (fun P : SLP => P.instrs) SLP.enc
    (encList SLPInstr.enc) :=
  (fst _ _).comp (g := fun P : SLP => SLP.equivPair P) (of_eq fun _ => rfl)

theorem slp_outs_polyTime : ComputableInPolyTime (fun P : SLP => P.outs) SLP.enc
    (encList encUnary) :=
  (snd _ _).comp (g := fun P : SLP => SLP.equivPair P) (of_eq fun _ => rfl)

/-- The sum encoding of instructions. -/
abbrev encInsS : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) ↪ List Bool :=
  encOption (encSum encUnary (encSum (encPair encUnary encUnary) encUnary))

theorem equivSum_polyTime : ComputableInPolyTime (fun ins : SLPInstr => SLPInstr.equivSum ins)
    SLPInstr.enc encInsS :=
  of_eq fun _ => rfl

section Compositional

variable {α β γ : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}

theorem getLeft?_polyTime'' {s : α → β ⊕ γ}
    (hs : ComputableInPolyTime s encIn (encSum encB encC)) :
    ComputableInPolyTime (fun x => (s x).getLeft?) encIn (encOption encB) :=
  (ComputableInO.getLeft?_deg encB encC).computableInPolyTime.comp hs

theorem getRight?_polyTime'' {s : α → β ⊕ γ}
    (hs : ComputableInPolyTime s encIn (encSum encB encC)) :
    ComputableInPolyTime (fun x => (s x).getRight?) encIn (encOption encC) :=
  (ComputableInO.getRight?_deg encB encC).computableInPolyTime.comp hs

end Compositional

namespace LOps

variable {π α : Type} [Inhabited α] (o : LOps π α) {encP : π ↪ List Bool} {encA : α ↪ List Bool}
  (hone : ComputableInPolyTime o.one encP encA)
  (hnorm : ComputableInPolyTime (fun q : π × α => o.norm q.1 q.2) (encPair encP encA) encA)
  (hmul : ComputableInPolyTime (fun q : π × α × α => o.mul q.1 q.2.1 q.2.2)
    (encPair encP (encPair encA encA)) encA)
  (hinv : ComputableInPolyTime (fun q : π × α => o.inv q.1 q.2) (encPair encP encA) encA)

include hone in
theorem getV_polyTime : ComputableInPolyTime (fun x : (π × List α) × ℕ => o.getV x.1.1 x.1.2 x.2)
    (encPair (encPair encP (encList encA)) encUnary) encA := by
  unfold getV
  exact ComputableInPolyTime.ite (encC := encBool) (by polytime)
    (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) default)
    (hone.comp (g := fun x : (π × List α) × ℕ => x.1.1) (by polytime))

include hone in
theorem getV_polyTime' {δ : Type} {enc : δ ↪ List Bool} {par : δ → π} {l : δ → List α}
    {j : δ → ℕ} (hpar : ComputableInPolyTime par enc encP)
    (hl : ComputableInPolyTime l enc (encList encA)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => o.getV (par x) (l x) (j x)) enc encA :=
  (o.getV_polyTime hone).comp (g := fun x => ((par x, l x), j x)) ((hpar.prod hl).prod hj)

include hone hmul hinv in
theorem inner_polyTime : ComputableInPolyTime
    (fun x : (π × List α) × ((ℕ × ℕ) ⊕ ℕ) => o.inner x.1.1 x.1.2 x.2)
    (encPair (encPair encP (encList encA)) (encSum (encPair encUnary encUnary) encUnary)) encA := by
  unfold inner
  let E := encPair (encPair encP (encList encA)) (encSum (encPair encUnary encUnary) encUnary)
  have hpar : ComputableInPolyTime (fun x : (π × List α) × ((ℕ × ℕ) ⊕ ℕ) => x.1.1) E encP := by
    polytime
  have hvals : ComputableInPolyTime (fun x : (π × List α) × ((ℕ × ℕ) ⊕ ℕ) => x.1.2) E
      (encList encA) := by
    polytime
  have hInv : ComputableInPolyTime (fun p : ((π × List α) × ((ℕ × ℕ) ⊕ ℕ)) × ℕ =>
      o.inv p.1.1.1 (o.getV p.1.1.1 p.1.1.2 p.2)) (encPair E encUnary) encA :=
    hinv.comp (g := fun p : ((π × List α) × ((ℕ × ℕ) ⊕ ℕ)) × ℕ =>
      (p.1.1.1, o.getV p.1.1.1 p.1.1.2 p.2))
      ((hpar.comp (fst _ _)).prod (o.getV_polyTime' hone (hpar.comp (fst _ _))
        (hvals.comp (fst _ _)) (snd _ _)))
  have hMul : ComputableInPolyTime (fun p : ((π × List α) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
      o.mul p.1.1.1 (o.getV p.1.1.1 p.1.1.2 p.2.1) (o.getV p.1.1.1 p.1.1.2 p.2.2))
      (encPair E (encPair encUnary encUnary)) encA :=
    hmul.comp (g := fun p : ((π × List α) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
      (p.1.1.1, o.getV p.1.1.1 p.1.1.2 p.2.1, o.getV p.1.1.1 p.1.1.2 p.2.2))
      ((hpar.comp (fst _ _)).prod ((o.getV_polyTime' hone (hpar.comp (fst _ _))
        (hvals.comp (fst _ _)) (snd _ _).fst').prod (o.getV_polyTime' hone (hpar.comp (fst _ _))
        (hvals.comp (fst _ _)) (snd _ _).snd')))
  exact optionElimWithInput (getLeft?_polyTime'' (snd _ _))
    (optionElimWithInput (getRight?_polyTime'' (snd _ _)) (hone.comp hpar) hInv) hMul

include hone hmul hinv in
theorem mid_polyTime : ComputableInPolyTime
    (fun x : ((π × List α) × List α) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) => o.mid x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encPair (encPair encP (encList encA)) (encList encA))
      (encSum encUnary (encSum (encPair encUnary encUnary) encUnary))) encA := by
  unfold mid
  let E := encPair (encPair (encPair encP (encList encA)) (encList encA))
    (encSum encUnary (encSum (encPair encUnary encUnary) encUnary))
  have hpar : ComputableInPolyTime (fun x : ((π × List α) × List α) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) =>
      x.1.1.1) E encP := by
    polytime
  have hIn : ComputableInPolyTime (fun p : (((π × List α) × List α) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) ×
      ((ℕ × ℕ) ⊕ ℕ) => o.inner p.1.1.1.1 p.1.1.2 p.2)
      (encPair E (encSum (encPair encUnary encUnary) encUnary)) encA :=
    (o.inner_polyTime hone hmul hinv).comp (g := fun p : (((π × List α) × List α) ×
      (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) × ((ℕ × ℕ) ⊕ ℕ) => ((p.1.1.1.1, p.1.1.2), p.2)) (by polytime)
  have hGen : ComputableInPolyTime (fun p : (((π × List α) × List α) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) × ℕ =>
      o.getV p.1.1.1.1 p.1.1.1.2 p.2) (encPair E encUnary) encA :=
    o.getV_polyTime' hone (hpar.comp (fst _ _)) (by polytime) (snd _ _)
  exact optionElimWithInput (getLeft?_polyTime'' (snd _ _))
    (optionElimWithInput (getRight?_polyTime'' (snd _ _)) (hone.comp hpar) hIn) hGen

/-- The parameters of a step: `((par, gens), vals)`. -/
abbrev encStep (encP : π ↪ List Bool) (encA : α ↪ List Bool) :
    ((π × List α) × List α) ↪ List Bool :=
  encPair (encPair encP (encList encA)) (encList encA)

include hone hnorm hmul hinv in
theorem stepS_polyTime : ComputableInPolyTime
    (fun x : ((π × List α) × List α) × SLPInstr =>
      o.stepS x.1.1.1 x.1.1.2 x.1.2 (SLPInstr.equivSum x.2))
    (encPair (encStep encP encA) SLPInstr.enc) encA := by
  unfold stepS
  let E := encPair (encStep encP encA) SLPInstr.enc
  have hpar : ComputableInPolyTime (fun x : ((π × List α) × List α) × SLPInstr => x.1.1.1) E
      encP := by
    polytime
  have hs : ComputableInPolyTime (fun x : ((π × List α) × List α) × SLPInstr =>
      SLPInstr.equivSum x.2) E encInsS := equivSum_polyTime.comp (snd _ _)
  have hMid : ComputableInPolyTime (fun p : (((π × List α) × List α) × SLPInstr) ×
      (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) => o.mid p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2)
      (encPair E (encSum encUnary (encSum (encPair encUnary encUnary) encUnary))) encA :=
    (o.mid_polyTime hone hmul hinv).comp (g := fun p : (((π × List α) × List α) × SLPInstr) ×
      (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) => (p.1.1, p.2)) (by polytime)
  have hel := optionElimWithInput (body := fun (x : ((π × List α) × List α) × SLPInstr) t =>
    o.mid x.1.1.1 x.1.1.2 x.1.2 t) hs (hone.comp hpar) hMid
  exact hnorm.comp (g := fun x : ((π × List α) × List α) × SLPInstr =>
    (x.1.1.1, (SLPInstr.equivSum x.2).elim (o.one x.1.1.1) (o.mid x.1.1.1 x.1.1.2 x.1.2)))
    (hpar.prod hel)

include hone hnorm hmul hinv in
theorem runStep_polyTime : ComputableInPolyTime
    (fun q : ((π × List α) × List α) × SLPInstr => o.runStep q.1.1 q.1.2 q.2)
    (encPair (encStep encP encA) SLPInstr.enc) (encList encA) :=
  listAppend' (fst _ _).snd' (cons' (o.stepS_polyTime hone hnorm hmul hinv) (const []))

theorem length_runStep {bound : π → ℕ} (hb : ∀ par x, (encA (o.norm par x)).length ≤ bound par)
    (q : π × List α) (vals : List α) (ins : SLPInstr) :
    (encList encA (o.runStep q vals ins)).length ≤ (encList encA vals).length + (2 * bound q.1 + 1) := by
  rw [runStep, length_encList, List.map_append, List.sum_append, ← length_encList]
  have := hb q.1 ((SLPInstr.equivSum ins).elim (o.one q.1) (o.mid q.1 q.2 vals))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepS]
  omega

include hone hnorm hmul hinv in
/-- **Evaluation in polynomial time**, when the normal forms have polynomially bounded size. -/
theorem evalL_polyTime {bound : π → ℕ} (hb : ∀ par x, (encA (o.norm par x)).length ≤ bound par)
    (hbp : PolyBounded (fun par => (encP par).length) bound) :
    ComputableInPolyTime (fun x : (π × List α) × SLP => o.evalL x.1.1 x.1.2 x.2)
      (encPair (encPair encP (encList encA)) SLP.enc) (encList encA) := by
  let E := encPair (encPair encP (encList encA)) SLP.enc
  have hgrowth : PolyBounded (fun x : (π × List α) × SLP => (E x).length)
      (fun x => 2 * bound x.1.1 + 1) := by
    have h1 : PolyBounded (fun x : (π × List α) × SLP => (E x).length) (fun x => bound x.1.1) :=
      hbp.comp (PolyBounded.mono PolyBounded.self fun x => by
        simp only [E, length_encPair]; omega)
    exact ((PolyBounded.const 2).mul h1).add (PolyBounded.const 1)
  have hrun : ComputableInPolyTime (fun x : (π × List α) × SLP => o.runL x.1.1 x.1.2 x.2.instrs)
      E (encList encA) := by
    unfold runL
    exact foldlWith_of_bounded_growth (encA := SLPInstr.enc) (encL := encList SLPInstr.enc)
      (encB := encList encA) (encP := encPair encP (encList encA))
      (par := fun x : (π × List α) × SLP => x.1) (list := fun x => x.2.instrs)
      (init := fun _ => ([] : List α)) (step := o.runStep)
      (fst _ _) (slp_instrs_polyTime.comp (snd _ _)) (const [])
      (o.runStep_polyTime hone hnorm hmul hinv) hgrowth
      fun x vals ins _ => o.length_runStep hb x.1 vals ins
  unfold evalL
  exact mapWithInput (slp_outs_polyTime.comp (snd _ _))
    (o.getV_polyTime' hone ((fst _ _).fst'.comp (fst _ _)) (hrun.comp (fst _ _)) (snd _ _))

end LOps

end GroupIso.GroupIsoSec.ModAlg
