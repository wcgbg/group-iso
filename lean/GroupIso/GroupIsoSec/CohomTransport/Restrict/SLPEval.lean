import GroupIso.Repr.SLP
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum

/-!
# Straight-line programs evaluated on listed data

`prelim:permutation-model`: the permutation-group algorithms return straight-line programs in the
generators, and "the same instructions evaluate any additional action". This file evaluates a
straight-line program (`Repr/SLP.lean`) on listed data of any type `β`, given an identity `one`,
a product `mul` and an inverse `inv` that depend on a parameter `par : π`.

* `slpEval one mul inv par gens P`: the outputs of `P`, run on the listed generators `gens`.
* `slpEval_spec`: if a relation `R : β → G → Prop` is compatible with `one`, `mul` and `inv`,
  and the listed generators are `R`-related to elements `gs` of a group `G`, then the outputs are
  `R`-related to the outputs of `P` in `G`.
* `slpEval_polyTime`: evaluation is polynomial-time when `one`, `mul` and `inv` are and their
  results have size bounded polynomially in the parameter. The state of the run then grows by a
  bounded amount per instruction.

Out-of-range references evaluate to `one par`, as `SLP.eval` evaluates them to `1`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime

variable {π β : Type} (one : π → β) (mul : π → β → β → β) (inv : π → β → β)

/-! ### Definitions -/

/-- The value of one instruction, given the generators and the values computed so far. -/
def slpVal (par : π) (gens vals : List β) : SLPInstr → β
  | .gen i => gens.getD i (one par)
  | .one => one par
  | .mul j k => mul par (vals.getD j (one par)) (vals.getD k (one par))
  | .inv j => inv par (vals.getD j (one par))

/-- Run the instructions, appending each value. -/
def slpRun (par : π) (gens : List β) (instrs : List SLPInstr) : List β :=
  instrs.foldl (fun vals ins => vals ++ [slpVal one mul inv par gens vals ins]) []

/-- The outputs of a straight-line program, run on listed data. -/
def slpEval (par : π) (gens : List β) (P : SLP) : List β :=
  P.outs.map fun o => (slpRun one mul inv par gens P.instrs).getD o (one par)

/-! ### Correctness -/

section Spec

variable {G : Type*} [Group G] (R : β → G → Prop) {par : π}

theorem forall₂_getD' {α β' : Type*} {S : α → β' → Prop} {l₁ : List α} {l₂ : List β'}
    (h : List.Forall₂ S l₁ l₂) {d₁ : α} {d₂ : β'} (hd : S d₁ d₂) (i : ℕ) :
    S (l₁.getD i d₁) (l₂.getD i d₂) := by
  induction h generalizing i with
  | nil => simpa using hd
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

variable {one mul inv R}

theorem slpVal_spec (hone : R (one par) 1) (hmul : ∀ a b g h, R a g → R b h → R (mul par a b) (g * h))
    (hinv : ∀ a g, R a g → R (inv par a) g⁻¹) {gens vals : List β} {gs vs : List G}
    (hg : List.Forall₂ R gens gs) (hv : List.Forall₂ R vals vs) (ins : SLPInstr) :
    R (slpVal one mul inv par gens vals ins) (ins.step gs vs) := by
  cases ins with
  | gen i => exact forall₂_getD' hg hone i
  | one => exact hone
  | mul j k => exact hmul _ _ _ _ (forall₂_getD' hv hone j) (forall₂_getD' hv hone k)
  | inv j => exact hinv _ _ (forall₂_getD' hv hone j)

theorem slpRun_aux (hone : R (one par) 1)
    (hmul : ∀ a b g h, R a g → R b h → R (mul par a b) (g * h))
    (hinv : ∀ a g, R a g → R (inv par a) g⁻¹) {gens : List β} {gs : List G}
    (hg : List.Forall₂ R gens gs) (instrs : List SLPInstr) :
    ∀ {vals : List β} {vs : List G}, List.Forall₂ R vals vs →
      List.Forall₂ R (instrs.foldl (fun vals ins => vals ++ [slpVal one mul inv par gens vals ins])
        vals) (SLP.run gs vs instrs) := by
  induction instrs with
  | nil => intro vals vs hv; exact hv
  | cons ins rest ih =>
    intro vals vs hv
    simp only [List.foldl_cons, SLP.run]
    exact ih (List.rel_append hv (List.Forall₂.cons (slpVal_spec hone hmul hinv hg hv ins)
      List.Forall₂.nil))

/-- **Evaluation on listed data.** The outputs are related to the outputs of the program in
`G`. -/
theorem slpEval_spec (hone : R (one par) 1)
    (hmul : ∀ a b g h, R a g → R b h → R (mul par a b) (g * h))
    (hinv : ∀ a g, R a g → R (inv par a) g⁻¹) {gens : List β} {gs : List G}
    (hg : List.Forall₂ R gens gs) (P : SLP) :
    List.Forall₂ R (slpEval one mul inv par gens P) (P.eval gs) := by
  have hrun := slpRun_aux hone hmul hinv hg P.instrs List.Forall₂.nil
  rw [slpEval, SLP.eval, SLP.values]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun o _ => forall₂_getD' hrun hone o

end Spec

/-! ### Polynomial time -/

/-- `getD` with a fallback that depends on the input. -/
def getOr [Inhabited β] (l : List β) (i : ℕ) (fb : β) : β := if i < l.length then l.getD i default else fb

theorem getOr_eq [Inhabited β] (l : List β) (i : ℕ) (fb : β) : getOr l i fb = l.getD i fb := by
  unfold getOr
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

/-- The value of a `mul` or `inv` instruction (`inl (j, k)` or `inr j`). -/
def stepInnerS [Inhabited β] (par : π) (vals : List β) (u : (ℕ × ℕ) ⊕ ℕ) : β :=
  u.getLeft?.elim (u.getRight?.elim (one par) fun j => inv par (getOr vals j (one par)))
    fun jk => mul par (getOr vals jk.1 (one par)) (getOr vals jk.2 (one par))

/-- The value of a `gen`, `mul` or `inv` instruction. -/
def stepMidS [Inhabited β] (par : π) (gens vals : List β) (t : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) : β :=
  t.getLeft?.elim (t.getRight?.elim (one par) (stepInnerS one mul inv par vals))
    fun i => getOr gens i (one par)

/-- The value of one instruction, in the sum form of `SLPInstr.equivSum`. -/
def stepS [Inhabited β] (par : π) (gens vals : List β) (s : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) : β :=
  s.elim (one par) (stepMidS one mul inv par gens vals)

theorem stepS_eq [Inhabited β] (par : π) (gens vals : List β) (ins : SLPInstr) :
    stepS one mul inv par gens vals (SLPInstr.equivSum ins) = slpVal one mul inv par gens vals ins := by
  cases ins <;> simp [stepS, stepMidS, stepInnerS, slpVal, SLPInstr.equivSum, getOr_eq]

section PolyTime

variable {encP : π ↪ List Bool} {encB : β ↪ List Bool}

/-- The sum encoding of instructions. -/
abbrev encInsS : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) ↪ List Bool :=
  encOption (encSum encUnary (encSum (encPair encUnary encUnary) encUnary))

theorem equivSum_polyTime : ComputableInPolyTime (fun ins : SLPInstr => SLPInstr.equivSum ins)
    SLPInstr.enc encInsS :=
  of_eq fun _ => rfl

theorem slp_instrs_polyTime : ComputableInPolyTime (fun P : SLP => P.instrs) SLP.enc
    (encList SLPInstr.enc) :=
  (fst _ _).comp (g := fun P : SLP => SLP.equivPair P) (of_eq fun _ => rfl)

theorem slp_outs_polyTime : ComputableInPolyTime (fun P : SLP => P.outs) SLP.enc
    (encList encUnary) :=
  (snd _ _).comp (g := fun P : SLP => SLP.equivPair P) (of_eq fun _ => rfl)

section Compositional

variable {α β' γ' : Type} {encIn : α ↪ List Bool} {encB' : β' ↪ List Bool}
  {encC : γ' ↪ List Bool}

theorem getLeft?_polyTime'' {s : α → β' ⊕ γ'}
    (hs : ComputableInPolyTime s encIn (encSum encB' encC)) :
    ComputableInPolyTime (fun x => (s x).getLeft?) encIn (encOption encB') :=
  (ComputableInO.getLeft?_deg encB' encC).computableInPolyTime.comp hs

theorem getRight?_polyTime'' {s : α → β' ⊕ γ'}
    (hs : ComputableInPolyTime s encIn (encSum encB' encC)) :
    ComputableInPolyTime (fun x => (s x).getRight?) encIn (encOption encC) :=
  (ComputableInO.getRight?_deg encB' encC).computableInPolyTime.comp hs

end Compositional

/-- One step of the run, with its parameters `(par, gens)` as one argument. -/
def runStepS [Inhabited β] (par : π × List β) (vals : List β) (ins : SLPInstr) : List β :=
  vals ++ [stepS one mul inv par.1 par.2 vals (SLPInstr.equivSum ins)]

variable [Inhabited β] {one mul inv}

theorem getOr_polyTime {α : Type} {encIn : α ↪ List Bool} {l : α → List β} {i : α → ℕ}
    {fb : α → β} (hl : ComputableInPolyTime l encIn (encList encB))
    (hi : ComputableInPolyTime i encIn encUnary) (hfb : ComputableInPolyTime fb encIn encB) :
    ComputableInPolyTime (fun x => getOr (l x) (i x) (fb x)) encIn encB := by
  unfold getOr
  have hg : ComputableInPolyTime (fun x => (l x).getD (i x) default) encIn encB :=
    listGetDWithInput hl hi default
  polytime

/-- The variables of a step: `((par, gens), vals)`. -/
abbrev encStepPar (encP : π ↪ List Bool) (encB : β ↪ List Bool) :
    (π × List β) × List β ↪ List Bool :=
  encPair (encPair encP (encList encB)) (encList encB)

variable (hone : ComputableInPolyTime one encP encB)
  (hmul : ComputableInPolyTime (fun x : π × β × β => mul x.1 x.2.1 x.2.2)
    (encPair encP (encPair encB encB)) encB)
  (hinv : ComputableInPolyTime (fun x : π × β => inv x.1 x.2) (encPair encP encB) encB)
include hone hmul hinv

theorem stepInnerS_polyTime : ComputableInPolyTime
    (fun x : ((π × List β) × List β) × ((ℕ × ℕ) ⊕ ℕ) =>
      stepInnerS one mul inv x.1.1.1 x.1.2 x.2)
    (encPair (encStepPar encP encB) (encSum (encPair encUnary encUnary) encUnary)) encB := by
  unfold stepInnerS
  have hpar : ComputableInPolyTime (fun x : ((π × List β) × List β) × ((ℕ × ℕ) ⊕ ℕ) => x.1.1.1)
      (encPair (encStepPar encP encB) (encSum (encPair encUnary encUnary) encUnary)) encP :=
    (fst _ _).fst'.fst'
  have hvals : ComputableInPolyTime (fun x : ((π × List β) × List β) × ((ℕ × ℕ) ⊕ ℕ) => x.1.2)
      (encPair (encStepPar encP encB) (encSum (encPair encUnary encUnary) encUnary))
      (encList encB) := (fst _ _).snd'
  refine optionElimWithInput (getLeft?_polyTime'' (snd _ _))
    (optionElimWithInput (getRight?_polyTime'' (snd _ _)) (hone.comp hpar) ?_) ?_
  · have hv := hvals.comp (fst _ encUnary)
    have hp := hpar.comp (fst _ encUnary)
    exact hinv.comp (g := fun q : (((π × List β) × List β) × ((ℕ × ℕ) ⊕ ℕ)) × ℕ =>
        (q.1.1.1.1, getOr q.1.1.2 q.2 (one q.1.1.1.1)))
      (hp.prod (getOr_polyTime hv (snd _ _) (hone.comp hp)))
  · have hv := hvals.comp (fst _ (encPair encUnary encUnary))
    have hp := hpar.comp (fst _ (encPair encUnary encUnary))
    exact hmul.comp (g := fun q : (((π × List β) × List β) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
        (q.1.1.1.1, getOr q.1.1.2 q.2.1 (one q.1.1.1.1), getOr q.1.1.2 q.2.2 (one q.1.1.1.1)))
      (hp.prod ((getOr_polyTime hv (snd _ _).fst' (hone.comp hp)).prod
        (getOr_polyTime hv (snd _ _).snd' (hone.comp hp))))

theorem stepMidS_polyTime : ComputableInPolyTime
    (fun x : ((π × List β) × List β) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) =>
      stepMidS one mul inv x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encStepPar encP encB) (encSum encUnary (encSum (encPair encUnary encUnary)
      encUnary))) encB := by
  have hin := stepInnerS_polyTime hone hmul hinv
  unfold stepMidS
  have hpar : ComputableInPolyTime
      (fun x : ((π × List β) × List β) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) => x.1.1.1)
      (encPair (encStepPar encP encB) (encSum encUnary (encSum (encPair encUnary encUnary)
        encUnary))) encP := (fst _ _).fst'.fst'
  refine optionElimWithInput (getLeft?_polyTime'' (snd _ _))
    (optionElimWithInput (getRight?_polyTime'' (snd _ _)) (hone.comp hpar)
      (hin.comp (g := fun q : ((((π × List β) × List β) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) =>
        (q.1.1, q.2)) ((fst _ (encSum (encPair encUnary encUnary) encUnary)).fst'.prod
          (snd _ _)))) ?_
  exact getOr_polyTime (fst _ encUnary).fst'.fst'.snd' (snd _ _)
    (hone.comp (hpar.comp (fst _ encUnary)))

theorem stepS_polyTime : ComputableInPolyTime
    (fun x : ((π × List β) × List β) × Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) =>
      stepS one mul inv x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encStepPar encP encB) encInsS) encB := by
  have hmid := stepMidS_polyTime hone hmul hinv
  unfold stepS
  exact optionElimWithInput (snd _ _) (hone.comp (fst _ _).fst'.fst')
    (hmid.comp (g := fun q : (((π × List β) × List β) × Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) ×
        (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) => (q.1.1, q.2))
      ((fst _ (encSum encUnary (encSum (encPair encUnary encUnary) encUnary))).fst'.prod
        (snd _ _)))

theorem runStepS_polyTime : ComputableInPolyTime
    (fun q : ((π × List β) × List β) × SLPInstr => runStepS one mul inv q.1.1 q.1.2 q.2)
    (encPair (encStepPar encP encB) SLPInstr.enc) (encList encB) := by
  have hs := (stepS_polyTime hone hmul hinv).comp (g := fun q : ((π × List β) × List β) ×
      SLPInstr => (q.1, SLPInstr.equivSum q.2)) ((fst _ _).prod (equivSum_polyTime.comp (snd _ _)))
  exact listAppend' (fst _ _).snd' (cons' hs (const []))

omit hone hmul hinv in
theorem length_stepS_le {bound : π → ℕ} (hone_le : ∀ par, (encB (one par)).length ≤ bound par)
    (hmul_le : ∀ par a b, (encB (mul par a b)).length ≤ bound par)
    (hinv_le : ∀ par a, (encB (inv par a)).length ≤ bound par) (par : π) (gens vals : List β)
    (s : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) :
    (encB (stepS one mul inv par gens vals s)).length ≤
      bound par + (encList encB gens).length := by
  rcases s with _ | i | ⟨j, k⟩ | j
  · exact (hone_le par).trans (Nat.le_add_right _ _)
  · show (encB (getOr gens i (one par))).length ≤ _
    unfold getOr
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ h]
      exact (SizedListEncoding.length_elem_le (encA := encB) (encL := encList encB) gens _
        (List.getElem_mem h)).trans (Nat.le_add_left _ _)
    · exact (hone_le par).trans (Nat.le_add_right _ _)
  · exact (hmul_le par _ _).trans (Nat.le_add_right _ _)
  · exact (hinv_le par _).trans (Nat.le_add_right _ _)

/-- **Polynomial time of the evaluation.** -/
theorem slpEval_polyTime {bound : π → ℕ} (hbound : PolyBounded (fun par => (encP par).length) bound)
    (hone_le : ∀ par, (encB (one par)).length ≤ bound par)
    (hmul_le : ∀ par a b, (encB (mul par a b)).length ≤ bound par)
    (hinv_le : ∀ par a, (encB (inv par a)).length ≤ bound par) :
    ComputableInPolyTime (fun x : (π × List β) × SLP => slpEval one mul inv x.1.1 x.1.2 x.2)
      (encPair (encPair encP (encList encB)) SLP.enc) (encList encB) := by
  let E := encPair (encPair encP (encList encB)) SLP.enc
  have hrunEq : ∀ x : (π × List β) × SLP, slpRun one mul inv x.1.1 x.1.2 x.2.instrs =
      x.2.instrs.foldl (runStepS one mul inv x.1) [] := by
    intro x
    rw [slpRun]
    congr 1
    funext vals ins
    rw [runStepS, stepS_eq]
  have hgrowth : PolyBounded (fun x : (π × List β) × SLP => (E x).length)
      (fun x => 2 * (bound x.1.1 + (encList encB x.1.2).length) + 1) := by
    obtain ⟨c, d, hcd⟩ := hbound.exists_le
    refine PolyBounded.of_forall_le (2 * c + 3) (d + 1) fun x => ?_
    have h1 : (encP x.1.1).length ≤ (E x).length :=
      (length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)
    have h2 : (encList encB x.1.2).length ≤ (E x).length :=
      (length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _)
    have h3 := hcd x.1.1
    have h4 : (encP x.1.1).length + 1 ≤ (E x).length + 1 := by omega
    have h5 : c * ((encP x.1.1).length + 1) ^ d ≤ c * ((E x).length + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 d)
    have h6 : ((E x).length + 1) ^ d ≤ ((E x).length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : (E x).length + 1 ≤ ((E x).length + 1) ^ (d + 1) :=
      Nat.le_self_pow (by omega) _
    nlinarith
  have hrun : ComputableInPolyTime
      (fun x : (π × List β) × SLP => x.2.instrs.foldl (runStepS one mul inv x.1) []) E
      (encList encB) :=
    foldlWith_of_bounded_growth (encA := SLPInstr.enc) (encL := encList SLPInstr.enc)
      (encB := encList encB) (encP := encPair encP (encList encB)) (fst _ _)
      (slp_instrs_polyTime.comp (snd _ _)) (const []) (runStepS_polyTime hone hmul hinv) hgrowth
      fun x vals ins _ => by
        have := length_stepS_le hone_le hmul_le hinv_le x.1.1 x.1.2 vals (SLPInstr.equivSum ins)
        simp only [runStepS, length_encList, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
        omega
  have hrun' : ComputableInPolyTime
      (fun x : (π × List β) × SLP => slpRun one mul inv x.1.1 x.1.2 x.2.instrs) E
      (encList encB) := by
    convert hrun using 1
    funext x
    exact hrunEq x
  have heq : ∀ x : (π × List β) × SLP, slpEval one mul inv x.1.1 x.1.2 x.2 =
      x.2.outs.map fun o => getOr (slpRun one mul inv x.1.1 x.1.2 x.2.instrs) o (one x.1.1) := by
    intro x
    simp only [slpEval, getOr_eq]
  have hmap := mapWithInput
    (f := fun (x : (π × List β) × SLP) (o : ℕ) =>
      getOr (slpRun one mul inv x.1.1 x.1.2 x.2.instrs) o (one x.1.1))
    (slp_outs_polyTime.comp (snd (encPair encP (encList encB)) SLP.enc))
    (getOr_polyTime (hrun'.comp (fst E encUnary)) (snd E encUnary)
      (hone.comp (fst E encUnary).fst'.fst'))
  convert hmap using 1
  funext x
  exact heq x

end PolyTime

end GroupIso.GroupIsoSec.CohomAlg2
