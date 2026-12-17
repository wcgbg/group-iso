import GroupIso.MTC.Alg.ArithPolyTime
import GroupIso.Repr.SLP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum

/-!
# Straight-line programs evaluated on matrices over `F_q`

`prelim:permutation-model`, `prop:affine-transporter-flag`: the outputs of the permutation-group algorithms are straight-line
programs in the generators, and "the same instructions evaluate any additional action". In the
proof of `prop:affine-transporter-flag` the additional action is the affine action, given by
`(D+1) × (D+1)` matrices over `F_q` (`Arith.lean`).

* `stepL`, `runL`, `evalL`: a straight-line program run on listed matrices. Products are
  `matMul`, inverses `invMat`, and every value is in normal form.
* `evalL_spec`: if the listed matrices decode to `ψ(g)` for the generators `g` and a homomorphism
  `ψ : G →* M(n, F_q)`, the outputs decode to `ψ` of the outputs of the program in `G`.
* `evalL_polyTime`: evaluation is polynomial-time. The values are normalized `n × n` matrices, so
  the state of the run grows by a bounded amount per instruction.
-/

namespace GroupIso.MTC.Alg

open Turing.MultiTapeTM GroupIso.FqLA ComputableInPolyTime

variable (F : FieldPres)

/-! ### Definitions -/

/-- The entry `j` of a list of matrices, or the identity when `j` is out of range. -/
def getM (n : ℕ) (l : List FMat) (j : ℕ) : FMat := if j < l.length then l.getD j [] else idMat F n

theorem getM_eq (n : ℕ) (l : List FMat) (j : ℕ) : getM F n l j = l.getD j (idMat F n) := by
  unfold getM
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

/-- The value of a `mul` or `inv` instruction (`inl (j, k)` or `inr j`). -/
def stepInner (n : ℕ) (vals : List FMat) (u : (ℕ × ℕ) ⊕ ℕ) : FMat :=
  u.getLeft?.elim (u.getRight?.elim (idMat F n) fun j => invMat F n (getM F n vals j))
    fun jk => matMul F n (getM F n vals jk.1) (getM F n vals jk.2)

/-- The value of a `gen`, `mul` or `inv` instruction. -/
def stepMid (n : ℕ) (gens vals : List FMat) (t : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) : FMat :=
  t.getLeft?.elim (t.getRight?.elim (idMat F n) (stepInner F n vals))
    fun i => normMat F n (getM F n gens i)

/-- The value of one instruction, in the sum form of `SLPInstr.equivSum`: `none` is `one`,
`inl i` is `gen i`, `inr (inl (j, k))` is `mul j k` and `inr (inr j)` is `inv j`. Out-of-range
references give the identity. -/
def stepS (n : ℕ) (gens vals : List FMat) (s : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) : FMat :=
  s.elim (idMat F n) (stepMid F n gens vals)

/-- Run the instructions on listed matrices, appending each value. -/
def runL (n : ℕ) (gens : List FMat) (vals : List FMat) (instrs : List SLPInstr) : List FMat :=
  instrs.foldl (fun vals ins => vals ++ [stepS F n gens vals (SLPInstr.equivSum ins)]) vals

/-- The outputs of a straight-line program, evaluated on listed `n × n` matrices. -/
def evalL (n : ℕ) (gens : List FMat) (P : SLP) : List FMat :=
  P.outs.map fun o => getM F n (runL F n gens [] P.instrs) o

/-! ### Correctness -/

section Spec

variable {F} {G : Type*} [Group G]

theorem forall₂_getD {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {d₁ : α} {d₂ : β} (hd : R d₁ d₂) (i : ℕ) :
    R (l₁.getD i d₁) (l₂.getD i d₂) := by
  induction h generalizing i with
  | nil => simpa using hd
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

variable (hF : F.Valid) {n : ℕ} (ψ : G →* Matrix (Fin n) (Fin n) F.K)
include hF

/-- The relation "decodes to `ψ` of". -/
abbrev Dec (A : FMat) (g : G) : Prop := decMat F.dec n n A = ψ g

theorem stepS_spec {gens vals : List FMat} {gs vs : List G}
    (hg : List.Forall₂ (Dec ψ) gens gs) (hv : List.Forall₂ (Dec ψ) vals vs) (ins : SLPInstr) :
    Dec ψ (stepS F n gens vals (SLPInstr.equivSum ins)) (ins.step gs vs) := by
  have hid : Dec ψ (idMat F n) (1 : G) := by rw [Dec, decMat_idMat hF, map_one]
  cases ins with
  | gen i =>
    show decMat F.dec n n (normMat F n (getM F n gens i)) = ψ (gs.getD i 1)
    rw [decMat_normMat hF, getM_eq]
    exact forall₂_getD hg hid i
  | one => exact hid
  | mul j k =>
    show decMat F.dec n n (matMul F n (getM F n vals j) (getM F n vals k)) =
      ψ (vs.getD j 1 * vs.getD k 1)
    rw [getM_eq, getM_eq, decMat_matMul hF, map_mul, forall₂_getD hv hid j, forall₂_getD hv hid k]
  | inv j =>
    show decMat F.dec n n (invMat F n (getM F n vals j)) = ψ (vs.getD j 1)⁻¹
    rw [getM_eq]
    refine decMat_invMat hF n _ ?_
    rw [forall₂_getD hv hid j, ← map_mul, mul_inv_cancel, map_one]

theorem runL_spec {gens : List FMat} {gs : List G} (hg : List.Forall₂ (Dec ψ) gens gs)
    (instrs : List SLPInstr) {vals : List FMat} {vs : List G}
    (hv : List.Forall₂ (Dec ψ) vals vs) :
    List.Forall₂ (Dec ψ) (runL F n gens vals instrs) (SLP.run gs vs instrs) := by
  induction instrs generalizing vals vs with
  | nil => exact hv
  | cons ins rest ih =>
    simp only [runL, List.foldl_cons, SLP.run] at ih ⊢
    exact ih (List.rel_append hv (List.Forall₂.cons (stepS_spec hF ψ hg hv ins)
      List.Forall₂.nil))

/-- **Evaluation on matrices.** The listed outputs decode to `ψ` of the outputs of the program in
`G`. -/
theorem evalL_spec {gens : List FMat} {gs : List G} (hg : List.Forall₂ (Dec ψ) gens gs)
    (P : SLP) : List.Forall₂ (Dec ψ) (evalL F n gens P) (P.eval gs) := by
  have hid : Dec ψ (idMat F n) (1 : G) := by rw [Dec, decMat_idMat hF, map_one]
  have hrun := runL_spec hF ψ hg P.instrs List.Forall₂.nil
  rw [evalL, SLP.eval, SLP.values]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun o _ => ?_
  rw [getM_eq]
  exact forall₂_getD hrun hid o

end Spec

/-! ### Polynomial time -/

/-- The encoding of straight-line programs, through `SLP.equivPair`. -/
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

@[fun_prop]
theorem getLeft?_polyTime' {s : α → β ⊕ γ} (hs : ComputableInPolyTime s encIn (encSum encB encC)) :
    ComputableInPolyTime (fun x => (s x).getLeft?) encIn (encOption encB) :=
  (ComputableInO.getLeft?_deg encB encC).computableInPolyTime.comp hs

@[fun_prop]
theorem getRight?_polyTime' {s : α → β ⊕ γ} (hs : ComputableInPolyTime s encIn (encSum encB encC)) :
    ComputableInPolyTime (fun x => (s x).getRight?) encIn (encOption encC) :=
  (ComputableInO.getRight?_deg encB encC).computableInPolyTime.comp hs

end Compositional

theorem getM_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FMat) × ℕ => getM ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encField (encPair encUnary (encList encFMat))) encUnary) encFMat := by
  unfold getM
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem getM_polyTime' {p : α → ℕ} {poly : α → List ℕ} {n : α → ℕ} {l : α → List FMat}
    {j : α → ℕ} (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hl : ComputableInPolyTime l encIn (encList encFMat))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => getM ⟨p x, poly x⟩ (n x) (l x) (j x)) encIn encFMat :=
  getM_polyTime.comp (g := fun x => (((p x, poly x), n x, l x), j x))
    (((hp.prod hpoly).prod (hn.prod hl)).prod hj)

end Compositional

/-- The variables of a step: `((field, n, gens), vals)`. -/
abbrev encStepPar : ((ℕ × List ℕ) × ℕ × List FMat) × List FMat ↪ List Bool :=
  encPair (encPair encField (encPair encUnary (encList encFMat))) (encList encFMat)

theorem stepInner_polyTime : ComputableInPolyTime
    (fun x : (((ℕ × List ℕ) × ℕ × List FMat) × List FMat) × ((ℕ × ℕ) ⊕ ℕ) =>
      stepInner ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.1 x.1.2 x.2)
    (encPair encStepPar (encSum (encPair encUnary encUnary) encUnary)) encFMat := by
  unfold stepInner
  polytime

theorem stepMid_polyTime : ComputableInPolyTime
    (fun x : (((ℕ × List ℕ) × ℕ × List FMat) × List FMat) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) =>
      stepMid ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
    (encPair encStepPar (encSum encUnary (encSum (encPair encUnary encUnary) encUnary)))
    encFMat := by
  have hin := stepInner_polyTime
  unfold stepMid
  refine optionElimWithInput (getLeft?_polyTime' (snd _ _))
    (optionElimWithInput (getRight?_polyTime' (snd _ _)) (by polytime)
      (hin.comp (g := fun q : ((((ℕ × List ℕ) × ℕ × List FMat) × List FMat) ×
        (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) × ((ℕ × ℕ) ⊕ ℕ) => (q.1.1, q.2)) (by polytime))) (by polytime)

theorem stepS_polyTime : ComputableInPolyTime
    (fun x : (((ℕ × List ℕ) × ℕ × List FMat) × List FMat) × Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) =>
      stepS ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
    (encPair encStepPar encInsS) encFMat := by
  have hmid := stepMid_polyTime
  unfold stepS
  exact optionElimWithInput (snd _ _) (by polytime)
    (hmid.comp (g := fun q : ((((ℕ × List ℕ) × ℕ × List FMat) × List FMat) ×
      Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) => (q.1.1, q.2)) (by polytime))

/-- The bound on the encoded size of an `n × n` matrix in normal form. -/
def matBound (F : FieldPres) (n : ℕ) : ℕ :=
  n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1)

theorem length_stepS (n : ℕ) (gens vals : List FMat) (s : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) :
    (encFMat (stepS F n gens vals s)).length ≤ matBound F n := by
  rcases s with _ | i | ⟨j, k⟩ | j
  · exact length_encFMat_idMat F n
  · exact length_encFMat_normMat F n _
  · exact length_encFMat_matMul F n _ _
  · exact length_encFMat_invMat F n _

theorem stepS'_polyTime : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List FMat) × List FMat) × SLPInstr =>
        stepS ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2.1 q.1.1.2.2 q.1.2 (SLPInstr.equivSum q.2))
      (encPair encStepPar SLPInstr.enc) encFMat :=
  stepS_polyTime.comp (g := fun q : (((ℕ × List ℕ) × ℕ × List FMat) × List FMat) ×
      SLPInstr => (q.1, SLPInstr.equivSum q.2)) ((fst _ _).prod (equivSum_polyTime.comp (snd _ _)))

/-- One step of `runL`, with its parameters `(field, n, gens)` as one argument. -/
def runStep (par : (ℕ × List ℕ) × ℕ × List FMat) (vals : List FMat) (ins : SLPInstr) :
    List FMat :=
  vals ++ [stepS ⟨par.1.1, par.1.2⟩ par.2.1 par.2.2 vals (SLPInstr.equivSum ins)]

theorem runStep_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × ℕ × List FMat) × List FMat) × SLPInstr => runStep q.1.1 q.1.2 q.2)
    (encPair encStepPar SLPInstr.enc) (encList encFMat) :=
  listAppend' (fst _ _).snd' (cons' stepS'_polyTime (const []))

theorem length_runStep (par : (ℕ × List ℕ) × ℕ × List FMat) (vals : List FMat)
    (ins : SLPInstr) : (encList encFMat (runStep par vals ins)).length ≤
      (encList encFMat vals).length + (2 * matBound ⟨par.1.1, par.1.2⟩ par.2.1 + 1) := by
  rw [runStep, length_encList, List.map_append, List.sum_append, ← length_encList]
  have := length_stepS ⟨par.1.1, par.1.2⟩ par.2.1 par.2.2 vals (SLPInstr.equivSum ins)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- `runL` from the empty list, with parameters `((field, n, gens), instrs)`. -/
theorem runL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FMat) × List SLPInstr =>
      runL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 [] x.2)
    (encPair (encPair encField (encPair encUnary (encList encFMat))) (encList SLPInstr.enc))
    (encList encFMat) := by
  have hgrowth : PolyBounded (fun x : ((ℕ × List ℕ) × ℕ × List FMat) × List SLPInstr =>
      (encPair (encPair encField (encPair encUnary (encList encFMat))) (encList SLPInstr.enc)
        x).length) (fun x => 2 * matBound ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 + 1) := by
    have h1 : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ × List FMat) × List SLPInstr =>
        2 * matBound ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 + 1)
        (encPair (encPair encField (encPair encUnary (encList encFMat))) (encList SLPInstr.enc))
        encUnary := by
      unfold matBound
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := SLPInstr.enc) (encL := encList SLPInstr.enc)
    (encB := encList encFMat) (encP := encPair encField (encPair encUnary (encList encFMat)))
    (fst _ _) (snd _ _) (const []) runStep_polyTime hgrowth
    fun x vals ins _ => length_runStep x.1 vals ins

theorem evalL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FMat) × SLP => evalL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encField (encPair encUnary (encList encFMat))) SLP.enc)
    (encList encFMat) := by
  have hrun := runL_polyTime.comp (g := fun x : ((ℕ × List ℕ) × ℕ × List FMat) × SLP =>
    (x.1, x.2.instrs)) ((fst _ _).prod (slp_instrs_polyTime.comp (snd _ _)))
  unfold evalL
  exact mapWithInput (slp_outs_polyTime.comp (snd _ _))
    (getM_polyTime' (fst _ _).fst'.fst'.fst' (fst _ _).fst'.fst'.snd' (fst _ _).fst'.snd'.fst'
      (hrun.comp (fst _ _)) (snd _ _))

end GroupIso.MTC.Alg
