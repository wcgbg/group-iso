import GroupIso.F3Enc.SLPKit

/-!
# Building straight-line programs in polynomial time

Polynomial-time certificates for the constructions of `GroupIso/F3Enc/SLPKit.lean` (programs as
outputs, `prelim:group-encoding`, `prelim:permutation-model`). Instructions are handled in the sum form
`SLPInstr.equivSum`, as in `GroupIso/Deg2/Cl2/LiftSLP.lean`.
-/

namespace GroupIso.F3Enc

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Deg2.W3Cl

/-! ### Instructions -/

abbrev encIS : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) ↪ List Bool := GroupIsoSec.CohomAlg2.encInsS

theorem enc_ins (ins : SLPInstr) : SLPInstr.enc ins = encIS (SLPInstr.equivSum ins) := rfl

theorem mulI_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => SLPInstr.mul x.1 x.2)
    (encPair encUnary encUnary) SLPInstr.enc := by
  have h : ComputableInPolyTime (fun x : ℕ × ℕ =>
      (some (Sum.inr (Sum.inl (x.1, x.2))) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)))
      (encPair encUnary encUnary) encIS := by polytime
  exact h.of_enc_eq fun _ => rfl

theorem invI_polyTime : ComputableInPolyTime (fun j : ℕ => SLPInstr.inv j) encUnary SLPInstr.enc := by
  have h : ComputableInPolyTime (fun j : ℕ =>
      (some (Sum.inr (Sum.inr j)) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ))) encUnary encIS := by polytime
  exact h.of_enc_eq fun _ => rfl

theorem genI_polyTime : ComputableInPolyTime (fun j : ℕ => SLPInstr.gen j) encUnary SLPInstr.enc := by
  have h : ComputableInPolyTime (fun j : ℕ =>
      (some (Sum.inl j) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ))) encUnary encIS := by polytime
  exact h.of_enc_eq fun _ => rfl

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem mulI_polyTime' {j k : γ → ℕ} (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => SLPInstr.mul (j x) (k x)) enc SLPInstr.enc :=
  mulI_polyTime.comp (g := fun x => (j x, k x)) (hj.prod hk)

@[fun_prop]
theorem invI_polyTime' {j : γ → ℕ} (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => SLPInstr.inv (j x)) enc SLPInstr.enc :=
  invI_polyTime.comp hj

@[fun_prop]
theorem genI_polyTime' {j : γ → ℕ} (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => SLPInstr.gen (j x)) enc SLPInstr.enc :=
  genI_polyTime.comp hj

@[fun_prop]
theorem oneI_polyTime' : ComputableInPolyTime (fun _ : γ => SLPInstr.one) enc SLPInstr.enc :=
  const _

/-- A program from its instructions and outputs. -/
@[fun_prop]
theorem mkSLP_polyTime' {i : γ → List SLPInstr} {o : γ → List ℕ}
    (hi : ComputableInPolyTime i enc (encList SLPInstr.enc))
    (ho : ComputableInPolyTime o enc (encList encUnary)) :
    ComputableInPolyTime (fun x => (⟨i x, o x⟩ : SLP)) enc SLP.enc :=
  (hi.prod ho).of_enc_eq fun _ => rfl

end Compositional

/-! ### `fixI` and `substJ` in the sum form -/

/-- `fixI` on the inner sum form. -/
def fixZ (pos : ℕ) (z : (ℕ × ℕ) ⊕ ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  (z.getLeft?.map fun jk => Sum.inl (fixRef pos jk.1, fixRef pos jk.2)).getD
    (Sum.inr (fixRef pos (z.getRight?.getD 0)))

/-- `fixI` on the sum form of the instructions other than `one`. -/
def fixY (n pos : ℕ) (y : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) :=
  (y.getLeft?.map fun j => if j < n then some (Sum.inl j) else none).getD
    (some (Sum.inr (fixZ pos (y.getRight?.getD (Sum.inr 0)))))

/-- `fixI` on the sum form. -/
def fixS (n pos : ℕ) (x : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) :=
  (x.map (fixY n pos)).getD none

theorem equivSum_fixI (n pos : ℕ) (ins : SLPInstr) :
    SLPInstr.equivSum (fixI n pos ins) = fixS n pos (SLPInstr.equivSum ins) := by
  cases ins with
  | gen j =>
    by_cases h : j < n <;> simp [fixI, fixS, fixY, h, SLPInstr.equivSum]
  | _ => rfl

theorem fixRef_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => fixRef x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold fixRef; polytime

@[fun_prop]
theorem fixRef_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => fixRef (a x) (b x)) enc encUnary :=
  fixRef_polyTime.comp (g := fun x => (a x, b x)) (ha.prod hb)

theorem fixZ_polyTime : ComputableInPolyTime (fun x : ℕ × ((ℕ × ℕ) ⊕ ℕ) => fixZ x.1 x.2)
    (encPair encUnary encZ) encZ := by
  unfold fixZ; polytime

@[fun_prop]
theorem fixZ_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a : γ → ℕ} {z : γ → (ℕ × ℕ) ⊕ ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hz : ComputableInPolyTime z enc encZ) :
    ComputableInPolyTime (fun x => fixZ (a x) (z x)) enc encZ :=
  fixZ_polyTime.comp (g := fun x => (a x, z x)) (ha.prod hz)

theorem fixY_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) =>
    fixY x.1.1 x.1.2 x.2) (encPair (encPair encUnary encUnary) encY) encIS := by
  unfold fixY; polytime

@[fun_prop]
theorem fixY_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ} {y : γ → ℕ ⊕ (ℕ × ℕ) ⊕ ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hy : ComputableInPolyTime y enc encY) :
    ComputableInPolyTime (fun x => fixY (a x) (b x) (y x)) enc encIS :=
  fixY_polyTime.comp (g := fun x => ((a x, b x), y x)) ((ha.prod hb).prod hy)

theorem fixI_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ) × SLPInstr => fixI x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) SLPInstr.enc) SLPInstr.enc := by
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × SLPInstr => SLPInstr.equivSum x.2)
      (encPair (encPair encUnary encUnary) SLPInstr.enc) encIS :=
    GroupIsoSec.CohomAlg2.equivSum_polyTime.comp (snd _ _)
  have h : ComputableInPolyTime (fun x : (ℕ × ℕ) × SLPInstr =>
      fixS x.1.1 x.1.2 (SLPInstr.equivSum x.2))
      (encPair (encPair encUnary encUnary) SLPInstr.enc) encIS := by
    unfold fixS; polytime
  refine h.of_enc_eq fun x => ?_
  rw [enc_ins, equivSum_fixI]

@[fun_prop]
theorem fixI_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ} {i : γ → SLPInstr}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hi : ComputableInPolyTime i enc SLPInstr.enc) :
    ComputableInPolyTime (fun x => fixI (a x) (b x) (i x)) enc SLPInstr.enc :=
  fixI_polyTime.comp (g := fun x => ((a x, b x), i x)) ((ha.prod hb).prod hi)

/-- The substituted generator `j`, in the sum form. -/
def gpos (pos : List ℕ) (j : ℕ) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) :=
  if j < pos.length then some (Sum.inr (Sum.inl (pos.getD j 0, 0))) else none

theorem gpos_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => gpos x.1 x.2)
    (encPair (encList encUnary) encUnary) encIS := by
  have h1 : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.getD x.2 0)
      (encPair (encList encUnary) encUnary) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun x : List ℕ × ℕ => (x.1.getD x.2 0, 0))
      (encPair (encList encUnary) encUnary) (encPair encUnary encUnary) := h1.prod (const _)
  have h3 : ComputableInPolyTime (fun x : List ℕ × ℕ =>
      (some (Sum.inr (Sum.inl (x.1.getD x.2 0, 0))) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)))
      (encPair (encList encUnary) encUnary) encIS := by polytime
  unfold gpos; polytime

@[fun_prop]
theorem gpos_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a : γ → List ℕ} {b : γ → ℕ}
    (ha : ComputableInPolyTime a enc (encList encUnary)) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => gpos (a x) (b x)) enc encIS :=
  gpos_polyTime.comp (g := fun x => (a x, b x)) (ha.prod hb)

/-- `substJ` on the sum form of the instructions other than `one`. -/
def substY (pos : List ℕ) (o : ℕ) (y : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) :=
  (y.getLeft?.map fun j => gpos pos j).getD
    (some (Sum.inr (shiftZ o (y.getRight?.getD (Sum.inr 0)))))

/-- `substJ` on the sum form. -/
def substS (pos : List ℕ) (o : ℕ) (x : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) :=
  (x.map (substY pos o)).getD none

theorem equivSum_substJ (pos : List ℕ) (o : ℕ) (ins : SLPInstr) :
    SLPInstr.equivSum (substJ pos o ins) = substS pos o (SLPInstr.equivSum ins) := by
  cases ins with
  | gen j =>
    by_cases h : j < pos.length <;> simp [substJ, substS, substY, gpos, h, SLPInstr.equivSum]
  | _ => rfl

theorem substY_polyTime : ComputableInPolyTime (fun x : (List ℕ × ℕ) × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) =>
    substY x.1.1 x.1.2 x.2) (encPair (encPair (encList encUnary) encUnary) encY) encIS := by
  unfold substY; polytime

@[fun_prop]
theorem substY_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a : γ → List ℕ} {b : γ → ℕ}
    {y : γ → ℕ ⊕ (ℕ × ℕ) ⊕ ℕ}
    (ha : ComputableInPolyTime a enc (encList encUnary)) (hb : ComputableInPolyTime b enc encUnary)
    (hy : ComputableInPolyTime y enc encY) :
    ComputableInPolyTime (fun x => substY (a x) (b x) (y x)) enc encIS :=
  substY_polyTime.comp (g := fun x => ((a x, b x), y x)) ((ha.prod hb).prod hy)

theorem substJ_polyTime : ComputableInPolyTime
    (fun x : (List ℕ × ℕ) × SLPInstr => substJ x.1.1 x.1.2 x.2)
    (encPair (encPair (encList encUnary) encUnary) SLPInstr.enc) SLPInstr.enc := by
  have h1 : ComputableInPolyTime (fun x : (List ℕ × ℕ) × SLPInstr => SLPInstr.equivSum x.2)
      (encPair (encPair (encList encUnary) encUnary) SLPInstr.enc) encIS :=
    GroupIsoSec.CohomAlg2.equivSum_polyTime.comp (snd _ _)
  have h : ComputableInPolyTime (fun x : (List ℕ × ℕ) × SLPInstr =>
      substS x.1.1 x.1.2 (SLPInstr.equivSum x.2))
      (encPair (encPair (encList encUnary) encUnary) SLPInstr.enc) encIS := by
    unfold substS; polytime
  refine h.of_enc_eq fun x => ?_
  rw [enc_ins, equivSum_substJ]

@[fun_prop]
theorem substJ_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a : γ → List ℕ} {b : γ → ℕ}
    {i : γ → SLPInstr}
    (ha : ComputableInPolyTime a enc (encList encUnary)) (hb : ComputableInPolyTime b enc encUnary)
    (hi : ComputableInPolyTime i enc SLPInstr.enc) :
    ComputableInPolyTime (fun x => substJ (a x) (b x) (i x)) enc SLPInstr.enc :=
  substJ_polyTime.comp (g := fun x => ((a x, b x), i x)) ((ha.prod hb).prod hi)

/-! ### Programs -/

theorem genP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => genP x.1 x.2)
    (encPair encUnary encUnary) SLP.enc := by
  unfold genP; polytime

theorem invP_polyTime : ComputableInPolyTime invP SLP.enc SLP.enc := by
  unfold invP; polytime

theorem chainM_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℕ => chainM x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) (encList encUnary)) (encList SLPInstr.enc) := by
  unfold chainM; polytime

@[fun_prop]
theorem chainM_polyTime' {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ} {q : γ → List ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hq : ComputableInPolyTime q enc (encList encUnary)) :
    ComputableInPolyTime (fun x => chainM (a x) (b x) (q x)) enc (encList SLPInstr.enc) :=
  chainM_polyTime.comp (g := fun x => ((a x, b x), q x)) ((ha.prod hb).prod hq)

theorem prodOf_polyTime : ComputableInPolyTime prodOf SLP.enc SLP.enc := by
  unfold prodOf; polytime

theorem prodP_polyTime : ComputableInPolyTime prodP (encList SLP.enc) SLP.enc :=
  prodOf_polyTime.comp catN_polyTime

theorem headP_polyTime : ComputableInPolyTime headP SLP.enc SLP.enc := by
  have h : ComputableInPolyTime (fun P : SLP => [(⟨P.instrs, P.outs.take 1⟩ : SLP)]) SLP.enc
      (encList SLP.enc) := by polytime
  exact prodP_polyTime.comp h

theorem composeP_polyTime : ComputableInPolyTime (fun x : SLP × SLP => composeP x.1 x.2)
    (encPair SLP.enc SLP.enc) SLP.enc := by
  unfold composeP; polytime

theorem sanitize_polyTime : ComputableInPolyTime (fun x : ℕ × SLP => sanitize x.1 x.2)
    (encPair encUnary SLP.enc) SLP.enc := by
  unfold sanitize; polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem genP_polyTime' {a b : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => genP (a x) (b x)) enc SLP.enc :=
  genP_polyTime.comp (g := fun x => (a x, b x)) (ha.prod hb)

@[fun_prop]
theorem oneP_polyTime' : ComputableInPolyTime (fun _ : γ => oneP) enc SLP.enc := const _

@[fun_prop]
theorem invP_polyTime' {P : γ → SLP} (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun x => invP (P x)) enc SLP.enc := invP_polyTime.comp hP

@[fun_prop]
theorem prodP_polyTime' {Ps : γ → List SLP} (hP : ComputableInPolyTime Ps enc (encList SLP.enc)) :
    ComputableInPolyTime (fun x => prodP (Ps x)) enc SLP.enc := prodP_polyTime.comp hP

@[fun_prop]
theorem headP_polyTime' {P : γ → SLP} (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun x => headP (P x)) enc SLP.enc := headP_polyTime.comp hP

@[fun_prop]
theorem composeP_polyTime' {P Q : γ → SLP} (hP : ComputableInPolyTime P enc SLP.enc)
    (hQ : ComputableInPolyTime Q enc SLP.enc) :
    ComputableInPolyTime (fun x => composeP (P x) (Q x)) enc SLP.enc :=
  composeP_polyTime.comp (g := fun x => (P x, Q x)) (hP.prod hQ)

@[fun_prop]
theorem sanitize_polyTime' {n : γ → ℕ} {P : γ → SLP} (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun x => sanitize (n x) (P x)) enc SLP.enc :=
  sanitize_polyTime.comp (g := fun x => (n x, P x)) (hn.prod hP)

end Compositional

end GroupIso.F3Enc
