import GroupIso.Cited.Algorithmic.TI4

/-!
# Consequences for polynomial and algebra isomorphism

`cor:ti-complete-problems` (unlabelled corollary): `cor_cubic_forms`, `cor_quadratic_maps`,
`cor_algebra_iso`, combined in `cor_polynomial_algebra_iso`. Each follows from
`thm:tensor-iso` (`thm_tensor_iso`) and a linear-length reduction of [TI4]
(`GroupIso.Cited.ti4_*_reduction`).
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM

/-- Composing a linear-length reduction to 3-tensor isomorphism with `thm_tensor_iso`. The
reduced instance receives the budget `budget^C`, which is at least `q^(ℓ+m+n)` when
`ℓ + m + n ≤ C · size` and `q^size ≤ budget`. -/
theorem decide_of_reduction {X : Type} (encX : X ↪ List Bool) (budget size : X → ℕ)
    (fieldOf : X → FieldPres) (WF Yes : X → Prop)
    (hbudget : ComputableInPolyTime budget encX encUnary)
    (hred : ∃ (C : ℕ) (red : X → TI3Inst), ComputableInPolyTime red encX TI3Inst.enc ∧
      ∀ x, WF x → (red x).WellFormed ∧ (red x).field = fieldOf x ∧
        (red x).l + (red x).m + (red x).n ≤ C * size x ∧ (Yes x ↔ (red x).Iso)) :
    ∃ alg : X → Bool, ComputableInPolyTime alg encX encBool ∧
      ∀ x, WF x → (fieldOf x).q ^ size x ≤ budget x → (alg x = true ↔ Yes x) := by
  obtain ⟨tiAlg, htiPT, htiSpec⟩ := thm_tensor_iso
  obtain ⟨C, red, hredPT, hred⟩ := hred
  have h1 : ComputableInPolyTime (fun x => TI3Inst.equivTuple (red x)) encX
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
        (encPair (encList (encList QTMTInst.encFVec)) encUnary)))))) :=
    ComputableInPolyTime.of_enc_eq hredPT fun _ => rfl
  have h3 : ComputableInPolyTime (fun x => budget x ^ C) encX encUnary :=
    (ComputableInPolyTime.unary_pow C).comp hbudget
  have h4 : ComputableInPolyTime (fun x => ((TI3Inst.equivTuple (red x)).1,
      (TI3Inst.equivTuple (red x)).2.1, (TI3Inst.equivTuple (red x)).2.2.1,
      (TI3Inst.equivTuple (red x)).2.2.2.1, (TI3Inst.equivTuple (red x)).2.2.2.2.1,
      (TI3Inst.equivTuple (red x)).2.2.2.2.2.1, budget x ^ C)) encX
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
        (encPair (encList (encList QTMTInst.encFVec)) encUnary)))))) := by
    fun_prop
  have hset : ComputableInPolyTime (fun x => { red x with budget := budget x ^ C }) encX
      TI3Inst.enc := ComputableInPolyTime.of_enc_eq h4 fun _ => rfl
  refine ⟨fun x => tiAlg { red x with budget := budget x ^ C }, htiPT.comp hset, ?_⟩
  intro x hx hb
  obtain ⟨hwf, hfield, hdim, hiff⟩ := hred x hx
  have hq : 1 ≤ (red x).field.q := Nat.one_le_pow _ _ hwf.1.prime.pos
  have hvalid : TI3Inst.Valid { red x with budget := budget x ^ C } := by
    refine ⟨hwf, ?_⟩
    show (red x).field.q ^ ((red x).l + (red x).m + (red x).n) ≤ budget x ^ C
    calc (red x).field.q ^ ((red x).l + (red x).m + (red x).n)
        ≤ (red x).field.q ^ (C * size x) := Nat.pow_le_pow_right hq hdim
      _ = ((fieldOf x).q ^ size x) ^ C := by rw [hfield, ← pow_mul, mul_comm]
      _ ≤ budget x ^ C := Nat.pow_le_pow_left hb C
  exact (htiSpec _ hvalid).trans hiff.symm

/-- Corollary (`cor:ti-complete-problems`), item 1. Over `F_q` with `char F_q ∉ {2, 3}`, equivalence of cubic
forms in `n` variables is decidable in time `q^{O(n)}` (polynomial in the encoded length, which
includes a unary budget of at least `q^n`). -/
theorem cor_cubic_forms : ∃ alg : CubicFormInst → Bool,
    ComputableInPolyTime alg CubicFormInst.enc encBool ∧
      ∀ x : CubicFormInst, x.Valid → (alg x = true ↔ x.Equiv) := by
  have hb : ComputableInPolyTime (fun x : CubicFormInst => (CubicFormInst.equivTuple x).2.2.2.2)
      CubicFormInst.enc encUnary := by
    have : ComputableInPolyTime (fun x => CubicFormInst.equivTuple x) CubicFormInst.enc
        encSqTuple := ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
    fun_prop
  obtain ⟨alg, halg, hspec⟩ := decide_of_reduction CubicFormInst.enc (fun x => x.budget)
    (fun x => x.n) (fun x => x.field) CubicFormInst.WellFormed CubicFormInst.Equiv hb
    GroupIso.Cited.ti4_cubicForm_reduction
  exact ⟨alg, halg, fun x hx => hspec x hx.1 hx.2⟩

/-- Corollary (`cor:ti-complete-problems`), item 2. Over `F_q` with `char F_q ≠ 2`, isomorphism of `m`-tuples of
quadratic forms in `n` variables, as quadratic maps `F_q^n → F_q^m`, is decidable in time
`q^{O(n+m)}`. -/
theorem cor_quadratic_maps : ∃ alg : QuadMapInst → Bool,
    ComputableInPolyTime alg QuadMapInst.enc encBool ∧
      ∀ x : QuadMapInst, x.Valid → (alg x = true ↔ x.Iso) := by
  have hb : ComputableInPolyTime (fun x : QuadMapInst => (QuadMapInst.equivTuple x).2.2.2.2.2)
      QuadMapInst.enc encUnary := by
    have : ComputableInPolyTime (fun x => QuadMapInst.equivTuple x) QuadMapInst.enc
        (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
          (encPair (encList (encList QTMTInst.encFVec))
            (encPair (encList (encList QTMTInst.encFVec)) encUnary))))) :=
      ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
    fun_prop
  obtain ⟨alg, halg, hspec⟩ := decide_of_reduction QuadMapInst.enc (fun x => x.budget)
    (fun x => x.n + x.m) (fun x => x.field) QuadMapInst.WellFormed QuadMapInst.Iso hb
    GroupIso.Cited.ti4_quadMap_reduction
  exact ⟨alg, halg, fun x hx => hspec x hx.1 hx.2⟩

/-- Corollary (`cor:ti-complete-problems`), item 3. Isomorphism of bilinear maps `F_q^n × F_q^n → F_q^n` is
decidable in time `q^{O(n)}`. -/
theorem cor_algebra_iso : ∃ alg : AlgInst → Bool,
    ComputableInPolyTime alg AlgInst.enc encBool ∧
      ∀ x : AlgInst, x.Valid → (alg x = true ↔ x.Iso) := by
  have hb : ComputableInPolyTime (fun x : AlgInst => (AlgInst.equivTuple x).2.2.2.2)
      AlgInst.enc encUnary := by
    have : ComputableInPolyTime (fun x => AlgInst.equivTuple x) AlgInst.enc
        encSqTuple := ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
    fun_prop
  obtain ⟨alg, halg, hspec⟩ := decide_of_reduction AlgInst.enc (fun x => x.budget)
    (fun x => x.n) (fun x => x.field) AlgInst.WellFormed AlgInst.Iso hb
    GroupIso.Cited.ti4_algebra_reduction
  exact ⟨alg, halg, fun x hx => hspec x hx.1 hx.2⟩

/-- **Corollary** (`cor:ti-complete-problems`, unlabelled): the three items together. -/
theorem cor_polynomial_algebra_iso :
    (∃ alg : CubicFormInst → Bool, ComputableInPolyTime alg CubicFormInst.enc encBool ∧
      ∀ x : CubicFormInst, x.Valid → (alg x = true ↔ x.Equiv)) ∧
    (∃ alg : QuadMapInst → Bool, ComputableInPolyTime alg QuadMapInst.enc encBool ∧
      ∀ x : QuadMapInst, x.Valid → (alg x = true ↔ x.Iso)) ∧
    (∃ alg : AlgInst → Bool, ComputableInPolyTime alg AlgInst.enc encBool ∧
      ∀ x : AlgInst, x.Valid → (alg x = true ↔ x.Iso)) :=
  ⟨cor_cubic_forms, cor_quadratic_maps, cor_algebra_iso⟩

end GroupIso.ThreeTensor
