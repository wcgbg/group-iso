import GroupIso.Deg2.Alg2.Fibre
import GroupIso.Deg2.Alg.PolyTime
import GroupIso.Deg2.R1.Find

/-!
# Step R1 of the recursive transporter: the induced flag

`rewrite:step-flag` (step R1 of `rewrite:common-algorithm`), with `transport:the-induced-flag` (the induced flag of
`Z` and `Q`), `thm:group-1`(1) (invariant composition flags) and `transport:current-filtration`
(`transport:current-filtration`). Step R1 is assembled from two sub-steps:

* `flag_find` (algorithmic sub-step, from `Deg2/R1/`): compute the induced flag `0 = Q_0 < ⋯ < Q_ℓ = Q`; if
  `ℓ ≥ 2`, return a spanning list of the preimage of `Q_{ℓ-1}` (`MidOK`); if `ℓ = 1`, return the
  call expressed in its single grade, with the active factors replaced by their composition factors
  (`FlagSingle`).
* `fibre_call` (`Deg2/Alg2/Fibre.lean`, proved): the fibre call on `Q_{ℓ-1}`.

The quotient call on `Q/Q_{ℓ-1}` is `quotCall` (`Deg2/Alg2/Basic.lean`). The split plan has the
single coset `H` with representative `1`.

* `step_flag'`: the statement of `GroupIso.Deg2.Alg.step_flag`, reduced to `flag_find`.
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-! ### The sub-step -/

/-- **The induced flag of `Q`, and the single-grade presentation** (algorithmic sub-step: step
R1(a)–(b) of `rewrite:common-algorithm`, `rewrite:step-flag`, with the induced flags of `transport:the-induced-flag`, the composition flags of `thm:group-1`(1) (`GroupIso.MatrixGroup.thm_group_1`) and the
quotient coordinates of `transport:current-filtration`, `transport:from-factor-flags-filtration-z-q`). Compute composition
flags of the active factors, the induced flag `0 = Z_0 < ⋯ < Z_{ℓ_Z} = Z` (filtering one factor at
a time, `transport:the-induced-flag`) and the flag `Q_j = ((N ∩ Z_j) + P)/P` of `Q`, with repetitions
deleted, `0 = Q_0 < ⋯ < Q_ℓ = Q`. If `ℓ ≥ 2`, return a basis of `(N ∩ Z_j) + P` for the grade `j`
of `Q_{ℓ-1}`: an `H`-invariant subspace strictly between `P` and `N` (`MidOK`). If `ℓ = 1`, return
`none` and the call expressed in its single nonzero grade: the active factors replaced by the
corresponding composition factors, `N`, `P`, `c`, `x`, `y` transferred through the quotient
isomorphism, and unused factors deleted (`FlagSingle`: the same group and transporter, the same
`m`, `b' ≤ b`, `v' ≤ v`, and irreducible active factors). -/
theorem flag_find (r : ℕ) (hr : 2 ≤ r) : ∃ find : CallSt → Option (List FVec) × CallSt,
    ComputableInPolyTime find encCallSt (encPair (encOption (encList QTMTInst.encFVec)) encCallSt) ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 1 ≤ mOf f →
      (∀ F, (find f).1 = some F → MidOK R f F) ∧ ((find f).1 = none → FlagSingle R f (find f).2) :=
  GroupIso.Deg2.R1.flag_find' r hr

/-! ### Polynomial time of the quotient call -/

/-- The quotient call, through the tuple form of the instance. -/
def quotCallT (x : CallSt × List FVec) : CallSt :=
  (QTMTInst.equivTuple.symm ((QTMTInst.equivTuple x.1.1).1, (QTMTInst.equivTuple x.1.1).2.1,
      (QTMTInst.equivTuple x.1.1).2.2.1, (QTMTInst.equivTuple x.1.1).2.2.2.1,
      (QTMTInst.equivTuple x.1.1).2.2.2.2.1, (QTMTInst.equivTuple x.1.1).2.2.2.2.2.1, x.2,
      (QTMTInst.equivTuple x.1.1).2.2.2.2.2.2.2), x.1.2)

theorem quotCallT_eq (x : CallSt × List FVec) : quotCallT x = quotCall x.1 x.2 := by
  obtain ⟨⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩, bk⟩, F⟩ := x
  simp [quotCallT, quotCall, QTMTInst.equivTuple, Function.comp_def]


theorem quotCall_polyTime : ComputableInPolyTime (fun x : CallSt × List FVec => quotCall x.1 x.2)
    (encPair encCallSt (encList QTMTInst.encFVec)) encCallSt := by
  have h1 := qtmtOfTuple_polyTime
  have h2 := tuple_polyTime
  have h3 : ComputableInPolyTime quotCallT (encPair encCallSt (encList QTMTInst.encFVec))
      encCallSt := by
    unfold quotCallT
    polytime
  have e : (fun x : CallSt × List FVec => quotCall x.1 x.2) = quotCallT :=
    funext fun x => (quotCallT_eq x).symm
  rw [e]; exact h3

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem quotCall_polyTime' {f : γ → CallSt} {F : γ → List FVec}
    (hf : ComputableInPolyTime f enc encCallSt)
    (hF : ComputableInPolyTime F enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun x => quotCall (f x) (F x)) enc encCallSt :=
  quotCall_polyTime.comp (g := fun x => (f x, F x)) (hf.prod hF)

end PolyTime

/-! ### The assembled step -/

/-- The flag step from `flag_find`: the plan with the single coset `H` (representative `1`);
both templates are the quotient call, from which the fibre reads `F`. -/
def flagOf (find : CallSt → Option (List FVec) × CallSt) (f : CallSt) : Option Plan × CallSt :=
  ((find f).1.elim none fun F => some ([idL (cmOf f)], quotCall f F, quotCall f F), (find f).2)

/-- The quotient call of R1: the template of the plan. -/
def q1Of : QAlg := fun x => x.2.1.2.1

/-- The fibre call of R1, on the subspace `F` read from the template. -/
def f1Of (fib : CallSt × List FVec × (List ℕ × List (List ℕ)) → CallSt) : FAlg :=
  fun x => fib (x.1, cPOf x.2.1.2.1, x.2.2.2)

theorem flagOf_polyTime {find : CallSt → Option (List FVec) × CallSt}
    (h : ComputableInPolyTime find encCallSt (encPair (encOption (encList QTMTInst.encFVec)) encCallSt)) :
    ComputableInPolyTime (flagOf find) encCallSt (encPair (encOption encPlan) encCallSt) := by
  have h1 : ComputableInPolyTime (fun x : CallSt × (Option (List FVec) × CallSt) =>
      ((x.2.1.elim none fun F => some ([idL (cmOf x.1)], quotCall x.1 F, quotCall x.1 F) :
        Option Plan), x.2.2))
      (encPair encCallSt (encPair (encOption (encList QTMTInst.encFVec)) encCallSt))
      (encPair (encOption encPlan) encCallSt) := by
    have := idL_polyTime
    have := cmOf_polyTime
    clear h
    polytime
  exact h1.comp (g := fun f => (f, find f)) (ComputableInPolyTime.id'.prod h)

theorem q1Of_polyTime : ComputableInPolyTime q1Of encQIn encCallSt := by
  unfold q1Of; polytime

theorem f1Of_polyTime {fib : CallSt × List FVec × (List ℕ × List (List ℕ)) → CallSt}
    (h : ComputableInPolyTime fib encFibIn encCallSt) :
    ComputableInPolyTime (f1Of fib) encFIn encCallSt := by
  have := cPOf_polyTime
  have h1 : ComputableInPolyTime (fun x : CallSt × Plan × ℕ × (List ℕ × List (List ℕ)) =>
      (x.1, cPOf x.2.1.2.1, x.2.2.2)) encFIn encFibIn := by
    clear h; polytime
  exact h.comp h1

variable {R : RootPar}

theorem mOf_eq' {f : CallSt} (hf : Pre f R) :
    mOf f = Module.finrank (ZMod R.p) (f.1.Nsp (decFp R.p)) -
      Module.finrank (ZMod R.p) (f.1.Psp (decFp R.p)) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  rfl

/-- The specification of R1 for a split found by `flag_find`. -/
theorem flag_split {fib : CallSt × List FVec × (List ℕ × List (List ℕ)) → CallSt}
    (hfib : ∀ R : RootPar, ∀ f F a gs, Pre f R → FibHyp R f F a gs →
      FibOK R f F a gs (fib (f, F, (a, gs))))
    {f : CallSt} (hf : Pre f R) {F : List FVec} (hF : MidOK R f F) :
    SplitOK R f ([idL (cmOf f)], quotCall f F, quotCall f F) q1Of (f1Of fib) ∧
      SplitW R f ([idL (cmOf f)], quotCall f F, quotCall f F) q1Of (f1Of fib) 1 1 ∧
      ([idL (cmOf f)], quotCall f F, quotCall f F).1.length = 1 ∧
      1 ≤ mOf (q1Of (f, ([idL (cmOf f)], quotCall f F, quotCall f F), 0)) ∧
      mOf (q1Of (f, ([idL (cmOf f)], quotCall f F, quotCall f F), 0)) < mOf f := by
  have hS := hF.toSubOK
  have hq := pre_quotCall hf hS
  have hm : cmOf f = R.m := hf.m_eq
  have := fact_prime hf
  have hp : Fact R.p.Prime := ⟨hf.prime⟩
  have hPF : Module.finrank (ZMod R.p) (f.1.Psp (decFp R.p)) ≤
      Module.finrank (ZMod R.p) (spanZ R f F) := Submodule.finrank_mono hS.P_le
  have hFN : Module.finrank (ZMod R.p) (spanZ R f F) ≤
      Module.finrank (ZMod R.p) (f.1.Nsp (decFp R.p)) := Submodule.finrank_mono hS.le_N
  have hmf := mOf_eq' hf
  have hmq := mOf_quotCall (F := F) hf
  have hid : ∀ r, PermRep R.m (idL (cmOf f)) r → r = 1 := fun r hr => by
    rw [hm] at hr; exact hr.unique permRep_idL
  have hj0 : ∀ j < ([idL (cmOf f)] : List (List ℕ)).length,
      ([idL (cmOf f)] : List (List ℕ)).getD j [] = idL (cmOf f) := fun j hj => by
    simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; rfl
  have hfib' : ∀ a gs, Post (quotCall f F) R (some (a, gs)) →
      FibOK R f F a gs (f1Of fib (f, ([idL (cmOf f)], quotCall f F, quotCall f F), 0, (a, gs))) :=
    fun a gs hpost => hfib R f F a gs hf (fibHyp_of_post_quotCall hf hS hpost)
  refine ⟨⟨by simp, le_rfl, fun j hj => ⟨1, ?_, one_mem _⟩,
    fun g hg => ⟨0, by simp, 1, ?_, by simpa [q1Of] using hg⟩, fun j hj => ⟨hq, rfl, ?_⟩,
    fun j hj a gs hpost => ?_⟩, ⟨fun _ _ => rfl, ?_, fun j hj a gs hpost => ?_,
      fun j hj => ⟨by simp [q1Of], by simp [q1Of]⟩, fun j hj a gs hpost => ?_⟩, by simp, ?_, ?_⟩
  · rw [hj0 j hj, hm]; exact permRep_idL
  · rw [hm]; exact permRep_idL
  · intro r hr h _ hrh
    rw [hj0 j hj, hid r hr, one_mul] at *
    exact tr_subset_quotCall hf hS hrh
  · have hfo := hfib' a gs hpost
    simp only [f1Of, cPOf] at hfo ⊢
    refine ⟨hfo.pre, hfo.grp_eq, fun r a' hr ha' => ?_⟩
    rw [hj0 j hj] at hr
    rw [hid r hr, one_mul, hfo.tr_eq a' ha']
  · show mOf (quotCall f F) ≤ mOf f
    rw [hmq, hmf]; omega
  · have hfo := hfib' a gs hpost
    simp only [f1Of, q1Of, cPOf] at hfo ⊢
    rw [hfo.m_eq, hmq, hmf]; omega
  · have hfo := hfib' a gs hpost
    simp only [f1Of, cPOf] at hfo ⊢
    rw [hfo.b_eq, hfo.v_eq]; simp
  · show 1 ≤ mOf (quotCall f F)
    rw [hmq]; have := hF.lt_N; omega
  · show mOf (quotCall f F) < mOf f
    rw [hmq, hmf]; have := hF.lt_P; omega

/-- **Step R1 of `rewrite:common-algorithm`**, reduced to `flag_find` and `fibre_call`: the
statement of `GroupIso.Deg2.Alg.step_flag`. -/
theorem step_flag' (r : ℕ) (hr : 2 ≤ r) : ∃ (flag : CallSt → Option Plan × CallSt) (q : QAlg)
    (fa : FAlg),
    ComputableInPolyTime flag encCallSt (encPair (encOption encPlan) encCallSt) ∧
    ComputableInPolyTime q encQIn encCallSt ∧ ComputableInPolyTime fa encFIn encCallSt ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 1 ≤ mOf f →
      (∀ pl, (flag f).1 = some pl → SplitOK R f pl q fa ∧ SplitW R f pl q fa 1 1 ∧
        pl.1.length = 1 ∧ 1 ≤ mOf (q (f, pl, 0)) ∧ mOf (q (f, pl, 0)) < mOf f) ∧
      ((flag f).1 = none → FlagSingle R f (flag f).2) := by
  obtain ⟨find, hfind_pt, hfind⟩ := flag_find r hr
  obtain ⟨fib, hfib_pt, hfib⟩ := fibre_call
  refine ⟨flagOf find, q1Of, f1Of fib, flagOf_polyTime hfind_pt, q1Of_polyTime,
    f1Of_polyTime hfib_pt, fun R hR hB f hf hm => ⟨fun pl hpl => ?_, fun hnone => ?_⟩⟩
  · obtain ⟨hsome, -⟩ := hfind R hR hB f hf hm
    unfold flagOf at hpl
    cases hF : (find f).1 with
    | none => rw [hF] at hpl; simp at hpl
    | some F =>
      rw [hF] at hpl
      simp only [Option.elim_some, Option.some.injEq] at hpl
      subst hpl
      exact flag_split hfib hf (hsome F hF)
  · obtain ⟨-, hnone'⟩ := hfind R hR hB f hf hm
    unfold flagOf at hnone ⊢
    cases hF : (find f).1 with
    | none => exact hnone' hF
    | some F => rw [hF] at hnone; simp at hnone

end GroupIso.Deg2.Alg2
