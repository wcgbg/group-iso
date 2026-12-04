import GroupIso.ThreeTensor.TTI2.Deep.T.T23Poly
import GroupIso.ThreeTensor.TTI2.Deep.T.T3Poly
import GroupIso.ThreeTensor.TTI2.Deep.T.T2Poly

/-!
# Steps T2 and T3

Steps T2 and T3 of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`; `tensor:ordinary-tuples`,
`tensor:ordinary-field-maps`, `tensor:ordinary-kernel-reduction`, `tensor:tensor-details`), on an input of the
tensor reductions with `dim A₁` least on which Step T0 found the same type:

* **Step T2, the test** (`t2_test`, proved in `TTI2/Deep/T/T2Alg.lean` and `T2Poly.lean`): for
  every triple `S` of vectors of `A₁`, decide whether `𝓑_S` has the required field quotient
  (`Passes`, `tensor:T2`).
* **Step T2, a failing tuple** (`t23With`, proved): if some triple with a nonzero entry fails the
  test for `T`, match it (`cosT2`, `TTI2/Deep/T/T23Cos.lean`): at most `p^{3 dim A₁}` cosets of the
  stabilizer `K` of the triple and its contractions, `|K| ≤ |H|/2` on the original spaces, charged
  as a same-type tuple choice (`TupleCharge`).
* **Step T3** (`t3_step`, proved in `TTI2/Deep/T/T3Step.lean` from the sub-step `t3b_step`, Step
  T3(b)): if every triple with a nonzero entry passes the test for `T`, the kernel of the
  field-value map decides between Step T3(a) (one coset), Step T3(b) (a complete answer) and Step
  T3(c) (continue at Step T4).

Arrangement: the paper rejects when a failing tuple exists for exactly one tensor and otherwise
matches a failing source tuple. Here a failing tuple of `T` is matched whether or not `T'` has
one (if no transporter exists the cosets still cover it), and the rejection for a failing tuple of
`T'` alone is left to Step T3; the outcomes and their charges are those of the paper. Only triples
with a nonzero entry are tested: the zero triple generates `𝓑 = 𝔽` and passes ("For the empty
tuple these are `𝔽` and `A`", `tensor:T2-proof`).

* `t23With alg2 tst t3`: the steps; `t23With_ok`: they meet `T23OK` when `tst` and `t3` meet
  their specifications.
* `t23_exists`: the polynomial-time algorithm of Steps T2 and T3.
-/

namespace GroupIso.W14T23

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (TCore encTCore CoreOK contr marks vzB)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)

/-- The encoding of triples of listed vectors. -/
noncomputable abbrev encTr : FVec × FVec × FVec ↪ List Bool :=
  encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)

/-! ### The sub-steps -/

/-- **The test of Step T2** (`tensor:T2`, the computation of the field quotient in
`tensor:field-quotient-alternative`(i), proof of `tensor:field-quotient-alternative`, through
`struct:algebra`, `prelim:algebra-structures`; used in the proof of `tensor:ordinary-tuples`). For
every threshold constant `C ≥ lcC1` there is a polynomial-time test `tst` such that on every input
of the tensor reductions on which Step T0 found the same type, for every triple `S` of listed
vectors of `A₁`, `tst (g, S)` decides whether the triple passes: whether
`𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` (`𝔽 = End_D(A₂)`, `O(v) = ι^{-1} C_v(T)`, `ι` the recorded pairing) has a
field quotient whose kernel annihilates a subspace of `𝔽`-dimension at least `a - r`
(`Passes`).

Proved (`W15T23.t2Tst`, `TTI2/Deep/T/T2Alg.lean`, `T2Quot.lean`, `T2Poly.lean`): `𝔽` is the
commutant of the transposed blocks of the listed lifts of generators of `D`, the operators `O(v)`
are `(Nᵀ)^{-1} C_vᵀ`, a basis of `𝓑_S` is computed by closure under products, and the matrix
factors of `𝓑_S / rad 𝓑_S` by `struct:algebra` (`Cited.ron90_quotient`); the field quotients of
`𝓑_S` are the factors with `a_j = 1` (a ring map to a field kills the radical and factors through
one factor of size one), and for each the annihilator of its kernel is found by linear equations
(`tensor:field-quotient-alternative`). -/
theorem t2_test : ∀ C ≥ GroupIso.W9Deep.lcC1, ∃ tst : CallSt × (FVec × FVec × FVec) → Bool,
    ComputableInPolyTime tst (encPair encCallSt encTr) encBool ∧
    ∀ (R : TRoot) (g : CallSt) (S : FVec × FVec × FVec), TIn R C g → sameType C g.1 ≠ none →
      ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
        (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ →
        (tst (g, S) = true ↔ Passes g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S)) := by
  intro C hC
  exact ⟨GroupIso.W15T23.t2Tst C, GroupIso.W15T23.t2Tst_polyTime hC,
    fun R g S hT hs inst ρ hρ => @GroupIso.W15T23.t2Tst_spec C hC R g S hT hs inst ρ hρ⟩

/-- **Step T3 with Step T4 after Step T3(c)** (`tensor:tensor-reductions`;
`tensor:ordinary-field-maps`, `tensor:T3-proof`, and `tensor:ordinary-kernel-reduction`, `tensor:tensor-details`).
For every threshold constant `C ≥ lcC1` and every polynomial-time algorithm `alg2` of
`transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`) there is a polynomial-time algorithm `t3`
such that on every input of the tensor reductions with nonzero tensors, `dim A₁` least and the
same type (Step T0), on which every triple of vectors of `A₁` with a nonzero entry passes the test
of Step T2 for `T`:

* an outcome `t3 g = some o` is correct (`CoreOK`) and is a complete answer (rejection, Step
  T3(b)) or at most one coset (Step T3(a));
* `t3 g = none` (Step T3(c), continue at Step T4) only when every contraction of either tensor has
  rank at most `dim A₂ / 32` (`(tensor:T3-zero-rank)`, `tensor:ordinary-field-maps`).

Proved (`TTI2/Deep/T/T3Step.lean`, `t3With`) with the kernel `W = ker λ_T` read off the ranks,
`W = {v : 32 rank C_v(T) ≤ dim A₂}`: Step T3(c) when `W = A₁` (rejection unless `W' = A₁`), Step
T3(a) by `transport:frames` when `0 < ⟨W⟩ < A₁`, and Step T3(b) from the sub-step `t3b_step`
otherwise. -/
theorem t3_step : ∀ C ≥ GroupIso.W9Deep.lcC1, ∀ (C₀ : ℕ) (alg2 : EvalQTMTInst → TransOut),
    ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut →
    (∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∃ t3 : CallSt → Option TCore,
      ComputableInPolyTime t3 encCallSt (encOption encTCore) ∧
      ∀ (R : TRoot) (g : CallSt), TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
        decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
        sameType C g.1 ≠ none →
        (∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
          ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
            (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S) →
        (∀ o, t3 g = some o → CoreOK R g o ∧ (o.1 ≠ none ∨ o.2.1.length ≤ 1)) ∧
        (t3 g = none → ∀ a : Fin (g.1.d 0) → ZMod (pOf g),
          32 * (contr g.1.d a (dT g)).rank ≤ g.1.d 1 ∧ 32 * (contr g.1.d a (dT' g)).rank ≤ g.1.d 1) := by
  intro C hC C₀ alg2 hpt halg
  obtain ⟨t3b, hP, h⟩ := t3b_step C hC C₀ alg2 hpt halg
  exact ⟨t3With t3b, t3With_polyTime hP, fun R g hT h01 h02 hx hy hs hall =>
    t3With_ok (fun g => h R g) g hT h01 h02 hx hy hs hall⟩

/-! ### The algorithm -/

/-- A triple has an entry that is not zero. -/
noncomputable def nzTr (p : ℕ) (S : FVec × FVec × FVec) : Bool :=
  !(vzB p S.1 && vzB p S.2.1 && vzB p S.2.2)

/-- The first listed triple with a nonzero entry failing the test for `T`. -/
noncomputable def failTr (tst : CallSt × (FVec × FVec × FVec) → Bool) (g : CallSt) :
    Option (FVec × FVec × FVec) :=
  (triples g.1).find? fun S => nzTr g.1.field.p S && !tst (g, S)

/-- **Steps T2 and T3** (`tensor:tensor-reductions`): the cosets of the first failing triple
(`cosT2`), otherwise Step T3 (`t3`). -/
noncomputable def t23With (alg2 : EvalQTMTInst → TransOut) (tst : CallSt × (FVec × FVec × FVec) → Bool)
    (t3 : CallSt → Option TCore) (g : CallSt) : Option TCore :=
  (failTr tst g).elim (t3 g) fun S => some (cosT2 alg2 g.1 S)

/-! ### Correctness -/

theorem mem_extendVecs {p b : ℕ} {acc : List FVec} {w : FVec}
    (h : w ∈ GroupIso.GroupIsoSec.ModAlg.extendVecs p b acc) : ∃ v ∈ acc, ∃ c, [c] :: v = w := by
  unfold GroupIso.GroupIsoSec.ModAlg.extendVecs at h
  have := List.mem_of_mem_take h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at this
  obtain ⟨v, hv, c, -, rfl⟩ := this
  exact ⟨v, hv, c, rfl⟩

theorem length_of_mem_allVecs {p a b : ℕ} {w : FVec}
    (h : w ∈ GroupIso.GroupIsoSec.ModAlg.allVecs p a b) : w.length = a := by
  unfold GroupIso.GroupIsoSec.ModAlg.allVecs at h
  induction a generalizing w with
  | zero => simp at h; simp [h]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    obtain ⟨v, hv, c, rfl⟩ := mem_extendVecs h
    simp [ih hv]

theorem nzTr_iff {p n : ℕ} {S : FVec × FVec × FVec} (h1 : S.1.length = n) (h2 : S.2.1.length = n)
    (h3 : S.2.2.length = n) : nzTr p S = true ↔ ∃ i, decTr p n S i ≠ 0 := by
  simp only [nzTr, Bool.not_eq_true', Bool.and_eq_false_iff]
  rw [Bool.eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, Ne, Ne, Ne,
    GroupIso.W11DeepT.vzB_iff h1, GroupIso.W11DeepT.vzB_iff h2, GroupIso.W11DeepT.vzB_iff h3]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

theorem length_of_mem_triples {I : QTMTInst} {S : FVec × FVec × FVec} (h : S ∈ triples I) :
    S.1.length = I.d 0 ∧ S.2.1.length = I.d 0 ∧ S.2.2.length = I.d 0 := by
  simp only [triples, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨length_of_mem_allVecs ha, length_of_mem_allVecs hb, length_of_mem_allVecs hc⟩

variable {R : TRoot} {C : ℕ}

/-- **Steps T2 and T3 meet `T23OK`** when the test meets `t2_test` and Step T3 meets `t3_step`. -/
theorem t23With_ok {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {tst : CallSt × (FVec × FVec × FVec) → Bool}
    (htst : ∀ (g : CallSt) (S : FVec × FVec × FVec), TIn R C g → sameType C g.1 ≠ none →
      ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
        (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ →
        (tst (g, S) = true ↔ Passes g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S)))
    {t3 : CallSt → Option TCore}
    (ht3 : ∀ (g : CallSt), TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
        decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
        sameType C g.1 ≠ none →
        (∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
          ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
            (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S) →
        (∀ o, t3 g = some o → CoreOK R g o ∧ (o.1 ≠ none ∨ o.2.1.length ≤ 1)) ∧
        (t3 g = none → ∀ a : Fin (g.1.d 0) → ZMod (pOf g),
          32 * (contr g.1.d a (dT g)).rank ≤ g.1.d 1 ∧ 32 * (contr g.1.d a (dT' g)).rank ≤ g.1.d 1)) :
    T23OK R C (t23With alg2 tst t3) := by
  intro g hT h01 h02 hx hy hs
  have : Fact (pOf g).Prime := ⟨hT.tinv.ok.1.1⟩
  have hnf := GroupIso.W11DeepT.noFixed_of_irred (hT.irr 0 (by norm_num))
    (GroupIso.W12Glue.two_le_of_largeCl hT.tinv (hT.pos 0 (by norm_num))
      (hT.exit 0 (by norm_num)))
  have hfac := GroupIso.W12Glue.argFactor_of_all hT.fac
  unfold t23With
  rcases e : failTr tst g with _ | S
  · -- every triple with a nonzero entry passes
    have hall : ∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
        ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
          (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S := by
      intro S hS _ ρ hρ
      have hb : g.1.field.p ^ g.1.d 0 ≤ g.1.budget :=
        GroupIso.W4Deep.pd_le_budget hT.tinv (by norm_num)
      obtain ⟨L, hL, h1, h2, h3⟩ := triples_complete hb (S 0) (S 1) (S 2)
      have hdec : decTr (pOf g) (g.1.d 0) L = S := by
        funext i
        fin_cases i
        · exact h1
        · exact h2
        · exact h3
      have hlen := length_of_mem_triples hL
      have hnz : nzTr g.1.field.p L = true :=
        (nzTr_iff hlen.1 hlen.2.1 hlen.2.2).2 (by rw [hdec]; exact hS)
      have hnot := List.find?_eq_none.1 e L hL
      simp only [hnz, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hnot
      have := (htst g L hT hs ρ hρ).1 (by simpa using hnot)
      rwa [hdec] at this
    obtain ⟨h1, h2⟩ := ht3 g hT h01 h02 hx hy hs hall
    refine ⟨fun o ho => ?_, h2⟩
    obtain ⟨hok, hc⟩ := h1 o ho
    refine ⟨hok, ?_⟩
    rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  · -- a failing triple
    have hS := List.find?_some e
    have hSm := List.mem_of_find?_eq_some e
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hS
    have hlen := length_of_mem_triples hSm
    have hnz := (nzTr_iff hlen.1 hlen.2.1 hlen.2.2).1 hS.1
    obtain ⟨hok, hstab⟩ := cosT2_spec C₀ halg hT.tinv hT.ord hnf hfac hnz
    refine ⟨fun o ho => ?_, fun ho => by simp at ho⟩
    simp only [Option.elim, Option.some.injEq] at ho
    subst ho
    refine ⟨hok, Or.inr (Or.inr ⟨rfl, cosT2_len _ _ _, decTr (pOf g) (g.1.d 0) S,
      fun ρ hρ => ⟨fun hp => ?_, hstab ρ hρ⟩⟩)⟩
    have := (htst g S hT hs ρ hρ).2 hp
    rw [hS.2] at this
    exact Bool.false_ne_true this

/-! ### Polynomial time -/

theorem nzTr_polyTime : ComputableInPolyTime (fun z : ℕ × (FVec × FVec × FVec) => nzTr z.1 z.2)
    (encPair encUnary encTr) encBool := by
  have hv := GroupIso.W11DeepT.vzB_polyTime
  unfold nzTr
  polytime

theorem failTr_polyTime {tst : CallSt × (FVec × FVec × FVec) → Bool}
    (htst : ComputableInPolyTime tst (encPair encCallSt encTr) encBool) :
    ComputableInPolyTime (failTr tst) encCallSt (encOption encTr) := by
  have hp : ComputableInPolyTime (fun g : CallSt => g.1.field.p) encCallSt encUnary :=
    GroupIso.W9Deep.qp_polyTime.comp (fst _ _)
  have hn := nzTr_polyTime.comp (g := fun q : CallSt × (FVec × FVec × FVec) => (q.1.1.field.p, q.2))
    ((hp.comp (fst _ _)).prod (snd _ _))
  have ht : ComputableInPolyTime
      (fun q : CallSt × (FVec × FVec × FVec) => nzTr q.1.1.field.p q.2 && !tst (q.1, q.2))
      (encPair encCallSt encTr) encBool := by
    have ht' := htst.comp (g := fun q : CallSt × (FVec × FVec × FVec) => (q.1, q.2))
      ((fst _ _).prod (snd _ _))
    polytime
  unfold failTr
  exact findWith (test := fun q : CallSt × (FVec × FVec × FVec) => nzTr q.1.1.field.p q.2 && !tst (q.1, q.2))
    (par := fun g => g) (list := fun g => triples g.1) ht id'
    (triples_polyTime.comp (fst _ _))

theorem t23With_polyTime {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {tst : CallSt × (FVec × FVec × FVec) → Bool}
    (htst : ComputableInPolyTime tst (encPair encCallSt encTr) encBool)
    {t3 : CallSt → Option TCore} (ht3 : ComputableInPolyTime t3 encCallSt (encOption encTCore)) :
    ComputableInPolyTime (t23With alg2 tst t3) encCallSt (encOption encTCore) := by
  have hc := cosT2_polyTime halg2
  unfold t23With
  exact optionElimWithInput (value := failTr tst) (fallback := t3)
    (body := fun g S => some (cosT2 alg2 g.1 S)) (failTr_polyTime htst) ht3
    ((optionSome _).comp (hc.comp (g := fun q : CallSt × (FVec × FVec × FVec) => (q.1.1, q.2))
      (((fst _ _).comp (fst _ _)).prod (snd _ _))))

/-! ### The theorem -/

/-- **Steps T2 and T3** (`tensor:tensor-reductions`; `tensor:ordinary-tuples`, `tensor:ordinary-field-maps`,
`tensor:ordinary-kernel-reduction`, `tensor:tensor-details`). For every threshold constant `C ≥ lcC1` and every
polynomial-time algorithm `alg2` of `transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`,
threshold `C₀`), there is a polynomial-time algorithm `t23` of Steps T2 and T3 meeting `T23OK`:
on every input of the tensor reductions with nonzero tensors, `dim A₁` least and the same type,
its outcomes are correct and carry their charges (a same-type tuple choice, a complete answer, or
at most one coset), and it continues at Step T4 only under the rank bound `32 rank ≤ dim A₂`.

Proved from the test `t2_test`, the cosets of a failing triple (`cosT2_spec`, proved) and Step T3
(`t3_step`). -/
theorem t23_exists : ∀ C ≥ GroupIso.W9Deep.lcC1, ∀ (C₀ : ℕ) (alg2 : EvalQTMTInst → TransOut),
    ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut →
    (∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∃ t23 : CallSt → Option TCore,
      ComputableInPolyTime t23 encCallSt (encOption encTCore) ∧ ∀ R : TRoot, T23OK R C t23 := by
  intro C hC C₀ alg2 hpt halg
  obtain ⟨tst, htstP, htst⟩ := t2_test C hC
  obtain ⟨t3, ht3P, ht3⟩ := t3_step C hC C₀ alg2 hpt halg
  exact ⟨t23With alg2 tst t3, t23With_polyTime hpt htstP ht3P, fun R =>
    t23With_ok halg (fun g S hT hs => htst R g S hT hs) (fun g => ht3 R g)⟩

end GroupIso.W14T23
