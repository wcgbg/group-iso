import GroupIso.MTC.Leaves.SemisimpleStep
import GroupIso.MTC.Leaves.W8ClOdd.Core
import GroupIso.MTC.Leaves.W8ClOdd.Bound
import GroupIso.MTC.Alg.W6.Norm

/-!
# The odd-characteristic semisimple step, assembled

For `GroupIso.W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`, with the reduction of `sec:matrix-tuple-congruence`): over the
presented prime field `F_p`, `p` odd, with a unary budget `≥ p^n`,

1. compute the quotient map `π : F → ∏_j Mat(a_j, K_j)` by `struct:algebra`
   (`GroupIso.Cited.ron90_quotient`, `lem:semisimple-quotient`; "use the same matrix factors", `linear:represented-algebra-outputs`);
2. compute the involution in these coordinates (`toStarQ`) and pad the instance with the budget
   `b = budget²` (`padQ`), which is at least `|K_j|^{a_j} = p^{a_j [K_j : F_p]}` by the factor
   bound `a_j [K_j : F_p] ≤ 2n` (`factor_bound`, `linear:represented-algebra-outputs`);
3. solve on the orbits of the involution (`oddCore`: the fixed factors by `starq_fixed_odd`, the
   exchanged pairs by `starq_pair_g`, `linear:represented-algebra-outputs`);
4. lift the answers to `F` (`liftT`, `lem:semisimple-quotient`).

* `oddSSQ`, `oddSSQ_polyTime`, `oddSSQ_spec`: the algorithm, its running time and its
  correctness, modulo the algorithms for the fixed factors and the pairs.
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC GroupIso.MTC.Leaves GroupIso.W7MTC GroupIso.W6MTC Turing.MultiTapeTM
  ComputableInPolyTime

/-! ### The semisimple step with a padded instance -/

/-- `ssqStep`, with the instance in coordinates padded by the budget `z.2`. -/
def stepB (core : StarQInst → StarQOut) (z : (SSQInst × AlgInst.QuotOut) × ℕ) : SSQOut :=
  ssqStep (fun y => core (padQ y z.2)) z.1

theorem stepB_polyTime {core : StarQInst → StarQOut}
    (hcore : ComputableInPolyTime core StarQInst.enc StarQInst.encOut) :
    ComputableInPolyTime (stepB core) (encPair (encPair SSQInst.enc AlgInst.encQuotOut) encUnary)
      SSQInst.encOut := by
  have ht : ComputableInPolyTime (fun xQ : SSQInst × AlgInst.QuotOut =>
      (SSQInst.equivTuple xQ.1, xQ.2)) (encPair SSQInst.enc AlgInst.encQuotOut) encSQ := by
    have h1 : ComputableInPolyTime SSQInst.equivTuple SSQInst.enc
        (encPair encField (encPair encUnary (encPair (encList encFMat)
          (encPair (encList encFPair) encFPair)))) :=
      ComputableInPolyTime.of_eq fun _ => by rw [SSQInst.enc, encOfEquiv_apply]
    exact (h1.comp (fst _ _)).prod (snd _ _)
  have hs : ComputableInPolyTime StarQInst.equivTuple.symm StarQInst.encTuple StarQInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [StarQInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hy : ComputableInPolyTime (fun xQ : SSQInst × AlgInst.QuotOut => toStarQ xQ.1 xQ.2)
      (encPair SSQInst.enc AlgInst.encQuotOut) StarQInst.enc :=
    hs.comp (toStarQTuple_polyTime.comp ht)
  have hpad := padQ_polyTime.comp
    (g := fun z : (SSQInst × AlgInst.QuotOut) × ℕ => (toStarQ z.1.1 z.1.2, z.2))
    ((hy.comp (fst _ _)).prod (snd _ _))
  have hout := hcore.comp hpad
  have hlift0 : ComputableInPolyTime (fun z : (SSQInst × AlgInst.QuotOut) × List FMat =>
      liftT z.1.1.field z.1.1.n z.1.1.basis z.1.2 z.2)
      (encPair (encPair SSQInst.enc AlgInst.encQuotOut) (encList encFMat)) encFPair := by
    have hg : ComputableInPolyTime (fun z : (SSQInst.Tuple × AlgInst.QuotOut) × List FMat =>
        ((z.1.1.1, z.1.1.2.1, z.1.1.2.2.2.1), z.1.2, z.2)) (encPair encSQ (encList encFMat))
        (encPair encFNBs (encPair AlgInst.encQuotOut (encList encFMat))) := by fun_prop
    have h2 := liftT_polyTime.comp (g := fun z : (SSQInst.Tuple × AlgInst.QuotOut) × List FMat =>
      ((z.1.1.1, z.1.1.2.1, z.1.1.2.2.2.1), z.1.2, z.2)) hg
    exact h2.comp (g := fun z : (SSQInst × AlgInst.QuotOut) × List FMat =>
      ((SSQInst.equivTuple z.1.1, z.1.2), z.2)) ((ht.comp (fst _ _)).prod (snd _ _))
  have hlift := hlift0.comp (g := fun z : ((SSQInst × AlgInst.QuotOut) × ℕ) × List FMat =>
    (z.1.1, z.2))
    (((fst (encPair SSQInst.enc AlgInst.encQuotOut) encUnary).comp
      (fst (encPair (encPair SSQInst.enc AlgInst.encQuotOut) encUnary) (encList encFMat))).prod
      (snd (encPair (encPair SSQInst.enc AlgInst.encQuotOut) encUnary) (encList encFMat)))
  have h1 := optionMapWithInput (f := fun (z : (SSQInst × AlgInst.QuotOut) × ℕ) w =>
    liftT z.1.1.field z.1.1.n z.1.1.basis z.1.2 w) ((fst _ _).comp hout) hlift
  have h2 := mapWithInput (f := fun (z : (SSQInst × AlgInst.QuotOut) × ℕ) w =>
    liftT z.1.1.field z.1.1.n z.1.1.basis z.1.2 w) ((snd _ _).comp hout) hlift
  exact h1.prod h2

/-! ### The algorithm -/

/-- **The odd-characteristic semisimple step**: the quotient map by `quot` (`struct:algebra`),
the computation in coordinates by `core` on the instance padded with `budget²`, and the lift to
`F`. -/
def oddSSQ (quot : AlgInst → AlgInst.QuotOut) (core : StarQInst → StarQOut) (x : NormInst) :
    SSQOut :=
  stepB core ((x.toSSQ, quot (toAlgInst x.toSSQ)), x.budget * x.budget)

theorem toSSQ_polyTime : ComputableInPolyTime NormInst.toSSQ NormInst.enc SSQInst.enc := by
  have hT : ComputableInPolyTime NormInst.equivTuple NormInst.enc NormInst.encTuple :=
    ComputableInPolyTime.of_eq fun _ => by rw [NormInst.enc, encOfEquiv_apply]
  have hs : ComputableInPolyTime SSQInst.equivTuple.symm
      (encPair encField (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFPair) encFPair)))) SSQInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [SSQInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hd : ComputableInPolyTime (fun t : NormInst.Tuple =>
      ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1) : SSQInst.Tuple)) NormInst.encTuple
      (encPair encField (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFPair) encFPair)))) := by
    fun_prop
  have e : NormInst.toSSQ = fun x => SSQInst.equivTuple.symm
      ((NormInst.equivTuple x).1, (NormInst.equivTuple x).2.1, (NormInst.equivTuple x).2.2.1,
        (NormInst.equivTuple x).2.2.2.1, (NormInst.equivTuple x).2.2.2.2.1) := funext fun _ => rfl
  rw [e]
  exact hs.comp (hd.comp hT)

theorem budget_polyTime : ComputableInPolyTime (fun x : NormInst => x.budget * x.budget)
    NormInst.enc encUnary := by
  have hT : ComputableInPolyTime NormInst.equivTuple NormInst.enc NormInst.encTuple :=
    ComputableInPolyTime.of_eq fun _ => by rw [NormInst.enc, encOfEquiv_apply]
  have hb : ComputableInPolyTime (fun t : NormInst.Tuple => t.2.2.2.2.2 * t.2.2.2.2.2)
      NormInst.encTuple encUnary := by
    polytime
  exact hb.comp hT

theorem oddSSQ_polyTime {quot : AlgInst → AlgInst.QuotOut} {core : StarQInst → StarQOut}
    (hquot : ComputableInPolyTime quot AlgInst.enc AlgInst.encQuotOut)
    (hcore : ComputableInPolyTime core StarQInst.enc StarQInst.encOut) :
    ComputableInPolyTime (oddSSQ quot core) NormInst.enc SSQInst.encOut :=
  (stepB_polyTime hcore).comp
    (g := fun x : NormInst => ((x.toSSQ, quot (toAlgInst x.toSSQ)), x.budget * x.budget))
    ((toSSQ_polyTime.prod (hquot.comp (toAlgInst_polyTime.comp toSSQ_polyTime))).prod
      budget_polyTime)

/-! ### Correctness -/

theorem length_starsOf (F : FieldPres) (n : ℕ) (basis : List FPair) (Q : AlgInst.QuotOut) :
    (starsOf F n basis Q).length = basis.length * F.deg := by
  simp [starsOf, List.length_flatMap, List.sum_replicate, List.map_const']

/-- **Correctness of the odd-characteristic semisimple step**, from the specifications of the
quotient map (`struct:algebra`), of the fixed factors (`starq_fixed_odd`) and of the exchanged
pairs (`starq_pair_g`). -/
theorem oddSSQ_spec {quot : AlgInst → AlgInst.QuotOut}
    {fA : StarQInst × ℕ → StarQOut} {pA : StarQInst × ℕ × ℕ → StarQOut}
    (hquot : ∀ I : AlgInst, I.Valid → I.QuotSpec (quot I))
    (hfS : ∀ x j, SValid x → x.p ≠ 2 → ∀ hj : j < x.Q.t,
      x.p ^ (x.Q.a ⟨j, hj⟩ * (x.Q.field x.p ⟨j, hj⟩).deg) ≤ x.gens.length →
      (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) →
      OrbSpec x [j] (fA (x, j)))
    (hpS : ∀ x j j', SValid x → ∀ (hj : j < x.Q.t) (hj' : j' < x.Q.t), j ≠ j' →
      (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) →
      OrbSpec x [j, j'] (pA (x, j, j')))
    {x : NormInst} (hF : x.field.Valid) (hp2 : x.field.p ≠ 2) (hdeg : x.field.deg = 1)
    (hv : x.toSSQ.ValidOver x.field.dec x.field.p x.field.deg)
    (hb : x.field.p ^ x.n ≤ x.budget) :
    x.toSSQ.SpecOver x.field.dec (oddSSQ quot (oddCore fA pA) x) := by
  have hQ : QuotOK x.toSSQ (quot (toAlgInst x.toSSQ)) :=
    quotOK_of_quotSpec hF hv (hquot _ (toAlgInst_valid hF hv))
  refine ssqStep_spec_g x.toSSQ _ hF hv hQ fun hy => ?_
  refine oddCore_spec hfS hpS hy hp2 ?_ fun j => ?_
  · change (starsOf x.field x.n x.basis _).length ≤ (quot (toAlgInst x.toSSQ)).2.2.length
    rw [length_starsOf, hQ.2.2.2.1]
    rfl
  · have hj := factor_bound (x := x.toSSQ) hF hdeg hQ j
    calc x.field.p ^ ((quot (toAlgInst x.toSSQ)).a j *
          ((quot (toAlgInst x.toSSQ)).field x.field.p j).deg)
        ≤ x.field.p ^ (2 * x.n) := Nat.pow_le_pow_right hF.prime.pos hj
      _ = x.field.p ^ x.n * x.field.p ^ x.n := by rw [two_mul, pow_add]
      _ ≤ x.budget * x.budget := Nat.mul_le_mul hb hb

end GroupIso.W8ClOdd
