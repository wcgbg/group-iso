import GroupIso.F2RepAlg.SSQ
import GroupIso.MTC.Leaves.W8ClOdd.Step

/-!
# The odd-characteristic semisimple step for an arbitrary `*`-stable subalgebra

`linear:represented-algebra-outputs` (the factor bound `a [K : F_p] ≤ 2m`), for the represented
algebras of `linear:represented-algebra-outputs`: the statements `W8ClOdd.factor_bound` and `W8ClOdd.oddSSQ_spec`
restated for an instance whose basis spans an arbitrary `*`-stable unital subalgebra
`F ≤ M(n, p) × M(n, p)` (`GValid`). The proofs are those of `MTC/Leaves/W8ClOdd/Bound.lean` and
`Step.lean`: the factor bound uses only that `F` lies in `E`, which carries the faithful
representation of dimension `2n` (Cayley–Hamilton, `W8ClOdd.exists_aeval_E`).

* `factor_boundG`: every matrix factor `Mat(a_j, K_j)` of `F/J` satisfies `a_j [K_j : F_p] ≤ 2n`.
* `oddSSQ_specG`: correctness of `W8ClOdd.oddSSQ` relative to `F`.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Leaves GroupIso.W7MTC GroupIso.W6MTC GroupIso.W8ClOdd
  GroupIso.FqLA Polynomial

section Factor

variable {x : SSQInst} {F : Subalgebra x.field.K (E x.n x.field.K)} {Q : AlgInst.QuotOut}
  {π : E x.n x.field.K →+ Q.Target x.field.p}

/-- An additive map that is multiplicative on `F` commutes with sums `Σ c_i g^i` on `F`, in
each component. -/
theorem map_sum_powG (hπ1 : π 1 = 1)
    (hπmul : ∀ y ∈ F, ∀ z ∈ F, π (y * z) = π y * π z)
    {g : E x.n x.field.K} (hg : g ∈ F) (j : Fin Q.t) (d : ℕ) (c : ℕ → ℕ) :
    π (∑ i ∈ Finset.range d, c i • g ^ i) j = ∑ i ∈ Finset.range d, c i • (π g j) ^ i := by
  have hpow : ∀ i : ℕ, π (g ^ i) = π g ^ i := fun i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, hπ1]
    | succ i ih => rw [pow_succ, pow_succ, hπmul _ (pow_mem hg i) _ hg, ih]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, hpow, Pi.smul_apply, Pi.pow_apply]

/-- **The factor bound** (`linear:represented-algebra-outputs`): over a presented field of degree one,
every matrix factor `Mat(a_j, K_j)` of `F/J` satisfies `a_j [K_j : F_p] ≤ 2n`. -/
theorem factor_boundG (hF : x.field.Valid) (hdeg : x.field.deg = 1) (hQ : QuotOKG x F Q)
    (j : Fin Q.t) : Q.a j * (Q.field x.field.p j).deg ≤ 2 * x.n := by
  obtain ⟨-, hQa, hQfield, -, -, π, -, hπ1, hπmul, hπsurj, -⟩ := hQ
  have := Fact.mk hF.prime
  have := Fact.mk (hQfield j).prime
  have := Fact.mk (hQfield j).irreducible
  obtain ⟨γ, hγ⟩ := exists_minpoly_natDegree (hQfield j) (hQa j)
  obtain ⟨g, hgF, hg⟩ := hπsurj (Pi.single j γ)
  obtain ⟨P, hPm, hPd, hP⟩ := exists_aeval_E hF hdeg x.n g
  have hP' : aeval g P = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).val • g ^ i := by
    rw [aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]
  have h1 := map_sum_powG hπ1 hπmul hgF j (P.natDegree + 1) fun i => (P.coeff i).val
  rw [← hP', hP, map_zero, hg, Pi.single_eq_same] at h1
  let P' : (ZMod (Q.field x.field.p j).p)[X] := P
  have hP'm : P'.Monic := hPm
  have h2 : aeval γ P' = 0 := by
    rw [aeval_eq_sum_range]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1.symm
    rw [← Nat.cast_smul_eq_nsmul (ZMod (Q.field x.field.p j).p) (P.coeff i).val]
    conv_lhs => rw [← ZMod.natCast_zmod_val (P'.coeff i)]
    rfl
  rw [← hγ, ← hPd]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ h2) hP'm.ne_zero

end Factor

/-- **Correctness of the odd-characteristic semisimple step** relative to `F`, from the
specifications of the quotient map (`struct:algebra`), of the fixed factors (`starq_fixed_odd`) and of the exchanged
pairs (`starq_pair_g`). -/
theorem oddSSQ_specG {quot : AlgInst → AlgInst.QuotOut}
    {fA : StarQInst × ℕ → StarQOut} {pA : StarQInst × ℕ × ℕ → StarQOut}
    (hquot : ∀ I : AlgInst, I.Valid → I.QuotSpec (quot I))
    (hfS : ∀ x j, SValid x → x.p ≠ 2 → ∀ hj : j < x.Q.t,
      x.p ^ (x.Q.a ⟨j, hj⟩ * (x.Q.field x.p ⟨j, hj⟩).deg) ≤ x.gens.length →
      (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) →
      OrbSpec x [j] (fA (x, j)))
    (hpS : ∀ x j j', SValid x → ∀ (hj : j < x.Q.t) (hj' : j' < x.Q.t), j ≠ j' →
      (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) →
      OrbSpec x [j, j'] (pA (x, j, j')))
    {x : NormInst} {F : Subalgebra x.field.K (E x.n x.field.K)} (hF : x.field.Valid) (hp2 : x.field.p ≠ 2) (hdeg : x.field.deg = 1)
    (hv : GValid x.toSSQ F)
    (hb : x.field.p ^ x.n ≤ x.budget) :
    GSpec x.toSSQ F (oddSSQ quot (oddCore fA pA) x) := by
  have hQ : QuotOKG x.toSSQ F (quot (toAlgInst x.toSSQ)) :=
    quotOK_of_quotSpecG hF hv (hquot _ (toAlgInst_validG hF hv))
  refine ssqStep_spec_gG x.toSSQ _ hF hv hQ fun hy => ?_
  refine oddCore_spec hfS hpS hy hp2 ?_ fun j => ?_
  · change (starsOf x.field x.n x.basis _).length ≤ (quot (toAlgInst x.toSSQ)).2.2.length
    rw [length_starsOf, hQ.2.2.2.1]
    rfl
  · have hj := factor_boundG (x := x.toSSQ) hF hdeg hQ j
    calc x.field.p ^ ((quot (toAlgInst x.toSSQ)).a j *
          ((quot (toAlgInst x.toSSQ)).field x.field.p j).deg)
        ≤ x.field.p ^ (2 * x.n) := Nat.pow_le_pow_right hF.prime.pos hj
      _ = x.field.p ^ x.n * x.field.p ^ x.n := by rw [two_mul, pow_add]
      _ ≤ x.budget * x.budget := Nat.mul_le_mul hb hb


end GroupIso.F2RepAlg
