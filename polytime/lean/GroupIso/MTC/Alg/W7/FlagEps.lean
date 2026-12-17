import GroupIso.MTC.Alg.W7.FlagRad
import GroupIso.MTC.Alg.W7.FlagUnits

/-!
# The radical powers and the obstruction flag of one layer: lifts of matrix units

`lem:obstruction-space-structure`. For the output `Q` of the quotient algorithm (`QuotOK`), the elements `epsL`
lie in `F` and map to the matrix units `e_11` of the factors (`epsL_spec`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix

theorem decMat_e11L {G : FieldPres} {a : ℕ} (ha : 0 < a) :
    decMat G.dec a a (e11L a) = Matrix.single ⟨0, ha⟩ ⟨0, ha⟩ 1 := by
  ext r c
  simp only [decMat, e11L, Matrix.single, Matrix.of_apply]
  rcases r with ⟨_ | r, hr⟩
  · simp only [List.getD_cons_zero, true_and]
    rw [unitV, getD_range_map _ _ _ c.2]
    by_cases hc : (c : ℕ) = 0
    · simp [hc, dec_one, Fin.ext_iff]
    · simp [hc, Fin.ext_iff, eq_comm]
  · simp [Fin.ext_iff]

theorem decT_e11T {Q : AlgInst.QuotOut} {p : ℕ} (hQa : ∀ j, 1 ≤ Q.a j) (j : Fin Q.t) :
    QO.decT Q p (e11T Q j) = Pi.single j (Matrix.single ⟨0, hQa j⟩ ⟨0, hQa j⟩ 1) := by
  funext j'
  simp only [QO.decT, e11T]
  rw [getD_range_map Q.1.length _ _ (show (j' : ℕ) < Q.1.length from j'.2)]
  by_cases h : j' = j
  · subst h
    simp only [Pi.single_eq_same, ite_true]
    exact decMat_e11L (hQa j')
  · rw [ite_eq_right_iff.2 (fun h' => absurd (Fin.ext h') h), Pi.single_eq_of_ne h]
    ext r c
    simp [decMat]

variable {x : SSQInst} (hF : x.field.Valid) (hv : x.ValidOver x.field.dec x.field.p x.field.deg)
  {Q : AlgInst.QuotOut} {π : E x.n x.field.K →+ Q.Target x.field.p}
  (hQlen : Q.2.2.length = x.basis.length * x.field.deg)
  (himg : ∀ i < x.basis.length, ∀ k < x.field.deg,
    π (AdjoinRoot.root x.field.toPoly ^ k • decPair x.field.dec x.n (x.basis.getD i ([], []))) =
      Q.image x.field.p (i * x.field.deg + k))
  (hπsurj : ∀ w : Q.Target x.field.p, ∃ y ∈ x.F x.field.dec, π y = w)

include hF hv hQlen himg hπsurj in
/-- The listed images span `∏_j Mat(a_j, K_j)` additively. -/
theorem hspan_of : ∀ z : Q.Target x.field.p, ∃ c : Fin Q.2.2.length → ℕ,
    ∑ l, c l • Q.image x.field.p l = z := by
  intro z
  have := Fact.mk hF.prime
  obtain ⟨w, hwF, rfl⟩ := hπsurj z
  obtain ⟨c, hc⟩ := exists_sum_cE hF hv hwF
  have hL := length_restrictBasis x.field x.n x.basis
  let c' : ℕ → ℕ := fun s => if h : s < (restrictBasis x.field x.n x.basis).length then
    (c ⟨s, h⟩).val else 0
  refine ⟨fun l => c' l, ?_⟩
  rw [← pi_sum_cE himg hQlen c', sum_fin_eq_sum_range (hQlen.trans hL.symm)
    (fun s => c' s • cE x s), ← hc]
  refine congrArg π (Finset.sum_congr rfl fun s _ => ?_)
  simp only [c', s.isLt, dite_true]
  rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]

include hF hv hQlen himg hπsurj in
/-- **The lifts `ε_j` of the matrix units.** -/
theorem epsL_spec (hQa : ∀ j, 1 ≤ Q.a j) (hfield : ∀ j, (Q.field x.field.p j).Valid)
    (j : Fin Q.t) :
    decPair x.field.dec x.n ((epsL x.field x.n x.basis Q).getD j ([], [])) ∈ x.F x.field.dec ∧
      π (decPair x.field.dec x.n ((epsL x.field x.n x.basis Q).getD j ([], []))) =
        Pi.single j (Matrix.single ⟨0, hQa j⟩ ⟨0, hQa j⟩ 1) := by
  have hj : (j : ℕ) < Q.1.length := j.2
  rw [epsL, getD_range_map _ _ _ hj]
  have h := liftT_spec hF hv hfield hQlen himg (hspan_of hF hv hQlen himg hπsurj) (e11T Q j)
  rw [decT_e11T hQa j] at h
  exact h

end GroupIso.W7MTC
