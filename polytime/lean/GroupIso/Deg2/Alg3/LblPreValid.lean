import GroupIso.Deg2.Alg3.LblPreDim

/-!
# The label projection of a call: validity of the child instance

`quadratic:flow` (the budget `p^{rκd}` of a call) and `transport:reset`: the instance of the child of a
label projection is valid (`lp_valid`): it is the projected instance of `Deg2/Alg3/Proj.lean`,
whose new modules fit in the budget (`lp_budget`), with `N` and `P` replaced by bases of the same
spans (`validOver_basis`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- Replacing the spanning lists of `N` and `P` by well-formed lists with the same spans keeps an
instance valid. -/
theorem validOver_basis {K : Type*} [CommRing K] {dec : FElt → K} {I : QTMTInst} {k : ℕ}
    (hv : I.ValidOver dec k) {N' P' : List FVec} (hN : spanVecs dec I.D N' = I.Nsp dec)
    (hP : spanVecs dec I.D P' = I.Psp dec)
    (hwN : ∀ v ∈ N', WellFormedVec I.field.p I.field.deg I.D v)
    (hwP : ∀ v ∈ P', WellFormedVec I.field.p I.field.deg I.D v) :
    ({ I with N := N', P := P' } : QTMTInst).ValidOver dec k := by
  have hN' : ({ I with N := N', P := P' } : QTMTInst).Nsp dec = I.Nsp dec := hN
  have hP' : ({ I with N := N', P := P' } : QTMTInst).Psp dec = I.Psp dec := hP
  refine ⟨hv.perms, hv.reps_len, hv.reps_wf, hv.rep, hv.factors, hv.degree, ?_, ?_,
    fun ρ hρ h => ?_, fun ρ hρ => ?_, ?_, ?_, hv.budget⟩
  · intro v hv'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with ((h | h) | h) | h | h
    · exact hwP v h
    · exact hwN v h
    · exact hv.vecs_wf v (by simp [h])
    · exact hv.vecs_wf v (by simp [h])
    · exact hv.vecs_wf v (by simp [h])
  · rw [hN', hP']; exact hv.P_le_N
  · rw [hN', hP']; exact hv.invariant ρ hρ h
  · obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    refine ⟨ch, ?_, ?_, ?_⟩
    · intro h; rw [hN']; exact hch.1 h
    · intro a b; rw [hP']; exact hch.2.1 a b
    · intro j hj σ hσ; rw [hP']; exact hch.2.2 j hj σ hσ
  · rw [hN']; exact hv.x_mem
  · rw [hN']; exact hv.y_mem

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

/-- **The new modules fit in the budget** (`quadratic:flow`): their dimensions add up to at most
`v + r · auxDim ≤ r κ d`. -/
theorem lp_budget (hB : R.Bounds) (hf : Pre g R) (hr : 1 ≤ R.r) :
    R.p ^ (lblCall R.r g i S).1.dims.sum ≤ g.1.budget := by
  have h1 := (lp_dims_sum_le (i := i) (S := S) hf).1
  have h2 := hf.dimBudget
  have hk := hB.one_le_kap
  have h3 : vOf g + R.r * auxDim g ≤ R.r * R.kap * R.d := by
    have : vOf g ≤ R.kap * vOf g := Nat.le_mul_of_pos_left _ hk
    have h4 : vOf g + R.r * auxDim g ≤ R.r * (R.kap * vOf g + auxDim g) := by
      have : vOf g ≤ R.r * vOf g := Nat.le_mul_of_pos_left _ hr
      nlinarith
    calc vOf g + R.r * auxDim g ≤ R.r * (R.kap * vOf g + auxDim g) := h4
      _ ≤ R.r * (R.kap * R.d) := Nat.mul_le_mul_left _ (by omega)
      _ = R.r * R.kap * R.d := by ring
  rw [hf.budget]
  exact (Nat.pow_le_pow_right (by have := hB.two_le_p; omega) (h1.trans h3)).trans hB.pd_fb

end GroupIso.Deg2.Alg3
