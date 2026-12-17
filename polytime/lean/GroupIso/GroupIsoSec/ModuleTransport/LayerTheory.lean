import GroupIso.GroupIsoSec.ModuleTransport.SocleTheory

/-!
# Compatible pairs and the quotient by the socle

`group:finding-the-socle`, `group:matching-socle-its-quotient`, in the proof of `group:module-transport`. A compatible pair maps the
socle of `M` onto the socle of `M'` (`socle_map_eq`), so in bases adapted to the socles it is
block upper triangular, and its lower right block is a compatible pair of the quotient instance
(`compat_quot`). Hence an empty answer for the quotient instance gives an empty answer for the
instance (`layer_none`, "An empty answer at either step rules out compatibility").
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module GroupIso.CayleyTable

section General

variable {K : Type*} [Field K] {G : Type*} [Monoid G] {a : ℕ}

/-- If `A` maps the span of the first `s` columns of `P` into the span of the first `s` columns
of `P'`, the lower left block of `P'⁻¹ A P` vanishes. -/
theorem lower_zero_of_map {s : ℕ} {P P' A : Matrix (Fin a) (Fin a) K} (hP' : IsUnit P')
    (hmap : ∀ v ∈ colSpan s P, A *ᵥ v ∈ colSpan s P') (i j : Fin a) (hi : s ≤ (i : ℕ))
    (hj : (j : ℕ) < s) : (P'⁻¹ * A * P) i j = 0 := by
  have hdet : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det P').1 hP'
  have hcol : (fun i => P i j) ∈ colSpan s P := Submodule.subset_span ⟨j, hj, rfl⟩
  obtain ⟨c, hc, hv⟩ := mem_colSpan_iff.1 (hmap _ hcol)
  have hPj : P *ᵥ Pi.single j 1 = fun i => P i j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have key : (P'⁻¹ * A * P) *ᵥ Pi.single j 1 = c := by
    rw [← Matrix.mulVec_mulVec, hPj, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul P' hdet, Matrix.one_mulVec]
  have := congrFun key i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this, hc i hi]

/-- **A compatible pair induces a compatible pair on the quotients by the socles** (`group:finding-the-socle`, `group:matching-socle-its-quotient`). Let the first `s` columns of `P`, `P'` span the socles of `θ`, `θ'`, and let `A`
be invertible with `A θ(q) = θ'(σ q) A`, `σ` bijective. Then `Y = P'⁻¹ A P` is block upper
triangular, its lower right block `v` is invertible, and
`v · lowerRight s (P⁻¹ θ(q) P) = lowerRight s (P'⁻¹ θ'(σ q) P') · v`. -/
theorem compat_quot {θ θ' : G →* Matrix (Fin a) (Fin a) K} {s : ℕ}
    {P P' A B : Matrix (Fin a) (Fin a) K} (hP : IsUnit P) (hP' : IsUnit P')
    (hcol : colSpan s P = socle θ) (hcol' : colSpan s P' = socle θ')
    (hBA : B * A = 1) (hAB : A * B = 1) {σ τ : G → G} (hσ : Function.Surjective σ)
    (hτ : Function.Surjective τ) (hA : ∀ q, A * θ q = θ' (σ q) * A)
    (hB : ∀ q, B * θ' q = θ (τ q) * B) :
    lowerRight s (P⁻¹ * B * P') * lowerRight s (P'⁻¹ * A * P) = 1 ∧
      lowerRight s (P'⁻¹ * A * P) * lowerRight s (P⁻¹ * B * P') = 1 ∧
      ∀ q, lowerRight s (P'⁻¹ * A * P) * lowerRight s (P⁻¹ * θ q * P) =
        lowerRight s (P'⁻¹ * θ' (σ q) * P') * lowerRight s (P'⁻¹ * A * P) := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hdet' : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det P').1 hP'
  -- `A` maps the socle of `θ` into the socle of `θ'`, and `B` back
  have hmapA : ∀ v ∈ colSpan s P, A *ᵥ v ∈ colSpan s P' := by
    intro v hv
    rw [hcol] at hv
    rw [hcol']
    have h := socle_map_le hBA hAB hσ hτ hA hB
    exact h (Submodule.mem_map.2 ⟨v, hv, by simp [Matrix.toLin'_apply]⟩)
  have hmapB : ∀ v ∈ colSpan s P', B *ᵥ v ∈ colSpan s P := by
    intro v hv
    rw [hcol'] at hv
    rw [hcol]
    have h := socle_map_le hAB hBA hτ hσ hB hA
    exact h (Submodule.mem_map.2 ⟨v, hv, by simp [Matrix.toLin'_apply]⟩)
  have hY := lower_zero_of_map hP' hmapA
  have hZ := lower_zero_of_map hP hmapB
  have hinvθ : Invariant θ (colSpan s P) := hcol ▸ socle_invariant θ
  have hinvθ' : Invariant θ' (colSpan s P') := hcol' ▸ socle_invariant θ'
  refine ⟨?_, ?_, fun q => ?_⟩
  · rw [← lowerRight_mul hZ]
    have : P⁻¹ * B * P' * (P'⁻¹ * A * P) = 1 := by
      calc P⁻¹ * B * P' * (P'⁻¹ * A * P) = P⁻¹ * B * (P' * P'⁻¹) * A * P := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv P' hdet', Matrix.mul_one, Matrix.mul_assoc P⁻¹ B,
              hBA, Matrix.mul_one, Matrix.nonsing_inv_mul P hdet]
    rw [this, lowerRight_one]
  · rw [← lowerRight_mul hY]
    have : P'⁻¹ * A * P * (P⁻¹ * B * P') = 1 := by
      calc P'⁻¹ * A * P * (P⁻¹ * B * P') = P'⁻¹ * A * (P * P⁻¹) * B * P' := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv P hdet, Matrix.mul_one, Matrix.mul_assoc P'⁻¹ A,
              hAB, Matrix.mul_one, Matrix.nonsing_inv_mul P' hdet']
    rw [this, lowerRight_one]
  · rw [← lowerRight_mul hY, ← lowerRight_mul (lower_zero hP' hinvθ' (σ q))]
    congr 1
    calc P'⁻¹ * A * P * (P⁻¹ * θ q * P) = P'⁻¹ * A * (P * P⁻¹) * θ q * P := by
          simp only [Matrix.mul_assoc]
      _ = P'⁻¹ * θ' (σ q) * (P' * P'⁻¹) * A * P := by
          rw [Matrix.mul_nonsing_inv P hdet, Matrix.mul_nonsing_inv P' hdet', Matrix.mul_one,
            Matrix.mul_one, Matrix.mul_assoc P'⁻¹ A, hA q, ← Matrix.mul_assoc]
      _ = P'⁻¹ * θ' (σ q) * P' * (P'⁻¹ * A * P) := by simp only [Matrix.mul_assoc]

end General

/-- **An empty quotient answer rules out compatibility** (`group:matching-socle-its-quotient`): if the quotient
instance has no compatible pair, neither has the instance. -/
theorem layer_none {I : ModuleCompatInst} {d : SocleOut × SocleOut} (hI : I.Valid)
    (hd : InstSocleSpec I d) (hs : d.1.s = d.2.s) (hq : (quotInst I d).Spec none) :
    I.Spec none := by
  intro hQ θ θ' β hθ hθ' hβ
  have := Fact.mk hI.base.prime
  let := hQ.group
  rintro ⟨α, g⟩ - ⟨hg, hc⟩
  obtain ⟨S, S'⟩ := hd hQ θ θ' hθ hθ'
  obtain ⟨-, hP, -, hcol, -, hgen⟩ := S
  obtain ⟨-, hP', -, hcol', -, hgen'⟩ := S'
  rw [← hs] at hcol' hgen'
  set P := decMat (decFp I.base.p) I.a I.a d.1.P
  set P' := decMat (decFp I.base.p) I.a I.a d.2.P
  set σ := β ⟨g, hg⟩
  have hinv : (α⁻¹).val * α.val = 1 := by simp
  have hinv' : α.val * (α⁻¹).val = 1 := by simp
  have hB : ∀ q, (α⁻¹).val * θ' q = θ (σ.symm q) * (α⁻¹).val := fun q => by
    have h := hc (σ.symm q)
    rw [MulEquiv.apply_symm_apply] at h
    calc (α⁻¹).val * θ' q = (α⁻¹).val * θ' q * α.val * (α⁻¹).val := by
          rw [Matrix.mul_assoc _ α.val, hinv', Matrix.mul_one]
      _ = (α⁻¹).val * (α.val * θ (σ.symm q)) * (α⁻¹).val := by
          rw [h, Matrix.mul_assoc _ (θ' q)]
      _ = θ (σ.symm q) * (α⁻¹).val := by
          rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  obtain ⟨h1, h2, h3⟩ := compat_quot hP hP' hcol hcol' hinv hinv' σ.surjective σ.symm.surjective
    hc hB
  -- the quotient representations
  have hinvθ : Invariant θ (colSpan d.1.s P) := hcol ▸ socle_invariant θ
  have hinvθ' : Invariant θ' (colSpan d.1.s P') := hcol' ▸ socle_invariant θ'
  let θV := quotRep θ d.1.s P hP hinvθ
  let θ'V := quotRep θ' d.1.s P' hP' hinvθ'
  have hgens := hI.base.gens.1
  -- the quotient instance lists these representations
  have hqθ : (quotInst I d).θ = d.1.θV := by
    obtain ⟨hwf, -⟩ := (hd hQ θ θ' hθ hθ').1.quot hI.base.prime hgens rfl
    exact cleanList_eq_of_wf (I := withData I (I.a - d.1.s) d.1.θV d.2.θV)
      (hd hQ θ θ' hθ hθ').1.2.2.2.2.1 hwf
  have hqθ' : (quotInst I d).θ' = d.2.θV := by
    obtain ⟨hwf, -⟩ := (hd hQ θ θ' hθ hθ').2.quot hI.base.prime hgens (k := I.a - d.1.s)
      (by rw [hs])
    exact cleanList_eq_of_wf (I := withData I (I.a - d.1.s) d.1.θV d.2.θV)
      (hd hQ θ θ' hθ hθ').2.2.2.2.2.1 hwf
  have hlen1 := (hd hQ θ θ' hθ hθ').1.2.2.2.2.1
  have hlen2 := (hd hQ θ θ' hθ hθ').2.2.2.2.2.1
  have hθV : (quotInst I d).base.QHomOK hQ ((quotInst I d).θ.map
      (decMat (decFp (quotInst I d).base.p) (quotInst I d).a (quotInst I d).a)) θV := by
    intro r hr h
    have hr' : r < I.base.qgens.length := hr
    have h' : I.base.qgens[r] < I.base.Q.length := h
    rw [hqθ]
    show θV ⟨I.base.qgens[r], h'⟩ =
      (d.1.θV.map (decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s))).getD r 1
    rw [List.getD_eq_getElem _ _ (by simp [hlen1, hr']), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by rw [hlen1]; exact hr'), (hgen r hr' h').2]
    rfl
  have hθ'V : (quotInst I d).base.QHomOK hQ ((quotInst I d).θ'.map
      (decMat (decFp (quotInst I d).base.p) (quotInst I d).a (quotInst I d).a)) θ'V := by
    intro r hr h
    have hr' : r < I.base.qgens.length := hr
    have h' : I.base.qgens[r] < I.base.Q.length := h
    rw [hqθ']
    show θ'V ⟨I.base.qgens[r], h'⟩ =
      (d.2.θV.map (decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s))).getD r 1
    rw [List.getD_eq_getElem _ _ (by simp [hlen2, hr']), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by rw [hlen2]; exact hr'), (hgen' r hr' h').2]
    rfl
  -- the induced pair
  let v : GL (Fin (I.a - d.1.s)) (ZMod I.base.p) :=
    ⟨lowerRight d.1.s (P'⁻¹ * α.val * P), lowerRight d.1.s (P⁻¹ * (α⁻¹).val * P'), h2, h1⟩
  refine hq hQ θV θ'V β hθV hθ'V hβ (v, g) ⟨Subgroup.mem_top _, hg⟩ ⟨hg, fun q => ?_⟩
  exact h3 q

end GroupIso.GroupIsoSec.ModAlg
