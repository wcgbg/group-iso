import GroupIso.Deg2.Cl.ResCore

/-!
# Step C5: evaluating the straight-line program

`prelim:permutation-model` ("the same instructions evaluate any additional action") and `family:derived-filter-construction`: the
witness and the stabilizer generators of the projected transporter are given by one
straight-line program in the generators of `H`; evaluated on the representation matrices it gives
their action on the argument spaces (`repsE_spec`), and evaluated on the affine matrices
`[[L_g, c_g], [0, 1]]` it gives their affine action on `Z` modulo `P` (`affE_spec`).
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3
  GroupIso.GroupIsoSec.ModAlg GroupIso.Classical

noncomputable section

variable (J : QTMTInst)

theorem permRep_decPerm' {m : ℕ} {l : List ℕ} (h : ∃ σ, PermRep m l σ) :
    PermRep m l (decPerm m l) := by
  obtain ⟨σ, hσ⟩ := h
  rw [decPerm_eq hσ]; exact hσ

/-- The listed generators of `H`, as elements of `H`. -/
def gensH (hP : PermsOK J.m J.gens) : List J.H :=
  J.gens.attach.map fun l =>
    ⟨decPerm J.m l.1, mem_genGroup_of_permRep l.2 (permRep_decPerm' (hP l.1 l.2))⟩

theorem gensH_map (hP : PermsOK J.m J.gens) :
    (gensH J hP).map J.H.subtype = J.gens.map (decPerm J.m) := by
  conv_rhs => rw [← List.attach_map_subtype_val J.gens, List.map_map]
  rw [gensH, List.map_map]
  rfl

theorem gensH_length (hP : PermsOK J.m J.gens) : (gensH J hP).length = J.gens.length := by
  simp [gensH]

theorem gensH_getElem (hP : PermsOK J.m J.gens) {j : ℕ} (hj : j < (gensH J hP).length) :
    ((gensH J hP)[j] : Equiv.Perm (Fin J.m)) = decPerm J.m (J.gens[j]'(by
      rw [gensH_length] at hj; exact hj)) := by
  simp [gensH]

/-- The program evaluated in `H`: its outputs are the listed permutations. -/
theorem eval_gensH (hP : PermsOK J.m J.gens) (P : SLP) :
    (P.eval (gensH J hP)).map J.H.subtype = P.eval (J.gens.map (decPerm J.m)) := by
  rw [← SLP.eval_map, gensH_map]

variable {J} [Fact J.field.p.Prime]

omit [Fact J.field.p.Prime] in
/-- The representation matrices of the generators of `H` on the argument space `i`. -/
theorem reps_forall₂ (hV : J.ValidOver (decFp J.field.p) 2) {ρ : Reps J}
    (hρ : J.RepOK (decFp J.field.p) ρ) (i : ℕ) :
    List.Forall₂ (fun X g => decMat (decFp J.field.p) (J.dims.getD i 0) (J.dims.getD i 0) X =
        ρ i g) (J.reps.map fun r => r.getD i []) (gensH J hV.perms) := by
  rw [List.forall₂_iff_get]
  refine ⟨by rw [List.length_map, gensH_length, hV.reps_len], fun j h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  have hj : j < J.gens.length := by rw [gensH_length] at h2; exact h2
  by_cases hi : i < J.dims.length
  · have hσ := permRep_decPerm' (hV.perms _ (List.getElem_mem hj))
    have h := hρ i hi j hj _ hσ
    have he : (gensH J hV.perms)[j] = ⟨decPerm J.m J.gens[j],
        mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := Subtype.ext (gensH_getElem J _ h2)
    rw [he]
    refine (h.trans ?_).symm
    rw [List.getD_eq_getElem _ _ (by simpa [hV.reps_len] using hj), List.getElem_map]
    rfl
  · have h0 : J.dims.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
    ext a
    exact (Fin.cast h0 a).elim0

/-- **The representation matrices of the outputs of the program.** -/
theorem repsE_spec (hV : J.ValidOver (decFp J.field.p) 2) {ρ : Reps J}
    (hρ : J.RepOK (decFp J.field.p) ρ) (P : SLP) (i : ℕ) :
    List.Forall₂ (fun X g => decMat (decFp J.field.p) (J.dims.getD i 0) (J.dims.getD i 0) X =
        ρ i g) (repsE J P i) (P.eval (gensH J hV.perms)) :=
  matOps_evalL_spec (ρ i) (reps_forall₂ hV hρ i) P

/-! ### The affine action -/

/-- The linear action on `Z` is multiplicative. -/
theorem L_mul {ρ : Reps J} (g h : J.H) : J.L ρ (g * h) = J.L ρ g * J.L ρ h := by
  simp only [QTMTInst.L, map_mul]
  exact shapeMat_mul _ _ _

theorem L_one {ρ : Reps J} : J.L ρ 1 = 1 := by
  simp only [QTMTInst.L, map_one]
  exact shapeMat_one _

theorem L_inv_mul {ρ : Reps J} (h : J.H) : J.L ρ h⁻¹ * J.L ρ h = 1 := by
  rw [← L_mul, inv_mul_cancel, L_one]

theorem L_mul_inv {ρ : Reps J} (h : J.H) : J.L ρ h * J.L ρ h⁻¹ = 1 := by
  rw [← L_mul, mul_inv_cancel, L_one]

omit [Fact J.field.p.Prime] in
/-- `P` is invariant. -/
theorem L_mem_P (hV : J.ValidOver (decFp J.field.p) 2) {ρ : Reps J}
    (hρ : J.RepOK (decFp J.field.p) ρ) (h : J.H) {v : Fin J.D → ZMod J.field.p}
    (hv : v ∈ J.Psp (decFp J.field.p)) : J.L ρ h *ᵥ v ∈ J.Psp (decFp J.field.p) :=
  (hV.invariant ρ hρ h).2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩

omit [Fact J.field.p.Prime] in
/-- `N` is invariant. -/
theorem L_mem_N (hV : J.ValidOver (decFp J.field.p) 2) {ρ : Reps J}
    (hρ : J.RepOK (decFp J.field.p) ρ) (h : J.H) {v : Fin J.D → ZMod J.field.p}
    (hv : v ∈ J.Nsp (decFp J.field.p)) : J.L ρ h *ᵥ v ∈ J.Nsp (decFp J.field.p) :=
  (hV.invariant ρ hρ h).1 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩

theorem ch_one_mem {ρ : Reps J} {ch : J.H → Fin J.D → ZMod J.field.p}
    (hch : J.CocycleOK (decFp J.field.p) ρ ch) : ch 1 ∈ J.Psp (decFp J.field.p) := by
  have h := hch.2.1 1 1
  rw [mul_one, L_one, one_mulVec] at h
  simpa using h

/-- The affine matrix of `h` modulo `P`: `[[L_h, v], [0, 1]]` with `v ≡ c_h`. -/
def AffRel (ρ : Reps J) (ch : J.H → Fin J.D → ZMod J.field.p) (X : FMat) (h : J.H) : Prop :=
  ∃ v : Fin J.D → ZMod J.field.p,
    decMat (decFp J.field.p) (J.D + 1) (J.D + 1) X = MTC.Alg.affMat (J.L ρ h) v ∧
      v - ch h ∈ J.Psp (decFp J.field.p)

theorem affMat_isUnit {ρ : Reps J} (h : J.H) (v : Fin J.D → ZMod J.field.p) :
    MTC.Alg.affMat (J.L ρ h) v * MTC.Alg.affMat (J.L ρ h⁻¹) (-(J.L ρ h⁻¹ *ᵥ v)) = 1 := by
  rw [MTC.Alg.affMat_mul, L_mul_inv, mulVec_neg, mulVec_mulVec, L_mul_inv, one_mulVec,
    neg_add_cancel, MTC.Alg.affMat_one_zero]

theorem affMat_inv' {ρ : Reps J} (h : J.H) (v : Fin J.D → ZMod J.field.p) :
    (MTC.Alg.affMat (J.L ρ h) v)⁻¹ = MTC.Alg.affMat (J.L ρ h⁻¹) (-(J.L ρ h⁻¹ *ᵥ v)) :=
  Matrix.inv_eq_right_inv (affMat_isUnit h v)

/-- **The affine matrices of the outputs of the program**, modulo `P`. -/
theorem affE_spec (hV : J.ValidOver (decFp J.field.p) 2) (hR : (toRR J).Valid)
    {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) {ch : J.H → Fin J.D → ZMod J.field.p}
    (hch : J.CocycleOK (decFp J.field.p) ρ ch) (hx : J.x.length = J.D) (P : SLP) :
    List.Forall₂ (AffRel ρ ch) (affE J P) (P.eval (gensH J hV.perms)) := by
  have hP : ∀ {v w : Fin J.D → ZMod J.field.p}, v ∈ J.Psp (decFp J.field.p) →
      w ∈ J.Psp (decFp J.field.p) → v + w ∈ J.Psp (decFp J.field.p) := fun hv hw => add_mem hv hw
  rw [affE, hx]
  refine matOps.evalL_spec (par := (J.field.p, J.D + 1)) ?_ ?_ ?_ ?_ ?_ P
  · -- the identity
    refine ⟨0, ?_, ?_⟩
    · show decMat (decFp J.field.p) (J.D + 1) (J.D + 1) (idMatL (J.D + 1)) = _
      rw [idMatL_dec, L_one, MTC.Alg.affMat_one_zero]
    · rw [zero_sub]; exact neg_mem (ch_one_mem hch)
  · -- normal forms
    rintro X g ⟨v, hX, hv⟩
    refine ⟨v, ?_, hv⟩
    show decMat (decFp J.field.p) (J.D + 1) (J.D + 1) (matAddF _ _ X (zeroMatL _)) = _
    rw [matAddF_dec, zeroMatL_dec, add_zero, hX]
  · -- products
    rintro X Y g h ⟨v, hX, hv⟩ ⟨w, hY, hw⟩
    refine ⟨J.L ρ g *ᵥ w + v, ?_, ?_⟩
    · show decMat (decFp J.field.p) (J.D + 1) (J.D + 1) (matMulF _ _ X Y) = _
      rw [matMulF_dec, hX, hY, MTC.Alg.affMat_mul, L_mul]
    · have h1 := hch.2.1 g h
      have h2 := L_mem_P hV hρ g hw
      have e : J.L ρ g *ᵥ w + v - ch (g * h) =
          J.L ρ g *ᵥ (w - ch h) + (v - ch g) - (ch (g * h) - (ch g + J.L ρ g *ᵥ ch h)) := by
        rw [mulVec_sub]; abel
      rw [e]
      exact sub_mem (add_mem h2 hv) h1
  · -- inverses
    rintro X g ⟨v, hX, hv⟩
    refine ⟨-(J.L ρ g⁻¹ *ᵥ v), ?_, ?_⟩
    · show decMat (decFp J.field.p) (J.D + 1) (J.D + 1) (invL _ _ X) = _
      have hu : IsUnit (decMat (decFp J.field.p) (J.D + 1) (J.D + 1) X) := by
        rw [hX]
        exact @isUnit_of_invertible _ _ _ (invertibleOfRightInverse _ _ (affMat_isUnit g v))
      rw [(invL_dec _ X hu).1, hX, affMat_inv']
    · have h1 := hch.2.1 g⁻¹ g
      rw [inv_mul_cancel] at h1
      have h0 := ch_one_mem hch
      have h2 := L_mem_P hV hρ g⁻¹ hv
      have e : -(J.L ρ g⁻¹ *ᵥ v) - ch g⁻¹ =
          (ch 1 - (ch g⁻¹ + J.L ρ g⁻¹ *ᵥ ch g)) - ch 1 - J.L ρ g⁻¹ *ᵥ (v - ch g) := by
        rw [mulVec_sub]; abel
      rw [e]
      exact sub_mem (sub_mem h1 h0) h2
  · -- the generators
    rw [List.forall₂_iff_get]
    refine ⟨by rw [affJ, List.length_map, List.length_range, gensH_length], fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, affJ, List.getElem_map, List.getElem_range]
    have hj : j < J.gens.length := by rw [gensH_length] at h2; exact h2
    have hσ := permRep_decPerm' (hV.perms _ (List.getElem_mem hj))
    have he : (gensH J hV.perms)[j] = ⟨decPerm J.m J.gens[j],
        mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := Subtype.ext (gensH_getElem J _ h2)
    rw [he]
    refine ⟨decVec (decFp J.field.p) J.D (J.c.getD j []), ?_, ?_⟩
    · rw [hx, decMat_affP]
      congr 1
      have hgen := Classical.Alg.decMat_genMatsL (toRR J) hR (j := j)
        (by simpa [hV.reps_len] using hj)
      refine hgen.trans ?_
      simp only [ReprRedInst.genMat, QTMTInst.L]
      congr 1
      funext i
      by_cases hi : i < J.dims.length
      · have h := hρ i hi j hj _ hσ
        refine Eq.trans ?_ h.symm
        have hjr : j < J.reps.length := by rw [hV.reps_len]; exact hj
        rw [List.getD_eq_getElem J.reps [] hjr,
          List.getD_eq_getElem (J.reps.map _) 1 (by simpa using hjr), List.getElem_map]
        rfl
      · have h0 : J.dims.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
        ext a
        exact (Fin.cast h0 a).elim0
    · have := hch.2.2 j hj _ hσ
      rw [← neg_mem_iff, neg_sub]
      exact this

end

end GroupIso.Deg2.Cl
