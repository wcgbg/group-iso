import GroupIso.Deg2.W10Shifts.ShDecA
import GroupIso.Deg2.W10Shifts.FormsLoc

/-!
# The scalar-shift tuples in characteristic two: the rows of `locDenA` and of `⊕_j den_j`

* `phiA_iff`: a flattened vector `w` is killed by the rows `phiA` exactly when
  `unflat w ∈ locDenA`;
* `denGens_den`, `exists_denGens`: the vectors `denGens` span (after `unflat`) exactly
  `⊕_j den_j`, the common kernel of the rows of `condDen` and of `Psi`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-! ### The rows of `locDenA` -/

omit [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
theorem condC_codeA_iff (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hab : 2 ≤ S.kind → S.a = S.b) (Y : S.Mat) :
    CondC S (codeA S) Y ↔ (∀ h : S.a = S.b, isQ S = true → sqC h Y ∈ altSub) ∧
      (isQ S = false → Y = 0) := by
  unfold codeA isQ
  by_cases h5 : S.kind = 3 ∨ S.kind = 5
  · have hab' := hab (by omega)
    have hq1 : (S.kind == 3 || S.kind == 5) = true := by
      rcases h5 with h | h <;> simp [h]
    rw [ite_eq_left (by simp [hab', hq1]), hq1]
    simp [CondC]
  · have hq1 : (S.kind == 3 || S.kind == 5) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    rw [ite_eq_right (by simp [hq1]), hq1]
    simp [CondC]

/-- **The rows of `locDenA` of one summand.** -/
theorem phiAS_iff (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hk : ∀ j, (M.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b)
    (w : FVec) (j : Fin M.s) :
    (∀ row ∈ phiAS M.summands j, ((dotP R.p (mdimS M.summands) row w : ℕ) : ZMod R.p) = 0) ↔
      M.unflat (V[M.dim] w) j ∈ W8ClTwo.locDenAS (M.S j) := by
  have e1 : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2
  have hle := W5Cl.off_add_size_le M j
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  have hmd : mdimS M.summands = M.dim := W6Cl.mdimS_eq M
  have key : M.off j + 2 * mS (M.S j) ≤ M.dim := by
    have := hle; rw [hsz] at this; exact this
  have hd1 : ∀ ρ, ((dotP R.p M.dim (padRow M.dim (M.off j) (mS (M.S j)) ρ) w : ℕ) : ZMod R.p) =
      ((dotP R.p (mS (M.S j)) ρ (sliceL w (M.off j) (mS (M.S j))) : ℕ) : ZMod R.p) :=
    fun ρ => dotP_padRow (by omega) ρ w
  have hd2 : ∀ ρ, ((dotP R.p M.dim (padRow M.dim (M.off j + mS (M.S j)) (mS (M.S j)) ρ) w : ℕ) :
      ZMod R.p) = ((dotP R.p (mS (M.S j)) ρ (sliceL w (M.off j + mS (M.S j)) (mS (M.S j))) : ℕ) :
        ZMod R.p) :=
    fun ρ => dotP_padRow (by omega) ρ w
  have hcA : codeA (M.S j) = 1 ∨ codeA (M.S j) = 0 := by
    unfold codeA; split_ifs <;> simp
  have hc1 := condF_iff (M.S j) (hfield j).1 (hfield j).2 hp2 (codeA (M.S j))
    (fun h => by
      rcases h with h | h
      · unfold codeA at h; split_ifs at h with h'
        · simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'.1
      · unfold codeA at h; split_ifs at h; omega)
    (fun h => by unfold codeA at h; split_ifs at h; omega)
  have hc2 := condF_iff (M.S j) (hfield j).1 (hfield j).2 hp2 0 (fun h => by omega)
    (fun h => by omega)
  have hC0 : ∀ Y : (M.S j).Mat, CondC (M.S j) 0 Y ↔ Y = 0 := fun Y => by simp [CondC]
  have hEq : (∀ ρ ∈ phiAS M.summands j, ((dotP R.p (mdimS M.summands) ρ w : ℕ) : ZMod R.p) = 0) ↔
      CondC (M.S j) (codeA (M.S j)) (Coord R.p (M.S j) (V[(M.S j).a * (M.S j).b * (M.S j).field.deg]
        (sliceL w (M.off j) ((M.S j).a * (M.S j).b * (M.S j).field.deg)))) ∧
      CondC (M.S j) 0 (Coord R.p (M.S j) (V[(M.S j).a * (M.S j).b * (M.S j).field.deg]
        (sliceL w (M.off j + (M.S j).a * (M.S j).b * (M.S j).field.deg)
          ((M.S j).a * (M.S j).b * (M.S j).field.deg)))) := by
    rw [← hc1, ← hc2, ← rows_zero_iff _ (length_condF _ _), ← rows_zero_iff _ (length_condF _ _)]
    simp only [phiAS, e1, W5Cl.offM_eq, hmd, List.mem_append, List.mem_map]
    constructor
    · intro h
      exact ⟨fun ρ hρ => (hd1 ρ).symm.trans (h _ (Or.inl ⟨ρ, hρ, rfl⟩)),
        fun ρ hρ => (hd2 ρ).symm.trans (h _ (Or.inr ⟨ρ, hρ, rfl⟩))⟩
    · rintro ⟨h1, h2⟩ row (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩)
      · exact (hd1 ρ).trans (h1 ρ hρ)
      · exact (hd2 ρ).trans (h2 ρ hρ)
  rw [hEq, locDenAS_iff _ (hk j) (hab j), ← W5Cl.unflat_fst (R := R), ← unflat_snd (R := R), hC0]
  have hq := condC_codeA_iff (M.S j) (hab j)
  rw [hq]
  tauto

/-- **The rows of `locDenA`**: `w` is killed by `phiA` exactly when `unflat w ∈ locDenA`. -/
theorem phiA_iff (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hk : ∀ j, (M.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b)
    (w : FVec) :
    (∀ row ∈ phiA M.summands, ((dotP R.p (mdimS M.summands) row w : ℕ) : ZMod R.p) = 0) ↔
      M.unflat (V[M.dim] w) ∈ W8ClTwo.locDenA M := by
  simp only [W8ClTwo.locDenA, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  simp only [← phiAS_iff M hfield hp2 hk hab w]
  simp only [phiA, List.mem_flatMap, List.mem_range]
  constructor
  · intro h j row hrow
    exact h row ⟨j, j.2, hrow⟩
  · rintro h row ⟨j, hj, hrow⟩
    exact h ⟨j, hj⟩ row hrow

/-! ### The rows of `⊕_j den_j` -/

/-- The rows of `Psi` of one summand vanish exactly when its `ℓ`-value vanishes. -/
theorem psiS'_iff (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b) (w : FVec) (j : Fin M.s)
    (h5 : (M.S j).kind = 5) :
    (∀ row ∈ psiS' R.p M.summands j, ((dotP R.p (mdimS M.summands) row w : ℕ) : ZMod R.p) = 0) ↔
      psiS (M.S j) (M.unflat (V[M.dim] w) j) = 0 := by
  have hab' := hab j (by omega)
  have hlen : (psiS' R.p M.summands j).length = degL (M.S j) := by
    simp only [psiS', List.length_map, List.length_range]
    rw [List.getD_eq_getElem _ _ j.2]; rfl
  rw [rows_zero_iff _ hlen, ← decVec_mapDot' _ hlen, psiBlock M hfield j hab' w]
  have hz0 : ιS (M.S j) (hfield j).1 R.p 0 = 0 := by
    have := ιS_add (M.S j) (hfield j).1 (hfield j).2 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have h2 : (2 : (M.S j).L) = 0 := by
    have e := map_natCast (algebraMap (ZMod (M.S j).field.p) (M.S j).L) (M.S j).field.p
    rw [ZMod.natCast_self, map_zero] at e
    have h2' : (M.S j).field.p = 2 := (hfield j).2.trans hp2
    have h3 : (((M.S j).field.p : ℕ) : (M.S j).L) = ((2 : ℕ) : (M.S j).L) :=
      congrArg (fun n : ℕ => (n : (M.S j).L)) h2'
    have h4 : ((2 : ℕ) : (M.S j).L) = 2 := Nat.cast_ofNat
    rw [← h4, ← h3]; exact e.symm
  constructor
  · intro h
    have h0 := ιS_injective (M.S j) (hfield j).1 (hfield j).2 (h.trans hz0.symm)
    unfold psiS
    rw [dite_eq_left ⟨h5, hab'⟩]
    show sqPsi _ (sqC hab' _, sqC hab' _) = 0
    rw [sqPsi_apply]
    linear_combination h0 - corner (M.S j).formMat (sqC hab' (M.unflat (V[M.dim] w) j).2) * h2
  · intro h
    unfold psiS at h
    rw [dite_eq_left ⟨h5, hab'⟩] at h
    change sqPsi _ (sqC hab' _, sqC hab' _) = 0 at h
    rw [sqPsi_apply] at h
    have : ellMat (M.S j).formMat (sqC hab' (M.unflat (V[M.dim] w) j).1) +
        corner (M.S j).formMat (sqC hab' (M.unflat (V[M.dim] w) j).2) = 0 := by
      linear_combination h + corner (M.S j).formMat (sqC hab' (M.unflat (V[M.dim] w) j).2) * h2
    rw [this, hz0]

omit [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
theorem psiS_of_ne5 {j : Fin M.s} [Fact (Irreducible (M.S j).field.toPoly)]
    (h5 : (M.S j).kind ≠ 5) (Y : (M.S j).Amb) : psiS (M.S j) Y = 0 := by
  unfold psiS; rw [dite_eq_right (fun h => h5 h.1)]; rfl

/-- **`⊕_j den_j` in coordinates**: a vector lies in the span of `denGens` exactly when it decodes
to an element of `⊕_j den_j`. -/
theorem denGens_iff (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hk : ∀ j, (M.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b)
    (hJ : ∀ j, FormOK (M.S j)) (w : Fin M.dim → ZMod R.p) :
    w ∈ spanVecs (decFp R.p) M.dim (denGens R.p M.summands) ↔
      M.unflat w ∈ AddSubgroup.pi Set.univ fun j => (M.S j).den := by
  have hmd : mdimS M.summands = M.dim := W6Cl.mdimS_eq M
  have hJu : ∀ j, 4 ≤ (M.S j).kind → IsUnit (M.S j).formMat.det := fun j h => (hJ j h).2.2
  unfold denGens
  rw [hmd, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [← decVec_vecL w, ← rows_zero_iff _ rfl]
  rw [show (∀ ρ ∈ phiRows M.summands ++ psiRows R.p M.summands,
      ((dotP R.p M.dim ρ (vecL w) : ℕ) : ZMod R.p) = 0) ↔
      (∀ ρ ∈ phiRows M.summands, ((dotP R.p M.dim ρ (vecL w) : ℕ) : ZMod R.p) = 0) ∧
      (∀ ρ ∈ psiRows R.p M.summands, ((dotP R.p M.dim ρ (vecL w) : ℕ) :
        ZMod R.p) = 0) from by simp only [List.mem_append, or_imp, forall_and]]
  have hph := phiRows_iff M hfield hp2 hk hab hJu (vecL w)
  rw [hmd, decVec_vecL] at hph
  rw [hph, decVec_vecL]
  have hpsi : (∀ ρ ∈ psiRows R.p M.summands, ((dotP R.p M.dim ρ (vecL w) : ℕ) :
      ZMod R.p) = 0) ↔ ∀ j : Fin M.s, psiS (M.S j) (M.unflat w j) = 0 := by
    have hps : ∀ (j : Fin M.s) (h5 : (M.S j).kind = 5), (∀ ρ ∈ psiS' R.p M.summands j, ((dotP R.p M.dim ρ (vecL w) : ℕ) :
        ZMod R.p) = 0) ↔ psiS (M.S j) (M.unflat w j) = 0 := fun j h5 => by
      have := psiS'_iff M hfield hp2 hab (vecL w) j h5
      rwa [hmd, decVec_vecL] at this
    simp only [psiRows, List.mem_flatMap, idx5, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · intro h j
      by_cases h5 : (M.S j).kind = 5
      · exact (hps j h5).1 fun ρ hρ =>
          h ρ ⟨j, ⟨j.2, by rw [List.getD_eq_getElem _ _ j.2]; exact h5⟩, hρ⟩
      · exact psiS_of_ne5 M h5 _
    · rintro h ρ ⟨j, ⟨hj, h5⟩, hρ⟩
      rw [List.getD_eq_getElem _ _ hj] at h5
      exact (hps ⟨j, hj⟩ h5).2 (h _) ρ hρ
  rw [hpsi]
  simp only [condDen, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨hc, hp⟩ j
    obtain ⟨d, hd, hcd⟩ := condS_decomp (M.S j) (hJ j) (hc j)
    have h1 : psiS (M.S j) (M.unflat w j - d) = 0 := by
      rw [map_sub, hp j, psiS_den (M.S j) (hJ j) hd, sub_zero]
    have := psiS_loc (M.S j) (hk j) hcd h1
    have := (M.S j).den.add_mem this hd
    rwa [sub_add_cancel] at this
  · intro h
    exact ⟨fun j => den_le_condS (M.S j) (h j), fun j => psiS_den (M.S j) (hJ j) (h j)⟩

end

end GroupIso.W10Shifts
