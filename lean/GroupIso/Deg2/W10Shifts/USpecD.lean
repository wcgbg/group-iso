import GroupIso.Deg2.W10Shifts.USpecC

/-!
# The affine target of the `ℓ`-values: rows over the summand field and the rows of a model

* `ιS`: the `F_p`-coordinates of the summand field (in `ZMod p` for `p` the characteristic);
* `rowL_decode`, `ellL_dec`, `j00L_dec`: the `F_p`-matrices of `ℓ` and of the corner `(Z J)_00`,
  with the same coordinates `ιS`;
* `phiRows_iff`: a flattened vector `w` is killed by the rows `phiRows` exactly when
  `unflat w ∈ condDen`;
* `psiBlock`: the rows `psiS'` of an `I_0` summand act on `w` as `ℓ` on the first copy plus the
  corner on the second copy.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl

noncomputable section

/-! ### Coordinates of the summand field -/

section Field

variable (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]

/-- The `F_p`-coordinates of an element of the summand field, read in `ZMod p`. -/
def ιS (hV : S.field.Valid) (p : ℕ) (z : S.L) : Fin (degL S) → ZMod p :=
  fun i => (((FqLA.coord hV z) i).val : ZMod p)

omit [Fact (Irreducible S.field.toPoly)] in
theorem ιS_eq (hV : S.field.Valid) (z : S.L) : ιS S hV S.field.p z = FqLA.coord hV z := by
  funext i
  simp only [ιS, ZMod.natCast_zmod_val]

theorem ιS_add (hV : S.field.Valid) {p : ℕ} (hp : S.field.p = p) (z w : S.L) :
    ιS S hV p (z + w) = ιS S hV p z + ιS S hV p w := by
  subst hp
  rw [ιS_eq, ιS_eq, ιS_eq, map_add]
  rfl

omit [Fact (Irreducible S.field.toPoly)] in
theorem ιS_injective (hV : S.field.Valid) {p : ℕ} (hp : S.field.p = p) :
    Function.Injective (ιS S hV p) := by
  subst hp
  intro z w h
  rw [ιS_eq, ιS_eq] at h
  exact (FqLA.coord hV).injective h

theorem ιS_sub (hV : S.field.Valid) {p : ℕ} (hp : S.field.p = p) (z w : S.L) :
    ιS S hV p (z - w) = ιS S hV p z - ιS S hV p w := by
  have := ιS_add S hV hp (z - w) w
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-- **The `F_p`-matrix of a row over the summand field.** -/
theorem rowL_decode (hV : S.field.Valid) {p : ℕ} (hp : S.field.p = p) (ρ : FVec)
    (u : Fin (S.a * S.b * S.field.deg) → ZMod p) :
    (decMat (decFp p) (degL S) (S.a * S.b * S.field.deg)
      (FqLA.expandMat S.field 1 (S.a * S.b) [ρ])) *ᵥ u =
      ιS S hV p (∑ x : Fin S.a, ∑ y : Fin S.b,
        S.field.dec (ρ.getD (x * S.b + y) []) * Coord p S u x y) := by
  subst hp
  rw [ιS_eq]
  funext s
  have hd : (s : ℕ) < 1 * S.field.deg := by rw [one_mul]; exact s.2
  have h1 := congrFun (FqLA.decMat_expandMat_mulVec hV 1 (S.a * S.b) [ρ] u) ⟨s, hd⟩
  have hdiv : (⟨s, hd⟩ : Fin (1 * S.field.deg)).divNat = 0 := Subsingleton.elim _ _
  have hmod : (⟨s, hd⟩ : Fin (1 * S.field.deg)).modNat = s := by
    ext
    show (s : ℕ) % S.field.deg = s
    exact Nat.mod_eq_of_lt s.2
  rw [FqLA.flat_apply, hdiv, hmod] at h1
  refine h1.trans (congrFun (congrArg (FqLA.coord hV) ?_) s)
  simp only [mulVec, dotProduct]
  rw [sum_fpf]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [flat_symm_fpf]
  congr 1
  simp only [decMat, List.getD_cons_zero, Fin.val_zero]
  congr 2
  simp [finProdFinEquiv_apply_val]
  ring

/-- **The `F_p`-matrix of `ℓ`** with the coordinates `ιS`. -/
theorem ellL_dec (hV : S.field.Valid) {p : ℕ} (hp : S.field.p = p) (hab : S.a = S.b)
    (u : Fin (S.a * S.b * S.field.deg) → ZMod p) :
    (decMat (decFp p) (degL S) (S.a * S.b * S.field.deg) (ellL S)) *ᵥ u =
      ιS S hV p (ellMat S.formMat (sqC hab (Coord p S u))) := by
  rcases S with ⟨F, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hab
  subst hab
  have := rowL_decode (⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩ : SumPres) hV hp
    (ellRow ⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩) u
  refine this.trans (congrArg _ ?_)
  simp only [ellMat, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hq : (x : ℕ) * a + y < a * a := by
    have := x.2; have := y.2; nlinarith
  simp only [ellRow]
  rw [getD_map_range _ _ hq, div_fpf, mod_fpf]
  by_cases hxy : x < y
  · rw [ite_eq_left (Nat.sub_pos_of_lt hxy), ite_eq_left hxy]
    simp only [sqC, Matrix.submatrix_apply, id, SumPres.formMat]
    exact mul_comm _ _
  · rw [ite_eq_right (by rw [Nat.sub_pos_iff_lt]; exact hxy), ite_eq_right hxy, FqLA.dec_nil,
      zero_mul]

/-- **The `F_p`-matrix of the corner** `(Z J)_00` with the coordinates `ιS`. -/
theorem j00L_dec (hV : S.field.Valid) {p : ℕ} (hp : S.field.p = p) (hab : S.a = S.b)
    (u : Fin (S.a * S.b * S.field.deg) → ZMod p) :
    (decMat (decFp p) (degL S) (S.a * S.b * S.field.deg) (j00L S)) *ᵥ u =
      ιS S hV p (corner S.formMat (sqC hab (Coord p S u))) := by
  rcases S with ⟨F, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hab
  subst hab
  have := rowL_decode (⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩ : SumPres) hV hp
    (j00Row ⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩) u
  refine this.trans (congrArg _ ?_)
  simp only [corner, LinearMap.coe_mk, AddHom.coe_mk]
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simp
  rw [dite_eq_left ha, Matrix.mul_apply, Finset.sum_eq_single ⟨0, ha⟩]
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hq : 0 * a + (y : ℕ) < a * a := by have := y.2; nlinarith
    simp only [j00Row]
    rw [getD_map_range _ _ hq]
    simp only [zero_mul, zero_add, Nat.mod_eq_of_lt y.2, Nat.div_eq_of_lt y.2, beq_self_eq_true,
      ite_true]
    rw [mul_comm]
    rfl
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have hq : (x : ℕ) * a + y < a * a := by have := x.2; have := y.2; nlinarith
    simp only [j00Row]
    rw [getD_map_range _ _ hq, div_fpf]
    have : ((x : ℕ) == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun h => hx (Fin.ext h)
    rw [this]
    simp
  · simp

end Field

/-! ### The condition rows of a model -/

section Model

theorem code1_ab (S : SumPres) (h : code1 S = 1 ∨ code1 S = 2) : S.a = S.b := by
  unfold code1 at h
  split_ifs at h with h1 <;> simp_all

theorem code1_two (S : SumPres) (h : code1 S = 2) : S.kind = 4 := by
  unfold code1 at h
  split_ifs at h with h1 h2 h3 <;> simp_all

theorem code2_two (S : SumPres) (h : code2 S = 2) : S.a = S.b ∧ S.kind = 5 := by
  unfold code2 at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2⟩

theorem code2_ne_one (S : SumPres) : code2 S ≠ 1 := by
  unfold code2; split_ifs <;> simp

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

theorem rows_zero_iff (A : FMat) {n : ℕ} (hA : A.length = n) (m : ℕ) (u : FVec) :
    (∀ ρ ∈ A, ((dotP R.p m ρ u : ℕ) : ZMod R.p) = 0) ↔
      (decMat (decFp R.p) n m A) *ᵥ (V[m] u) = 0 := by
  subst hA
  rw [mulVec_eq_zero_iff]
  simp only [cast_dotP]
  rfl

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

theorem length_condF (S : SumPres) (code : ℕ) :
    (condF S code).length = S.a * S.b * S.field.deg := by
  simp [condF, FqLA.expandMat]

/-- **The condition rows of one summand.** -/
theorem phiS_iff (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hk : ∀ j, (M.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b)
    (hJ : ∀ j, 4 ≤ (M.S j).kind → IsUnit (M.S j).formMat.det) (w : FVec) (j : Fin M.s) :
    (∀ row ∈ phiS M.summands j, ((dotP R.p (mdimS M.summands) row w : ℕ) : ZMod R.p) = 0) ↔
      M.unflat (V[M.dim] w) j ∈ condS (M.S j) := by
  have e1 : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2
  have hle := W5Cl.off_add_size_le M j
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  have hmd : mdimS M.summands = M.dim := W6Cl.mdimS_eq M
  have key : M.off j + 2 * mS (M.S j) ≤ M.dim := by
    have := hle; rw [hsz] at this; exact this
  rw [mem_condS_iff _ (hk j) (hab j), W5Cl.unflat_fst (R := R), unflat_snd (R := R)]
  simp only [phiS, e1, W5Cl.offM_eq, hmd, List.mem_append, List.mem_map]
  have hd1 : ∀ ρ, ((dotP R.p M.dim (padRow M.dim (M.off j) (mS (M.S j)) ρ) w : ℕ) : ZMod R.p) =
      ((dotP R.p (mS (M.S j)) ρ (sliceL w (M.off j) (mS (M.S j))) : ℕ) : ZMod R.p) :=
    fun ρ => dotP_padRow (by omega) ρ w
  have hd2 : ∀ ρ, ((dotP R.p M.dim (padRow M.dim (M.off j + mS (M.S j)) (mS (M.S j)) ρ) w : ℕ) :
      ZMod R.p) = ((dotP R.p (mS (M.S j)) ρ (sliceL w (M.off j + mS (M.S j)) (mS (M.S j))) : ℕ) :
        ZMod R.p) :=
    fun ρ => dotP_padRow (by omega) ρ w
  have hc1 := condF_iff (M.S j) (hfield j).1 (hfield j).2 hp2 (code1 (M.S j)) (code1_ab _)
    (fun h => hJ j (by rw [code1_two _ h]))
  have hc2 := condF_iff (M.S j) (hfield j).1 (hfield j).2 hp2 (code2 (M.S j))
    (fun h => (code2_two _ (h.resolve_left (code2_ne_one _))).1)
    (fun h => hJ j (by rw [(code2_two _ h).2]; omega))
  rw [← hc1, ← hc2, ← rows_zero_iff _ (length_condF _ _), ← rows_zero_iff _ (length_condF _ _)]
  constructor
  · intro h
    exact ⟨fun ρ hρ => (hd1 ρ).symm.trans (h _ (Or.inl ⟨ρ, hρ, rfl⟩)),
      fun ρ hρ => (hd2 ρ).symm.trans (h _ (Or.inr ⟨ρ, hρ, rfl⟩))⟩
  · rintro ⟨h1, h2⟩ row (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩)
    · exact (hd1 ρ).trans (h1 ρ hρ)
    · exact (hd2 ρ).trans (h2 ρ hρ)

/-- **The condition rows of a model**: `w` is killed by `phiRows` exactly when
`unflat w ∈ condDen`. -/
theorem phiRows_iff (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hk : ∀ j, (M.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b)
    (hJ : ∀ j, 4 ≤ (M.S j).kind → IsUnit (M.S j).formMat.det) (w : FVec) :
    (∀ row ∈ phiRows M.summands, ((dotP R.p (mdimS M.summands) row w : ℕ) : ZMod R.p) = 0) ↔
      M.unflat (V[M.dim] w) ∈ condDen M := by
  simp only [condDen, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  simp only [← phiS_iff M hfield hp2 hk hab hJ w]
  simp only [phiRows, List.mem_flatMap, List.mem_range]
  constructor
  · intro h j row hrow
    exact h row ⟨j, j.2, hrow⟩
  · rintro h row ⟨j, hj, hrow⟩
    exact h ⟨j, hj⟩ row hrow

end Model

end

end GroupIso.W10Shifts
