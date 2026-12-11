import GroupIso.Deg2.W10Shifts.ShTrA

/-!
# The scalar-shift tuples in characteristic two: the candidate spans are fixed

For `W10Shifts.combineL2_tracked` (`family:projected-equation-construction`): on the tracked copy of a summand, the
elements of `⊕_j den_j + C` are fixed matrices (`den_trk_fixed`; the relations `C` are fixed), so
every element of the candidate span (the span of the projections of `relA`, `projS`) decodes to a
fixed matrix (`candSpan_fixed`).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl GroupIso.W9Forms Deg2.Alg2.FpA

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- `Coord` commutes with natural multiples. -/
theorem Coord_nsmul {S : SumPres} (hp : S.field.p = R.p) (n : ℕ)
    (u : Fin (S.a * S.b * S.field.deg) → ZMod R.p) : Coord R.p S (n • u) = n • Coord R.p S u := by
  induction n with
  | zero => rw [zero_smul, zero_smul, Coord_zero hp]
  | succ n ih => rw [succ_nsmul, succ_nsmul, Coord_add hp, ih]

/-- The `F_p`-span of vectors whose `Coord` is fixed consists of such vectors. -/
theorem fixed_of_span {S : SumPres} (hp : S.field.p = R.p) {G : Type*} [Group G]
    (ρ₁ : G →* GL (Fin S.a) S.L) (ρ₂ : G →* GL (Fin S.b) S.L) {B : List FVec}
    (hB : ∀ r ∈ B, ∀ g, (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) *
      Coord R.p S (V[S.a * S.b * S.field.deg] r) * (ρ₂ g : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ =
        Coord R.p S (V[S.a * S.b * S.field.deg] r))
    {u : Fin (S.a * S.b * S.field.deg) → ZMod R.p}
    (hu : u ∈ spanVecs (decFp R.p) (S.a * S.b * S.field.deg) B) (g : G) :
    (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) * Coord R.p S u *
      (ρ₂ g : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ = Coord R.p S u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨r, hr, rfl⟩ := hu
    exact hB r hr g
  | zero => simp [Coord_zero hp]
  | add u v _ _ hu hv => rw [Coord_add hp, Matrix.mul_add, Matrix.add_mul, hu, hv]
  | smul c u _ hu =>
    have : c • u = c.val • u := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod R.p), ZMod.natCast_zmod_val]
    rw [this, Coord_nsmul hp, Matrix.mul_smul, Matrix.smul_mul, hu]

omit [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
theorem projS_eq (L : List FVec) (j : Fin M.s) :
    projS M.summands L j =
      L.map fun r => sliceL r (tOff M.summands j) ((M.S j).a * (M.S j).b * (M.S j).field.deg) := by
  have hg : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2
  simp only [projS, hg]
  rfl

/-- **The candidate span decodes to fixed matrices.** -/
theorem candSpan_fixed (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p)
    (hp2 : R.p = 2) (hk : ∀ j, (M.S j).kind ≤ 5)
    (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b) (hJ : ∀ j, FormOK (M.S j))
    {ρ₁ : ∀ j, R.grp →* GL (Fin (M.S j).a) (M.S j).L}
    {ρ₂ : ∀ j, R.grp →* GL (Fin (M.S j).b) (M.S j).L}
    (hB₁ : ∀ j, R.BasicOK (M.S j).field (M.S j).a (M.S j).src₁ (M.S j).coord₁ (ρ₁ j))
    (hB₂ : ∀ j, R.BasicOK (M.S j).field (M.S j).b (M.S j).src₂ (M.S j).coord₂ (ρ₂ j))
    (hK : ∀ j, (M.S j).KindOK (ρ₁ j) (ρ₂ j))
    (hrel : M.relSub R.p ≤ fixedSub (M.rep ρ₁ ρ₂)) (j : Fin M.s) (htrk : trk (M.S j) = true)
    {u : Fin ((M.S j).a * (M.S j).b * (M.S j).field.deg) → ZMod R.p}
    (hu : u ∈ spanVecs (decFp R.p) ((M.S j).a * (M.S j).b * (M.S j).field.deg)
      (projS M.summands (relA R.p M.summands M.rel) j)) (g : R.grp) :
    (ρ₁ j g : Matrix (Fin (M.S j).a) (Fin (M.S j).a) (M.S j).L) * Coord R.p (M.S j) u *
      (ρ₂ j g : Matrix (Fin (M.S j).b) (Fin (M.S j).b) (M.S j).L)ᵀ = Coord R.p (M.S j) u := by
  have hP : ∀ j, (M.S j).field.p = R.p := fun j => (hfield j).2
  rw [projS_eq] at hu
  refine fixed_of_span (hP j) (ρ₁ j) (ρ₂ j) (fun r' hr' g => ?_) hu g
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  rw [Coord_sliceL_trk (R := R) M r j]
  have hmem : M.unflat (V[M.dim] r) ∈ M.den R.p :=
    unflat_mem_den_of_span M hfield hp2 hk hab hJ (Submodule.subset_span ⟨r, hr, rfl⟩)
  obtain ⟨d, hd, c, hc, hdc⟩ := AddSubgroup.mem_sup.1 hmem
  rw [← hdc]
  have hcj : (ρ₁ j g : Matrix _ _ (M.S j).L) * trkC (M.S j) (c j) *
      (ρ₂ j g : Matrix _ _ (M.S j).L)ᵀ = trkC (M.S j) (c j) := by
    have h := congrFun (hrel hc g) j
    unfold trkC
    split_ifs
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  have hdj := den_trk_fixed (M.S j) (hB₁ j) (hB₂ j) (hK j) htrk (hd j (Set.mem_univ _)) g
  have hadd : trkC (M.S j) ((d + c) j) = trkC (M.S j) (d j) + trkC (M.S j) (c j) := by
    unfold trkC; split_ifs <;> rfl
  rw [hadd, Matrix.mul_add, Matrix.add_mul, hdj, hcj]

end

end GroupIso.W10Shifts
