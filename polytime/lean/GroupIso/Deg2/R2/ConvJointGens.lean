import GroupIso.Deg2.R2.ConvLayer

/-!
# The conversion: the generators of the joint matrix image

`rewrite:step-evaluate` (step R2(a), the joint image `ρ_U : H → GL(⊕_a U_a)`). On calls satisfying the
invariants every joint generator matrix passes the invertibility test of `JP.gens`, so the
generators of the joint matrix image `H_J` are listed in the order of the generators of `H`.

* `vOf_le_origDim`: `v ≤ d` on calls satisfying the invariants.
* `jointGens_eq`: the generator list of `H_J`.
* `ssb_of_sectionBound`: the section bound of §5 implies the one of §7.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix

/-- `v ≤ d` on calls satisfying the invariants. -/
theorem vOf_le_origDim {R : RootPar} {f : CallSt} (hf : Pre f R) (hB : R.Bounds) :
    vOf f ≤ origDim f := by
  have h1 := hf.dimBudget
  have hd : origDim f = R.d := hf.d_eq
  have h2 : R.kap * vOf f ≤ R.kap * R.d := le_trans (Nat.le_add_left _ _) h1
  rw [hd]
  exact Nat.le_of_mul_le_mul_left h2 (by have := hB.one_le_kap; omega)

/-- **The generators of the joint matrix image** are the joint matrices of all generators. -/
theorem jointGens_eq {R : RootPar} {f : CallSt} (hf : Pre f R) (hB : R.Bounds) :
    (jointInst f).gens = (List.range f.1.gens.length).map (JP.mat (jpOf f)) := by
  have hvd := vOf_le_origDim hf hB
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρf, hρf'⟩ := hf.valid.rep
  show JP.gens (jpOf f) f.1.gens.length = _
  unfold JP.gens
  refine List.filter_eq_self.2 fun M hM => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hM
  obtain ⟨g, -, hg⟩ := GroupIso.Deg2.R2bStruct.gen_mem hvd hρf'
    hf.valid.perms hf.valid.reps_len (List.mem_range.1 hj)
  have hu : IsUnit (matLin f.1.field.p (origDim f) (JP.mat (jpOf f) j)) := by
    rw [← hg]; exact (Units.isUnit g)
  have hu' : IsUnit (decMat (decFp f.1.field.p) (origDim f) (origDim f) (JP.mat (jpOf f) j)) := by
    unfold matLin at hu
    exact (isUnit_map_iff (Matrix.toLinAlgEquiv' (R := ZMod f.1.field.p) (n := Fin (origDim f)))
      _).1 hu
  rw [beq_iff_eq]
  show FpLA.rank f.1.field.p (origDim f) (origDim f) (JP.mat (jpOf f) j) = origDim f
  rw [FpLA.rank_eq, Matrix.rank_of_isUnit _ hu', Fintype.card_fin]

/-- The section bound of §5 (`SectionBound`) implies the one of §7 (`SimpleSectionBound`). -/
theorem ssb_of_sectionBound {G : Type} [Group G] {T : ℕ} (h : SectionBound G T) :
    GroupIso.Deg2.SimpleSectionBound G T := by
  intro S _ hS hs _ hna
  obtain ⟨B₀, φ, hφ⟩ := hS
  exact h.of_surj B₀ φ hφ hs fun n _ => hna n

/-- If the value of every generator under `ρ` is a value of `R`, so is every value of `ρ`. -/
theorem exists_range_of_gens {m : ℕ} {gens : List (List ℕ)} {H M : Type} [Group H] [Monoid M]
    (ρ : genGroup m gens →* M) (R : H →* M)
    (hgen : ∀ j (hj : j < gens.length) σ (hσ : PermRep m gens[j] σ),
      ∃ x, R x = ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) :
    ∀ g, ∃ x, R x = ρ g := by
  rintro ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem σ hσ =>
    obtain ⟨l, hl, hσl⟩ := hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact hgen j hj σ hσl
  | one =>
    refine ⟨1, ?_⟩
    have e : (⟨1, Subgroup.one_mem _⟩ : genGroup m gens) = 1 := rfl
    rw [e, map_one, map_one]
  | mul σ τ hσ hτ ihσ ihτ =>
    obtain ⟨x, hx⟩ := ihσ
    obtain ⟨y, hy⟩ := ihτ
    refine ⟨x * y, ?_⟩
    have e : (⟨σ * τ, Subgroup.mul_mem _ hσ hτ⟩ : genGroup m gens) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
    rw [e, map_mul, map_mul, hx, hy]
  | inv σ hσ ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨x⁻¹, ?_⟩
    have e : (⟨σ⁻¹, Subgroup.inv_mem _ hσ⟩ : genGroup m gens) = (⟨σ, hσ⟩)⁻¹ := rfl
    rw [e]
    have h1 : R x⁻¹ * R x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : ρ ⟨σ, hσ⟩ * ρ (⟨σ, hσ⟩)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc R x⁻¹ = R x⁻¹ * (ρ ⟨σ, hσ⟩ * ρ (⟨σ, hσ⟩)⁻¹) := by rw [h2, mul_one]
      _ = (R x⁻¹ * R x) * ρ (⟨σ, hσ⟩)⁻¹ := by rw [hx, mul_assoc]
      _ = ρ (⟨σ, hσ⟩)⁻¹ := by rw [h1, one_mul]

/-- **A representation whose values are values of a representation with bounded image.** If
every value of `ρ : G → M` is a value of `R : H → M` and the unit image of `R` satisfies the
section bound, then so does `G` modulo the kernel of `ρ`. -/
theorem ssb_quot_of_range {G H M : Type} [Group G] [Group H] [Monoid M] {T : ℕ} (ρ : G →* M)
    (R : H →* M) (hR : SectionBound R.toHomUnits.range T) (h : ∀ g, ∃ x, R x = ρ g) :
    GroupIso.Deg2.SimpleSectionBound (G ⧸ ρ.toHomUnits.ker) T := by
  have hle : ρ.toHomUnits.range ≤ R.toHomUnits.range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := h g
    exact ⟨x, Units.ext hx⟩
  have h1 : SectionBound ρ.toHomUnits.range T :=
    (hR.subgroup (ρ.toHomUnits.range.subgroupOf R.toHomUnits.range)).congr
      (Subgroup.subgroupOfEquivOfLe hle)
  have h2 := ssb_of_sectionBound h1
  exact h2.of_surjective (QuotientGroup.quotientKerEquivRange ρ.toHomUnits).symm.toMonoidHom
    (QuotientGroup.quotientKerEquivRange ρ.toHomUnits).symm.surjective

end GroupIso.Deg2.W3Convert
