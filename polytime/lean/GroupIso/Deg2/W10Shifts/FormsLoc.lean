import GroupIso.Deg2.W10Shifts.USpecE

/-!
# One characteristic-two branch: the local denominator modulo the `ℓ`-lines

For the form step of a branch (`family:projected-equation-construction`):

* `locDenAS_iff`: membership in `W8ClTwo.locDenAS`, summand by summand: the first copy of a `T/A`
  or `I_0` summand lies in `A`, every other coordinate vanishes;
* `vSum`: the coordinates of `g·x - z` in the summand `j`;
* `locA_iff`: for `g ∈ D`, `g·x - z ∈ locDenA` exactly when every summand satisfies
  `W9Forms.SumCond` (the conditions matched by the instance of `cor:form-tuples-char2`).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl

noncomputable section

/-- **Membership in `locDenAS`** (`family:projected-equation-construction`), for a summand of kind at most `5` whose
square kinds have `a = b`. -/
theorem locDenAS_iff (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hk : S.kind ≤ 5) (hab : 2 ≤ S.kind → S.a = S.b) (Y : S.Amb) :
    Y ∈ W8ClTwo.locDenAS S ↔
      (∀ h : S.a = S.b, isQ S = true → sqC h Y.1 ∈ altSub) ∧ (isQ S = false → Y.1 = 0) ∧
        Y.2 = 0 := by
  obtain ⟨Y₁, Y₂⟩ := Y
  have hsq0 : ∀ h : S.a = S.b, ∀ Z : S.Mat, sqC h Z = 0 ↔ Z = 0 := by
    intro h Z
    constructor
    · intro hZ
      ext x y
      have := congrFun (congrFun hZ x) (Fin.cast h.symm y)
      simpa [sqC] using this
    · rintro rfl; ext; simp [sqC]
  have hview : ∀ h : S.a = S.b, S.sqView h (Y₁, Y₂) = (sqC h Y₁, sqC h Y₂) := fun _ => rfl
  unfold W8ClTwo.locDenAS isQ
  rcases hkind : S.kind with _ | _ | _ | _ | _ | _ | k
  · simp
  · simp
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
      W8ClTwo.sqLocA, SumPres.sqKindOf, Submodule.mem_bot, hview, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero, hsq0]
    simp
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
      W8ClTwo.sqLocA, SumPres.sqKindOf, Submodule.mem_prod, Submodule.mem_bot, hview, hsq0]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ _ => h1, by simp, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1 h rfl, h2⟩
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
      W8ClTwo.sqLocA, SumPres.sqKindOf, Submodule.mem_bot, hview, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero, hsq0]
    simp
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
      W8ClTwo.sqLocA, SumPres.sqKindOf, Submodule.mem_prod, Submodule.mem_bot, hview, hsq0]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ _ => h1, by simp, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1 h rfl, h2⟩
  · omega

variable {J : QTMTInst} [hR : Fact (toRR J).p.Prime]

local notation "R" => toRR J
local notation "V[" n "] " v => decVec (decFp J.field.p) n v

/-- **The coordinates of `g·x - z` in the summand `j`.** -/
theorem vSum (o : ReprRedOut) (x z : FVec)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    {ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
    {ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}
    (hacts : ModelActs R o ρ₁ ρ₂)
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR J).p)
    (g : (toRR J).grp) (j : Fin o.model.s) :
    (o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) -
      o.model.unflat (V[o.model.dim] z)) j =
      (Coord (toRR J).p (o.model.S j) (Rhat R (o.model.S j) g *ᵥ fst₁ J.field.p o x j -
        fst₁ J.field.p o z j),
       Coord (toRR J).p (o.model.S j) (Rhat R (o.model.S j) g *ᵥ snd₁ J.field.p o x j -
        snd₁ J.field.p o z j)) := by
  have hrep : ∀ (X : o.model.Amb), o.model.rep ρ₁ ρ₂ g X j =
      (((ρ₁ j g : GL _ _) : Matrix _ _ _) * (X j).1 * ((ρ₂ j g : GL _ _) : Matrix _ _ _)ᵀ,
        ((ρ₁ j g : GL _ _) : Matrix _ _ _) * (X j).2 * ((ρ₂ j g : GL _ _) : Matrix _ _ _)ᵀ) :=
    fun X => rfl
  rw [Pi.sub_apply, hrep]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    rw [@unflat_fst (toRR J) o.model x j, @unflat_fst (toRR J) o.model z j,
      Coord_sub' (hfield j).2, Coord_Rhat (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2]
  · simp only [Prod.snd_sub]
    rw [@unflat_snd (toRR J) o.model x j, @unflat_snd (toRR J) o.model z j,
      Coord_sub' (hfield j).2, Coord_Rhat (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2]

/-- **The branch condition modulo the `ℓ`-lines, summand by summand** (`family:projected-equation-construction`):
for `g ∈ D`, `g·x - z ∈ locDenA` exactly when every summand satisfies `SumCond`. -/
theorem locA_iff (o : ReprRedOut) (x z : FVec)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    {ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
    {ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}
    (hacts : ModelActs R o ρ₁ ρ₂)
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR J).p)
    (hk : ∀ j, (o.model.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (o.model.S j).kind →
      (o.model.S j).a = (o.model.S j).b) (g : (toRR J).grp) :
    o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) - o.model.unflat (V[o.model.dim] z) ∈
        W8ClTwo.locDenA o.model ↔ ∀ j, SumCond o x z g j := by
  simp only [W8ClTwo.locDenA, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun j => ?_
  rw [vSum o x z hacts hfield g j, locDenAS_iff _ (hk j) (hab j)]
  simp only [SumCond, Coord_eq_zero_iff (hfield j).1 (hfield j).2, sub_eq_zero]

end

end GroupIso.W10Shifts
