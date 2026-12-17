import GroupIso.Deg2.W9Forms.SpecB

/-!
# The form equations of one characteristic-two branch: validity and the equations of `D`

* `formInst_validFq`: the instance is valid for `cor:form-tuples-char2`;
* `SumCond`: the conditions on one summand matched by the instance (`family:projected-equation-construction`):
  the first copy exactly, or modulo `A` for `T/A` and `I_0`, and the second copy exactly;
* `sol_iff`: for `g ∈ D`, `Γw g` solves the instance exactly when `SumCond` holds for every
  summand.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl

noncomputable section

variable {J : QTMTInst} [hR : Fact (toRR J).p.Prime]

local notation "R" => toRR J
local notation "M[" n ", " m "] " A => decMat (decFp J.field.p) n m A
local notation "V[" n "] " v => decVec (decFp J.field.p) n v

/-- **The instance is valid** for `cor:form-tuples-char2` (over `F_2`, of size `2 Σ_i d_i + 1`,
with budget `p · budget² ≥ p^{2 Σ_i d_i + 1}`). -/
theorem formInst_validFq (hG : Good J) (hp2 : J.field.p = 2) (o : ReprRedOut) (x z : FVec) :
    (formInst J o x z).ValidFq := by
  have hwf : ∀ M ∈ (formInst J o x z).A ++ (formInst J o x z).B ++ (formInst J o x z).f ++
      (formInst J o x z).g, ∃ y, M = reshapeL J.field.p (wN J.dims) y := by
    intro M hM
    simp only [formInst, List.mem_append, List.mem_map, invForms, invQuad] at hM
    have hex : ∀ q ∈ exactL J o x z, (∃ y, q.1 = reshapeL J.field.p (wN J.dims) y) ∧
        ∃ y, q.2 = reshapeL J.field.p (wN J.dims) y := by
      intro q hq
      simp only [exactL, List.mem_flatMap, exactS, List.mem_append, List.mem_map] at hq
      obtain ⟨j, -, hj⟩ := hq
      rcases hj with hj | ⟨φ, -, rfl⟩
      · split_ifs at hj with h
        · simp at hj
        · obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hj
          exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    have hqd : ∀ q ∈ quadL J o x z, (∃ y, q.1 = reshapeL J.field.p (wN J.dims) y) ∧
        ∃ y, q.2 = reshapeL J.field.p (wN J.dims) y := by
      intro q hq
      simp only [quadL, List.mem_flatMap, quadS] at hq
      obtain ⟨j, -, hj⟩ := hq
      split_ifs at hj with h
      · obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hj
        exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · simp at hj
    rcases hM with (((⟨v, -, rfl⟩ | ⟨q, hq, rfl⟩) | (⟨v, -, rfl⟩ | ⟨q, hq, rfl⟩)) |
      (⟨v, -, rfl⟩ | ⟨q, hq, rfl⟩)) | (⟨v, -, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨v, rfl⟩
    · exact (hex q hq).1
    · exact ⟨v, rfl⟩
    · exact (hex q hq).2
    · exact ⟨v, rfl⟩
    · exact (hqd q hq).1
    · exact ⟨v, rfl⟩
    · exact (hqd q hq).2
  refine ⟨MTC.primePres_valid hG.rr.prime, hp2, ⟨by simp [formInst], by simp [formInst],
    fun M hM => ?_⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := hwf M hM
    exact wf_reshapeL (J := J) (wN J.dims) y
  · have hb := hG.rr.budget
    show J.field.p ^ (1 * wN J.dims) ≤ J.field.p * J.budget * J.budget
    simp only [wN, sumN_eq, one_mul]
    calc J.field.p ^ (2 * J.dims.sum + 1) = J.field.p * J.field.p ^ J.dims.sum *
          J.field.p ^ J.dims.sum := by ring
      _ ≤ J.field.p * J.budget * J.budget := by gcongr

/-- The size `a b f` of one copy of the summand `j`. -/
abbrev mJ (o : ReprRedOut) (j : Fin o.model.s) : ℕ :=
  (o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg

/-- The coordinates of the first copy of the summand `j` in `v`. -/
abbrev fst₁ (p : ℕ) (o : ReprRedOut) (v : FVec) (j : Fin o.model.s) : Fin (mJ o j) → ZMod p :=
  decVec (decFp p) (mJ o j) (sliceL v (o.model.off j) (mJ o j))

/-- The coordinates of the second copy of the summand `j` in `v`. -/
abbrev snd₁ (p : ℕ) (o : ReprRedOut) (v : FVec) (j : Fin o.model.s) : Fin (mJ o j) → ZMod p :=
  decVec (decFp p) (mJ o j) (sliceL v (o.model.off j + mJ o j) (mJ o j))

/-- **The conditions on one summand matched by the instance** (`family:projected-equation-construction`): the first
copy exactly (or modulo `A` for `T/A` and `I_0`), the second copy exactly. -/
def SumCond (o : ReprRedOut) [∀ j, Fact (o.model.S j).field.p.Prime]
    [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)] (x z : FVec) (g : (toRR J).grp)
    (j : Fin o.model.s) : Prop :=
  (∀ h : (o.model.S j).a = (o.model.S j).b, isQ (o.model.S j) = true →
    sqC h (Coord (toRR J).p (o.model.S j) (Rhat R (o.model.S j) g *ᵥ fst₁ J.field.p o x j -
      fst₁ J.field.p o z j)) ∈ altSub) ∧
  (isQ (o.model.S j) = false → Rhat R (o.model.S j) g *ᵥ fst₁ J.field.p o x j =
    fst₁ J.field.p o z j) ∧
  Rhat R (o.model.S j) g *ᵥ snd₁ J.field.p o x j = snd₁ J.field.p o z j

/-- The structure of a square summand (`SumPres.KindOK`, `SumPres.SqOK`). -/
def SqData (S : SumPres) : Prop :=
  S.a = S.b ∧ S.src₂ = S.src₁ ∧ S.coord₂ = S.coord₁ ∧ ∃ i δ, S.src₁ = some (i, δ)

/-- **The equations of the instance for an element of `D`** (`family:projected-equation-construction`). -/
theorem sol_iff (hG : Good J) (hp2 : J.field.p = 2) (o : ReprRedOut) (x z : FVec)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    {ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
    {ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}
    (hacts : ModelActs R o ρ₁ ρ₂)
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR J).p)
    (hsq : ∀ j, isQ (o.model.S j) = true → SqData (o.model.S j))
    (g : (toRR J).grp) :
    ΓwU (g : (toRR J).Amb) ∈ (formInst J o x z).SolSet (decFp J.field.p) ↔
      ∀ j, SumCond o x z g j := by
  have hRV := hG.rr
  rw [solSet_iff]
  have hF : ∀ f ∈ formsL J, (M[wN J.dims, wN J.dims] f) =
      (ΓwU (g : (toRR J).Amb) : Matrix _ _ _) * (M[wN J.dims, wN J.dims] f) *
        (ΓwU (g : (toRR J).Amb) : Matrix _ _ _)ᵀ :=
    fun f hf => (invForms_pres (toRR J) hf g.2).symm
  have hQ : ∀ f ∈ quadsL J, qPoly (M[wN J.dims, wN J.dims] f) =
      qPoly ((ΓwU (g : (toRR J).Amb) : Matrix _ _ _) * (M[wN J.dims, wN J.dims] f) *
        (ΓwU (g : (toRR J).Amb) : Matrix _ _ _)ᵀ) :=
    fun f hf => (invQuad_pres hp2 hf g.2).symm
  suffices key : ((∀ q ∈ exactL J o x z, (M[wN J.dims, wN J.dims] q.1) =
      (ΓwU (g : (toRR J).Amb) : Matrix _ _ _) * (M[wN J.dims, wN J.dims] q.2) *
        (ΓwU (g : (toRR J).Amb) : Matrix _ _ _)ᵀ) ∧
      ∀ q ∈ quadL J o x z, qPoly (M[wN J.dims, wN J.dims] q.1) =
        qPoly ((ΓwU (g : (toRR J).Amb) : Matrix _ _ _) * (M[wN J.dims, wN J.dims] q.2) *
          (ΓwU (g : (toRR J).Amb) : Matrix _ _ _)ᵀ)) ↔ ∀ j, SumCond o x z g j by
    exact ⟨fun ⟨⟨_, a⟩, ⟨_, b⟩⟩ => key.1 ⟨a, b⟩,
      fun h => ⟨⟨hF, (key.2 h).1⟩, ⟨hQ, (key.2 h).2⟩⟩⟩
  refine (and_congr (forall_exactL o x z (fun a b => (M[wN J.dims, wN J.dims] a) =
      (ΓwU (g : (toRR J).Amb) : Matrix _ _ _) * (M[wN J.dims, wN J.dims] b) *
        (ΓwU (g : (toRR J).Amb) : Matrix _ _ _)ᵀ))
    (forall_quadL o x z (fun a b => qPoly (M[wN J.dims, wN J.dims] a) =
      qPoly ((ΓwU (g : (toRR J).Amb) : Matrix _ _ _) * (M[wN J.dims, wN J.dims] b) *
        (ΓwU (g : (toRR J).Amb) : Matrix _ _ _)ᵀ)))).trans ?_
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  have hd1 := fun m off φ => (dataPair_decode (J := J) (x := x) (z := z) m off φ).1
  have hd2 := fun m off φ => (dataPair_decode (J := J) (x := x) (z := z) m off φ).2
  simp only [hd1, hd2]
  have hdata := fun xs zs => data_iff (hfield j).1 (hfield j).2 (hacts j).1 (hacts
      j).2 hRV g.2 xs zs
  rw [show (ΓwU (g : (toRR J).Amb) : Matrix _ _ _) = Γw R g from rfl]
  simp only [SumCond]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun hab hq => ?_, fun hq => (hdata _ _).1 fun φ hφ => (h1 hq φ hφ).symm,
      (hdata _ _).1 fun φ hφ => (h2 φ hφ).symm⟩
    obtain ⟨-, hsrc, hcoord, i, δ, hs⟩ := hsq j hq
    exact (quad_iff (hfield j).1 (hfield j).2 hp2 hab hsrc hcoord hs (hacts j).1 (hacts j).2 hRV
      g.2 _ _).1 fun φ hφ => (h3 hq φ hφ).symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun hq φ hφ => ((hdata _ _).2 (h2 hq) φ hφ).symm,
      fun φ hφ => ((hdata _ _).2 h3 φ hφ).symm⟩, fun hq φ hφ => ?_⟩
    obtain ⟨hab, hsrc, hcoord, i, δ, hs⟩ := hsq j hq
    exact ((quad_iff (hfield j).1 (hfield j).2 hp2 hab hsrc hcoord hs (hacts j).1 (hacts j).2 hRV
      g.2 _ _).2 (h1 hab hq) φ hφ).symm

theorem Coord_sub' {S : SumPres} (hp : S.field.p = (toRR J).p)
    (u v : Fin (S.a * S.b * S.field.deg) → ZMod (toRR J).p) :
    Coord (toRR J).p S (u - v) = Coord (toRR J).p S u - Coord (toRR J).p S v :=
  map_sub (AddMonoidHom.mk' (Coord (toRR J).p S) (Coord_add hp)) u v

theorem Coord_eq_zero_iff {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = (toRR J).p)
    (u : Fin (S.a * S.b * S.field.deg) → ZMod (toRR J).p) : Coord (toRR J).p S u = 0 ↔ u = 0 :=
  ⟨fun h => Coord_injective hV hp (h.trans (Coord_zero hp).symm), fun h => by
    rw [h, Coord_zero hp]⟩

/-- **The branch condition, summand by summand** (`family:projected-equation-construction`): for `g ∈ D`,
`g·x - z ∈ locDen` exactly when every summand satisfies `SumCond` and, for `I_0`, `ℓ` vanishes on
the first copy of `g·x - z`. -/
theorem loc_iff (o : ReprRedOut) (x z : FVec)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    {ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
    {ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}
    (hacts : ModelActs R o ρ₁ ρ₂)
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR J).p)
    (hk : ∀ j, (o.model.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (o.model.S j).kind →
      (o.model.S j).a = (o.model.S j).b) (g : (toRR J).grp) :
    o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) - o.model.unflat (V[o.model.dim] z) ∈
        W8ClTwo.locDen o.model ↔
      ∀ j, SumCond o x z g j ∧ ∀ h : (o.model.S j).a = (o.model.S j).b, (o.model.S j).kind = 5 →
        ellMat (o.model.S j).formMat (sqC h (Coord (toRR J).p (o.model.S j)
          (Rhat R (o.model.S j) g *ᵥ fst₁ J.field.p o x j - fst₁ J.field.p o z j))) = 0 := by
  simp only [W8ClTwo.locDen, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun j => ?_
  have e : (o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) -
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
      rw [@unflat_fst (toRR J) o.model x j, @unflat_fst (toRR J) o.model z j, Coord_sub' (hfield
          j).2,
        Coord_Rhat (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2]
    · simp only [Prod.snd_sub]
      rw [@unflat_snd (toRR J) o.model x j, @unflat_snd (toRR J) o.model z j, Coord_sub' (hfield
          j).2,
        Coord_Rhat (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2]
  rw [e, locDenS_iff _ (hk j) (hab j)]
  simp only [SumCond, Coord_eq_zero_iff (hfield j).1 (hfield j).2, sub_eq_zero]
  tauto

end

end GroupIso.W9Forms
