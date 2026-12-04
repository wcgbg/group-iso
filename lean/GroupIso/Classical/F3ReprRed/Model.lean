import GroupIso.Classical.F3ReprRed.Summand
import GroupIso.Classical.Alg.Defs

/-!
# `family:representation-reduction` (iii): the containing full classical groups act on the model

Clause (iii) of `family:representation-reduction` and the last sentence of
Definition `family:binary-target-models`: the characteristic-two target
presentations include formulas for the full classical groups acting on the natural, dual and
twisted tensor factors. These groups preserve the square denominators and fix the scalar
coordinates, hence preserve their linear relations (`family:representation-reduction`).

* `F3ReprRed.fullRep I M h`: the action of `h ∈ ∏_j GL(d_j, F_p)` on the ambient space of a
  presented model `M`, summand by summand by the formulas of the `D`-action (`sumAct`): on a summand
  with basic modules given by coordinates `ξ₁`, `ξ₂` it is `A ↦ X A Yᵀ` on both copies, with `X`,
  `Y` the matrices of `ξ₁ h^{(δ₁)} ξ₁⁻¹`, `ξ₂ h^{(δ₂)} ξ₂⁻¹` (`1` on trivial modules). The full
  groups of all summands of one factor are the common group `FullFp I i` (the summands are tied to
  the factor `i` by their source `(i, δ)`).
* `F3ReprRed.FullActOK I out`: for every `h ∈ ∏_j FullFp I j` (the product of the containing full
  classical groups, in the input coordinates; `FullFp I j` contains the transported full (polar)
  classical group of the factor for every classical witness, `F3ReprRed.fullPolar_le_fullFp`), `fullRep h` preserves the numerator and the
  denominator `⊕ den_j + C` of the listed model (so it acts on `E ≅ num / den` through `toModel`),
  `fullRep` is multiplicative, and on `D` it is the action of the model.
* `F3ReprRed.fullActOK_of_spec`: every answer satisfying the specification of
  `family:representation-reduction` with `p = 2` satisfies `FullActOK`.
-/

namespace GroupIso.F3ReprRed

open GroupIso.Classical Matrix

noncomputable section

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The action of `h` on the ambient space of a presented model, summand by summand. -/
def fullRep (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
    [∀ j, Fact (Irreducible (M.S j).field.toPoly)] (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p))
    (A : M.Amb) : M.Amb :=
  fun j => sumAct I (M.S j) h (A j)

/-- **The containing full classical groups act on the model** (`family:representation-reduction`, `family:binary-target-models`): for every `h` in the product of the full groups `FullFp I j` of the factors, the
action `fullRep h` given by the formulas of the `D`-action preserves the numerator and the
denominator `⊕_j den_j + C` of the listed model (so it is an action on `num / den ≅ E`); it is
multiplicative; and on the elements of `D` it is the action of the model. -/
def FullActOK (out : ReprRedOut) : Prop :=
  ∀ [∀ j, Fact (out.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (out.model.S j).field.toPoly)],
  ∀ h : (j : ℕ) → GL (Fin (I.d j)) (ZMod I.p), (∀ j, h j ∈ FullFp I j) →
    (∀ A ∈ out.model.num, fullRep I out.model h A ∈ out.model.num) ∧
    (∀ A ∈ out.model.den I.p, fullRep I out.model h A ∈ out.model.den I.p) ∧
    (∀ h' : (j : ℕ) → GL (Fin (I.d j)) (ZMod I.p), (∀ j, h' j ∈ FullFp I j) →
      ∀ A, fullRep I out.model (h * h') A = fullRep I out.model h (fullRep I out.model h' A)) ∧
    ∀ (ρ₁ : ∀ j, I.grp →* GL (Fin (out.model.S j).a) (out.model.S j).L)
      (ρ₂ : ∀ j, I.grp →* GL (Fin (out.model.S j).b) (out.model.S j).L),
      (∀ j, I.BasicOK (out.model.S j).field (out.model.S j).a (out.model.S j).src₁
        (out.model.S j).coord₁ (ρ₁ j)) →
      (∀ j, I.BasicOK (out.model.S j).field (out.model.S j).b (out.model.S j).src₂
        (out.model.S j).coord₂ (ρ₂ j)) →
      ∀ g A, fullRep I out.model (fun j => I.natGL j g) A = out.model.rep ρ₁ ρ₂ g A

/-- The transported matrices compose. -/
theorem sideMat_mul (hI : I.Valid) {F : FieldPres} (hF : F.p = I.p) [Fact F.p.Prime]
    [Fact (Irreducible F.toPoly)] {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat}
    {ρ : I.grp →* GL (Fin a) F.K} (hB : I.BasicOK F a src E ρ)
    (h h' : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j)
    (hh' : ∀ j, h' j ∈ FullFp I j) :
    sideMat I F a src E (h * h') = sideMat I F a src E h * sideMat I F a src E h' := by
  cases src with
  | none => simp [sideMat]
  | some s =>
    obtain ⟨i, δ⟩ := s
    obtain ⟨hi, hbij, heq⟩ := basic_some I hF hB
    rw [sideMat_some I hF, sideMat_some I hF, sideMat_some I hF]
    exact transport_mul I (i := i) (a := a) hI hi δ (L := F.K) (presAdd I F hF a (I.d i) E) hbij
      ρ heq h h' hh hh'

/-- **`family:representation-reduction` (iii)**: every answer satisfying the specification with
`p = 2` carries the actions of the containing full classical groups (`FullActOK`). -/
theorem fullActOK_of_spec (hI : I.Valid) (out : ReprRedOut) (hp : I.p = 2) (hS : I.Spec out) :
    FullActOK I out := by
  intro _ _ h hh
  obtain ⟨ρI, ρE, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hM⟩, -⟩ := hS
  obtain ⟨hfields, hM⟩ := hM
  obtain ⟨ρ₁, ρ₂, hB₁, hB₂, hK, -, hrel, -⟩ := hM
  have hfv : ∀ j, (out.model.S j).field.Valid ∧ (out.model.S j).field.p = I.p := fun j =>
    hfields _ (List.getElem_mem _)
  -- the summand-wise facts
  have hsum := fun j => sum_preserves I hI (out.model.S j) (hfv j).1 (hfv j).2 (hB₁ j) (hB₂ j)
    (hK j) h hh
  have hrep : ∀ (ρ₁ : ∀ j, I.grp →* GL (Fin (out.model.S j).a) (out.model.S j).L)
      (ρ₂ : ∀ j, I.grp →* GL (Fin (out.model.S j).b) (out.model.S j).L) g (A : out.model.Amb) j,
      out.model.rep ρ₁ ρ₂ g A j = ((ρ₁ j g).1 * (A j).1 * (ρ₂ j g).1ᵀ,
        (ρ₁ j g).1 * (A j).2 * (ρ₂ j g).1ᵀ) := fun _ _ _ _ _ => rfl
  -- `fullRep h` fixes the relations
  have hfix : ∀ c ∈ out.model.relSub I.p, fullRep I out.model h c = c := by
    intro c hc
    have hc' := (hrel hp hc).2
    funext j
    have e : ∀ g, out.model.rep ρ₁ ρ₂ g c j = c j := fun g => congrFun (hc' g) j
    simp only [hrep] at e
    have e1 := side_fixed I hI (hfv j).1 (hfv j).2 (hB₁ j) (hB₂ j) (c j).1
      (fun g => congrArg Prod.fst (e g)) h hh
    have e2 := side_fixed I hI (hfv j).1 (hfv j).2 (hB₁ j) (hB₂ j) (c j).2
      (fun g => congrArg Prod.snd (e g)) h hh
    exact Prod.ext e1 e2
  -- `fullRep h` as an additive map
  let φ : out.model.Amb →+ out.model.Amb :=
    { toFun := fullRep I out.model h
      map_zero' := funext fun j => (sumActHom I (out.model.S j) h).map_zero
      map_add' := fun A B => funext fun j => (sumActHom I (out.model.S j) h).map_add (A j) (B j) }
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun h' hh' A => ?_, fun σ₁ σ₂ hC₁ hC₂ g A => ?_⟩
  · -- numerator
    simp only [ModelPres.num, AddSubgroup.mem_pi, Set.mem_univ, forall_const] at hA ⊢
    exact fun j => (hsum j).1 _ (hA j)
  · -- denominator `⊕ den_j + C`
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hA
    change φ (y + z) ∈ _
    rw [map_add]
    refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ?_)
    · simp only [AddSubgroup.mem_pi, Set.mem_univ, forall_const] at hy ⊢
      exact fun j => (hsum j).2 _ (hy j)
    · change fullRep I out.model h z ∈ _
      rw [hfix z hz]
      exact hz
  · -- multiplicativity
    funext j
    have m1 := sideMat_mul I hI (hfv j).2 (hB₁ j) h h' hh hh'
    have m2 := sideMat_mul I hI (hfv j).2 (hB₂ j) h h' hh hh'
    simp only [fullRep, sumAct, m1, m2, Matrix.transpose_mul, Matrix.mul_assoc]
  · -- on `D`
    funext j
    simp only [fullRep, sumAct, hrep, sideMat_nat I (hfv j).2 (hC₁ j) g,
      sideMat_nat I (hfv j).2 (hC₂ j) g]

end

end GroupIso.F3ReprRed
