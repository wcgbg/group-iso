import GroupIso.Classical.Alg.Cogen.W11.SumBase
import GroupIso.Classical.Alg.Cogen.PowModels

/-!
# Direct sums of characteristic-two target models

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`: "The target is a direct sum of
the listed matrix and tensor-square quotient modules"), namespace `GroupIso.W11Cogen`. The direct
sum of two target models of Definition `family:binary-target-models` is a
target model: the square and matrix summands of both, and the direct sum of the relation
subspaces (`binSum`, `isoAdd_binaryTargetModel_sum`).
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.W3Cogen

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p}

/-- The ambient space of the direct sum of two characteristic-two target models. -/
abbrev binSumAmb (Mo₁ Mo₂ : BinaryTargetModel Fs) : Type :=
  (∀ j : Fin (Mo₁.s₁ + Mo₂.s₁), (Sum.elim Mo₁.sq Mo₂.sq (finSumFinEquiv.symm j)).Amb) ×
    ∀ j : Fin (Mo₁.s₂ + Mo₂.s₂), Matrix (Fin (Sum.elim Mo₁.mat Mo₂.mat (finSumFinEquiv.symm j)).a)
      (Fin (Sum.elim Mo₁.mat Mo₂.mat (finSumFinEquiv.symm j)).b)
      (Sum.elim Mo₁.mat Mo₂.mat (finSumFinEquiv.symm j)).L

/-- The direct-sum structure of the ambient space. -/
abbrev binSumData (Mo₁ Mo₂ : BinaryTargetModel Fs) : BiData Mo₁.Amb Mo₂.Amb (binSumAmb Mo₁ Mo₂) :=
  prodBi (famBi (fun S : SqSummand Fs => S.Amb) Mo₁.sq Mo₂.sq)
    (famBi (fun S : MatSummand Fs => Matrix (Fin S.a) (Fin S.b) S.L) Mo₁.mat Mo₂.mat)

/-- The direct sum of two characteristic-two target models: the summands of both, and the direct
sum of the relation subspaces. -/
def binSum (Mo₁ Mo₂ : BinaryTargetModel Fs) : BinaryTargetModel Fs where
  s₁ := Mo₁.s₁ + Mo₂.s₁
  sq := fun j => Sum.elim Mo₁.sq Mo₂.sq (finSumFinEquiv.symm j)
  s₂ := Mo₁.s₂ + Mo₂.s₂
  mat := fun j => Sum.elim Mo₁.mat Mo₂.mat (finSumFinEquiv.symm j)
  C := (binSumData Mo₁ Mo₂).sub Mo₁.C Mo₂.C

theorem binSum_isRep (Mo₁ Mo₂ : BinaryTargetModel Fs) :
    (binSumData Mo₁ Mo₂).IsRep Mo₁.rep Mo₂.rep (binSum Mo₁ Mo₂).rep := by
  intro g y
  obtain ⟨h1, h2⟩ := famBi_get_map (fun S : SqSummand Fs => S.Amb) Mo₁.sq Mo₂.sq
    (fun S X => sqAct S g X) y.1 ((binSum Mo₁ Mo₂).rep g y).1 (fun _ => rfl)
  obtain ⟨h3, h4⟩ := famBi_get_map (fun S : MatSummand Fs => Matrix (Fin S.a) (Fin S.b) S.L)
    Mo₁.mat Mo₂.mat (fun S X => matAct S g X) y.2 ((binSum Mo₁ Mo₂).rep g y).2 (fun _ => rfl)
  exact ⟨Prod.ext h1 h3, Prod.ext h2 h4⟩

theorem binSum_num (Mo₁ Mo₂ : BinaryTargetModel Fs) :
    (binSumData Mo₁ Mo₂).sub Mo₁.num Mo₂.num = (binSum Mo₁ Mo₂).num := by
  rw [BinaryTargetModel.num, BinaryTargetModel.num, prodBi_sub]
  exact congrArg₂ AddSubgroup.prod
    (famBi_sub_pi (fun S : SqSummand Fs => S.Amb) Mo₁.sq Mo₂.sq _ _
      (fun z => (Sum.elim Mo₁.sq Mo₂.sq z).num) (fun _ => rfl) (fun _ => rfl))
    (famBi_sub_pi (fun S : MatSummand Fs => Matrix (Fin S.a) (Fin S.b) S.L) Mo₁.mat Mo₂.mat _ _
      (fun z => (Sum.elim Mo₁.mat Mo₂.mat z).num) (fun _ => rfl) (fun _ => rfl))

theorem binSum_den (Mo₁ Mo₂ : BinaryTargetModel Fs) :
    (binSumData Mo₁ Mo₂).sub Mo₁.den Mo₂.den = (binSum Mo₁ Mo₂).den := by
  rw [BinaryTargetModel.den, BinaryTargetModel.den, BiData.sub_sup, prodBi_sub,
    (famBi (fun S : MatSummand Fs => Matrix (Fin S.a) (Fin S.b) S.L) Mo₁.mat Mo₂.mat).sub_bot]
  exact congrArg (· ⊔ (binSumData Mo₁ Mo₂).sub Mo₁.C Mo₂.C) (congrArg (AddSubgroup.prod · ⊥)
    (famBi_sub_pi (fun S : SqSummand Fs => S.Amb) Mo₁.sq Mo₂.sq _ _
      (fun z => (Sum.elim Mo₁.sq Mo₂.sq z).den) (fun _ => rfl) (fun _ => rfl)))

/-- **Direct sums of characteristic-two target models.** If `N₁/Q₁` and `N₂/Q₂` are isomorphic
to target models, so is `N₁/Q₁ ⊕ N₂/Q₂`. -/
theorem isoAdd_binaryTargetModel_sum (Mo₁ Mo₂ : BinaryTargetModel Fs) (hV₁ : Mo₁.Valid)
    (hV₂ : Mo₂.Valid) {W₁ W₂ W' : Type*} [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W']
    (B : BiData W₁ W₂ W') {ρ₁ : Representation ℤ (ClProd Fs) W₁}
    {ρ₂ : Representation ℤ (ClProd Fs) W₂} {ρ' : Representation ℤ (ClProd Fs) W'}
    (h : B.IsRep ρ₁ ρ₂ ρ') {N₁ Q₁ : AddSubgroup W₁} {N₂ Q₂ : AddSubgroup W₂}
    (hi₁ : IsoAdd ρ₁ N₁ Q₁ Mo₁.rep Mo₁.num Mo₁.den)
    (hi₂ : IsoAdd ρ₂ N₂ Q₂ Mo₂.rep Mo₂.num Mo₂.den) :
    ∃ Mo : BinaryTargetModel Fs, Mo.Valid ∧
      IsoAdd ρ' (B.sub N₁ N₂) (B.sub Q₁ Q₂) Mo.rep Mo.num Mo.den := by
  have hR := binSum_isRep Mo₁ Mo₂
  refine ⟨binSum Mo₁ Mo₂, ?_, ?_⟩
  · change (binSumData Mo₁ Mo₂).sub Mo₁.C Mo₂.C ≤ _
    refine ((binSumData Mo₁ Mo₂).sub_mono hV₁ hV₂).trans ?_
    rw [BiData.sub_inf, binSum_num]
    exact inf_le_inf le_rfl (BiData.sub_le_fixedSub hR)
  · have := BiData.isoAdd h hR hi₁ hi₂
    rwa [binSum_num, binSum_den] at this

end GroupIso.W11Cogen
