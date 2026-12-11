import GroupIso.ThreeTensor.Alg3.CubicTgtRep
import GroupIso.ThreeTensor.Alg3.W7Cubic.Shape

/-!
# A cubic component of the head tensor module is a computed target

Helper for `GroupIso.W4Cubic.cubic_targets_detect` (`cubic:detection`). Over `F_p` the Frobenius twists of `def:frobenius-twist` act trivially, and the
target of the triple of slots `(k_i, ¬dual_i)` is `X_{s₁}^* ⊗ X_{s₂}^* ⊗ X_{s₃}^*`, the dual of a
slot `(k, b)` being `X_k` for `b` and `X_k^*` otherwise. Hence a component `[f₁, f₂, f₃]` of the
tensor module of a head instance (`HeadInst.Valid.fixedCopies`) is, as an `Ĥ`-module, the
coordinate tensor module of the target `tgtInst y (tripOf f₁ f₂ f₃)` (`comp_target_equiv`).

* `factorMat_zmod`: twists are trivial over `ZMod p`;
* `slot_factor`: the contragredient of the slot `(k, ¬b)` is the factor `(k, b)`;
* `comp_target_equiv`: the equivariant identification of the component with the target.
-/

namespace GroupIso.W7Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W4Cubic

/-- The slot whose dual is the factor `f` (twists are dropped: they act trivially over `F_p`). -/
def slotOf (f : Factor) : Slot := (f.idx, !f.dual)

/-- The triple of slots whose target is the component `[f₁, f₂, f₃]`. -/
def tripOf (f₁ f₂ f₃ : Factor) : Trip := (slotOf f₁, slotOf f₂, slotOf f₃)

theorem slotOf_mem {L : ℕ} {f : Factor} (h : f.idx < L) : slotOf f ∈ catalog L := by
  refine List.mem_flatMap.2 ⟨f.idx, List.mem_range.2 h, ?_⟩
  cases f.dual <;> simp [slotOf]

theorem tripOf_mem {L : ℕ} {f₁ f₂ f₃ : Factor} (h₁ : f₁.idx < L) (h₂ : f₂.idx < L)
    (h₃ : f₃.idx < L) : tripOf f₁ f₂ f₃ ∈ triples L :=
  List.mem_flatMap.2 ⟨_, slotOf_mem h₁, List.mem_flatMap.2 ⟨_, slotOf_mem h₂,
    List.mem_map.2 ⟨_, slotOf_mem h₃, rfl⟩⟩⟩

/-- Frobenius twists act trivially over `ZMod p`. -/
theorem factorMat_zmod {p : ℕ} [Fact p.Prime] (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (f : Factor) :
    factorMat p d M f = if f.dual then ((M f.idx)⁻¹)ᵀ else M f.idx := by
  have hmap : (M f.idx).map (· ^ (p ^ f.twist)) = M f.idx := by
    ext i j
    simp only [Matrix.map_apply]
    induction f.twist with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  unfold factorMat
  simp only [hmap]

variable {y : HeadInst}

/-- The contragredient of the slot `(k, ¬b)` is the factor `(k, b)`. -/
theorem slot_factor (hp : y.p.Prime) (ρN : NatRep y) (g : y.base.H) (f : Factor) :
    ((slotHom y ρN (slotOf f) g)⁻¹)ᵀ = factorMat y.p y.nd (fun k => ρN k g) f := by
  have : Fact y.p.Prime := ⟨hp⟩
  obtain ⟨k, b, r⟩ := f
  rw [factorMat_zmod]
  cases b
  · show (((ρN k g⁻¹)ᵀ)⁻¹)ᵀ = ρN k g
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, rho_inv_eq, inv_inv]
  · show ((ρN k g)⁻¹)ᵀ = ((ρN k g)⁻¹)ᵀ
    rfl

/-- The action on a target, as a Kronecker product of contragredients. -/
theorem tgt_L_kron (hp : y.p.Prime) (τ : Trip)
    (ρ : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p))
    (g : (tgtInst y τ).base.H) :
    (tgtInst y τ).base.L ρ g = blockSum (kron ((ρ 0 g)⁻¹)ᵀ (kron ((ρ 1 g)⁻¹)ᵀ
      (kron ((ρ 2 g)⁻¹)ᵀ 1))) (1 : Matrix (Fin 0) (Fin 0) (ZMod (tgtInst y τ).p)) := by
  have : Fact (tgtInst y τ).p.Prime := ⟨hp⟩
  show blockSum (kron _ (kron _ (kron _ 1))) 1 = _
  rw [factorMat_dual, factorMat_dual, factorMat_dual]
  rfl

theorem tgt_D_eq (f₁ f₂ f₃ : Factor) :
    (tgtInst y (tripOf f₁ f₂ f₃)).base.D = compDim y.nd [f₁, f₂, f₃] + 0 := rfl

/-- **A cubic component is a computed target**: the coordinates of the component `[f₁, f₂, f₃]`
of a tensor module over the natural modules and of the target `tgtInst y (tripOf f₁ f₂ f₃)`
agree, equivariantly for `Ĥ`. -/
theorem comp_target_equiv (hp : y.p.Prime) (ρN : NatRep y) (f₁ f₂ f₃ : Factor) :
    ∃ Ψ : (Fin (compDim y.nd [f₁, f₂, f₃]) → ZMod y.p) ≃ₗ[ZMod y.p]
        (Fin (tgtInst y (tripOf f₁ f₂ f₃)).base.D → ZMod y.p),
      ∀ (g : y.base.H) (v : Fin (compDim y.nd [f₁, f₂, f₃]) → ZMod y.p),
        Ψ (compMat y.p y.nd (fun k => ρN k g) [f₁, f₂, f₃] *ᵥ v) =
          (tgtInst y (tripOf f₁ f₂ f₃)).base.L (tgtRep y (tripOf f₁ f₂ f₃) ρN) g *ᵥ Ψ v := by
  have : Fact y.p.Prime := ⟨hp⟩
  set n := compDim y.nd [f₁, f₂, f₃]
  let e : Fin n ≃ Fin (tgtInst y (tripOf f₁ f₂ f₃)).base.D :=
    (finCongr (tgt_D_eq (y := y) f₁ f₂ f₃).symm)
  refine ⟨(LinearEquiv.funCongrLeft (ZMod y.p) (ZMod y.p) e).symm, fun g v => ?_⟩
  have hL : (tgtInst y (tripOf f₁ f₂ f₃)).base.L (tgtRep y (tripOf f₁ f₂ f₃) ρN) g =
      blockSum (compMat y.p y.nd (fun k => ρN k g) [f₁, f₂, f₃])
        (1 : Matrix (Fin 0) (Fin 0) (ZMod y.p)) := by
    refine (tgt_L_kron hp (tripOf f₁ f₂ f₃) (tgtRep y (tripOf f₁ f₂ f₃) ρN) g).trans ?_
    show blockSum (kron ((slotHom y ρN (slotOf f₁) g)⁻¹)ᵀ (kron ((slotHom y ρN (slotOf f₂) g)⁻¹)ᵀ
      (kron ((slotHom y ρN (slotOf f₃) g)⁻¹)ᵀ 1))) 1 = _
    rw [slot_factor hp, slot_factor hp, slot_factor hp]
    rfl
  have he : ∀ (w : Fin n → ZMod y.p) (r : Fin n),
      (LinearEquiv.funCongrLeft (ZMod y.p) (ZMod y.p) e).symm w (Fin.castAdd 0 r) = w r := by
    intro w r
    obtain ⟨x, rfl⟩ := (LinearEquiv.funCongrLeft (ZMod y.p) (ZMod y.p) e).surjective w
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.funCongrLeft_apply]
    rfl
  funext i
  obtain ⟨r, rfl⟩ : ∃ r : Fin n, Fin.castAdd 0 r = i := ⟨i, rfl⟩
  rw [hL]
  have h1 := blockSum_mulVec_castAdd' (compMat y.p y.nd (fun k => ρN k g) [f₁, f₂, f₃])
    (1 : Matrix (Fin 0) (Fin 0) (ZMod y.p))
    ((LinearEquiv.funCongrLeft (ZMod y.p) (ZMod y.p) e).symm v) r
  refine Eq.trans ?_ h1.symm
  exact he _ r

end GroupIso.W7Cubic
