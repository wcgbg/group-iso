import GroupIso.Classical.Alg.Cogen.W20.SqDualT

/-!
# One square component: equivariant maps from the dual of `A_ρ` to the untwisted square

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-images`, `family:representation-reduction`),
namespace `GroupIso.W20CogenSL`. For `f ∈ D(A_ρ)` (square component of a special linear factor,
`p = 2`), `fK f` is the `L`-linear functional on `End_{K[x]}(T)` with
`Tr(λ · fK f (b)) = f(lift(λ b))` (the field-trace pairing of `family:binary-images`). It is
compatible with the actions (`fK_equivariant`), so the maps `piT`, `piS` of `W15Cogen.SqDual`
(the injective models `T` and `T/A`, `family:general-linear-symplectic-unitary-tensor-squares`) give equivariant maps from `D(A_ρ)`:

* `piTF M`: `f ↦ piT M (fK f)`, into `T` (`piTF_equivariant`);
* `piSF k`: `f ↦ piS E_kk (fK f)`, into `T` modulo the alternating matrices
  (`piSF_equivariant`), and `piXF k`: its image `P + Pᵀ` under `x = 1 + τ`, which is equivariant
  into `T` (`piXF_equivariant`).

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a δ t₁ t₂).p]
  [Algebra (ZMod I.p) L]

local notation "𝒥" => sqJ I a δ t₁ t₂

variable (hp : I.p = 2) (S : SqData (sqJ I a δ t₁ t₂) a L)

omit hcI [Algebra (ZMod I.p) L] in
theorem mulT_smul (c : L) (b : sqC L S.n) (x : kD 𝒥) : mulT S (c • b) x = c • mulT S b x := by
  apply Subtype.ext
  simp [mulT]

omit hcI in
theorem algebraMap_smul_sqC (r : ZMod I.p) (c : L) (b : sqC L S.n) :
    (r • c) • b = cL (p := I.p) (L := L) r • (c • b) := by
  rw [Algebra.smul_def, ← cL_eq_algebraMap, mul_smul]

/-- `λ ↦ f(lift(λ b))`. -/
noncomputable def phiF (f : DualA 𝒥) (b : sqC L S.n) : Module.Dual (ZMod I.p) L where
  toFun c := f.toDual (lift hp S (c • b))
  map_add' c c' := by rw [add_smul, lift_add, map_add]
  map_smul' r c := by
    rw [algebraMap_smul_sqC, lift_smulF, map_smul]
    rfl

omit hcI in
theorem phiF_add_b (f : DualA 𝒥) (b b' : sqC L S.n) :
    phiF hp S f (b + b') = phiF hp S f b + phiF hp S f b' :=
  LinearMap.ext fun c => by
    simp only [phiF, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add, lift_add,
      map_add]

omit hcI in
theorem phiF_smul_b (f : DualA 𝒥) (c : L) (b : sqC L S.n) (y : L) :
    phiF hp S f (c • b) y = phiF hp S f b (y * c) := by
  simp only [phiF, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]

/-- **The defining-field functional of `f ∈ D(A_ρ)`** on `End_{K[x]}(T)`. -/
noncomputable def fK (f : DualA 𝒥) : Module.Dual L (sqC L S.n) where
  toFun b := sharp (phiF hp S f b)
  map_add' b b' := by rw [phiF_add_b, sharp_add]
  map_smul' c b := by
    refine sharp_eq fun y => ?_
    rw [phiF_smul_b, ← trace_sharp_mul (phiF hp S f b) (y * c), RingHom.id_apply, smul_eq_mul]
    ring_nf

omit hcI in
theorem fK_apply (f : DualA 𝒥) (b : sqC L S.n) : fK hp S f b = sharp (phiF hp S f b) := rfl

omit hcI in
/-- `Tr(fK f (b)) = f(lift b)`. -/
theorem trace_fK (f : DualA 𝒥) (b : sqC L S.n) :
    Algebra.trace (ZMod I.p) L (fK hp S f b) = f.toDual (lift hp S b) := by
  have := trace_sharp_mul (phiF hp S f b) 1
  rw [mul_one] at this
  rw [fK_apply, this]
  simp [phiF]

omit hcI in
theorem fK_add (f f' : DualA 𝒥) : fK hp S (f + f') = fK hp S f + fK hp S f' := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.add_apply, fK_apply, fK_apply, fK_apply, ← sharp_add]
  congr 1

omit hcI in
theorem fK_zero : fK hp S (0 : DualA 𝒥) = 0 := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.zero_apply, fK_apply]
  have : phiF hp S 0 b = 0 := LinearMap.ext fun c => DualReg.zero_apply _
  rw [this, sharp_zero]

omit hcI in
/-- **`fK` is equivariant**: `fK (g f) (b) = fK f (b ∘ g|_T)`. -/
theorem fK_equivariant (g : (𝒥).grp) (f : DualA 𝒥) (b : sqC L S.n) :
    fK hp S (σA 𝒥 g f) b = fK hp S f (mulT S b (MonoidAlgebra.of _ _ g)) := by
  rw [fK_apply, fK_apply]
  congr 1
  refine LinearMap.ext fun c => ?_
  simp only [phiF, LinearMap.coe_mk, AddHom.coe_mk, σA_apply, DualReg.smul_apply]
  rw [← elemOf_of, lift_mul_elemOf, mulT_smul]

omit hcI in
/-- If `fK f = 0` then `f` vanishes on `End_{K[x]}(T) ⊆ A_ρ`. -/
theorem fK_eq_zero {f : DualA 𝒥} (h : fK hp S f = 0) (b : sqC L S.n) :
    f.toDual (lift hp S b) = 0 := by
  rw [← trace_fK, h, LinearMap.zero_apply, map_zero]

/-! ### The equivariant maps -/

omit hcI [Algebra (ZMod I.p) L] in
/-- The action of `x` on the embedded untwisted square. -/
theorem emb0_act (x : kD 𝒥) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x)
        (emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ) Y) =
      emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ) (actT S.ρ δ 0 x Y) := by
  have e : ∀ Y : Matrix (Fin S.n) (Fin S.n) L, emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ) Y =
      flatJ I a δ t₁ t₂ ((psiE S.hf (S.hU δ)).symm (Pi.single ⟨0, S.hf1⟩ Y)) := fun _ => rfl
  rw [e, e, toLin'_flat]
  congr 1
  apply (psiE S.hf (S.hU δ)).injective
  rw [AddEquiv.apply_symm_apply]
  funext j
  rw [psiE_apply, psi_aN S.ρ _ (S.hint δ), ← psiE_apply S.hf (S.hU δ), AddEquiv.apply_symm_apply]
  by_cases hj : j = ⟨0, S.hf1⟩
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, actT_zeroY]

omit hcI [Algebra (ZMod I.p) L] in
theorem emb0_repM (g : (𝒥).grp) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    (𝒥).repM g (emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ) Y) =
      emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ) (actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) Y) := by
  rw [← emb0_act, actM_of]
  rfl

omit hcI [Algebra (ZMod I.p) L] in
theorem emb0_injective : Function.Injective (emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ)) := by
  intro Y Y' h
  have e : ∀ Y : Matrix (Fin S.n) (Fin S.n) L, psiE S.hf (S.hU δ) ((flatJ I a δ t₁ t₂).symm
      (emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ) Y)) ⟨0, S.hf1⟩ = Y := by
    intro Y
    change psiE S.hf (S.hU δ) ((flatJ I a δ t₁ t₂).symm (flatJ I a δ t₁ t₂
      ((psiE S.hf (S.hU δ)).symm (Pi.single ⟨0, S.hf1⟩ Y)))) ⟨0, S.hf1⟩ = Y
    rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply, Pi.single_eq_same]
  rw [← e Y, ← e Y', h]

omit hcI [Algebra (ZMod I.p) L] in
theorem piT_add (M : Matrix (Fin S.n) (Fin S.n) L) (u v : Module.Dual L (sqC L S.n)) :
    piT M (u + v) = piT M u + piT M v := by
  ext i j
  simp [piT]

/-- `f ↦ piT M (fK f)`. -/
noncomputable def piTF (M : Matrix (Fin S.n) (Fin S.n) L) :
    DualA 𝒥 →+ Matrix (Fin S.n) (Fin S.n) L where
  toFun f := piT M (fK hp S f)
  map_zero' := by
    rw [fK_zero]
    ext i j
    simp [piT]
  map_add' f f' := by rw [fK_add, piT_add]

omit hcI in
theorem piTF_equivariant (M : Matrix (Fin S.n) (Fin S.n) L) (g : (𝒥).grp) (f : DualA 𝒥) :
    piTF hp S M (σA 𝒥 g f) = actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piTF hp S M f) := by
  change piT M (fK hp S (σA 𝒥 g f)) = actTL S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piT M (fK hp S f))
  refine piT_equivariant M _ _ (actTL_zero_mem S.ρ _) fun b hb => ?_
  rw [fK_equivariant]
  rfl

omit hcI [Algebra (ZMod I.p) L] in
theorem piS_add (u v : Module.Dual L (sqC L S.n)) (k : Fin S.n) :
    piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : L)) (u + v) =
      piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : L)) u +
        piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : L)) v := by
  ext i j
  simp only [piS, Matrix.of_apply, Matrix.add_apply, LinearMap.add_apply]
  split_ifs <;> simp

/-- `f ↦ piS E_kk (fK f)`. -/
noncomputable def piSF (k : Fin S.n) : DualA 𝒥 →+ Matrix (Fin S.n) (Fin S.n) L where
  toFun f := piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : L)) (fK hp S f)
  map_zero' := by
    rw [fK_zero]
    ext i j
    simp only [piS, Matrix.of_apply, LinearMap.zero_apply, Matrix.zero_apply]
    split_ifs <;> rfl
  map_add' f f' := by rw [fK_add, piS_add]

omit hcI in
theorem piSF_equivariant (k : Fin S.n) (g : (𝒥).grp) (f : DualA 𝒥) :
    piSF hp S k (σA 𝒥 g f) - actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piSF hp S k f) ∈
      (altSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L)) := by
  change piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : L)) (fK hp S (σA 𝒥 g f)) -
    actTL S.ρ δ 0 (MonoidAlgebra.of _ _ g)
      (piS (Matrix.single k k 1) (Matrix.transpose_single k k (1 : L)) (fK hp S f)) ∈ _
  refine @piS_equivariant L _ S.n (charP_two_of hp) _ _ _ _ _ (actTL_zero_mem S.ρ _)
    fun b hb => ?_
  rw [fK_equivariant]
  rfl

omit hcI [Algebra (ZMod I.p) L] in
theorem alt_add_transpose (hp : I.p = 2) {Z : Matrix (Fin S.n) (Fin S.n) L}
    (hZ : Z ∈ (altSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L))) : Z + Zᵀ = 0 := by
  obtain ⟨W, rfl⟩ := hZ
  have h2 : (2 : L) = 0 := by
    have := (charP_two_of (L := L) hp)
    exact CharTwo.two_eq_zero
  change (W + Wᵀ) + (W + Wᵀ)ᵀ = 0
  rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm Wᵀ W, ← two_smul L, h2,
    zero_smul]

/-- `f ↦ P + Pᵀ`, `P = piS E_kk (fK f)`: the image of the `T/A` component under `x = 1 + τ`. -/
noncomputable def piXF (k : Fin S.n) : DualA 𝒥 →+ Matrix (Fin S.n) (Fin S.n) L where
  toFun f := piSF hp S k f + (piSF hp S k f)ᵀ
  map_zero' := by simp
  map_add' f f' := by simp only [map_add, Matrix.transpose_add]; abel

omit hcI in
theorem piXF_equivariant (k : Fin S.n) (g : (𝒥).grp) (f : DualA 𝒥) :
    piXF hp S k (σA 𝒥 g f) = actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piXF hp S k f) := by
  change piSF hp S k (σA 𝒥 g f) + (piSF hp S k (σA 𝒥 g f))ᵀ =
    actT S.ρ δ 0 _ (piSF hp S k f + (piSF hp S k f)ᵀ)
  set Z := piSF hp S k (σA 𝒥 g f) - actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piSF hp S k f)
  have hZ := alt_add_transpose S hp (piSF_equivariant hp S k g f)
  have e : piSF hp S k (σA 𝒥 g f) =
      actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piSF hp S k f) + Z := by
    simp [Z]
  rw [e, actT_addY, Matrix.transpose_add, ← actT_zero_transpose]
  rw [show actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piSF hp S k f) + Z +
      (actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piSF hp S k f)ᵀ + Zᵀ) =
      actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piSF hp S k f) +
        actT S.ρ δ 0 (MonoidAlgebra.of _ _ g) (piSF hp S k f)ᵀ + (Z + Zᵀ) by abel, hZ, add_zero]

end GroupIso.W20CogenSL
