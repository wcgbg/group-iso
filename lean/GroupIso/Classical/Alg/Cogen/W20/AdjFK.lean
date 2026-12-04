import GroupIso.Classical.Alg.Cogen.W20.AdjElem
import GroupIso.Classical.Alg.Cogen.W20.SqDualT

/-!
# One adjoint component: maps from the dual of `A_ρ` to `gl_n` modulo scalars

A helper for `W17Cogen.envCoverK_fqOut_adjoint` (`family:matrix-enveloping-algebras-injective-quotients`, `family:binary-images`, `family:representation-reduction`),
namespace `GroupIso.W20CogenSL`. For the adjoint component of a special linear factor (`adjJ`,
`SqData`, `p = 2`), the chain blocks `R` lie in `A_ρ` (`liftA`). For `f ∈ D(A_ρ)` the `L`-linear
functional `fKA f` on `R` with `Tr(λ · fKA f (b)) = f(lift(λ b))` (the field-trace pairing of
`family:binary-images`, `family:chain-injectives`) is compatible with the actions (`fKA_equivariant`).

The rank-one blocks `blk Z Y : W ↦ tr(P(Z) W) P(Y)`, `P(M) = M - tr(M) E₀₀` the projection onto
`sl_n`, span `R` (`blk_decomp`). For each `Y`, `piYA Y f ∈ gl_n` is the matrix with
`tr(Z · piYA Y f) = fKA f (blk Z Y)` (`trace_piYA`); it is equivariant modulo the scalars
(`piYA_equivariant`): this is the dual `e_i 𝒜 ≅ gl_n/KI` of the primitive right ideal of the
simple type `H = sl_n/KI` (resp. `sl_n` for odd `n`), the model `M_i/K_i I` of
`family:chain-injectives`, mapped to `gl_n` modulo its scalar socle
(`family:representation-reduction`: "first quotient by its entire scalar socle"). If every `piYA Y f` is
scalar, `f` vanishes on `R` (`fKA_eq_zero_of_scalar`).

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

/-! ### Rank-one chain blocks -/

section Blk

variable {L : Type} [Field L] {n : ℕ} (i0 : Fin n)

/-- The projection `P(M) = M - tr(M) E₀₀` onto `sl_n`. -/
def projP (M : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  M - M.trace • Matrix.single i0 i0 1

theorem trace_projP (M : Matrix (Fin n) (Fin n) L) : (projP i0 M).trace = 0 := by
  simp [projP, Matrix.trace_sub, Matrix.trace_single_eq_same]

theorem projP_of_trace {M : Matrix (Fin n) (Fin n) L} (h : M.trace = 0) : projP i0 M = M := by
  simp [projP, h]

theorem projP_projP (M : Matrix (Fin n) (Fin n) L) : projP i0 (projP i0 M) = projP i0 M :=
  projP_of_trace i0 (trace_projP i0 M)

theorem projP_add (M M' : Matrix (Fin n) (Fin n) L) :
    projP i0 (M + M') = projP i0 M + projP i0 M' := by
  simp only [projP, Matrix.trace_add, add_smul]; abel

theorem projP_smul (c : L) (M : Matrix (Fin n) (Fin n) L) :
    projP i0 (c • M) = c • projP i0 M := by
  simp only [projP, Matrix.trace_smul, smul_eq_mul, smul_sub, mul_smul]

/-- The rank-one operator `W ↦ tr(P(Z) W) P(Y)`. -/
noncomputable def blkE (Z Y : Matrix (Fin n) (Fin n) L) : Module.End L (Matrix (Fin n) (Fin n) L) :=
  ((Matrix.traceLinearMap (Fin n) L L) ∘ₗ LinearMap.mulLeft L (projP i0 Z)).smulRight (projP i0 Y)

theorem blkE_apply (Z Y W : Matrix (Fin n) (Fin n) L) :
    blkE i0 Z Y W = (projP i0 Z * W).trace • projP i0 Y := rfl

theorem blkE_mem (Z Y : Matrix (Fin n) (Fin n) L) : blkE i0 Z Y ∈ chainSub L n :=
  ⟨by rw [blkE_apply, Matrix.mul_one, trace_projP, zero_smul], fun W => by
    rw [blkE_apply, Matrix.trace_smul, trace_projP, smul_zero]⟩

/-- **The rank-one chain block** `blk Z Y`. -/
noncomputable def blk (Z Y : Matrix (Fin n) (Fin n) L) : chainSub L n :=
  ⟨blkE i0 Z Y, blkE_mem i0 Z Y⟩

theorem blk_add_left (Z Z' Y : Matrix (Fin n) (Fin n) L) :
    blk i0 (Z + Z') Y = blk i0 Z Y + blk i0 Z' Y := by
  apply Subtype.ext
  refine LinearMap.ext fun W => ?_
  change blkE i0 (Z + Z') Y W = blkE i0 Z Y W + blkE i0 Z' Y W
  simp only [blkE_apply, projP_add, Matrix.add_mul, Matrix.trace_add, add_smul]

theorem blk_smul_left (c : L) (Z Y : Matrix (Fin n) (Fin n) L) :
    blk i0 (c • Z) Y = c • blk i0 Z Y := by
  apply Subtype.ext
  refine LinearMap.ext fun W => ?_
  change blkE i0 (c • Z) Y W = c • blkE i0 Z Y W
  simp only [blkE_apply, projP_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_smul]

theorem blk_projP (Z Y : Matrix (Fin n) (Fin n) L) : blk i0 (projP i0 Z) Y = blk i0 Z Y := by
  apply Subtype.ext
  refine LinearMap.ext fun W => ?_
  change blkE i0 (projP i0 Z) Y W = blkE i0 Z Y W
  rw [blkE_apply, blkE_apply, projP_projP]

theorem blk_sum (Z Y : Matrix (Fin n) (Fin n) L) :
    blk i0 Z Y = ∑ k, ∑ l, Z k l • blk i0 (Matrix.single k l 1) Y := by
  conv_lhs => rw [P6bOddImg.sum_single_smul Z]
  rw [show ∀ (s : Finset (Fin n)) (F : Fin n → Matrix (Fin n) (Fin n) L),
      blk i0 (∑ k ∈ s, F k) Y = ∑ k ∈ s, blk i0 (F k) Y from fun s F => by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      apply Subtype.ext
      refine LinearMap.ext fun W => ?_
      change blkE i0 0 Y W = 0
      simp [blkE_apply, projP]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, blk_add_left, ih]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ∀ (s : Finset (Fin n)) (F : Fin n → Matrix (Fin n) (Fin n) L),
      blk i0 (∑ k ∈ s, F k) Y = ∑ k ∈ s, blk i0 (F k) Y from fun s F => by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      apply Subtype.ext
      refine LinearMap.ext fun W => ?_
      change blkE i0 0 Y W = 0
      simp [blkE_apply, projP]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, blk_add_left, ih]]
  exact Finset.sum_congr rfl fun l _ => blk_smul_left i0 _ _ _

theorem trace_single_mul' (k l : Fin n) (W : Matrix (Fin n) (Fin n) L) :
    (Matrix.single l k (1 : L) * W).trace = W k l :=
  P6bOddImg.trace_single_one_mul k l W

/-- **The rank-one blocks span `R`**: `b = Σ_{k,l} blk(E_{lk}, b(E_{kl}))`. -/
theorem blk_decomp (b : chainSub L n) :
    b = ∑ k, ∑ l, blk i0 (Matrix.single l k (1 : L))
      ((b : Module.End L (Matrix (Fin n) (Fin n) L)) (Matrix.single k l (1 : L))) := by
  apply Subtype.ext
  refine LinearMap.ext fun W => ?_
  simp only [Submodule.coe_sum, LinearMap.sum_apply]
  change (b : Module.End L (Matrix (Fin n) (Fin n) L)) W =
    ∑ k, ∑ l, blkE i0 (Matrix.single l k (1 : L))
    ((b : Module.End L (Matrix (Fin n) (Fin n) L)) (Matrix.single k l (1 : L))) W
  have hb := b.2
  have hP : ∀ k l : Fin n,
      projP i0 ((b : Module.End L (Matrix (Fin n) (Fin n) L)) (Matrix.single k l (1 : L))) =
        (b : Module.End L (Matrix (Fin n) (Fin n) L)) (Matrix.single k l (1 : L)) :=
    fun k l => projP_of_trace i0 (hb.2 _)
  simp only [blkE_apply, hP]
  simp only [projP, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
    trace_single_mul', smul_eq_mul, sub_smul, Finset.sum_sub_distrib]
  -- `Σ_{k,l} W_{kl} b(E_{kl}) = b(W)` and `Σ_k b(E_{kk}) = b(1) = 0`
  have h1 : ∑ k, ∑ l, W k l •
      (b : Module.End L (Matrix (Fin n) (Fin n) L)) (Matrix.single k l (1 : L)) =
      (b : Module.End L (Matrix (Fin n) (Fin n) L)) W := by
    conv_rhs => rw [P6bOddImg.sum_single_smul W]
    simp only [map_sum, map_smul]
  have h2 : ∑ k, ∑ l, ((Matrix.single l k (1 : L)).trace * W i0 i0) •
      (b : Module.End L (Matrix (Fin n) (Fin n) L)) (Matrix.single k l (1 : L)) = 0 := by
    have e : ∀ k l : Fin n, (Matrix.single l k (1 : L)).trace = if k = l then 1 else 0 := by
      intro k l
      by_cases h : k = l
      · subst h; simp [Matrix.trace_single_eq_same]
      · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h), ite_eq_right h]
    simp only [e, ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [← Finset.smul_sum, ← map_sum]
    have hI : ∑ k : Fin n, Matrix.single k k (1 : L) = 1 := by
      have := P6bOddImg.sum_single_smul (1 : Matrix (Fin n) (Fin n) L)
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at this
      exact this.symm
    rw [hI, hb.1, smul_zero]
  rw [h1, h2, sub_zero]

theorem trace_mul4 (A B C D : Matrix (Fin n) (Fin n) L) :
    (A * B * C * D).trace = (B * (C * D * A)).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- A matrix orthogonal to `sl_n` for the trace form is scalar. -/
theorem scal_of_trace {D : Matrix (Fin n) (Fin n) L}
    (h : ∀ Z : Matrix (Fin n) (Fin n) L, Z.trace = 0 → (Z * D).trace = 0) :
    D = D i0 i0 • (1 : Matrix (Fin n) (Fin n) L) := by
  ext k l
  by_cases hkl : k = l
  · subst hkl
    have := h (Matrix.single k k 1 - Matrix.single i0 i0 1) (by
      simp [Matrix.trace_sub, Matrix.trace_single_eq_same])
    rw [Matrix.sub_mul, Matrix.trace_sub, trace_single_mul', trace_single_mul',
      sub_eq_zero] at this
    simp [this]
  · have := h (Matrix.single l k 1) (Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hkl))
    rw [trace_single_mul'] at this
    simp [this, hkl]

end Blk

/-! ### The defining-field functional -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (adjJ I a δ t₁ t₂).p]
  [Algebra (ZMod I.p) L]

local notation "𝒜" => adjJ I a δ t₁ t₂

variable (hp : I.p = 2) (S : SqData (adjJ I a δ t₁ t₂) a L)

omit hcI in
theorem algebraMap_smul_chain (r : ZMod I.p) (c : L) (b : chainSub L S.n) :
    (r • c) • b = cL (p := I.p) (L := L) r • (c • b) := by
  rw [Algebra.smul_def, ← cL_eq_algebraMap, mul_smul]

/-- `λ ↦ f(lift(λ b))`. -/
noncomputable def phiA (f : DualA 𝒜) (b : chainSub L S.n) : Module.Dual (ZMod I.p) L where
  toFun c := f.toDual (liftA hp S (c • b))
  map_add' c c' := by rw [add_smul, liftA_add, map_add]
  map_smul' r c := by
    rw [algebraMap_smul_chain, liftA_smulF, map_smul]
    rfl

omit hcI in
theorem phiA_add_b (f : DualA 𝒜) (b b' : chainSub L S.n) :
    phiA hp S f (b + b') = phiA hp S f b + phiA hp S f b' :=
  LinearMap.ext fun c => by
    simp only [phiA, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add, liftA_add,
      map_add]

omit hcI in
theorem phiA_smul_b (f : DualA 𝒜) (c : L) (b : chainSub L S.n) (y : L) :
    phiA hp S f (c • b) y = phiA hp S f b (y * c) := by
  simp only [phiA, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]

/-- **The defining-field functional of `f ∈ D(A_ρ)`** on `R`. -/
noncomputable def fKA (f : DualA 𝒜) : Module.Dual L (chainSub L S.n) where
  toFun b := sharp (phiA hp S f b)
  map_add' b b' := by rw [phiA_add_b, sharp_add]
  map_smul' c b := by
    refine sharp_eq fun y => ?_
    rw [phiA_smul_b, ← trace_sharp_mul (phiA hp S f b) (y * c), RingHom.id_apply, smul_eq_mul]
    ring_nf

omit hcI in
theorem fKA_apply (f : DualA 𝒜) (b : chainSub L S.n) : fKA hp S f b = sharp (phiA hp S f b) :=
  rfl

omit hcI in
/-- `Tr(fKA f (b)) = f(lift b)`. -/
theorem trace_fKA (f : DualA 𝒜) (b : chainSub L S.n) :
    Algebra.trace (ZMod I.p) L (fKA hp S f b) = f.toDual (liftA hp S b) := by
  have := trace_sharp_mul (phiA hp S f b) 1
  rw [mul_one] at this
  rw [fKA_apply, this]
  simp [phiA]

omit hcI in
theorem fKA_add (f f' : DualA 𝒜) : fKA hp S (f + f') = fKA hp S f + fKA hp S f' := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.add_apply, fKA_apply, fKA_apply, fKA_apply, ← sharp_add]
  congr 1

omit hcI in
theorem fKA_zero : fKA hp S (0 : DualA 𝒜) = 0 := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.zero_apply, fKA_apply]
  have : phiA hp S 0 b = 0 := LinearMap.ext fun c => DualReg.zero_apply _
  rw [this, sharp_zero]

omit hcI [Algebra (ZMod I.p) L] in
theorem mulTA_smul (c : L) (b : chainSub L S.n) (x : kD 𝒜) :
    mulTA S (c • b) x = c • mulTA S b x := by
  apply Subtype.ext
  simp [mulTA]

omit hcI in
/-- **`fKA` is equivariant**: `fKA (g f) (b) = fKA f (b ∘ g|_{gl})`. -/
theorem fKA_equivariant (g : (𝒜).grp) (f : DualA 𝒜) (b : chainSub L S.n) :
    fKA hp S (σA 𝒜 g f) b = fKA hp S f (mulTA S b (MonoidAlgebra.of _ _ g)) := by
  rw [fKA_apply, fKA_apply]
  congr 1
  refine LinearMap.ext fun c => ?_
  simp only [phiA, LinearMap.coe_mk, AddHom.coe_mk, σA_apply, DualReg.smul_apply]
  rw [elemA_of, liftA_mul_elemA, mulTA_smul]

omit hcI in
/-- If `fKA f = 0` then `f` vanishes on `R ⊆ A_ρ`. -/
theorem fKA_eq_zero {f : DualA 𝒜} (h : fKA hp S f = 0) (b : chainSub L S.n) :
    f.toDual (liftA hp S b) = 0 := by
  rw [← trace_fKA, h, LinearMap.zero_apply, map_zero]

/-! ### The maps to `gl_n` -/

/-- The base index `0`. -/
def i0A : Fin S.n := ⟨0, by have := S.hn; omega⟩

/-- **The map `f ↦ piYA Y f`**: `tr(Z · piYA Y f) = fKA f (blk Z Y)`. -/
noncomputable def piYA (Y : Matrix (Fin S.n) (Fin S.n) L) :
    DualA 𝒜 →+ Matrix (Fin S.n) (Fin S.n) L where
  toFun f := ∑ k, ∑ l, fKA hp S f (blk (i0A S) (Matrix.single k l 1) Y) • Matrix.single l k 1
  map_zero' := by simp [fKA_zero]
  map_add' f f' := by
    simp only [fKA_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]

omit hcI in
theorem trace_piYA (Y Z : Matrix (Fin S.n) (Fin S.n) L) (f : DualA 𝒜) :
    (Z * piYA hp S Y f).trace = fKA hp S f (blk (i0A S) Z Y) := by
  change (Z * ∑ k, ∑ l, fKA hp S f (blk (i0A S) (Matrix.single k l 1) Y) •
    Matrix.single l k 1).trace = _
  rw [blk_sum (i0A S) Z Y]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, map_sum,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.trace_mul_comm, trace_single_mul', mul_comm]

omit hcI [Algebra (ZMod I.p) L] in
/-- The conjugate of a rank-one block. -/
theorem mulTA_blk (Z Y : Matrix (Fin S.n) (Fin S.n) L) (hZ : Z.trace = 0) (g : (𝒜).grp) :
    mulTA S (blk (i0A S) Z Y) (MonoidAlgebra.of _ _ g) =
      blk (i0A S) ((rhoM 𝒜 S.ρ (!δ) g)ᵀ * Z * rhoM 𝒜 S.ρ δ g) Y := by
  have hB := rhoM_mul_not S.ρ δ g
  have htr : ((rhoM 𝒜 S.ρ (!δ) g)ᵀ * Z * rhoM 𝒜 S.ρ δ g).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hB, Matrix.one_mul, hZ]
  apply Subtype.ext
  refine LinearMap.ext fun W => ?_
  change blkE (i0A S) Z Y (actAL S (MonoidAlgebra.of _ _ g) W) = blkE (i0A S) _ Y W
  rw [blkE_apply, blkE_apply, actAL_apply, actP_zero_of, projP_of_trace _ hZ,
    projP_of_trace _ htr]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

omit hcI in
/-- **`piYA` is equivariant modulo the scalars.** -/
theorem piYA_equivariant (Y : Matrix (Fin S.n) (Fin S.n) L) (g : (𝒜).grp) (f : DualA 𝒜) :
    ∃ c : L, piYA hp S Y (σA 𝒜 g f) -
      actP S.ρ δ (!δ) 0 (MonoidAlgebra.of _ _ g) (piYA hp S Y f) = c • 1 := by
  refine ⟨_, scal_of_trace (i0A S) fun Z hZ => ?_⟩
  rw [Matrix.mul_sub, Matrix.trace_sub, trace_piYA, fKA_equivariant, mulTA_blk S Z Y hZ,
    ← trace_piYA, actP_zero_of, sub_eq_zero]
  simp only [Matrix.mul_assoc]
  conv_lhs => rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit hcI in
/-- **If every `piYA Y f` is scalar, `fKA f = 0`.** -/
theorem fKA_eq_zero_of_scalar {f : DualA 𝒜}
    (h : ∀ Y, ∃ c : L, piYA hp S Y f = c • 1) : fKA hp S f = 0 := by
  have hblk : ∀ Z Y, fKA hp S f (blk (i0A S) Z Y) = 0 := by
    intro Z Y
    obtain ⟨c, hc⟩ := h Y
    rw [← blk_projP, ← trace_piYA, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      trace_projP, smul_zero]
  refine LinearMap.ext fun b => ?_
  rw [blk_decomp (i0A S) b, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ => hblk _ _

end GroupIso.W20CogenSL
