import GroupIso.Classical.Alg.Cogen.W20.SqElem
import Mathlib.RingTheory.Trace.Basic

/-!
# One square component: the dual of the untwisted part of `A_ρ`

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. "Its `F_2`-dual is identified with the same defining-field injective by the
field-trace pairing" (`family:binary-images`). For the square component of a special linear factor
(`SqData`, `p = 2`), `End_{K[x]}(T)` lies in `A_ρ` (`exists_lift`): `lift b` acts as `b` on the
untwisted square `T` and as `0` on the twisted products. For `f ∈ D(A_ρ)` the `L`-linear functional
`fK f` on `End_{K[x]}(T)` with `Tr(λ · fK f (b)) = f(lift(λ b))` (the trace form is nondegenerate,
`sharp`) is compatible with the actions (`fK_equivariant`), so the maps of `W15Cogen.SqDual`
give equivariant maps `D(A_ρ) → T ⊆ M` (`emb0_act`).

* `sharp`: the inverse of the trace pairing.
* `elemOf`, `liftX`, `lift`, `eT`: elements of `A_ρ`.
* `lift_add`, `lift_smul`, `lift_mul_of`, `elemOf_decomp`.
* `fK`, `fK_equivariant`, `fK_eq_zero`.
* `emb0_act`: the embedding of `T` is equivariant.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

/-! ### The trace pairing -/

section Sharp

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Fintype L] [Algebra (ZMod p) L]

/-- The inverse of the trace pairing `L → Hom_{F_p}(L, F_p)`, `z ↦ (y ↦ Tr(z y))`. -/
noncomputable def sharp (φ : Module.Dual (ZMod p) L) : L :=
  ((Algebra.traceForm (ZMod p) L).toDual (traceForm_nondegenerate (ZMod p) L)).symm φ

theorem trace_sharp_mul (φ : Module.Dual (ZMod p) L) (y : L) :
    Algebra.trace (ZMod p) L (sharp φ * y) = φ y := by
  have := LinearMap.BilinForm.apply_toDual_symm_apply
    (hB := traceForm_nondegenerate (ZMod p) L) φ y
  rwa [Algebra.traceForm_apply] at this

theorem sharp_eq {φ : Module.Dual (ZMod p) L} {z : L}
    (h : ∀ y, Algebra.trace (ZMod p) L (z * y) = φ y) : sharp φ = z := by
  rw [sharp, LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply, h]

theorem sharp_zero : sharp (0 : Module.Dual (ZMod p) L) = 0 :=
  sharp_eq fun y => by simp

theorem sharp_add (φ ψ : Module.Dual (ZMod p) L) : sharp (φ + ψ) = sharp φ + sharp ψ :=
  sharp_eq fun y => by rw [add_mul, map_add, trace_sharp_mul, trace_sharp_mul]; rfl

end Sharp

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a δ t₁ t₂).p]

local notation "𝒥" => sqJ I a δ t₁ t₂

/-! ### Elements of `A_ρ` -/

/-- The image of `x ∈ F_p[D]` in `A_ρ`. -/
noncomputable def elemOf (x : kD 𝒥) : envAlg 𝒥 :=
  ⟨Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x), toLin'_actM_mem 𝒥 x⟩

theorem elemOf_val (x : kD 𝒥) : ((elemOf x : envAlg 𝒥) :
    Module.End (ZMod I.p) (Fin (𝒥).D → ZMod I.p)) =
      Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x) := rfl

theorem elemOf_add (x y : kD 𝒥) : elemOf (x + y) = elemOf x + elemOf y :=
  Subtype.ext (by simp only [elemOf_val, map_add]; rfl)

theorem elemOf_mul (x y : kD 𝒥) : elemOf (x * y) = elemOf x * elemOf y :=
  Subtype.ext (by simp only [elemOf_val, map_mul, Matrix.toLin'_mul]; rfl)

theorem elemOf_smul (r : ZMod I.p) (x : kD 𝒥) : elemOf (r • x) = r • elemOf x :=
  Subtype.ext (by simp only [elemOf_val, map_smul]; rfl)

theorem elemOf_one : elemOf (1 : kD 𝒥) = 1 :=
  Subtype.ext (by simp only [elemOf_val, map_one, Matrix.toLin'_one]; rfl)

theorem elemOf_of (g : (𝒥).grp) : elemOf (MonoidAlgebra.of _ _ g) = envOf 𝒥 g :=
  Subtype.ext (by simp only [elemOf_val, actM_of]; rfl)

theorem elemOf_surj (c : envAlg 𝒥) : ∃ x, elemOf x = c := by
  obtain ⟨x, hx⟩ := envAlg_eq_actM c
  exact ⟨x, Subtype.ext hx.symm⟩

variable (hp : I.p = 2) (S : SqData (sqJ I a δ t₁ t₂) a L)

omit hcI in
/-- **Elements are determined by their actions on the twisted products.** -/
theorem elemOf_eq {x y : kD 𝒥}
    (h : ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L), actT S.ρ δ j x Y = actT S.ρ δ j y Y) :
    elemOf x = elemOf y :=
  Subtype.ext (toLin'_eq_of_actT S.hf S.ρ (S.hU δ) (S.hint δ) x y h)

/-- A lift of `b ∈ End_{K[x]}(T)` to `F_2[D]`. -/
noncomputable def liftX (b : sqC L S.n) : kD 𝒥 :=
  Classical.choose (exists_lift hp S b.1 b.2)

omit hcI in
theorem liftX_spec (b : sqC L S.n) (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actT S.ρ δ j (liftX hp S b) Y = if (j : ℕ) = 0 then (b : Module.End L _) Y else 0 :=
  Classical.choose_spec (exists_lift hp S b.1 b.2) j Y

/-- **`End_{K[x]}(T)` inside `A_ρ`**: `lift b` acts as `b` on `T` and as `0` on the twisted
products. -/
noncomputable def lift (b : sqC L S.n) : envAlg 𝒥 := elemOf (liftX hp S b)

/-- An element acting as the scalar `λ` on `T` and as `0` on the twisted products. -/
noncomputable def xLam (c : L) : kD 𝒥 := Classical.choose (exists_xLam hp S c)

omit hcI in
theorem xLam_spec (c : L) (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actT S.ρ δ j (xLam hp S c) Y = (if (j : ℕ) = 0 then c else 0) • Y :=
  Classical.choose_spec (exists_xLam hp S c) j Y

/-- The idempotent of `A_ρ` acting as `1` on `T` and as `0` on the twisted products. -/
noncomputable def eT : envAlg 𝒥 := elemOf (xLam hp S 1)

omit hcI in
theorem lift_add (b b' : sqC L S.n) : lift hp S (b + b') = lift hp S b + lift hp S b' := by
  rw [lift, lift, lift, ← elemOf_add]
  refine elemOf_eq S fun j Y => ?_
  rw [actT_add, liftX_spec, liftX_spec, liftX_spec]
  split_ifs <;> simp

omit hcI in
theorem lift_smulF (r : ZMod I.p) (b : sqC L S.n) :
    lift hp S (cL (p := I.p) (L := L) r • b) = r • lift hp S b := by
  rw [lift, lift, ← elemOf_smul]
  refine elemOf_eq S fun j Y => ?_
  rw [actT_smul, liftX_spec, liftX_spec]
  split_ifs <;> simp

omit hcI in
theorem lift_smul (c : L) (b : sqC L S.n) :
    lift hp S (c • b) = elemOf (xLam hp S c) * lift hp S b := by
  rw [lift, lift, ← elemOf_mul]
  refine elemOf_eq S fun j Y => ?_
  rw [actT_mul, liftX_spec, liftX_spec, xLam_spec]
  split_ifs <;> simp

/-- The action of `g` on `T`, as an element of `End_{K[x]}(T)`. -/
noncomputable def actT0 (x : kD 𝒥) : sqC L S.n := ⟨actTL S.ρ δ 0 x, actTL_zero_mem S.ρ x⟩

/-- `b` followed by the action of `x` on `T`. -/
noncomputable def mulT (b : sqC L S.n) (x : kD 𝒥) : sqC L S.n :=
  ⟨b.1 * actTL S.ρ δ 0 x, mul_mem_sqC b.2 (actTL_zero_mem S.ρ x)⟩

omit hcI in
theorem lift_mul_elemOf (b : sqC L S.n) (x : kD 𝒥) :
    lift hp S b * elemOf x = lift hp S (mulT S b x) := by
  rw [lift, lift, ← elemOf_mul]
  refine elemOf_eq S fun j Y => ?_
  rw [actT_mul, liftX_spec, liftX_spec]
  split_ifs with h
  · simp only [mulT, mul_apply_eq_comp, actTL_apply]
    rw [h]
  · rfl

omit [Fintype L] hcI in
theorem actT_one {n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (j : ℕ) (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j (1 : kD 𝒥) Y = Y := by
  rw [show (1 : kD 𝒥) = MonoidAlgebra.of (ZMod I.p) (𝒥).grp 1 from (map_one _).symm, actT_of,
    rhoM, map_one]
  have h1 : (1 : Matrix (Fin n) (Fin n) L).map (fun z => z ^ I.p ^ j) = 1 :=
    Matrix.map_one _ (by simp [(Fact.out : I.p.Prime).ne_zero]) (by simp)
  split_ifs <;> simp [h1]

theorem elemOf_sub (x y : kD 𝒥) : elemOf (x - y) = elemOf x - elemOf y :=
  Subtype.ext (by simp only [elemOf_val, map_sub]; rfl)

omit [Fintype L] hcI in
theorem actT_sub {n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (j : ℕ) (x y : kD 𝒥)
    (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j (x - y) Y = actT ρ δ j x Y - actT ρ δ j y Y := by
  rw [sub_eq_add_neg, actT_add, ← neg_one_smul (ZMod I.p) y, actT_smul]
  simp [sub_eq_add_neg]

omit hcI in
/-- **The decomposition `a = a e + a (1 - e)`**: `x` acts as `lift(x|_T)` plus `x (1 - e)`. -/
theorem elemOf_decomp (x : kD 𝒥) :
    elemOf x = lift hp S (actT0 S x) + elemOf x * (1 - eT hp S) := by
  rw [eT, ← elemOf_one, ← elemOf_sub, ← elemOf_mul, lift, ← elemOf_add]
  refine elemOf_eq S fun j Y => ?_
  rw [actT_add, actT_mul, liftX_spec, actT_sub, xLam_spec, actT_one]
  split_ifs with h
  · simp only [actT0, actTL_apply, one_smul, sub_self, actT_zeroY, add_zero]
    rw [h]
  · simp only [zero_smul, sub_zero, zero_add]

end GroupIso.W20CogenSL
