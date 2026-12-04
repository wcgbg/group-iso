import GroupIso.Classical.Alg.Cogen.W12.Glue
import GroupIso.Classical.AugDescent

/-!
# Separation by the augmentation ideal, in the group algebra

A helper for `W11Cogen.twoEnvCover_alg_same` (`family:binary-images`), namespace
`GroupIso.W12Cogen`. The separation condition `SepE` of `Glue.lean` is checked on group-algebra
elements: an element `x ∈ F_p[D]` acting as `g - 1` on the module of `Z₁` and as `0` on that of
`Z₂` gives an element of the enveloping algebra with the same restrictions (`sepE_of_matSep`), and
both conditions can be checked component by component (`act_shape_sub_one`, `act_shape_zero`).

* `actM`: the action `F_p[D] → Mat` of a matrix representation.
* `blockSum_add`, `blockSum_smul`, `blockSum_sub`, `act_cons`: block sums.
* `MatSep`, `sepE_of_matSep`.
-/

namespace GroupIso.W12Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W11Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The group algebra `F_p[D]`. -/
abbrev kD : Type := MonoidAlgebra (ZMod I.p) I.grp

/-- The action of `F_p[D]` through a matrix representation. -/
noncomputable def actM {n : ℕ} (ρ : I.grp →* Matrix (Fin n) (Fin n) (ZMod I.p)) :
    kD I →ₐ[ZMod I.p] Matrix (Fin n) (Fin n) (ZMod I.p) :=
  MonoidAlgebra.lift (ZMod I.p) _ I.grp ρ

theorem actM_of {n : ℕ} (ρ : I.grp →* Matrix (Fin n) (Fin n) (ZMod I.p)) (g : I.grp) :
    actM I ρ (MonoidAlgebra.of (ZMod I.p) I.grp g) = ρ g :=
  MonoidAlgebra.lift_of _ _

theorem actM_apply {n : ℕ} (ρ : I.grp →* Matrix (Fin n) (Fin n) (ZMod I.p)) (x : kD I) :
    actM I ρ x = x.coeff.sum fun g r => r • ρ g :=
  MonoidAlgebra.lift_apply _ _

/-! ### Block sums -/

section Blocks

variable {R : Type*} [CommRing R] {a b : ℕ}

theorem blockSum_add (A A' : Matrix (Fin a) (Fin a) R) (B B' : Matrix (Fin b) (Fin b) R) :
    blockSum (A + A') (B + B') = blockSum A B + blockSum A' B' := by
  ext i j
  simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem blockSum_smul (r : R) (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    blockSum (r • A) (r • B) = r • blockSum A B := by
  ext i j
  simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem blockSum_zero : blockSum (0 : Matrix (Fin a) (Fin a) R) (0 : Matrix (Fin b) (Fin b) R) = 0 := by
  simp only [blockSum, Matrix.reindex_apply, Matrix.fromBlocks_zero, Matrix.submatrix_zero]
  rfl

theorem blockSum_sub (A A' : Matrix (Fin a) (Fin a) R) (B B' : Matrix (Fin b) (Fin b) R) :
    blockSum (A - A') (B - B') = blockSum A B - blockSum A' B' := by
  have h := blockSum_add A' (A - A') B' (B - B')
  rw [add_sub_cancel, add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

end Blocks

theorem act_cons (c : Component) (Z : TensorShape) (x : kD I) :
    actM I (W10Cogen.shRep I (c :: Z)) x =
      blockSum (actM I (compRep I c) x) (actM I (W10Cogen.shRep I Z) x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [actM_of, actM_of, actM_of]; rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    exact (blockSum_add _ _ _ _).symm
  | smul r x hx =>
    rw [map_smul, map_smul, map_smul, hx]
    exact (blockSum_smul _ _ _).symm

/-- Checking `x = g - 1` on a shape, component by component. -/
theorem act_shape_sub_one (g : I.grp) (x : kD I) :
    ∀ Z : TensorShape, (∀ c ∈ Z, actM I (compRep I c) x = compRep I c g - 1) →
      actM I (W10Cogen.shRep I Z) x = W10Cogen.shRep I Z g - 1
  | [], _ => by ext i; exact absurd i.2 (by simp [shapeDim])
  | c :: Z, h => by
    rw [act_cons, h c (by simp), act_shape_sub_one g x Z fun c' hc' => h c' (by simp [hc']),
      blockSum_sub, blockSum_one]
    rfl

/-- Checking `x = 0` on a shape, component by component. -/
theorem act_shape_zero (x : kD I) :
    ∀ Z : TensorShape, (∀ c ∈ Z, actM I (compRep I c) x = 0) →
      actM I (W10Cogen.shRep I Z) x = 0
  | [], _ => by ext i; exact absurd i.2 (by simp [shapeDim])
  | c :: Z, h => by
    rw [act_cons, h c (by simp), act_shape_zero x Z fun c' hc' => h c' (by simp [hc']),
      blockSum_zero]
    rfl

/-- **Separation in the group algebra**: for every `g ∈ D` some `x ∈ F_p[D]` acts as `g - 1` on
the module of `Z₁` and as `0` on that of `Z₂`. -/
def MatSep (Z₁ Z₂ : TensorShape) : Prop :=
  ∀ g : I.grp, ∃ x : kD I, actM I (W10Cogen.shRep I Z₁) x = W10Cogen.shRep I Z₁ g - 1 ∧
    actM I (W10Cogen.shRep I Z₂) x = 0

theorem res_add' {Z' : TensorShape} (put : (Fin (subInst I Z').D → ZMod I.p) →+ (Fin I.D → ZMod I.p))
    (get : (Fin I.D → ZMod I.p) →+ (Fin (subInst I Z').D → ZMod I.p))
    (a a' : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) :
    res I put get (a + a') = res I put get a + res I put get a' :=
  LinearMap.ext fun y => by simp [res_apply]

theorem res_smul' {Z' : TensorShape} (put : (Fin (subInst I Z').D → ZMod I.p) →+ (Fin I.D → ZMod I.p))
    (get : (Fin I.D → ZMod I.p) →+ (Fin (subInst I Z').D → ZMod I.p)) (r : ZMod I.p)
    (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) :
    res I put get (r • a) = r • res I put get a :=
  LinearMap.ext fun y => by
    show get (r • a (put y)) = r • get (a (put y))
    exact (get.toZModLinearMap I.p).map_smul r _

/-- The restriction to a block of the image of `x ∈ F_p[D]` in `A_ρ` is the action of `x` on
the block. -/
theorem res_actM {Z' : TensorShape} (b : Blk I Z') (x : kD I) :
    res I b.put b.get (Matrix.toLin' (actM I (W10Cogen.shRep I I.shape) x)) =
      Matrix.toLin' (actM I (W10Cogen.shRep I Z') x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [actM_of, actM_of]
    have := congrArg Subtype.val (b.resL_envOf g)
    exact this
  | add x y hx hy =>
    rw [map_add, map_add, res_add', hx, hy, map_add, map_add]
  | smul r x hx =>
    rw [map_smul, map_smul, res_smul', hx, map_smul, map_smul]

theorem toLin'_actM_mem (x : kD I) :
    Matrix.toLin' (actM I (W10Cogen.shRep I I.shape) x) ∈ envAlg I := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [actM_of]
    exact Algebra.subset_adjoin ⟨g, rfl⟩
  | add x y hx hy => rw [map_add, map_add]; exact Subalgebra.add_mem _ hx hy
  | smul r x hx => rw [map_smul, map_smul]; exact Subalgebra.smul_mem _ hx r

/-- **The separation condition from the group algebra.** -/
theorem sepE_of_matSep {Z₁ Z₂ : TensorShape} (b₁ : Blk I Z₁) (b₂ : Blk I Z₂)
    (h : MatSep I Z₁ Z₂) : SepE I b₁ b₂ := by
  intro g
  obtain ⟨x, h1, h2⟩ := h g
  refine ⟨_, toLin'_actM_mem I x, ?_, ?_⟩
  · rw [res_actM, h1, map_sub, Matrix.toLin'_one]
    rfl
  · rw [res_actM, h2, map_zero]

end GroupIso.W12Cogen
