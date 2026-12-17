import GroupIso.Classical.Alg.Cogen.W21SU.Std
import GroupIso.Classical.Alg.Cogen.W20SU.SquareT
import GroupIso.Classical.Alg.Cogen.W20SU.Blocks
import GroupIso.Classical.Alg.Cogen.W20.Flat

/-!
# The square slot of the standard model is injective over its enveloping algebra

A helper for `W21CogenSU.su_std_models` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:su-square`; `family:binary-images`, prime-field restriction), namespace `GroupIso.W21CogenSU`.

Let `ρ : G → GL_n(K)` map onto a stable special unitary group `SU(σ, H)` in characteristic two.
On the square `T = V ⊗ V` (`X ↦ ρ(g) X ρ(g)ᵀ`, `sqG`):

* `envFp_uG_le`: `SU(σ, H)` and `U(σ, H)` have the same prime-field enveloping algebra on `T`
  (the last part of `family_su_square`, transported from the tensor coordinates of
  `glTensorRep` to matrices through `W20CogenSL.flat`);
* `fixedSub_sqG`: `T` has no fixed vectors (a fixed vector spans an invariant line, which would
  contain the socle `A = im(1 + τ)` of `T`, `sqX_injective_models`);
* `sqG_isAInjective`: `T` is injective over its prime-field enveloping algebra
  (`W20CogenSU.su_square_isAInjective` and `W20CogenSU.isAInjective_comp`).

All proved; the cited inputs are those of `family_su_square`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {G : Type} [Group G]

/-- The square `T = V ⊗ V` of the natural module: `X ↦ ρ(g) X ρ(g)ᵀ`. -/
noncomputable def sqG (ρ : G →* GL (Fin n) K) : Representation ℤ G (Matrix (Fin n) (Fin n) K) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun Y => (ρ g : Matrix (Fin n) (Fin n) K) * Y * (ρ g : Matrix (Fin n) (Fin n) K)ᵀ
      map_zero' := by simp
      map_add' := fun Y Y' => by simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := LinearMap.ext fun Y => by simp
  map_mul' g h := LinearMap.ext fun Y => by
    simp [Matrix.mul_assoc, Matrix.transpose_mul]

omit [Fintype K] [CharP K 2] in
theorem sqG_apply (ρ : G →* GL (Fin n) K) (g : G) (Y : Matrix (Fin n) (Fin n) K) :
    sqG ρ g Y = (ρ g : Matrix (Fin n) (Fin n) K) * Y * (ρ g : Matrix (Fin n) (Fin n) K)ᵀ := rfl

variable (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- `ρ` as a homomorphism into `U(σ, H)`. -/
noncomputable def toUG (ρ : G →* GL (Fin n) K) (hρ : ∀ g, ρ g ∈ suG σ H) : G →* uG σ H :=
  ρ.codRestrict (uG σ H) fun g => (hρ g).1

omit [Fintype K] [CharP K 2] in
theorem sqG_eq (ρ : G →* GL (Fin n) K) (hρ : ∀ g, ρ g ∈ suG σ H) :
    sqG ρ = (toIntRep (sqRep (uG σ H))).comp (toUG σ H ρ hρ) := by
  refine MonoidHom.ext fun g => LinearMap.ext fun Y => ?_
  rfl

omit [Fintype K] in
/-- The tensor coordinates of the square: `glTensorRep` of shape `[[V, V]]` is `X ↦ g X gᵀ`
through `W20CogenSL.flat`. -/
theorem glTensorRep_sq (g : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    glTensorRep (K := K) (F := K) 2 n [[⟨0, false, 0⟩, ⟨0, false, 0⟩]] g (W20CogenSL.flat X) =
      W20CogenSL.flat ((g : Matrix (Fin n) (Fin n) K) * X * (g : Matrix (Fin n) (Fin n) K)ᵀ) := by
  have hg : glToF (K := K) (F := K) n g = (g : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [glToF]
  have hf : factorMat 2 (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) ⟨0, false, 0⟩ =
      (g : Matrix (Fin n) (Fin n) K) := by
    simp [factorMat, hg]
  change shapeMat 2 (fun _ => n) (fun _ => glToF (K := K) (F := K) n g)
      [[⟨0, false, 0⟩, ⟨0, false, 0⟩]] *ᵥ W20CogenSL.flat X = _
  change blockSum (kron (factorMat 2 (fun _ => n) (fun _ => glToF (K := K) (F := K) n g)
      ⟨0, false, 0⟩) (kron (factorMat 2 (fun _ => n) (fun _ => glToF (K := K) (F := K) n g)
        ⟨0, false, 0⟩) 1)) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ W20CogenSL.flat X = _
  rw [hf, W20CogenSL.flat_mulVec]

variable {σ H}

/-- **`SU(σ, H)` and `U(σ, H)` have the same prime-field enveloping algebra on `T`** (the last
part of `family_su_square`). -/
theorem envFp_uG_le (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    (ρ : G →* GL (Fin n) K) (hρ : ∀ g, ρ g ∈ suG σ H) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x)
    (u : uG σ H) :
    toIntRep (sqRep (uG σ H)) u ∈ envFp ((toIntRep (sqRep (uG σ H))).comp (toUG σ H ρ hρ)) := by
  have hn : 64 ≤ n := hS.1
  set Z : TensorShape := [[⟨0, false, 0⟩, ⟨0, false, 0⟩]] with hZ
  have hdeg : Z.degree ≤ 2 := by simp [hZ, TensorShape.degree]
  have heq := (family_su_square σ H hV hS).2.2.2.2.2.2 2 Z hdeg (by omega)
  set T := glTensorRep (K := K) (F := K) 2 n Z with hT
  -- conjugation by the flattening
  let Ψ : Module.End K (Fin (shapeDim (fun _ => n) Z) → K) →+
      Module.End ℤ (Matrix (Fin n) (Fin n) K) :=
    { toFun := fun A => AddMonoidHom.toIntLinearMap
        (((W20CogenSL.flat (R := K) (d := n)).symm.toAddMonoidHom.comp A.toAddMonoidHom).comp
          (W20CogenSL.flat (R := K) (d := n)).toAddMonoidHom)
      map_zero' := by
        refine LinearMap.ext fun Y => ?_
        change W20CogenSL.flat.symm ((0 : Module.End K _) (W20CogenSL.flat Y)) = 0
        exact (congrArg W20CogenSL.flat.symm (LinearMap.zero_apply _)).trans (map_zero _)
      map_add' := fun A B => by
        refine LinearMap.ext fun Y => ?_
        change W20CogenSL.flat.symm ((A + B) (W20CogenSL.flat Y)) =
          W20CogenSL.flat.symm (A (W20CogenSL.flat Y)) +
            W20CogenSL.flat.symm (B (W20CogenSL.flat Y))
        exact (congrArg W20CogenSL.flat.symm (LinearMap.add_apply A B _)).trans (map_add _ _ _) }
  have hu : T u ∈ envFp (T.comp (suG σ H).subtype) := by
    rw [heq]
    exact AddSubgroup.subset_closure ⟨u, rfl⟩
  have hmap : (envFp (T.comp (suG σ H).subtype)).map Ψ ≤
      envFp ((toIntRep (sqRep (uG σ H))).comp (toUG σ H ρ hρ)) := by
    rw [envFp, AddMonoidHom.map_closure]
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := hρs s s.2
    refine AddSubgroup.subset_closure ⟨g, ?_⟩
    refine LinearMap.ext fun Y => ?_
    change _ = W20CogenSL.flat.symm (T s (W20CogenSL.flat Y))
    rw [hT, glTensorRep_sq, AddEquiv.symm_apply_apply]
    change (ρ g : Matrix (Fin n) (Fin n) K) * Y * (ρ g : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [hg]
  have := hmap ⟨T u, hu, rfl⟩
  convert this using 1
  refine LinearMap.ext fun Y => ?_
  change _ = W20CogenSL.flat.symm (T u (W20CogenSL.flat Y))
  rw [hT, glTensorRep_sq, AddEquiv.symm_apply_apply]
  rfl

/-- **The square has no fixed vectors**: a fixed vector `Y ≠ 0` spans an invariant line (the
prime-field algebras of `SU` and `U` agree, `envFp_uG_le`), which would contain the socle
`A = im(1 + τ)` of `T` (`sqX_injective_models`); but `A` contains `E₀₁ + E₁₀` and `E₀₂ + E₂₀`,
which are not proportional. -/
theorem fixedSub_sqG (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    (ρ : G →* GL (Fin n) K) (hρ : ∀ g, ρ g ∈ suG σ H) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    fixedSub (sqG ρ) = ⊥ := by
  have hn : 64 ≤ n := hS.1
  refine eq_bot_iff.2 fun Y hY => ?_
  rw [AddSubgroup.mem_bot]
  by_contra hY0
  set X : Submodule K (Matrix (Fin n) (Fin n) K) := Submodule.span K {Y} with hX
  have hA : ∀ A ∈ envFp ((toIntRep (sqRep (uG σ H))).comp (toUG σ H ρ hρ)), A Y ∈ X := by
    intro A hA
    induction hA using AddSubgroup.closure_induction with
    | mem A hA =>
      obtain ⟨g, rfl⟩ := hA
      have : (toIntRep (sqRep (uG σ H))).comp (toUG σ H ρ hρ) g Y = Y := hY g
      rw [this]
      exact Submodule.subset_span rfl
    | zero => rw [LinearMap.zero_apply]; exact X.zero_mem
    | add A B _ _ hA hB => rw [LinearMap.add_apply]; exact X.add_mem hA hB
    | neg A _ hA => rw [LinearMap.neg_apply]; exact X.neg_mem hA
  have hinv : ∀ u : uG σ H, ∀ x ∈ X, sqRep (uG σ H) u x ∈ X := by
    intro u x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]
    exact X.smul_mem c (hA _ (envFp_uG_le hV hS ρ hρ hρs u))
  have henv := (family_su_square σ H hV hS).1
  have hsoc := (sqX_injective_models (sqRep (uG σ H)) (by omega) henv).2.2.2.2.1 X hinv (by
    rw [Ne, hX, Submodule.span_singleton_eq_bot]
    exact hY0)
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, by omega⟩
  set i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1
    (hsoc (LinearMap.mem_range_self sqX (Matrix.single i₀ i₁ (1 : K))))
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1
    (hsoc (LinearMap.mem_range_self sqX (Matrix.single i₀ i₂ (1 : K))))
  have e1 := congrFun (congrFun hc₁ i₀) i₁
  have e2 := congrFun (congrFun hc₁ i₀) i₂
  have e3 := congrFun (congrFun hc₂ i₀) i₂
  have hsq : ∀ X : Matrix (Fin n) (Fin n) K, sqX X = X + Xᵀ := fun _ => rfl
  rw [hsq] at e1 e2 e3
  simp [h01, h02, h12, h01.symm, h02.symm] at e1 e2 e3
  rcases e2 with h | h
  · rw [h, zero_mul] at e1
    exact zero_ne_one e1
  · rw [h, mul_zero] at e3
    exact zero_ne_one e3

/-- **The square slot is injective over its prime-field enveloping algebra.** -/
theorem sqG_isAInjective (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    (ρ : G →* GL (Fin n) K) (hρ : ∀ g, ρ g ∈ suG σ H) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    IsAInjective (sqG ρ) (sqG ρ) ⊤ (fixedSub (sqG ρ)) := by
  have h := (W20CogenSU.su_square_isAInjective σ H hV hS).1
  have h' := W20CogenSU.isAInjective_comp (toUG σ H ρ hρ) _ _ _ (envFp_uG_le hV hS ρ hρ hρs) h
  rw [fixedSub_sqG hV hS ρ hρ hρs, sqG_eq σ H ρ hρ]
  simpa only [Submodule.top_toAddSubgroup, Submodule.bot_toAddSubgroup] using h'

end GroupIso.W21CogenSU
