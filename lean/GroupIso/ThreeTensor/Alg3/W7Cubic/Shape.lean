import GroupIso.ThreeTensor.Alg3.W7Cubic.Subquot

/-!
# Simple subquotients of a tensor module come from its components

Helpers for `GroupIso.W4Cubic.cubic_targets_detect` (`cubic:detection`).
For matrices `M g` on the argument spaces, the action `shapeMat (M g) Zs` on a tensor module is
block diagonal with the component actions `compMat (M g) c` (`def:tensor-module`):

* `shape_component`: a simple subquotient of the tensor module that is not annihilated by an
  element `c` of the group algebra is isomorphic to a simple subquotient of one component, not
  annihilated by `c`;
* `comp_ann`: if `c` annihilates the tensor module, it annihilates each component;
* `gact_toLin'`: the action of `c` through matrices is multiplication by `Σ_g c_g M_g`.
-/

namespace GroupIso.W7Cubic

open Matrix GroupIso

section Blocks

variable {F : Type*} [Field F]

theorem blockSum_mulVec_castAdd' {a b : ℕ} (A : Matrix (Fin a) (Fin a) F)
    (B : Matrix (Fin b) (Fin b) F) (v : Fin (a + b) → F) (r : Fin a) :
    (blockSum A B *ᵥ v) (Fin.castAdd b r) = (A *ᵥ fun r' => v (Fin.castAdd b r')) r := by
  simp [blockSum, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.reindex_apply,
    Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

theorem blockSum_mulVec_natAdd' {a b : ℕ} (A : Matrix (Fin a) (Fin a) F)
    (B : Matrix (Fin b) (Fin b) F) (v : Fin (a + b) → F) (r : Fin b) :
    (blockSum A B *ᵥ v) (Fin.natAdd a r) = (B *ᵥ fun r' => v (Fin.natAdd a r')) r := by
  simp [blockSum, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.reindex_apply,
    Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

theorem blockSum_apply_castAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) F)
    (B : Matrix (Fin b) (Fin b) F) (i j : Fin a) :
    blockSum A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd]

theorem blockSum_apply_natAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) F)
    (B : Matrix (Fin b) (Fin b) F) (i j : Fin b) :
    blockSum A B (Fin.natAdd a i) (Fin.natAdd a j) = B i j := by
  simp [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd]

end Blocks

section Gact

variable {F G : Type*} [Field F] {n : ℕ}

/-- The action of `c` through matrices is multiplication by `Σ_g c_g M_g`. -/
theorem gact_toLin' (M : G → Matrix (Fin n) (Fin n) F) (c : G →₀ F) (v : Fin n → F) :
    gact (fun g => Matrix.toLin' (M g)) c v = (c.sum fun g a => a • M g) *ᵥ v := by
  simp only [gact, Matrix.toLin'_apply, Finsupp.sum]
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.smul_mulVec]

end Gact

section Shape

variable {F G : Type*} [Field F] (p : ℕ) (d : ℕ → ℕ)
  (M : G → (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) F)

/-- The action of `G` on a tensor module, as linear maps. -/
noncomputable abbrev shapeAct (Zs : TensorShape) (g : G) :
    (Fin (shapeDim d Zs) → F) →ₗ[F] (Fin (shapeDim d Zs) → F) :=
  Matrix.toLin' (shapeMat p d (M g) Zs)

/-- The action of `G` on a component, as linear maps. -/
noncomputable abbrev compAct (comp : Component) (g : G) :
    (Fin (compDim d comp) → F) →ₗ[F] (Fin (compDim d comp) → F) :=
  Matrix.toLin' (compMat p d (M g) comp)

/-- **A simple subquotient of a tensor module comes from a component.** -/
theorem shape_component (c : G →₀ F) : ∀ (Zs : TensorShape)
    (N P : Submodule F (Fin (shapeDim d Zs) → F)),
    SQ (shapeAct p d M Zs) N P → (∃ x ∈ N, gact (shapeAct p d M Zs) c x ∉ P) →
    ∃ comp ∈ Zs, ∃ U U' : Submodule F (Fin (compDim d comp) → F),
      SQ (compAct p d M comp) U U' ∧ SQIso (shapeAct p d M Zs) N P (compAct p d M comp) U U' ∧
      ∃ u ∈ U, gact (compAct p d M comp) c u ∉ U'
  | [], N, P, _, hc => by
    exfalso
    obtain ⟨x, -, hx⟩ := hc
    exact hx (by
      have : gact (shapeAct p d M []) c x = 0 := funext fun i => absurd i.2 (by simp [shapeDim])
      rw [this]; exact P.zero_mem)
  | comp :: Zs, N, P, hs, hc => by
    let π₁ : (Fin (compDim d comp + shapeDim d Zs) → F) →ₗ[F] (Fin (compDim d comp) → F) :=
      LinearMap.funLeft F F (Fin.castAdd (shapeDim d Zs))
    let π₂ : (Fin (compDim d comp + shapeDim d Zs) → F) →ₗ[F] (Fin (shapeDim d Zs) → F) :=
      LinearMap.funLeft F F (Fin.natAdd (compDim d comp))
    have h₁ : ∀ g x, π₁ (shapeAct p d M (comp :: Zs) g x) = compAct p d M comp g (π₁ x) := by
      intro g x
      funext r
      exact blockSum_mulVec_castAdd' (compMat p d (M g) comp) (shapeMat p d (M g) Zs) x r
    have h₂ : ∀ g x, π₂ (shapeAct p d M (comp :: Zs) g x) = shapeAct p d M Zs g (π₂ x) := by
      intro g x
      funext r
      exact blockSum_mulVec_natAdd' (compMat p d (M g) comp) (shapeMat p d (M g) Zs) x r
    have hinj : ∀ x, π₁ x = 0 → π₂ x = 0 → x = 0 := by
      intro x hx1 hx2
      funext i
      refine Fin.addCases (fun r => ?_) (fun r => ?_) i
      · exact congrFun hx1 r
      · exact congrFun hx2 r
    rcases sq_split π₁ π₂ h₁ h₂ hinj hs with ⟨hs', hiso⟩ | ⟨hs', hiso⟩
    · exact ⟨comp, List.mem_cons_self .., _, _, hs', hiso, gact_sqIso hs.invN hiso c hc⟩
    · obtain ⟨comp', hcomp', U, U', hU, hiso', hcU⟩ :=
        shape_component c Zs _ _ hs' (gact_sqIso hs.invN hiso c hc)
      exact ⟨comp', List.mem_cons_of_mem _ hcomp', U, U', hU, sqIso_trans hs'.le hiso hiso',
        hcU⟩

/-- **Annihilation passes to components.** -/
theorem comp_ann (c : G →₀ F) : ∀ (Zs : TensorShape),
    (c.sum fun g a => a • shapeMat p d (M g) Zs) = 0 →
    ∀ comp ∈ Zs, (c.sum fun g a => a • compMat p d (M g) comp) = 0
  | [], _, comp, h => absurd h (by simp)
  | comp₀ :: Zs, h, comp, hmem => by
    have hent : ∀ i j, (c.sum fun g a => a • shapeMat p d (M g) (comp₀ :: Zs)) i j =
        c.sum fun g a => a • shapeMat p d (M g) (comp₀ :: Zs) i j := by
      intro i j
      simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply]
    rcases List.mem_cons.1 hmem with rfl | hmem
    · ext i j
      have := hent (Fin.castAdd _ i) (Fin.castAdd _ j)
      rw [h] at this
      have e : ∀ g, shapeMat p d (M g) (comp :: Zs) (Fin.castAdd _ i) (Fin.castAdd _ j) =
          compMat p d (M g) comp i j := fun g =>
        blockSum_apply_castAdd (compMat p d (M g) comp) (shapeMat p d (M g) Zs) i j
      simp only [e] at this
      simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply]
      exact this.symm
    · refine comp_ann c Zs ?_ comp hmem
      ext i j
      have := hent (Fin.natAdd _ i) (Fin.natAdd _ j)
      rw [h] at this
      have e : ∀ g, shapeMat p d (M g) (comp₀ :: Zs) (Fin.natAdd _ i) (Fin.natAdd _ j) =
          shapeMat p d (M g) Zs i j := fun g =>
        blockSum_apply_natAdd (compMat p d (M g) comp₀) (shapeMat p d (M g) Zs) i j
      simp only [e] at this
      simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply]
      exact this.symm

end Shape

end GroupIso.W7Cubic
