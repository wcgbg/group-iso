import GroupIso.Classical.W23DV.Ext
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Matrix.Block

/-!
# Several variables: direct sums and diagonals (wave 23, key DV)

The categories `I → FinV K` of `I`-tuples of coordinate spaces (functors in several variables,
`tensor:sp-cubic-cohomology`), with

* `diagF I : FinV K ⥤ (I → FinV K)` and `sumF I : (I → FinV K) ⥤ FinV K`, `diagF ⊣ sumF`
  (`U ↦ (U, …, U)` and `(U_i) ↦ ⊕ U_i`; the sum–diagonal adjunction of `tensor:sp-cubic-cohomology`);
* for `φ : J → I`, the fiberwise sum `sumAlong φ` and the restriction `resAlong φ`, with
  `sumAlong φ ⊣ resAlong φ` (`tensor:sp-cubic-cohomology`: duplicating variables).

Direct sums are `Σ`-types, with block-diagonal matrices.
-/

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

section Basic

theorem FinV.hom_ext {U W : FinV K} {f g : U ⟶ W}
    (h : ∀ a b, FinV.mat f a b = FinV.mat g a b) : f = g := Matrix.ext h

theorem FinV.comp_apply {U V W : FinV K} (f : U ⟶ V) (g : V ⟶ W) (a : W.α) (b : U.α) :
    FinV.mat (f ≫ g) a b = ∑ c : V.α, FinV.mat g a c * FinV.mat f c b := rfl

theorem FinV.id_apply (U : FinV K) (a b : U.α) :
    FinV.mat (𝟙 U) a b = if a = b then 1 else 0 := Matrix.one_apply

@[simp] theorem pi_comp_apply {I : Type} {X Y Z : I → FinV K} (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    (f ≫ g) i = f i ≫ g i := rfl

@[simp] theorem pi_id_apply {I : Type} (X : I → FinV K) (i : I) : (𝟙 X : X ⟶ X) i = 𝟙 (X i) :=
  rfl

end Basic

section Pi

variable (I : Type) [Fintype I] [DecidableEq I]

/-- The diagonal `U ↦ (U, …, U)`. -/
abbrev diagF : FinV K ⥤ (I → FinV K) where
  obj U _ := U
  map f _ := f

/-- The direct sum `(U_i) ↦ ⊕ U_i`, a `Σ`-type with block-diagonal matrices. -/
abbrev sumF : (I → FinV K) ⥤ FinV K where
  obj V := ⟨Σ i, (V i).α⟩
  map f := FinV.hom (Matrix.blockDiagonal' fun i => FinV.mat (f i))
  map_id V := by
    show Matrix.blockDiagonal' (fun i => (1 : Matrix (V i).α (V i).α K)) = 1
    exact Matrix.blockDiagonal'_one
  map_comp f g := by
    show Matrix.blockDiagonal' (fun i => FinV.mat (g i) * FinV.mat (f i)) = _
    exact Matrix.blockDiagonal'_mul _ _

/-- The diagonal matrix `U → ⊕_i U`. -/
def diagMat (U : FinV K) : Matrix (Σ _ : I, U.α) U.α K :=
  Matrix.of fun p y => if p.2 = y then (1 : K) else 0

/-- The projection matrix `⊕_j V_j → V_i`. -/
def projMat (V : I → FinV K) (i : I) : Matrix (V i).α (Σ j, (V j).α) K :=
  Matrix.of fun y p => if p = ⟨i, y⟩ then (1 : K) else 0

/-- Unit of `diagF ⊣ sumF`: the diagonal map `U → ⊕_i U`. -/
def diagUnit (U : FinV K) : U ⟶ (sumF I).obj ((diagF I).obj U) := FinV.hom (diagMat I U)

/-- Counit of `diagF ⊣ sumF`: the projections `⊕_j V_j → V_i`. -/
def sumCounit (V : I → FinV K) : (diagF I).obj ((sumF I).obj V) ⟶ V := fun i =>
  FinV.hom (projMat I V i)

/-- **The sum–diagonal adjunction** `diagF ⊣ sumF` (`tensor:sp-cubic-cohomology`). -/
def diagSumAdj : diagF (K := K) I ⊣ sumF I where
  unit :=
    { app := diagUnit I
      naturality := by
        intro U U' f
        show diagMat I U' * FinV.mat f = Matrix.blockDiagonal' (fun _ => FinV.mat f) * diagMat I U
        ext ⟨i, x⟩ y
        simp only [diagMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · simp [Matrix.blockDiagonal'_apply_eq]
        · intro b _ hb; simp [Matrix.blockDiagonal'_apply, Ne.symm hb]
        · simp }
  counit :=
    { app := sumCounit I
      naturality := by
        intro V V' f
        funext i
        show projMat I V' i * Matrix.blockDiagonal' (fun j => FinV.mat (f j)) =
          FinV.mat (f i) * projMat I V i
        ext y ⟨j, x⟩
        by_cases h : j = i
        · subst h
          simp [projMat, Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
        · simp [projMat, Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma, h] }
  left_triangle_components U := by
    funext i
    show projMat I (fun _ : I => U) i * diagMat I U = 1
    ext y x
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single y]
      · simp [projMat, diagMat, Matrix.one_apply]
      · intro b _ hb; simp [projMat, hb]
      · simp
    · intro b _ hb; simp [projMat, hb]
    · simp
  right_triangle_components V := by
    show Matrix.blockDiagonal' (fun i => projMat I V i) * diagMat I (⟨Σ i, (V i).α⟩ : FinV K) = 1
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.mul_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp only [Matrix.blockDiagonal'_apply_eq, diagMat, projMat, Matrix.of_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
      simp only [eq_comm]
    · intro b _ hb; simp [Matrix.blockDiagonal'_apply, Ne.symm hb]
    · simp

end Pi

section Pi2

variable (I : Type) [Fintype I] [DecidableEq I]

/-- The inclusion matrix `V_i → ⊕_j V_j`. -/
def incMat (V : I → FinV K) (i : I) : Matrix (Σ j, (V j).α) (V i).α K :=
  Matrix.of fun p y => if p = ⟨i, y⟩ then (1 : K) else 0

/-- The sum matrix `⊕_i U → U`. -/
def codiagMat (U : FinV K) : Matrix U.α (Σ _ : I, U.α) K :=
  Matrix.of fun y p => if p.2 = y then (1 : K) else 0

/-- **The diagonal–sum adjunction** `sumF ⊣ diagF` (direct sums are also coproducts; duplicating
variables, `tensor:sp-cubic-cohomology`). -/
def sumDiagAdj : sumF (K := K) I ⊣ diagF I where
  unit :=
    { app := fun V i => FinV.hom (incMat I V i)
      naturality := by
        intro V V' f
        funext i
        show incMat I V' i * FinV.mat (f i) =
          Matrix.blockDiagonal' (fun j => FinV.mat (f j)) * incMat I V i
        ext ⟨j, x⟩ y
        simp only [incMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · by_cases h : j = i
          · subst h
            simp [Matrix.blockDiagonal'_apply_eq]
          · simp [h, Matrix.blockDiagonal'_apply]
        · intro b _ hb; simp [hb]
        · simp }
  counit :=
    { app := fun U => FinV.hom (codiagMat I U)
      naturality := by
        intro U U' f
        show codiagMat I U' * Matrix.blockDiagonal' (fun _ => FinV.mat f) =
          FinV.mat f * codiagMat I U
        ext y ⟨i, x⟩
        simp only [codiagMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero]
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · simp [Matrix.blockDiagonal'_apply_eq]
        · intro b _ hb; simp [Matrix.blockDiagonal'_apply, hb]
        · simp }
  left_triangle_components V := by
    show codiagMat I (⟨Σ i, (V i).α⟩ : FinV K) * Matrix.blockDiagonal' (fun i => incMat I V i) = 1
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.mul_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp only [Matrix.blockDiagonal'_apply_eq, codiagMat, incMat, Matrix.of_apply, ite_mul,
        one_mul, zero_mul, Matrix.one_apply]
      rw [Finset.sum_eq_single ⟨i, x⟩]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Matrix.blockDiagonal'_apply, hb]
    · simp
  right_triangle_components U := by
    funext i
    show codiagMat I U * incMat I (fun _ : I => U) i = 1
    ext y x
    simp only [Matrix.mul_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [codiagMat, incMat, Matrix.one_apply, eq_comm]
    · intro b _ hb; simp [incMat, hb]
    · simp

variable (S : Type)

/-- Pointwise lift of a functor to `S`-tuples. -/
@[reducible] def ptF {A B : Type*} [Category A] [Category B] (F : A ⥤ B) : (S → A) ⥤ (S → B) where
  obj V s := F.obj (V s)
  map f s := F.map (f s)

/-- Pointwise lift of an adjunction. -/
def ptAdj {A B : Type*} [Category A] [Category B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    ptF S L ⊣ ptF S R where
  unit :=
    { app := fun V s => adj.unit.app (V s)
      naturality := by
        intro V V' f
        funext s
        exact adj.unit.naturality (f s) }
  counit :=
    { app := fun W s => adj.counit.app (W s)
      naturality := by
        intro W W' f
        funext s
        exact adj.counit.naturality (f s) }
  left_triangle_components V := by
    funext s
    exact adj.left_triangle_components (V s)
  right_triangle_components W := by
    funext s
    exact adj.right_triangle_components (W s)

end Pi2

end GroupIso.W23DV
