import GroupIso.ThreeTensor.Alg3.PairingAbs
import GroupIso.ThreeTensor.Alg3.PairingDefs
import GroupIso.Prelim.TensorMatrixValues

/-!
# Transport modulo pairing insertions: coordinates

The coordinates of `cubic:pairing-transport`. The tensor module
`T = X₁^* ⊗ X₂^* ⊗ X₃^*` of a `PairingInst` is the single component `[V₀^*, V₁^*, V₂^*]`
(`pshape`), with coordinate `c + d₂ (b + d₁ a)` for `(a, b, c)` (`tIdxE`).

* `shapeMat_pshape_mulVec`: on these coordinates the linear action is `tensorAct` with the
  contragredient matrices `factorMat`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix

/-- The shape `[V₀^*, V₁^*, V₂^*]` of the tensor module of a `PairingInst`. -/
def pshape : TensorShape := [[⟨0, true, 0⟩, ⟨1, true, 0⟩, ⟨2, true, 0⟩]]

section TCoord

variable (d : ℕ → ℕ)

/-- The coordinates of `T`: `(a, b, c) ↦ c + d₂ (b + d₁ a)`. -/
def tIdxE : Fin (d 0) × Fin (d 1) × Fin (d 2) ≃ Fin (shapeDim d pshape) :=
  ((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (finCongr (mul_one (d 2)).symm)).trans finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by simp [shapeDim, pshape, compDim]))

theorem tIdxE_val (a : Fin (d 0)) (b : Fin (d 1)) (c : Fin (d 2)) :
    (tIdxE d (a, b, c) : ℕ) = c + d 2 * (b + d 1 * a) := by
  simp [tIdxE, finProdFinEquiv_apply_val]
  ring

variable {K : Type*} [CommRing K]

theorem kron_apply_finProd' {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i i' : Fin a) (j j' : Fin b) :
    kron A B (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = A i i' * B j j' := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

theorem blockSum_apply_castAdd'' {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (i j : Fin a) :
    blockSum A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [blockSum, finSumFinEquiv_symm_apply_castAdd]

/-- **The matrix of `T` on the coordinates `(a, b, c)`**: the Kronecker product of the three
factor matrices. -/
theorem shapeMat_pshape_apply (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (x x' : Fin (d 0) × Fin (d 1) × Fin (d 2)) :
    shapeMat p d M pshape (tIdxE d x) (tIdxE d x') =
      factorMat p d M ⟨0, true, 0⟩ x.1 x'.1 * factorMat p d M ⟨1, true, 0⟩ x.2.1 x'.2.1 *
        factorMat p d M ⟨2, true, 0⟩ x.2.2 x'.2.2 := by
  have ht : ∀ y : Fin (d 0) × Fin (d 1) × Fin (d 2), tIdxE d y = Fin.castAdd (shapeDim d [])
      (finProdFinEquiv (y.1, finProdFinEquiv (y.2.1, finProdFinEquiv (y.2.2, (0 : Fin 1))))) := by
    intro y
    apply Fin.ext
    rw [show y = (y.1, y.2.1, y.2.2) from rfl, tIdxE_val]
    simp [finProdFinEquiv_apply_val]
    ring
  rw [ht, ht]
  show blockSum _ _ _ _ = _
  erw [blockSum_apply_castAdd'']
  show kron _ (kron _ (kron _ 1)) _ _ = _
  erw [kron_apply_finProd', kron_apply_finProd', kron_apply_finProd', Matrix.one_apply_eq]
  simp [mul_assoc]

/-- **The action on `T` in the coordinates `(a, b, c)`** is `tensorAct` with the factor
matrices. -/
theorem shapeMat_pshape_mulVec (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (v : Fin (shapeDim d pshape) → K) (x : Fin (d 0) × Fin (d 1) × Fin (d 2)) :
    (shapeMat p d M pshape *ᵥ v) (tIdxE d x) =
      tensorAct (factorMat p d M ⟨0, true, 0⟩) (factorMat p d M ⟨1, true, 0⟩)
        (factorMat p d M ⟨2, true, 0⟩) (fun a b c => v (tIdxE d (a, b, c))) x.1 x.2.1 x.2.2 := by
  simp only [Matrix.mulVec, dotProduct, tensorAct]
  rw [← Equiv.sum_comp (tIdxE d)]
  simp only [Fintype.sum_prod_type, shapeMat_pshape_apply]

open GroupIso.GroupIsoSec.CohomAlg in
theorem lt_shapeDim (s : TensorShape) (hs : s = pshape) (a : Fin (d 0)) (b : Fin (d 1))
    (c : Fin (d 2)) : (c : ℕ) + d 2 * (b + d 1 * a) < shapeDim d s := by
  subst hs
  rw [← tIdxE_val]
  exact (tIdxE d (a, b, c)).2

open GroupIso.GroupIsoSec.CohomAlg in
/-- **The action on `T` at natural coordinates** (any shape equal to `pshape`). -/
theorem vv_shapeMat_mulVec (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (s : TensorShape) (hs : s = pshape) (v : Fin (shapeDim d s) → K) (a : Fin (d 0))
    (b : Fin (d 1)) (c : Fin (d 2)) :
    vv (shapeMat p d M s *ᵥ v) (c + d 2 * (b + d 1 * a)) =
      tensorAct (factorMat p d M ⟨0, true, 0⟩) (factorMat p d M ⟨1, true, 0⟩)
        (factorMat p d M ⟨2, true, 0⟩) (fun a b c => vv v (c + d 2 * (b + d 1 * a))) a b c := by
  subst hs
  rw [← tIdxE_val, vv_fin, shapeMat_pshape_mulVec]
  congr 1
  funext a' b' c'
  rw [← tIdxE_val, vv_fin]

open GroupIso.GroupIsoSec.CohomAlg in
theorem eq_of_vv (s : TensorShape) (hs : s = pshape) {v w : Fin (shapeDim d s) → K}
    (h : ∀ (a : Fin (d 0)) (b : Fin (d 1)) (c : Fin (d 2)),
      vv v (c + d 2 * (b + d 1 * a)) = vv w (c + d 2 * (b + d 1 * a))) : v = w := by
  subst hs
  funext k
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (tIdxE d).surjective k
  have := h a b c
  rwa [← tIdxE_val, vv_fin, vv_fin] at this

end TCoord

section Flat

variable {K : Type*} [CommRing K] (r c : ℕ)

/-- Flattening `r × c` matrices row-major: `β ↦ (β (k / c) (k % c))_k`. -/
def flatE : Matrix (Fin r) (Fin c) K ≃ₗ[K] (Fin (r * c) → K) :=
  (LinearEquiv.curry K K (Fin r) (Fin c)).symm.trans
    (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm)

theorem flatE_apply (β : Matrix (Fin r) (Fin c) K) (k : Fin (r * c)) :
    flatE r c β k = β (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

theorem flatE_symm_apply (v : Fin (r * c) → K) (x : Fin r) (y : Fin c) :
    (flatE r c).symm v x y = v (finProdFinEquiv (x, y)) := by
  have h := flatE_apply r c ((flatE r c).symm v) (finProdFinEquiv (x, y))
  rw [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] at h
  exact h.symm

end Flat

section Forms

open GroupIso.GroupIsoSec.CohomAlg2

variable {p : ℕ} [Fact p.Prime] (r c : ℕ)

/-- The `r × c` matrix of a flattened vector. -/
def unflat (v : FVec) : Matrix (Fin r) (Fin c) (ZMod p) :=
  (flatE r c).symm (decVec (decFp p) (r * c) v)

theorem decVec_flatL (β : FMat) :
    decVec (decFp p) (r * c) (flatL p r c β) = flatE r c (decMat (decFp p) r c β) := by
  funext k
  simp only [decVec, flatL, flatE_apply, decMat]
  rw [getD_map_range _ _ k.2, decFp_singleton, cast_md]
  have h1 : (finProdFinEquiv.symm k).1.val = k / c := by
    simp [finProdFinEquiv_symm_apply, Fin.divNat]
  have h2 : (finProdFinEquiv.symm k).2.val = k % c := by
    simp [finProdFinEquiv_symm_apply, Fin.modNat]
  rw [h1, h2]
  rfl

/-- The span of the flattened listed forms is the flattened span of the decoded forms. -/
theorem spanVecs_flatAll (fs : List FMat) :
    spanVecs (decFp p) (r * c) (flatAll p r c fs) =
      (Submodule.span (ZMod p) {B | ∃ β ∈ fs, decMat (decFp p) r c β = B}).map
        (flatE (K := ZMod p) r c).toLinearMap := by
  rw [spanVecs, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hv
    exact ⟨_, ⟨β, hβ, rfl⟩, (decVec_flatL r c β).symm⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨flatL p r c β, List.mem_map.2 ⟨β, hβ, rfl⟩, decVec_flatL r c β⟩

/-- The basis forms. -/
def basForm (bas : List FVec) (l : Fin bas.length) : Matrix (Fin r) (Fin c) (ZMod p) :=
  unflat r c bas[l]

/-- **The computed basis spans the space of forms.** -/
theorem span_basForm (fs : List FMat) :
    Submodule.span (ZMod p) (Set.range (basForm (p := p) r c
        (FpLA.spanBasis p (r * c) (flatAll p r c fs)))) =
      Submodule.span (ZMod p) {B | ∃ β ∈ fs, decMat (decFp p) r c β = B} := by
  have h := FpLA.spanBasis_span (p := p) (r * c) (flatAll p r c fs)
  rw [spanVecs_flatAll] at h
  have h2 := congrArg (Submodule.map (flatE (K := ZMod p) r c).symm.toLinearMap) h
  rw [← Submodule.map_comp] at h2
  rw [LinearEquiv.symm_comp, Submodule.map_id] at h2
  rw [← h2, spanVecs, Submodule.map_span]
  congr 1
  ext B
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨_, ⟨_, List.getElem_mem l.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨l, hl⟩, rfl⟩

/-- **The computed basis forms are linearly independent.** -/
theorem li_basForm (fs : List FMat) :
    LinearIndependent (ZMod p) (basForm (p := p) r c (FpLA.spanBasis p (r * c) (flatAll p r c fs))) := by
  have h := (FpLA.spanBasis_linearIndependent (p := p) (r * c) (flatAll p r c fs)).map'
    (flatE (K := ZMod p) r c).symm.toLinearMap (LinearEquiv.ker _)
  exact h

end Forms

end GroupIso.ThreeTensor.Alg3
