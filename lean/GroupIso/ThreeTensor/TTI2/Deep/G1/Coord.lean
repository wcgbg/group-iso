import GroupIso.ThreeTensor.TTI.InitCoord
import GroupIso.Deg2.Alg3.CompHom

/-!
# Coordinates of `Z = V₁ ⊗ V₂ ⊗ V₃` and box selections

Supporting lemmas for Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`,
`tensor:flag-comparison`, and `tensor:flag-layer-inputs`): the comparisons on the
two layers of a split of an argument `V_k` along an invariant subspace are presented in the
coordinates of `V₁ ⊗ ⋯ ⊗ (V_k/L) ⊗ ⋯` and `V₁ ⊗ ⋯ ⊗ L ⊗ ⋯`, which are boxes of coordinates of
`Z` (after a change of basis of `V_k` adapted to `L`).

* `eG d`: the coordinates of `Z = V₁ ⊗ V₂ ⊗ V₃` (one component of three plain factors,
  `TTI.rootShape`) as triples of indices, laid out as by `shapeMat` (`TTI.idxG`).
* `mulVec_root`: the action of `shapeMat` in these coordinates.
* `selT`, `selL`: the selection of a box of coordinates (offsets `off i`, sizes `m i`).
* `sel_mulVec`: the selection intertwines the actions, with the compressed matrices on the box,
  when the terms through unselected coordinates vanish; `supp_mulVec`, `selL_inj`: vectors
  supported on the box stay supported, and are determined by their selection.
* `blkHom`: the compression of a representation to a box of a block triangular representation
  (as `Deg2.R1.triHom`).
-/

namespace GroupIso.W4Deep

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.ThreeTensor.TTI (rootShape idxG idxG_val idxG_injective shapeMat_root)

variable {K : Type*} [CommRing K]

/-! ### Coordinates -/

/-- The triples of indices of `Z = V₁ ⊗ V₂ ⊗ V₃`. -/
abbrev Tri (d : ℕ → ℕ) : Type := Fin (d 0) × Fin (d 1) × Fin (d 2)

theorem shapeDim_root (d : ℕ → ℕ) : shapeDim d rootShape = d 0 * d 1 * d 2 := by
  simp [shapeDim, compDim, rootShape]; ring

/-- The coordinates of `Z = V₁ ⊗ V₂ ⊗ V₃` as triples of indices. -/
noncomputable def eG (d : ℕ → ℕ) : Tri d ≃ Fin (shapeDim d rootShape) :=
  Equiv.ofBijective (idxG d) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨idxG_injective d, by simp [Fintype.card_prod, shapeDim_root, mul_assoc]⟩)

@[simp] theorem eG_apply (d : ℕ → ℕ) (x : Tri d) : eG d x = idxG d x := rfl

theorem eG_val (d : ℕ → ℕ) (x : Tri d) :
    (eG d x : ℕ) = x.2.2 + d 2 * x.2.1 + d 1 * d 2 * x.1 := idxG_val d x

/-- **The action of `Z = V₁ ⊗ V₂ ⊗ V₃` in coordinates.** -/
theorem mulVec_root (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (u : Fin (shapeDim d rootShape) → K) (a : Tri d) :
    (shapeMat p d M rootShape *ᵥ u) (eG d a) =
      ∑ c : Tri d, M 0 a.1 c.1 * (M 1 a.2.1 c.2.1 * M 2 a.2.2 c.2.2) * u (eG d c) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (eG d).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eG_apply, eG_apply, shapeMat_root]

/-- The action of `Z` depends only on the matrices of the three factors. -/
theorem shapeMat_root_congr (p : ℕ) (d : ℕ → ℕ) {M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K}
    (h : ∀ i < 3, M i = M' i) : shapeMat p d M rootShape = shapeMat p d M' rootShape := by
  ext s t
  obtain ⟨a, rfl⟩ := (eG d).surjective s
  obtain ⟨c, rfl⟩ := (eG d).surjective t
  rw [eG_apply, eG_apply, shapeMat_root, shapeMat_root, h 0 (by norm_num), h 1 (by norm_num),
    h 2 (by norm_num)]

/-! ### Box selections -/

section Sel

variable (n m off : ℕ → ℕ)

/-- A box of coordinates: offsets `off i` and sizes `m i` with `m i + off i ≤ n i`. -/
def BoxLe : Prop := ∀ i < 3, m i + off i ≤ n i

variable {n m off}

/-- The coordinates of the box. -/
def selT (h : BoxLe n m off) (b : Tri m) : Tri n :=
  (⟨b.1 + off 0, by have := h 0 (by norm_num); have := b.1.2; omega⟩,
    ⟨b.2.1 + off 1, by have := h 1 (by norm_num); have := b.2.1.2; omega⟩,
    ⟨b.2.2 + off 2, by have := h 2 (by norm_num); have := b.2.2.2; omega⟩)

theorem selT_injective (h : BoxLe n m off) : Function.Injective (selT h) := by
  intro x y hxy
  simp only [selT, Prod.mk.injEq, Fin.mk.injEq, add_left_inj] at hxy
  obtain ⟨h0, h1, h2⟩ := hxy
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- A triple with every index in the box is selected. -/
theorem exists_selT (h : BoxLe n m off) (c : Tri n)
    (h0 : off 0 ≤ c.1 ∧ (c.1 : ℕ) < m 0 + off 0) (h1 : off 1 ≤ c.2.1 ∧ (c.2.1 : ℕ) < m 1 + off 1)
    (h2 : off 2 ≤ c.2.2 ∧ (c.2.2 : ℕ) < m 2 + off 2) : ∃ b, selT h b = c :=
  ⟨(⟨c.1 - off 0, by omega⟩, ⟨c.2.1 - off 1, by omega⟩, ⟨c.2.2 - off 2, by omega⟩),
    Prod.ext (Fin.ext (by simp [selT]; omega))
      (Prod.ext (Fin.ext (by simp [selT]; omega)) (Fin.ext (by simp [selT]; omega)))⟩

/-- The selection of a box of coordinates, as a linear map. -/
noncomputable def selL (h : BoxLe n m off) :
    (Fin (shapeDim n rootShape) → K) →ₗ[K] (Fin (shapeDim m rootShape) → K) :=
  LinearMap.funLeft K K fun t => eG n (selT h ((eG m).symm t))

theorem selL_apply (h : BoxLe n m off) (u : Fin (shapeDim n rootShape) → K) (b : Tri m) :
    selL h u (eG m b) = u (eG n (selT h b)) := by
  change u (eG n (selT h ((eG m).symm (eG m b)))) = _
  rw [Equiv.symm_apply_apply]

theorem compF_selT {i : ℕ} (M : Matrix (Fin (n i)) (Fin (n i)) K) (x y : Fin (m i)) :
    compF M (m i) (· + off i) x y = mv M (x + off i) (y + off i) := rfl

/-- **The selection intertwines the actions** when the terms through unselected coordinates
vanish. -/
theorem sel_mulVec (p : ℕ) (h : BoxLe n m off) (M : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) K)
    (u : Fin (shapeDim n rootShape) → K)
    (hz : ∀ (a : Tri m) (c : Tri n), (∀ b, selT h b ≠ c) →
      M 0 (selT h a).1 c.1 * (M 1 (selT h a).2.1 c.2.1 * M 2 (selT h a).2.2 c.2.2) *
        u (eG n c) = 0) :
    selL h (shapeMat p n M rootShape *ᵥ u) =
      shapeMat p m (fun i => compF (M i) (m i) (· + off i)) rootShape *ᵥ selL h u := by
  funext t
  obtain ⟨a, rfl⟩ := (eG m).surjective t
  rw [selL_apply, mulVec_root, mulVec_root]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (selT h))) ?_]
  · rw [Finset.sum_image (fun x _ y _ hxy => selT_injective h hxy)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [selL_apply, compF_selT, compF_selT, compF_selT]
    have e0 : mv (M 0) (a.1 + off 0) (b.1 + off 0) = M 0 (selT h a).1 (selT h b).1 :=
      mv_fin (M 0) (selT h a).1 (selT h b).1
    have e1 : mv (M 1) (a.2.1 + off 1) (b.2.1 + off 1) = M 1 (selT h a).2.1 (selT h b).2.1 :=
      mv_fin (M 1) (selT h a).2.1 (selT h b).2.1
    have e2 : mv (M 2) (a.2.2 + off 2) (b.2.2 + off 2) = M 2 (selT h a).2.2 (selT h b).2.2 :=
      mv_fin (M 2) (selT h a).2.2 (selT h b).2.2
    rw [e0, e1, e2]
  · intro c _ hc
    exact hz a c fun b hb => hc (Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩)

/-- A vector supported on the box. -/
def Supp (h : BoxLe n m off) (u : Fin (shapeDim n rootShape) → K) : Prop :=
  ∀ c, (∀ b, selT h b ≠ c) → u (eG n c) = 0

/-- A vector supported on the box is determined by its selection. -/
theorem selL_inj (h : BoxLe n m off) {u : Fin (shapeDim n rootShape) → K} (hu : Supp h u)
    (h0 : selL h u = 0) : u = 0 := by
  funext t
  obtain ⟨c, rfl⟩ := (eG n).surjective t
  by_cases hc : ∃ b, selT h b = c
  · obtain ⟨b, rfl⟩ := hc
    have := congrFun h0 (eG m b)
    rwa [selL_apply] at this
  · exact hu c fun b hb => hc ⟨b, hb⟩

/-- **Supported vectors stay supported** under matrices whose entries from the box to its
complement vanish. -/
theorem supp_mulVec (p : ℕ) (h : BoxLe n m off) (M : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) K)
    (hM : ∀ c e : Tri n, (∀ b, selT h b ≠ c) → (∃ b, selT h b = e) →
      M 0 c.1 e.1 * (M 1 c.2.1 e.2.1 * M 2 c.2.2 e.2.2) = 0)
    {u : Fin (shapeDim n rootShape) → K} (hu : Supp h u) :
    Supp h (shapeMat p n M rootShape *ᵥ u) := by
  intro c hc
  rw [mulVec_root]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : ∃ b, selT h b = e
  · rw [hM c e hc he, zero_mul]
  · rw [hu e fun b hb => he ⟨b, hb⟩, mul_zero]

end Sel

/-! ### Compressed representations -/

section Blk

variable {G : Type*} [Group G]

/-- **Compression is multiplicative** when the products of entries through unselected coordinates
vanish (as `Deg2.R1.compF_mul_of`). -/
theorem compF_mul_of' {n m : ℕ} {sl : ℕ → ℕ} (hlt : ∀ a < m, sl a < n)
    (hinj : ∀ a < m, ∀ b < m, sl a = sl b → a = b) {A B : Matrix (Fin n) (Fin n) K}
    (hAB : ∀ a < m, ∀ b < m, ∀ l < n, mv A (sl a) l * mv B l (sl b) ≠ 0 → ∃ a' < m, l = sl a') :
    compF (A * B) m sl = compF A m sl * compF B m sl := by
  ext a b
  simp only [compF, Matrix.of_apply, Matrix.mul_apply]
  rw [mv, dite_eq_left ⟨hlt a a.2, hlt b b.2⟩, Matrix.mul_apply]
  let sF : Fin m → Fin n := fun a' => ⟨sl a', hlt a' a'.2⟩
  have hinjF : Function.Injective sF := fun x y h =>
    Fin.ext (hinj x x.2 y y.2 (congrArg Fin.val h))
  have h1 : ∑ l : Fin n, A ⟨sl a, hlt a a.2⟩ l * B l ⟨sl b, hlt b b.2⟩ =
      ∑ l ∈ Finset.univ.image sF, A ⟨sl a, hlt a a.2⟩ l * B l ⟨sl b, hlt b b.2⟩ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    by_contra hne
    obtain ⟨a', ha', he⟩ := hAB a a.2 b b.2 l l.2 (by
      rw [mv, dite_eq_left ⟨hlt a a.2, l.2⟩, mv, dite_eq_left ⟨l.2, hlt b b.2⟩]
      exact hne)
    exact hl (Finset.mem_image.2 ⟨⟨a', ha'⟩, Finset.mem_univ _, Fin.ext he.symm⟩)
  rw [h1, Finset.sum_image fun x _ y _ h => hinjF h]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [mv, dite_eq_left ⟨hlt a a.2, hlt a' a'.2⟩, mv, dite_eq_left ⟨hlt a' a'.2, hlt b b.2⟩]

/-- **The compressed representation** of a block triangular representation (as
`Deg2.R1.triHom`). -/
def blkHom {n m : ℕ} (φ : G →* Matrix (Fin n) (Fin n) K) (sl : ℕ → ℕ) (hlt : ∀ a < m, sl a < n)
    (hinj : ∀ a < m, ∀ b < m, sl a = sl b → a = b)
    (hφ : ∀ g h, ∀ a < m, ∀ b < m, ∀ l < n, mv (φ g) (sl a) l * mv (φ h) l (sl b) ≠ 0 →
      ∃ a' < m, l = sl a') : G →* Matrix (Fin m) (Fin m) K where
  toFun g := compF (φ g) m sl
  map_one' := by rw [map_one]; exact compF_one hlt hinj
  map_mul' g h := by rw [map_mul]; exact compF_mul_of' hlt hinj (hφ g h)

theorem blkHom_apply {n m : ℕ} (φ : G →* Matrix (Fin n) (Fin n) K) (sl : ℕ → ℕ)
    (hlt : ∀ a < m, sl a < n) (hinj : ∀ a < m, ∀ b < m, sl a = sl b → a = b) (hφ) (g : G) :
    blkHom φ sl hlt hinj hφ g = compF (φ g) m sl := rfl

/-- The conjugate of a representation by an invertible matrix. -/
def conjHom {n : ℕ} (φ : G →* Matrix (Fin n) (Fin n) K) (Bi B : Matrix (Fin n) (Fin n) K)
    (h : B * Bi = 1) : G →* Matrix (Fin n) (Fin n) K where
  toFun g := Bi * φ g * B
  map_one' := by
    rw [map_one, Matrix.mul_one]
    exact mul_eq_one_comm.1 h
  map_mul' g g' := by
    rw [map_mul]
    calc Bi * (φ g * φ g') * B = Bi * φ g * (B * Bi) * φ g' * B := by
          rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Bi * φ g * B * (Bi * φ g' * B) := by simp only [Matrix.mul_assoc]

theorem conjHom_apply {n : ℕ} (φ : G →* Matrix (Fin n) (Fin n) K) (Bi B : Matrix (Fin n) (Fin n) K)
    (h : B * Bi = 1) (g : G) : conjHom φ Bi B h g = Bi * φ g * B := rfl

end Blk

end GroupIso.W4Deep
