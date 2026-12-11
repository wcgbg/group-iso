import GroupIso.ThreeTensor.TTI2.Deep.G5.OrbitCount
import GroupIso.MatrixGroup.Components

/-!
# Explicit multiplicity coordinates as copies of a module

For `tensor:balanced-subspace`. Item 1 of `thm:large-component` gives a
block `W ≅ X^{⊕ m}` in explicit coordinates (`CoordsOK`, `CoordRep`, `thm:large-component`): `m`
lists of `n` vectors spanning `W`, on which the local component acts by the same matrices `x s`
on every copy. For a whole space (`L = 0`, `U = F_p^d`) this file turns them into the copies of
`TTI2/Deep/G5/OrbitCount.lean`:

* `cpI w b`: the `b`-th copy `F_p^n → F_p^d`, `y ↦ Σ_k y_k w_{b,k}`;
* `copies_of_coords`: with projections from the basis formed by all the listed vectors, these are
  copies (`Copies`) for the action `s ↦ x s`;
* `firstCopies_eq`: the sum of the first `j` copies is the span of the vectors of the first `j`
  lists.
-/

namespace GroupIso.W7Deep

open Module Matrix GroupIso.MatrixGroup

section Coords

variable {p d : ℕ} [Fact p.Prime] (w : List (List FVec))

/-- The `b`-th copy of `X = F_p^n` in the coordinates `w`: `y ↦ Σ_k y_k w_{b,k}`. -/
noncomputable def cpI (b : Fin (coordM w)) : Vec p (coordN w) →ₗ[ZMod p] Vec p d :=
  Fintype.linearCombination (ZMod p) fun k : Fin (coordN w) => coordVec (p := p) (d := d) w b k

theorem cpI_apply (b : Fin (coordM w)) (y : Vec p (coordN w)) :
    cpI (p := p) (d := d) w b y = ∑ k, y k • coordVec (p := p) (d := d) w b k :=
  Fintype.linearCombination_apply _ _ _

variable {w}

/-- The listed vectors form a basis of `F_p^d`. -/
noncomputable def coordBasis (hco : CoordsOK (p := p) (d := d) ⊥ ⊤ d w) :
    Basis (Fin (coordM w) × Fin (coordN w)) (ZMod p) (Vec p d) :=
  basisOfTopLeSpanOfCardEqFinrank (fun bk => coordVec (p := p) (d := d) w bk.1 bk.2)
    (by
      have h := hco.span
      rw [bot_sup_eq] at h
      rw [← h]
      refine Submodule.span_mono ?_
      rintro v ⟨a, ha, k, hk, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨k, hk⟩), rfl⟩)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hco.card, finrank_fin_fun])

theorem coordBasis_apply (hco : CoordsOK (p := p) (d := d) ⊥ ⊤ d w)
    (bk : Fin (coordM w) × Fin (coordN w)) :
    coordBasis hco bk = coordVec (p := p) (d := d) w bk.1 bk.2 := by
  rw [coordBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

/-- The projection onto the `b`-th copy. -/
noncomputable def cpP (hco : CoordsOK (p := p) (d := d) ⊥ ⊤ d w) (b : Fin (coordM w)) :
    Vec p d →ₗ[ZMod p] Vec p (coordN w) :=
  LinearMap.pi fun k => (Finsupp.lapply (b, k)) ∘ₗ (coordBasis hco).repr.toLinearMap

theorem cpP_apply (hco : CoordsOK (p := p) (d := d) ⊥ ⊤ d w) (b : Fin (coordM w)) (v : Vec p d)
    (k : Fin (coordN w)) : cpP hco b v k = (coordBasis hco).repr v (b, k) := rfl

/-- **Explicit coordinates are copies** (`thm:large-component`): the copies `cpI w` with the
projections `cpP` of the basis of the listed vectors, for the action `s ↦ x s`. -/
theorem copies_of_coords {S : Subgroup (GLin (ZMod p) (Vec p d))}
    (hco : CoordsOK (p := p) (d := d) ⊥ ⊤ d w)
    {x : S →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)} (hx : CoordRep ⊥ S w x) :
    Copies (fun s => Matrix.toLin' (x s)) (cpI (p := p) (d := d) w) (cpP hco) where
  equiv s b y := by
    have hs : ∀ k : Fin (coordN w), ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
        (coordVec (p := p) (d := d) w b k) =
          ∑ l : Fin (coordN w), x s l k • coordVec (p := p) (d := d) w b l := fun k => by
      have := hx s b b.2 k
      rwa [Submodule.mem_bot, sub_eq_zero] at this
    rw [cpI_apply, cpI_apply, map_sum]
    simp only [map_smul, hs, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec, ← Finset.sum_smul]
    congr 1
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  proj b b' y := by
    rw [cpI_apply]
    have : ∑ k', y k' • coordVec (p := p) (d := d) w b' k' =
        ∑ k', y k' • coordBasis hco (b', k') := by simp only [coordBasis_apply]
    rw [this, map_sum]
    simp only [map_smul]
    funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, cpP_apply, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
      smul_eq_mul]
    split_ifs with h
    · subst h
      simp
    · simp [Ne.symm h]
  sum v := by
    conv_rhs => rw [← (coordBasis hco).sum_repr v]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cpI_apply]
    simp only [cpP_apply, coordBasis_apply]

/-- **The sum of the first `j` copies is the span of the first `j` lists.** -/
theorem firstCopies_eq (hwf : ∀ l ∈ w, l.length = coordN w) {j : ℕ} (hj : j ≤ coordM w) :
    firstCopies (cpI (p := p) (d := d) w) hj = vecSpan p d (w.take j).flatten := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [cpI, Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hi : (i : ℕ) < w.length := lt_of_lt_of_le i.2 hj
    have hk : (k : ℕ) < (w[(i : ℕ)]).length := by
      rw [hwf _ (List.getElem_mem hi)]; exact k.2
    refine Submodule.subset_span ⟨w[(i : ℕ)][(k : ℕ)], List.mem_flatten.2 ⟨w[(i : ℕ)],
      List.mem_iff_getElem.2 ⟨i, by rw [List.length_take]; omega, by
        rw [List.getElem_take]⟩, List.getElem_mem hk⟩, ?_⟩
    simp only [coordVec, Fin.val_castLE]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
  · rw [vecSpan, spanVecs, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
    rw [List.length_take] at hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hvl
    have hi' : i < j := by omega
    have hiw : i < w.length := by omega
    have hk' : k < coordN w := by
      rw [List.getElem_take] at hk
      rw [← hwf _ (List.getElem_mem hiw)]; exact hk
    refine (le_iSup (fun i : Fin j => LinearMap.range (cpI (p := p) (d := d) w (Fin.castLE hj i)))
      ⟨i, hi'⟩) ?_
    rw [cpI, Fintype.range_linearCombination]
    refine Submodule.subset_span ⟨⟨k, hk'⟩, ?_⟩
    simp only [coordVec, Fin.val_castLE]
    rw [List.getD_eq_getElem _ _ hiw, List.getD_eq_getElem _ _ (by
      rw [hwf _ (List.getElem_mem hiw)]; exact hk')]
    simp [List.getElem_take]

end Coords

end GroupIso.W7Deep
