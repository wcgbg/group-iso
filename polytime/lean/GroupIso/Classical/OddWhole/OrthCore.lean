import GroupIso.Classical.OddWhole.OrthWitt
import GroupIso.Classical.OddWhole.OrthRadPair

/-!
# Orthogonal factors: assembly

`orth_std_h1`: `H^1 = 0` for the two-sided modules `V^{[r₁]} ⊗ V^{[r₂]}` and the basic modules
`V^{[r]}` of `Ω(Q)` in standard coordinates, assembled from the steps (`OrthLevi.lean`,
`OrthRadNat.lean`, `OrthRadPair.lean`, `OrthGen.lean`) by the order of normalizations
`cocycle_glue` (`family:odd-whole-hom`); `orth_factor_h1`: the same for every valid stable form, by
`orth_exists_std`, the change of basis and the dual reduction. Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

/-! ## An alternating matrix with square `-1` -/

theorem exists_J {K : Type} [Field K] {m : ℕ} (hm : Even m) :
    ∃ J : Matrix (Fin m) (Fin m) K, Jᵀ = -J ∧ J * J = -1 := by
  obtain ⟨r, rfl⟩ := hm
  let J₀ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K := Matrix.fromBlocks 0 1 (-1) 0
  refine ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv J₀, ?_, ?_⟩
  · rw [Matrix.transpose_reindex]
    have : J₀ᵀ = -J₀ := by
      simp [J₀, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    rw [this]
    ext i j
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have : J₀ * J₀ = -1 := by
      simp [J₀, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
    rw [this]
    ext i j
    simp [Matrix.one_apply]

section Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {m k n : ℕ}
  {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n} {H : Matrix (Fin k) (Fin k) K}
  {Q : QuadraticForm K (Fin n → K)}

omit [Fintype K] in
/-- The hypotheses of `cocycle_glue` that concern the group. -/
theorem glue_group (hm : 2 ≤ m) (hme : Even m) (h2 : (2 : K) ≠ 0)
    (hQ : polarMat Q = stdB σ H) (hH : Hᵀ = H) (hHu : IsUnit H.det)
    (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J) (hJ2 : J * J = -1)
    (hsiegel : omegaG Q ≤ Subgroup.closure (Cited.siegelSet Q)) :
    let w := wΩ h2 hQ hH J hJt hJ2
    w * w ∈ leviSub σ Q ∧ (∀ l ∈ leviSub σ Q, w * l * w⁻¹ ∈ leviSub σ Q) ∧
      ∀ g : (ClForm.orthogonal Q).derived, g ∈ Subgroup.closure
        ((leviSub σ Q : Set (ClForm.orthogonal Q).derived) ∪ radSet σ H Q ∪
          (fun u => w * u * w⁻¹) '' radSet σ H Q) := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨-1, neg_one_mem_slG hme, ?_⟩
    exact (wGL_mul_self σ J hJ2).symm
  · rintro l ⟨g, hg, hgl⟩
    refine ⟨JGL J hJ2 * dualHom m g * (JGL J hJ2)⁻¹, conj_mem_slG (dualHom_mem_slG hg), ?_⟩
    change _ = wGL σ J hJ2 * (l : GL (Fin n) K) * (wGL σ J hJ2)⁻¹
    rw [show (l : GL (Fin n) K) = leviGL σ g from hgl.symm, wGL_conj_levi σ J hJt hJ2]
  · intro g
    set T := Subgroup.closure ((leviSub σ Q : Set (ClForm.orthogonal Q).derived) ∪
      radSet σ H Q ∪ (fun u => w * u * w⁻¹) '' radSet σ H Q)
    have hle : Subgroup.closure ((leviGL σ '' (slG K m : Set (GL (Fin m) K))) ∪
        {g | ∃ (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K),
          Cᵀ + C + Yᵀ * H * Y = 0 ∧ g = radGL σ H Y C} ∪
        {g | ∃ (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K),
          Cᵀ + C + Yᵀ * H * Y = 0 ∧ g = oradGL σ H Y C}) ≤
        T.map (ClForm.orthogonal Q).derived.subtype := by
      rw [Subgroup.closure_le]
      rintro x ((⟨g', hg', rfl⟩ | ⟨Y, C, hC, rfl⟩) | ⟨Y, C, hC, rfl⟩)
      · refine ⟨⟨leviGL σ g', leviGL_mem_omegaG h2 hQ hm hg'⟩, Subgroup.subset_closure ?_, rfl⟩
        exact Or.inl (Or.inl ⟨g', hg', rfl⟩)
      · refine ⟨⟨radGL σ H Y C, radGL_mem_omegaG h2 hQ hH hC⟩, Subgroup.subset_closure ?_, rfl⟩
        exact Or.inl (Or.inr ⟨Y, C, hC, rfl⟩)
      · have hC' := wconj_valid J hJt hC
        refine ⟨w * ⟨radGL σ H (Y * J) (-(J * C * J)), radGL_mem_omegaG h2 hQ hH hC'⟩ * w⁻¹,
          Subgroup.subset_closure (Or.inr ⟨_, ⟨_, _, hC', rfl⟩, rfl⟩), ?_⟩
        exact wGL_conj_rad J hJt hJ2 Y C
    obtain ⟨t, ht, hteq⟩ := hle (std_generation h2 hm hQ hH hHu hsiegel g.2)
    have : t = g := Subtype.ext hteq
    rwa [← this]

/-- **`H^1 = 0` in standard coordinates** (`family:odd-whole-hom`), from the steps
`std_levi_pair`, `std_levi_nat`, `std_radical_pair`, `std_radical_nat`, `std_generation` by
`cocycle_glue`. -/
theorem orth_std_h1 (hn : 64 ≤ n) (hm : 32 ≤ m) (hme : Even m) (h2 : (2 : K) ≠ 0)
    (hQ : polarMat Q = stdB σ H) (hH : Hᵀ = H) (hHu : IsUnit H.det) (hgl : FiniteGLH1 p K)
    (hsiegel : omegaG Q ≤ Subgroup.closure (Cited.siegelSet Q)) :
    (∀ r₁ r₂, H1Zero (pairRep Q p r₁ r₂)) ∧ ∀ r, H1Zero (natRep Q p r) := by
  obtain ⟨J, hJt, hJ2⟩ := exists_J (K := K) hme
  obtain ⟨hw, hwL, hgen⟩ := glue_group (by omega) hme h2 hQ hH hHu J hJt hJ2 hsiegel
  refine ⟨fun r₁ r₂ => ?_, fun r => ?_⟩
  · exact cocycle_glue h2 (pairRep Q p r₁ r₂) (leviSub σ Q) _ hw hwL _ hgen
      (fun c hc => std_levi_pair (by omega) h2 hQ hgl r₁ r₂ c hc)
      (fun c hc hcL hcw => std_radical_pair hn hm hme h2 hQ hH hHu J hJt hJ2 r₁ r₂ c hc hcL hcw)
  · exact cocycle_glue h2 (natRep Q p r) (leviSub σ Q) _ hw hwL _ hgen
      (fun c hc => std_levi_nat (by omega) h2 hQ hgl r c hc)
      (fun c hc hcL _ => std_radical_nat hm hme h2 hQ hH hHu J hJt hJ2 r c hc hcL)

end Core

/-! ## Siegel transformations under a change of basis -/

section SiegelConj

variable {K : Type} [Field K] {n : ℕ}

theorem siegel_compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K) {g : GL (Fin n) K}
    (hg : g ∈ Cited.siegelSet Q) : g₀⁻¹ * g * g₀ ∈ Cited.siegelSet (compGL Q g₀) := by
  obtain ⟨u, v, hu, huv, hx⟩ := hg
  set ginv : Matrix (Fin n) (Fin n) K := ((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have e1 : ∀ x, (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ (ginv *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hpol : ∀ x y, QuadraticMap.polar (compGL Q g₀) x y =
      QuadraticMap.polar Q ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ x)
        ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ y) := fun x y => by
    simp [QuadraticMap.polar, Matrix.mulVec_add]
  refine ⟨ginv *ᵥ u, ginv *ᵥ v, by simp [e1, hu], by rw [hpol, e1, e1, huv], fun x => ?_⟩
  rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hpol, e1, compGL_apply]
  rw [show ginv *ᵥ ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ x) = x by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]]

theorem hsiegel_compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K)
    (hsiegel : omegaG Q ≤ Subgroup.closure (Cited.siegelSet Q)) :
    omegaG (compGL Q g₀) ≤ Subgroup.closure (Cited.siegelSet (compGL Q g₀)) := by
  intro h hh
  have h1 : g₀ * h * g₀⁻¹ ∈ Subgroup.closure (Cited.siegelSet Q) :=
    hsiegel (conj_mem_omegaG_of_compGL Q g₀ hh)
  have h2 : (Subgroup.closure (Cited.siegelSet Q)).map (MulAut.conj g₀⁻¹).toMonoidHom ≤
      Subgroup.closure (Cited.siegelSet (compGL Q g₀)) := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    have := siegel_compGL Q g₀ hg
    simpa [MulAut.conj_apply] using Subgroup.subset_closure this
  have := h2 ⟨_, h1, rfl⟩
  simpa [MulAut.conj_apply, mul_assoc] using this

end SiegelConj

/-! ## Every valid stable form -/

/-- **`H^1 = 0` for the full matrix modules of an orthogonal factor** (`family:odd-whole-hom`), from the steps: standard coordinates (`orth_exists_std`), the change of basis
(`orth_basis_change`), `orth_std_h1` and the dual reduction (`orth_dual_reduce`). -/
theorem orth_factor_h1 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
    (hp : p ≠ 2) {n : ℕ} (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (hgl : FiniteGLH1 p K)
    (hsiegel : omegaG Q ≤ Subgroup.closure (Cited.siegelSet Q)) :
    (∀ r₁ d₁ r₂ d₂, H1Zero (Cited.clPairRep p (ClForm.orthogonal Q) r₁ d₁ r₂ d₂)) ∧
      ∀ r d, H1Zero (matRep (Cited.clBasicHom p (ClForm.orthogonal Q) r d)) := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  obtain ⟨k, σ, H, g₀, hH, hHu, hQ⟩ := orth_exists_std h2 Q hV hS
  have hstd := orth_std_h1 (p := p) (σ := σ) hS.1 le_rfl (by decide) h2 hQ hH hHu hgl
    (hsiegel_compGL Q g₀ hsiegel)
  have hbase := orth_basis_change (p := p) Q g₀ hstd.1 hstd.2
  exact orth_dual_reduce Q hV hbase.1 hbase.2

end GroupIso.Classical.P6Orth
