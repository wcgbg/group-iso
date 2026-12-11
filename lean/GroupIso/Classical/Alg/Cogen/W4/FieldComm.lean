import GroupIso.Classical.Alg.Cogen.W4.FieldAlg
import GroupIso.MatrixGroup.LC.CoordsLin

/-!
# The field data: the commutant, the primitive element and the minimal polynomial

`matrix:local-structural-input-its-construction` ("the endomorphism field `K` of `X` is its defining matrix field"), in the
stable range of `family:representation-reduction` (natural dimension at least `64`, Witt index at
least `32`, `ClForm.Stable`). The lemmas of `MatrixGroup/LC/CoordsLin.lean` are stated under
`W3Coords.NatHyp`, which asks for natural dimension `68` (there the Witt index is not given and is
recovered from the dimension); here the Witt index is part of the hypothesis
(`IsClassicalMatrixGroup 64 32`), so the same arguments are repeated under `CHyp`, which records
only what they use: the listed matrices have the scalars of `K'` as their commutant.

* `fp_centralizer64`: an `F_p`-linear map commuting with a classical group in the stable range is
  a scalar (as `W3Coords.classical_fp_centralizer`, from `W3Coords.homSub_*` and
  `W3Coords.scalar_of_homSub`).
* `comm_iff_scalar64`: hence a matrix commutes with a group acting as such a classical group
  exactly when it is a scalar of `K'` in the coordinates `e`.
* `CHyp.primElt_spec`, `CHyp.polyOf_spec`: the search finds a primitive element of the commutant,
  and `polyOf` is its minimal polynomial, a valid presented field with root `ℓ`.
-/

namespace GroupIso.W4Cogen

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-! ### The commutant of a classical group in the stable range -/

/-- **The endomorphism field of a natural module in the stable range** (`matrix:local-structural-input-its-construction`): an
`F_p`-linear map of `K^a` commuting with a classical group `T ≤ GL(a, K)` in natural coordinates
(`IsClassicalMatrixGroup 64 32`) is multiplication by a scalar of `K`. The proof of
`W3Coords.classical_fp_centralizer`, with the Witt index given. -/
theorem fp_centralizer64 {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K] {a : ℕ}
    {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup 64 32 T)
    (φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K))
    (hφ : ∀ g ∈ T, ∀ v,
      φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v) :
    ∃ c : K, ∀ v, φ v = c • v := by
  have htop : homSub φ = ⊤ := by
    obtain ⟨ha', hcases⟩ := hT
    rcases hcases with h | ⟨B, hBu, hskew, hdiag, -, h⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, ⟨U, hU, hUi⟩, h⟩ |
      ⟨Q, hQu, ⟨U, hU, hUs⟩, h⟩
    · exact homSub_sl (by omega) h hφ
    · exact homSub_sp hBu hskew hdiag h hφ
    · exact homSub_su hσ1 hσ2 hBu hBh (by omega) hUi h hφ
    · exact homSub_omega hQu (by omega) hUs h hφ
  exact scalar_of_homSub hT htop hφ

section Commutant

variable {n : ℕ} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K'] {a' : ℕ}
  (e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')) {T' : Subgroup (GL (Fin a') K')}
  {Gs : Set (Matrix (Fin n) (Fin n) (ZMod p))}

/-- **The commutant is the field** (`matrix:local-structural-input-its-construction`), in the stable range: if `Gs` acts on
`F_p^n` as the classical group `T'` acts on `K'^{a'}`, through `e`, then a matrix commutes with
`Gs` exactly when it is a scalar of `K'` in the coordinates `e` (as `W3Coords.comm_iff_scalar`). -/
theorem comm_iff_scalar64 (hT : IsClassicalMatrixGroup 64 32 T')
    (h1 : ∀ g ∈ Gs, ∃ t ∈ T', ∀ y, e (g *ᵥ y) = (t : Matrix (Fin a') (Fin a') K') *ᵥ e y)
    (h2 : ∀ t ∈ T', ∃ g ∈ Gs, ∀ y, e (g *ᵥ y) = (t : Matrix (Fin a') (Fin a') K') *ᵥ e y)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    (∀ g ∈ Gs, g * M = M * g) ↔ ∃ c : K', M = scalM e c := by
  constructor
  · intro hM
    let φ : (Fin a' → K') →ₗ[ZMod p] (Fin a' → K') :=
      e.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ e.symm.toLinearMap
    have hφ : ∀ t ∈ T', ∀ v, φ ((t : Matrix (Fin a') (Fin a') K') *ᵥ v) =
        (t : Matrix (Fin a') (Fin a') K') *ᵥ φ v := by
      intro t ht v
      obtain ⟨g, hg, hgt⟩ := h2 t ht
      have hv : (t : Matrix (Fin a') (Fin a') K') *ᵥ v = e (g *ᵥ e.symm v) := by
        rw [hgt, LinearEquiv.apply_symm_apply]
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply]
      rw [hv, LinearEquiv.symm_apply_apply, mulVec_mulVec, ← hM g hg, ← mulVec_mulVec, hgt]
    obtain ⟨c, hc⟩ := fp_centralizer64 (p := p) hT φ hφ
    refine ⟨c, scalM_eq_of e fun y => ?_⟩
    have := hc (e y)
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
      LinearEquiv.symm_apply_apply] at this
    exact this
  · rintro ⟨c, rfl⟩ g hg
    obtain ⟨t, -, ht⟩ := h1 g hg
    refine mat_ext_mulVec' fun y => e.injective ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ht, e_scalM_mulVec, e_scalM_mulVec, ht,
      mulVec_smul]

end Commutant

/-! ### The field from the commutant -/

section Field

variable {n : ℕ} {xs : List FMat} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K']
  {a' : ℕ} {e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')}

/-- The hypotheses: the commutant of the listed matrices `xs` is the image of `K'` under the
scalar matrices in the coordinates `e`, and `a' > 0`. -/
structure CHyp (xs : List FMat) (e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')) : Prop where
  comm : ∀ M, (∀ X ∈ xs, (M[n] X) * M = M * (M[n] X)) ↔ ∃ c : K', M = scalM e c
  pos : 0 < a'

theorem CHyp.n_eq (_ : CHyp xs e) : n = a' * finrank (ZMod p) K' := by
  have := e.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at this
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this

theorem CHyp.n_pos (h : CHyp xs e) : 0 < n := by
  rw [h.n_eq]
  exact Nat.mul_pos h.pos Module.finrank_pos

omit [Fintype K'] in
/-- The span of the commutant basis is the image of `K'`. -/
theorem CHyp.span_eq (h : CHyp xs e) :
    Submodule.span (ZMod p) (Set.range (commM (p := p) n xs)) = LinearMap.range (scalLin e) := by
  ext M
  rw [mem_span_commM, h.comm]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

/-- The commutant has dimension `[K' : F_p]`. -/
theorem CHyp.commB_length (h : CHyp xs e) :
    (commB (p := p) n xs).length = finrank (ZMod p) K' := by
  have h1 := finrank_span_eq_card (commM_indep (p := p) n xs)
  rw [h.span_eq, LinearMap.finrank_range_of_inj (scalM_injective e h.n_pos),
    Fintype.card_fin] at h1
  exact h1.symm

omit [Fintype K'] in
/-- Every combination of the commutant basis is a scalar. -/
theorem CHyp.exists_scal (h : CHyp xs e) (c : FVec) :
    ∃ ℓ : K', (M[n] (thOf p n (commB (p := p) n xs) c)) = scalM e ℓ := by
  have := decMat_thOf_mem (p := p) n xs c
  rw [h.span_eq] at this
  obtain ⟨ℓ, hℓ⟩ := this
  exact ⟨ℓ, hℓ.symm⟩

/-- The image of the orbit of `e_0` under a scalar `ℓ` with `θ = scalM ℓ`. -/
theorem CHyp.decVec_powVec_scal (h : CHyp xs e) {θ : FMat} {ℓ : K'}
    (hθ : (M[n] θ) = scalM e ℓ) (i : ℕ) :
    (V[n] (powVec p n θ (unitVec n 0) i)) =
      e.symm (ℓ ^ i • e (Pi.single ⟨0, h.n_pos⟩ 1)) := by
  rw [decVec_powVec, hθ, ← scalM_pow, scalM_mulVec]
  congr 3
  exact decVec_unitVec' n ⟨0, h.n_pos⟩

/-- The map `c ↦ e⁻¹ (c • e e_0)`. -/
noncomputable def CHyp.orbL (h : CHyp xs e) : K' →ₗ[ZMod p] (Fin n → ZMod p) where
  toFun c := e.symm (c • e (Pi.single ⟨0, h.n_pos⟩ 1))
  map_add' c c' := by rw [add_smul, map_add]
  map_smul' r c := by rw [smul_assoc, map_smul]; rfl

theorem CHyp.orbL_apply (h : CHyp xs e) (c : K') :
    h.orbL c = e.symm (c • e (Pi.single ⟨0, h.n_pos⟩ 1)) := rfl

theorem CHyp.orbL_injective (h : CHyp xs e) : Function.Injective h.orbL := by
  intro c c' hc
  rw [h.orbL_apply, h.orbL_apply] at hc
  have hw : e (Pi.single ⟨0, h.n_pos⟩ 1) ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff]
    intro h0
    have := congrFun h0 ⟨0, h.n_pos⟩
    simp at this
  have := e.symm.injective hc
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  have h2 := congrFun this i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  exact mul_right_cancel₀ hi h2

/-- The test for a primitive element (as `W3Coords.NatHyp.isPrim_iff`). -/
theorem CHyp.isPrim_iff (h : CHyp xs e) {c : FVec} {ℓ : K'}
    (hℓ : (M[n] (thOf p n (commB (p := p) n xs) c)) = scalM e ℓ) :
    isPrim p n (commB (p := p) n xs) c = true ↔
      LinearIndependent (ZMod p) (fun i : Fin (commB (p := p) n xs).length => ℓ ^ (i : ℕ)) := by
  set f := (commB (p := p) n xs).length
  set A := decMat (decFp p) n f (colsMatR n (orb p n (thOf p n (commB (p := p) n xs) c)
    (unitVec n 0) f))
  have hcol : A.col = h.orbL ∘ fun i : Fin f => ℓ ^ (i : ℕ) := by
    funext j i
    simp only [A, Matrix.col_apply, Function.comp_apply]
    rw [decMat_colsMatR_apply, getD_orb _ _ _ j.2, h.decVec_powVec_scal hℓ, h.orbL_apply]
  have hrank : FpLA.rank p n f (colsMatR n (orb p n (thOf p n (commB (p := p) n xs) c)
      (unitVec n 0) f)) = A.rank := FpLA.rank_eq n f _
  unfold isPrim
  rw [beq_iff_eq, hrank, Matrix.rank_eq_finrank_span_cols, hcol,
    ← LinearMap.linearIndependent_iff h.orbL (LinearMap.ker_eq_bot.2 h.orbL_injective),
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, eq_comm]
  rfl

/-- **The search finds a primitive element** (as `W3Coords.NatHyp.primElt_spec`). -/
theorem CHyp.primElt_spec (h : CHyp xs e) {budget : ℕ} (hbud : p ^ n ≤ budget) :
    ∃ ℓ : K', (M[n] (primElt p n budget (commB (p := p) n xs))) = scalM e ℓ ∧
      LinearIndependent (ZMod p) (fun i : Fin (commB (p := p) n xs).length => ℓ ^ (i : ℕ)) := by
  set f := (commB (p := p) n xs).length with hf
  have hfn : f ≤ n := by
    rw [hf, h.commB_length, h.n_eq]
    exact Nat.le_mul_of_pos_left _ h.pos
  have hbf : p ^ f ≤ budget :=
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfn).trans hbud
  obtain ⟨α, hα⟩ := exists_pow_indep (p := p) (K' := K')
  have hmem : scalM e α ∈ Submodule.span (ZMod p) (Set.range (commM (p := p) n xs)) := by
    rw [h.span_eq]; exact ⟨α, rfl⟩
  obtain ⟨y, hy⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod p) |>.1 hmem
  obtain ⟨c, hc, hcy⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete (p := p) hbf y
  have hθc : (M[n] (thOf p n (commB (p := p) n xs) c)) = scalM e α := by
    rw [decMat_thOf, hcy, ← hy]
    rfl
  have hgood : isPrim p n (commB (p := p) n xs) c = true := by
    rw [h.isPrim_iff hθc]
    exact hα.comp (Fin.cast h.commB_length) (Fin.cast_injective _)
  obtain ⟨c', hc'⟩ : ∃ c', (allVecs p f budget).find? (isPrim p n (commB (p := p) n xs)) =
      some c' := by
    cases hfind : (allVecs p f budget).find? (isPrim p n (commB (p := p) n xs)) with
    | none =>
      exact absurd hgood (by simpa using List.find?_eq_none.1 hfind c hc)
    | some c' => exact ⟨c', rfl⟩
  have hgood' := List.find?_some hc'
  obtain ⟨ℓ, hℓ⟩ := h.exists_scal c'
  refine ⟨ℓ, ?_, (h.isPrim_iff hℓ).1 hgood'⟩
  rw [primElt, hc', Option.getD_some, hℓ]

open Polynomial in
/-- The coefficients of `polyOf` express `ℓ^f` in the powers `ℓ^i`, `i < f`. -/
theorem CHyp.polyCoeffs_spec (h : CHyp xs e) {θ : FMat} {ℓ : K'}
    (hθ : (M[n] θ) = scalM e ℓ)
    (hind : LinearIndependent (ZMod p) (fun i : Fin (finrank (ZMod p) K') => ℓ ^ (i : ℕ))) :
    ∑ i : Fin (finrank (ZMod p) K'),
      (V[finrank (ZMod p) K'] (polyCoeffs p n (finrank (ZMod p) K') θ)) i • ℓ ^ (i : ℕ) =
      ℓ ^ finrank (ZMod p) K' := by
  set f := finrank (ZMod p) K'
  have hf1 : 1 ≤ f := Module.finrank_pos
  have : Nonempty (Fin f) := ⟨⟨0, hf1⟩⟩
  have hA : ∀ r : Fin f → ZMod p, decMat (decFp p) n f (colsMatR n (orb p n θ (unitVec n 0) f))
      *ᵥ r = h.orbL (∑ i, r i • ℓ ^ (i : ℕ)) := by
    intro r
    funext k
    simp only [Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [decMat_colsMatR_apply, getD_orb _ _ _ j.2, h.decVec_powVec_scal hθ, h.orbL_apply,
      mul_comm]
  have hb : (V[n] (powVec p n θ (unitVec n 0) f)) = h.orbL (ℓ ^ f) := by
    rw [h.decVec_powVec_scal hθ, h.orbL_apply]
  have htop := hind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin])
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1
    (htop ▸ Submodule.mem_top : ℓ ^ f ∈ Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)))
  obtain ⟨z, hz⟩ : ∃ z, FpLA.solve p n f (colsMatR n (orb p n θ (unitVec n 0) f))
      (powVec p n θ (unitVec n 0) f) = some z := by
    cases hs : FpLA.solve p n f (colsMatR n (orb p n θ (unitVec n 0) f))
        (powVec p n θ (unitVec n 0) f) with
    | none =>
      exact absurd ⟨r, by rw [hA, hr, hb]⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
    | some z => exact ⟨z, rfl⟩
  have hsol := (FpLA.solve_some hz).1
  rw [hA, hb] at hsol
  have hpc : polyCoeffs p n f θ = z := by
    rw [polyCoeffs, hz, Option.getD_some]
  rw [hpc]
  exact h.orbL_injective hsol

open Polynomial in
/-- **The minimal polynomial** (as `W3Coords.NatHyp.polyOf_spec`): `polyOf` presents a field with
a root `ℓ`. -/
theorem CHyp.polyOf_spec (h : CHyp xs e) {θ : FMat} {ℓ : K'}
    (hθ : (M[n] θ) = scalM e ℓ)
    (hind : LinearIndependent (ZMod p) (fun i : Fin (finrank (ZMod p) K') => ℓ ^ (i : ℕ))) :
    (coordField p (polyOf p n (finrank (ZMod p) K') θ)).Valid ∧
      aeval ℓ (coordField p (polyOf p n (finrank (ZMod p) K') θ)).toPoly = 0 := by
  set f := finrank (ZMod p) K'
  have hf1 : 1 ≤ f := Module.finrank_pos
  have : Nonempty (Fin f) := ⟨⟨0, hf1⟩⟩
  have hroot : aeval ℓ (coordField p (polyOf p n f θ)).toPoly = 0 := by
    show aeval ℓ (FieldPres.toPoly ⟨p, polyOf p n f θ⟩) = 0
    rw [toPoly_polyOf, map_add, map_sum, map_pow, aeval_X]
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_neg, Algebra.algebraMap_eq_smul_one]
    rw [← h.polyCoeffs_spec hθ hind]
    simp only [neg_mul, smul_mul_assoc, one_mul, Finset.sum_neg_distrib]
    abel
  refine ⟨⟨Fact.out, ?_, ?_, ?_, ?_⟩, hroot⟩
  · show 1 ≤ (polyOf p n f θ).length - 1
    simp [polyOf]; omega
  · show (polyOf p n f θ).getLast? = some 1
    simp [polyOf]
  · intro c hc
    simp only [polyOf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hc
    rcases hc with ⟨i, -, rfl⟩ | rfl
    · exact Nat.mod_lt _ (Fact.out : p.Prime).pos
    · exact (Fact.out : p.Prime).one_lt
  · have hint : IsIntegral (ZMod p) ℓ := Algebra.IsIntegral.isIntegral ℓ
    have htop := hind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin])
    have hadj : IntermediateField.adjoin (ZMod p) {ℓ} = ⊤ := by
      rw [eq_top_iff]
      rintro x -
      have hx : x ∈ Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)) := by
        rw [htop]; exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul r y _ hy => exact IntermediateField.smul_mem _ hy
    have hdeg : (minpoly (ZMod p) ℓ).natDegree = f := by
      rw [← IntermediateField.adjoin.finrank hint, hadj, IntermediateField.finrank_top']
    have heq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (toPoly_polyOf_monic (p := p) n f θ) (minpoly.dvd _ _ hroot)
      (by rw [toPoly_polyOf_natDegree, hdeg])
    show Irreducible (FieldPres.toPoly ⟨p, polyOf p n f θ⟩)
    rw [heq]
    exact minpoly.irreducible hint

end Field

end GroupIso.W4Cogen
