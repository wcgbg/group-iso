import GroupIso.MatrixGroup.LC.CoordsMath
import GroupIso.MatrixGroup.LC.CoordsAlg
import GroupIso.MatrixGroup.LC.LinkMain
import Mathlib.FieldTheory.PrimitiveElement

/-!
# `thm:large-component`, item 4: the coordinate algorithm, decoding and the commutant

`matrix:local-structural-input-its-construction`. Decoding lemmas for the list functions of `CoordsAlg.lean`, and the
commutant of a group acting on `X = F_p^n` as a classical group on its natural module
`e : X ≅ K'^{a'}`:

* `comm_iff_scalar`: a matrix commutes with the group exactly when it is a scalar of `K'` in the
  coordinates `e` (from `classical_fp_centralizer`).
* `scalM`: the matrix of the scalar `c ∈ K'`, an injective `F_p`-linear and multiplicative map
  onto the commutant; so the listed commutant basis has `[K' : F_p]` elements
  (`NatHyp.commB_length`).
* `NatHyp.isPrim_iff`, `NatHyp.primElt_spec`: the test `isPrim` recognises a scalar `ℓ` whose
  powers `ℓ^i`, `i < f`, are independent, and the search finds one (a primitive element of
  `K'` over `F_p`).
* `NatHyp.polyOf_spec`: `polyOf` is the minimal polynomial of `ℓ`, a valid field presentation
  with root `ℓ`.
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-! ### Decoding -/

section Decode

theorem decVec_unitVec' (n : ℕ) (l : Fin n) : (V[n] (unitVec n l)) = Pi.single l 1 := by
  funext i
  simp only [decVec, unitVec]
  rw [getD_map_range n _ _ i.2]
  by_cases h : (i : ℕ) = l
  · have h' : i = l := Fin.ext h
    simp [h', decFp]
  · have h' : i ≠ l := fun h' => h (congrArg Fin.val h')
    simp [h, h', decFp]

theorem decVec_powVec (n : ℕ) (θ : FMat) (v : FVec) (i : ℕ) :
    (V[n] (powVec p n θ v i)) = (M[n] θ) ^ i *ᵥ (V[n] v) := by
  induction i with
  | zero => simp [powVec]
  | succ i ih =>
    rw [powVec, Function.iterate_succ_apply', mulVecF_dec, ← powVec, ih, pow_succ',
      ← mulVec_mulVec]

omit [Fact p.Prime] in
theorem length_orb (n : ℕ) (θ : FMat) (v : FVec) (k : ℕ) : (orb p n θ v k).length = k := by
  simp [orb]

omit [Fact p.Prime] in
theorem getD_orb (n : ℕ) (θ : FMat) (v : FVec) {k i : ℕ} (hi : i < k) :
    (orb p n θ v k).getD i [] = powVec p n θ v i := by
  simp [orb, List.getD_eq_getElem?_getD, hi]

theorem decVec_orb (n : ℕ) (θ : FMat) (v : FVec) (k : ℕ) (i : Fin (orb p n θ v k).length) :
    (V[n] (orb p n θ v k)[i]) = (M[n] θ) ^ (i : ℕ) *ᵥ (V[n] v) := by
  have h : (orb p n θ v k)[i] = powVec p n θ v i := by
    rw [Fin.getElem_fin, ← List.getD_eq_getElem _ [] i.2, getD_orb]
    simpa [length_orb] using i.2
  rw [h, decVec_powVec]

theorem decMat_thOf (n : ℕ) (Cb : List FVec) (c : FVec) :
    (M[n] (thOf p n Cb c)) =
      ∑ t : Fin Cb.length, (V[Cb.length] c) t • unvecR (V[n * n] Cb[t]) := by
  rw [thOf, vecToMatR_dec, combo_dec]
  have h : ∀ y : Fin (n * n) → ZMod p, unvecR y = unvecRLin (ZMod p) n n y := fun _ => rfl
  simp only [h, map_sum, map_smul]

end Decode

/-! ### Scalars in natural coordinates -/

section Scalar

variable {n : ℕ} {K' : Type} [Field K'] [Algebra (ZMod p) K'] {a' : ℕ}
  (e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K'))

/-- Multiplication by `c ∈ K'` on `K'^{a'}`, as an `F_p`-linear map. -/
def smulL (c : K') : (Fin a' → K') →ₗ[ZMod p] (Fin a' → K') where
  toFun v := c • v
  map_add' v w := smul_add c v w
  map_smul' r v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Algebra.smul_def, Algebra.smul_def]
    ring

/-- The matrix over `F_p` of the scalar `c` in the coordinates `e`. -/
noncomputable def scalM (c : K') : Matrix (Fin n) (Fin n) (ZMod p) :=
  LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ smulL c ∘ₗ e.toLinearMap)

theorem scalM_mulVec (c : K') (y : Fin n → ZMod p) : scalM e c *ᵥ y = e.symm (c • e y) := by
  rw [← Matrix.toLin'_apply, scalM, Matrix.toLin'_toMatrix']
  rfl

theorem e_scalM_mulVec (c : K') (y : Fin n → ZMod p) : e (scalM e c *ᵥ y) = c • e y := by
  rw [scalM_mulVec, LinearEquiv.apply_symm_apply]

theorem mat_ext_mulVec' {m : ℕ} {R : Type*} [CommRing R] {A B : Matrix (Fin m) (Fin m) R}
    (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem scalM_eq_of {c : K'} {M : Matrix (Fin n) (Fin n) (ZMod p)}
    (h : ∀ y, e (M *ᵥ y) = c • e y) : M = scalM e c :=
  mat_ext_mulVec' fun y => e.injective (by rw [h, e_scalM_mulVec])

theorem scalM_mul (c c' : K') : scalM e (c * c') = scalM e c * scalM e c' :=
  (scalM_eq_of e fun y => by
    rw [← mulVec_mulVec, e_scalM_mulVec, e_scalM_mulVec, smul_smul]).symm

theorem scalM_one : scalM e (1 : K') = 1 :=
  (scalM_eq_of e fun y => by rw [one_mulVec, one_smul]).symm

theorem scalM_pow (c : K') (i : ℕ) : scalM e (c ^ i) = scalM e c ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, scalM_one]
  | succ i ih => rw [pow_succ, pow_succ, scalM_mul, ih]

theorem scalM_add (c c' : K') : scalM e (c + c') = scalM e c + scalM e c' :=
  (scalM_eq_of e fun y => by
    rw [add_mulVec, map_add, e_scalM_mulVec, e_scalM_mulVec, add_smul]).symm

theorem scalM_smul (r : ZMod p) (c : K') : scalM e (r • c) = r • scalM e c :=
  (scalM_eq_of e fun y => by
    rw [smul_mulVec, map_smul, e_scalM_mulVec, smul_assoc]).symm

/-- `scalM` as an `F_p`-linear map. -/
noncomputable def scalLin : K' →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p) where
  toFun := scalM e
  map_add' := scalM_add e
  map_smul' := scalM_smul e

theorem scalM_injective (hn : 0 < n) : Function.Injective (scalM e) := by
  intro c c' h
  have hy : e (Pi.single ⟨0, hn⟩ 1) ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact fun h0 => one_ne_zero (congrFun h0 ⟨0, hn⟩ |>.symm.trans (by simp) |>.symm)
  have := congrArg (fun M => e (M *ᵥ Pi.single ⟨0, hn⟩ 1)) h
  simp only [e_scalM_mulVec] at this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have h2 := congrFun this i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  exact mul_right_cancel₀ hi h2

end Scalar

/-! ### The commutant of a classical group -/

section Commutant

variable {n : ℕ} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K'] {a' : ℕ}
  (e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')) {T' : Subgroup (GL (Fin a') K')}
  {Gs : Set (Matrix (Fin n) (Fin n) (ZMod p))}

/-- **The commutant is the field** (`matrix:local-structural-input-its-construction`). If `Gs` acts on `X = F_p^n` as the
classical group `T'` acts on `K'^{a'}`, through `e`, then a matrix commutes with `Gs` exactly when
it is a scalar of `K'` in the coordinates `e`. -/
theorem comm_iff_scalar (ha : 68 ≤ a') (hT : IsClassicalMatrixGroup 0 0 T')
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
    obtain ⟨c, hc⟩ := classical_fp_centralizer (p := p) ha hT φ hφ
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

/-! ### The commutant basis -/

section Basis

variable (n : ℕ) (xs : List FMat)

/-- The listed basis of the commutant, as `n²`-vectors. -/
abbrev commB : List FVec := interBasis p n n (xs.map fun X => (X, X))

/-- The decoded basis matrices of the commutant. -/
noncomputable def commM (t : Fin (commB (p := p) n xs).length) : Matrix (Fin n) (Fin n) (ZMod p) :=
  unvecR (V[n * n] (commB (p := p) n xs)[t])

theorem mem_span_commM (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    M ∈ Submodule.span (ZMod p) (Set.range (commM (p := p) n xs)) ↔
      ∀ X ∈ xs, (M[n] X) * M = M * (M[n] X) := by
  have h := span_interBasis_mats (p := p) n n (xs.map fun X => (X, X))
  have hset : {M | ∃ N ∈ (interBasis p n n (xs.map fun X => (X, X))).map (vecToMatR n n),
      decMat (decFp p) n n N = M} = Set.range (commM (p := p) n xs) := by
    ext M
    simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
      exact ⟨⟨t, ht⟩, (vecToMatR_dec n n _).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, List.getElem_mem t.2, rfl⟩, vecToMatR_dec n n _⟩
  rw [hset] at h
  rw [← SetLike.mem_coe, h]
  simp only [List.mem_map, Set.mem_ofPred_eq]
  constructor
  · intro hM X hX
    exact hM (X, X) ⟨X, hX, rfl⟩
  · rintro hM _ ⟨X, hX, rfl⟩
    exact hM X hX

theorem commM_indep : LinearIndependent (ZMod p) (commM (p := p) n xs) := by
  have h := FpLA.kernel_linearIndependent (p := p)
    (interRows p n n (xs.map fun X => (X, X))).length (n * n)
    (interRows p n n (xs.map fun X => (X, X)))
  exact h.map' (unvecRLin (ZMod p) n n).toLinearMap (unvecRLin (ZMod p) n n).ker

theorem decMat_thOf_mem (c : FVec) :
    (M[n] (thOf p n (commB (p := p) n xs) c)) ∈
      Submodule.span (ZMod p) (Set.range (commM (p := p) n xs)) := by
  rw [decMat_thOf]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

end Basis

/-! ### The field from the commutant -/

section Field

variable {n : ℕ} {xs : List FMat} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K']
  {a' : ℕ} {e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')} {T' : Subgroup (GL (Fin a') K')}
  {Gs : Set (Matrix (Fin n) (Fin n) (ZMod p))}

/-- The hypotheses: the listed matrices `xs` and the group `Gs` have the same commutant, and `Gs`
acts on `X = F_p^n` as the classical group `T'` on `K'^{a'}`, through `e`. -/
structure NatHyp (xs : List FMat) (e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K'))
    (T' : Subgroup (GL (Fin a') K')) (Gs : Set (Matrix (Fin n) (Fin n) (ZMod p))) : Prop where
  comm : ∀ M, (∀ X ∈ xs, (M[n] X) * M = M * (M[n] X)) ↔ ∀ g ∈ Gs, g * M = M * g
  dim : 68 ≤ a'
  classical : IsClassicalMatrixGroup 0 0 T'
  h1 : ∀ g ∈ Gs, ∃ t ∈ T', ∀ y, e (g *ᵥ y) = (t : Matrix (Fin a') (Fin a') K') *ᵥ e y
  h2 : ∀ t ∈ T', ∃ g ∈ Gs, ∀ y, e (g *ᵥ y) = (t : Matrix (Fin a') (Fin a') K') *ᵥ e y

theorem NatHyp.n_eq (_ : NatHyp xs e T' Gs) : n = a' * finrank (ZMod p) K' := by
  have := e.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at this
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this

theorem NatHyp.n_pos (h : NatHyp xs e T' Gs) : 0 < n := by
  rw [h.n_eq]
  exact Nat.mul_pos (by have := h.dim; omega) Module.finrank_pos

/-- The span of the commutant basis is the image of `K'`. -/
theorem NatHyp.span_eq (h : NatHyp xs e T' Gs) :
    Submodule.span (ZMod p) (Set.range (commM (p := p) n xs)) = LinearMap.range (scalLin e) := by
  ext M
  rw [mem_span_commM, h.comm, comm_iff_scalar e h.dim h.classical h.h1 h.h2]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

/-- The commutant has dimension `[K' : F_p]`. -/
theorem NatHyp.commB_length (h : NatHyp xs e T' Gs) :
    (commB (p := p) n xs).length = finrank (ZMod p) K' := by
  have h1 := finrank_span_eq_card (commM_indep (p := p) n xs)
  rw [h.span_eq, LinearMap.finrank_range_of_inj (scalM_injective e h.n_pos),
    Fintype.card_fin] at h1
  exact h1.symm

/-- Every combination of the commutant basis is a scalar. -/
theorem NatHyp.exists_scal (h : NatHyp xs e T' Gs) (c : FVec) :
    ∃ ℓ : K', (M[n] (thOf p n (commB (p := p) n xs) c)) = scalM e ℓ := by
  have := decMat_thOf_mem (p := p) n xs c
  rw [h.span_eq] at this
  obtain ⟨ℓ, hℓ⟩ := this
  exact ⟨ℓ, hℓ.symm⟩

/-- The columns of `colsMatR`. -/
theorem decMat_colsMatR_apply (N k : ℕ) (vs : List FVec) (i : Fin N) (j : Fin k) :
    decMat (decFp p) N k (colsMatR N vs) i j = (V[N] (vs.getD j [])) i := by
  simp only [decMat, colsMatR, decVec]
  rw [getD_map_range _ _ _ i.2]
  by_cases hj : (j : ℕ) < vs.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    simp [decFp, velt]
  · have h1 : (vs.map fun v => [velt v i]).getD j [] = [] :=
      List.getD_eq_default _ _ (by simpa using hj)
    have h2 : vs.getD j [] = [] := List.getD_eq_default _ _ (by omega)
    rw [h1, h2]
    simp [decFp]

/-- The image of the orbit of `e_0` under a scalar `ℓ` with `θ = scalM ℓ`. -/
theorem decVec_powVec_scal (h : NatHyp xs e T' Gs) {θ : FMat} {ℓ : K'}
    (hθ : (M[n] θ) = scalM e ℓ) (i : ℕ) :
    (V[n] (powVec p n θ (unitVec n 0) i)) =
      e.symm (ℓ ^ i • e (Pi.single ⟨0, h.n_pos⟩ 1)) := by
  rw [decVec_powVec, hθ, ← scalM_pow, scalM_mulVec]
  congr 3
  exact decVec_unitVec' n ⟨0, h.n_pos⟩

/-- The map `c ↦ e⁻¹ (c • e e_0)`. -/
noncomputable def orbL (h : NatHyp xs e T' Gs) : K' →ₗ[ZMod p] (Fin n → ZMod p) where
  toFun c := e.symm (c • e (Pi.single ⟨0, h.n_pos⟩ 1))
  map_add' c c' := by rw [add_smul, map_add]
  map_smul' r c := by rw [smul_assoc, map_smul]; rfl

theorem orbL_apply (h : NatHyp xs e T' Gs) (c : K') :
    orbL h c = e.symm (c • e (Pi.single ⟨0, h.n_pos⟩ 1)) := rfl

theorem orbL_injective (h : NatHyp xs e T' Gs) : Function.Injective (orbL h) := by
  intro c c' hc
  rw [orbL_apply, orbL_apply] at hc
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

/-- **The test for a primitive element**: `isPrim c` holds exactly when the powers `ℓ^i`,
`i < f`, of the scalar `ℓ` of `thOf c` are linearly independent. -/
theorem NatHyp.isPrim_iff (h : NatHyp xs e T' Gs) {c : FVec} {ℓ : K'}
    (hℓ : (M[n] (thOf p n (commB (p := p) n xs) c)) = scalM e ℓ) :
    isPrim p n (commB (p := p) n xs) c = true ↔
      LinearIndependent (ZMod p) (fun i : Fin (commB (p := p) n xs).length => ℓ ^ (i : ℕ)) := by
  set f := (commB (p := p) n xs).length
  set A := decMat (decFp p) n f (colsMatR n (orb p n (thOf p n (commB (p := p) n xs) c)
    (unitVec n 0) f))
  have hcol : A.col = orbL h ∘ fun i : Fin f => ℓ ^ (i : ℕ) := by
    funext j i
    simp only [A, Matrix.col_apply, Function.comp_apply]
    rw [decMat_colsMatR_apply, getD_orb _ _ _ j.2, decVec_powVec_scal h hℓ, orbL_apply]
  have hrank : FpLA.rank p n f (colsMatR n (orb p n (thOf p n (commB (p := p) n xs) c)
      (unitVec n 0) f)) = A.rank := FpLA.rank_eq n f _
  unfold isPrim
  rw [beq_iff_eq, hrank, Matrix.rank_eq_finrank_span_cols, hcol,
    ← LinearMap.linearIndependent_iff (orbL h) (LinearMap.ker_eq_bot.2 (orbL_injective h)),
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, eq_comm]
  rfl

/-- A primitive element of `K'` over `F_p`: its powers below the degree are independent. -/
theorem exists_pow_indep : ∃ ℓ : K', LinearIndependent (ZMod p)
    (fun i : Fin (finrank (ZMod p) K') => ℓ ^ (i : ℕ)) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot (ZMod p) K'
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  have hdeg : (minpoly (ZMod p) α).natDegree = finrank (ZMod p) K' := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  refine ⟨α, ?_⟩
  have := linearIndependent_pow (K := ZMod p) α
  rw [hdeg] at this
  exact this

/-- **The search finds a primitive element.** -/
theorem NatHyp.primElt_spec (h : NatHyp xs e T' Gs) {budget : ℕ} (hbud : p ^ n ≤ budget) :
    ∃ ℓ : K', (M[n] (primElt p n budget (commB (p := p) n xs))) = scalM e ℓ ∧
      LinearIndependent (ZMod p) (fun i : Fin (commB (p := p) n xs).length => ℓ ^ (i : ℕ)) := by
  set f := (commB (p := p) n xs).length with hf
  -- a good candidate exists
  have hfn : f ≤ n := by
    rw [hf, h.commB_length, h.n_eq]
    exact Nat.le_mul_of_pos_left _ (by have := h.dim; omega)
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
  -- the first good candidate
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

end Field

/-! ### The minimal polynomial -/

section Poly

open Polynomial

/-- The polynomial of a coefficient list with a leading `1`. -/
theorem toPoly_append_one (L : List ℕ) :
    FieldPres.toPoly ⟨p, L ++ [1]⟩ =
      X ^ L.length + ∑ i ∈ Finset.range L.length, C ((L.getD i 0 : ℕ) : ZMod p) * X ^ i := by
  unfold FieldPres.toPoly
  dsimp only
  have hs : (∑ i : Fin (L ++ [1]).length, C (((L ++ [1])[i] : ℕ) : ZMod p) * X ^ (i : ℕ)) =
      ∑ j ∈ Finset.range (L ++ [1]).length, C (((L ++ [1]).getD j 0 : ℕ) : ZMod p) * X ^ j := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.getD_eq_getElem _ _ i.2, Fin.getElem_fin]
  rw [hs, List.length_append, List.length_singleton, Finset.sum_range_succ, add_comm]
  congr 1
  · simp [List.getD_eq_getElem?_getD]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem cast_neg_mod (v : ℕ) : (((p - v % p) % p : ℕ) : ZMod p) = -(v : ZMod p) := by
  have hle : v % p ≤ p := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
  rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

/-- The polynomial `polyOf` is `X^f - Σ_{i<f} z_i X^i`. -/
theorem toPoly_polyOf (n f : ℕ) (θ : FMat) :
    FieldPres.toPoly ⟨p, polyOf p n f θ⟩ =
      X ^ f + ∑ i : Fin f, C (-(V[f] (polyCoeffs p n f θ)) i) * X ^ (i : ℕ) := by
  rw [polyOf, toPoly_append_one, List.length_map, List.length_range, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_map_range _ _ _ i.2, cast_neg_mod]
  rfl

theorem toPoly_polyOf_monic (n f : ℕ) (θ : FMat) :
    (FieldPres.toPoly ⟨p, polyOf p n f θ⟩).Monic := by
  rw [toPoly_polyOf]
  exact monic_X_pow_add (degree_sum_fin_lt _)

theorem toPoly_polyOf_natDegree (n f : ℕ) (θ : FMat) :
    (FieldPres.toPoly ⟨p, polyOf p n f θ⟩).natDegree = f := by
  rw [toPoly_polyOf, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

variable {n : ℕ} {xs : List FMat} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K']
  {a' : ℕ} {e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')} {T' : Subgroup (GL (Fin a') K')}
  {Gs : Set (Matrix (Fin n) (Fin n) (ZMod p))}

/-- The coefficients of `polyOf` express `ℓ^f` in the powers `ℓ^i`, `i < f`. -/
theorem NatHyp.polyCoeffs_spec (h : NatHyp xs e T' Gs) {θ : FMat} {ℓ : K'}
    (hθ : (M[n] θ) = scalM e ℓ)
    (hind : LinearIndependent (ZMod p) (fun i : Fin (finrank (ZMod p) K') => ℓ ^ (i : ℕ))) :
    ∑ i : Fin (finrank (ZMod p) K'),
      (V[finrank (ZMod p) K'] (polyCoeffs p n (finrank (ZMod p) K') θ)) i • ℓ ^ (i : ℕ) =
      ℓ ^ finrank (ZMod p) K' := by
  set f := finrank (ZMod p) K'
  have hf1 : 1 ≤ f := Module.finrank_pos
  have : Nonempty (Fin f) := ⟨⟨0, hf1⟩⟩
  have hA : ∀ r : Fin f → ZMod p, decMat (decFp p) n f (colsMatR n (orb p n θ (unitVec n 0) f))
      *ᵥ r = orbL h (∑ i, r i • ℓ ^ (i : ℕ)) := by
    intro r
    funext k
    simp only [Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [decMat_colsMatR_apply, getD_orb _ _ _ j.2, decVec_powVec_scal h hθ, orbL_apply,
      mul_comm]
  have hb : (V[n] (powVec p n θ (unitVec n 0) f)) = orbL h (ℓ ^ f) := by
    rw [decVec_powVec_scal h hθ, orbL_apply]
  -- a solution exists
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
  exact orbL_injective h hsol

/-- **The minimal polynomial**: `polyOf` presents a field (`FieldPres.Valid`) with a root `ℓ`. -/
theorem NatHyp.polyOf_spec (h : NatHyp xs e T' Gs) {θ : FMat} {ℓ : K'}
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
  · -- the polynomial is the minimal polynomial of `ℓ`
    have hint : IsIntegral (ZMod p) ℓ := Algebra.IsIntegral.isIntegral ℓ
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

end Poly

end GroupIso.MatrixGroup.W3Coords
