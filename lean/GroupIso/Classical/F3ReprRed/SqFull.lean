import GroupIso.Classical.Models
import GroupIso.Classical.CharTwo.QuadCoords
import GroupIso.Deg2.W10Shifts.ShBasic

/-!
# `family:representation-reduction` (iii): the full classical groups on the square models

Clause (iii) of `family:representation-reduction` and Definition
`family:binary-target-models` ask that the characteristic-two target
presentations include formulas for the actions of the containing full classical groups. The
proof (`family:representation-reduction`) uses preservation of `A` and `Kω`, including preservation of the
pairing line by the polar symplectic group of an orthogonal square.

This file proves the preservation statements for the manuscript's models `T`, `T/A` and `T/Kω`
(`family:binary-target-models`), and for the additional Lean model `I_0` (`family:sp-injectives`). The full classical group of the factor acts on `T ⊕ T` by the formula
`X ↦ M(h) X M(h)ᵀ`, where `M(h)` is the natural, dual or Frobenius-twisted image of `h`.
This action preserves the numerator and the denominator. On an orthogonal factor it extends
to the polar symplectic group `Sp(b_Q) ⊇ O(Q)` (`ClForm.fullPolar`).

* `F3ReprRed.conjPair`, `sqNum_conj`, `sqDen_conj_TA`, `sqDen_conj`: linear algebra of the square
  models: `X ↦ M X Mᵀ` preserves `A`, and, when `Mᵀ J M = J`, also `Kω` (`ω = J⁻¹`), `ker ℓ` and
  `{(a, ℓ(a) ω)}`.
* `F3ReprRed.cent_twist`: a matrix commuting with the twisted derived group is scalar.
* `F3ReprRed.twisted_form_full`: a form invariant under the natural, dual or twisted action of the
  derived group of a stable symplectic or orthogonal factor is invariant under the same action of
  the full (polar) symplectic group (uniqueness of the invariant form up to scalars,
  `W5MG.form_unique`).
* `ClForm.fullPolar`, `ClForm.full_le_fullPolar`, `ClForm.derived_le_fullPolar`.
* `F3ReprRed.sqFullAct`, `F3ReprRed.sqFullAct_nat`: the action of `GL(n_i, K_i)` on `T ⊕ T`; on
  `D` it is the action of the model.
* `F3ReprRed.sqSummand_full_preserves`: the containing full (polar) classical group preserves the
  numerator and the denominator of every square summand.
-/

namespace GroupIso.Classical

open Matrix

/-- The containing full classical group, with the polar symplectic group `Sp(b_Q)` for an
orthogonal factor (`family:representation-reduction`, `family:projected-equation-construction`): `GL`, `Sp(J)`, `U(σ, H)`, `Sp(b_Q)`. -/
def ClForm.fullPolar {K : Type} [Field K] {n : ℕ} : ClForm K n → Subgroup (GL (Fin n) K)
  | .linear => ⊤
  | .symplectic J => spG J
  | .unitary σ H => uG σ H
  | .orthogonal Q => spG (polarMat Q)

theorem ClForm.full_le_fullPolar {K : Type} [Field K] {n : ℕ} (F : ClForm K n) :
    F.full ≤ F.fullPolar := by
  cases F with
  | linear => exact le_rfl
  | symplectic J => exact le_rfl
  | unitary σ H => exact le_rfl
  | orthogonal Q =>
    intro g hg
    show ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * polarMat Q * g = polarMat Q
    rw [W5MG.map_id_mat]
    exact oG_gram Q hg

theorem ClForm.derived_le_fullPolar {K : Type} [Field K] {n : ℕ} (F : ClForm K n) :
    F.derived ≤ F.fullPolar :=
  F.derived_le_full.trans F.full_le_fullPolar

end GroupIso.Classical

namespace GroupIso.F3ReprRed

open GroupIso.Classical Matrix

/-! ### Linear algebra of the square models -/

section LinAlg

variable {K : Type} [Field K] {n : ℕ}

/-- `X ↦ M X Mᵀ` on both copies of `T ⊕ T`. -/
def conjPair (M : Matrix (Fin n) (Fin n) K) :
    (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K]
      (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) where
  toFun X := (M * X.1 * Mᵀ, M * X.2 * Mᵀ)
  map_add' X Y := by ext <;> simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by ext <;> simp

theorem sqX_conj (M X : Matrix (Fin n) (Fin n) K) : M * sqX X * Mᵀ = sqX (M * X * Mᵀ) := by
  change M * (X + Xᵀ) * Mᵀ = M * X * Mᵀ + (M * X * Mᵀ)ᵀ
  simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem altSub_conj (M : Matrix (Fin n) (Fin n) K) {a : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    M * a * Mᵀ ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  obtain ⟨Z, rfl⟩ := ha
  exact ⟨M * Z * Mᵀ, (sqX_conj M Z).symm⟩


/-- `M J⁻¹ Mᵀ = J⁻¹` when `Mᵀ J M = J` with `M`, `J` invertible: `ω = J⁻¹` is invariant. -/
theorem omega_conj {M J : Matrix (Fin n) (Fin n) K} (hM : IsUnit M.det) (hJ : IsUnit J.det)
    (hMJ : Mᵀ * J * M = J) : M * omegaMat J * Mᵀ = omegaMat J := by
  have h : M * J⁻¹ * Mᵀ * J = 1 := by
    calc M * J⁻¹ * Mᵀ * J = M * J⁻¹ * (Mᵀ * J * M) * M⁻¹ := by
          rw [Matrix.mul_assoc (M * J⁻¹) (Mᵀ * J * M), Matrix.mul_assoc (Mᵀ * J) M,
            Matrix.mul_nonsing_inv _ hM, Matrix.mul_one, Matrix.mul_assoc]
      _ = M * (J⁻¹ * J) * M⁻¹ := by rw [hMJ, Matrix.mul_assoc M]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hJ, Matrix.mul_one, Matrix.mul_nonsing_inv _ hM]
  exact (Matrix.inv_eq_left_inv h).symm

/-- `ℓ` is invariant on `A` under `X ↦ M X Mᵀ` when `Mᵀ J M = J` (`ℓ(Z + Zᵀ) = tr(Z J)`). -/
theorem ell_conj {M J : Matrix (Fin n) (Fin n) K} (hJs : Jᵀ = J) (hJd : ∀ i, J i i = 0)
    (hMJ : Mᵀ * J * M = J) {a : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    ellMat J (M * a * Mᵀ) = ellMat J a := by
  obtain ⟨Z, rfl⟩ := ha
  rw [sqX_conj, ellMat_sqX _ hJs hJd, ellMat_sqX _ hJs hJd, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, hMJ]

/-- The numerators of the square models are preserved by every `X ↦ M X Mᵀ`. -/
theorem sqNum_conj (M : Matrix (Fin n) (Fin n) K) (k : SqKind) (m : ℕ)
    {X : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K} (hX : X ∈ sqNum k m) :
    conjPair M X ∈ sqNum k m := by
  unfold sqNum at hX ⊢
  split_ifs at hX ⊢
  · trivial
  · obtain ⟨-, h2⟩ := Submodule.mem_prod.1 hX
    refine Submodule.mem_prod.2 ⟨trivial, ?_⟩
    rw [Submodule.mem_bot] at h2 ⊢
    change M * X.2 * Mᵀ = 0
    rw [h2]; simp

/-- The denominators of `T` and `T/A` are preserved by every `X ↦ M X Mᵀ`. -/
theorem sqDen_conj_TA (M J : Matrix (Fin n) (Fin n) K) (k : SqKind) (hk : k = .T ∨ k = .TmodA)
    (m : ℕ) {X : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K} (hX : X ∈ sqDen k m J) :
    conjPair M X ∈ sqDen k m J := by
  rcases hk with rfl | rfl
  · simp only [sqDen, Submodule.mem_bot] at hX ⊢
    rw [hX]; exact map_zero _
  · simp only [sqDen, Submodule.mem_prod, Submodule.mem_bot] at hX ⊢
    refine ⟨altSub_conj M hX.1, ?_⟩
    change M * X.2 * Mᵀ = 0
    rw [hX.2]; simp

/-- The denominators of all square models are preserved by `X ↦ M X Mᵀ` when `Mᵀ J M = J`.
The manuscript uses `A` and `Kω` (`ω = J⁻¹`) at `family:representation-reduction`. This result also covers
the odd and even denominators of `I_0`. -/
theorem sqDen_conj {M J : Matrix (Fin n) (Fin n) K} (hM : IsUnit M.det) (hJ : IsUnit J.det)
    (hJs : Jᵀ = J) (hJd : ∀ i, J i i = 0) (hMJ : Mᵀ * J * M = J) (k : SqKind) (m : ℕ)
    {X : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K} (hX : X ∈ sqDen k m J) :
    conjPair M X ∈ sqDen k m J := by
  cases k with
  | T => exact sqDen_conj_TA M J _ (Or.inl rfl) m hX
  | TmodA => exact sqDen_conj_TA M J _ (Or.inr rfl) m hX
  | TmodOmega =>
    simp only [sqDen, Submodule.mem_prod, Submodule.mem_bot] at hX ⊢
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hX.1
    have h2 := hX.2
    refine ⟨Submodule.mem_span_singleton.2 ⟨c, ?_⟩, ?_⟩
    · change c • omegaMat J = M * X.1 * Mᵀ
      rw [← hc, Matrix.mul_smul, Matrix.smul_mul, omega_conj hM hJ hMJ]
    · change M * X.2 * Mᵀ = 0
      rw [h2]; simp
  | I0 =>
    simp only [sqDen] at hX ⊢
    split_ifs at hX ⊢
    · obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hX
      refine Submodule.mem_map.2 ⟨M * a * Mᵀ, altSub_conj M ha, Prod.ext rfl ?_⟩
      change ellMat J (M * a * Mᵀ) • omegaMat J = M * (ellMat J a • omegaMat J) * Mᵀ
      rw [ell_conj hJs hJd hMJ ha, Matrix.mul_smul, Matrix.smul_mul, omega_conj hM hJ hMJ]
    · simp only [Submodule.mem_prod, Submodule.mem_bot, ellKer, Submodule.mem_inf,
        LinearMap.mem_ker] at hX ⊢
      refine ⟨⟨altSub_conj M hX.1.1, ?_⟩, ?_⟩
      · change ellMat J (M * X.1 * Mᵀ) = 0
        rw [ell_conj hJs hJd hMJ hX.1.1, hX.1.2]
      · change M * X.2 * Mᵀ = 0
        rw [hX.2]; simp

/-- If `Uᵀ B U = B` with `U`, `B` invertible, then `U⁻¹ B⁻¹ U⁻ᵀ = B⁻¹`. -/
theorem inv_form_conj {U : GL (Fin n) K} {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B.det)
    (hU : (U : Matrix (Fin n) (Fin n) K)ᵀ * B * U = B) :
    ((U⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * B⁻¹ *
      ((U⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = B⁻¹ := by
  set V := ((U⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hUV : (U : Matrix (Fin n) (Fin n) K) * V = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hVU : V * (U : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h : V * B⁻¹ * Vᵀ * B = 1 := by
    calc V * B⁻¹ * Vᵀ * B = V * B⁻¹ * Vᵀ * ((U : Matrix (Fin n) (Fin n) K)ᵀ * B * U) := by
          rw [hU]
      _ = V * B⁻¹ * ((U : Matrix (Fin n) (Fin n) K) * V)ᵀ * B * U := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = V * (B⁻¹ * B) * U := by rw [hUV, Matrix.transpose_one, Matrix.mul_one,
            Matrix.mul_assoc V]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hB, Matrix.mul_one, hVU]
  exact (Matrix.inv_eq_left_inv h).symm

end LinAlg

/-! ### Uniqueness of the invariant form of a twisted module -/

section Forms

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fintype K] in
theorem twistHom_coe (r : ℕ) (g : GL (Fin n) K) :
    ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r) := rfl

omit [Fintype K] in
theorem dualHom_coe (g : GL (Fin n) K) :
    ((dualHom n g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl

/-- **A matrix commuting with the twisted derived group is scalar.** For a valid stable
classical form and `C` with `g^{[r]} C = C g^{[r]}` for all `g` in the derived group, `C` is a
scalar matrix (untwist by the inverse Frobenius and use `W10Shifts.comm_scalar`). -/
theorem cent_twist (G : ClForm K n) (hV : G.Valid) (hS : G.Stable) (r : ℕ)
    (C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ g ∈ G.derived, (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r) * C =
      C * (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r)) :
    ∃ c : K, C = c • (1 : Matrix (Fin n) (Fin n) K) := by
  let φ := iterateFrobeniusEquiv K p r
  let ψ : K →+* K := (φ.symm : K ≃+* K)
  have hψφ : ∀ x, ψ (iterateFrobenius K p r x) = x := fun x => by
    change φ.symm (iterateFrobenius K p r x) = x
    rw [← coe_iterateFrobeniusEquiv, RingEquiv.symm_apply_apply]
  have hφψ : ∀ x, iterateFrobenius K p r (ψ x) = x := fun x => by
    change iterateFrobenius K p r (φ.symm x) = x
    rw [← coe_iterateFrobeniusEquiv, RingEquiv.apply_symm_apply]
  set C' := C.map ψ
  have hcomm : ∀ g ∈ G.derived, (g : Matrix (Fin n) (Fin n) K) * C' =
      C' * (g : Matrix (Fin n) (Fin n) K) := by
    intro g hg
    have h := congrArg (fun X => X.map ψ) (hC g hg)
    simp only [Matrix.map_mul, Matrix.map_map] at h
    have e : ∀ X : Matrix (Fin n) (Fin n) K, X.map (ψ ∘ iterateFrobenius K p r) = X := fun X => by
      ext i j; exact hψφ _
    rwa [e] at h
  obtain ⟨κ, hκ⟩ := GroupIso.W10Shifts.comm_scalar G hV hS (Matrix.mulVecLin C').toAddMonoidHom
    (fun g v => by
      change C' *ᵥ ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v =
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ (C' *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm _ g.2])
  have hC' : C' = κ • (1 : Matrix (Fin n) (Fin n) K) := by
    refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => ?_
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    exact hκ v
  refine ⟨iterateFrobenius K p r κ, ?_⟩
  ext i j
  have h1 : ψ (C i j) = κ * (1 : Matrix (Fin n) (Fin n) K) i j := by
    have := congrFun (congrFun hC' i) j
    simpa [C', Matrix.map_apply] using this
  rw [← hφψ (C i j), h1, map_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> simp

/-- The natural, dual or twisted image `N(g)` of `g`. -/
noncomputable abbrev tdM (r : ℕ) (dual : Bool) (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ((twistDualHom p n r dual g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

omit [Fintype K] in
/-- The twisted (and dualised) form `B₁` of `B₀`: `N(g)ᵀ B₁ N(g) = B₁` whenever `gᵀ B₀ g = B₀`. -/
theorem tdM_form (r : ℕ) (dual : Bool) {B₀ : Matrix (Fin n) (Fin n) K} (hB₀ : IsUnit B₀.det)
    {g : GL (Fin n) K} (hg : (g : Matrix (Fin n) (Fin n) K)ᵀ * B₀ * g = B₀) :
    (tdM (p := p) r dual g)ᵀ *
        (if dual then (B₀.map (iterateFrobenius K p r))⁻¹ else B₀.map (iterateFrobenius K p r)) *
      tdM (p := p) r dual g =
      (if dual then (B₀.map (iterateFrobenius K p r))⁻¹ else B₀.map (iterateFrobenius K p r)) := by
  have htw : ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *
      B₀.map (iterateFrobenius K p r) * (twistHom p n r g : GL (Fin n) K) =
      B₀.map (iterateFrobenius K p r) := by
    rw [twistHom_coe, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hg]
  cases dual with
  | false =>
    simp only [tdM, twistDualHom, Bool.false_eq_true, ite_false]
    exact htw
  | true =>
    simp only [tdM, twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply, dualHom_coe,
      Matrix.transpose_transpose]
    have hB₁ : IsUnit (B₀.map (iterateFrobenius K p r)).det := by
      have h := RingHom.map_det (iterateFrobenius K p r) B₀
      rw [RingHom.mapMatrix_apply] at h
      rw [← h]; exact hB₀.map _
    exact inv_form_conj hB₁ htw

/-- **Invariant forms of a twisted module are invariant under the full (polar) symplectic group**
(`family:representation-reduction`). Let `G` be a valid stable classical form whose derived group preserves
the nondegenerate bilinear form `B₀` (`G.derived ≤ Sp(B₀)`). If `J` is invariant under the
natural, dual or twisted action `N` of the derived group, then `J` is invariant under `N(h)` for
every `h ∈ Sp(B₀)`: `J` is a multiple of the twisted form of `B₀` (`W5MG.form_unique`, the
centraliser of `N(G.derived)` being scalar by `cent_twist`). -/
theorem twisted_form_full (G : ClForm K n) (hV : G.Valid) (hS : G.Stable) (r : ℕ) (dual : Bool)
    {B₀ : Matrix (Fin n) (Fin n) K} (hB₀ : IsUnit B₀.det) (hder : G.derived ≤ spG B₀)
    (J : Matrix (Fin n) (Fin n) K)
    (hJ : ∀ g ∈ G.derived, (tdM (p := p) r dual g)ᵀ * J * tdM (p := p) r dual g = J)
    {h : GL (Fin n) K} (hh : h ∈ spG B₀) :
    (tdM (p := p) r dual h)ᵀ * J * tdM (p := p) r dual h = J := by
  have hgram : ∀ {g : GL (Fin n) K}, g ∈ spG B₀ →
      (g : Matrix (Fin n) (Fin n) K)ᵀ * B₀ * g = B₀ := fun {g} hg => by
    have := (W5MG.mem_formStab).1 hg
    rwa [W5MG.map_id_mat] at this
  set B₁ := if dual then (B₀.map (iterateFrobenius K p r))⁻¹ else B₀.map (iterateFrobenius K p r)
  have hB₁ : IsUnit B₁.det := by
    have hm : IsUnit (B₀.map (iterateFrobenius K p r)).det := by
      have h := RingHom.map_det (iterateFrobenius K p r) B₀
      rw [RingHom.mapMatrix_apply] at h
      rw [← h]; exact hB₀.map _
    cases dual
    · exact hm
    · simp only [B₁, ite_true]
      exact Matrix.isUnit_nonsing_inv_det _ hm
  let T : Subgroup (GL (Fin n) K) := G.derived.map (twistDualHom p n r dual)
  have hT1 : T ≤ W5MG.formStab (RingHom.id K) B₁ := by
    rintro _ ⟨g, hg, rfl⟩
    rw [W5MG.mem_formStab, W5MG.map_id_mat]
    exact tdM_form r dual hB₀ (hgram (hder hg))
  have hT2 : T ≤ W5MG.formStab (RingHom.id K) J := by
    rintro _ ⟨g, hg, rfl⟩
    rw [W5MG.mem_formStab, W5MG.map_id_mat]
    exact hJ g hg
  have hcent : ∀ C : Matrix (Fin n) (Fin n) K,
      (∀ g ∈ T, (g : Matrix (Fin n) (Fin n) K) * C = C * g) →
        ∃ c : K, C = c • (1 : Matrix (Fin n) (Fin n) K) := by
    intro C hC
    cases dual with
    | false =>
      refine cent_twist G hV hS r C fun g hg => ?_
      have := hC _ ⟨g, hg, rfl⟩
      simpa [twistDualHom, twistHom_coe] using this
    | true =>
      obtain ⟨c, hc⟩ := cent_twist G hV hS r Cᵀ fun g hg => by
        have := hC _ ⟨g⁻¹, G.derived.inv_mem hg, rfl⟩
        simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply,
          dualHom_coe] at this
        rw [← map_inv, inv_inv, twistHom_coe] at this
        have h' := congrArg Matrix.transpose this
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h'
        exact h'.symm
      refine ⟨c, ?_⟩
      rw [← Matrix.transpose_transpose C, hc]
      simp
  obtain ⟨c, hc⟩ := W5MG.form_unique (RingHom.id K) hB₁ hT1 hT2 hcent
  rw [hc, Matrix.mul_smul, Matrix.smul_mul, tdM_form r dual hB₀ (hgram hh)]

end Forms

/-! ### The full classical group on a square summand -/

section Summand

variable {p t : ℕ} [Fact p.Prime] {F : Fin t → ClFactor p}

/-- **The action of `GL(n_i, K_i)` on a square summand** by the formula of the `D`-action:
`X ↦ M(h) X M(h)ᵀ` on both copies of `T ⊕ T`, with `M(h)` the natural, dual or Frobenius-twisted
image of `h` (`family:binary-target-models`: "the actions of the containing full classical groups under the
corresponding natural, dual, and twisted tensor actions"). -/
noncomputable def sqFullAct (S : SqSummand F) (h : GL (Fin (F S.i).n) (F S.i).K) :
    S.Amb →ₗ[(F S.i).K] S.Amb :=
  conjPair ((twistDualHom p (F S.i).n S.r S.dual h : GL _ _) : Matrix _ _ (F S.i).K)

/-- On `D` the action is the action of the model: `M(g) = twistDualHom (nat g)`. -/
theorem sqFullAct_nat (S : SqSummand F) (g : ClProd F) (X : S.Amb) :
    sqFullAct S (ClProd.nat F S.i g) X =
      (((S.M g : GL _ _) : Matrix _ _ _) * X.1 * ((S.M g : GL _ _) : Matrix _ _ _)ᵀ,
        ((S.M g : GL _ _) : Matrix _ _ _) * X.2 * ((S.M g : GL _ _) : Matrix _ _ _)ᵀ) := rfl

/-- `sqFullAct` is an action of `GL(n_i, K_i)`. -/
theorem sqFullAct_mul (S : SqSummand F) (h h' : GL (Fin (F S.i).n) (F S.i).K) (X : S.Amb) :
    sqFullAct S (h * h') X = sqFullAct S h (sqFullAct S h' X) := by
  simp only [sqFullAct, conjPair, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

/-- The form condition for the full group, from the classification of the allowed square kinds:
`T/Kω` and `I_0` occur only for symplectic and orthogonal factors. -/
theorem sq_form_fullPolar {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ} (G : ClForm K n)
    (hV : G.Valid) (hS : G.Stable) (k : SqKind) (hall : SqKind.Allowed G k)
    (hk : k = .TmodOmega ∨ k = .I0) (r : ℕ) (dual : Bool) (J : Matrix (Fin n) (Fin n) K)
    (hJ : ∀ g ∈ G.derived, (tdM (p := p) r dual g)ᵀ * J * tdM (p := p) r dual g = J)
    {h : GL (Fin n) K} (hh : h ∈ G.fullPolar) :
    (tdM (p := p) r dual h)ᵀ * J * tdM (p := p) r dual h = J := by
  cases G with
  | linear => rcases hk with rfl | rfl <;> rcases hall with h | h <;> cases h
  | unitary σ H => rcases hk with rfl | rfl <;> rcases hall with h | h <;> cases h
  | symplectic J₀ =>
    exact twisted_form_full _ hV hS r dual hV.2.2 le_rfl J hJ hh
  | orthogonal Q =>
    refine twisted_form_full _ hV hS r dual (isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV))
      ((ClForm.orthogonal Q).derived_le_fullPolar) J hJ hh

/-- **The containing full classical groups preserve the square models** (`family:representation-reduction`,
for the square summands of `family:binary-target-models`). For
a product of valid stable classical factors and a square summand `S` (a model `T`, `T/A`, `T/Kω`
or `I_0` of the tensor square of a natural, dual or twisted module of the factor `i`), every
element `h` of the containing full classical group of the factor (`GL`, `Sp`, `U`, and for an
orthogonal factor even the polar symplectic group `Sp(b_Q) ⊇ O(Q)`, `ClForm.fullPolar`) acting
by the same formula `X ↦ M(h) X M(h)ᵀ` maps the numerator and the denominator into themselves.
On `D` this action is the action of the model (`sqFullAct_nat`). -/
theorem sqSummand_full_preserves (hF : ClProd.Stable F) (S : SqSummand F)
    {h : GL (Fin (F S.i).n) (F S.i).K} (hh : h ∈ (F S.i).form.fullPolar) :
    (∀ X ∈ S.num, sqFullAct S h X ∈ S.num) ∧ (∀ X ∈ S.den, sqFullAct S h X ∈ S.den) := by
  refine ⟨fun X hX => sqNum_conj _ S.k _ hX, fun X hX => ?_⟩
  by_cases hk : S.k = .TmodOmega ∨ S.k = .I0
  · obtain ⟨hJs, hJd, hJu, hinv⟩ := S.formOK hk
    have hMJ := sq_form_fullPolar (F S.i).form (hF S.i).1 (hF S.i).2 S.k S.allowed hk S.r S.dual
      S.J (fun g hg => by
        have := hinv (Pi.mulSingle S.i ⟨g, hg⟩)
        simpa [ClProd.nat] using this) hh
    exact sqDen_conj (Matrix.isUnits_det_units _) hJu hJs hJd hMJ S.k _ hX
  · have hk' : S.k = .T ∨ S.k = .TmodA := by
      cases h : S.k <;> simp_all
    exact sqDen_conj_TA _ S.J S.k hk' _ hX

/-- The same for the containing full classical group `ClForm.full` (`GL`, `Sp`, `U`, `O`). -/
theorem sqSummand_full_preserves' (hF : ClProd.Stable F) (S : SqSummand F)
    {h : GL (Fin (F S.i).n) (F S.i).K} (hh : h ∈ (F S.i).form.full) :
    (∀ X ∈ S.num, sqFullAct S h X ∈ S.num) ∧ (∀ X ∈ S.den, sqFullAct S h X ∈ S.den) :=
  sqSummand_full_preserves hF S ((F S.i).form.full_le_fullPolar hh)

end Summand

end GroupIso.F3ReprRed
