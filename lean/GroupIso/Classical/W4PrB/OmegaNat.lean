import GroupIso.Classical.CharTwo.OrthH1

/-!
# `tensor:omega-cubic-cohomology`, natural coefficients (wave 4, key `PrB`)

Helpers for `GroupIso.Classical.omega_natural_h1` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W4PrB`.

* `omegaStab_index_odd'`: the stabilizer in `Ω(Q)` of a maximal totally singular subspace has odd
  index when `n ≥ 8`. This is the proof of `GroupIso.Classical.omegaStab_index_odd`, which assumes
  the stable range but only uses `n ≥ 8` (`tensor:omega-cubic-cohomology`, "This also verifies odd index";
  as there, with the cited axiom `Cited.taylor92_witt_extension` only).
* `omega_twist_h1`: `H^1(Ω(Q), V^{[a]}) = 0` for `n ≥ 18` (maximal totally singular subspaces of
  dimension at least `8`), from `omegaStab_h1_of_dim` (the radical calculation on the parabolic)
  and odd-index restriction.
* `omega_dual_equiv`: the dual twist is isomorphic to the twist through the polar Gram matrix
  ("Use the polar form to identify dual occurrences", `tensor:omega-cubic-cohomology`).
-/

namespace GroupIso.W4PrB

open Matrix GroupIso.Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

/-- The stabilizer of a maximal totally singular subspace in `Ω(Q)` has odd index (`n ≥ 8`); the
proof of `omegaStab_index_odd` without the stable range. -/
theorem omegaStab_index_odd' (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 8 ≤ n) (U : Submodule K (Fin n → K)) (hU : IsMaxTotSing Q U) :
    Odd (omegaStab Q U).index := by
  classical
  obtain ⟨P⟩ : Nonempty (Sylow 2 (omegaG Q)) := inferInstance
  set SG := (P : Subgroup (omegaG Q)).map (omegaG Q).subtype with hSG
  have hSGp : IsPGroup 2 SG := P.isPGroup.map _
  have hSGΩ : SG ≤ omegaG Q := by rintro _ ⟨x, -, rfl⟩; exact x.2
  obtain ⟨U', hU'ts, hU'max, hU'inv⟩ := P6bC2OrthH1.exists_fixed_maxTotSing Q hV hn SG hSGΩ hSGp
  have hle : (P : Subgroup (omegaG Q)) ≤ omegaStab Q U' := by
    intro x hx v
    have hxS : (x : GL (Fin n) K) ∈ SG := ⟨x, hx, rfl⟩
    refine ⟨fun hv => hU'inv _ hxS v hv, fun hv => ?_⟩
    have := hU'inv _ (SG.inv_mem hxS) _ hv
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
  have hodd' : ¬2 ∣ (omegaStab Q U').index := fun h =>
    P.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hle))
  obtain ⟨h, hhO, hhU⟩ := P6bC2OrthH1.witt_conj Q hV U U' hU.1 hU.2 hU'ts hU'max
  let φ : omegaG Q →* omegaG Q :=
    { toFun := fun x => ⟨h * x * h⁻¹, P6Orth.conj_mem_omegaG Q hhO x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hsurj : Function.Surjective φ := fun y =>
    ⟨⟨h⁻¹ * y * h, by simpa using P6Orth.conj_mem_omegaG Q ((oG Q).inv_mem hhO) y.2⟩,
      Subtype.ext (by simp [φ, mul_assoc])⟩
  have hcomap : omegaStab Q U = (omegaStab Q U').comap φ := by
    ext x
    change (∀ v, v ∈ U ↔ ((x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U) ↔
      ∀ w, w ∈ U' ↔ ((h * x * h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ U'
    have hw : ∀ w : Fin n → K, w = (h : Matrix (Fin n) (Fin n) K) *ᵥ
        (((h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w) := fun w =>
      (P6bC2OrthH1.gl_mulVec_inv h w).symm
    have hconj : ∀ v, ((h * x * h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) =
        (h : Matrix (Fin n) (Fin n) K) *ᵥ (((x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) :=
      fun v => by
        simp only [Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [← Units.val_mul h⁻¹ h, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    constructor
    · intro hx w
      rw [hw w, hconj, ← hhU, ← hhU]
      exact hx _
    · intro hx v
      rw [hhU, hx, hconj, ← hhU]
  rw [hcomap, Subgroup.index_comap_of_surjective _ hsurj]
  exact Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hodd')

/-- The index of the parabolic is a unit in `K`. -/
theorem omegaStab_index_ne_zero (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hn : 8 ≤ n) (U : Submodule K (Fin n → K))
    (hU : IsMaxTotSing Q U) : ((omegaStab Q U).index : K) ≠ 0 := by
  obtain ⟨k, hk⟩ := omegaStab_index_odd' Q hV hn U hU
  rw [hk]
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  exact one_ne_zero

/-- `GLH1Two K` from `family:finite-gl` (i). -/
theorem glH1Two : GLH1Two K := fun m hm G hG c hc => (family_finite_gl (p := 2) m hm G hG).1 c hc

/-- **`H^1(Ω(Q), V^{[a]}) = 0`** for `n ≥ 18` (`tensor:omega-cubic-cohomology`): restriction to the
odd-index parabolic, where `omegaStab_h1_of_dim` gives the vanishing. -/
theorem omega_twist_h1 (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 18 ≤ n) (a : ℕ) : H1Zero ((matRep (twistHom 2 n a)).comp (omegaG Q).subtype) := by
  obtain ⟨U, hU⟩ := exists_maxTotSing Q
  have hdim := maxTotSing_finrank Q hV U hU
  have hm : 8 ≤ Module.finrank K U := by omega
  have hpar := (omegaStab_h1_of_dim Q hV U hU.1 hm hdim glH1Two).1 a
  exact h1Zero_of_subgroup_index _ _ (omegaStab_index_ne_zero Q hV (by omega) U hU) hpar

omit [Fintype K] in
/-- The dual twist of `Ω(Q)` is isomorphic to the twist: `v ↦ J^{[a]} v` for the polar Gram
matrix `J` intertwines `g^{[a]}` and `(g^{[a]})^{-t}` on `O(Q)`. -/
theorem omega_dual_h1 (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (a : ℕ) (h : H1Zero ((matRep (twistHom 2 n a)).comp (omegaG Q).subtype)) :
    H1Zero ((matRep (twistDualHom 2 n a true)).comp (omegaG Q).subtype) := by
  set φ : K →+* K := iterateFrobenius K 2 a
  set J := (polarMat Q).map φ with hJ
  have hdet : J.det ≠ 0 := by
    have e := RingHom.map_det φ (polarMat Q)
    rw [RingHom.mapMatrix_apply] at e
    rw [hJ, ← e]
    exact (map_ne_zero φ).2 (polarMat_det_ne_zero Q hV)
  let _ : Invertible J := Matrix.invertibleOfIsUnitDet J (isUnit_iff_ne_zero.2 hdet)
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := Matrix.toLinearEquiv' J inferInstance
  refine h1Zero_of_equivariantEquiv _ _ e (fun g v => ?_) h
  have hg : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * polarMat Q *
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = polarMat Q :=
    oG_gram Q (ClForm.derived_le_full (.orthogonal Q) g.2)
  set G := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set Gi := (((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGGi : G * Gi = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hg' : (G.map φ)ᵀ * J * G.map φ = J := by
    have := congrArg (fun M => M.map φ) hg
    simp only [Matrix.map_mul, Matrix.transpose_map] at this
    exact this
  have e1 : (Gi.map φ)ᵀ * (G.map φ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hGGi, Matrix.map_one _ φ.map_zero φ.map_one,
      Matrix.transpose_one]
  have key : J * G.map φ = (Gi.map φ)ᵀ * J := by
    calc J * G.map φ = (Gi.map φ)ᵀ * (G.map φ)ᵀ * J * G.map φ := by rw [e1, Matrix.one_mul]
      _ = (Gi.map φ)ᵀ * ((G.map φ)ᵀ * J * G.map φ) := by simp only [Matrix.mul_assoc]
      _ = (Gi.map φ)ᵀ * J := by rw [hg']
  have htw : ((twistHom 2 n a (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      G.map φ := rfl
  have hdu : ((twistDualHom 2 n a true (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (Gi.map φ)ᵀ := by
    simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply]
    change ((((twistHom 2 n a (g : GL (Fin n) K))⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K))ᵀ = _
    rw [← map_inv]
    rfl
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, matRep_apply, htw, hdu]
  change J *ᵥ (G.map φ *ᵥ v) = (Gi.map φ)ᵀ *ᵥ (J *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key]

end GroupIso.W4PrB
