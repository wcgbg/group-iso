import GroupIso.Classical.OddWhole.UnitaryDefs

/-!
# `family:odd-whole-hom`, special unitary factors: change of basis

Helpers for `GroupIso.Classical.odd_whole_hom_unitary` (`family:odd-whole-hom`), in the namespace
`GroupIso.Classical.P6Unit`.

* `allH1_conj`: if `Q : K^{ι₂} → K^{ι₁}` is invertible (with inverse `Q'`) and `Qᴴ H₁ Q = H₂`, then
  `g ↦ Q' g Q` is an isomorphism `SU(σ, H₁) ≅ SU(σ, H₂)`, and `AllH1` for `SU(σ, H₂)` gives `AllH1`
  for `SU(σ, H₁)`: the modules correspond under `X ↦ T₁ X T₂ᵀ` (resp. `v ↦ T v`), with
  `T = Q'^{[r]}` on a natural slot and `T = (Q^{[r]})ᵀ` on a dual slot.
* `factorH1_of_allH1`: `FactorH1` of a unitary factor from `AllH1` of `suI σ H = suG σ H`.
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

section Conj

variable {K : Type} [Field K] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {Q : Matrix ι₁ ι₂ K} {Q' : Matrix ι₂ ι₁ K}

omit [DecidableEq ι₂] in
theorem conj_mul_conj (h2 : Q * Q' = 1) (A B : Matrix ι₁ ι₁ K) :
    Q' * A * Q * (Q' * B * Q) = Q' * (A * B) * Q := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Q', h2, Matrix.one_mul]

variable (Q Q') in
/-- `g ↦ Q' g Q`, for `Q' Q = 1` and `Q Q' = 1`. -/
def conjGL (h1 : Q' * Q = 1) (h2 : Q * Q' = 1) : GL ι₁ K →* GL ι₂ K where
  toFun g := ⟨Q' * (g : Matrix ι₁ ι₁ K) * Q, Q' * ((g⁻¹ : GL ι₁ K) : Matrix ι₁ ι₁ K) * Q,
    by rw [conj_mul_conj h2, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, h1],
    by rw [conj_mul_conj h2, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, h1]⟩
  map_one' := by ext : 1; simp [h1]
  map_mul' g h := by ext : 1; simp [conj_mul_conj h2]

@[simp] theorem conjGL_val (h1 : Q' * Q = 1) (h2 : Q * Q' = 1) (g : GL ι₁ K) :
    ((conjGL Q Q' h1 h2 g : GL ι₂ K) : Matrix ι₂ ι₂ K) = Q' * (g : Matrix ι₁ ι₁ K) * Q := rfl

/-- The index types of an invertible rectangular matrix have the same cardinality. -/
theorem card_eq_of_inv (h1 : Q' * Q = 1) (h2 : Q * Q' = 1) : Fintype.card ι₂ = Fintype.card ι₁ := by
  let e : (ι₂ → K) ≃ₗ[K] (ι₁ → K) := LinearEquiv.ofLinearMap (Matrix.toLin' Q) (Matrix.toLin' Q')
    (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
  have := e.finrank_eq
  simpa [Module.finrank_fintype_fun_eq_card] using this

theorem det_conj_rect (h1 : Q' * Q = 1) (h2 : Q * Q' = 1) (A : Matrix ι₁ ι₁ K) :
    (Q' * A * Q).det = A.det := by
  let e : ι₂ ≃ ι₁ := Fintype.equivOfCardEq (card_eq_of_inv h1 h2)
  rw [← det_reindex_self e]
  have hP : (Q.submatrix id e.symm) * (Q'.submatrix e.symm id) = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, h2]
    exact Matrix.submatrix_id_id _
  have hr : reindex e e (Q' * A * Q) = (Q'.submatrix e.symm id) * A * (Q.submatrix id e.symm) := by
    simp only [reindex_apply]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  rw [hr, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, hP, det_one, one_mul]

variable {σ : K ≃+* K} {H₁ : Matrix ι₁ ι₁ K} {H₂ : Matrix ι₂ ι₂ K}

theorem conjGL_mem (h1 : Q' * Q = 1) (h2 : Q * Q' = 1) (hQ : cT σ Q * H₁ * Q = H₂) {g : GL ι₁ K}
    (hg : g ∈ suI σ H₁) : conjGL Q Q' h1 h2 g ∈ suI σ H₂ := by
  refine ⟨?_, ?_⟩
  · rw [conjGL_val, cT_mul, cT_mul, ← hQ]
    have e : cT σ Q' * cT σ Q = 1 := by rw [← cT_mul, h2, cT_one]
    have : cT σ Q * (cT σ (g : Matrix ι₁ ι₁ K) * cT σ Q') * (cT σ Q * H₁ * Q) *
        (Q' * (g : Matrix ι₁ ι₁ K) * Q) = cT σ Q * (cT σ (g : Matrix ι₁ ι₁ K) *
          (cT σ Q' * cT σ Q) * H₁ * (Q * Q') * (g : Matrix ι₁ ι₁ K)) * Q := by
      simp only [Matrix.mul_assoc]
    rw [this, e, h2, Matrix.mul_one, Matrix.mul_one, hg.1]
  · rw [conjGL_val, det_conj_rect h1 h2, hg.2]

omit [DecidableEq ι₂] in
theorem cT_inv_conj (h2 : Q * Q' = 1)
    (hQ : cT σ Q * H₁ * Q = H₂) : cT σ Q' * H₂ * Q' = H₁ := by
  have e : cT σ Q' * cT σ Q = 1 := by rw [← cT_mul, h2, cT_one]
  rw [← hQ]
  calc cT σ Q' * (cT σ Q * H₁ * Q) * Q' = (cT σ Q' * cT σ Q) * H₁ * (Q * Q') := by
        simp only [Matrix.mul_assoc]
    _ = H₁ := by rw [e, h2, Matrix.one_mul, Matrix.mul_one]

variable (σ) in
/-- The isomorphism `SU(σ, H₁) ≅ SU(σ, H₂)`, `g ↦ Q' g Q`. -/
def conjEquiv (h1 : Q' * Q = 1) (h2 : Q * Q' = 1)
    (hQ : cT σ Q * H₁ * Q = H₂) : suI σ H₁ ≃* suI σ H₂ where
  toFun g := ⟨conjGL Q Q' h1 h2 g, conjGL_mem h1 h2 hQ g.2⟩
  invFun g := ⟨conjGL Q' Q h2 h1 g, conjGL_mem h2 h1 (cT_inv_conj h2 hQ) g.2⟩
  left_inv g := by
    ext : 2
    simp only [conjGL_val]
    simp only [Matrix.mul_assoc]
    rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  right_inv g := by
    ext : 2
    simp only [conjGL_val]
    simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  map_mul' g h := by ext : 2; simp

variable (p : ℕ) [Fact p.Prime] [CharP K p]

variable (Q Q') in
/-- The change-of-basis matrix of a basic slot: `Q'^{[r]}` (natural) or `(Q^{[r]})ᵀ` (dual). -/
noncomputable def slotT (r : ℕ) (d : Bool) : Matrix ι₂ ι₁ K :=
  if d then (Q.map (iterateFrobenius K p r))ᵀ else Q'.map (iterateFrobenius K p r)

variable (Q Q') in
/-- The inverse of `slotT`. -/
noncomputable def slotT' (r : ℕ) (d : Bool) : Matrix ι₁ ι₂ K :=
  if d then (Q'.map (iterateFrobenius K p r))ᵀ else Q.map (iterateFrobenius K p r)

theorem map_frob_mul {α β γ : Type} [Fintype β] (r : ℕ) (A : Matrix α β K) (B : Matrix β γ K) :
    (A * B).map (iterateFrobenius K p r) =
      A.map (iterateFrobenius K p r) * B.map (iterateFrobenius K p r) :=
  Matrix.map_mul (f := iterateFrobenius K p r)

theorem map_frob_one {α : Type} [DecidableEq α] (r : ℕ) :
    (1 : Matrix α α K).map (iterateFrobenius K p r) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

omit [DecidableEq ι₁] [Fintype ι₂] in
theorem slotT_mul (h1 : Q' * Q = 1) (r : ℕ) (d : Bool) :
    slotT Q Q' p r d * slotT' Q Q' p r d = 1 := by
  cases d
  · simp only [slotT, slotT', Bool.false_eq_true, ↓reduceIte]
    rw [← map_frob_mul, h1, map_frob_one]
  · simp only [slotT, slotT', ↓reduceIte]
    rw [← Matrix.transpose_mul, ← map_frob_mul, h1, map_frob_one, Matrix.transpose_one]

omit [Fintype ι₁] [DecidableEq ι₂] in
theorem slotT'_mul (h2 : Q * Q' = 1) (r : ℕ) (d : Bool) :
    slotT' Q Q' p r d * slotT Q Q' p r d = 1 := by
  cases d
  · simp only [slotT, slotT', Bool.false_eq_true, ↓reduceIte]
    rw [← map_frob_mul, h2, map_frob_one]
  · simp only [slotT, slotT', ↓reduceIte]
    rw [← Matrix.transpose_mul, ← map_frob_mul, h2, map_frob_one, Matrix.transpose_one]

theorem tdI_conjGL (h1 : Q' * Q = 1) (h2 : Q * Q' = 1) (r : ℕ) (d : Bool) (g : GL ι₁ K) :
    ((tdI p r d (conjGL Q Q' h1 h2 g) : GL ι₂ K) : Matrix ι₂ ι₂ K) =
      slotT Q Q' p r d * ((tdI p r d g : GL ι₁ K) : Matrix ι₁ ι₁ K) * slotT' Q Q' p r d := by
  cases d
  · simp only [tdI_false_val, conjGL_val, slotT, slotT', Bool.false_eq_true, ↓reduceIte,
      map_frob_mul]
  · simp only [tdI_true_val, slotT, slotT', ↓reduceIte, ← map_inv, conjGL_val, map_frob_mul,
      Matrix.transpose_mul, Matrix.mul_assoc]

/-- `AllH1` is invariant under a change of basis. -/
theorem allH1_conj (h1 : Q' * Q = 1) (h2 : Q * Q' = 1)
    (hQ : cT σ Q * H₁ * Q = H₂) (h : AllH1 p (suI σ H₂)) : AllH1 p (suI σ H₁) := by
  set φ := conjEquiv σ h1 h2 hQ
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => ?_⟩
  · let T₁ := slotT Q Q' p r₁ d₁
    let T₂ := slotT Q Q' p r₂ d₂
    let T₁' := slotT' Q Q' p r₁ d₁
    let T₂' := slotT' Q Q' p r₂ d₂
    have a₁ : T₁' * T₁ = 1 := slotT'_mul p h2 r₁ d₁
    have a₂ : T₂' * T₂ = 1 := slotT'_mul p h2 r₂ d₂
    have b₁ : T₁ * T₁' = 1 := slotT_mul p h1 r₁ d₁
    have b₂ : T₂ * T₂' = 1 := slotT_mul p h1 r₂ d₂
    let e : Matrix ι₁ ι₁ K ≃+ Matrix ι₂ ι₂ K :=
      { toFun := fun Y => T₁ * Y * T₂ᵀ
        invFun := fun Y => T₁' * Y * T₂'ᵀ
        left_inv := fun Y => by
          simp only
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a₁, Matrix.one_mul, Matrix.mul_assoc,
            ← Matrix.transpose_mul, a₂, Matrix.transpose_one, Matrix.mul_one]
        right_inv := fun Y => by
          simp only
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b₁, Matrix.one_mul, Matrix.mul_assoc,
            ← Matrix.transpose_mul, b₂, Matrix.transpose_one, Matrix.mul_one]
        map_add' := fun Y Z => by simp [Matrix.mul_add, Matrix.add_mul] }
    refine h1Zero_of_equiv _ _ φ e (fun g Y => ?_) (h.1 r₁ d₁ r₂ d₂)
    show T₁ * (_ * Y * _ᵀ) * T₂ᵀ = _ * (T₁ * Y * T₂ᵀ) * _ᵀ
    simp only [Subgroup.coe_subtype]
    show _ = ((tdI p r₁ d₁ (conjGL Q Q' h1 h2 g) : GL ι₂ K) : Matrix ι₂ ι₂ K) * (T₁ * Y * T₂ᵀ) *
      ((tdI p r₂ d₂ (conjGL Q Q' h1 h2 g) : GL ι₂ K) : Matrix ι₂ ι₂ K)ᵀ
    rw [tdI_conjGL, tdI_conjGL]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T₁' T₁, a₁, Matrix.one_mul]
    congr 3
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul T₂' T₂, a₂, Matrix.transpose_one,
      Matrix.one_mul]
  · let T := slotT Q Q' p r d
    let T' := slotT' Q Q' p r d
    have a : T' * T = 1 := slotT'_mul p h2 r d
    have b : T * T' = 1 := slotT_mul p h1 r d
    let e : (ι₁ → K) ≃+ (ι₂ → K) :=
      { toFun := fun v => T *ᵥ v
        invFun := fun v => T' *ᵥ v
        left_inv := fun v => by simp only [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]
        right_inv := fun v => by simp only [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]
        map_add' := fun v w => Matrix.mulVec_add _ _ _ }
    refine h1Zero_of_equiv _ _ φ e (fun g v => ?_) (h.2 r d)
    show T *ᵥ (_ *ᵥ v) = _ *ᵥ (T *ᵥ v)
    show _ = ((tdI p r d (conjGL Q Q' h1 h2 g) : GL ι₂ K) : Matrix ι₂ ι₂ K) *ᵥ (T *ᵥ v)
    rw [tdI_conjGL, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, a, Matrix.mul_one]
    rfl

end Conj

/-! ## Back to `Fin n` -/

section FinLink

variable {K : Type} [Field K] {n : ℕ}

theorem suI_eq_suG (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) : suI σ H = suG σ H := by
  ext g
  simp only [mem_suI, suG, Subgroup.mem_inf, uG, formStab, slG, MonoidHom.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Units.ext (by simpa using h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using congrArg Units.val h2⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem tdI_eq_twistDualHom (r : ℕ) (d : Bool) (g : GL (Fin n) K) :
    tdI p r d g = twistDualHom p n r d g := by
  cases d
  · rfl
  · rfl

/-- `FactorH1` of a unitary factor from `AllH1` of its special unitary group. -/
theorem factorH1_of_allH1 (F : ClFactor p) (σ : F.K ≃+* F.K) (H : Matrix (Fin F.n) (Fin F.n) F.K)
    (hU : F.form = .unitary σ H) (h : AllH1 p (suI σ H)) : FactorH1 F := by
  have hS := suI_eq_suG σ H
  unfold FactorH1
  rw [hU]
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => ?_⟩
  · refine h1Zero_of_equiv _ _ (MulEquiv.subgroupCongr hS.symm) (AddEquiv.refl _)
      (fun g X => ?_) (h.1 r₁ d₁ r₂ d₂)
    simp only [Cited.clPairRep, Cited.matPairRep_apply, Cited.clBasicHom, MonoidHom.comp_apply,
      Subgroup.coe_subtype, AddEquiv.refl_apply, pairRepI, mpRep_apply, tdI_eq_twistDualHom]
    rfl
  · refine h1Zero_of_equiv _ _ (MulEquiv.subgroupCongr hS.symm) (AddEquiv.refl _)
      (fun g v => ?_) (h.2 r d)
    simp only [matRep_apply, Cited.clBasicHom, MonoidHom.comp_apply, Subgroup.coe_subtype,
      AddEquiv.refl_apply, vecRepI_apply, tdI_eq_twistDualHom]
    rfl

end FinLink

end GroupIso.Classical.P6Unit
