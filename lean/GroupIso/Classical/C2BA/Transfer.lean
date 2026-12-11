import GroupIso.Classical.C2BA.TwistAdj

/-!
# From `U_n` to `SU_n` on the square modules

Helpers for `GroupIso.Classical.su_h1_of_u_h1` (`family:binary-acyclic`, with `family:unitary-h1-transfer`), namespace
`GroupIso.Classical.P6bC2BA`:

* `h1Zero_quotient_iff`: `H^1(G, W/P) = 0` in the subquotient form of `H1QuotZero` and for the
  quotient representation (`Representation.quotient`) agree;
* `h1Zero_matPairRep_of_tprod`: the converse of `h1Zero_tprod_of_matPairRep`;
* `uConj`, `suConj`: for `P` with `(P^σ)ᵀ H P = 1` (an orthonormal basis, `unitary_frame`),
  `t ↦ P t P⁻¹` is an isomorphism `U(σ, 1) ≅ U(σ, H)` restricting to `SU(σ, 1) ≅ SU(σ, H)`;
* `weights_of_coords`: the torus-weight hypothesis of `family_unitary_h1_transfer` from a jointly
  injective family of coordinate functionals, each multiplied by a character that is trivial on
  the diagonal elements with `t_i = 1` on a set of at most `r` coordinates;
* `h1Zero_su_of_u`: `family_unitary_h1_transfer` in the basis `P`: `H^1(U(σ, H), M) = 0` gives
  `H^1(SU(σ, H), M) = 0` under the weight hypothesis for the conjugated action;
* `matPair_weights`, `quot_weights`: the weight hypothesis (with `r = 2`) for the modules
  `X ↦ g^{[a]} X (g^{[b]})ᵀ` and `T/A`.
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical Matrix
open scoped TensorProduct

/-! ## Quotient representations -/

section Quot

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- `H^1(G, W/P) = 0` as a subquotient (`H1QuotZero ρ ⊤ P`) and for the quotient representation
agree. -/
theorem h1Zero_quotient_iff (ρ : Representation k G W) (P : Submodule k W)
    (hP : ∀ g, P ≤ P.comap (ρ g)) :
    H1Zero (ρ.quotient P hP) ↔ H1QuotZero ρ ⊤ P.toAddSubgroup := by
  have hq : ∀ g x, ρ.quotient P hP g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
    fun _ _ => rfl
  constructor
  · intro h c _ hc
    obtain ⟨b', hb⟩ := (h1Zero_iff _).1 h (fun g => Submodule.Quotient.mk (c g)) fun g g' => by
      have := (Submodule.Quotient.mk_eq_zero P).2 (hc g g')
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, ← hq, sub_eq_zero] at this
      exact this
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective P b'
    refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
    rw [Submodule.mem_toAddSubgroup, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_sub, ← hq]
    exact sub_eq_zero.2 (hb g)
  · intro h
    rw [h1Zero_iff]
    intro c hc
    choose c' hc' using fun g => Submodule.Quotient.mk_surjective P (c g)
    obtain ⟨b, -, hb⟩ := h c' (fun _ => AddSubgroup.mem_top _) fun g g' => by
      rw [Submodule.mem_toAddSubgroup, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_add, ← hq, hc', hc', hc', hc g g', sub_self]
    refine ⟨Submodule.Quotient.mk b, fun g => ?_⟩
    have := (Submodule.Quotient.mk_eq_zero P).2 (hb g)
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, ← hq, hc', sub_eq_zero] at this
    exact this

end Quot

/-! ## Tensor products and matrix coordinates -/

section TProd

variable {K : Type} [Field K] {n : ℕ} {D : Type*} [Group D]

/-- The converse of `h1Zero_tprod_of_matPairRep`: `v ⊗ w ↦ v wᵀ` identifies `V_A ⊗ V_B` with the
matrices under `X ↦ A X Bᵀ`. -/
theorem h1Zero_matPairRep_of_tprod (A B : D →* GL (Fin n) K)
    (h : H1Zero (Representation.tprod (matRep A) (matRep B))) : H1Zero (Cited.matPairRep A B) := by
  let e : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    TensorProduct.piScalarRight K K (Fin n → K) (Fin n) ≪≫ₗ
      Matrix.transposeLinearEquiv (Fin n) (Fin n) K K
  have he_tmul : ∀ v w : Fin n → K, e (v ⊗ₜ w) = Matrix.vecMulVec v w := by
    intro v w
    ext i j
    show TensorProduct.piScalarRight K K (Fin n → K) (Fin n) (v ⊗ₜ w) j i = v i * w j
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    show w j * v i = v i * w j
    exact mul_comm _ _
  have he : ∀ g x, e (Representation.tprod (matRep A) (matRep B) g x) =
      Cited.matPairRep A B g (e x) := by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      show e ((matRep A g v) ⊗ₜ (matRep B g w)) = _
      rw [he_tmul, he_tmul]
      ext i j
      simp only [Cited.matPairRep_apply, matRep_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  exact h1Zero_of_addEquiv _ _ e.toAddEquiv he h

end TProd

/-! ## Change of basis to an orthonormal basis -/

section Conj

variable {K : Type} [Field K] {n : ℕ}

/-- For `(P^σ)ᵀ H P = 1`: `H = ((P⁻¹)^σ)ᵀ P⁻¹`. -/
theorem gram_eq_of_frame (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) :
    H = ((((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ)ᵀ *
      ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  calc H = ((Pm * Qm).map σ)ᵀ * H * (Pm * Qm) := by
        rw [hPQ, Matrix.map_one _ (map_zero σ) (map_one σ)]; simp
    _ = (Qm.map σ)ᵀ * (((Pm.map σ)ᵀ * H * Pm) * Qm) := by
        rw [Matrix.map_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (Qm.map σ)ᵀ * Qm := by rw [hP, Matrix.one_mul]

/-- `g ↦ P g P⁻¹` maps `U(σ, 1)` into `U(σ, H)` when `(P^σ)ᵀ H P = 1`. -/
theorem conj_mem_uG (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) {t : GL (Fin n) K}
    (ht : t ∈ uG σ (1 : Matrix (Fin n) (Fin n) K)) : P * t * P⁻¹ ∈ uG σ H := by
  have ht' : ((t : Matrix (Fin n) (Fin n) K).map σ)ᵀ * 1 * t = 1 := ht
  rw [Matrix.mul_one] at ht'
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hQP : Qm * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  show (((P * t * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H *
    ((P * t * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = H
  simp only [Units.val_mul]
  rw [gram_eq_of_frame σ H P hP, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul,
    Matrix.transpose_mul]
  change (Qm.map σ)ᵀ * (((t : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (Pm.map σ)ᵀ) *
      ((Qm.map σ)ᵀ * Qm) * (Pm * t * Qm) = (Qm.map σ)ᵀ * Qm
  have e1 : (Pm.map σ)ᵀ * (Qm.map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero σ) (map_one σ),
      Matrix.transpose_one]
  calc (Qm.map σ)ᵀ * (((t : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (Pm.map σ)ᵀ) *
        ((Qm.map σ)ᵀ * Qm) * (Pm * t * Qm)
      = (Qm.map σ)ᵀ * (((t : Matrix (Fin n) (Fin n) K).map σ)ᵀ * ((Pm.map σ)ᵀ * (Qm.map σ)ᵀ) *
          (Qm * Pm) * t) * Qm := by simp only [Matrix.mul_assoc]
    _ = (Qm.map σ)ᵀ * Qm := by rw [e1, hQP, Matrix.mul_one, Matrix.mul_one, ht', Matrix.mul_one]

/-- `g ↦ P⁻¹ g P` maps `U(σ, H)` into `U(σ, 1)` when `(P^σ)ᵀ H P = 1`. -/
theorem conj_inv_mem_uG (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) {g : GL (Fin n) K}
    (hg : g ∈ uG σ H) : P⁻¹ * g * P ∈ uG σ (1 : Matrix (Fin n) (Fin n) K) := by
  have hg' : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H := hg
  show (((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * 1 *
    ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  simp only [Units.val_mul, Matrix.mul_one]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  have hH := gram_eq_of_frame σ H P hP
  calc (Pm.map σ)ᵀ * (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (Qm.map σ)ᵀ) * (Qm * g * Pm)
      = (Pm.map σ)ᵀ * (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * ((Qm.map σ)ᵀ * Qm) * g) * Pm := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← hH, hg', hP]

theorem det_conj (P g : GL (Fin n) K) :
    Matrix.GeneralLinearGroup.det (P * g * P⁻¹) = Matrix.GeneralLinearGroup.det g := by
  rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

variable (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K)
  (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1)

/-- `t ↦ P t P⁻¹ : U(σ, 1) ≅ U(σ, H)`. -/
def uConj : uG σ (1 : Matrix (Fin n) (Fin n) K) ≃* uG σ H where
  toFun t := ⟨P * t * P⁻¹, conj_mem_uG σ H P hP t.2⟩
  invFun g := ⟨P⁻¹ * g * P, conj_inv_mem_uG σ H P hP g.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' s t := Subtype.ext (by simp [mul_assoc])

/-- `t ↦ P t P⁻¹ : SU(σ, 1) ≅ SU(σ, H)`. -/
def suConj : suG σ (1 : Matrix (Fin n) (Fin n) K) ≃* suG σ H where
  toFun t := ⟨P * t * P⁻¹, conj_mem_uG σ H P hP t.2.1,
    MonoidHom.mem_ker.2 ((det_conj P t).trans (MonoidHom.mem_ker.1 t.2.2))⟩
  invFun g := ⟨P⁻¹ * g * P, conj_inv_mem_uG σ H P hP g.2.1,
    MonoidHom.mem_ker.2 (by
      have := det_conj P⁻¹ (g : GL (Fin n) K)
      rw [inv_inv] at this
      exact this.trans (MonoidHom.mem_ker.1 g.2.2))⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' s t := Subtype.ext (by simp [mul_assoc])

@[simp] theorem uConj_coe (t : uG σ (1 : Matrix (Fin n) (Fin n) K)) :
    ((uConj σ H P hP t : uG σ H) : GL (Fin n) K) = P * t * P⁻¹ := rfl

@[simp] theorem suConj_coe (t : suG σ (1 : Matrix (Fin n) (Fin n) K)) :
    ((suConj σ H P hP t : suG σ H) : GL (Fin n) K) = P * t * P⁻¹ := rfl

end Conj

/-! ## The transfer in an orthonormal basis -/

section Transfer

variable {K : Type} [Field K] {n : ℕ}

/-- The torus-weight hypothesis of `family_unitary_h1_transfer`: every weight of the diagonal
norm-one torus of `U(σ, 1)` on `M` is trivial on the diagonal elements with `t_i = 1` for `i` in
some set of at most `r` coordinates. -/
def WeightBound (σ : K ≃+* K) {M : Type} [AddCommGroup M] [Module K M]
    (ρ : Representation K (uG σ (1 : Matrix (Fin n) (Fin n) K)) M) (r : ℕ) : Prop :=
  ∀ (v : M) (χ : uG σ (1 : Matrix (Fin n) (Fin n) K) → K), v ≠ 0 →
    (∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K),
      (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) → ρ t v = χ t • v) →
    ∃ S : Finset (Fin n), S.card ≤ r ∧ ∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K),
      (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) →
      (∀ i ∈ S, ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1) → χ t = 1

/-- `WeightBound` from coordinates: a jointly injective family of linear functionals `ℓ_k`, each
invariant under the diagonal elements of `U(σ, 1)` that are `1` on a set `S_k` of at most `r`
coordinates. -/
theorem weights_of_coords (σ : K ≃+* K) {M : Type} [AddCommGroup M] [Module K M]
    (ρ : Representation K (uG σ (1 : Matrix (Fin n) (Fin n) K)) M) (r : ℕ) {ι : Type*}
    (ℓ : ι → M →ₗ[K] K) (hℓ : ∀ v, v ≠ 0 → ∃ k, ℓ k v ≠ 0) (S : ι → Finset (Fin n))
    (hS : ∀ k, (S k).card ≤ r)
    (hw : ∀ k (t : uG σ (1 : Matrix (Fin n) (Fin n) K)),
      (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) →
      (∀ i ∈ S k, ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1) →
      ∀ v, ℓ k (ρ t v) = ℓ k v) :
    WeightBound σ ρ r := by
  intro v χ hv hχ
  obtain ⟨k, hk⟩ := hℓ v hv
  refine ⟨S k, hS k, fun t ht hSt => ?_⟩
  have e := hw k t ht hSt v
  rw [hχ t ht, map_smul, smul_eq_mul] at e
  have : (χ t - 1) * ℓ k v = 0 := by rw [sub_mul, e, one_mul, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hk)

variable [Fintype K] [CharP K 2]

/-- **`family:unitary-h1-transfer` in an orthonormal basis `P`** (`family:first-cohomology-characteristic-two`, `family:binary-acyclic`):
if `(P^σ)ᵀ H P = 1`, `M` is a `K[U(σ, H)]`-module whose action conjugated by `P` satisfies
`WeightBound` with `r + 3 < n`, then `H^1(U(σ, H), M) = 0` gives `H^1(SU(σ, H), M) = 0`
(`family_unitary_h1_transfer`, transported along `uConj` and `suConj`). -/
theorem h1Zero_su_of_u (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) (hσσ : ∀ x, σ (σ x) = x)
    (H : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) {M : Type} [AddCommGroup M]
    [Module K M] (ρ : Representation K (uG σ H) M) (r : ℕ)
    (hwt : WeightBound σ (ρ.comp (uConj σ H P hP).toMonoidHom) r) (hn : r + 3 < n)
    (h : H1Zero ρ) :
    H1Zero (ρ.comp (Subgroup.inclusion (inf_le_left : suG σ H ≤ uG σ H))) := by
  have hσ1 : (ClForm.unitary σ (1 : Matrix (Fin n) (Fin n) K)).Valid :=
    ⟨hσ, hσσ, by rw [Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one],
      by rw [Matrix.det_one]; exact isUnit_one⟩
  set ψ := uConj σ H P hP
  set ψS := suConj σ H P hP
  set ι₁ : suG σ (1 : Matrix (Fin n) (Fin n) K) →* uG σ (1 : Matrix (Fin n) (Fin n) K) :=
    Subgroup.inclusion inf_le_left
  have h1 : H1Zero (ρ.comp ψ.toMonoidHom) := h1QuotZero_comp_mulEquiv ρ ψ h
  have hsurj := (family_unitary_h1_transfer σ hσ1 (ρ.comp ψ.toMonoidHom) r hwt hn).2
  have h2 : H1Zero ((ρ.comp ψ.toMonoidHom).comp ι₁) := by
    rw [h1Zero_iff]
    intro c hc
    obtain ⟨c', hc', b, hb⟩ := hsurj c hc
    obtain ⟨b', hb'⟩ := (h1Zero_iff _).1 h1 c' hc'
    refine ⟨b + b', fun g => ?_⟩
    have e1 : c g - c' (ι₁ g) = (ρ.comp ψ.toMonoidHom).comp ι₁ g b - b := hb g
    have e2 := hb' (ι₁ g)
    rw [map_add]
    calc c g = (c g - c' (ι₁ g)) + c' (ι₁ g) := by abel
      _ = _ := by rw [e1, e2, MonoidHom.comp_apply ((ρ.comp ψ.toMonoidHom)) ι₁]; abel
  refine P6Sym.h1Zero_of_equiv _ _ ψS.symm (AddEquiv.refl M) (fun g x => ?_) h2
  have e : (Subgroup.inclusion (inf_le_left : suG σ H ≤ uG σ H) g) = ψ (ι₁ (ψS.symm g)) :=
    Subtype.ext (show (g : GL (Fin n) K) = P * (P⁻¹ * (g : GL (Fin n) K) * P) * P⁻¹ by group)
  show ρ (Subgroup.inclusion _ g) x = ρ (ψ (ι₁ (ψS.symm g))) x
  rw [e]

end Transfer

/-! ## The weights of the square modules -/

section Weights

variable {K : Type} [Field K] {n : ℕ}

omit [Field K] in
theorem eq_diagonal_of {K : Type} [Field K] (t : Matrix (Fin n) (Fin n) K)
    (ht : ∀ i j, i ≠ j → t i j = 0) : t = Matrix.diagonal fun i => t i i := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [ht i j hij, Matrix.diagonal_apply_ne _ hij]

/-- The sandwich `D₁ Y D₂ᵀ` with diagonal `D₁, D₂`, entrywise. -/
theorem diag_sandwich_apply (d e : Fin n → K) (Y : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (Matrix.diagonal d * Y * (Matrix.diagonal e)ᵀ) i j = d i * Y i j * e j := by
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- **The weights of `X ↦ g^{[a]} X (g^{[b]})ᵀ`** in the basis `P`: the coordinates of
`(P^{[a]})⁻¹ X ((P^{[b]})⁻¹)ᵀ` are weight vectors with weights `t_i^{2^a} t_j^{2^b}`, supported on
`{i, j}`. -/
theorem matPair_weights [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (P : GL (Fin n) K) (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) (a b : ℕ) :
    WeightBound σ ((Cited.matPairRep ((twistHom 2 n a).comp (uG σ H).subtype)
      ((twistHom 2 n b).comp (uG σ H).subtype)).comp (uConj σ H P hP).toMonoidHom) 2 := by
  set φa : K →+* K := iterateFrobenius K 2 a
  set φb : K →+* K := iterateFrobenius K 2 b
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hQP : Qm * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hmm : ∀ (φ : K →+* K) (X Y : Matrix (Fin n) (Fin n) K), (X * Y).map φ = X.map φ * Y.map φ :=
    fun φ X Y => Matrix.map_mul
  have hm1 : ∀ φ : K →+* K, (1 : Matrix (Fin n) (Fin n) K).map φ = 1 :=
    fun φ => Matrix.map_one _ (map_zero φ) (map_one φ)
  -- the coordinates `Y = Qa X Qbᵀ`
  let L : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Qm.map φa * X * (Qm.map φb)ᵀ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let ℓ : Fin n × Fin n → Matrix (Fin n) (Fin n) K →ₗ[K] K := fun ij =>
    (Matrix.entryLinearMap K K ij.1 ij.2).comp L
  refine weights_of_coords σ _ 2 ℓ (fun X hX => ?_) (fun ij => {ij.1, ij.2})
    (fun ij => Finset.card_le_two) (fun ij t ht hSt X => ?_)
  · by_contra hall
    push Not at hall
    apply hX
    have hL : L X = 0 := by
      ext i j
      exact hall (i, j)
    have : X = Pm.map φa * L X * (Pm.map φb)ᵀ := by
      show X = Pm.map φa * (Qm.map φa * X * (Qm.map φb)ᵀ) * (Pm.map φb)ᵀ
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hmm, hPQ, hm1, Matrix.one_mul,
        Matrix.mul_assoc, ← Matrix.transpose_mul, ← hmm, hPQ, hm1, Matrix.transpose_one,
        Matrix.mul_one]
    rw [this, hL, Matrix.mul_zero, Matrix.zero_mul]
  · obtain ⟨i, j⟩ := ij
    have htd := eq_diagonal_of _ ht
    have hti : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1 := hSt i (by simp)
    have htj : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j j = 1 := hSt j (by simp)
    show (L (((twistHom 2 n a (P * t * P⁻¹) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((twistHom 2 n b (P * t * P⁻¹) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ)) i j =
      (L X) i j
    have hA : ∀ (r : ℕ), ((twistHom 2 n r (P * t * P⁻¹) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = (Pm * ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Qm).map
          (iterateFrobenius K 2 r) := fun r => rfl
    have key : L ((Pm * ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Qm).map φa * X *
        ((Pm * ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Qm).map φb)ᵀ) =
        (((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map φa) * L X * (((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map φb)ᵀ := by
      show Qm.map φa * ((Pm * ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Qm).map φa * X *
        ((Pm * ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Qm).map φb)ᵀ) * (Qm.map φb)ᵀ =
        (((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map φa) * (Qm.map φa * X * (Qm.map φb)ᵀ) *
          (((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map φb)ᵀ
      simp only [hmm, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Qm.map φa) (Pm.map φa), ← hmm, hQP, hm1, Matrix.one_mul]
      rw [← Matrix.transpose_mul (Qm.map φb) (Pm.map φb), ← hmm, hQP, hm1, Matrix.transpose_one,
        Matrix.mul_one]
    rw [hA, hA, key, htd, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
      diag_sandwich_apply, hti, htj, map_one, map_one, one_mul, mul_one]

omit [Field K] in
/-- `A` is invariant under `X ↦ g X gᵀ`. -/
theorem sqRep_altSub_le {K : Type} [Field K] (G : Subgroup (GL (Fin n) K)) (g : G) :
    (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤
      (altSub : Submodule K (Matrix (Fin n) (Fin n) K)).comap (sqRep G g) := by
  rintro _ ⟨Z, rfl⟩
  refine ⟨sqRep G g Z, ?_⟩
  show sqRep G g Z + (sqRep G g Z)ᵀ = sqRep G g (Z + Zᵀ)
  simp [sqRep, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **The weights of `T/A`** in the basis `P`: with `Y = P⁻¹ X P⁻ᵀ`, the functionals `Y_ii` and
`Y_ij + Y_ji` vanish on `A` and separate `T/A` (in characteristic `2`, a matrix with zero diagonal
and `Y_ij = Y_ji` is `Z + Zᵀ`); they are weight vectors with weights `t_i t_j`, supported on
`{i, j}`. -/
theorem quot_weights [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (P : GL (Fin n) K) (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) :
    WeightBound σ (((sqRep (uG σ H)).quotient altSub (sqRep_altSub_le _)).comp
      (uConj σ H P hP).toMonoidHom) 2 := by
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hQP : Qm * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  let L : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Qm * X * Qmᵀ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let Lij : Fin n × Fin n → Matrix (Fin n) (Fin n) K →ₗ[K] K := fun ij =>
    if ij.1 = ij.2 then (Matrix.entryLinearMap K K ij.1 ij.1).comp L
    else (Matrix.entryLinearMap K K ij.1 ij.2 + Matrix.entryLinearMap K K ij.2 ij.1).comp L
  have hLij : ∀ ij X, Lij ij X =
      if ij.1 = ij.2 then L X ij.1 ij.1 else L X ij.1 ij.2 + L X ij.2 ij.1 := by
    intro ij X
    by_cases h : ij.1 = ij.2 <;> simp [Lij, h]
  have hker : ∀ ij, (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ LinearMap.ker (Lij ij) := by
    rintro ij _ ⟨Z, rfl⟩
    rw [LinearMap.mem_ker, hLij]
    have hL : L (sqX Z) = Qm * Z * Qmᵀ + (Qm * Z * Qmᵀ)ᵀ := by
      show Qm * (Z + Zᵀ) * Qmᵀ = _
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hL]
    split
    · simp only [Matrix.add_apply, Matrix.transpose_apply]
      exact CharTwo.add_self_eq_zero _
    · simp only [Matrix.add_apply, Matrix.transpose_apply]
      rw [add_comm ((Qm * Z * Qmᵀ) ij.2 ij.1)]
      exact CharTwo.add_self_eq_zero _
  let ℓ : Fin n × Fin n → (Matrix (Fin n) (Fin n) K ⧸
      (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) →ₗ[K] K := fun ij =>
    (altSub : Submodule K (Matrix (Fin n) (Fin n) K)).liftQ (Lij ij) (hker ij)
  have hℓ : ∀ ij X, ℓ ij (Submodule.Quotient.mk X) = Lij ij X := fun _ _ => rfl
  refine weights_of_coords σ _ 2 ℓ (fun v hv => ?_) (fun ij => {ij.1, ij.2})
    (fun ij => Finset.card_le_two) (fun ij t ht hSt v => ?_)
  · by_contra hall
    push Not at hall
    apply hv
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [Submodule.Quotient.mk_eq_zero]
    set Y := L X with hY
    have hdiag : ∀ i, Y i i = 0 := fun i => by
      have := hall (i, i); rw [hℓ, hLij] at this; simpa using this
    have hsym : ∀ i j, i ≠ j → Y j i = Y i j := fun i j hij => by
      have := hall (i, j); rw [hℓ, hLij] at this
      simp only [hij, ↓reduceIte] at this
      rw [← CharTwo.neg_eq (Y i j)]
      exact (neg_eq_of_add_eq_zero_right this).symm
    let Z : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if i < j then Y i j else 0
    have hYZ : Y = Z + Zᵀ := by
      ext i j
      simp only [Z, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.2 h.le]
      · simp [hdiag]
      · simp [h, not_lt.2 h.le, hsym j i h.ne]
    have hX : X = Pm * Y * Pmᵀ := by
      rw [hY]
      show X = Pm * (Qm * X * Qmᵀ) * Pmᵀ
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hPQ, Matrix.transpose_one, Matrix.mul_one]
    refine ⟨Pm * Z * Pmᵀ, ?_⟩
    rw [hX, hYZ]
    show Pm * Z * Pmᵀ + (Pm * Z * Pmᵀ)ᵀ = Pm * (Z + Zᵀ) * Pmᵀ
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · obtain ⟨i, j⟩ := ij
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have htd := eq_diagonal_of _ ht
    have hti : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1 := hSt i (by simp)
    have htj : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j j = 1 := hSt j (by simp)
    set tm := ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    show ℓ (i, j) (Submodule.Quotient.mk ((Pm * tm * Qm) * X * (Pm * tm * Qm)ᵀ)) =
      ℓ (i, j) (Submodule.Quotient.mk X)
    rw [hℓ, hℓ, hLij, hLij]
    have key : L ((Pm * tm * Qm) * X * (Pm * tm * Qm)ᵀ) = tm * L X * tmᵀ := by
      show Qm * ((Pm * tm * Qm) * X * (Pm * tm * Qm)ᵀ) * Qmᵀ = tm * (Qm * X * Qmᵀ) * tmᵀ
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qm Pm, hQP, Matrix.one_mul, ← Matrix.transpose_mul Qm Pm, hQP,
        Matrix.transpose_one, Matrix.mul_one]
    rw [key, htd, diag_sandwich_apply, diag_sandwich_apply, diag_sandwich_apply, hti, htj]
    simp

end Weights

end GroupIso.Classical.P6bC2BA
