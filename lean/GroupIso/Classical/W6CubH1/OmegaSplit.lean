import GroupIso.Classical.W6CubH1.Core
import GroupIso.Classical.CharTwo.OrthH1

/-!
# The split orthogonal parabolic (wave 6, key `CubH1`)

The split case of `GroupIso.Classical.omega_cubic_h1_stab` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`: "In split type give `A` weight one and `A^*` weight zero ... A first nonzero
radical value of `c` is an `L`-equivariant map `Λ²A^{[a]} → Q_d`. Precompose with
`A^{[a]} ⊗ A^{[a]}`. Its Hom into `T_d` is an odd invariant problem of length five, and its Ext
into `J_d` is cubic `H^1`. Both vanish." In coordinates adapted to the maximal totally singular
subspace `U` (`P6bC2OrthH1.exists_std_coords`, `V = E ⊕ E^*`, `E = U`) the stabilizer of `U` in
`Ω(Q)` is `ℓ(L) u(Λ²E)` (`P6bC2OrthH1.parabolicData_P0`, `stab_decomp`), with
`L = {A : ℓ(A) ∈ Ω} ⊇ SL_m(K)` and the alternating radical parametrized by `X ↦ u(X + Xᵀ)`; every
factor `V^{[r]}` or `V^{[r]*}` splits into an upper block `E^{[r]}` and a lower block `E^{[r]*}`.
`block_core` applies (`omega_split_core`).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` and the injectivity of the pairing
map are hypotheses, supplied in `Pairing/CubicB.lean`).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.Classical.P6Orth GroupIso.Classical.P6bC2OrthH1 Matrix
open scoped TensorProduct

section Coords

variable {K : Type} [Field K] [CharP K 2] {m N : ℕ} (σ : (Σ A : Blk, Fin (bd m 0 A)) ≃ Fin N)
  (H : Matrix (Fin 0) (Fin 0) K)

theorem twistHom_leviGL (r : ℕ) (A : GL (Fin m) K) :
    twistHom 2 N r (leviGL σ A) = leviGL σ (twistHom 2 m r A) := by
  apply Units.ext
  change (leviM σ A).map (iterateFrobenius K 2 r) = leviM σ (twistHom 2 m r A)
  rw [leviM, leviM, mk9_map]
  simp only [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]
  congr 1

omit [CharP K 2] in
theorem dualHom_leviGL (B : GL (Fin m) K) : dualHom N (leviGL σ B) = leviGL σ (dualHom m B) := by
  apply Units.ext
  simp only [dualHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, leviGL_coe]
  rw [← map_inv, leviGL_coe, leviM, leviM, mk9_transpose]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, inv_inv, Matrix.transpose_transpose]
  congr 1

theorem twistDual_leviGL (r : ℕ) (d : Bool) (A : GL (Fin m) K) :
    twistDualHom 2 N r d (leviGL σ A) = leviGL σ (twistDualHom 2 m r d A) := by
  cases d
  · exact twistHom_leviGL σ r A
  · simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply]
    rw [twistHom_leviGL, dualHom_leviGL]

theorem twistHom_radGL (r : ℕ) (C : Matrix (Fin m) (Fin m) K) :
    twistHom 2 N r (radGL σ H 0 C) = radGL σ H 0 (C.map (iterateFrobenius K 2 r)) := by
  apply Units.ext
  change (radM σ H 0 C).map (iterateFrobenius K 2 r) = radM σ H 0 _
  rw [radM, radM, mk9_map]
  simp [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

omit [CharP K 2] in
theorem dualHom_radGL (C : Matrix (Fin m) (Fin m) K) :
    ((dualHom N (radGL σ H 0 C) : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) =
      (radM σ H 0 (-C))ᵀ := by
  simp only [dualHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
  rw [radGL_inv]
  simp

omit [CharP K 2] in
omit [Field K] in
theorem vblkZ_eq (v w : Fin N → K) : vblk σ .Z v = vblk σ .Z w := by
  funext a
  exact absurd a.2 (Nat.not_lt_zero _)

omit [CharP K 2] in
theorem mulVec_vblkZ {p : ℕ} (M : Matrix (Fin p) (Fin (bd m 0 .Z)) K) (v : Fin N → K) :
    M *ᵥ vblk σ .Z v = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_of_isEmpty _

omit [CharP K 2] in
theorem vblk_levi (B : GL (Fin m) K) (w : Fin N → K) :
    vblk σ .E ((leviGL σ B : Matrix (Fin N) (Fin N) K) *ᵥ w) =
        (B : Matrix (Fin m) (Fin m) K) *ᵥ vblk σ .E w ∧
      vblk σ .F ((leviGL σ B : Matrix (Fin N) (Fin N) K) *ᵥ w) =
        (((B⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ *ᵥ vblk σ .F w := by
  rw [leviGL_coe, levi_mulVec, vblk_mk3_E, vblk_mk3_F]
  exact ⟨rfl, rfl⟩

omit [CharP K 2] in
theorem vblk_rad (C : Matrix (Fin m) (Fin m) K) (w : Fin N → K) :
    vblk σ .E ((radGL σ H 0 C : Matrix (Fin N) (Fin N) K) *ᵥ w) =
        vblk σ .E w + C *ᵥ vblk σ .F w ∧
      vblk σ .F ((radGL σ H 0 C : Matrix (Fin N) (Fin N) K) *ᵥ w) = vblk σ .F w := by
  rw [radGL_coe, rad_mulVec, vblk_mk3_E, vblk_mk3_F, mulVec_vblkZ, add_zero]
  exact ⟨rfl, rfl⟩

omit [CharP K 2] in
theorem vblk_radT (D : Matrix (Fin m) (Fin m) K) (w : Fin N → K) :
    vblk σ .E ((radM σ H 0 D)ᵀ *ᵥ w) = vblk σ .E w ∧
      vblk σ .F ((radM σ H 0 D)ᵀ *ᵥ w) = vblk σ .F w + Dᵀ *ᵥ vblk σ .E w := by
  rw [vblk_mulVec, vblk_mulVec, mulVec_vblkZ, mulVec_vblkZ]
  simp only [blk_transpose, radM, blk_mk9_EE, blk_mk9_FE, blk_mk9_EF, blk_mk9_FF,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  exact ⟨trivial, add_comm _ _⟩

/-- The block coordinates `K^N ≅ K^m × K^m` (upper block first), `k = 0`. -/
noncomputable def blocksE (d : Bool) : (Fin N → K) ≃ₗ[K] (Fin m → K) × (Fin m → K) where
  toFun v := if d then (vblk σ .F v, vblk σ .E v) else (vblk σ .E v, vblk σ .F v)
  invFun x := if d then mk3 σ x.2 x.1 0 else mk3 σ x.1 x.2 0
  map_add' v w := by cases d <;> simp
  map_smul' c v := by cases d <;> rfl
  left_inv v := by
    cases d <;>
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine vec_ext σ fun A => ?_
      cases A <;> simp [vblkZ_eq σ _ v]
  right_inv x := by cases d <;> simp

end Coords

section Main

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
theorem isAlt_add_transpose {m : ℕ} (X : Matrix (Fin m) (Fin m) K) : IsAlt (X + Xᵀ) := by
  refine ⟨?_, fun i => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply]
    rw [CharTwo.neg_eq, add_comm]
  · simp only [Matrix.add_apply, Matrix.transpose_apply]
    rw [← two_mul, CharTwo.two_eq_zero, zero_mul]

omit [Fintype K] in
theorem alt_eq_add_transpose {m : ℕ} {C : Matrix (Fin m) (Fin m) K} (hC : IsAlt C) :
    ∃ X : Matrix (Fin m) (Fin m) K, C = X + Xᵀ := by
  refine ⟨Matrix.of fun i j => if i < j then C i j else 0, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp [hC.2 i]
  · rw [iteF (not_lt.2 h.le), iteT h, zero_add]
    have := congrFun (congrFun hC.1 i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, CharTwo.neg_eq] at this
    exact this.symm

/-- The representation of `Ω(Q)` on `V^{[r]}` or `V^{[r]*}`. -/
noncomputable abbrev omRep {N : ℕ} (Q : QuadraticForm K (Fin N → K)) (s : ℕ × Bool) :
    Representation K (omegaG Q) (Fin N → K) :=
  (matRep (twistDualHom 2 N s.1 s.2)).comp (omegaG Q).subtype

/-- **The split orthogonal parabolic** (`tensor:omega-cubic-cohomology`): for a maximal totally singular
subspace `U` with `2 dim U = N`, `H^1(P, T/J(T)) = 0` for the stabilizer `P` of `U` in `Ω(Q)`, given
`tensor:gl-cohomology` for the Levi subgroups and the injectivity of the pairing map. -/
theorem omega_split_core {N : ℕ} (Q : QuadraticForm K (Fin N → K))
    (hV : (ClForm.orthogonal Q).Valid) (U : Submodule K (Fin N → K)) (hU : IsMaxTotSing Q U)
    (hm : 12 ≤ Module.finrank K U) (hsplit : 2 * Module.finrank K U = N)
    (hGL : ∀ L0 : Subgroup (GL (Fin (Module.finrank K U)) K), slG K _ ≤ L0 → GLInputs L0)
    (sl : Fin 3 → ℕ × Bool)
    (hinj : Function.Injective (pairingMap (omRep Q (sl 0)) (omRep Q (sl 1)) (omRep Q (sl 2)))) :
    H1QuotZero ((cubeRep (omRep Q (sl 0)) (omRep Q (sl 1)) (omRep Q (sl 2))).comp
        (omegaStab Q U).subtype) ⊤
      (pairingSub (omRep Q (sl 0)) (omRep Q (sl 1)) (omRep Q (sl 2))).toAddSubgroup := by
  obtain ⟨k, σ, qZ, H, g₀, hqZ, hHt, hHu, hstd, hEU⟩ := exists_std_coords Q hV U hU.1
  have hcard : Module.finrank K U + Module.finrank K U + k = N := by
    have := Fintype.card_congr σ
    rw [Fintype.card_sigma, P6Orth.Blk.sum_eq, Fintype.card_fin] at this
    simpa [P6Orth.bd] using this
  obtain rfl : k = 0 := by omega
  set Q' := P6Orth.compGL Q g₀ with hQ'
  set ψ := omegaStabConj σ Q U g₀ hEU
  have hm3 : 3 ≤ Module.finrank K U := by omega
  -- the Levi subgroup `L = {A : ℓ(A) ∈ Ω}`
  set L0 : Subgroup (GL (Fin (Module.finrank K U)) K) := (stabE σ Q').comap (leviGL σ) with hL0
  have hSL : slG K _ ≤ L0 := fun A hA => leviGL_mem_stabE hstd hm3 hA
  set ℓ : L0 →* omegaStab Q U := ψ.symm.toMonoidHom.comp ((leviGL σ).subgroupComap _) with hℓ
  have hℓv : ∀ A : L0, (((ℓ A : omegaStab Q U) : omegaG Q) : GL (Fin N) K) =
      g₀ * leviGL σ (A : GL (Fin (Module.finrank K U)) K) * g₀⁻¹ := fun _ => rfl
  -- the radical `X ↦ u(X + Xᵀ)`
  have hrad : ∀ X : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) K,
      radGL σ H 0 (X + Xᵀ) ∈ stabE σ Q' := fun X =>
    radGL_mem_stabE hstd hqZ hm3 ((radOK_zero_iff qZ _).2 (isAlt_add_transpose X))
  set υ : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) K → omegaStab Q U :=
    fun X => ψ.symm ⟨radGL σ H 0 (X + Xᵀ), hrad X⟩ with hυdef
  have hυv : ∀ X, (((υ X : omegaStab Q U) : omegaG Q) : GL (Fin N) K) =
      g₀ * radGL σ H 0 (X + Xᵀ) * g₀⁻¹ := fun _ => rfl
  have hυ : ∀ X Y, υ (X + Y) = υ X * υ Y := by
    intro X Y
    simp only [hυdef, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, radGL_zero_mul]
    congr 1
    rw [Matrix.transpose_add]
    abel
  have hconj : ∀ A X, ℓ A * υ X * (ℓ A)⁻¹ = υ ((A : GL (Fin (Module.finrank K U)) K) * X *
      (tw 0 (A : GL (Fin (Module.finrank K U)) K))ᵀ) := by
    intro A X
    simp only [hℓ, hυdef, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      ← map_mul, ← map_inv]
    congr 1
    apply Subtype.ext
    change leviGL σ (A : GL (Fin (Module.finrank K U)) K) * radGL σ H 0 (X + Xᵀ) *
      leviGL σ ((A⁻¹ : L0) : GL (Fin (Module.finrank K U)) K) = _
    rw [Subgroup.coe_inv, map_inv, levi_conj_rad, Matrix.zero_mul, tw_zero]
    change _ = radGL σ H 0 _
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hdec : ∀ g, ∃ A X, g = ℓ A * υ X := by
    intro g
    have hg := (ψ g).2
    have hP0 : ((ψ g : stabE σ Q') : GL (Fin N) K) ∈ P0 hstd hqZ hHt :=
      (mem_P0 hstd hqZ hHt).2 ⟨hg, Subsingleton.elim _ _⟩
    obtain ⟨A, Y, C, hA, hC, hh⟩ := (parabolicData_P0 hstd hqZ hHt hHu hm3).dec _ hP0
    obtain rfl : Y = 0 := Subsingleton.elim _ _
    obtain ⟨X, rfl⟩ := alt_eq_add_transpose ((radOK_zero_iff qZ C).1 hC)
    have hAL : A ∈ L0 := ((mem_P0 hstd hqZ hHt).1 hA).1
    refine ⟨⟨A, hAL⟩, X, ?_⟩
    apply ψ.injective
    simp only [hℓ, hυdef, map_mul, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [hh]
    rfl
  -- block coordinates of the three factors
  have hblk : ∀ s : ℕ × Bool, ∃ e : (Fin N → K) ≃ₗ[K] (Fin (Module.finrank K U) → K) ×
      (Fin (Module.finrank K U) → K),
      IsBlock L0 ((omRep Q s).comp ((omegaStab Q U).subtype.comp ℓ)) e s.1 s.1 ∧
      ∀ X, ∃ Nm : (Fin (Module.finrank K U) → K) →ₗ[K] (Fin (Module.finrank K U) → K),
        ∀ v, e (omRep Q s ((omegaStab Q U).subtype (υ X)) v) = ((e v).1 + Nm (e v).2, (e v).2) := by
    rintro ⟨r, d⟩
    set c := twistDualHom 2 N r d g₀
    let ec : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
      { toFun := fun v => ((c⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ v
        invFun := fun v => (c : Matrix (Fin N) (Fin N) K) *ᵥ v
        map_add' := fun v w => Matrix.mulVec_add _ _ _
        map_smul' := fun a v => Matrix.mulVec_smul _ _ _
        left_inv := fun v => by
          simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec]
        right_inv := fun v => by
          simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec] }
    have hec : ∀ (h : GL (Fin N) K) v, ec (((twistDualHom 2 N r d (g₀ * h * g₀⁻¹) : GL (Fin N) K) :
        Matrix (Fin N) (Fin N) K) *ᵥ v) = ((twistDualHom 2 N r d h : GL (Fin N) K) :
          Matrix (Fin N) (Fin N) K) *ᵥ ec v := by
      intro h v
      simp only [ec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_inv,
        Matrix.mulVec_mulVec, ← Units.val_mul]
      congr 2
      simp only [c]
      group
    refine ⟨ec.trans (blocksE σ d), fun A v => ?_, fun X => ?_⟩
    · show blocksE σ d (ec ((twistDualHom 2 N r d (((ℓ A : omegaStab Q U) : omegaG Q) :
        GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ v)) = _
      rw [hℓv, hec, twistDual_leviGL]
      obtain ⟨h1, h2⟩ := vblk_levi σ (twistDualHom 2 (Module.finrank K U) r d
        (A : GL (Fin (Module.finrank K U)) K)) (ec v)
      cases d
      · simp only [blocksE, Bool.false_eq_true, ↓reduceIte, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, LinearEquiv.trans_apply, h1, h2]
        rfl
      · simp only [blocksE, ↓reduceIte, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, LinearEquiv.trans_apply, h1, h2]
        refine Prod.ext ?_ rfl
        change _ = (((twistHom 2 (Module.finrank K U) r (A : GL (Fin (Module.finrank K U)) K)) :
          GL (Fin (Module.finrank K U)) K) :
            Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) K) *ᵥ _
        congr 1
    · set C := X + Xᵀ
      refine ⟨if d then Matrix.toLin' (-(C.map (iterateFrobenius K 2 r)))ᵀ
        else Matrix.toLin' (C.map (iterateFrobenius K 2 r)), fun v => ?_⟩
      show blocksE σ d (ec ((twistDualHom 2 N r d (((υ X : omegaStab Q U) : omegaG Q) :
        GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ v)) = _
      rw [hυv, hec]
      cases d
      · rw [show twistDualHom 2 N r false (radGL σ H 0 C) = twistHom 2 N r (radGL σ H 0 C) from
          rfl, twistHom_radGL]
        obtain ⟨h1, h2⟩ := vblk_rad σ H (C.map (iterateFrobenius K 2 r)) (ec v)
        simp only [blocksE, Bool.false_eq_true, ↓reduceIte, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, LinearEquiv.trans_apply, h1, h2, Matrix.toLin'_apply]
      · have hT : ((twistDualHom 2 N r true (radGL σ H 0 C) : GL (Fin N) K) :
            Matrix (Fin N) (Fin N) K) = (radM σ H 0 (-(C.map (iterateFrobenius K 2 r))))ᵀ := by
          simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply]
          rw [twistHom_radGL, dualHom_radGL]
        rw [hT]
        obtain ⟨h1, h2⟩ := vblk_radT σ H (-(C.map (iterateFrobenius K 2 r))) (ec v)
        simp only [blocksE, ↓reduceIte, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, LinearEquiv.trans_apply, h1, h2, Matrix.toLin'_apply]
  obtain ⟨e₁, hb₁, hr₁⟩ := hblk (sl 0)
  obtain ⟨e₂, hb₂, hr₂⟩ := hblk (sl 1)
  obtain ⟨e₃, hb₃, hr₃⟩ := hblk (sl 2)
  exact block_core (by omega) hSL (hGL L0 hSL) (omRep Q (sl 0)) (omRep Q (sl 1)) (omRep Q (sl 2))
    hinj (omegaStab Q U).subtype ℓ υ 0 hυ hconj hdec e₁ e₂ e₃ hb₁ hb₂ hb₃ hr₁ hr₂ hr₃

end Main



end GroupIso.W6CubH1
