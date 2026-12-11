import GroupIso.MatrixGroup.LC.LinkCoords
import GroupIso.Cited.Structural.Steinberg60
import Mathlib.GroupTheory.Abelianization.Defs
import GroupIso.MatrixGroup.LC.CentSU
import GroupIso.MatrixGroup.LC.CentOmega

/-!
# `thm:large-component`, item 4: the diagonal links, abstract part

`thm:large-component` (proof of `thm:large-component`, item 4). For a group `G` with two
homomorphisms `π₁ : G → GL(a, K)`, `π₂ : G → GL(a', K')` onto classical groups in the stable range
whose central kernels agree:

* `twistHom σ dual`: `h ↦ σ(h)` or `h ↦ (σ(h)⁻¹)ᵀ` (the natural/dual alternative composed with a
  field homomorphism), a homomorphism `GL(a, K) → GL(a, K')`.
* `link_core`: there are `σ : K ≅ K'`, the alternative and a bijective `T` with
  `π₂(g) T = T φ(π₁(g))` for every `g`, when `G` is perfect modulo a subgroup on which `π₁`, `π₂`
  are trivial. This is the cited [Ste60, §§3.2–3.6] with [KL90, Prop 2.9.1]
  (`Cited.steinberg60_iso_semilinear`), up to scalars, and the paper's own argument that the
  scalar discrepancy is trivial (`thm:large-component`: it is a homomorphism from a perfect group to
  `K'^×`).
* `classical_centralizer_scalar`: the centraliser of a classical group in its natural
  representation is scalar (`GroupIso.MatrixGroup.LCCent`, files `LC/Cent*.lean`).
* `link_unique`: such a `T` is unique up to a scalar, from `classical_centralizer_scalar`.

All proved.
-/

namespace GroupIso.MatrixGroup.LCLink

open Matrix

/-! ### The natural/dual alternative -/

section Twist

variable {K K' : Type*} [CommRing K] [CommRing K'] {a : ℕ}

/-- The inverse transpose `h ↦ (h⁻¹)ᵀ`, a homomorphism of `GL(a, K)`. -/
def invT : GL (Fin a) K →* GL (Fin a) K where
  toFun g := ⟨(((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ,
    ((g : Matrix (Fin a) (Fin a) K))ᵀ,
    by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one],
    by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]⟩
  map_one' := by ext : 1; simp
  map_mul' g h := by
    ext : 1
    simp only [_root_.mul_inv_rev, Units.val_mul, transpose_mul]

/-- **The twist** `h ↦ σ(h)` (`dual = false`) or `h ↦ (σ(h)⁻¹)ᵀ` (`dual = true`), entrywise
for a ring homomorphism `σ : K → K'`. -/
def twistHom (σ : K →+* K') (dual : Bool) : GL (Fin a) K →* GL (Fin a) K' :=
  if dual then invT.comp (Units.map (σ.mapMatrix : Matrix (Fin a) (Fin a) K →+* _).toMonoidHom)
  else Units.map (σ.mapMatrix : Matrix (Fin a) (Fin a) K →+* _).toMonoidHom

theorem twistHom_val (σ : K →+* K') (dual : Bool) (h : GL (Fin a) K) :
    ((twistHom σ dual h : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') =
      if dual then ((((h : Matrix (Fin a) (Fin a) K)).map σ)⁻¹)ᵀ
      else ((h : Matrix (Fin a) (Fin a) K)).map σ := by
  cases dual
  · simp [twistHom]
  · simp only [twistHom, ite_true, MonoidHom.comp_apply, invT, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_mk, Matrix.coe_units_inv]
    rfl

end Twist

/-! ### Classical groups -/

/-- The Witt-index bound of `IsClassicalMatrixGroup` can be lowered. -/
theorem isClassicalMatrixGroup_mono {K : Type*} [CommRing K] {a : ℕ} {a₀ w w' : ℕ} (hw : w' ≤ w)
    {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup a₀ w T) :
    IsClassicalMatrixGroup a₀ w' T := by
  obtain ⟨ha, h⟩ := hT
  refine ⟨ha, ?_⟩
  rcases h with h | ⟨B, h1, h2, h3, ⟨U, hU, hU'⟩, h4⟩ | ⟨σ, h1, h2, B, h3, h4, ⟨U, hU, hU'⟩, h5⟩ |
    ⟨Q, h1, ⟨U, hU, hU'⟩, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨B, h1, h2, h3, ⟨U, hw.trans hU, hU'⟩, h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨σ, h1, h2, B, h3, h4, ⟨U, hw.trans hU, hU'⟩, h5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Q, h1, ⟨U, hw.trans hU, hU'⟩, h2⟩))

/-- **The centraliser of a classical group in the stable range is the scalars** (the natural
module is absolutely irreducible; used at `matrix:local-structural-input-its-construction` and, for the uniqueness of the
intertwiner, at `thm:large-component`): a matrix commuting with every element of a classical group
`T ≤ GL(a, K)` in natural coordinates in the stable range (`a ≥ 64`, Witt index `≥ 32`) is a
scalar matrix.

Proof. `T` contains root elements: transvections `x ↦ x + φ(x) v` (`SL`), symplectic
transvections `x ↦ x + B(v, x) v` (`Sp`), unitary transvections `x ↦ x + c h(v, x) v` along
isotropic `v` (`SU`) and Siegel transformations `x ↦ x + β(v, x) u - β(u, x) v` for orthogonal
singular `u, v` (`Ω`; they are commutators of two Siegel transformations,
`LCCent.sieg_mem_omega`). A matrix `C` commuting with a root element preserves its image, so `C`
preserves the lines `K v` for every vector (`SL`, `Sp`), every isotropic vector (`SU`) and every
singular vector (`Ω`, as the intersection of two preserved planes `K v + K u`, `K v + K w`).
These vectors span `K^a` and are linked through a totally isotropic or singular subspace, so they
share one eigenvalue (`LCCent.scalar_of_eig`). The paper uses the statement without proof ("the
natural module is absolutely irreducible"); see [Taylor92, Chs. 8–11] for the root elements. -/
theorem classical_centralizer_scalar {K : Type} [Field K] [Fintype K] {a : ℕ}
    {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup 64 32 T)
    {C : Matrix (Fin a) (Fin a) K}
    (hC : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K) * C = C * g) :
    ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K) := by
  obtain ⟨ha, h⟩ := hT
  rcases h with h | ⟨B, h1, h2, h3, -, h4⟩ | ⟨σ, h1, h2, B, h3, h4, ⟨U, hU, hU'⟩, h5⟩ |
    ⟨Q, h1, ⟨U, hU, hU'⟩, h2⟩
  · exact LCCent.sl_scalar h hC
  · exact LCCent.sp_scalar (by omega) h1 h2 h3 h4 hC
  · exact LCCent.su_scalar h1 h2 h3 h4 (by omega) hU' h5 hC
  · exact LCCent.omega_scalar h1 (by omega) hU' h2 hC

/-! ### Left and right inverses of a bijective rectangular matrix -/

section Inverse

variable {K : Type*} [Field K] {a a' : ℕ}

/-- A bijective `a' × a` matrix has a two-sided inverse. -/
theorem exists_inv_of_bijective {T : Matrix (Fin a') (Fin a) K}
    (hT : Function.Bijective (fun y => T *ᵥ y)) :
    ∃ S : Matrix (Fin a) (Fin a') K, T * S = 1 ∧ S * T = 1 := by
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin T) hT
  refine ⟨LinearMap.toMatrix' (e.symm : (Fin a' → K) →ₗ[K] (Fin a → K)), ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    refine LinearMap.ext fun y => ?_
    exact e.apply_symm_apply y
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    refine LinearMap.ext fun y => ?_
    exact e.symm_apply_apply y

end Inverse

/-! ### The abstract link -/

section Core

variable {G : Type} [Group G] {K K' : Type} [Field K] [Fintype K] [Field K'] [Fintype K']
  {a a' : ℕ}

/-- **Uniqueness of the intertwiner up to scalars.** -/
theorem link_unique (π₂ : G →* GL (Fin a') K') (h₂ : IsClassicalMatrixGroup 64 32 π₂.range)
    (ψ : G → Matrix (Fin a) (Fin a) K') {T T₁ : Matrix (Fin a') (Fin a) K'}
    (hT : Function.Bijective (fun y => T *ᵥ y))
    (hTψ : ∀ g, ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T = T * ψ g)
    (hT₁ : ∀ g, ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T₁ = T₁ * ψ g) :
    ∃ c : K', T₁ = c • T := by
  obtain ⟨S, hTS, hST⟩ := exists_inv_of_bijective hT
  have hψ : ∀ g, ψ g = S * (π₂ g : Matrix (Fin a') (Fin a') K') * T := fun g => by
    rw [Matrix.mul_assoc, hTψ, ← Matrix.mul_assoc, hST, Matrix.one_mul]
  obtain ⟨c, hc⟩ := classical_centralizer_scalar h₂ (C := T₁ * S) (by
    rintro _ ⟨g, rfl⟩
    rw [← Matrix.mul_assoc, hT₁, hψ, Matrix.mul_assoc, Matrix.mul_assoc, hTS, Matrix.mul_one,
      ← Matrix.mul_assoc])
  refine ⟨c, ?_⟩
  calc T₁ = T₁ * S * T := by rw [Matrix.mul_assoc, hST, Matrix.mul_one]
    _ = c • T := by rw [hc, Matrix.smul_mul, Matrix.one_mul]

omit [Fintype K'] in
/-- A matrix `M` with `M y` injective in `y` is not zero when its domain is not trivial. -/
theorem smul_cancel_of_injective {M : Matrix (Fin a') (Fin a) K'} (ha : 0 < a)
    (hM : Function.Injective (fun y => M *ᵥ y)) {c c' : K'} (h : c • M = c' • M) : c = c' := by
  by_contra hne
  have h0 : (c - c') • M = 0 := by rw [sub_smul, h, sub_self]
  have hM0 : M = 0 := by
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hne
    · exact h1
  have := @hM (Pi.single ⟨0, ha⟩ 1) 0 (by simp [hM0])
  have := congrFun this ⟨0, ha⟩
  simp at this

/-- **The diagonal link, abstractly** (`thm:large-component`). Let `π₁ : G → GL(a, K)` and
`π₂ : G → GL(a', K')` have classical images in the stable range, with the same central kernels,
and let `G` be perfect modulo a subgroup `N` on which `π₁` and `π₂` are trivial. Then there are a
field isomorphism `σ`, the natural/dual alternative and a bijective `T` with
`π₂(g) T = T φ(π₁(g))` for every `g`.

Proof: [Ste60] with [KL90] (`Cited.steinberg60_iso_semilinear`) gives this up to scalars
`c(g)`. The scalars are unique and multiplicative, so `c` is a homomorphism `G → K'^×`; it is
trivial on `N` and on commutators, hence trivial (`thm:large-component`). -/
theorem link_core (π₁ : G →* GL (Fin a) K) (π₂ : G →* GL (Fin a') K')
    (h₁ : IsClassicalMatrixGroup 64 32 π₁.range) (h₂ : IsClassicalMatrixGroup 64 32 π₂.range)
    (hZ : ∀ g, (∀ h, π₁ g * π₁ h = π₁ h * π₁ g) ↔ (∀ h, π₂ g * π₂ h = π₂ h * π₂ g))
    (N : Subgroup G) (hperf : commutator G ⊔ N = ⊤) (hN₁ : ∀ g ∈ N, π₁ g = 1)
    (hN₂ : ∀ g ∈ N, π₂ g = 1) :
    ∃ (σ : K ≃+* K') (dual : Bool) (T : Matrix (Fin a') (Fin a) K'),
      Function.Bijective (fun y => T *ᵥ y) ∧
      ∀ g, ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
        T * ((twistHom (σ : K →+* K') dual (π₁ g) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') := by
  obtain ⟨σ, dual, T, hT, hc⟩ := Cited.steinberg60_iso_semilinear G K K' a a' π₁ π₂
    (isClassicalMatrixGroup_mono (Nat.zero_le _) h₁) (isClassicalMatrixGroup_mono (Nat.zero_le _) h₂)
    hZ
  refine ⟨σ, dual, T, hT, ?_⟩
  set φ : G →* GL (Fin a) K' := (twistHom (σ : K →+* K') dual).comp π₁ with hφ
  have hc' : ∀ g, ∃ c : K', ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
      c • (T * ((φ g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) := fun g => by
    obtain ⟨c, h⟩ := hc g
    refine ⟨c, ?_⟩
    rw [h, hφ, MonoidHom.comp_apply, twistHom_val]
    rfl
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h₁.1
  -- `T φ(g)` is injective
  have hinj : ∀ g, Function.Injective
      (fun y => (T * ((φ g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) *ᵥ y) := by
    intro g y z h
    simp only [← Matrix.mulVec_mulVec] at h
    have h' := hT.1 h
    have := congrArg (fun v => (((φ g)⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') *ᵥ v) h'
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
    exact this
  -- the scalars
  choose c hcg using hc'
  have hc_unique : ∀ g (c' : K'), ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
      c' • (T * ((φ g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) → c' = c g := fun g c' h =>
    smul_cancel_of_injective ha (hinj g) (h.symm.trans (hcg g))
  have hc_mul : ∀ g h, c (g * h) = c g * c h := by
    intro g h
    symm
    refine hc_unique (g * h) _ ?_
    rw [map_mul, Units.val_mul, Matrix.mul_assoc, hcg h, Matrix.mul_smul, ← Matrix.mul_assoc,
      hcg g, map_mul, Units.val_mul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm]
  have hc_one : c 1 = 1 := by
    symm
    refine hc_unique 1 1 ?_
    simp
  have hc_unit : ∀ g, c g * c g⁻¹ = 1 := fun g => by rw [← hc_mul, mul_inv_cancel, hc_one]
  let χ : G →* K'ˣ :=
    { toFun := fun g => ⟨c g, c g⁻¹, hc_unit g, by rw [mul_comm]; exact hc_unit g⟩
      map_one' := Units.ext hc_one
      map_mul' := fun g h => Units.ext (hc_mul g h) }
  have hχN : N ≤ χ.ker := fun g hg => by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show c g = 1
    symm
    refine hc_unique g 1 ?_
    rw [hφ, MonoidHom.comp_apply, hN₁ g hg, hN₂ g hg, map_one]
    simp
  have hχ : χ.ker = ⊤ := top_le_iff.1 (hperf ▸ sup_le (Group.Abelianization.commutator_le_ker χ) hχN)
  intro g
  have hg : χ g = 1 := (MonoidHom.mem_ker).1 (hχ ▸ Subgroup.mem_top g)
  have h1 : c g = 1 := congrArg Units.val hg
  have := hcg g
  rw [h1, one_smul] at this
  rw [this]
  rfl

end Core

end GroupIso.MatrixGroup.LCLink
