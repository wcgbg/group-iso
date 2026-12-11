import GroupIso.Classical.F3ReprRed.FullFp
import GroupIso.Classical.F3ReprRed.Dual

/-!
# The full groups on the basic modules of a target model

A basic module of a target model (`ReprRedInst.BasicOK`) is the natural module `V_i` or its dual,
identified with `L^a` by `F_p`-linear coordinates `ξ`. The containing full group of the factor
(`FullFp I i`) acts on it by the same formula as `D`, transported through `ξ`: the matrix
`transportMat ξ M` of `u ↦ ξ (M ξ⁻¹ u)` with `M = h` or `M = h^{-T}`. This file proves that the
transported action of `FullFp` is `L`-linear (`transport_spec`), extends the action of `D`
(`transport_nat`), and fixes every `D`-fixed vector of a tensor product of two basic modules
(`fixed_full`, from `hom_full` and the dual coordinates `exists_dualCoord`).
-/

namespace GroupIso.F3ReprRed

open GroupIso.Classical Matrix

noncomputable section

/-- The matrix of `u ↦ ξ (M ξ⁻¹ u)` (columns: images of the unit vectors). -/
def transportMat {P d a : ℕ} {L : Type*} [Semiring L] (ξ : (Fin d → ZMod P) → Fin a → L)
    (M : Matrix (Fin d) (Fin d) (ZMod P)) : Matrix (Fin a) (Fin a) L :=
  Matrix.of fun x y => ξ (M *ᵥ Function.invFun ξ (Pi.single y 1)) x

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- An `F_p`-linear map commuting with `D` on `V_i^{(δ)}`, as an additive map. -/
theorem comm_matrix {d : ℕ} (m : (Fin d → ZMod I.p) →+ (Fin d → ZMod I.p)) :
    ∃ C : Matrix (Fin d) (Fin d) (ZMod I.p), ∀ v, C *ᵥ v = m v :=
  ⟨LinearMap.toMatrix' (m.toZModLinearMap I.p), fun v => by
    rw [LinearMap.toMatrix'_mulVec]; rfl⟩

/-- **The transported action of the full group is `L`-linear** (`K_i`-linearity of `FullFp`):
if `ξ` carries `tdF δ (natGL i g)` to `ρ g`, then for `h ∈ ∏ FullFp`, `ξ (h^{(δ)} v)` is
`transportMat ξ h^{(δ)}` applied to `ξ v`. -/
theorem transport_spec (hI : I.Valid) {i : ℕ} (hi : i < I.t) (δ : Bool) {L : Type*} [Field L]
    {a : ℕ} (ξ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L)) (hξ : Function.Bijective ξ)
    (ρ : I.grp →* GL (Fin a) L)
    (hρ : ∀ g v, ξ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ g).1 *ᵥ ξ v)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) (v : Fin (I.d i) → ZMod I.p) :
    ξ ((tdF δ (h i)).1 *ᵥ v) = transportMat ξ (tdF δ (h i)).1 *ᵥ ξ v := by
  set M := (tdF δ (h i)).1
  have hinv : ∀ u, ξ (Function.invFun ξ u) = u := Function.rightInverse_invFun hξ.2
  have hinv' : ∀ v, Function.invFun ξ (ξ v) = v := Function.leftInverse_invFun hξ.1
  -- multiplication by `c ∈ L`, read on `V_i^{(δ)}`, commutes with `M`
  have hc : ∀ (c : L) (v : Fin (I.d i) → ZMod I.p),
      Function.invFun ξ (c • ξ (M *ᵥ v)) = M *ᵥ Function.invFun ξ (c • ξ v) := by
    intro c
    let m : (Fin (I.d i) → ZMod I.p) →+ (Fin (I.d i) → ZMod I.p) :=
      { toFun := fun v => Function.invFun ξ (c • ξ v)
        map_zero' := hξ.1 (by rw [hinv, map_zero, smul_zero])
        map_add' := fun v w => hξ.1 (by rw [hinv, map_add, map_add, hinv, hinv, smul_add]) }
    obtain ⟨C, hC⟩ := comm_matrix I m
    have hcomm := hom_full I hI hi hi δ δ C (fun g => mat_ext_mulVec fun v => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC, hC]
      apply hξ.1
      change ξ (Function.invFun ξ (c • ξ _)) = ξ (_ *ᵥ Function.invFun ξ (c • ξ v))
      rw [hinv, hρ, hρ, hinv, Matrix.mulVec_smul]) h hh
    intro v
    have := congrArg (fun X => X *ᵥ v) hcomm
    simp only [← Matrix.mulVec_mulVec, hC] at this
    exact this
  -- the transported map is additive and `L`-homogeneous
  let T : (Fin a → L) →+ (Fin a → L) :=
    { toFun := fun u => ξ (M *ᵥ Function.invFun ξ u)
      map_zero' := by
        rw [show Function.invFun ξ 0 = 0 from hξ.1 (by rw [hinv, map_zero]), mulVec_zero, map_zero]
      map_add' := fun u w => by
        rw [show Function.invFun ξ (u + w) = Function.invFun ξ u + Function.invFun ξ w from
          hξ.1 (by rw [hinv, map_add, hinv, hinv]), mulVec_add, map_add] }
  have hT : ∀ (c : L) u, T (c • u) = c • T u := by
    intro c u
    change ξ (M *ᵥ Function.invFun ξ (c • u)) = c • ξ (M *ᵥ Function.invFun ξ u)
    conv_lhs => rw [← hinv u]
    rw [← hc, hinv]
  have hTmat : ∀ u, T u = transportMat ξ M *ᵥ u := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    funext x
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, transportMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (u y) = u y • Pi.single y (1 : L) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], hT, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [← hTmat]
  change _ = ξ (M *ᵥ Function.invFun ξ (ξ v))
  rw [hinv']

/-- **On `D` the transported action is the action of the model.** -/
theorem transport_nat {i : ℕ} (δ : Bool) {L : Type*} [Field L] {a : ℕ}
    (ξ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L)) (hξ : Function.Bijective ξ)
    (ρ : I.grp →* GL (Fin a) L)
    (hρ : ∀ g v, ξ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ g).1 *ᵥ ξ v) (g : I.grp) :
    transportMat ξ (tdF δ (I.natGL i g)).1 = (ρ g).1 := by
  ext x y
  simp only [transportMat, Matrix.of_apply]
  rw [hρ, Function.rightInverse_invFun hξ.2, mulVec_single]
  simp

/-- The transported matrices compose. -/
theorem transport_mul {i : ℕ} (hI : I.Valid) (hi : i < I.t) (δ : Bool) {L : Type*} [Field L]
    {a : ℕ} (ξ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L)) (hξ : Function.Bijective ξ)
    (ρ : I.grp →* GL (Fin a) L)
    (hρ : ∀ g v, ξ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ g).1 *ᵥ ξ v)
    (h h' : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j)
    (hh' : ∀ j, h' j ∈ FullFp I j) :
    transportMat ξ (tdF δ ((h * h') i)).1 =
      transportMat ξ (tdF δ (h i)).1 * transportMat ξ (tdF δ (h' i)).1 := by
  have hmul : ∀ j, (h * h') j ∈ FullFp I j := fun j => (FullFp I j).mul_mem (hh j) (hh' j)
  refine mat_ext_mulVec fun u => ?_
  obtain ⟨v, rfl⟩ := hξ.2 u
  rw [← transport_spec I hI hi δ ξ hξ ρ hρ _ hmul, ← Matrix.mulVec_mulVec,
    ← transport_spec I hI hi δ ξ hξ ρ hρ _ hh', ← transport_spec I hI hi δ ξ hξ ρ hρ _ hh,
    Matrix.mulVec_mulVec, Pi.mul_apply, map_mul, Units.val_mul]

/-- A `D`-fixed vector of a basic module `V_i^{(δ)}` (in coordinates `ξ`) is zero; hence a matrix
`A` with `ρ(g) A = A` for all `g` vanishes. -/
theorem fixed_left_zero (hI : I.Valid) {i : ℕ} (hi : i < I.t) (δ : Bool) {L : Type*} [Field L]
    {a b : ℕ} (ξ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L)) (hξ : Function.Bijective ξ)
    (ρ : I.grp →* GL (Fin a) L)
    (hρ : ∀ g v, ξ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ g).1 *ᵥ ξ v)
    (A : Matrix (Fin a) (Fin b) L) (hA : ∀ g, (ρ g).1 * A = A) : A = 0 := by
  ext x y
  set u : Fin a → L := fun x => A x y
  have hu : ∀ g, (ρ g).1 *ᵥ u = u := fun g => by
    funext x
    have := congrFun (congrFun (hA g) x) y
    rw [Matrix.mul_apply] at this
    show ((ρ g).1 *ᵥ u) x = A x y
    rw [← this]
    rfl
  have hv := fixed_zero I hI hi δ (Function.invFun ξ u) fun g => hξ.1 (by
    rw [hρ, Function.rightInverse_invFun hξ.2, hu])
  have : u = 0 := by
    rw [← Function.rightInverse_invFun hξ.2 u, hv, map_zero]
  exact congrFun this x

/-- **`D`-fixed tensors of two basic modules are fixed by the full groups** (`family:representation-reduction`): if `ρ₁(g) A ρ₂(g)ᵀ = A` for all `g ∈ D`, where `ρ₁`, `ρ₂` are the actions on
`V_i^{(δ)}`, `V_k^{(ε)}` in coordinates `ξ₁`, `ξ₂` over the same finite field `L`, then
`X A Yᵀ = A` for the transported actions `X`, `Y` of every `h ∈ ∏ FullFp`. The matrix `A` is read
as a `D`-map from the `L`-dual of `V_k^{(ε)}` to `V_i^{(δ)}`; through the dual coordinates it is an
`F_p`-intertwiner `V_k^{(!ε)} → V_i^{(δ)}`, to which `hom_full` applies. -/
theorem fixed_full (hI : I.Valid) {i k : ℕ} (hi : i < I.t) (hk : k < I.t) (δ ε : Bool)
    {L : Type*} [Field L] [Finite L] [CharP L I.p] {a b : ℕ}
    (ξ₁ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L)) (hξ₁ : Function.Bijective ξ₁)
    (ρ₁ : I.grp →* GL (Fin a) L)
    (hρ₁ : ∀ g v, ξ₁ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ₁ g).1 *ᵥ ξ₁ v)
    (ξ₂ : (Fin (I.d k) → ZMod I.p) →+ (Fin b → L)) (hξ₂ : Function.Bijective ξ₂)
    (ρ₂ : I.grp →* GL (Fin b) L)
    (hρ₂ : ∀ g v, ξ₂ ((tdF ε (I.natGL k g)).1 *ᵥ v) = (ρ₂ g).1 *ᵥ ξ₂ v)
    (A : Matrix (Fin a) (Fin b) L) (hA : ∀ g, (ρ₁ g).1 * A * (ρ₂ g).1ᵀ = A)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    transportMat ξ₁ (tdF δ (h i)).1 * A * (transportMat ξ₂ (tdF ε (h k)).1)ᵀ = A := by
  obtain ⟨ξ', hξ's, hξ'⟩ := exists_dualCoord ξ₂ hξ₂
  have hinv₁ : ∀ u, ξ₁ (Function.invFun ξ₁ u) = u := Function.rightInverse_invFun hξ₁.2
  have hinv₁' : ∀ v, Function.invFun ξ₁ (ξ₁ v) = v := Function.leftInverse_invFun hξ₁.1
  -- the intertwiner `w ↦ ξ₁⁻¹ (A ξ'(w))`
  let m : (Fin (I.d k) → ZMod I.p) →+ (Fin (I.d i) → ZMod I.p) :=
    { toFun := fun w => Function.invFun ξ₁ (A *ᵥ ξ' w)
      map_zero' := hξ₁.1 (by rw [hinv₁, map_zero, mulVec_zero, map_zero])
      map_add' := fun v w => hξ₁.1 (by rw [hinv₁, map_add, map_add, hinv₁, hinv₁, mulVec_add]) }
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin (I.d i)) (Fin (I.d k)) (ZMod I.p), ∀ w, C *ᵥ w = m w :=
    ⟨LinearMap.toMatrix' (m.toZModLinearMap I.p), fun w => by
      rw [LinearMap.toMatrix'_mulVec]; rfl⟩
  -- dual coordinates of an element acting through `ξ₂`
  have hdual : ∀ x : GL (Fin (I.d k)) (ZMod I.p), ∀ Y : Matrix (Fin b) (Fin b) L,
      (∀ v, ξ₂ ((tdF ε x).1 *ᵥ v) = Y *ᵥ ξ₂ v) →
        ∀ w, ξ' ((tdF (!ε) x⁻¹).1 *ᵥ w) = Yᵀ *ᵥ ξ' w := by
    intro x Y hY w
    rw [← tdF_transpose]
    exact hξ' _ _ hY w
  have hgi : ∀ g : I.grp, (ρ₂ g⁻¹).1ᵀ * (ρ₂ g).1ᵀ = 1 := fun g => by
    rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, Matrix.transpose_one]
  have hint := hom_full I hI hi hk δ (!ε) C (fun g => mat_ext_mulVec fun w => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC, hC]
    apply hξ₁.1
    change ξ₁ (Function.invFun ξ₁ (A *ᵥ ξ' _)) = ξ₁ (_ *ᵥ Function.invFun ξ₁ (A *ᵥ ξ' w))
    rw [hinv₁, hρ₁, hinv₁]
    have e := hdual (I.natGL k g⁻¹) (ρ₂ g⁻¹).1 (hρ₂ g⁻¹) w
    rw [map_inv (I.natGL k), inv_inv] at e
    rw [e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc A * (ρ₂ g⁻¹).1ᵀ = (ρ₁ g).1 * A * (ρ₂ g).1ᵀ * (ρ₂ g⁻¹).1ᵀ := by rw [hA g]
      _ = (ρ₁ g).1 * A := by rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul,
            ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.transpose_one,
            Matrix.mul_one]) h hh
  -- transported matrices of `h` and `h⁻¹` on the second side
  have hhi : ∀ j, (h⁻¹) j ∈ FullFp I j := fun j => (FullFp I j).inv_mem (hh j)
  set X := transportMat ξ₁ (tdF δ (h i)).1
  set Y := transportMat ξ₂ (tdF ε (h k)).1
  set Y' := transportMat ξ₂ (tdF ε ((h⁻¹) k)).1
  have hX := transport_spec I hI hi δ ξ₁ hξ₁ ρ₁ hρ₁ h hh
  have hY := transport_spec I hI hk ε ξ₂ hξ₂ ρ₂ hρ₂ h hh
  have hY' := transport_spec I hI hk ε ξ₂ hξ₂ ρ₂ hρ₂ h⁻¹ hhi
  have hYY' : Y * Y' = 1 := by
    refine mat_ext_mulVec fun u => ?_
    obtain ⟨v, rfl⟩ := hξ₂.2 u
    rw [← Matrix.mulVec_mulVec, ← hY', ← hY, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul,
      Pi.inv_apply, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec]
  -- `A Y'ᵀ = X A`
  have hAX : A * Y'ᵀ = X * A := by
    refine mat_ext_mulVec fun u => ?_
    obtain ⟨w, rfl⟩ := hξ's u
    have e1 := hdual ((h⁻¹) k) Y' hY' w
    rw [Pi.inv_apply, inv_inv] at e1
    have e2 := congrArg (fun Z => Z *ᵥ w) hint
    simp only [← Matrix.mulVec_mulVec, hC] at e2
    change Function.invFun ξ₁ (A *ᵥ ξ' _) = _ *ᵥ Function.invFun ξ₁ (A *ᵥ ξ' w) at e2
    have e3 := congrArg ξ₁ e2
    rw [hinv₁, hX, hinv₁, e1] at e3
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact e3
  calc X * A * Yᵀ = A * Y'ᵀ * Yᵀ := by rw [hAX]
    _ = A := by rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hYY', Matrix.transpose_one,
          Matrix.mul_one]

/-- The transported matrices of `h` and `h⁻¹` are inverse. -/
theorem transport_inv (hI : I.Valid) {i : ℕ} (hi : i < I.t) (δ : Bool) {L : Type*} [Field L]
    {a : ℕ} (ξ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L)) (hξ : Function.Bijective ξ)
    (ρ : I.grp →* GL (Fin a) L)
    (hρ : ∀ g v, ξ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ g).1 *ᵥ ξ v)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    transportMat ξ (tdF δ (h i)).1 * transportMat ξ (tdF δ ((h⁻¹) i)).1 = 1 := by
  have hhi : ∀ j, (h⁻¹) j ∈ FullFp I j := fun j => (FullFp I j).inv_mem (hh j)
  refine mat_ext_mulVec fun u => ?_
  obtain ⟨v, rfl⟩ := hξ.2 u
  rw [← Matrix.mulVec_mulVec, ← transport_spec I hI hi δ ξ hξ ρ hρ _ hhi,
    ← transport_spec I hI hi δ ξ hξ ρ hρ _ hh, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul,
    Pi.inv_apply, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec]

/-- **Invariant forms of a basic module are invariant under the full group**: if
`ρ(g)ᵀ J ρ(g) = J` with `J` invertible, then `Xᵀ J X = J` for the transported action `X` of every
`h ∈ ∏ FullFp` (apply `fixed_full` to `J⁻¹`). -/
theorem form_full (hI : I.Valid) {i : ℕ} (hi : i < I.t) (δ : Bool) {L : Type*} [Field L]
    [Finite L] [CharP L I.p] {a : ℕ} (ξ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L))
    (hξ : Function.Bijective ξ) (ρ : I.grp →* GL (Fin a) L)
    (hρ : ∀ g v, ξ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ g).1 *ᵥ ξ v)
    (J : Matrix (Fin a) (Fin a) L) (hJ : IsUnit J.det) (hJinv : ∀ g, (ρ g).1ᵀ * J * (ρ g).1 = J)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    (transportMat ξ (tdF δ (h i)).1)ᵀ * J * transportMat ξ (tdF δ (h i)).1 = J := by
  have hhi : ∀ j, (h⁻¹) j ∈ FullFp I j := fun j => (FullFp I j).inv_mem (hh j)
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
  have hJJ' : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ
  have hfix : ∀ g, (ρ g).1 * J⁻¹ * (ρ g).1ᵀ = J⁻¹ := by
    intro g
    have e1 : (ρ g).1 * (ρ g⁻¹).1 = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have e2 := hJinv g⁻¹
    calc (ρ g).1 * J⁻¹ * (ρ g).1ᵀ = (ρ g).1 * J⁻¹ * (ρ g).1ᵀ * ((ρ g⁻¹).1ᵀ * J * (ρ g⁻¹).1) *
          J⁻¹ := by rw [e2, Matrix.mul_assoc _ J, hJJ, Matrix.mul_one]
      _ = (ρ g).1 * J⁻¹ * ((ρ g⁻¹).1 * (ρ g).1)ᵀ * J * ((ρ g⁻¹).1 * J⁻¹) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = J⁻¹ := by
          rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
            Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc _ J⁻¹ J, hJJ', Matrix.mul_one,
            ← Matrix.mul_assoc, e1, Matrix.one_mul]
  set X := transportMat ξ (tdF δ (h i)).1
  set X' := transportMat ξ (tdF δ ((h⁻¹) i)).1
  have hXX' : X * X' = 1 := transport_inv I hI hi δ ξ hξ ρ hρ h hh
  have hX'X : X' * X = 1 := by
    have := transport_inv I hI hi δ ξ hξ ρ hρ h⁻¹ hhi
    rwa [inv_inv] at this
  have hf' := fixed_full I hI hi hi δ δ ξ hξ ρ hρ ξ hξ ρ hρ J⁻¹ hfix h⁻¹ hhi
  calc Xᵀ * J * X = Xᵀ * J * X * (X' * J⁻¹ * X'ᵀ) * J := by
        rw [hf', Matrix.mul_assoc _ J⁻¹ J, hJJ', Matrix.mul_one]
    _ = Xᵀ * J * (X * X') * J⁻¹ * X'ᵀ * J := by simp only [Matrix.mul_assoc]
    _ = (X' * X)ᵀ * J := by
        rw [hXX', Matrix.mul_one, Matrix.mul_assoc _ J J⁻¹, hJJ, Matrix.mul_one,
          Matrix.transpose_mul]
    _ = J := by rw [hX'X, Matrix.transpose_one, Matrix.one_mul]

/-- **Semilinear relations between basic modules persist** (the Hermitian summands): if
`ρ₂(g) = σ(ρ₁(g))` entrywise for a bijective ring endomorphism `σ` of `L`, the transported actions
of every `h ∈ ∏ FullFp` satisfy `Y = σ(X)`. -/
theorem sigma_full (hI : I.Valid) {i k : ℕ} (hi : i < I.t) (hk : k < I.t) (δ ε : Bool)
    {L : Type*} [Field L] {a : ℕ} (σ : L →+* L) (hσ : Function.Bijective σ)
    (ξ₁ : (Fin (I.d i) → ZMod I.p) →+ (Fin a → L)) (hξ₁ : Function.Bijective ξ₁)
    (ρ₁ : I.grp →* GL (Fin a) L)
    (hρ₁ : ∀ g v, ξ₁ ((tdF δ (I.natGL i g)).1 *ᵥ v) = (ρ₁ g).1 *ᵥ ξ₁ v)
    (ξ₂ : (Fin (I.d k) → ZMod I.p) →+ (Fin a → L)) (hξ₂ : Function.Bijective ξ₂)
    (ρ₂ : I.grp →* GL (Fin a) L)
    (hρ₂ : ∀ g v, ξ₂ ((tdF ε (I.natGL k g)).1 *ᵥ v) = (ρ₂ g).1 *ᵥ ξ₂ v)
    (hrel : ∀ g, (ρ₂ g).1 = (ρ₁ g).1.map σ)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    transportMat ξ₂ (tdF ε (h k)).1 = (transportMat ξ₁ (tdF δ (h i)).1).map σ := by
  have hinv₂ : ∀ u, ξ₂ (Function.invFun ξ₂ u) = u := Function.rightInverse_invFun hξ₂.2
  have hσv : ∀ (M : Matrix (Fin a) (Fin a) L) (u : Fin a → L),
      σ ∘ (M *ᵥ u) = M.map σ *ᵥ (σ ∘ u) := fun M u => funext fun x => RingHom.map_mulVec σ M u x
  let m : (Fin (I.d i) → ZMod I.p) →+ (Fin (I.d k) → ZMod I.p) :=
    { toFun := fun v => Function.invFun ξ₂ (σ ∘ ξ₁ v)
      map_zero' := hξ₂.1 (by rw [hinv₂, map_zero, map_zero]; funext x; simp)
      map_add' := fun v w => hξ₂.1 (by
        rw [hinv₂, map_add, map_add, hinv₂, hinv₂]; funext x; simp) }
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin (I.d k)) (Fin (I.d i)) (ZMod I.p), ∀ v, C *ᵥ v = m v :=
    ⟨LinearMap.toMatrix' (m.toZModLinearMap I.p), fun w => by
      rw [LinearMap.toMatrix'_mulVec]; rfl⟩
  have hint := hom_full I hI hk hi ε δ C (fun g => mat_ext_mulVec fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC, hC]
    apply hξ₂.1
    change ξ₂ (Function.invFun ξ₂ (σ ∘ ξ₁ _)) = ξ₂ (_ *ᵥ Function.invFun ξ₂ (σ ∘ ξ₁ v))
    rw [hinv₂, hρ₂, hinv₂, hρ₁, hσv, hrel]) h hh
  refine mat_ext_mulVec fun u => ?_
  obtain ⟨u', rfl⟩ : ∃ u', σ ∘ u' = u := ⟨fun x => (Function.invFun σ) (u x),
    funext fun x => Function.rightInverse_invFun hσ.2 (u x)⟩
  obtain ⟨v, rfl⟩ := hξ₁.2 u'
  have e := congrArg (fun Z => Z *ᵥ v) hint
  simp only [← Matrix.mulVec_mulVec, hC] at e
  change Function.invFun ξ₂ (σ ∘ ξ₁ _) = _ *ᵥ Function.invFun ξ₂ (σ ∘ ξ₁ v) at e
  have e2 := congrArg ξ₂ e
  rw [hinv₂, transport_spec I hI hk ε ξ₂ hξ₂ ρ₂ hρ₂ h hh, hinv₂,
    transport_spec I hI hi δ ξ₁ hξ₁ ρ₁ hρ₁ h hh, hσv] at e2
  exact e2.symm

end

end GroupIso.F3ReprRed
