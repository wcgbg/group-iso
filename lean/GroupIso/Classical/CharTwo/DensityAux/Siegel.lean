import GroupIso.Classical.CharTwo.OrthH1

/-!
# Siegel transformations (helpers for `family:orthogonal-density`)

Helpers for the proofs of `siegel_subset_closure_unipRad` and `wittCochar_radical_curves`
(`GroupIso/Classical/CharTwo/Density.lean`, `family:orthogonal-density`). For a quadratic form `Q` on
`L^n` with polar form `β`, a singular vector `u` and `v ∈ ⟨u⟩^⊥`, the Siegel transformation
([Taylor92, (11.17)], `Cited.siegelSet`) is
`ρ_{u,v}(x) = x + β(x, v) u - β(x, u) v - Q(v) β(x, u) u` (`siegLin`). The predicate
`IsSieg Q u v g` says that the invertible matrix `g` acts as `ρ_{u,v}`.

* `isSieg_exists`, `isSieg_unique`: `ρ_{u,v}` is an invertible matrix, determined by its action.
* `IsSieg.mul`: `ρ_{u,v} ρ_{u,w} = ρ_{u,v+w}` [Taylor92, Thm 11.19 (ii)]; `IsSieg.inv`.
* `IsSieg.smul_left`: `ρ_{cu,v} = ρ_{u,cv}`; `isSieg_self`: `ρ_{u,cu} = 1`.
* `IsSieg.conj`: `g ρ_{u,v} g⁻¹ = ρ_{gu,gv}` for an isometry `g` [Taylor92, Thm 11.19 (iii)].
* `IsSieg.mem_oG`: Siegel transformations are isometries.

All proved; nothing here depends on the characteristic.
-/

namespace GroupIso.Classical.P6bC2Dens

open Matrix

variable {L : Type} [Field L] {n : ℕ} (Q : QuadraticForm L (Fin n → L))

/-- The Siegel transformation `ρ_{u,v}(x) = x + β(x, v) u - β(x, u) v - Q(v) β(x, u) u`
([Taylor92, (11.17)]), as a linear map. -/
def siegLin (u v : Fin n → L) : (Fin n → L) →ₗ[L] (Fin n → L) where
  toFun x := x + QuadraticMap.polar Q x v • u - QuadraticMap.polar Q x u • v -
    (Q v * QuadraticMap.polar Q x u) • u
  map_add' x y := by
    simp only [QuadraticMap.polar_add_left, add_smul, mul_add]
    abel
  map_smul' c x := by
    simp only [QuadraticMap.polar_smul_left, smul_eq_mul, RingHom.id_apply, smul_add, smul_sub,
      smul_smul]
    congr 2
    ring_nf

theorem siegLin_apply (u v x : Fin n → L) :
    siegLin Q u v x = x + QuadraticMap.polar Q x v • u - QuadraticMap.polar Q x u • v -
      (Q v * QuadraticMap.polar Q x u) • u := rfl

/-- The invertible matrix `g` acts as the Siegel transformation `ρ_{u,v}`. -/
def IsSieg (u v : Fin n → L) (g : GL (Fin n) L) : Prop :=
  ∀ x, (g : Matrix (Fin n) (Fin n) L) *ᵥ x = siegLin Q u v x

variable {Q}

theorem mat_ext_mulVec' {M N : Matrix (Fin n) (Fin n) L} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem gl_ext_mulVec {g h : GL (Fin n) L}
    (hgh : ∀ x, (g : Matrix (Fin n) (Fin n) L) *ᵥ x = (h : Matrix (Fin n) (Fin n) L) *ᵥ x) :
    g = h :=
  Units.ext (mat_ext_mulVec' hgh)

theorem isSieg_unique {u v : Fin n → L} {g h : GL (Fin n) L} (hg : IsSieg Q u v g)
    (hh : IsSieg Q u v h) : g = h :=
  gl_ext_mulVec fun x => by rw [hg, hh]

theorem polar_self_eq_zero {u : Fin n → L} (hu : Q u = 0) : QuadraticMap.polar Q u u = 0 := by
  rw [QuadraticMap.polar_self, hu, smul_zero]

/-- `ρ_{u,v} ρ_{u,w} = ρ_{u,v+w}` for `u` singular and `v, w ∈ ⟨u⟩^⊥`, as linear maps. -/
theorem siegLin_comp {u v w : Fin n → L} (hu : Q u = 0) (huv : QuadraticMap.polar Q u v = 0)
    (huw : QuadraticMap.polar Q u w = 0) (x : Fin n → L) :
    siegLin Q u v (siegLin Q u w x) = siegLin Q u (v + w) x := by
  have hwu : QuadraticMap.polar Q w u = 0 := by rw [QuadraticMap.polar_comm, huw]
  have huu := polar_self_eq_zero hu
  have hvw : QuadraticMap.polar Q w v = QuadraticMap.polar Q v w := QuadraticMap.polar_comm _ _ _
  simp only [siegLin_apply, QuadraticMap.polar_add_left, QuadraticMap.polar_sub_left,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_add_right, smul_eq_mul, hwu, huu, hvw,
    huv, QuadraticMap.map_add Q v w]
  module

theorem siegLin_zero_right (u x : Fin n → L) : siegLin Q u 0 x = x := by
  simp [siegLin_apply]

theorem siegLin_self_smul {u : Fin n → L} (hu : Q u = 0) (c : L) (x : Fin n → L) :
    siegLin Q u (c • u) x = x := by
  simp only [siegLin_apply, QuadraticMap.polar_smul_right, QuadraticMap.map_smul, hu, smul_eq_mul,
    mul_zero, zero_mul, zero_smul, sub_zero, smul_smul]
  module

theorem siegLin_smul_left (c : L) (u v x : Fin n → L) :
    siegLin Q (c • u) v x = siegLin Q u (c • v) x := by
  simp only [siegLin_apply, QuadraticMap.polar_smul_right, QuadraticMap.map_smul, smul_eq_mul,
    smul_smul]
  module

/-- The Siegel transformation exists as an invertible matrix. -/
theorem isSieg_exists {u v : Fin n → L} (hu : Q u = 0) (huv : QuadraticMap.polar Q u v = 0) :
    ∃ g, IsSieg Q u v g := by
  have hun : QuadraticMap.polar Q u (-v) = 0 := by
    rw [QuadraticMap.polar_neg_right, huv, neg_zero]
  let M := LinearMap.toMatrix' (siegLin Q u v)
  let N := LinearMap.toMatrix' (siegLin Q u (-v))
  have hM : ∀ x, M *ᵥ x = siegLin Q u v x := fun x => LinearMap.toMatrix'_mulVec _ x
  have hN : ∀ x, N *ᵥ x = siegLin Q u (-v) x := fun x => LinearMap.toMatrix'_mulVec _ x
  have h1 : M * N = 1 := mat_ext_mulVec' fun x => by
    rw [← Matrix.mulVec_mulVec, hN, hM, siegLin_comp hu huv hun, add_neg_cancel,
      siegLin_zero_right, Matrix.one_mulVec]
  have h2 : N * M = 1 := mat_ext_mulVec' fun x => by
    rw [← Matrix.mulVec_mulVec, hN, hM, siegLin_comp hu hun huv, neg_add_cancel,
      siegLin_zero_right, Matrix.one_mulVec]
  exact ⟨⟨M, N, h1, h2⟩, hM⟩

theorem IsSieg.mul {u v w : Fin n → L} {g h : GL (Fin n) L} (hg : IsSieg Q u v g)
    (hh : IsSieg Q u w h) (hu : Q u = 0) (huv : QuadraticMap.polar Q u v = 0)
    (huw : QuadraticMap.polar Q u w = 0) : IsSieg Q u (v + w) (g * h) := fun x => by
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, hh, hg, siegLin_comp hu huv huw]

theorem isSieg_one {u : Fin n → L} (hu : Q u = 0) (c : L) : IsSieg Q u (c • u) 1 := fun x => by
  rw [Units.val_one, Matrix.one_mulVec, siegLin_self_smul hu]

theorem isSieg_zero (u : Fin n → L) : IsSieg Q u 0 1 := fun x => by
  rw [Units.val_one, Matrix.one_mulVec, siegLin_zero_right]

theorem IsSieg.inv {u v : Fin n → L} {g : GL (Fin n) L} (hg : IsSieg Q u v g) (hu : Q u = 0)
    (huv : QuadraticMap.polar Q u v = 0) : IsSieg Q u (-v) g⁻¹ := by
  have hun : QuadraticMap.polar Q u (-v) = 0 := by
    rw [QuadraticMap.polar_neg_right, huv, neg_zero]
  obtain ⟨h, hh⟩ := isSieg_exists hu hun
  have hgh : g * h = 1 := isSieg_unique (by simpa using hg.mul hh hu huv hun) (isSieg_zero u)
  rwa [eq_inv_of_mul_eq_one_right hgh] at hh

theorem IsSieg.smul_left {u v : Fin n → L} {g : GL (Fin n) L} (c : L) :
    IsSieg Q (c • u) v g ↔ IsSieg Q u (c • v) g := by
  simp only [IsSieg, siegLin_smul_left]

/-- Isometries preserve the polar form. -/
theorem polar_mulVec_of_mem_oG {g : GL (Fin n) L} (hg : g ∈ oG Q) (x y : Fin n → L) :
    QuadraticMap.polar Q ((g : Matrix (Fin n) (Fin n) L) *ᵥ x)
      ((g : Matrix (Fin n) (Fin n) L) *ᵥ y) = QuadraticMap.polar Q x y := by
  simp only [QuadraticMap.polar, ← Matrix.mulVec_add]
  rw [hg, hg, hg]

/-- `g ρ_{u,v} g⁻¹ = ρ_{gu, gv}` for an isometry `g` [Taylor92, Thm 11.19 (iii)]. -/
theorem IsSieg.conj {u v : Fin n → L} {g k : GL (Fin n) L} (hg : IsSieg Q u v g)
    (hk : k ∈ oG Q) :
    IsSieg Q ((k : Matrix (Fin n) (Fin n) L) *ᵥ u) ((k : Matrix (Fin n) (Fin n) L) *ᵥ v)
      (k * g * k⁻¹) := by
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, x = (k : Matrix (Fin n) (Fin n) L) *ᵥ y :=
    ⟨((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) *ᵥ x, by
      simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]⟩
  have hy : ((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) *ᵥ
      ((k : Matrix (Fin n) (Fin n) L) *ᵥ y) = y := by
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, hg,
    siegLin_apply, siegLin_apply, polar_mulVec_of_mem_oG hk, polar_mulVec_of_mem_oG hk,
    hk v]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

/-- Siegel transformations are isometries. -/
theorem IsSieg.mem_oG {u v : Fin n → L} {g : GL (Fin n) L} (hg : IsSieg Q u v g) (hu : Q u = 0)
    (huv : QuadraticMap.polar Q u v = 0) : g ∈ oG Q := by
  intro x
  rw [hg, siegLin_apply]
  have e : x + QuadraticMap.polar Q x v • u - QuadraticMap.polar Q x u • v -
      (Q v * QuadraticMap.polar Q x u) • u = x + ((QuadraticMap.polar Q x v -
        Q v * QuadraticMap.polar Q x u) • u + (-QuadraticMap.polar Q x u) • v) := by module
  rw [e, QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul,
    QuadraticMap.map_smul, QuadraticMap.polar_add_right]
  simp only [QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left, hu, huv, smul_eq_mul]
  ring

/-- A Siegel transformation lies in `Cited.siegelSet`. -/
theorem IsSieg.mem_siegelSet {u v : Fin n → L} {g : GL (Fin n) L} (hg : IsSieg Q u v g)
    (hu : Q u = 0) (huv : QuadraticMap.polar Q u v = 0) : g ∈ Cited.siegelSet Q :=
  ⟨u, v, hu, huv, hg⟩

theorem isSieg_of_mem_siegelSet {g : GL (Fin n) L} (hg : g ∈ Cited.siegelSet Q) :
    ∃ u v, Q u = 0 ∧ QuadraticMap.polar Q u v = 0 ∧ IsSieg Q u v g := hg

end GroupIso.Classical.P6bC2Dens
