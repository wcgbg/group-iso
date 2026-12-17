import GroupIso.MTC.Alg.W7.Math
import GroupIso.MTC.Alg.Layer

/-!
# One radical layer of the lifting: coordinates on the obstruction space

For a radical layer `Λ` of an algebra `A` with coordinates `ι : A ≃ₗ K^N`, and families `b1`, `b2`
of vectors with `span b2 = ι(ImS)` and `span b1 + span b2 = ι(KerS)`, independent together, the
coordinates `ℓ(z) = lam(ι z) ∈ K^e` identify `Q_i = KerS/ImS` with `K^e` (`eq:Qi_def`).
In them:

* `Lmat g`: the matrix of `L_g` (`lem:lifting-to-affine-transport`), with `ℓ(α-twist) = Lmat g · ℓ` (`ℓ_twist`),
  multiplicative on `H_i` (`Lmat_mul`); the translation part `ℓ(c(g))` is a cocycle
  (`ℓ_cR_mul`).
* `Cs U = {a : τ a ∈ U}` for subspaces `ImS ≤ U ≤ KerS`, `τ a = ι⁻¹(∑ a_k b1_k)`: the image of
  `U/ImS`. It is spanned by the coordinates of any spanning set of `U` (`span_image_ℓ`), strictly
  monotone (`Cs_lt`), all of `K^e` for `U = KerS` (`Cs_top`), of dimension `dim U - dim ImS`
  (`finrank_Cs`), and `Lmat g`-stable when `U` is stable under the twist by `g` (`Cs_invariant`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg Matrix

section Main

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (Λ : Layer K A) {N e c : ℕ}
  (ι : A ≃ₗ[K] (Fin N → K)) (b1 : Fin e → Fin N → K) (b2 : Fin c → Fin N → K)

/-- The hypotheses on the coordinate families. -/
structure CoordOK : Prop where
  indep : Indep b1 b2
  ulay : Ulay b1 b2 = Λ.Ker.map ι.toLinearMap
  wlay : Wlay b2 = Λ.Im.map ι.toLinearMap

/-- `a ↦ ∑ a_k b1_k`, linearly. -/
def vecL : (Fin e → K) →ₗ[K] (Fin N → K) where
  toFun a := Alg.vec b1 a
  map_add' a a' := by simp [Alg.vec, add_smul, Finset.sum_add_distrib]
  map_smul' t a := by simp [Alg.vec, mul_smul, Finset.smul_sum]

/-- `τ a = ι⁻¹(∑ a_k b1_k)`. -/
def τL : (Fin e → K) →ₗ[K] A := ι.symm.toLinearMap ∘ₗ vecL b1

/-- The coordinates `ℓ(z) = lam(ι z)`. -/
noncomputable def ℓ (z : A) : Fin e → K := lam b1 b2 (ι z)

/-- The matrix of `L_g` in the coordinates. -/
noncomputable def Lmat (g : Aˣ) : Matrix (Fin e) (Fin e) K :=
  Matrix.of fun r k => ℓ ι b1 b2 (Λ.twist g (τL ι b1 (Pi.single k 1))) r

/-- The coordinates of `U/ImS`: `{a : τ a ∈ U}`. -/
def Cs (U : Submodule K A) : Submodule K (Fin e → K) := U.comap (τL ι b1)

variable {Λ ι b1 b2} (C : CoordOK Λ ι b1 b2)
include C

theorem mem_Ulay_iff' {z : A} : ι z ∈ Ulay b1 b2 ↔ z ∈ Λ.Ker := by
  rw [C.ulay, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [show z = w from ι.injective hwz.symm]; exact hw
  · intro hz; exact ⟨z, hz, rfl⟩

theorem mem_Wlay_iff' {z : A} : ι z ∈ Wlay b2 ↔ z ∈ Λ.Im := by
  rw [C.wlay, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [show z = w from ι.injective hwz.symm]; exact hw
  · intro hz; exact ⟨z, hz, rfl⟩

theorem τ_mem (a : Fin e → K) : τL ι b1 a ∈ Λ.Ker := by
  rw [← mem_Ulay_iff' C]
  simp only [τL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, vecL, LinearMap.coe_mk]
  exact vec_mem a

theorem ℓ_τ (a : Fin e → K) : ℓ ι b1 b2 (τL ι b1 a) = a := by
  simp only [ℓ, τL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, vecL, LinearMap.coe_mk]
  exact lam_vec C.indep a

theorem sub_τ_ℓ_mem {z : A} (hz : z ∈ Λ.Ker) : z - τL ι b1 (ℓ ι b1 b2 z) ∈ Λ.Im := by
  rw [← mem_Wlay_iff' C]
  simp only [ℓ, τL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_sub,
    LinearEquiv.apply_symm_apply, vecL, LinearMap.coe_mk]
  exact sub_vec_lam_mem ((mem_Ulay_iff' C).2 hz)

theorem ℓ_eq_iff {z z' : A} (hz : z ∈ Λ.Ker) (hz' : z' ∈ Λ.Ker) :
    ℓ ι b1 b2 z = ℓ ι b1 b2 z' ↔ z - z' ∈ Λ.Im := by
  rw [ℓ, ℓ, lam_eq_iff C.indep ((mem_Ulay_iff' C).2 hz) ((mem_Ulay_iff' C).2 hz'), ← map_sub,
    mem_Wlay_iff' C]

theorem ℓ_add {z z' : A} (hz : z ∈ Λ.Ker) (hz' : z' ∈ Λ.Ker) :
    ℓ ι b1 b2 (z + z') = ℓ ι b1 b2 z + ℓ ι b1 b2 z' := by
  have h := sub_τ_ℓ_mem C hz
  have h' := sub_τ_ℓ_mem C hz'
  have hs : z + z' - τL ι b1 (ℓ ι b1 b2 z + ℓ ι b1 b2 z') ∈ Λ.Im := by
    rw [map_add]
    have : z + z' - (τL ι b1 (ℓ ι b1 b2 z) + τL ι b1 (ℓ ι b1 b2 z')) =
        (z - τL ι b1 (ℓ ι b1 b2 z)) + (z' - τL ι b1 (ℓ ι b1 b2 z')) := by abel
    rw [this]; exact Λ.Im.add_mem h h'
  rw [← ℓ_τ C (ℓ ι b1 b2 z + ℓ ι b1 b2 z')]
  exact (ℓ_eq_iff C (Λ.Ker.add_mem hz hz') (τ_mem C _)).2 hs

theorem ℓ_smul (t : K) {z : A} (hz : z ∈ Λ.Ker) : ℓ ι b1 b2 (t • z) = t • ℓ ι b1 b2 z := by
  have h := sub_τ_ℓ_mem C hz
  rw [← ℓ_τ C (t • ℓ ι b1 b2 z)]
  refine (ℓ_eq_iff C (Λ.Ker.smul_mem t hz) (τ_mem C _)).2 ?_
  rw [map_smul, ← smul_sub]
  exact Λ.Im.smul_mem t h

theorem ℓ_zero : ℓ ι b1 b2 (0 : A) = 0 := by
  have := ℓ_smul C 0 Λ.Ker.zero_mem (z := 0)
  simpa using this

theorem ℓ_eq_zero_iff {z : A} (hz : z ∈ Λ.Ker) : ℓ ι b1 b2 z = 0 ↔ z ∈ Λ.Im := by
  rw [← ℓ_zero C, ℓ_eq_iff C hz Λ.Ker.zero_mem, sub_zero]

theorem ℓ_sum {ι' : Type*} (s : Finset ι') (f : ι' → K) (z : ι' → A) (hz : ∀ i, z i ∈ Λ.Ker) :
    ℓ ι b1 b2 (∑ i ∈ s, f i • z i) = ∑ i ∈ s, f i • ℓ ι b1 b2 (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ℓ_zero C]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ℓ_add C (Λ.Ker.smul_mem _ (hz i)) (Submodule.sum_mem _ fun j _ => Λ.Ker.smul_mem _ (hz j)),
      ℓ_smul C _ (hz i), ih]

omit C in
theorem τ_eq_sum (a : Fin e → K) : τL ι b1 a = ∑ k, a k • τL ι b1 (Pi.single k 1) := by
  have h : a = ∑ k, a k • (Pi.single k 1 : Fin e → K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  simp only [map_smul]


/-- `ℓ((g⁻¹)^* z g⁻¹) = Lmat g · ℓ(z)` for `z ∈ KerS`. -/
theorem ℓ_twist {g : Aˣ} (hg : g ∈ Λ.H) {z : A} (hz : z ∈ Λ.Ker) :
    ℓ ι b1 b2 (Λ.twist g z) = Lmat Λ ι b1 b2 g *ᵥ ℓ ι b1 b2 z := by
  set a := ℓ ι b1 b2 z
  have h1 : Λ.twist g z - Λ.twist g (τL ι b1 a) ∈ Λ.Im := by
    rw [← map_sub]; exact Λ.twist_mem_Im hg (sub_τ_ℓ_mem C hz)
  rw [(ℓ_eq_iff C (Λ.twist_mem_Ker hg hz) (Λ.twist_mem_Ker hg (τ_mem C a))).2 h1, τ_eq_sum,
    map_sum]
  simp only [map_smul]
  rw [ℓ_sum C _ _ _ fun k => Λ.twist_mem_Ker hg (τ_mem C _)]
  funext r
  simp [Matrix.mulVec, dotProduct, Lmat, mul_comm]

theorem Lmat_one : Lmat Λ ι b1 b2 1 = 1 := by
  ext r k
  simp only [Lmat, Matrix.of_apply, Layer.twist_one, ℓ_τ C, Matrix.one_apply, Pi.single_apply]

theorem Lmat_mul {g k : Aˣ} (hg : g ∈ Λ.H) (hk : k ∈ Λ.H) :
    Lmat Λ ι b1 b2 (g * k) = Lmat Λ ι b1 b2 g * Lmat Λ ι b1 b2 k := by
  ext r j
  have h := ℓ_twist C hg (Λ.twist_mem_Ker hk (τ_mem C (Pi.single j 1)))
  simp only [Lmat, Matrix.of_apply, Layer.twist_mul]
  rw [h]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Lmat]

/-- The cocycle identity in the coordinates. -/
theorem ℓ_cR_mul {g k : Aˣ} (hg : g ∈ Λ.H) (hk : k ∈ Λ.H) :
    ℓ ι b1 b2 (Layer'.cR Λ (g * k)) =
      ℓ ι b1 b2 (Layer'.cR Λ g) + Lmat Λ ι b1 b2 g *ᵥ ℓ ι b1 b2 (Layer'.cR Λ k) := by
  rw [Layer'.cR_mul, ℓ_add C (Λ.twist_mem_Ker hg (Layer'.cR_mem_Ker hk)) (Layer'.cR_mem_Ker hg),
    ℓ_twist C hg (Layer'.cR_mem_Ker hk), add_comm]

/-! ### Subspaces between `ImS` and `KerS` -/


omit C in
theorem mem_Cs {U : Submodule K A} {a : Fin e → K} : a ∈ Cs ι b1 U ↔ τL ι b1 a ∈ U := Iff.rfl

theorem ℓ_mem_Cs {U : Submodule K A} (hIm : Λ.Im ≤ U) {z : A} (hz : z ∈ Λ.Ker) (hzU : z ∈ U) :
    ℓ ι b1 b2 z ∈ Cs ι b1 U := by
  have h := sub_τ_ℓ_mem C hz
  have : τL ι b1 (ℓ ι b1 b2 z) = z - (z - τL ι b1 (ℓ ι b1 b2 z)) := by abel
  rw [mem_Cs, this]
  exact U.sub_mem hzU (hIm h)

/-- `Cs U` is spanned by the coordinates of a spanning set of `U`. -/
theorem span_image_ℓ {U : Submodule K A} (hIm : Λ.Im ≤ U) (hUK : U ≤ Λ.Ker) {S : Set A}
    (hS : Submodule.span K S = U) : Submodule.span K (ℓ ι b1 b2 '' S) = Cs ι b1 U := by
  have hSU : S ⊆ U := hS ▸ Submodule.subset_span
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    exact ℓ_mem_Cs C hIm (hUK (hSU hz)) (hSU hz)
  · intro a ha
    have hτ : τL ι b1 a ∈ Submodule.span K S := hS ▸ ha
    rw [← ℓ_τ C a]
    -- `ℓ` is linear on `U`: induction on the span
    have key : ∀ z ∈ Submodule.span K S, ℓ ι b1 b2 z ∈ Submodule.span K (ℓ ι b1 b2 '' S) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
      | zero => rw [ℓ_zero C]; exact Submodule.zero_mem _
      | add z z' hz hz' ihz ihz' =>
        rw [ℓ_add C (hUK (hS ▸ hz)) (hUK (hS ▸ hz'))]
        exact Submodule.add_mem _ ihz ihz'
      | smul t z hz ihz =>
        rw [ℓ_smul C t (hUK (hS ▸ hz))]
        exact Submodule.smul_mem _ t ihz
    exact key _ hτ

theorem Cs_top : Cs ι b1 Λ.Ker = ⊤ := eq_top_iff.2 fun a _ => τ_mem C a

theorem Cs_lt {U U' : Submodule K A} (hIm : Λ.Im ≤ U) (hU' : U' ≤ Λ.Ker) (h : U < U') :
    Cs ι b1 U < Cs ι b1 U' := by
  refine lt_of_le_of_ne (Submodule.comap_mono h.le) fun he => ?_
  obtain ⟨z, hz, hzU⟩ := IsConcreteLE.exists_of_lt h
  have hm := ℓ_mem_Cs C (hIm.trans h.le) (hU' hz) hz
  rw [← he, mem_Cs] at hm
  apply hzU
  have := sub_τ_ℓ_mem C (hU' hz)
  have e2 : z = (z - τL ι b1 (ℓ ι b1 b2 z)) + τL ι b1 (ℓ ι b1 b2 z) := by abel
  rw [e2]
  exact U.add_mem (hIm this) hm

theorem τ_injective : Function.Injective (τL ι b1) := by
  intro a a' h
  rw [← ℓ_τ C a, ← ℓ_τ C a', h]

theorem Cs_invariant {U : Submodule K A} (hIm : Λ.Im ≤ U) {g : Aˣ}
    (hg : g ∈ Λ.H) (hU : ∀ z ∈ U, Λ.twist g z ∈ U) {a : Fin e → K} (ha : a ∈ Cs ι b1 U) :
    Lmat Λ ι b1 b2 g *ᵥ a ∈ Cs ι b1 U := by
  have h := ℓ_twist C hg (τ_mem C a)
  rw [ℓ_τ C] at h
  rw [← h]
  exact ℓ_mem_Cs C hIm (Λ.twist_mem_Ker hg (τ_mem C a)) (hU _ ha)

end Main

section Fin

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {Λ : Layer K A} {N e c : ℕ}
  {ι : A ≃ₗ[K] (Fin N → K)} {b1 : Fin e → Fin N → K} {b2 : Fin c → Fin N → K}
  (C : CoordOK Λ ι b1 b2)
include C

theorem finrank_Cs [FiniteDimensional K A] {U : Submodule K A} (hIm : Λ.Im ≤ U)
    (hUK : U ≤ Λ.Ker) :
    Module.finrank K ↥(Cs ι b1 U) + Module.finrank K ↥Λ.Im = Module.finrank K ↥U := by
  set V := (Cs ι b1 U).map (τL ι b1)
  have hV : Module.finrank K ↥V = Module.finrank K ↥(Cs ι b1 U) :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (τ_injective C) _).symm
  have hsup : V ⊔ Λ.Im = U := by
    apply le_antisymm
    · exact sup_le (Submodule.map_le_iff_le_comap.2 le_rfl) hIm
    · intro z hz
      refine Submodule.mem_sup.2 ⟨τL ι b1 (ℓ ι b1 b2 z),
        Submodule.mem_map_of_mem (ℓ_mem_Cs C hIm (hUK hz) hz), z - τL ι b1 (ℓ ι b1 b2 z),
        sub_τ_ℓ_mem C (hUK hz), by abel⟩
  have hinf : V ⊓ Λ.Im = ⊥ := by
    refine eq_bot_iff.2 fun z hz => ?_
    obtain ⟨⟨a, -, rfl⟩, hzI⟩ := hz
    have h0 := (ℓ_eq_zero_iff C (τ_mem C a)).2 hzI
    rw [ℓ_τ C] at h0
    rw [h0, map_zero]; exact Submodule.zero_mem _
  have := Submodule.finrank_sup_add_finrank_inf_eq V Λ.Im
  rw [hsup, hinf, finrank_bot, add_zero, hV] at this
  exact this.symm

end Fin

end GroupIso.W7MTC
