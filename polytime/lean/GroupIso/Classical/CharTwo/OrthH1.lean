import GroupIso.Classical.CharTwo.QuadCoords
import GroupIso.Classical.CharTwo.OrthH1.Sylow

/-!
# Characteristic two (Appendix C.4): part OrthH1

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

Step P6 (second wave, key `C2OrthH1`, 2026-11-22): the three steps of `family:orthogonal-h1`
(`family:first-cohomology-characteristic-two`) are proved: `omegaStab_index_odd` (with the cited axiom
`Cited.taylor92_witt_extension` only), `omegaStab_h1_split` and `omegaStab_h1_nonsplit` (no cited
axiom), the latter two through the assembly `omegaStab_h1_of_dim`. The helpers are in
`OrthH1/*.lean` (namespace `GroupIso.Classical.P6bC2OrthH1`): additive equivariant maps
(`Alt`), the Levi factor (`Levi`), the radical (`Radical`), the cohomology of a subgroup with the
structure of the parabolic (`Core`), standard coordinates and the stabilizer (`Std`, `Coords`), the
Dickson parity and the kernel on `Z` (`Index`), and the Sylow argument (`Sylow`).
Hence `family_orthogonal_h1` is proved; it depends on the cited axioms behind `family:finite-gl`
(i) and `family:trivial-h2` (`ffss99_gl_h1_short`, `putman23_sl_stabilization_injective`,
`steinberg81_derived_perfect_centralExt_split`) and on `taylor92_witt_extension`.
-/

namespace GroupIso.Classical

open Matrix

/-! ## `family:orthogonal-h1`: odd-index restriction to the parabolic -/
section Restrict

variable {k G W : Type*} [Field k] [Group G] [Finite G] [AddCommGroup W] [Module k W]

/-- Restriction to a subgroup of index invertible in `k` is injective on `H^1`. -/
theorem h1Zero_of_subgroup_index (ρ : Representation k G W) (S : Subgroup G) (hS : (S.index : k) ≠ 0)
    (h : H1Zero (ρ.comp S.subtype)) : H1Zero ρ := by
  classical
  rw [h1Zero_iff] at h ⊢
  intro c hc
  have : Fintype (G ⧸ S) := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := h (fun s => c s) (fun s t => hc s t)
  set c' : G → W := fun g => c g - (ρ g b - b) with hc'
  have hc'coc : AffCocycle ρ c' := by
    intro g h
    show c (g * h) - (ρ (g * h) b - b) = c g - (ρ g b - b) + ρ g (c h - (ρ h b - b))
    rw [hc g h, map_mul, mul_apply_eq_comp, map_sub, map_sub]
    abel
  have hc'S : ∀ s ∈ S, c' s = 0 := fun s hs => by
    have e : c s = ρ s b - b := hb ⟨s, hs⟩
    show c s - (ρ s b - b) = 0
    rw [e, sub_self]
  have hconst : ∀ g s, s ∈ S → c' (g * s) = c' g := fun g s hs => by
    rw [hc'coc, hc'S s hs, map_zero, add_zero]
  have hout : ∀ (g : G) (x : G ⧸ S), c' (g * x.out) = c' (g • x).out := by
    intro g x
    have : ((g * x.out : G) : G ⧸ S) = (g • x : G ⧸ S) := by
      conv_rhs => rw [← QuotientGroup.out_eq' x]
      rfl
    have h2 := QuotientGroup.eq.1 ((QuotientGroup.out_eq' (g • x)).trans this.symm)
    have e : g * x.out = (g • x).out * ((g • x).out⁻¹ * (g * x.out)) := by group
    rw [e, hconst _ _ h2]
  set nS : k := (Fintype.card (G ⧸ S) : k) with hn
  have hcard : nS ≠ 0 := by
    rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hS
  set a : W := ∑ x : G ⧸ S, c' x.out with ha
  have hga : ∀ g, ρ g a = a - nS • c' g := by
    intro g
    have e1 : ∀ x : G ⧸ S, ρ g (c' x.out) = c' (g • x).out - c' g := by
      intro x
      rw [← hout, hc'coc g x.out]
      abel
    calc ρ g a = ∑ x : G ⧸ S, (c' (g • x).out - c' g) := by
          rw [ha, map_sum]; exact Finset.sum_congr rfl fun x _ => e1 x
      _ = a - nS • c' g := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hn,
            Nat.cast_smul_eq_nsmul]
          congr 1
          exact Equiv.sum_comp (MulAction.toPerm g) (fun x : G ⧸ S => c' x.out)
  refine ⟨b - nS⁻¹ • a, fun g => ?_⟩
  have e2 : c' g = nS⁻¹ • (a - ρ g a) := by
    rw [hga g, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have : c g = c' g + (ρ g b - b) := by show c g = (c g - (ρ g b - b)) + _; abel
  rw [this, e2, map_sub, map_smul]
  module

end Restrict


section TensorMat

open TensorProduct

variable {K : Type*} [Field K] {n : ℕ}

/-- `v ⊗ w ↦ v wᵀ`, the tensor basis of `V ⊗ V ≅ Mat(n, K)`. -/
noncomputable def vvTensorToMat : (Fin n → K) ⊗[K] (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  TensorProduct.lift (LinearMap.mk₂ K (fun v w => vecMulVec v w)
    (fun v v' w => by ext i j; simp [vecMulVec_apply, add_mul])
    (fun c v w => by ext i j; simp [vecMulVec_apply, mul_assoc])
    (fun v w w' => by ext i j; simp [vecMulVec_apply, mul_add])
    (fun c v w => by ext i j; simp [vecMulVec_apply]; ring))

@[simp] theorem vvTensorToMat_tmul (v w : Fin n → K) : vvTensorToMat (v ⊗ₜ w) = vecMulVec v w := rfl

/-- The inverse `X ↦ Σ X_ij e_i ⊗ e_j`. -/
noncomputable def vvMatToTensor : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K) ⊗[K] (Fin n → K) where
  toFun X := ∑ i, ∑ j, X i j • (Pi.single i 1 ⊗ₜ Pi.single j 1)
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]

/-- `V ⊗ V ≃ Mat(n, K)`. -/
noncomputable def vvTensorMatEquiv : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
  LinearEquiv.ofLinearMap vvTensorToMat vvMatToTensor
    (by
      ext X : 1
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, vvMatToTensor,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, vvTensorToMat_tmul]
      conv_rhs => rw [Matrix.matrix_eq_sum_single X]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ext a b
      by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [vecMulVec_apply, Matrix.single_apply, ha, hb] <;> aesop)
    (by
      apply TensorProduct.ext'
      intro v w
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        vvTensorToMat_tmul, vvMatToTensor, LinearMap.coe_mk, AddHom.coe_mk, vecMulVec_apply]
      conv_rhs => rw [← Finset.univ_sum_single v, ← Finset.univ_sum_single w]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Pi.single i (v i) = v i • (Pi.single i 1 : Fin n → K) by
          ext k; by_cases h : k = i <;> simp [h],
        show Pi.single j (w j) = w j • (Pi.single j 1 : Fin n → K) by
          ext k; by_cases h : k = j <;> simp [h],
        TensorProduct.smul_tmul_smul])

theorem vvTensorMatEquiv_map (A : Matrix (Fin n) (Fin n) K) (t : (Fin n → K) ⊗[K] (Fin n → K)) :
    vvTensorMatEquiv (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A) t) =
      A * vvTensorMatEquiv t * Aᵀ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [TensorProduct.map_tmul, Matrix.toLin'_apply]
    change vecMulVec (A *ᵥ v) (A *ᵥ w) = A * vecMulVec v w * Aᵀ
    ext i j
    simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]

end TensorMat

section Transfer

variable {k G W W' : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W']

/-- `H^1` vanishing transfers along an equivariant linear isomorphism. -/
theorem h1Zero_of_equivariantEquiv (ρ : Representation k G W) (ρ' : Representation k G W')
    (e : W ≃ₗ[k] W') (he : ∀ g x, e (ρ g x) = ρ' g (e x)) (h : H1Zero ρ) : H1Zero ρ' := by
  rw [h1Zero_iff] at h ⊢
  have he' : ∀ g y, e.symm (ρ' g y) = ρ g (e.symm y) := fun g y => by
    apply e.injective; rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  intro c hc
  obtain ⟨b, hb⟩ := h (fun g => e.symm (c g)) (fun g h => by
    simp only [hc g h, map_add, he'])
  refine ⟨e b, fun g => ?_⟩
  have := congrArg e (hb g)
  simp only [LinearEquiv.apply_symm_apply, map_sub, he] at this
  exact this

end Transfer


section OrthogonalH1

variable {K : Type} [Field K] {n : ℕ}

/-- `U` is totally singular for `Q`: `Q` vanishes on `U`. -/
def IsTotSing (Q : QuadraticForm K (Fin n → K)) (U : Submodule K (Fin n → K)) : Prop :=
  ∀ u ∈ U, Q u = 0

/-- `U` is a maximal totally singular subspace (`family:orthogonal-h1`: the Witt index). -/
def IsMaxTotSing (Q : QuadraticForm K (Fin n → K)) (U : Submodule K (Fin n → K)) : Prop :=
  IsTotSing Q U ∧ ∀ U' : Submodule K (Fin n → K), U ≤ U' → IsTotSing Q U' → U' = U

/-- The stabilizer of `U` in `Ω(Q)`: for `U` maximal totally singular, the parabolic subgroup of
`family:orthogonal-h1` (Levi `GL(m, K)` and radical `Λ² E` in split type; Levi `GL(m, K) × T₀` and
radical with center `Λ² E` and quotient `Hom(Z, E)` in nonsplit type). -/
def omegaStab (Q : QuadraticForm K (Fin n → K)) (U : Submodule K (Fin n → K)) :
    Subgroup (omegaG Q) where
  carrier := {g | ∀ v, v ∈ U ↔ ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U}
  one_mem' v := by simp
  mul_mem' {g h} hg hh v := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec] at *
    rw [hh v, hg]
  inv_mem' {g} hg v := by
    simp only [Set.mem_ofPred_eq] at *
    set Gi := (((g⁻¹ : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have e : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ (Gi *ᵥ v) = v := by
      simp [Gi, Matrix.mulVec_mulVec]
    rw [hg (Gi *ᵥ v), e]

/-- Maximal totally singular subspaces exist. -/
theorem exists_maxTotSing (Q : QuadraticForm K (Fin n → K)) : ∃ U, IsMaxTotSing Q U := by
  classical
  have hP : ∃ d, ∃ U : Submodule K (Fin n → K), IsTotSing Q U ∧ Module.finrank K U = d :=
    ⟨0, ⊥, fun u hu => by rw [(Submodule.mem_bot K).1 hu, map_zero], finrank_bot K _⟩
  have hb : ∀ d, (∃ U : Submodule K (Fin n → K), IsTotSing Q U ∧ Module.finrank K U = d) → d ≤ n :=
    fun d ⟨U, _, hU⟩ => hU ▸ (Submodule.finrank_le U).trans (by simp)
  set d := Nat.findGreatest (fun d => ∃ U : Submodule K (Fin n → K), IsTotSing Q U ∧
    Module.finrank K U = d) n
  obtain ⟨d₀, hd₀⟩ := hP
  have hd : ∃ U : Submodule K (Fin n → K), IsTotSing Q U ∧ Module.finrank K U = d :=
    Nat.findGreatest_spec (P := fun d => ∃ U : Submodule K (Fin n → K), IsTotSing Q U ∧
      Module.finrank K U = d) (hb d₀ hd₀) hd₀
  obtain ⟨U, hU, hUd⟩ := hd
  refine ⟨U, hU, fun U' hle hU' => ?_⟩
  have : Module.finrank K U' ≤ d := Nat.le_findGreatest (hb _ ⟨U', hU', rfl⟩) ⟨U', hU', rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hle (hUd ▸ this)).symm

end OrthogonalH1

/-- The first-cohomology input of `family:finite-gl` (i) over a finite field `K` of
characteristic 2 (all dimensions `m ≥ 8`, all `SL_m(K) ≤ G ≤ GL_m(K)`, tensor products of length at
most two), used for the Levi factors of the parabolic subgroups (`family:orthogonal-h1`). -/
def GLH1Two (K : Type) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G → ∀ c : Component, c.length ≤ 2 →
    H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype)

/-- **Odd index of the parabolic** (`family:first-cohomology-characteristic-two`, `family:orthogonal-h1`: "The parabolic has odd
index because it contains a Sylow two-subgroup"). For a maximal totally singular subspace `U` of a
nondegenerate quadratic space over a finite field of characteristic 2, the stabilizer of `U` in
`Ω(Q)` has odd index.

Proved (`OrthH1/Sylow.lean`), with the cited axiom `Cited.taylor92_witt_extension` (Witt's
theorem, [Taylor92, Thm 7.4]) and no other. As in the paper, the parabolic contains a Sylow
two-subgroup. A Sylow two-subgroup `S` of `Ω(Q)` stabilizes a maximal totally singular subspace
`U'` (`exists_fixed_maxTotSing`): an `S`-invariant totally singular subspace `W` of maximal
dimension is maximal, since otherwise `S` fixes a nonzero singular class of `W^⊥/W`
(`exists_fixed_class`; in coordinates adapted to `W`): by counting singular vectors when
`dim W^⊥/W ≥ 3` (`even_card_isotropic`), and when `dim W^⊥/W = 2` because the image of the
stabilizer of `W` in `GL(W^⊥/W)` has odd order (`zBlock_range_odd`: an involution of a plane has
odd Dickson parity, Levi and radical elements even). Hence `[Ω(Q) : Stab_Ω(U')]` is odd. Finally
`U` and `U'` are conjugate under `O(Q)`, which normalizes `Ω(Q)` (`witt_conj`, from Witt's theorem
and maximality), so the two stabilizers have the same index. Deviation: no count of the maximal
totally singular subspaces, and neither `taylor92_omega_two` nor `taylor92_dickson_mul` is used
(the Dickson parity is additive by the vendored theorem behind the latter, and vanishes on
`Ω(Q) = [O(Q), O(Q)]`). The paper cites [Taylor92, Chapter 11] for the parabolic here (`family:first-cohomology-characteristic-two`) and Witt's theorem at `family:char2-invariant-tools`. -/
theorem omegaStab_index_odd {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (U : Submodule K (Fin n → K)) (hU : IsMaxTotSing Q U) :
    Odd (omegaStab Q U).index := by
  classical
  -- a Sylow two-subgroup of `Ω(Q)`, as a subgroup of `GL(n, K)`
  obtain ⟨P⟩ : Nonempty (Sylow 2 (omegaG Q)) := inferInstance
  set SG := (P : Subgroup (omegaG Q)).map (omegaG Q).subtype with hSG
  have hSGp : IsPGroup 2 SG := P.isPGroup.map _
  have hSGΩ : SG ≤ omegaG Q := by rintro _ ⟨x, -, rfl⟩; exact x.2
  -- it stabilizes a maximal totally singular subspace `U'`
  obtain ⟨U', hU'ts, hU'max, hU'inv⟩ := P6bC2OrthH1.exists_fixed_maxTotSing Q hV
    (by have := hS.1; omega) SG hSGΩ hSGp
  have hle : (P : Subgroup (omegaG Q)) ≤ omegaStab Q U' := by
    intro x hx v
    have hxS : (x : GL (Fin n) K) ∈ SG := ⟨x, hx, rfl⟩
    refine ⟨fun hv => hU'inv _ hxS v hv, fun hv => ?_⟩
    have := hU'inv _ (SG.inv_mem hxS) _ hv
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
  have hodd' : ¬2 ∣ (omegaStab Q U').index := fun h =>
    P.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hle))
  -- `U` and `U'` are conjugate under `O(Q)` (Witt), so the stabilizers have the same index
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

/-- **The two quadratic signs** (`family:orthogonal-h1`: split type `V = E ⊕ E^*` and nonsplit
type
`V = E ⊕ Z ⊕ E^*` with `Z` an anisotropic plane). A maximal totally singular subspace `U` of a
nondegenerate quadratic space of dimension `n` over a finite field of characteristic 2 has
dimension `n/2` or `n/2 - 1`. Proved in `QuadSing.lean` (`quad_maxTotSing_finrank`): `U^⊥/U` is
anisotropic, its polar form is alternating and nondegenerate (so it is not a line), and a quadratic
form on three vectors over a finite field of characteristic 2 is isotropic. -/
theorem maxTotSing_finrank {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (U : Submodule K (Fin n → K)) (hU : IsMaxTotSing Q U) :
    2 * Module.finrank K U = n ∨ 2 * Module.finrank K U + 2 = n := by
  have h := quad_maxTotSing_finrank Q hV U hU.1 hU.2
  rwa [Module.finrank_fin_fun] at h

section Assembly

open P6bC2OrthH1 TensorProduct

theorem conj_mulVec_left {K : Type} [Field K] {n : ℕ} (g₀ h : GL (Fin n) K) (v : Fin n → K) :
    (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ (((g₀⁻¹ * h * g₀ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v) =
      (h : Matrix (Fin n) (Fin n) K) *ᵥ ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
  simp only [Units.val_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← Units.val_mul g₀ g₀⁻¹, mul_inv_cancel, Units.val_one, Matrix.one_mul]

theorem conj_mulVec_right {K : Type} [Field K] {n : ℕ} (g₀ h : GL (Fin n) K) (v : Fin n → K) :
    ((g₀ * h * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
  simp only [Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Units.val_mul g₀⁻¹ g₀, inv_mul_cancel, Units.val_one, Matrix.mul_one]

/-- `V ⊗ V ≃ Mat(n, K)` carries `A ⊗ B` to `X ↦ A X Bᵀ`. -/
theorem vvTensorMatEquiv_map₂ {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (t : (Fin n → K) ⊗[K] (Fin n → K)) :
    vvTensorMatEquiv (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) t) =
      A * vvTensorMatEquiv t * Bᵀ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [TensorProduct.map_tmul, Matrix.toLin'_apply]
    change vecMulVec (A *ᵥ v) (B *ᵥ w) = A * vecMulVec v w * Bᵀ
    ext i j
    simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]

/-- A change of basis keeps the polar form nondegenerate. -/
theorem valid_compGL {K : Type} [Field K] {n : ℕ} (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (g₀ : GL (Fin n) K) :
    (ClForm.orthogonal (P6Orth.compGL Q g₀)).Valid := by
  have h := polarMat_det_ne_zero Q hV
  have hg : ((g₀ : Matrix (Fin n) (Fin n) K)).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g₀) |>.ne_zero
  change (QuadraticMap.polarBilin (P6Orth.compGL Q g₀)).Nondegenerate
  rw [← LinearMap.nondegenerate_toMatrix₂'_iff, ← polarMat_eq_toMatrix₂',
    Matrix.nondegenerate_iff_det_ne_zero, P6Orth.polarMat_compGL, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hg h) hg

/-- Conjugation by `g₀` carries the stabilizer of `U` in `Ω(Q)` to the stabilizer of `E` in
`Ω(Q ∘ g₀)` when `g₀` maps `E` onto `U`. -/
noncomputable def omegaStabConj {K : Type} [Field K] {m k n : ℕ}
    (σ : (Σ A : P6Orth.Blk, Fin (P6Orth.bd m k A)) ≃ Fin n) (Q : QuadraticForm K (Fin n → K))
    (U : Submodule K (Fin n → K)) (g₀ : GL (Fin n) K)
    (hEU : ∀ v, v ∈ stdE σ ↔ (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U) :
    omegaStab Q U ≃* stabE σ (P6Orth.compGL Q g₀) where
  toFun g := ⟨g₀⁻¹ * ((g : omegaG Q) : GL (Fin n) K) * g₀,
    P6Orth.conj_mem_omegaG_compGL Q g₀ (g : omegaG Q).2, fun v => by
      rw [hEU, g.2, hEU, conj_mulVec_left]⟩
  invFun h := ⟨⟨g₀ * (h : GL (Fin n) K) * g₀⁻¹, P6Orth.conj_mem_omegaG_of_compGL Q g₀ h.2.1⟩,
    fun w => by
      obtain ⟨v, rfl⟩ : ∃ v, (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v = w :=
        ⟨((g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w, by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec]⟩
      rw [← hEU, h.2.2 v, hEU, conj_mulVec_right]⟩
  left_inv g := Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  right_inv h := Subtype.ext (by simp [mul_assoc])
  map_mul' g h := Subtype.ext (by simp [mul_assoc])

/-- **Vanishing on the parabolic in both types** (`family:orthogonal-h1`), assembled: in standard
coordinates adapted to `U` (`exists_std_coords`), the stabilizer of `U` in `Ω(Q)` is conjugate to
the stabilizer of the first block `E`; its kernel on `Z` has odd index (`zBlock_range_odd`, so
restriction is injective by `group:restriction-average`, `h1Zero_of_subgroup_index`) and carries
the structure of the parabolic (`parabolicData_P0`), on which the cohomology vanishes
(`zBlock_ker_h1`, given `family:finite-gl` (i) for the Levi). Here `U` is totally singular of
dimension `m ≥ 8` with `n = 2m` (split type) or `n = 2m + 2` (nonsplit type). -/
theorem omegaStab_h1_of_dim {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (U : Submodule K (Fin n → K)) (hU : IsTotSing Q U) (hm : 8 ≤ Module.finrank K U)
    (hn : 2 * Module.finrank K U = n ∨ 2 * Module.finrank K U + 2 = n) (hGL : GLH1Two K) :
    (∀ a : ℕ, H1Zero (((matRep (twistHom 2 n a)).comp (omegaG Q).subtype).comp
      (omegaStab Q U).subtype)) ∧
    (∀ a b : ℕ, H1Zero (((Representation.tprod (matRep (twistHom 2 n a))
      (matRep (twistHom 2 n b))).comp (omegaG Q).subtype).comp (omegaStab Q U).subtype)) := by
  obtain ⟨k, σ, qZ, H, g₀, hqZ, hHt, hHu, hstd, hEU⟩ := exists_std_coords Q hV U hU
  have hcard : Module.finrank K U + Module.finrank K U + k = n := by
    have := Fintype.card_congr σ
    rw [Fintype.card_sigma, P6Orth.Blk.sum_eq, Fintype.card_fin] at this
    simpa [P6Orth.bd] using this
  have hk : k = 0 ∨ k = 2 := by omega
  set Q' := P6Orth.compGL Q g₀ with hQ'
  have hV' : (ClForm.orthogonal Q').Valid := valid_compGL Q hV g₀
  have hP := parabolicData_P0 hstd hqZ hHt hHu (by omega)
  have hgl : ∀ c : Component, c.length ≤ 2 →
      H1Zero ((glTensorRep (K := K) (F := K) 2 (Module.finrank K U) [c]).comp
        ((P0 hstd hqZ hHt).comap (P6Orth.leviGL σ)).subtype) :=
    fun c hc => hGL _ hm _ hP.sl c hc
  obtain ⟨hker₁, hker₂⟩ := zBlock_ker_h1 hstd hqZ hHt hHu (by omega) hgl
  have hidx : (((zBlock hstd hqZ hHt).ker.index : ℕ) : K) ≠ 0 := by
    rw [Subgroup.index_ker]
    obtain ⟨t, ht⟩ := zBlock_range_odd hstd hqZ hHt hV' (by omega) hk
    rw [ht]
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    exact one_ne_zero
  -- the stabilizer of `E` in standard coordinates
  have hE₁ : ∀ a, H1Zero ((matRep (twistHom 2 n a)).comp (stabE σ Q').subtype) :=
    fun a => h1Zero_of_subgroup_index _ _ hidx (hker₁ a)
  have hE₂ : ∀ a b, H1Zero ((Cited.matPairRep (twistHom 2 n a) (twistHom 2 n b)).comp
      (stabE σ Q').subtype) :=
    fun a b => h1Zero_of_subgroup_index _ _ hidx (hker₂ a b)
  -- conjugation by `g₀`
  set ψ := omegaStabConj σ Q U g₀ hEU
  have htw : ∀ r (g : omegaStab Q U),
      ((twistHom 2 n r ((ψ g : stabE σ Q') : GL (Fin n) K) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) =
      (((twistHom 2 n r g₀)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((twistHom 2 n r ((g : omegaG Q) : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *
          ((twistHom 2 n r g₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    intro r g
    change ((twistHom 2 n r (g₀⁻¹ * ((g : omegaG Q) : GL (Fin n) K) * g₀) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = _
    rw [map_mul, map_mul, map_inv]
    simp
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · set T := twistHom 2 n a g₀
    set c : Matrix (Fin n) (Fin n) K := ((T⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have i₁ : c * (T : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have i₁' : (T : Matrix (Fin n) (Fin n) K) * c = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    let e : (Fin n → K) ≃+ (Fin n → K) :=
      { toFun := fun v => c *ᵥ v
        invFun := fun v => (T : Matrix (Fin n) (Fin n) K) *ᵥ v
        left_inv := fun v => by
          change (T : Matrix (Fin n) (Fin n) K) *ᵥ (c *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, i₁', Matrix.one_mulVec]
        right_inv := fun v => by
          change c *ᵥ ((T : Matrix (Fin n) (Fin n) K) *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, i₁, Matrix.one_mulVec]
        map_add' := fun v w => Matrix.mulVec_add _ _ _ }
    refine P6Orth.h1Zero_of_mulEquiv _ _ ψ e (fun g v => ?_) (hE₁ a)
    change c *ᵥ (((twistHom 2 n a ((g : omegaG Q) : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v) =
      ((twistHom 2 n a ((ψ g : stabE σ Q') : GL (Fin n) K) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ (c *ᵥ v)
    rw [htw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, i₁',
      Matrix.mul_one]
  · -- the tensor product as matrices, `v ⊗ w ↦ v wᵀ`
    refine h1Zero_of_equivariantEquiv (((Cited.matPairRep (twistHom 2 n a)
      (twistHom 2 n b)).comp (omegaG Q).subtype).comp (omegaStab Q U).subtype) _
      vvTensorMatEquiv.symm (fun g X => ?_) ?_
    · apply vvTensorMatEquiv.injective
      rw [LinearEquiv.apply_symm_apply]
      change _ = vvTensorMatEquiv (TensorProduct.map
        (matRep (twistHom 2 n a) ((g : omegaG Q) : GL (Fin n) K))
        (matRep (twistHom 2 n b) ((g : omegaG Q) : GL (Fin n) K)) (vvTensorMatEquiv.symm X))
      have e : ∀ r, matRep (twistHom 2 n r) ((g : omegaG Q) : GL (Fin n) K) =
          Matrix.toLin' ((twistHom 2 n r ((g : omegaG Q) : GL (Fin n) K) : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) :=
        fun r => LinearMap.ext fun v => by rw [matRep_apply, Matrix.toLin'_apply]
      rw [e, e, vvTensorMatEquiv_map₂, LinearEquiv.apply_symm_apply]
      rfl
    · -- conjugation by `g₀`
      set T₁ := twistHom 2 n a g₀
      set T₂ := twistHom 2 n b g₀
      set c₁ : Matrix (Fin n) (Fin n) K := ((T₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      set c₂ : Matrix (Fin n) (Fin n) K := ((T₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      have i₁ : c₁ * (T₁ : Matrix (Fin n) (Fin n) K) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have i₁' : (T₁ : Matrix (Fin n) (Fin n) K) * c₁ = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have i₂ : c₂ * (T₂ : Matrix (Fin n) (Fin n) K) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have i₂' : (T₂ : Matrix (Fin n) (Fin n) K) * c₂ = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      let e : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
        { toFun := fun X => c₁ * X * c₂ᵀ
          invFun := fun Y => (T₁ : Matrix (Fin n) (Fin n) K) * Y *
            (T₂ : Matrix (Fin n) (Fin n) K)ᵀ
          left_inv := fun X => by
            change (T₁ : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
              (T₂ : Matrix (Fin n) (Fin n) K)ᵀ = X
            rw [show (T₁ : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
                (T₂ : Matrix (Fin n) (Fin n) K)ᵀ = ((T₁ : Matrix (Fin n) (Fin n) K) * c₁) * X *
                  ((T₂ : Matrix (Fin n) (Fin n) K) * c₂)ᵀ by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc],
              i₁', i₂', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
          right_inv := fun Y => by
            change c₁ * ((T₁ : Matrix (Fin n) (Fin n) K) * Y *
              (T₂ : Matrix (Fin n) (Fin n) K)ᵀ) * c₂ᵀ = Y
            rw [show c₁ * ((T₁ : Matrix (Fin n) (Fin n) K) * Y *
                (T₂ : Matrix (Fin n) (Fin n) K)ᵀ) * c₂ᵀ = (c₁ * (T₁ : Matrix (Fin n) (Fin n) K)) *
                  Y * (c₂ * (T₂ : Matrix (Fin n) (Fin n) K))ᵀ by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc],
              i₁, i₂, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
          map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
      refine P6Orth.h1Zero_of_mulEquiv _ _ ψ e (fun g X => ?_) (hE₂ a b)
      change c₁ * (((twistHom 2 n a ((g : omegaG Q) : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) * X *
          ((twistHom 2 n b ((g : omegaG Q) : GL (Fin n) K) : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K)ᵀ) * c₂ᵀ =
        ((twistHom 2 n a ((ψ g : stabE σ Q') : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
        ((twistHom 2 n b ((ψ g : stabE σ Q') : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K)ᵀ
      rw [htw, htw]
      exact P6Orth.conj_sandwich i₁' i₂'

end Assembly

/-- **Split type: vanishing on the parabolic** (`family:orthogonal-h1`). If `U` is a maximal totally
singular subspace of dimension `m = n/2` (`V = E ⊕ E^*`, `E = U`), the stabilizer `P` of `U` in
`Ω(Q)` (Levi `GL(m, K)`, additive alternating radical `Λ² E`) has `H^1(P, V^{[a]}) = 0` and
`H^1(P, V^{[a]} ⊗ V^{[b]}) = 0`.

Proved from `family:finite-gl` (i) for the Levi (`hGL`), through `omegaStab_h1_of_dim` (`Z = 0`):
in coordinates adapted to `U`, normalize a cocycle on the Levi (`levi_pair_coboundary`); on the
centre of the radical the only value is `B ↦ κ B` in the top block when the twists agree, the
coboundary of the first-half projector (`centre_form2`); the radical admits no other value
(`chi_form2`, `chi_nat2`). Deviation (equivalent): the additive equivariant maps on the radical
are computed directly from stabilizers of transvections (`OrthH1/Alt.lean`) instead of citing
`family:parabolic-hom`; this works in characteristic two and uses no cited axiom. -/
theorem omegaStab_h1_split {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (U : Submodule K (Fin n → K)) (hU : IsMaxTotSing Q U)
    (hsplit : 2 * Module.finrank K U = n) (hGL : GLH1Two K) :
    (∀ a : ℕ, H1Zero (((matRep (twistHom 2 n a)).comp (omegaG Q).subtype).comp
      (omegaStab Q U).subtype)) ∧
    (∀ a b : ℕ, H1Zero (((Representation.tprod (matRep (twistHom 2 n a))
      (matRep (twistHom 2 n b))).comp (omegaG Q).subtype).comp (omegaStab Q U).subtype)) :=
  omegaStab_h1_of_dim Q hV U hU.1 (by have := hS.1; omega) (Or.inl hsplit) hGL

/-- **Nonsplit type: vanishing on the parabolic** (`family:orthogonal-h1`). If `U` is a maximal
totally singular subspace of dimension `m = n/2 - 1` (`V = E ⊕ Z ⊕ E^*`, `E = U`, `Z` an
anisotropic plane), the stabilizer `P` of `U` in `Ω(Q)` (Levi `GL(m, K) × T₀`, `|T₀| = q + 1`,
radical with center `Λ² E` and quotient `Hom(Z, E)`) has `H^1(P, V^{[a]}) = 0` and
`H^1(P, V^{[a]} ⊗ V^{[b]}) = 0`.

Proved from `family:finite-gl` (i) for the Levi (`hGL`), through `omegaStab_h1_of_dim`
(`dim Z = 2`). Deviation (equivalent, and shorter than `family:orthogonal-h1`): instead of using the
torus `T₀` and its characters (`2^a ≡ ±2^b mod q + 1`, `family:orthogonal-h1`), restrict to the
kernel `P₀` of the action
of `P` on `Z`, which has odd index (`zBlock_range_odd`: an element of `P` cannot act on `Z` by an
involution, which has odd Dickson parity; this is `family:orthogonal-h1`, "the odd-order torus", via
`group:restriction-average`). On `P₀ = GL(m, K)-part ⋉ radical` the cocycle is normalized on the
Levi, killed on the centre by the first-half projector (`centre_form2`), and on the rest of the
radical it is the coboundary of an endomorphism supported on `Z` (`chi_form2`, `family:orthogonal-h1`: comparing the two multiplication orders of the radical gives the matching relation,
the analogue of `D₁ = D₀`); for the basic modules it is the coboundary of a vector of `Z`
(`chi_nat2`). No cited axiom. -/
theorem omegaStab_h1_nonsplit {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (U : Submodule K (Fin n → K)) (hU : IsMaxTotSing Q U)
    (hns : 2 * Module.finrank K U + 2 = n) (hGL : GLH1Two K) :
    (∀ a : ℕ, H1Zero (((matRep (twistHom 2 n a)).comp (omegaG Q).subtype).comp
      (omegaStab Q U).subtype)) ∧
    (∀ a b : ℕ, H1Zero (((Representation.tprod (matRep (twistHom 2 n a))
      (matRep (twistHom 2 n b))).comp (omegaG Q).subtype).comp (omegaStab Q U).subtype)) := by
  exact omegaStab_h1_of_dim Q hV U hU.1 (by have := hS.1; omega) (Or.inr hns) hGL

/-- `H^2(Ω(Q), Kω) = 0` for the invariant line `Kω` of the tensor square (`family:trivial-h2`,
applied to the one-factor product `Ω(Q)`). Proved from `family_trivial_h2`. -/
theorem omega_h2_line {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) :
    H2QuotZero (sqRep (omegaG Q)) (K ∙ omegaMat (polarMat Q)).toAddSubgroup ⊥ := by
  classical
  let F : Fin 1 → ClFactor 2 := fun _ => { K := K, n := n, form := .orthogonal Q }
  have hF : ClProd.Stable F := fun _ => ⟨hV, hS⟩
  let e : ClProd F ≃* omegaG Q := MulEquiv.piUnique (fun i : Fin 1 => (F i).form.derived)
  let ρ' : Representation ℤ (ClProd F) (Matrix (Fin n) (Fin n) K) :=
    { toFun := fun g => (sqRep (omegaG Q) (e g)).toAddMonoidHom.toIntLinearMap
      map_one' := by ext X : 1; simp
      map_mul' := fun g h => by ext X : 1; simp [map_mul] }
  have hρ' : ∀ g X, ρ' g X = sqRep (omegaG Q) (e g) X := fun _ _ => rfl
  set T := (K ∙ omegaMat (polarMat Q)).toAddSubgroup
  have hfin : Finite T := Subtype.finite
  have h2T : ∀ x ∈ T, 2 • x = 0 := fun x _ => by
    rw [two_nsmul]; ext i j; exact CharTwo.add_self_eq_zero (x i j)
  have hfix : ∀ g, ∀ x ∈ T, ρ' g x = x := by
    intro g x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [hρ', map_smul]
    congr 1
    exact oG_inv_gram Q hV (ClForm.derived_le_full (.orthogonal Q) (e g).2)
  have H := ((family_trivial_h2 F hF).1 _ ρ' T hfin h2T hfix).2
  intro f hfT hf
  obtain ⟨b, hbT, hb⟩ := H (fun x y => f (e x) (e y)) (fun _ _ => hfT _ _)
    (fun x y z => by simpa [hρ', map_mul] using hf (e x) (e y) (e z))
  refine ⟨fun g => b (e.symm g), fun g => hbT _, fun g h => ?_⟩
  simpa [hρ', map_mul] using hb (e.symm g) (e.symm h)

theorem twistHom_zero {K : Type} [Field K] [CharP K 2] (n : ℕ) (g : GL (Fin n) K) :
    twistHom 2 n 0 g = g := by
  ext i j
  simp [twistHom, Matrix.GeneralLinearGroup.map]


/-- **`family:orthogonal-h1`**. Let `G = Ω(V, Q)` in characteristic 2, either
quadratic sign, stable range, `T = V ⊗ V` and `K ω ≤ T` the invariant line of the polar form. For
Frobenius exponents `a, b`: `H^1(G, V^{[a]}) = 0`, `H^1(G, V^{[a]} ⊗ V^{[b]}) = 0` and
`H^1(G, T/Kω) = 0`.

Proved (step P6; the steps `omegaStab_index_odd`, `omegaStab_h1_split` and `omegaStab_h1_nonsplit`
are proved), from the cited axioms behind `family:finite-gl` (i) and `family:trivial-h2` and Witt's
theorem `Cited.taylor92_witt_extension` (`family:first-cohomology-characteristic-two`): restriction to the stabilizer `P`
of a maximal totally
singular subspace is injective since `[Ω : P]` is odd (`omegaStab_index_odd`,
`group:restriction-average` in the form `h1Zero_of_subgroup_index`); `P` has vanishing first
cohomology on `V^{[a]}` and `V^{[a]} ⊗ V^{[b]}` in split and nonsplit type
(`omegaStab_h1_split`, `omegaStab_h1_nonsplit`, given `family:finite-gl` (i) for the Levi), the
type being decided by `maxTotSing_finrank`; the quotient by `Kω` follows from the case `a = b = 0`
(`V ⊗ V ≅ Mat(n, K)`, `vvTensorMatEquiv`), `family:trivial-h2` (`omega_h2_line`) and
`family:quotient-cocycles` (`h1QuotZero_of_h2_fixed`). -/
theorem family_orthogonal_h1 {K : Type} [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) :
    (∀ a : ℕ, H1Zero ((matRep (twistHom 2 n a)).comp (omegaG Q).subtype)) ∧
    (∀ a b : ℕ, H1Zero ((Representation.tprod (matRep (twistHom 2 n a))
      (matRep (twistHom 2 n b))).comp (omegaG Q).subtype)) ∧
    H1QuotZero (sqRep (omegaG Q)) ⊤ (K ∙ omegaMat (polarMat Q)).toAddSubgroup := by
  obtain ⟨U, hU⟩ := exists_maxTotSing Q
  have hGL : GLH1Two K := fun m hm G hG c hc => (family_finite_gl (p := 2) m hm G hG).1 c hc
  have hpar := (maxTotSing_finrank Q hV U hU).elim
    (fun h => omegaStab_h1_split Q hV hS U hU h hGL)
    (fun h => omegaStab_h1_nonsplit Q hV hS U hU h hGL)
  have hidx : ((omegaStab Q U).index : K) ≠ 0 := by
    obtain ⟨k, hk⟩ := omegaStab_index_odd Q hV hS U hU
    rw [hk]
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    exact one_ne_zero
  have h1 : ∀ a b : ℕ, H1Zero ((Representation.tprod (matRep (twistHom 2 n a))
      (matRep (twistHom 2 n b))).comp (omegaG Q).subtype) :=
    fun a b => h1Zero_of_subgroup_index _ _ hidx (hpar.2 a b)
  refine ⟨fun a => h1Zero_of_subgroup_index _ _ hidx (hpar.1 a), h1, ?_⟩
  have hT : H1Zero (sqRep (omegaG Q)) := by
    refine h1Zero_of_equivariantEquiv _ _ vvTensorMatEquiv (fun g t => ?_) (h1 0 0)
    change vvTensorMatEquiv (TensorProduct.map (matRep (twistHom 2 n 0) g)
      (matRep (twistHom 2 n 0) g) t) = _
    have e : matRep (twistHom 2 n 0) (g : GL (Fin n) K) =
        Matrix.toLin' ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
      LinearMap.ext fun v => by rw [matRep_apply, twistHom_zero, Matrix.toLin'_apply]
    rw [e, vvTensorMatEquiv_map]
    rfl
  exact h1QuotZero_of_h2_fixed _ _ hT (omega_h2_line Q hV hS)

end GroupIso.Classical
