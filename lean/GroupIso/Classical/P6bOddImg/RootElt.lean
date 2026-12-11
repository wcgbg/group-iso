import GroupIso.Classical.P6bOddImg.SimpleCrit
import GroupIso.Cited.Structural.SteinbergLectures
import GroupIso.MatrixGroup.LC.CentSU
import GroupIso.MatrixGroup.LC.CentOmega
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Root elements of the classical groups (helpers for `family:odd-image`)

`family:odd-image`. For a square-zero matrix `N`, the root element `1 + s N` acts on matrices by
`X ↦ X + s (N X - X N) - s² N X N` (`rootUnit_conj`), so the combination
`ρ(1 + (a+b) N) - ρ(1 + a N) - ρ(1 + b N) + ρ(1)` of the conjugation action is `-2ab` times the
map `X ↦ N X N` (`root_four`). In odd characteristic every scalar multiple of `X ↦ N X N` is
therefore in the prime-field enveloping algebra; this is the input `he` of `simple_crit`.

For each classical type, `sl_root`, `su_root`, `sp_root` and `omega_root` give a square-zero `N`
whose root elements lie in the derived group, and a trace-zero form-self-adjoint `X` with
`tr(X N X N) ≠ 0` (so `N X N` is a nonzero nilpotent, not a scalar):

* `SL`: `N = E₀₁`, `X = E₁₀`;
* `SU`: `N = u h(u, ·)` for an isotropic `u` (unitary transvections), `X = a h(a, ·)` for an
  isotropic `a` with `h(a, u) = 1`;
* `Sp`: `N = u ⟨w, ·⟩ + w ⟨u, ·⟩` for orthogonal `u`, `w`, `X = c ⟨a, ·⟩ - a ⟨c, ·⟩`;
* `Ω`: the Siegel transformations `N = u b(v, ·) - v b(u, ·)` for orthogonal singular `u`, `v`
  (in `Ω` by `MatrixGroup.LCCent.sieg_mem_omega`), `X = c b(a, ·) + a b(c, ·)`.

`trans_of_absIrred` turns absolute irreducibility (`Cited.IsAbsIrredSubquot`) into the
transitivity input `htrans` of `simple_crit`, and `trans_descent` descends it to the fixed points
of a semilinear involution (the Hermitian matrices of `SU`).

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

open GroupIso GroupIso.Classical Matrix

/-! ## Transitivity from absolute irreducibility -/

section Trans

variable {D W K : Type*} [Group D] [AddCommGroup W] [Field K] [Module K W]

/-- **Absolute irreducibility gives transitivity**: if the `K`-span of `ρ(D)` induces every
`K`-linear endomorphism of `N/P`, it moves every `x ∈ N \ P` to every `y ∈ N` modulo `P`. -/
theorem trans_of_absIrred (ρ : Representation K D W) {N P : Submodule K W}
    (h : Cited.IsAbsIrredSubquot ρ N P) {x y : W} (hx : x ∈ N) (hxP : x ∉ P) (hy : y ∈ N) :
    ∃ c : D →₀ K, (c.sum fun g a => a • ρ g x) - y ∈ P := by
  obtain ⟨f, hfx, hfP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxP inferInstance
  have hf0 : ∀ z ∈ P, f z = 0 := fun z hz => by
    have : f z ∈ P.map f := Submodule.mem_map_of_mem hz
    rwa [hfP, Submodule.mem_bot] at this
  let φ : Module.End K W := (f x)⁻¹ • (LinearMap.smulRight f y)
  have hφ : ∀ z, φ z = ((f x)⁻¹ * f z) • y := fun z => by
    simp [φ, mul_smul]
  obtain ⟨-, -, -, hall⟩ := h
  obtain ⟨a, ha, hax⟩ := hall φ (fun z _ => by rw [hφ]; exact N.smul_mem _ hy)
    (fun z hz => by rw [hφ, hf0 z hz, mul_zero, zero_smul]; exact P.zero_mem)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ha
  refine ⟨c, ?_⟩
  have h1 := hax x hx
  rw [hφ, inv_mul_cancel₀ hfx, one_smul] at h1
  convert h1 using 2
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

/-- **Descent to the fixed points of a semilinear involution**: if `adj` is `σ`-semilinear,
commutes with the action and preserves `P`, then the transitivity of `N/P` over `K` gives, for
`adj`-fixed `x` and `y`, a combination with `σ`-fixed coefficients (average `c` and `σ(c)`). -/
theorem trans_descent (ρ : Representation K D W) (σ : K ≃+* K) (h2 : (2 : K) ≠ 0)
    (adj : W →+ W) (hadj_smul : ∀ (c : K) x, adj (c • x) = σ c • adj x)
    (hadj_ρ : ∀ g x, adj (ρ g x) = ρ g (adj x)) {P : Submodule K W}
    (hPadj : ∀ x ∈ P, adj x ∈ P) {x y : W} (hx : adj x = x) (hy : adj y = y)
    (hσσ : ∀ c, σ (σ c) = c)
    (h : ∃ c : D →₀ K, (c.sum fun g a => a • ρ g x) - y ∈ P) :
    ∃ c : D →₀ K, (∀ g, σ (c g) = c g) ∧ (c.sum fun g a => a • ρ g x) - y ∈ P := by
  obtain ⟨c, hc⟩ := h
  set z := (c.sum fun g a => a • ρ g x) - y
  let c' : D →₀ K := c.mapRange (fun a => (2 : K)⁻¹ * (a + σ a)) (by simp)
  refine ⟨c', fun g => ?_, ?_⟩
  · simp only [c', Finsupp.mapRange_apply, map_mul, map_add, hσσ, map_inv₀, map_ofNat]
    ring
  · have hadjz : adj z = (c.sum fun g a => σ a • ρ g x) - y := by
      simp only [z, map_sub, hy, map_finsuppSum, hadj_smul, hadj_ρ, hx]
    have e2 : (2 : K) • ((c'.sum fun g a => a • ρ g x) - y) = z + adj z := by
      rw [hadjz]
      simp only [z, c']
      rw [Finsupp.sum_mapRange_index (h := fun g a => a • ρ g x) (fun g => zero_smul K (ρ g x))]
      simp only [Finsupp.sum, smul_sub, Finset.smul_sum, smul_smul, ← mul_assoc,
        mul_inv_cancel₀ h2, one_mul, add_smul, Finset.sum_add_distrib, two_smul]
      abel
    have e : (c'.sum fun g a => a • ρ g x) - y = (2 : K)⁻¹ • (z + adj z) := by
      rw [← e2, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [e]
    exact P.smul_mem _ (P.add_mem hc (hPadj _ hc))

end Trans

/-! ## Root elements -/

section Root

variable {K : Type*} [Field K] {n : ℕ}

/-- The root element `1 + s N` of a square-zero matrix, with inverse `1 - s N`. -/
def rootUnit (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0) (s : K) : GL (Fin n) K :=
  ⟨1 + s • N, 1 + (-s) • N, by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul, hN, smul_zero]
    module, by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul, hN, smul_zero]
    module⟩

theorem rootUnit_val (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0) (s : K) :
    ((rootUnit N hN s : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + s • N := rfl

theorem rootUnit_inv_val (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0) (s : K) :
    (((rootUnit N hN s)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + (-s) • N := rfl

/-- **Conjugation by a root element**: `(1 + s N) X (1 - s N) = X + s (N X - X N) - s² N X N`. -/
theorem rootUnit_conj (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0) (s : K)
    (X : Matrix (Fin n) (Fin n) K) :
    ((rootUnit N hN s : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        (((rootUnit N hN s)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      X + s • (N * X - X * N) - (s * s) • (N * X * N) := by
  rw [rootUnit_val, rootUnit_inv_val]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]
  module

/-- **The four-term identity** (`family:odd-image`, "the strictly flag-lowering ideal"): if the
root elements `1 + s N`, `s ∈ S`, lie in `G` and `a, b, a + b ∈ S`, then
`ρ(1 + (a+b) N) - ρ(1 + a N) - ρ(1 + b N) + ρ(1) = -2ab (X ↦ N X N)` for the conjugation
action `ρ`. -/
theorem root_four (G : Subgroup (GL (Fin n) K)) (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0)
    (S : Set K) (hmem : ∀ s ∈ S, rootUnit N hN s ∈ G) {a b : K} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a + b ∈ S) :
    ∃ g₁ g₂ g₃ : G, ∀ X : Matrix (Fin n) (Fin n) K,
      ((g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
          (((g₁⁻¹ : G) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) -
        ((g₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
          (((g₂⁻¹ : G) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) -
        ((g₃ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
          (((g₃⁻¹ : G) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) + X =
      (-(2 * a * b)) • (N * X * N) := by
  refine ⟨⟨_, hmem _ hab⟩, ⟨_, hmem _ ha⟩, ⟨_, hmem _ hb⟩, fun X => ?_⟩
  simp only [Subgroup.coe_inv, rootUnit_conj]
  module

/-! ### Brackets `x ⟪y, ·⟫` -/

/-- The rank-one matrix `z ↦ ⟪y, z⟫ x` with `⟪y, z⟫ = y ⬝ᵥ G *ᵥ z`. -/
def br (G : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  vecMulVec x (y ᵥ* G)

theorem br_mul_br (G : Matrix (Fin n) (Fin n) K) (x y z w : Fin n → K) :
    br G x y * br G z w = (y ⬝ᵥ G *ᵥ z) • br G x w := by
  rw [br, br, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, br, vecMulVec_smul]

theorem trace_br (G : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    trace (br G x y) = y ⬝ᵥ G *ᵥ x := by
  rw [br, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

/-! ### `SL` -/

/-- **Root data of `SL_n`**, `n ≥ 2`: `N = E₀₁`, `X = E₁₀`. -/
theorem sl_root (hn : 2 ≤ n) : ∃ (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0),
    (∀ s, rootUnit N hN s ∈ slG K n) ∧
    ∃ X : Matrix (Fin n) (Fin n) K, trace X = 0 ∧ trace (X * (N * X * N)) ≠ 0 := by
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by simp [i₀, i₁, Fin.ext_iff] at h
  have hN : single i₀ i₁ (1 : K) * single i₀ i₁ 1 = 0 :=
    single_mul_single_of_ne (h := h01.symm) ..
  refine ⟨single i₀ i₁ 1, hN, fun s => ?_, single i₁ i₀ 1, trace_single_eq_of_ne _ _ _ h01.symm, ?_⟩
  · refine MonoidHom.mem_ker.2 (Units.ext ?_)
    rw [Matrix.GeneralLinearGroup.val_det_apply, rootUnit_val, Units.val_one,
      smul_single, smul_eq_mul, mul_one, ← transvection, det_transvection_of_ne _ _ h01]
  · rw [single_mul_single_same, single_mul_single_same, single_mul_single_same,
      trace_single_eq_same]
    simp

/-! ### `SU` -/

open GroupIso.MatrixGroup.LCCent in
/-- **Root data of `SU(σ, H)`**, `char K ≠ 2`, with an isotropic line: the unitary transvections
`1 + s u h(u, ·)`, `σ(s) = -s`, and `X = a h(a, ·)` for an isotropic `a` with `h(a, u) = 1`. -/
theorem su_root (σ : K ≃+* K) (h2 : (2 : K) ≠ 0) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hW : (ClForm.unitary σ H).WittGE 32) :
    ∃ (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0),
      (∀ s, σ s = -s → rootUnit N hN s ∈ suG σ H) ∧
      ∃ X : Matrix (Fin n) (Fin n) K, H⁻¹ * (X.map σ)ᵀ * H = X ∧ trace X = 0 ∧
        trace (X * (N * X * N)) ≠ 0 := by
  obtain ⟨-, hσσ, hH, hdet⟩ := hV
  obtain ⟨U, hU, hUi⟩ := hW
  set s' : K →+* K := (σ : K →+* K)
  have hss : ∀ c, s' (s' c) = c := hσσ
  have hH' : (H.map s')ᵀ = H := hH
  -- an isotropic `u ≠ 0`
  obtain ⟨u, huU, hu0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  have huu : hf s' H u u = 0 := hUi u huU u huU
  -- `a₀` with `h(a₀, u) = 1`
  obtain ⟨j, hj⟩ := exists_dot_ne_zero hdet hu0
  set z : Fin n → K := Pi.single j ((H *ᵥ u) j)⁻¹
  have hz : z ⬝ᵥ H *ᵥ u = 1 := by
    rw [single_dotProduct, inv_mul_cancel₀ hj]
  set a₀ := cv s' z
  have ha₀u : hf s' H a₀ u = 1 := by
    rw [hf, show cv s' a₀ = z from cv_cv hss z, hz]
  have hua₀ : hf s' H u a₀ = 1 := by
    rw [hf_symm hss hH', ha₀u, map_one]
  -- the isotropic `a = a₀ - t u`, `t = h(a₀, a₀) / 2`
  set t := hf s' H a₀ a₀ / 2
  have ht : s' t = t := by
    simp only [t, map_div₀, map_ofNat]
    rw [← hf_symm hss hH']
  set a := a₀ - t • u
  have haa : hf s' H a a = 0 := by
    simp only [a, sub_eq_add_neg, ← neg_smul, hf_add_left, hf_add_right, hf_smul_left,
      hf_smul_right, ha₀u, hua₀, huu, map_neg, ht]
    have h2t : t + t = hf s' H a₀ a₀ := by
      simp only [t]
      field_simp
      ring
    linear_combination -h2t
  have hau : hf s' H a u = 1 := by
    simp only [a, sub_eq_add_neg, ← neg_smul, hf_add_left, hf_smul_left, ha₀u, huu]
    ring
  have hua : hf s' H u a = 1 := by
    rw [hf_symm hss hH', hau, map_one]
  -- the root matrix and the witness
  have hN : br H u (cv s' u) * br H u (cv s' u) = 0 := by
    rw [br_mul_br, show cv s' u ⬝ᵥ H *ᵥ u = hf s' H u u from rfl, huu, zero_smul]
  refine ⟨br H u (cv s' u), hN, fun r hr => ⟨?_, ?_⟩, br H a (cv s' a), ?_, ?_, ?_⟩
  · have e : ((rootUnit _ hN r : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        1 + vecMulVec u (r • (cv s' u ᵥ* H)) := by
      rw [rootUnit_val, br, vecMulVec_smul]
    show (((rootUnit _ hN r : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map s')ᵀ * H *
      ((rootUnit _ hN r : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = H
    rw [e]
    exact utransv_isometry hss hH' huu hr
  · refine MonoidHom.mem_ker.2 (Units.ext ?_)
    rw [Matrix.GeneralLinearGroup.val_det_apply, rootUnit_val, Units.val_one, br,
      ← vecMulVec_smul]
    refine det_transv ?_
    rw [smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
    change r * hf s' H u u = 0
    rw [huu, mul_zero]
  · -- `a h(a, ·)` is Hermitian
    have e : ((br H a (cv s' a)).map σ)ᵀ = vecMulVec (H *ᵥ a) (cv s' a) := by
      ext i k
      simp only [br, transpose_apply, map_apply, vecMulVec_apply, map_mul]
      rw [mul_comm]
      congr 1
      simp only [vecMul, dotProduct, mulVec, map_sum, map_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := congrFun (congrFun hH' i) l
      simp only [transpose_apply, map_apply] at this
      rw [show σ (cv s' a l) = a l from hss (a l), mul_comm]
      exact congrArg (· * a l) this
    rw [e, mul_vecMulVec, vecMulVec_mul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, br]
  · rw [trace_br]; exact haa
  · have e1 : cv s' u ⬝ᵥ H *ᵥ a = 1 := hua
    have e2 : cv s' a ⬝ᵥ H *ᵥ u = 1 := hau
    simp only [br_mul_br, e1, e2, one_smul, trace_br]
    exact one_ne_zero

theorem br_mulVec (G : Matrix (Fin n) (Fin n) K) (x y z : Fin n → K) :
    br G x y *ᵥ z = (y ⬝ᵥ G *ᵥ z) • x := by
  rw [br, vecMulVec_mulVec, op_smul_eq_smul, ← dotProduct_mulVec]

theorem dot_transpose (M : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    y ⬝ᵥ Mᵀ *ᵥ x = x ⬝ᵥ M *ᵥ y := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

/-- Two independent vectors in a subspace of dimension at least `3`. -/
theorem exists_indep_pair {U : Submodule K (Fin n → K)} (hU : 3 ≤ Module.finrank K U) :
    ∃ u ∈ U, ∃ w ∈ U, LinearIndependent K ![u, w] := by
  obtain ⟨u₀, hu₀, hu₀0⟩ := GroupIso.MatrixGroup.LCCent.exists_ne_zero_of_finrank (W := U)
    (by omega)
  obtain ⟨u, hu, w, -, h⟩ := GroupIso.MatrixGroup.LCCent.exists_indep_three hU hu₀0
  exact ⟨u, hu, u₀, hu₀, (linearIndependent_finCons.1 h).1⟩

/-- A vector outside the span of `e`, detected by a linear form vanishing on `e`. -/
theorem notMem_span_of_form {m : ℕ} (G : Matrix (Fin n) (Fin n) K) (e : Fin m → Fin n → K)
    (z a : Fin n → K) (he : ∀ i, z ⬝ᵥ G *ᵥ e i = 0) (ha : z ⬝ᵥ G *ᵥ a ≠ 0) :
    a ∉ Submodule.span K (Set.range e) := by
  intro h
  have key : ∀ y ∈ Submodule.span K (Set.range e), z ⬝ᵥ G *ᵥ y = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact he i
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add, dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mulVec_smul, dotProduct_smul, hx, smul_zero]
  exact ha (key a h)

/-! ### `Sp` -/

open GroupIso.MatrixGroup.LCCent in
/-- **Root data of `Sp(J)`**, `char K ≠ 2`: for orthogonal independent `u`, `w`, the root
elements `1 + s (u ⟨w, ·⟩ + w ⟨u, ·⟩)` and `X = c ⟨a, ·⟩ - a ⟨c, ·⟩` with `⟨a, u⟩ = 1`,
`⟨a, w⟩ = ⟨c, u⟩ = ⟨c, a⟩ = 0`, `⟨c, w⟩ = -1`. -/
theorem sp_root (h2 : (2 : K) ≠ 0) (J : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.symplectic J).Valid) (hW : (ClForm.symplectic J).WittGE 32) :
    ∃ (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0), (∀ s, rootUnit N hN s ∈ spG J) ∧
      ∃ X : Matrix (Fin n) (Fin n) K, J⁻¹ * Xᵀ * J = X ∧ trace X = 0 ∧
        trace (X * (N * X * N)) ≠ 0 := by
  obtain ⟨hskew, hdiag, hdet⟩ := hV
  obtain ⟨U, hU, hUi⟩ := hW
  have hdetT : IsUnit Jᵀ.det := by rwa [det_transpose]
  have halt : ∀ x : Fin n → K, x ⬝ᵥ J *ᵥ x = 0 := dot_self_alt hskew hdiag
  obtain ⟨u, huU, w, hwU, huw⟩ := exists_indep_pair (U := U) (by omega)
  have huw' : u ⬝ᵥ J *ᵥ w = 0 := hUi u huU w hwU
  have hwu' : w ⬝ᵥ J *ᵥ u = 0 := hUi w hwU u huU
  have huu : u ⬝ᵥ J *ᵥ u = 0 := halt u
  have hww : w ⬝ᵥ J *ᵥ w = 0 := halt w
  -- `a` with `⟨a, u⟩ = 1`, `⟨a, w⟩ = 0`
  obtain ⟨a, ha⟩ := dual_vec hdetT huw ![1, 0]
  have hau : a ⬝ᵥ J *ᵥ u = 1 := by rw [← dot_transpose]; exact ha 0
  have haw : a ⬝ᵥ J *ᵥ w = 0 := by rw [← dot_transpose]; exact ha 1
  have hua : u ⬝ᵥ J *ᵥ a = -1 := by rw [dot_skew hskew, hau]
  have hwa : w ⬝ᵥ J *ᵥ a = 0 := by rw [dot_skew hskew, haw, neg_zero]
  -- `c` with `⟨c, a⟩ = ⟨c, u⟩ = 0`, `⟨c, w⟩ = -1`
  have hind : LinearIndependent K ![a, u, w] := by
    refine linearIndependent_finCons.2 ⟨huw, notMem_span_of_form J _ u a (fun i => ?_) ?_⟩
    · fin_cases i
      · exact huu
      · exact huw'
    · rw [hua]; norm_num
  obtain ⟨c, hc⟩ := dual_vec hdetT hind ![0, 0, -1]
  have hca : c ⬝ᵥ J *ᵥ a = 0 := by rw [← dot_transpose]; exact hc 0
  have hcu : c ⬝ᵥ J *ᵥ u = 0 := by rw [← dot_transpose]; exact hc 1
  have hcw : c ⬝ᵥ J *ᵥ w = -1 := by rw [← dot_transpose]; exact hc 2
  have hac : a ⬝ᵥ J *ᵥ c = 0 := by rw [dot_skew hskew, hca, neg_zero]
  have huc : u ⬝ᵥ J *ᵥ c = 0 := by rw [dot_skew hskew, hcu, neg_zero]
  have hwc : w ⬝ᵥ J *ᵥ c = 1 := by rw [dot_skew hskew, hcw, neg_neg]
  have haa : a ⬝ᵥ J *ᵥ a = 0 := halt a
  have hcc : c ⬝ᵥ J *ᵥ c = 0 := halt c
  set N := br J u w + br J w u
  have hN : N * N = 0 := by
    simp only [N, Matrix.mul_add, Matrix.add_mul, br_mul_br, huu, hww, huw', hwu', zero_smul,
      add_zero]
  refine ⟨N, hN, fun r => ?_, br J c a - br J a c, ?_, ?_, ?_⟩
  · show (((rootUnit N hN r : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ *
      J * ((rootUnit N hN r : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J
    rw [rootUnit_val, show (1 + r • N).map (RingHom.id K) = 1 + r • N from by ext; rfl]
    refine mat_eq_of_dot fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hxu : x ⬝ᵥ J *ᵥ u = -(u ⬝ᵥ J *ᵥ x) := dot_skew hskew x u
    have hxw : x ⬝ᵥ J *ᵥ w = -(w ⬝ᵥ J *ᵥ x) := dot_skew hskew x w
    simp only [N, add_mulVec, one_mulVec, smul_mulVec, br_mulVec, mulVec_add, mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hxu, hxw,
      huu, hww, huw', hwu']
    ring
  · -- `X` is form-self-adjoint
    have hT : ∀ x y : Fin n → K, J⁻¹ * (br J x y)ᵀ * J = -br J y x := fun x y => by
      rw [br, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hskew,
        neg_mulVec, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, br,
        neg_vecMulVec]
    rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, hT, hT]
    abel
  · rw [trace_sub, trace_br, trace_br, hac, hca, sub_zero]
  · simp only [N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, br_mul_br,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_add, trace_sub, trace_smul, trace_br,
      hau, haw, hua, hwa, hcu, hcw, huc, hwc, smul_eq_mul]
    norm_num
    exact h2

/-! ### `Ω` -/

/-- The polar Gram matrix `(b_Q(e_i, e_j))` (the matrix `polarMat` of `Classical/OddCharBase`). -/
def pm (Q : QuadraticForm K (Fin n → K)) : Matrix (Fin n) (Fin n) K :=
  fun i j => QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)

theorem pm_eq (Q : QuadraticForm K (Fin n → K)) :
    pm Q = LinearMap.toMatrix₂' K (QuadraticMap.polarBilin Q) := by
  ext i j; simp [pm]

theorem dot_pm (Q : QuadraticForm K (Fin n → K)) (x y : Fin n → K) :
    x ⬝ᵥ pm Q *ᵥ y = QuadraticMap.polar Q x y := by
  rw [pm_eq, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  rfl

theorem pm_transpose (Q : QuadraticForm K (Fin n → K)) : (pm Q)ᵀ = pm Q := by
  ext i j; simp [pm, QuadraticMap.polar_comm]

theorem isUnit_pm_det (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid) :
    IsUnit (pm Q).det := by
  rw [pm_eq, isUnit_iff_ne_zero]
  exact Matrix.nondegenerate_iff_det_ne_zero.1
    ((LinearMap.nondegenerate_toMatrix₂'_iff (R := K) (B := QuadraticMap.polarBilin Q)).2 hV)

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCCent in
/-- **Root data of `Ω(Q)`**, `char K ≠ 2`: for orthogonal singular independent `u`, `v`, the
Siegel transformations `1 + s (u b(v, ·) - v b(u, ·))` lie in `Ω(Q) = [O(Q), O(Q)]`
(`LCCent.sieg_mem_omega`, a third singular vector `w` orthogonal to both); `X = c b(a, ·) +
a b(c, ·)` with `b(a, u) = b(c, v) = b(a, c) = 0`, `b(a, v) = b(c, u) = 1`. -/
theorem omega_root (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hW : (ClForm.orthogonal Q).WittGE 32) :
    ∃ (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0), (∀ s, rootUnit N hN s ∈ omegaG Q) ∧
      ∃ X : Matrix (Fin n) (Fin n) K, (pm Q)⁻¹ * Xᵀ * pm Q = X ∧ trace X = 0 ∧
        trace (X * (N * X * N)) ≠ 0 := by
  obtain ⟨U, hU, hUQ⟩ := hW
  set G := pm Q
  have hGT : Gᵀ = G := pm_transpose Q
  have hdet : IsUnit G.det := isUnit_pm_det Q hV
  have hsymm : ∀ x y : Fin n → K, x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := fun x y => by
    rw [← dot_transpose, hGT]
  have hUpol : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ G *ᵥ y = 0 := fun x hx y hy => by
    rw [dot_pm, QuadraticMap.polar, hUQ _ (U.add_mem hx hy), hUQ x hx, hUQ y hy, sub_zero,
      sub_zero]
  -- a matrix `M` with `Q(x) = xᵀ M x`, `M + Mᵀ = G`
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  set M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix₂' K B with hM
  have hBM : ∀ x y, x ⬝ᵥ M *ᵥ y = B x y := fun x y => by
    rw [← Matrix.toLinearMap₂'_apply', hM, Matrix.toLinearMap₂'_toMatrix']
  have hQM : ∀ x, quadForm M x = Q x := fun x => by
    rw [quadForm, hBM, ← hB]
    rfl
  have hMG : M + Mᵀ = G := by
    refine mat_eq_of_dot fun x y => ?_
    rw [dot_pm, QuadraticMap.polar, ← hQM, ← hQM, ← hQM]
    simp only [quadForm, add_mulVec, dotProduct_add, mulVec_add, add_dotProduct]
    rw [show x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x from dot_transpose M y x]
    ring
  have hpol : ∀ x y, pol M x y = x ⬝ᵥ G *ᵥ y := fun x y => by rw [pol, hMG]
  have horth : oG Q = orthSub M := by
    ext g
    change (∀ v, Q _ = Q v) ↔ ∀ x, quadForm M _ = quadForm M x
    simp only [hQM]
  -- three independent singular vectors
  obtain ⟨v₀, hv₀, hv₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  obtain ⟨u, huU, w, hwU, hind3⟩ := exists_indep_three (W := U) (by omega) hv₀0
  set v := v₀
  have huv : LinearIndependent K ![u, v] := (linearIndependent_finCons.1 hind3).1
  have huu : u ⬝ᵥ G *ᵥ u = 0 := hUpol u huU u huU
  have hvv : v ⬝ᵥ G *ᵥ v = 0 := hUpol v hv₀ v hv₀
  have huv' : u ⬝ᵥ G *ᵥ v = 0 := hUpol u huU v hv₀
  have hvu' : v ⬝ᵥ G *ᵥ u = 0 := hUpol v hv₀ u huU
  -- `x` with `b(w, x) = 1`, `b(u, x) = b(v, x) = 0`
  obtain ⟨x, hx⟩ := dual_vec hdet hind3 ![1, 0, 0]
  have hwx : w ⬝ᵥ G *ᵥ x = 1 := hx 0
  have hux : u ⬝ᵥ G *ᵥ x = 0 := hx 1
  have hvx : v ⬝ᵥ G *ᵥ x = 0 := hx 2
  -- `a`, `c`
  obtain ⟨a, ha⟩ := dual_vec hdet huv ![0, 1]
  have hua : u ⬝ᵥ G *ᵥ a = 0 := ha 0
  have hva : v ⬝ᵥ G *ᵥ a = 1 := ha 1
  have hind : LinearIndependent K ![a, u, v] := by
    refine linearIndependent_finCons.2 ⟨huv, notMem_span_of_form G _ v a (fun i => ?_) ?_⟩
    · fin_cases i
      · exact hvu'
      · exact hvv
    · rw [hva]; exact one_ne_zero
  obtain ⟨c, hc⟩ := dual_vec hdet hind ![0, 1, 0]
  have hac : a ⬝ᵥ G *ᵥ c = 0 := hc 0
  have huc : u ⬝ᵥ G *ᵥ c = 1 := hc 1
  have hvc : v ⬝ᵥ G *ᵥ c = 0 := hc 2
  have hau : a ⬝ᵥ G *ᵥ u = 0 := by rw [hsymm, hua]
  have hav : a ⬝ᵥ G *ᵥ v = 1 := by rw [hsymm, hva]
  have hca : c ⬝ᵥ G *ᵥ a = 0 := by rw [hsymm, hac]
  have hcu : c ⬝ᵥ G *ᵥ u = 1 := by rw [hsymm, huc]
  have hcv : c ⬝ᵥ G *ᵥ v = 0 := by rw [hsymm, hvc]
  set N := br G u v - br G v u
  have hN : N * N = 0 := by
    simp only [N, Matrix.mul_sub, Matrix.sub_mul, br_mul_br, huu, hvv, huv', hvu', zero_smul,
      sub_zero]
  refine ⟨N, hN, fun r => ?_, br G c a + br G a c, ?_, ?_, ?_⟩
  · -- the Siegel transformation `S(u, r v)`
    have hq : ∀ y ∈ U, quadForm M y = 0 := fun y hy => by rw [hQM]; exact hUQ y hy
    have hu : quadForm M u = 0 := hq u huU
    have hv : quadForm M (r • v) = 0 := hq _ (U.smul_mem r hv₀)
    have hw : quadForm M w = 0 := hq w hwU
    have huv₁ : pol M u (r • v) = 0 := by rw [hpol, mulVec_smul, dotProduct_smul, huv', smul_zero]
    have huw : pol M u w = 0 := by rw [hpol]; exact hUpol u huU w hwU
    have hvw : pol M (r • v) w = 0 := by
      rw [hpol, dotProduct_mulVec, smul_vecMul, smul_dotProduct, ← dotProduct_mulVec,
        hUpol v hv₀ w hwU, smul_zero]
    have hux' : pol M u x = 0 := by rw [hpol, hux]
    have hvx' : pol M (r • v) x = 0 := by
      rw [hpol, dotProduct_mulVec, smul_vecMul, smul_dotProduct, ← dotProduct_mulVec, hvx,
        smul_zero]
    have hwx' : pol M w x = 1 := by rw [hpol, hwx]
    have hmem := sieg_mem_omega hu hv hw huv₁ huw hvw hux' hvx' hwx'
    have e : rootUnit N hN r = siegGL hu hv huv₁ := by
      refine Units.ext ?_
      rw [rootUnit_val, siegGL_val, sieg, hMG]
      simp only [N, br, smul_sub, Matrix.smul_vecMul, vecMulVec_smul, smul_vecMulVec]
      abel
    rw [e]
    show siegGL hu hv huv₁ ∈ ⁅oG Q, oG Q⁆
    rw [horth]
    exact hmem
  · -- `X` is form-self-adjoint
    have hT : ∀ y z : Fin n → K, G⁻¹ * (br G y z)ᵀ * G = br G z y := fun y z => by
      rw [br, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hGT,
        mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, br]
    rw [transpose_add, Matrix.mul_add, Matrix.add_mul, hT, hT, add_comm]
  · rw [trace_add, trace_br, trace_br, hac, hca, add_zero]
  · simp only [N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, br_mul_br,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_add, trace_sub, trace_smul, trace_br,
      hau, hav, hcu, hcv, hua, hva, huc, hvc, smul_eq_mul]
    norm_num
    exact h2

end Root

end GroupIso.Classical.P6bOddImg
