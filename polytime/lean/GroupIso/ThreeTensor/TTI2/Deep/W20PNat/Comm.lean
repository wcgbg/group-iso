import GroupIso.ThreeTensor.TTI2.Deep.W19NatSmall.Comm
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.ObsMath

/-!
# The stabilizer of the projected observations commutes with the projected tuple algebra

The step of the proof of `tensor:g7-centralizer-progress` (proof of `tensor:g7-centralizer-progress`)
that produces the subgroup `H_1`, for the projected operators of
`tensor:projected-pairing-contractions`:

> On `H_0` the defining fields, forms, and projections are also fixed. An ordinary observation is
> then fixed as an operator. A projected observation has equations
> `h D_{j,v} h^{-1} = D_{j,v} + λ_{j,v}(h) P_v`, `λ_{j,v}(h) ∈ 𝕂`. Here both `𝕂` and `P_v` are
> fixed, so the simultaneous map `λ` to the additive group of these scalar coordinates is a
> homomorphism. Its kernel `H_1 ≤ H_0` centralizes every generator of `B`. (`tensor:g7-centralizer-progress`)

in the abstract setting of `TTI2/Deep/W18Paired/TupMath.lean` (the setting of `W17Bal.Math`, the
insertions `Jl`, `Jj` of the other pairs, admissible marks `v = (ξ, η)` with projections `P_v`),
for a subgroup `K_h` fixing three admissible marks and their projected observations
`P_v X_v P_v N₀` modulo the relations `𝕂 P_v N₀` (`W19Paired.FixP`). As in
`W19NatSmall.derived_comm_tAlg`, the third derived subgroup of `K_h` replaces the subgroup `H_1`:

* `pv_comm_of_fix`: an element fixing an admissible mark commutes with its projection (the
  projections are fixed);
* `proj_shift`: an element fixing `N₀` and a projected observation modulo its relations shifts
  the projected operator by `s P_v`, `s ∈ 𝕂`;
* `comm_of_shift`: the commutators of a subgroup whose elements shift a matrix `M` by matrices
  commuting with the whole subgroup centralize `M` (the shift is a homomorphism to an additive
  group);
* `derived_comm_tAlgP`: the third derived subgroup of `K_h` centralizes the projected tuple
  algebra `B = alg(𝕂, P_v, P_v M(ξ_v) P_v)` (`W18Paired.tAlgP`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNat

open Matrix
open GroupIso.W16Jz (commSub mul_inv_hom inv_mul_hom)
open GroupIso.W17Bal (Ten con act Setting)
open GroupIso.W18Paired (MP pv Adm AdmV actV pv_act tAlgP pSet op_cancel)
open GroupIso.W19Paired (RelP FixP)
open GroupIso.W19NatSmall (centK stN comm_conj comm_le_stN comm_le_self)

variable {K : Type} [Field K] {G : Type*} [Group G] {m a b : ℕ}

omit [Group G] in
/-- **The commutators of a subgroup whose elements shift `M` by matrices commuting with the
whole subgroup centralize `M`** (`tensor:g7-centralizer-progress`: the shift `λ` is a homomorphism to an
additive group). -/
theorem comm_of_shift {G : Type*} [Group G] (A : G →* Matrix (Fin a) (Fin a) K) {E : Subgroup G}
    {M : Matrix (Fin a) (Fin a) K}
    (hsh : ∀ z ∈ E, ∃ t, A z * M = (M + t) * A z ∧ ∀ z' ∈ E, A z' * t = t * A z') :
    ∀ x ∈ ⁅E, E⁆, A x * M = M * A x := by
  have key : ⁅E, E⁆ ≤ GroupIso.W19NatSmall.centOp A {M} := by
    rw [Subgroup.commutator_le]
    intro x hx y hy M' hM'
    rw [Set.mem_singleton_iff] at hM'
    subst hM'
    obtain ⟨t1, e1, c1⟩ := hsh x hx
    obtain ⟨t2, e2, c2⟩ := hsh y hy
    obtain ⟨t3, e3, c3⟩ := hsh x⁻¹ (E.inv_mem hx)
    obtain ⟨t4, e4, c4⟩ := hsh y⁻¹ (E.inv_mem hy)
    have hzero : ∀ {z : G} {t t' : Matrix (Fin a) (Fin a) K}, A z * t' = t' * A z →
        A z * M' = (M' + t) * A z → A z⁻¹ * M' = (M' + t') * A z⁻¹ → t + t' = 0 := by
      intro z t t' hc e e'
      have := GroupIso.W19NatSmall.shift_mul e e' hc
      rw [mul_inv_hom, Matrix.one_mul, Matrix.mul_one] at this
      have : M' + (t + t') = M' + 0 := by rw [← this, add_zero]
      exact add_left_cancel this
    have z13 := hzero (c3 x hx) e1 e3
    have z24 := hzero (c4 y hy) e2 e4
    have f1 := GroupIso.W19NatSmall.shift_mul e1 e2 (c2 x hx)
    have f2 := GroupIso.W19NatSmall.shift_mul f1 e3 (by
      rw [← map_mul]; exact c3 _ (E.mul_mem hx hy))
    have f3 := GroupIso.W19NatSmall.shift_mul f2 e4 (by
      rw [← map_mul, ← map_mul]; exact c4 _ (E.mul_mem (E.mul_mem hx hy) (E.inv_mem hx)))
    have hsum : t1 + t2 + t3 + t4 = 0 := by
      calc t1 + t2 + t3 + t4 = (t1 + t3) + (t2 + t4) := by abel
        _ = 0 := by rw [z13, z24, add_zero]
    rw [commutatorElement_def]
    show A (x * y * x⁻¹ * y⁻¹) * M' = M' * A (x * y * x⁻¹ * y⁻¹)
    rw [map_mul, map_mul, map_mul, f3, hsum, add_zero]
  intro x hx
  exact key hx M rfl

section Setting

variable {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {Cm : G →* Matrix (Fin m) (Fin m) K} {Jl Jj : Set (Ten K m a b)} {N₀ : Matrix (Fin a) (Fin b) K}
  (hS : Setting D A B N₀)
  (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)
include hS hJl hJj

/-- **An element fixing an admissible mark commutes with its projection** (`tensor:g7-centralizer-progress`: "the
projections are also fixed"; `P_{h v} = A(h) P_v A(h)⁻¹`). -/
theorem pv_comm_of_fix {v : MP K m} (hv : Adm D A Jl Jj N₀ v) {h : G} (hh : actV Cm h v = v) :
    A h * pv Jl Jj N₀ v = pv Jl Jj N₀ v * A h := by
  have e := pv_act hJl hJj hS h hv
  rw [hh] at e
  calc A h * pv Jl Jj N₀ v = A h * pv Jl Jj N₀ v * (A h⁻¹ * A h) := by
        rw [inv_mul_hom, Matrix.mul_one]
    _ = (A h * pv Jl Jj N₀ v * A h⁻¹) * A h := by simp only [Matrix.mul_assoc]
    _ = pv Jl Jj N₀ v * A h := by rw [← e]

omit hJl hJj in
/-- **The shift of a projected operator** (`tensor:g7-centralizer-progress`: `h D_{j,v} h^{-1} = D_{j,v} +
λ_{j,v}(h) P_v`): an element fixing `N₀` and the observation `D N₀` modulo the relations
`𝕂 P_v N₀` of the mark `v` shifts `D` by `s P_v` with `s ∈ 𝕂`. -/
theorem proj_shift {v : MP K m} {h : G} (hN : h ∈ stN A B N₀) {Dm : Matrix (Fin a) (Fin a) K}
    (hrel : RelP D A Jl Jj N₀ v (A h * (Dm * N₀) * (B h)ᵀ - Dm * N₀)) :
    ∃ s ∈ commSub D A, A h * Dm = (Dm + s * pv Jl Jj N₀ v) * A h := by
  obtain ⟨s, hs, e⟩ := hrel
  refine ⟨s, hs, ?_⟩
  have hN' : A h * N₀ * (B h)ᵀ = N₀ := hN
  have h1 : A h⁻¹ * N₀ = N₀ * (B h)ᵀ := by
    calc A h⁻¹ * N₀ = A h⁻¹ * (A h * N₀ * (B h)ᵀ) := by rw [hN']
      _ = (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by simp only [Matrix.mul_assoc]
      _ = N₀ * (B h)ᵀ := by rw [inv_mul_hom, Matrix.one_mul]
  have h2 : A h * Dm * A h⁻¹ = Dm + s * pv Jl Jj N₀ v := by
    apply op_cancel hS
    calc A h * Dm * A h⁻¹ * N₀ = A h * (Dm * N₀) * (B h)ᵀ := by
          rw [Matrix.mul_assoc, h1]; simp only [Matrix.mul_assoc]
      _ = Dm * N₀ + s * pv Jl Jj N₀ v * N₀ := by rw [← e]; abel
      _ = (Dm + s * pv Jl Jj N₀ v) * N₀ := by rw [Matrix.add_mul]
  calc A h * Dm = A h * Dm * (A h⁻¹ * A h) := by rw [inv_mul_hom, Matrix.mul_one]
    _ = (A h * Dm * A h⁻¹) * A h := by simp only [Matrix.mul_assoc]
    _ = (Dm + s * pv Jl Jj N₀ v) * A h := by rw [h2]

variable [Finite K] {T : Ten K m a b} {V : Fin 3 → MP K m} (hV : AdmV D A Jl Jj N₀ V)
  {X : Fin 3 → Matrix (Fin a) (Fin a) K} (hX : ∀ k, X k * N₀ = con T (V k).1) {Kh : Subgroup G}
  (hfix : ∀ h ∈ Kh, FixP D Cm A B Jl Jj N₀ h V
    (fun k => pv Jl Jj N₀ (V k) * X k * pv Jl Jj N₀ (V k) * N₀))
include hV hX hfix

/-- **The third derived subgroup of `K_h` centralizes the projected tuple algebra** (`tensor:g7-centralizer-progress`: "Its kernel `H_1 ≤ H_0` centralizes every generator of `B`"), for the projected
algebras `B = alg(𝕂, P_v, P_v M(ξ_v) P_v : v ∈ 𝒱)` of `tensor:removing-pairing-terms-from-marked-contractions`. -/
theorem derived_comm_tAlgP :
    ∀ h ∈ ⁅⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆, ⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆⁆, ∀ Y ∈ tAlgP D A Jl Jj N₀ T V,
      A h * Y = Y * A h := by
  have h1 : ⁅Kh, Kh⁆ ≤ centK D A :=
    le_trans (Subgroup.commutator_mono le_top le_top) (comm_conj hS)
  have h1' : ⁅Kh, Kh⁆ ≤ Kh := comm_le_self _
  set E := Kh ⊓ centK D A ⊓ stN A B N₀ with hE
  have h2 : ⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆ ≤ E := by
    refine le_inf (le_inf ?_ ?_) ?_
    · exact le_trans (comm_le_self _) h1'
    · exact le_trans (comm_le_self _) h1
    · exact le_trans (Subgroup.commutator_mono h1 h1) (comm_le_stN hS)
  -- elements of `K_h` commute with the projections
  have hP : ∀ z ∈ Kh, ∀ k, A z * pv Jl Jj N₀ (V k) = pv Jl Jj N₀ (V k) * A z :=
    fun z hz k => pv_comm_of_fix hS hJl hJj (hV k) ((hfix z hz k).1)
  -- the shifts of the projected operators
  have hsh : ∀ k, ∀ z ∈ E, ∃ t, A z * (pv Jl Jj N₀ (V k) * X k * pv Jl Jj N₀ (V k)) =
      (pv Jl Jj N₀ (V k) * X k * pv Jl Jj N₀ (V k) + t) * A z ∧
      ∀ z' ∈ E, A z' * t = t * A z' := by
    intro k z hz
    have hrel := (hfix z hz.1.1 k).2
    obtain ⟨s, hs, e⟩ := proj_shift hS hz.2 (Dm := pv Jl Jj N₀ (V k) * X k * pv Jl Jj N₀ (V k))
      (v := V k) (Jl := Jl) (Jj := Jj) hrel
    refine ⟨s * pv Jl Jj N₀ (V k), e, fun z' hz' => ?_⟩
    rw [← Matrix.mul_assoc, hz'.1.2 s hs, Matrix.mul_assoc, hP z' hz'.1.1 k, Matrix.mul_assoc]
  intro h hh Y hY
  have hK : h ∈ centK D A := h2 (comm_le_self _ hh) |>.1.2
  have hKh : h ∈ Kh := h2 (comm_le_self _ hh) |>.1.1
  have hO : ∀ k, A h * (pv Jl Jj N₀ (V k) * X k * pv Jl Jj N₀ (V k)) =
      (pv Jl Jj N₀ (V k) * X k * pv Jl Jj N₀ (V k)) * A h :=
    fun k => comm_of_shift A (hsh k) h (Subgroup.commutator_mono h2 h2 hh)
  have hle : tAlgP D A Jl Jj N₀ T V ≤ Subalgebra.centralizer K {A h} := by
    refine Algebra.adjoin_le ?_
    rintro M (hM | ⟨k, rfl⟩ | ⟨k, X', hX', rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact hK M hM
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact hP h hKh k
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      have e : X' = X k := op_cancel hS (by rw [hX', hX])
      rw [e]
      exact hO k
  have := hle hY
  rw [Subalgebra.mem_centralizer_iff] at this
  exact this _ rfl

end Setting

end GroupIso.W20PNat
