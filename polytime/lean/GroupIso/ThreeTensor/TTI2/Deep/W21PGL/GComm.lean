import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GObs
import GroupIso.ThreeTensor.TTI2.Deep.W20PNat.Comm

/-!
# The mixed general-linear pattern: the stabilizer of the projected observations commutes with
# the projected tuple algebra

The step of the proof of `tensor:g7-centralizer-progress` (proof of `tensor:g7-centralizer-progress`)
that produces the subgroup `H_1` ("On `H_0` the defining fields, forms, and projections are also
fixed [...] `h D_{j,v} h^{-1} = D_{j,v} + λ_{j,v}(h) P_v` [...] Its kernel `H_1 ≤ H_0`
centralizes every generator of `B`", `tensor:g7-centralizer-progress`), for the projected operators of the mixed
general-linear pattern with the marks `(x, φ)` of `tensor:mixed-general-linear-pattern` (`W21PGL.MG`,
`W21PGL.pvG`). This is the abstract part of `TTI2/Deep/W20PNat/Comm.lean` for these marks:

* `pvG_comm_of_fix`: an element fixing an admissible mark commutes with its projection
  (`P_{h v} = A(h) P_v A(h)⁻¹`, `W21PGL.pvG_act`);
* `proj_shiftG`: an element fixing `N₀` and a projected observation modulo its relations shifts
  the projected operator by `s P_v`, `s ∈ 𝕂`;
* `derived_comm_tAlgG`: the third derived subgroup of the stabilizer `K_h` of three admissible
  marks and of their projected observations centralizes the projected tuple algebra
  `B = alg(𝕂, P_v, P_v M(ξ_v) P_v)` (`W21PGL.tAlgG`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix
open GroupIso.W16Jz (commSub mul_inv_hom inv_mul_hom)
open GroupIso.W17Bal (Ten con act Setting)
open GroupIso.W18Paired (op_cancel)
open GroupIso.W19NatSmall (centK stN comm_conj comm_le_stN comm_le_self)
open GroupIso.W20PNat (comm_of_shift)

variable {K : Type} [Field K] {G : Type*} [Group G] {m a b : ℕ}

section Setting

variable {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {Cm : G →* Matrix (Fin m) (Fin m) K} {Jl Jj : Set (Ten K m a b)} {N₀ : Matrix (Fin a) (Fin b) K}
  {o : Bool}
  (hS : Setting D A B N₀)
  (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)
include hS hJl hJj

/-- **An element fixing an admissible mark commutes with its projection** (`tensor:g7-centralizer-progress`: "the
projections are also fixed"; `P_{h v} = A(h) P_v A(h)⁻¹`). -/
theorem pvG_comm_of_fix {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) {h : G} (hh : actG Cm A h v = v) :
    A h * pvG D A Jl Jj N₀ v = pvG D A Jl Jj N₀ v * A h := by
  have e := pvG_act hJl hJj hS h hv
  rw [hh] at e
  calc A h * pvG D A Jl Jj N₀ v = A h * pvG D A Jl Jj N₀ v * (A h⁻¹ * A h) := by
        rw [inv_mul_hom, Matrix.mul_one]
    _ = (A h * pvG D A Jl Jj N₀ v * A h⁻¹) * A h := by simp only [Matrix.mul_assoc]
    _ = pvG D A Jl Jj N₀ v * A h := by rw [← e]

omit hJl hJj in
/-- **The shift of a projected operator** (`tensor:g7-centralizer-progress`: `h D_{j,v} h^{-1} = D_{j,v} +
λ_{j,v}(h) P_v`): an element fixing `N₀` and the observation `D N₀` modulo the relations
`𝕂 P_v N₀` of the mark `v` shifts `D` by `s P_v` with `s ∈ 𝕂`. -/
theorem proj_shiftG {v : MG K m a} {h : G} (hN : h ∈ stN A B N₀) {Dm : Matrix (Fin a) (Fin a) K}
    (hrel : RelG D A Jl Jj N₀ v (A h * (Dm * N₀) * (B h)ᵀ - Dm * N₀)) :
    ∃ s ∈ commSub D A, A h * Dm = (Dm + s * pvG D A Jl Jj N₀ v) * A h := by
  obtain ⟨s, hs, e⟩ := hrel
  refine ⟨s, hs, ?_⟩
  have hN' : A h * N₀ * (B h)ᵀ = N₀ := hN
  have h1 : A h⁻¹ * N₀ = N₀ * (B h)ᵀ := by
    calc A h⁻¹ * N₀ = A h⁻¹ * (A h * N₀ * (B h)ᵀ) := by rw [hN']
      _ = (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by simp only [Matrix.mul_assoc]
      _ = N₀ * (B h)ᵀ := by rw [inv_mul_hom, Matrix.one_mul]
  have h2 : A h * Dm * A h⁻¹ = Dm + s * pvG D A Jl Jj N₀ v := by
    apply op_cancel hS
    calc A h * Dm * A h⁻¹ * N₀ = A h * (Dm * N₀) * (B h)ᵀ := by
          rw [Matrix.mul_assoc, h1]; simp only [Matrix.mul_assoc]
      _ = Dm * N₀ + s * pvG D A Jl Jj N₀ v * N₀ := by rw [← e]; abel
      _ = (Dm + s * pvG D A Jl Jj N₀ v) * N₀ := by rw [Matrix.add_mul]
  calc A h * Dm = A h * Dm * (A h⁻¹ * A h) := by rw [inv_mul_hom, Matrix.mul_one]
    _ = (A h * Dm * A h⁻¹) * A h := by simp only [Matrix.mul_assoc]
    _ = (Dm + s * pvG D A Jl Jj N₀ v) * A h := by rw [h2]

variable [Finite K] {T : Ten K m a b} {V : Fin 3 → MG K m a} (hV : AdmVG o D A Jl Jj N₀ V)
  {X : Fin 3 → Matrix (Fin a) (Fin a) K} (hX : ∀ k, X k * N₀ = con T (V k).1) {Kh : Subgroup G}
  (hfix : ∀ h ∈ Kh, FixG D Cm A B Jl Jj N₀ h V
    (fun k => pvG D A Jl Jj N₀ (V k) * X k * pvG D A Jl Jj N₀ (V k) * N₀))
include hV hX hfix

/-- **The third derived subgroup of `K_h` centralizes the projected tuple algebra** (`tensor:g7-centralizer-progress`: "Its kernel `H_1 ≤ H_0` centralizes every generator of `B`"), for the projected
algebras `B = alg(𝕂, P_v, P_v M(ξ_v) P_v : v ∈ 𝒱)` of `tensor:removing-pairing-terms-from-marked-contractions`. -/
theorem derived_comm_tAlgG :
    ∀ h ∈ ⁅⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆, ⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆⁆, ∀ Y ∈ tAlgG D A Jl Jj N₀ T V,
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
  have hP : ∀ z ∈ Kh, ∀ k, A z * pvG D A Jl Jj N₀ (V k) = pvG D A Jl Jj N₀ (V k) * A z :=
    fun z hz k => pvG_comm_of_fix hS hJl hJj (hV k) ((hfix z hz k).1)
  -- the shifts of the projected operators
  have hsh : ∀ k, ∀ z ∈ E, ∃ t, A z * (pvG D A Jl Jj N₀ (V k) * X k * pvG D A Jl Jj N₀ (V k)) =
      (pvG D A Jl Jj N₀ (V k) * X k * pvG D A Jl Jj N₀ (V k) + t) * A z ∧
      ∀ z' ∈ E, A z' * t = t * A z' := by
    intro k z hz
    have hrel := (hfix z hz.1.1 k).2
    obtain ⟨s, hs, e⟩ := proj_shiftG hS hz.2 (Dm := pvG D A Jl Jj N₀ (V k) * X k * pvG D A Jl Jj N₀ (V k))
      (v := V k) (Jl := Jl) (Jj := Jj) hrel
    refine ⟨s * pvG D A Jl Jj N₀ (V k), e, fun z' hz' => ?_⟩
    rw [← Matrix.mul_assoc, hz'.1.2 s hs, Matrix.mul_assoc, hP z' hz'.1.1 k, Matrix.mul_assoc]
  intro h hh Y hY
  have hK : h ∈ centK D A := h2 (comm_le_self _ hh) |>.1.2
  have hKh : h ∈ Kh := h2 (comm_le_self _ hh) |>.1.1
  have hO : ∀ k, A h * (pvG D A Jl Jj N₀ (V k) * X k * pvG D A Jl Jj N₀ (V k)) =
      (pvG D A Jl Jj N₀ (V k) * X k * pvG D A Jl Jj N₀ (V k)) * A h :=
    fun k => comm_of_shift A (hsh k) h (Subgroup.commutator_mono h2 h2 hh)
  have hle : tAlgG D A Jl Jj N₀ T V ≤ Subalgebra.centralizer K {A h} := by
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

end GroupIso.W21PGL
