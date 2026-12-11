import GroupIso.MTC.Leaves.CornerSpec
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# An isomorphism between two summands

`prelim:algebra-structures` (`struct:corner-isomorphism` and its proof).

The lemma belongs to the preliminaries (§3), and its declarations live in the preliminaries
namespace `GroupIso`. Its first use is the reduction in `linear:framework-reduction`, which finds `L, R ∈ GL(n, q)` with `L B_i = A_i R` and
`L B_iᵗ = A_iᵗ R` by applying the lemma to the algebra of pairs `(U, V)` with `U C = C V` for
`C = diag(A, B)`, and to the projection `e` onto the `A` coordinates. The module imports only Mathlib and `struct:algebra`'s
instance format, so any section can import it.

The setting of `struct:algebra`: `E` is a finite-dimensional algebra with
radical `J`, and `π : E → ∏_j Mat(a_j, K_j)` is a surjective ring homomorphism with kernel `J`.
The images of an idempotent `e` in the factors are idempotent matrices, and the lemma compares
their ranks with those of the images of `e' = 1 - e`.

* `IsCornerIso e`: there are `u ∈ e R e'` and `v ∈ e' R e` with `u v = e` and `v u = e'`.
* `IsCornerIso.map`: the property passes to images under ring homomorphisms.
* `IsCornerIso.of_surjective`: it lifts back along a surjective ring homomorphism whose kernel
  consists of nilpotent elements. This is the paper's lift through `π`, with `u w = e + j` and
  `w u = e' + j'` inverted in their corners (`struct:corner-isomorphism`).
* `isCornerIso_pi_iff`: in a product of rings, the property holds factorwise.
* `isCornerIso_matrix_iff`: for an idempotent matrix `P` over a field, it means that `P` and
  `1 - P` have equal ranks (`struct:corner-isomorphism`).
* `struct_corner_isomorphism` (**`struct:corner-isomorphism`**, the equivalence): proved.
* `struct_corner_isomorphism_alg` (**`struct:corner-isomorphism`**, the algorithm): given the
  quotient map of `struct:algebra`, find `u, v` or report that none exist. Stated with the
  instance format `CornerInst` (`MTC/Leaves/CornerInst.lean`); proved, with the algorithm in
  `MTC/Leaves/CornerAlg.lean` and its correctness in `MTC/Leaves/CornerSpec.lean`.
-/

namespace GroupIso

open Turing.MultiTapeTM

section Corner

variable {R S : Type*} [Ring R] [Ring S]

/-- `e` and `e' = 1 - e` are isomorphic summands (`struct:corner-isomorphism`): there are `u ∈ e R e'` and
`v ∈ e' R e` with `u v = e` and `v u = e'`. -/
def IsCornerIso (e : R) : Prop :=
  ∃ u v : R, e * u * (1 - e) = u ∧ (1 - e) * v * e = v ∧ u * v = e ∧ v * u = 1 - e

theorem IsCornerIso.map {e : R} (h : IsCornerIso e) (f : R →+* S) : IsCornerIso (f e) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  refine ⟨f u, f v, ?_, ?_, ?_, ?_⟩
  · rw [← map_one f, ← map_sub, ← map_mul, ← map_mul, hu]
  · rw [← map_one f, ← map_sub, ← map_mul, ← map_mul, hv]
  · rw [← map_mul, huv]
  · rw [← map_mul, hvu, map_sub, map_one]

/-- The lifting step of `struct:corner-isomorphism`. Let `f` be surjective
with a kernel of nilpotent elements, and let `e` be idempotent. A pair for `f e` lifts to a pair
for `e`: lift it and cut down to `u ∈ e R e'`, `w ∈ e' R e`. Then `u w = e + j` and
`w u = e' + j'` with `j, j'` nilpotent. Both are invertible in their corners, and
`v = w (u w)⁻¹ = (w u)⁻¹ w`. The computation is `MTC.Leaves.exists_pair_of_lift`, which works
for every lift `u₀` of the first component (the algorithm needs this form). -/
theorem IsCornerIso.of_surjective (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ x, f x = 0 → IsNilpotent x) {e : R} (he : IsIdempotentElem e)
    (h : IsCornerIso (f e)) : IsCornerIso e := by
  obtain ⟨ub, vb, hu, hv, huv, hvu⟩ := h
  obtain ⟨u₀, rfl⟩ := hf ub
  obtain ⟨w₀, rfl⟩ := hf vb
  obtain ⟨v, hv', huv', hvu'⟩ := MTC.Leaves.exists_pair_of_lift f hnil he hu hv huv hvu
  refine ⟨e * u₀ * (1 - e), v, ?_, hv', huv', hvu'⟩
  calc e * (e * u₀ * (1 - e)) * (1 - e) = (e * e) * u₀ * ((1 - e) * (1 - e)) := by noncomm_ring
    _ = e * u₀ * (1 - e) := by rw [he.eq, he.one_sub.eq]

/-- In a product of rings, `IsCornerIso` holds exactly when it holds in every factor. -/
theorem isCornerIso_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] (x : ∀ i, A i) :
    IsCornerIso x ↔ ∀ i, IsCornerIso (x i) := by
  constructor
  · intro h i
    exact h.map (Pi.evalRingHom A i)
  · intro h
    choose u v hu hv huv hvu using h
    exact ⟨u, v, funext hu, funext hv, funext huv, funext hvu⟩

/-- For an idempotent endomorphism `p`, an isomorphism `range (1 - p) ≅ range p` gives
`IsCornerIso p`: extend it, and its inverse, by zero on the complementary image. -/
theorem isCornerIso_end {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p : Module.End K V} (hp : IsIdempotentElem p)
    (φ : LinearMap.range (1 - p) ≃ₗ[K] LinearMap.range p) : IsCornerIso p := by
  have hq : IsIdempotentElem (1 - p) := hp.one_sub
  have hpa : ∀ a : LinearMap.range p, p a = a := by
    rintro ⟨_, x, rfl⟩
    exact LinearMap.congr_fun hp.eq x
  have hqb : ∀ b : LinearMap.range (1 - p), (1 - p) b = b := by
    rintro ⟨_, x, rfl⟩
    exact LinearMap.congr_fun hq.eq x
  have hpb : ∀ b : LinearMap.range (1 - p), p b = 0 := by
    intro b
    have h := hqb b
    rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_self] at h
    exact h
  have hqr : ∀ x, (1 - p).rangeRestrict ((1 - p) x) = (1 - p).rangeRestrict x := fun x =>
    Subtype.ext (LinearMap.congr_fun hq.eq x)
  have hpr : ∀ x, p.rangeRestrict (p x) = p.rangeRestrict x := fun x =>
    Subtype.ext (LinearMap.congr_fun hp.eq x)
  have hqb' : ∀ b : LinearMap.range (1 - p), (1 - p).rangeRestrict b = b := fun b =>
    Subtype.ext (hqb b)
  have hpa' : ∀ a : LinearMap.range p, p.rangeRestrict a = a := fun a => Subtype.ext (hpa a)
  have hpc : ∀ x, (p.rangeRestrict x : V) = p x := fun _ => rfl
  have hqc : ∀ x, ((1 - p).rangeRestrict x : V) = (1 - p) x := fun _ => rfl
  refine ⟨(LinearMap.range p).subtype ∘ₗ φ.toLinearMap ∘ₗ (1 - p).rangeRestrict,
    (LinearMap.range (1 - p)).subtype ∘ₗ φ.symm.toLinearMap ∘ₗ p.rangeRestrict, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mul_apply_eq_comp, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype, hqr, hpa]
  · ext x
    simp only [mul_apply_eq_comp, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype, hpr, hqb]
  · ext x
    simp only [mul_apply_eq_comp, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype, hqb', LinearEquiv.apply_symm_apply, hpc]
  · ext x
    simp only [mul_apply_eq_comp, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype, hpa', LinearEquiv.symm_apply_apply, hqc]

/-- For an idempotent matrix `P` over a field, `IsCornerIso P` holds exactly when `P` and `1 - P`
have equal ranks (`struct:corner-isomorphism`: inverse maps between the two images force equal ranks;
conversely, choose inverse maps and extend them by zero). -/
theorem isCornerIso_matrix_iff {K : Type*} [Field K] {a : ℕ} {P : Matrix (Fin a) (Fin a) K}
    (hP : IsIdempotentElem P) : IsCornerIso P ↔ P.rank = (1 - P).rank := by
  constructor
  · rintro ⟨U, W, hU, hW, hUW, hWU⟩
    apply le_antisymm
    · calc P.rank = (U * W).rank := by rw [hUW]
        _ ≤ U.rank := Matrix.rank_mul_le_left _ _
        _ = (P * U * (1 - P)).rank := by rw [hU]
        _ ≤ (1 - P).rank := Matrix.rank_mul_le_right _ _
    · calc (1 - P).rank = (W * U).rank := by rw [hWU]
        _ ≤ W.rank := Matrix.rank_mul_le_left _ _
        _ = ((1 - P) * W * P).rank := by rw [hW]
        _ ≤ P.rank := Matrix.rank_mul_le_right _ _
  · intro h
    let φ := (Matrix.toLinAlgEquiv' : Matrix (Fin a) (Fin a) K ≃ₐ[K] _)
    have hr : ∀ M : Matrix (Fin a) (Fin a) K,
        Module.finrank K (LinearMap.range (φ M)) = M.rank := fun _ => rfl
    have hfin : Module.finrank K (LinearMap.range (1 - φ P)) =
        Module.finrank K (LinearMap.range (φ P)) := by
      rw [← map_one φ, ← map_sub, hr, hr, h]
    have h1 := (isCornerIso_end (hP.map φ) (LinearEquiv.ofFinrankEq _ _ hfin)).map
      φ.symm.toRingEquiv.toRingHom
    simpa using h1

/-- **`struct:corner-isomorphism`** (proof of `struct:corner-isomorphism`), the equivalence. Let `E` be a
finite-dimensional algebra with radical `J`, and let `π : E → ∏_{j=1}^t Mat(a_j, K_j)` be a
surjective ring homomorphism with kernel `J` (the quotient map of `struct:algebra`). Let `e` and
`e' = 1 - e` be complementary idempotents of `E`. There are `u ∈ e E e'` and `v ∈ e' E e` with
`u v = e` and `v u = e'` if and only if the images of `e` and `e'` have equal ranks in every
matrix factor. -/
theorem struct_corner_isomorphism {F E : Type*} [Field F] [Ring E] [Algebra F E]
    [FiniteDimensional F E] {t : ℕ} {a : Fin t → ℕ} {K : Fin t → Type*} [∀ j, Field (K j)]
    (π : E →+* ((j : Fin t) → Matrix (Fin (a j)) (Fin (a j)) (K j)))
    (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ x ∈ Ring.jacobson E)
    {e : E} (he : IsIdempotentElem e) :
    (∃ u v : E, e * u * (1 - e) = u ∧ (1 - e) * v * e = v ∧ u * v = e ∧ v * u = 1 - e) ↔
      ∀ j, (π e j).rank = (π (1 - e) j).rank := by
  have : IsArtinianRing E := IsArtinianRing.of_finite F E
  have hnil : ∀ x, π x = 0 → IsNilpotent x := by
    intro x hx
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson E
    refine ⟨n, ?_⟩
    have h := Ideal.pow_mem_pow ((hker x).1 hx) n
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
  have hrank : (∀ j, (π e j).rank = (π (1 - e) j).rank) ↔ IsCornerIso (π e) := by
    rw [isCornerIso_pi_iff]
    refine forall_congr' fun j => ?_
    have hj : IsIdempotentElem (π e j) := by
      change π e j * π e j = π e j
      rw [← Pi.mul_apply, ← map_mul, he.eq]
    rw [isCornerIso_matrix_iff hj, map_sub, map_one]
    rfl
  change IsCornerIso e ↔ _
  rw [hrank]
  exact ⟨fun h => h.map π, IsCornerIso.of_surjective π hπ hnil he⟩

end Corner

/-! ### The algorithmic part -/

/-- **`struct:corner-isomorphism`**, the algorithm: given an algebra `E` by a
matrix basis, the quotient map `π : E → ∏_j Mat(a_j, K_j)` of `struct:algebra` (computed by
`GroupIso.Cited.ron90_quotient` in the same format), and an idempotent `e ∈ E`, one can find
`u ∈ e E e'` and `v ∈ e' E e` with `u v = e` and `v u = e'` by linear algebra, or determine that
none exist. The algorithm is `MTC.Leaves.cornerAlg` (`MTC/Leaves/CornerAlg.lean`), with
correctness `MTC.Leaves.CI.cornerAlg_spec` (`MTC/Leaves/CornerSpec.lean`). -/
theorem struct_corner_isomorphism_alg : ∃ alg : CornerInst → Option (FMat × FMat),
    ComputableInPolyTime alg CornerInst.enc CornerInst.encOut ∧
      ∀ x : CornerInst, x.Valid → x.Spec (alg x) :=
  ⟨MTC.Leaves.cornerAlg, MTC.Leaves.cornerAlg_polyTime, fun _ hx => MTC.Leaves.CI.cornerAlg_spec hx⟩

end GroupIso
