import GroupIso.Classical.Pairing.Base
import GroupIso.Cited.Structural.SteinbergLectures
import GroupIso.ThreeTensor.Alg3.W12Ax.MMaps
import GroupIso.Classical.W4SqR.UCoords

/-!
# Restriction to `SU_n(3)` of the layer `Kp / Ap` of the mixed product

**Citation.** [SteinbergLectures] R. Steinberg, *Lectures on Chevalley Groups*, Yale University,
1967, **Theorem 43** (restriction of the `q`-restricted simple modules of the algebraic group to
the finite groups, including the twisted groups `²A_{n-1}(q²) = SU_n(q)`); the statement is
recalled in `GroupIso/Cited/Structural/SteinbergLectures.lean`.

**Use in the paper.** The proof of `cubic:detection` constructs actual
submodules of the cubic products by highest-weight theory "for a single connected classical group
and equal twists" (`cubic:highest-weight-setup`) and passes to the finite group by Steinberg's restriction
theorem (`cubic:finite-restriction`). For the mixed type-`A` product `V ⊗ V ⊗ V^*` in odd characteristic
the actual submodules are the contraction kernels of the symmetric and alternating summands
(`cubic:mixed-powers`); the composition type `2ω₁ + ω_{n-1}` of the symmetric summand is the layer
`Kp / Ap` (`GroupIso.W12Ax.Kp`: tensors symmetric in the two natural positions with zero
contraction; `GroupIso.W12Ax.Ap`: its intersection with the insertion of `V`).

**Statement (derived form).** Let `K` be a finite field of characteristic three with an involution
`σ ≠ 1` whose fixed field has at most three elements (that is, `K = F_9`), let `ι` be an
involution of `Fin n` (`n ≥ 64`) with at most one fixed point and `Hs = (x, y) ↦ [y = ι x]` the
standard Hermitian Gram matrix (hyperbolic pairs `{x, ι x}`, one anisotropic letter when `n` is
odd). If a subspace `Y` of `V ⊗ V ⊗ V^*` (coordinates `Fin n × Fin n × Fin n`, action
`W12Ax.actM h = h ⊗ h ⊗ (h⁻¹)ᵀ`) is invariant under `SU(σ, Hs) = {h : ct(h) Hs h = Hs, det h = 1}`
and `Ap ≤ Y ≤ Kp`, then `Y = Ap` or `Y = Kp`.

**Why it holds.** By `GroupIso.W17Ax.simpleP`, `Kp / Ap` is simple for `SL_n(L)` for every field
`L` with `2 ≠ 0` (the proof works over the algebraic closure of `K`); it is the rational simple
module of highest weight `2ω₁ + ω_{n-1}` (the weight of `e_1 ⊗ e_1 ⊗ e_n^*`), which is
`3`-restricted. `SU(σ, Hs)` is the twisted group `²A_{n-1}(3²) = SU_n(3)` (all nondegenerate
Hermitian forms are equivalent), so Steinberg's Theorem 43 with `q = 3` shows that `Kp / Ap` stays
absolutely simple for it; hence the only `SU`-invariant subspaces between `Ap` and `Kp` are `Ap`
and `Kp`.

**Why derived form.** The source theorem is about rational modules of the algebraic group and their
highest weights, which Mathlib does not have; following `conventions.md` (kind 4, derived form),
the axiom states only the consequence for this one module. Everything else in the proof of
`cubic:detection` for `SU(σ, H)` is proved: the other layers of the type-`A` filtrations are simple
for `SU(σ, H)` over every finite field by root elements (`GroupIso.W22Ax.alt_simple`,
`GroupIso.W22Ax.e1_simple`, `GroupIso.W22Ax.gam_simple`, `GroupIso.W22Ax.ka_simple`), and
`Kp / Ap` is proved simple for `SU(σ, H)` when the fixed field has at least four elements
(`GroupIso.W19Ax.sl_pres_of_su_fix`) or the characteristic exceeds three
(`GroupIso.W13Ax.sl_pres_of_su`).

**Classification of finite simple groups.** Not used.

**Imports.** `GroupIso.ThreeTensor.Alg3.W12Ax.MMaps` (`actM`, `Kp`, `Ap`), the definition module of
the mixed product, and `GroupIso.Classical.W4SqR.UCoords` (the conjugate transpose `ct`).

**Formalization status.** Axiom (derived form of [SteinbergLectures, Thm 43]). Until wave 21 the
cited content was the axiom `steinberg_cubic_witness_eqTwist_rest` (the conclusion of the socle
argument of `cubic:detection` for the cubic products of one stable classical group in one twist
class, restricted over the waves 11–21 to `SU(σ, H)` over `F_4` and `F_9`), which encoded the
manuscript's highest-weight computation of `cubic:detection`. In wave 22 that computation was
proved for `SU(σ, H)` over every finite field (`ThreeTensor/Alg3/W22Ax/*.lean`) except for the
restriction of the single simple module `Kp / Ap` to `SU_n(3)`, which is this axiom; the old axiom
was removed.
-/

namespace GroupIso.Cited

open GroupIso.W4SqR

/-- **The layer `Kp / Ap` of `V ⊗ V ⊗ V^*` is simple for `SU_n(3)`** (derived form of
[SteinbergLectures, Thm 43]; `cubic:mixed-powers`, `cubic:finite-restriction`, proof of `cubic:detection`).
For a finite field `K` of characteristic three with an involution `σ ≠ 1` whose fixed field has at
most three elements (`K = F_9`), an involution `ι` of `Fin n` (`n ≥ 64`) with at most one fixed
point, and the standard Hermitian Gram matrix `Hs = (x, y) ↦ [y = ι x]`, every subspace `Y` of the
mixed product with `Ap ≤ Y ≤ Kp` that is invariant under `actM h` for all `h` with
`ct(h) Hs h = Hs` and `det h = 1` is `Ap` or `Kp`. -/
axiom steinberg_su_mixed_restrict {K : Type} [Field K] [Fintype K] {n : ℕ} (h3 : (3 : K) = 0)
    (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    (hfix3 : Nat.card {x : K // σ x = x} ≤ 3) (ι : Fin n → Fin n) (hι : Function.Involutive ι)
    (hfix : ∀ z w, ι z = z → ι w = w → z = w) (hn : 64 ≤ n)
    (Y : Submodule K (W11Ax.Idx n → K))
    (hY : ∀ h : Matrix (Fin n) (Fin n) K,
      ct σ h * Matrix.of (fun x y => if y = ι x then (1 : K) else 0) * h =
        Matrix.of (fun x y => if y = ι x then (1 : K) else 0) → h.det = 1 →
      ∀ y ∈ Y, W12Ax.actM h y ∈ Y)
    (hA : W12Ax.Ap ≤ Y) (hK : Y ≤ W12Ax.Kp) : Y = W12Ax.Ap ∨ Y = W12Ax.Kp

end GroupIso.Cited
