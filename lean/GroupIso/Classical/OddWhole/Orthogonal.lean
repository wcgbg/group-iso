import GroupIso.Classical.OddWhole.OrthCore

/-!
# `family:odd-whole-hom`: orthogonal factors

`family:odd-whole-hom`. Split verbatim from `GroupIso/Classical/OddChar.lean` (2026-11-21,
before the P6 wave); statements unchanged. `OddChar.lean` re-exports the whole development. Step
P6 (2026-11-21): `odd_whole_hom_orthogonal` is proved; the proof is in `OddWhole/Orth*.lean`,
assembled in `OrthCore.lean`, and uses no cited axiom.
-/

namespace GroupIso.Classical

open Matrix

/-- [Taylor92, Thm 11.46] in the stable range: a valid orthogonal form of natural dimension at least
`64` and Witt index at least `32` satisfies the hypotheses of `Cited.taylor92_omega_siegel`
(nondegenerate polar form, `n ≥ 5`, a nonzero singular vector). Proved. -/
theorem omegaG_le_siegel_of_stable {K : Type} [Field K] {n : ℕ} (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    omegaG Q ≤ Subgroup.closure (Cited.siegelSet Q) := by
  obtain ⟨hn, U, hU, hQU⟩ := hS
  have hne : U ≠ ⊥ := by
    rintro rfl
    simp at hU
  obtain ⟨v, hvU, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact Cited.taylor92_omega_siegel Q hV (by omega) ⟨v, hv, hQU v hvU⟩

/-- **Step of `family:odd-whole-hom`: orthogonal factors** (`family:odd-whole-hom` for the split even
type, `family:odd-whole-hom` for odd dimension and the non-split even type): `H^1` of `Ω(Q)` with coefficients in
every two-sided module `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}` and every basic module vanishes.

Proved (`P6Orth.orth_factor_h1`, `OddWhole/Orth*.lean`; no cited axiom). The proof treats all types
alike. Duals follow by the form identification (`orth_dual_reduce`, `family:odd-whole-hom`). After a
change of basis (`orth_basis_change`) the polar Gram matrix is `[[0, I, 0], [I, 0, 0], [0, 0, H]]`
for `V = E ⊕ E^∨ ⊕ Z`, `dim E = 32` (`orth_exists_std`, `family:odd-whole-hom`; `Z` may be `0`, and
`dim Z ≤ 4` is not needed). The order of normalizations (`cocycle_glue`, `orth_std_h1`):
normalize on the Levi `ℓ(SL_m(K)) = {diag(g, g^{-t}, 1)}` by `family:finite-gl` (i) (`hgl`;
`std_levi_pair`, `std_levi_nat`; `family:odd-whole-hom`) and at the isometry `w`
interchanging `E` and `E^∨` (`w² = diag(-1, -1, 1)` lies in the Levi). On the radical `{u(Y, C)}`
the cocycle is then the coboundary of a vector fixed by the Levi and by `w` (`std_radical_pair`,
`std_radical_nat`; `family:odd-whole-hom`): on the centre `u(0, B)` the first radical grade
leaves `B ↦ κ B^{[r₁]}` (`centre_form`), and `κ = 0` because the cocycle vanishes at
`w = u(0, J) v(0, J) u(0, J)`; on `u(Y, C)` the commuting identities with the centre, the central
sign and intertwiner matching leave the coboundary of a matrix supported on `Z ⊗ Z` (`chi_form`).
The isometry `w` carries the radical to the opposite radical (`family:odd-whole-hom`), and the Levi
with the two radicals generates `Ω(Q)` (`std_generation`, `family:odd-whole-hom`): given the
generation by Siegel transformations ([Taylor92, Thm 11.46], `hsiegel`), the radicals move every
singular vector into `E`, and a Siegel transformation `ρ_{e,v}` with `e ∈ E` is a radical element
times a Levi transvection.

Deviations (equivalent): the split even type is not treated through the parabolic index (`family:odd-whole-hom`) but, like the other types, by generation. The cocycle is normalized on `ℓ(SL_m(K))` and at
`w`, not on the whole split even group of `E ⊕ E^∨` (`family:odd-whole-hom`), so the centre of the
radical is treated as in the split even case (`family:odd-whole-hom`) and `κ = 0` comes from `w`.
`family:parabolic-hom` is replaced by a direct computation with the stabilizers of the elementary
alternating matrices (`OrthAlt.lean`). `ℓ(SL_m(K))` lies in `Ω(Q) = [O(Q), O(Q)]` because
`SL_m(K)` lies in the commutator subgroup of `GL(m, K)`, and the radicals and `w` are products of
commutators in `O(Q)` (no spinor norm, so `hΩ` is not used); the block `End_K(Z)` is the trivial
module of `family:finite-gl` (i) (empty component), so `hperf` is not used either. The hypotheses
`hΩ` and `hperf` are kept unchanged. -/
theorem odd_whole_hom_orthogonal {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (Q : QuadraticForm F.K (Fin F.n → F.K)) (hQ : F.form = .orthogonal Q) (hV : F.form.Valid)
    (hS : F.form.Stable) (hgl : FiniteGLH1 p F.K)
    (hΩ : ∀ {m : ℕ} (Q' : QuadraticForm F.K (Fin m → F.K)), (ClForm.orthogonal Q').Valid →
      (ClForm.orthogonal Q').Stable → (omegaG Q' : Set (GL (Fin m) F.K)) = detSpinKer Q')
    (hperf : StablePerfect F.K) (hsiegel : omegaG Q ≤ Subgroup.closure (Cited.siegelSet Q)) :
    FactorH1 F := by
  -- `Ω = ker(det, sp)` and perfectness are not needed (see the docstring).
  let _ := @hΩ
  let _ := hperf
  have h := P6Orth.orth_factor_h1 hp Q (hQ ▸ hV) (hQ ▸ hS) hgl hsiegel
  unfold FactorH1
  rw [hQ]
  exact h

end GroupIso.Classical
