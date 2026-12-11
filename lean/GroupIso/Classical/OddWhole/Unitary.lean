import GroupIso.Classical.OddWhole.Basic
import GroupIso.Classical.OddWhole.UnitaryParab
import GroupIso.Classical.OddWhole.UnitaryLevi
import GroupIso.Classical.OddWhole.UnitaryIndex
import GroupIso.Classical.OddWhole.UnitaryWitt

/-!
# `family:odd-whole-hom`: special unitary factors

`family:odd-whole-hom`. Split verbatim from `GroupIso/Classical/OddChar.lean` (2026-11-21, before the
P6 wave); statement unchanged. `OddChar.lean` re-exports the whole development.

The proof (step P6, key `Unit`) is in the namespace `GroupIso.Classical.P6Unit`, files
`OddWhole/Unitary*.lean`:

* `UnitaryDefs`, `UnitaryTransport`: special unitary groups and the modules of `FactorH1` on a
  general index type (`AllH1`), invariance under a change of basis (`allH1_conj`), restriction to
  a subgroup of index invertible in `K` (`h1Zero_of_finiteIndex`);
* `UnitaryStd`, `UnitaryMem`: the coordinates `E ⊕ Z ⊕ E^∨`, the Levi `ℓ(A)` and the radical
  `u(X, B)` of `family:odd-whole-hom`, and the parabolic `P₀` they generate;
* `UnitaryWitt`: `unitary_witt_basis` (proved);
* `UnitaryRadSub`, `UnitaryOrbit`, `UnitaryIndex`: `unitary_parabolic_index` (proved);
* `UnitaryLeviAux`, `UnitaryLevi`: `unitary_levi_h1` (proved, from `family:finite-gl` (i));
* `UnitaryRadHom`, `UnitaryRadBlk`, `UnitaryRadProps`, `UnitaryRadNat`, `UnitaryRadical`:
  `unitary_radical_center`, `unitary_radical_odd` (proved): additive equivariant maps from the
  antihermitian matrices and from `Hom_K(Z, E)` (semilinear components and
  `family:finite-tensor-maps`), the block calculus of the radical, the natural modules, and the
  form identifications for the duals;
* `UnitaryParab`: the glue (proved).

`odd_whole_hom_unitary` is proved; it depends on no cited axiom (only on the hypothesis `hgl`).
-/

namespace GroupIso.Classical

open Matrix

/-- **Step of `family:odd-whole-hom`: special unitary factors** (`family:odd-whole-hom`). `FactorH1` for `SU(σ, H)`, `n ≥ 64`, Witt index `≥ 32`, `p` odd.

Proved, following the paper's parabolic argument (`family:odd-whole-hom`, "In either case the
parabolic index is prime to `p`. Normalize a cocycle on the Levi. ... For even unitary groups the
parameter is antihermitian ... the identical matching calculation gives the same conclusion") in
the coordinates `V = E ⊕ E^∨ ⊕ Z` of `family:odd-whole-hom`:

1. `P6Unit.unitary_witt_basis` (proved): a basis `E ⊕ Z ⊕ E^∨` with Gram matrix
   `[[0, 0, I], [0, H_Z, 0], [I, 0, 0]]`, `E` a maximal totally isotropic subspace of dimension
   `m ≥ 32`, so `H_Z` anisotropic; `P6Unit.allH1_conj` transports the statement.
2. `P6Unit.unitary_parabolic_index` (proved): the parabolic `P₀ = ⟨ℓ(A), u(X, B)⟩` (Levi
   `{diag(A, I, (Aᴴ)⁻¹) : det A ∈ K₀}` and radical `u(X, B)`) has index prime to `p`, so
   restriction to `P₀` is injective on `H^1` (`P6Unit.h1Zero_of_relIndex`,
   `group:restriction-average`).
3. `H^1(P₀, M) = 0` (`P6Unit.allH1_parab`, proved): normalize on the Levi
   (`P6Unit.unitary_levi_h1`, proved from `family:finite-gl` (i) `hgl`); the matching calculation
   on the center `u(0, B)` of the radical (`P6Unit.unitary_radical_center`, proved, `family:odd-whole-hom`) and the odd-dimensional radical calculation on `u(X, 0)`
   (`P6Unit.unitary_radical_odd`, proved, `family:odd-whole-hom`) leave coboundaries;
   `u(X, B) = u(X, 0) u(0, B)`.

Recorded deviation (equivalent, elementary): the paper treats even `n` through the parabolic of
`U_n` and a passage to `SU_n` (`family:odd-whole-hom`, with `family:unitary-coordinate-generators`),
and odd `n` by normalizing on `SU(E ⊕ E^∨)` and generating `SU_n` from it and the two radicals
(`family:odd-whole-hom`, citing [Taylor92] for the generation). Here the parabolic argument is applied
directly in `SU_n`, in every dimension, with `E` maximal totally isotropic: its Levi contains
`SL_m(K)`, and its index is prime to `p` by a fixed-point count. So `hperf` and `hgen` are not used (and neither
are `family:unitary-coordinate-generators` and [Taylor92, Thms 10.20, 10.23]). The hypothesis
`htv` (generation of `SU(σ, H)` by unitary transvections, [Taylor92, Thms 10.20, 10.23]) was
dropped in wave 23 (key `Clean`) because the proof never used it. -/
theorem odd_whole_hom_unitary {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (σ : F.K ≃+* F.K) (H : Matrix (Fin F.n) (Fin F.n) F.K) (hU : F.form = .unitary σ H)
    (hV : F.form.Valid) (hS : F.form.Stable) (hgl : FiniteGLH1 p F.K) (hperf : StablePerfect F.K)
    (hgen : ∀ m : ℕ, 3 ≤ m → (ClForm.unitary σ (1 : Matrix (Fin m) (Fin m) F.K)).Valid →
      Subgroup.closure (⋃ I : Finset (Fin m), ⋃ (_ : I.card = 3),
        {g : GL (Fin m) F.K | g ∈ suG σ 1 ∧ ∀ i j, (i ∉ I ∨ j ∉ I) →
          (g : Matrix (Fin m) (Fin m) F.K) i j = (1 : Matrix (Fin m) (Fin m) F.K) i j}) =
        suG σ 1) :
    FactorH1 F := by
  -- The parabolic of index prime to `p` makes the passage through `U_n` (with `hgen`), the
  -- generation by transvections ([Taylor92, Thms 10.20, 10.23]) and perfectness (`hperf`)
  -- unnecessary.
  let _ := hperf
  let _ := hgen
  have hV' : (ClForm.unitary σ H).Valid := hU ▸ hV
  have hS' : (ClForm.unitary σ H).Stable := hU ▸ hS
  obtain ⟨hσ1, hσ, -, -⟩ := hV'
  have h2 : (2 : F.K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : F.K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff F.K p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h')
  obtain ⟨m, k, HZ, Q, Q', hm, hHZ, hdet, haniso, hQ1, hQ2, hQ⟩ :=
    P6Unit.unitary_witt_basis hp σ H (hU ▸ hV) hS'
  refine P6Unit.factorH1_of_allH1 p F σ H hU ?_
  refine P6Unit.allH1_conj p hQ1 hQ2 hQ ?_
  refine P6Unit.allH1_of_relIndex (P6Unit.parab_le_suI σ hσ HZ hHZ hdet h2)
    (P6Unit.unitary_parabolic_index hp σ hσ hσ1 HZ hHZ hdet haniso) ?_
  exact P6Unit.allH1_parab σ h2 HZ (P6Unit.unitary_levi_h1 (by omega) σ hgl)
    (P6Unit.unitary_radical_center hp hm σ hσ hσ1 HZ hHZ hdet haniso)
    (P6Unit.unitary_radical_odd hp hm σ hσ hσ1 HZ hHZ hdet haniso)

end GroupIso.Classical
