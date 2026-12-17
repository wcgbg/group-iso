import GroupIso.Classical.OddWhole.Basic
import GroupIso.Classical.OddWhole.Sym.Transport

/-!
# `family:odd-whole-hom`: symplectic factors

`family:odd-whole-hom` (the Siegel-parabolic argument; "All symplectic dimensions were treated by the
Siegel-parabolic argument above", `family:odd-whole-hom`). Split verbatim from `GroupIso/Classical/OddChar.lean`
(2026-11-21, before the P6 wave); statements unchanged. `OddChar.lean` re-exports the whole
development. The proof (step P6) is in `GroupIso/Classical/OddWhole/Sym/`, namespace
`GroupIso.Classical.P6Sym`:

* `Sym/Basic.lean`: transport of `H^1 = 0`, central elements, symplectic bases;
* `Sym/Semilinear.lean`: additive equivariant maps from symmetric matrices (`family:parabolic-hom`
  for prime-field maps, `family:parabolic-hom`);
* `Sym/Parabolic.lean`, `Sym/Index.lean`: the Siegel parabolic of `Sp(J0)` and its index;
* `Sym/Core.lean`: `H^1 = 0` for `Sp(J0)` on `Mat(2m, K)`;
* `Sym/Transport.lean`: from `Sp(J0)` to `Sp(J)`, duals and twists.
-/

namespace GroupIso.Classical

open Matrix

/-- **Step of `family:odd-whole-hom`: symplectic factors** (`family:odd-whole-hom`).
Proved from `family:finite-gl` (i) (`hgl`, on the Siegel Levi `GL(m, K)`, `n = 2m`), following
the paper. In a symplectic basis (`P6Sym.exists_sympl_change`, `P6Sym.spEquiv`), and with
`V ≅ V^*` and twists reduced modulo `[K : F_p]` (`P6Sym.clPairRep_h1_of_untwisted`),
`V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}` becomes `Mat(2m, K)` with `g · X = g^{[a]} X (g^{[b]})ᵀ` for
`Sp(J0)` (`P6Sym.sp0_pairRep_h1`): the Siegel parabolic `P = GL(m, K) ⋉ Sym(m)` has index
`≡ 1 (mod p)` (`P6Sym.parP_index_modEq`), so restriction to `P` is injective
(`group:restriction-average`); a cocycle is normalized on the Levi (`hgl`, `P6Sym.levi_h1`); its
radical grades are additive equivariant maps from the parameter module `Γ²(E)`, which
`family:parabolic-hom` (`parabolic_gamma_iff`, `dual_any_hom_zero`, applied to the semilinear
components of `family:parabolic-hom`, `P6Sym.exists_semilinear_decomp`) reduces to `Z ↦ a Z^{[i]}`
when the two twists match and to `0` otherwise; that value is the coboundary of the first-half
projector (`P6Sym.radical`). The basic modules `V^{[r]}`, `(V^{[r]})^*` have no first cohomology
because `-1 ∈ Sp(J)` acts by `-1` (`P6Sym.natRep_sp_h1`). Only `n ≥ 20` of the stable range is
used. -/
theorem odd_whole_hom_symplectic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : ClFactor p)
    (J : Matrix (Fin F.n) (Fin F.n) F.K) (hJ : F.form = .symplectic J) (hV : F.form.Valid)
    (hS : F.form.Stable) (hgl : FiniteGLH1 p F.K) : FactorH1 F := by
  have hn : 64 ≤ F.n := hS.1
  rw [hJ] at hV
  have he := P6Sym.log_card_pos (K := F.K) (p := p)
  unfold FactorH1
  rw [hJ]
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => P6Sym.natRep_sp_h1 p hp J r d⟩
  exact P6Sym.clPairRep_h1_of_untwisted p hV.2.2 r₁ d₁ r₂ d₂
    (P6Sym.clPairRep_untwisted_h1 p hp J hV (by omega) hgl (Nat.mod_lt _ he) (Nat.mod_lt _ he))

end GroupIso.Classical
