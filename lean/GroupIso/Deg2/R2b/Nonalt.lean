import GroupIso.Deg2.R2b.SL
import GroupIso.Deg2.R2b.SU
import GroupIso.Deg2.R2b.Omega
import GroupIso.Deg2.R2.Classical

/-!
# The classical groups in the stable range are not alternating modulo their centres

`transport:structural-guarantees-recursive-data` ("Its quasisimple factors have nonalternating simple central quotients"),
whose parenthetical proof (added 2026-11-21) is the one formalized here; it is the case `a ≥ 64`
of the known list of isomorphisms between
classical and alternating groups [KL90, Prop 2.9.1], proved here.

`classical_nonalternating'`: if `T ≤ GL(a, K)`, `K = F_p[X]/(poly)` a valid presented field, is a
classical group in natural coordinates in the stable range (`IsClassicalMatrixGroup 64 32 T`),
then `T/Z(T)` is not isomorphic to any alternating group `Alt_n`.

Proof (for all four types, `SL.lean`, `Sp.lean`, `SU.lean`, `Omega.lean`): `T` contains an
elementary abelian unipotent subgroup `E ≅ (K^k, +)` meeting `Z(T)` trivially, with
`10 k ≥ a² + 2` and `k ≥ 324` (the radical of a maximal totally singular subspace, of dimension
`w ≥ (a - 2)/2`, `k = w (w - 1)/2`; for `SL` the block `⌊a/2⌋ × ⌈a/2⌉`). If `T/Z(T) ≅ Alt_n`, then
`E` embeds in `Sym(n)`, so `n ≥ p · log_p |E| = p f k` (`card_pow_le_of_faithful`), while
`n!/2 = |T/Z(T)| ≤ |GL_a(K)| < p^{f a²}`; these are incompatible (`factorial_gt`).
-/

namespace GroupIso.Deg2.R2b

open GroupIso.MatrixGroup

/-- **The classical groups in the stable range are not alternating** (elementary; used without
proof at `transport:structural-guarantees-recursive-data`). -/
theorem classical_nonalternating' {F : FieldPres} (hF : F.Valid) {a : ℕ}
    (T : Subgroup (GL (Fin a) F.K)) (hT : IsClassicalMatrixGroup 64 32 T) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible F.toPoly) := ⟨hF.irreducible⟩
  have : Finite F.K := GroupIso.Deg2.R2.finite_K hF
  let _ : Fintype F.K := Fintype.ofFinite F.K
  have hrank : Module.finrank (ZMod F.p) F.K = F.deg := by
    rw [Module.finrank_eq_card_basis (FqLA.powBasis hF), Fintype.card_fin]
  have hK : Fintype.card F.K = F.p ^ F.deg := by
    rw [Module.card_eq_pow_finrank (K := ZMod F.p), ZMod.card, hrank]
  have hf1 : 1 ≤ F.deg := hF.deg_pos
  obtain ⟨ha, hcases⟩ := hT
  rcases hcases with h | ⟨B, hBu, hskew, hdiag, -, h⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, -, h⟩ |
    ⟨Q, hQu, -, h⟩
  · exact sl_nonalt hK hf1 ha T h
  · exact sp_nonalt hK hf1 ha B hBu hskew hdiag T h
  · obtain ⟨heven, hσr⟩ := GroupIso.Deg2.R2.involution_eq hF σ hσ1 hσ2
    have hr : 2 ≤ F.p ^ (F.deg / 2) := by
      have h2 : 1 ≤ F.deg / 2 := by obtain ⟨m, hm⟩ := heven; omega
      calc 2 ≤ F.p := hF.prime.two_le
        _ = F.p ^ 1 := (pow_one _).symm
        _ ≤ F.p ^ (F.deg / 2) := Nat.pow_le_pow_right hF.prime.pos h2
    have hq : Fintype.card F.K = F.p ^ (F.deg / 2) * F.p ^ (F.deg / 2) := by
      rw [hK, ← pow_add]
      congr 1
      obtain ⟨m, hm⟩ := heven
      omega
    exact su_nonalt hK hf1 ha hr hq σ hσ1 hσ2 hσr B hBu hBh T h
  · exact omega_nonalt hK hf1 ha Q hQu T h

end GroupIso.Deg2.R2b
