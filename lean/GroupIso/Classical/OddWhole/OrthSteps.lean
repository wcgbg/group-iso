import GroupIso.Classical.OddWhole.OrthStd

/-!
# Orthogonal factors: the subgroups of the proof

Helpers for `GroupIso.Classical.odd_whole_hom_orthogonal` (`family:odd-whole-hom`), in the
standard coordinates of `OrthStd.lean` (`polarMat Q = stdB σ H`, `V = E ⊕ E^∨ ⊕ Z`, `dim E = m`
even):

* `leviSub`: the Levi `ℓ(SL_m(K))` as a subgroup of `Ω(Q)`; `radSet`: the radical
  `{u(Y, C)}` of the stabilizer of `E` (`family:odd-whole-hom`); `wΩ`: the isometry interchanging `E`
  and `E^∨` (`family:odd-whole-hom`).
* `pairRep`, `natRep`: the modules `V^{[r₁]} ⊗ V^{[r₂]}` (as `Mat(n, K)`) and `V^{[r]}` of
  `FactorH1` without duals.

The steps of the proof are in `OrthLevi.lean`, `OrthRadNat.lean`, `OrthRadPair.lean`,
`OrthGen.lean` and `OrthWitt.lean`. Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m k n : ℕ}
  (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n) (H : Matrix (Fin k) (Fin k) K)
  (Q : QuadraticForm K (Fin n → K))

/-- The two-sided module `V^{[r₁]} ⊗ V^{[r₂]}` of `Ω(Q)` on `Mat(n, K)`. -/
noncomputable abbrev pairRep (p : ℕ) [Fact p.Prime] [CharP K p] (r₁ r₂ : ℕ) :=
  Cited.clPairRep p (ClForm.orthogonal Q) r₁ false r₂ false

/-- The basic module `V^{[r]}` of `Ω(Q)`. -/
noncomputable abbrev natRep (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) :=
  matRep (Cited.clBasicHom p (ClForm.orthogonal Q) r false)

/-- The Levi `ℓ(SL_m(K))`, as a subgroup of `Ω(Q)`. -/
def leviSub : Subgroup (ClForm.orthogonal Q).derived :=
  ((slG K m).map (leviGL σ)).comap (ClForm.orthogonal Q).derived.subtype

/-- The radical `{u(Y, C) : C + Cᵀ + YᵀHY = 0}` of the stabilizer of `E`, as a subset of `Ω(Q)`
(`family:odd-whole-hom`). -/
def radSet : Set (ClForm.orthogonal Q).derived :=
  {u | ∃ (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K),
    Cᵀ + C + Yᵀ * H * Y = 0 ∧ (u : GL (Fin n) K) = radGL σ H Y C}

variable {σ H Q}

/-- The isometry `w` interchanging `E` and `E^∨`, as an element of `Ω(Q)`. -/
def wΩ (h2 : (2 : K) ≠ 0) (hQ : polarMat Q = stdB σ H) (hH : Hᵀ = H)
    (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J) (hJ2 : J * J = -1) :
    (ClForm.orthogonal Q).derived :=
  ⟨wGL σ J hJ2, wGL_mem_omegaG h2 hQ hH hJt hJ2⟩

end GroupIso.Classical.P6Orth
