import GroupIso.Classical.OddWhole.UnitaryMem

/-!
# `family:odd-whole-hom`, special unitary factors: the two radical properties

The predicates `RadCenterProp` and `RadOddProp` of the radical steps `unitary_radical_center` and
`unitary_radical_odd` (`family:odd-whole-hom`), namespace `GroupIso.Classical.P6Unit`.
Moved unchanged from `UnitaryRadical.lean`, so that the proofs of the two steps
(`UnitaryRadNat.lean`) can use them.
-/

namespace GroupIso.Classical.P6Unit

open Matrix

variable {K : Type} [Field K] {m k : ℕ}

/-- A module `ρ` of `GL(E ⊕ Z ⊕ E^∨)` has the **center property** for `(σ, H_Z)`: every function
that is a cocycle on the parabolic `P₀` and vanishes on the Levi agrees on the center
`u(0, B)`, `Bᴴ = -B`, with the coboundary of a Levi-fixed vector. -/
def RadCenterProp {W : Type*} [AddCommGroup W] [Module K W] (ρ : Representation K (GL (Idx m k) K) W)
    (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K) : Prop :=
  ∀ c : GL (Idx m k) K → W, CocOn ρ (parab m k σ HZ) c → (∀ g ∈ leviSub m k σ, c g = 0) →
    ∃ b : W, (∀ g ∈ leviSub m k σ, ρ g b = b) ∧ ∀ g ∈ centerSet σ, c g = ρ g b - b

/-- A module `ρ` of `GL(E ⊕ Z ⊕ E^∨)` has the **odd property** for `(σ, H_Z)`: every function
that is a cocycle on the parabolic `P₀` and vanishes on the Levi and on the center `u(0, B)`
agrees on the elements `u(X, 0)` with the coboundary of a vector fixed by the Levi and the
center. -/
def RadOddProp {W : Type*} [AddCommGroup W] [Module K W] (ρ : Representation K (GL (Idx m k) K) W)
    (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K) : Prop :=
  ∀ c : GL (Idx m k) K → W, CocOn ρ (parab m k σ HZ) c → (∀ g ∈ leviSub m k σ, c g = 0) →
    (∀ g ∈ centerSet σ, c g = 0) →
    ∃ D : W, (∀ g ∈ leviSub m k σ, ρ g D = D) ∧ (∀ g ∈ centerSet σ, ρ g D = D) ∧
      ∀ g ∈ radXSet σ HZ, c g = ρ g D - D

end GroupIso.Classical.P6Unit
