import GroupIso.Classical.Alg.Cogen.W20.SqCoord
import GroupIso.Classical.Alg.Cogen.W20.Bridge

/-!
# The field data of a symplectic factor in characteristic two

A helper for `W19CogenTy.envCover0_symplectic` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSp`. For a symplectic factor `a` in characteristic two, the field data
of `W4Cogen` give: the defining field `L`, `|L| = 2^f`; the natural representation `ρ` of `D` on
`L^{2m}` onto the isometry group `Sp(B)` of a nondegenerate alternating form `B` in the stable
range (`natRep_sp`); and coordinates `U` of the natural module. The square `V_a ⊗_{F_2} V_a` of
the natural module is the instance `sqJ I a false 0 0` of `W20CogenSL` (`𝒥`), with module
`Mat(d, F_2)` and `g` acting by `X ↦ R X Rᵀ`; over `L` it splits into the twisted products
`L^{2m} ⊗ (L^{2m})^{[j]}`, `j < f` (`W20CogenSL.psiE`).

* `SpSq`: the data.

No proofs.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL

/-- **The field data of a symplectic factor** `a` of `I`, for the square instance
`sqJ I a false 0 0`: the field `L`, `|L| = p^f`; the dimension `2m`, `m ≥ 32`; a nondegenerate
alternating form `B` in the stable range; the natural representation `ρ` of `D` onto `Sp(B)`; and
coordinates `U` of the natural module (`U R = ρ U` for the `F_p`-matrix `R` of `g`). -/
structure SpSq (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (L : Type) [Field L] [Fintype L]
    [CharP L I.p] where
  f : ℕ
  m : ℕ
  hf : Fintype.card L = I.p ^ f
  hf1 : 1 ≤ f
  hm : 32 ≤ m
  B : Matrix (Fin (2 * m)) (Fin (2 * m)) L
  hB : (ClForm.symplectic B).Valid
  hS : (ClForm.symplectic B).Stable
  ρ : (sqJ I a false 0 0).grp →* GL (Fin (2 * m)) L
  hmem : ∀ g, ρ g ∈ spG B
  hsurj : ∀ h ∈ spG B, ∃ g, ρ g = h
  U : Matrix (Fin (2 * m)) (Fin (I.d a)) L
  hU : CoordBij (p := I.p) U
  hint : ∀ g, U * (natMat (sqJ I a false 0 0) a false g).map cL =
    rhoM (sqJ I a false 0 0) ρ false g * U

end GroupIso.W21CogenSp
