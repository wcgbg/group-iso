import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PCall

/-!
# The self-dual pattern: the compatible field-value maps of the projected operators

`sd_field_sys` (moved unchanged from `TTI2/Deep/W20PNoFail/Steps.lean`, now proved): the
construction of `tensor:compatible-field-quotients` (construction `tensor:compatible-field-quotients`) for
the projected operators of `tensor:projected-pairing-contractions` in the
self-dual pattern of `tensor:affine-reduction`, by the algorithm
`W20PNoFail.fsP` (`TTI2/Deep/W20PNoFail/PCall.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Module Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC lcC1)
open GroupIso.W12Cubic (Dh)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Jz (commSub)
open GroupIso.W16T3b (lamM)
open GroupIso.W17Bal (needT slcN)
open GroupIso.W18Paired (tupM jSl nZ)
open QTMTInst (encFMat encFVec)

/-- **The compatible field-value maps of the projected operators in the self-dual pattern**
(`tensor:compatible-field-quotients`, statement of `tensor:compatible-field-quotients`,
the construction `tensor:compatible-field-quotients`, applied to the projected operators `D_{v} = P_v M_T(ξ_v) P_v` of
`tensor:projected-pairing-contractions`, statement of `tensor:projected-pairing-contractions`, proof of `tensor:projected-pairing-contractions`, as used in `tensor:affine-reduction`).

There is `C₁` such that for every threshold constant `C ≥ C₁` and every orientation `i < 3` there
is a polynomial-time algorithm `fs` computing, on every call `g`, a size `L` and three lists `es`,
`lx`, `ly` of `L × L` matrices such that, for every root parameter `R` and every call `f` on which
Step G7 runs, at the comparison `g = W9Deep.tCall C f`, after the direct tests, in the self-dual
pattern (all three pairs paired, `allPB`), if neither the source nor the target has a failing triple
of admissible marks in the Lean projected tuple test (`W18Paired.tupM = false`), then for every
representation `ρ` of the call, with `𝕂 = End_D̂(V_j)` (`j = othJ i`, `D̂ = W12Cubic.Dh`), the
insertions `jSl C g i l`, `jSl C g i j` of the other pairs and `N₀ = W18Paired.nZ C g i`, there are
a subalgebra `K ≤ Mat_L(F_p)` that is a field and a ring map `ε : 𝕂 → K` such that

* `es` lists exactly the images `ε(c)`, `c ∈ 𝕂`;
* `λ_x = lamM lx` is a compatible field-value system of the projected operators of the source
  (`W20PNoFail.PSys`): for every triple `𝒱` of admissible marks, a ring map from the projected tuple
  algebra `B_{x,𝒱}` to `K` extending `ε`, mapping each `P_v` to `1` and each `P_v M_x(ξ_v) P_v` to
  `λ_x(ξ_v)`, whose kernel annihilates at least `needT = f (a - ⌊a/32⌋)` dimensions;
* the same for the target and `λ_y = lamM ly`, in the same field `K` over the same `ε`.

Proof (`tensor:compatible-field-quotients`, `tensor:projected-pairing-contractions`): no failing triple gives a field quotient with a
large annihilator for every triple algebra; these quotients are compatible (the kernels are
determined by the large annihilators) and embed in one field of degree dividing
`f lcm(1, …, a)` over `F_p` (the Chinese remainder argument of `W18FMaps.greedy_crt`); the image of
`P_v` is `1` because the annihilator is not inside `ker P_v = U_v` (of dimension at most `2f`); the
value of `P_v M(ξ) P_v` does not depend on the mark above `ξ` and is linear in `ξ`, because two
projected operators at the same `ξ` and the additive defect of three of them differ by operators of
rank at most `12 f < need` lying in the triple algebra (every mark `ξ ≠ 0` has an admissible mark,
`W20PNoFail.sd_marks`). The algorithm is `W20PNoFail.fsP`: the list algorithm `W19FSys.fsGen`
run on the projected operators of chosen admissible marks of the unit vectors, whose singleton and
pair algebras lie in the projected tuple algebras; correctness is `W20PNoFail.fsP_spec`
(`W20PNoFail.exists_psys_fieldT`, `W20PNoFail.ggreedy_spec12`, `W20PNoFail.fsGen_pspec`). -/
theorem sd_field_sys : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ i < 3,
    ∃ fs : CallSt → ℕ × List FMat × List FMat × List FMat,
    ComputableInPolyTime fs encCallSt (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFMat) (encList encFMat)))) ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → allPB C (tCall C f).1 = true →
      tupM C (tCall C f).1 (tCall C f).1.x = false →
      tupM C (tCall C f).1 (tCall C f).1.y = false →
      ∀ [Fact (tCall C f).1.field.p.Prime]
        (ρ : (k : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d k))
          (Fin ((tCall C f).1.d k)) (ZMod (tCall C f).1.field.p)),
        (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ →
      ∃ (K : Subalgebra (ZMod (tCall C f).1.field.p)
          (Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1) (ZMod (tCall C f).1.field.p)))
        (_ : IsField K) (ε : commSub (Dh C (tCall C f) ρ) (ρ (othJ i)) →+* K),
        (∀ c, ∃ e ∈ (fs (tCall C f)).2.1,
          decMat (decFp (tCall C f).1.field.p) (fs (tCall C f)).1 (fs (tCall C f)).1 e =
            ((ε c : K) : Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1)
              (ZMod (tCall C f).1.field.p))) ∧
        (∀ e ∈ (fs (tCall C f)).2.1, ∃ c,
          decMat (decFp (tCall C f).1.field.p) (fs (tCall C f)).1 (fs (tCall C f)).1 e =
            ((ε c : K) : Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1)
              (ZMod (tCall C f).1.field.p))) ∧
        PSys (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
          (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) (needT C (tCall C f).1 i)
          (slcN (tCall C f).1.d i
            (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.x)) K ε
          (lamM (tCall C f).1.field.p (fs (tCall C f)).1 ((tCall C f).1.d i)
            (fs (tCall C f)).2.2.1) ∧
        PSys (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
          (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) (needT C (tCall C f).1 i)
          (slcN (tCall C f).1.d i
            (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D (tCall C f).1.y)) K ε
          (lamM (tCall C f).1.field.p (fs (tCall C f)).1 ((tCall C f).1.d i)
            (fs (tCall C f)).2.2.2) :=
  ⟨lcC1, fun C hC i hi => ⟨fsP C i, fsP_polyTime hC i,
    fun _ _ hf _ _ _ hall htx hty _ _ hρ => fsP_spec hC hi hf hall htx hty hρ⟩⟩


end GroupIso.W20PNoFail
