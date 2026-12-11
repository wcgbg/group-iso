import GroupIso.ThreeTensor.Alg3.CubicSucc
import GroupIso.ThreeTensor.Alg3.CubicHomMain

/-!
# The detected part of the equation on `M`: the two steps

`tensor:completing-equation-m` ("Completing the equation on `M`", in the proof of
`thm:deg3`), for one coset, in the cover `Ĥ` (`Alg3.HeadInst`). The paper's construction has two
steps; each is a named statement here, and `Alg3.head_cubic` is their composition
(`Alg3/HeadSolve.lean`).

* `detected_equations` (`tensor:completing-equation-m`; `cubic:detection`, and
  `cubic:head-detection`): the targets `C_j = T_j/J(T_j)`, the bases of
  `Hom_D(M, C_j)` stacked into `F`, `M₂ = ker F` (its preimage `N₂` in `N`), and for each basis
  map `f` the point `b_f` with `f(c_M(g)) = g b_f - b_f`. The output is `N₂` and, for each `f`,
  one instance of `cubic:pairing-transport` (`PairingInst`) on the full group `Ĥ`, with points
  `f(x) + b_f` and `f(y) + b_f`, whose transporters intersect to the transporter modulo `N₂`.
  Proved in `Alg3/CubicHom*.lean` (`detected_equations_alg`) from the algorithmic sub-step
  `cubic_detection` (`Alg3/CubicDetect.lean`), the targets of `cubic:detection`.
* `successive_pairing` (`tensor:completing-equation-m`, `transport:successive`, `prelim:successive-equations`): the
  intersection of the transporters of a list of pairing instances over one group, by imposing
  them successively, each on the coset returned by the previous ones, with
  `cubic:pairing-transport`. Proved in `Alg3/CubicSucc.lean` (`successive_pairing_alg`).

The definitions `withGroup` and `PTr` are in `Alg3/CubicDefs.lean`.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM GroupIso Matrix
open GroupIso.ThreeTensor.Alg (FibPre quotInst NUsp PairingSolver)
open GroupIso.ThreeTensor.Alg3 (HeadInst LowOK)

/-- **The detected equations** (`tensor:completing-equation-m`, with `cubic:detection`,
`cubic:head-detection`, and the cover convention of `tensor:completing-equation-m`; proved
in `Alg3/CubicHomMain.lean` as `detected_equations_alg`, from the algorithmic sub-step
`cubic_detection`). On a valid `HeadInst` `y` with `D ≠ 1`, compute an
`Ĥ`-invariant `N₂` with `P ≤ N₂ ≤ N` such that `M₂ = N₂/P` is of degree at most two (`LowOK`),
and a list of instances of `cubic:pairing-transport` on the group `Ĥ` whose transporters
intersect, inside `Ĥ`, to the transporter modulo `N₂`:

1. `cubic:detection` gives the targets `C_j = T_j/J(T_j)`, `T_j` a tensor product of three
   natural or dual modules, `J(T_j)` the image of the insertion map of the invariant pairings
   `B_i` (`cubic_detection`); bases of `Hom_D(M, C_j)` are computed by linear algebra (`homFs`,
   the solutions of the generator conditions `homRowsP`) and `N₂` is the preimage in `N` of the
   common kernel `M₂` of all these maps (`n2P`; `cubic:head-detection`).
2. For each basis map `f : M → C_j`, the generator equations `f(c_M(s)) = (ρ_{C_j}(s) - 1) b_f`
   are solved (consistent by `H^1(D, C_j) = 0`), so that `f(c_M(g)) = g b_f - b_f` for all `g`,
   and the equation `g b_f = b_f + f(t)` becomes the pairing instance with points `f(x) + b_f`
   and `f(y) + b_f` modulo `J(T_j)` (`bOf`, `eqPI`). -/
theorem detected_equations :
    ∃ alg : HeadInst → List FVec × List PairingInst,
      ComputableInPolyTime alg HeadInst.enc
        (encPair (encList QTMTInst.encFVec) (encList PairingInst.enc)) ∧
      ∀ y : HeadInst, y.Valid → y.NonTrivial →
        FibPre y.base (alg y).1 ∧ LowOK y (alg y).1 ∧
        (∀ I ∈ (alg y).2, (withGroup (Alg2.hGrp y.base) I).Valid) ∧
        ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ch,
          (quotInst y.base (alg y).1).CocycleOK (decFp y.p) ρ ch → ∀ σ ∈ y.base.H,
            (σ ∈ (quotInst y.base (alg y).1).Trans (decFp y.p) ρ ch ↔
              ∀ I ∈ (alg y).2, σ ∈ PTrG (Alg2.hGrp y.base) I) :=
  detected_equations_alg

/-- **Imposing pairing equations successively** (`tensor:completing-equation-m`, with
`transport:successive`, `prelim:successive-equations`, and `cubic:pairing-transport`; proved
in `Alg3/CubicSucc.lean` as `successive_pairing_alg`). Given a permutation group `G` and a list of
instances of `cubic:pairing-transport` that are valid over `G`, compute the intersection of their
transporters inside `G`: impose the equations one at a time, each on the coset `w ⟨gs⟩` returned
by the previous ones (the instance restricted to `⟨gs⟩`, with the target pulled back by `w⁻¹`),
multiply the answers, and keep a succinct generating set of each returned stabilizer. -/
theorem successive_pairing (hP : PairingSolver) :
    ∃ alg : List PairingInst × PermGrp → TransOut,
      ComputableInPolyTime alg (encPair (encList PairingInst.enc) PermGrp.enc) QTMTInst.encOut ∧
      ∀ (Is : List PairingInst) (G : PermGrp), PermsOK G.m G.gens →
        (∀ I ∈ Is, (withGroup G I).Valid) →
        TransOutSpec (genGroup G.m G.gens) {σ | ∀ I ∈ Is, σ ∈ PTrG G I}
          (alg (Is, G)) :=
  successive_pairing_alg hP

end GroupIso.ThreeTensor.W3Cubic
