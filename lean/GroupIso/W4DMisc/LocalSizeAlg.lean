import GroupIso.W4DMisc.AffOps
import GroupIso.W4DMisc.SpanClose
import GroupIso.GroupIsoSec.ModuleTransport.Twist
import GroupIso.Cited.Algorithmic.KantorLuks90

/-!
# The algorithm of `transport:local-size` for a symbolic affine group

`transport:local-size` ("The stated operations for a symbolic additive group"), with the kernel
identity of `prelim:homomorphism-kernels` and the permutation-group operations of `struct:permutation-operations`.

For `S = ⟨(v_i, σ_i)⟩ ≤ M⁺ ⋊ G`:

1. `rhoMat`: `ρ(σ)` for `σ ∈ G`, by a membership program in the generators of `G` evaluated on
   the listed matrices; `gData` lists the data `(v_i, ρ(σ_i))` of the generators of `S`.
2. `presOut`: a presentation of `π(S) = ⟨σ_i⟩` (`Cited.kl90_presentation` with `K = 1`), with
   representatives `g_j` computed by a program in the `σ_i`; `lifts` evaluates that program on the
   generators of `S`, giving lifts `e_j ∈ S` of the `g_j`.
3. `relVecs`: the relators evaluated on the lifts; `corrVecs`: the corrections `x_i w_i(e)⁻¹`,
   where `w_i` is a membership program for `σ_i` in the `g_j`. Both lie in `S ∩ M`.
4. `kerBasis`: the closure of their span under the matrices `ρ(σ_i)^{±1}` (`spanClose`), a basis of
   `S ∩ M` by the kernel identity.
5. `sElem I σ`: an element of `S` over `σ ∈ π(S)`, by a membership program in the `σ_i`.
6. The outputs: the generators themselves (lifts generating `π(S)`), the basis, the membership
   answer, a compressed generating set (`Cited.sims71_succinctGens` on `π(S)`, with the basis),
   generators of `S ∩ π⁻¹(J)` (lifts of the generators of `J`, with the basis), and a solution
   of the correction equation in `span(basis)`.

`lsAlg_polyTime` proves polynomial time.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  Turing.MultiTapeTM ComputableInPolyTime

section Alg

variable (memb : PermGrp × List ℕ → Option SLP) (pres : QuotGrp → ElemsOut × List QuotGrp.Word)
  (succ : PermGrp → List ℕ)

variable (I : AffGroupInst)

/-- The parameters `(p, n)`. -/
abbrev lsPar : APar := (I.p, I.n)

/-- The group `G`, as a permutation group. -/
abbrev gGrp : PermGrp := ⟨I.m, I.gGens⟩

/-- The permutations `σ_i` of the generators of `S`. -/
def sPerms : List (List ℕ) := I.sGens.map Prod.snd

/-- The group `π(S) = ⟨σ_i⟩`. -/
abbrev sGrp : PermGrp := ⟨I.m, sPerms I⟩

/-- `ρ(σ)` for `σ ∈ G`. -/
def rhoMat (σ : List ℕ) : FMat := (matOps.evalL (I.p, I.n) I.act (slpOf memb (gGrp I) σ)).headD []

/-- The data `(v, ρ(σ))` of a listed pair. -/
def genData (q : FVec × List ℕ) : AData := (normVecP I.p I.n q.1, rhoMat memb I q.2)

/-- The data of the generators of `S`. -/
def gData : List AData := I.sGens.map (genData memb I)

/-- The presentation of `π(S)`. -/
def presOut : ElemsOut × List QuotGrp.Word := pres ⟨I.m, sPerms I, []⟩

/-- The lifts `e_j ∈ S` of the representatives `g_j`. -/
def lifts : List AData := affEval (lsPar I) (gData memb I) (presOut pres I).1.2

/-- The relators evaluated on the lifts. -/
def relVecs : List FVec :=
  (presOut pres I).2.map fun w => (affWord (lsPar I) (lifts memb pres I) w).1

/-- The correction of a listed pair: `v - v'` for the lift `(v', σ)` of `w_σ(e)`. -/
def corrVec (q : FVec × List ℕ) : FVec :=
  vecAddP I.p I.n q.1 (vecNegP I.p I.n ((affEval (lsPar I) (lifts memb pres I)
    (slpOf memb ⟨I.m, (presOut pres I).1.1⟩ q.2)).headD (affOne (lsPar I))).1)

/-- The corrections of the generators of `S`. -/
def corrVecs : List FVec := I.sGens.map (corrVec memb pres I)

/-- The matrices `ρ(σ_i)` and `ρ(σ_i)⁻¹`. -/
def kerMats : List FMat :=
  (gData memb I).map Prod.snd ++ (gData memb I).map fun a => matInvP I.p I.n a.2

/-- **A basis of `S ∩ M`.** -/
def kerBasis : List FVec :=
  spanClose I.p I.n (kerMats memb I) (relVecs memb pres I ++ corrVecs memb pres I)

/-- The data of an element of `S` over `σ ∈ π(S)`. -/
def sElem (σ : List ℕ) : AData :=
  (affEval (lsPar I) (gData memb I) (slpOf memb (sGrp I) σ)).headD (affOne (lsPar I))

/-- The membership answer. -/
def membAns : Bool :=
  (memb (sGrp I, I.query.2)).isSome &&
    FpLA.memSpan I.p I.n (kerBasis memb pres I)
      (vecAddP I.p I.n I.query.1 (vecNegP I.p I.n (sElem memb I I.query.2).1))

/-- A vector of `M`, as a pair with the identity permutation. -/
def idPair (b : FVec) : FVec × List ℕ := (b, List.range I.m)

/-- The compressed generating set. -/
def compressed : List (FVec × List ℕ) :=
  (succ (sGrp I)).map (fun i => I.sGens.getD i ([], [])) ++ (kerBasis memb pres I).map (idPair I)

/-- Generators of `S ∩ π⁻¹(J)`. -/
def jOut : List (FVec × List ℕ) :=
  I.jGens.map (fun l => ((sElem memb I l).1, l)) ++ (kerBasis memb pres I).map (idPair I)

/-- The matrix `A B`, `B` the matrix with columns the basis vectors. -/
def corrMat : FMat :=
  I.corrA.map fun row => (kerBasis memb pres I).map fun b => [dotP I.p I.n row b]

/-- `Σ_j c_j b_j`. -/
def combo (p n : ℕ) (B : List FVec) (c : FVec) : FVec :=
  (List.range n).map fun i => [dotP p B.length c (B.map fun b => b.getD i [])]

/-- The solution of the correction equation. -/
def corrSol : Option FVec :=
  (FpLA.solve I.p I.corrA.length (kerBasis memb pres I).length (corrMat memb pres I) I.corrB).map
    (combo I.p I.n (kerBasis memb pres I))

/-- **The algorithm.** -/
def lsAlg : AffGroupInst.Out :=
  (I.sGens, kerBasis memb pres I, membAns memb pres I, compressed memb pres succ I,
    jOut memb pres I, corrSol memb pres I)

end Alg

end GroupIso.W4DMisc
