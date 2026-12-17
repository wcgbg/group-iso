import GroupIso.F2Enc.Span
import GroupIso.F2Enc.Joint
import GroupIso.Cited.Algorithmic.KantorLuks90
import GroupIso.GroupIsoSec.ModuleTransport.Twist

/-!
# Transporters in the original encoding with an additive kernel: the algorithm

`prelim:group-encoding`, `prelim:homomorphism-kernels` (kernels from a presentation,
[Luks92, Lemma 4.2]), `prelim:translations-from-linear-kernel` (`transport:translation-kernel`: removing translations of a linear
kernel) and `transport:local-size` (proof of `transport:local-size`, "An additive kernel in the input group").

For an instance `I : QTMTSymInst S` and an algorithm `A` for the permutation-group form of the
transporter problem:

1. `lamGens I`: the permutations of the generators on `X` (`GroupIso/F2Enc/Joint.lean`); they
   generate the visible image `J = λ(H)`, and `K = ker λ ≤ A = ker π` acts trivially on every `V_i`.
2. `presO`: a presentation of `J` (`Cited.kl90_presentation` with trivial `K`), `lifts`: its
   generators lifted to `H` by the program in the generators; `relC`: the relators evaluated on
   the lifts; `corrC`: the corrections `s w_s(e)⁻¹` of the generators (`w_s` a membership program,
   `Cited.sims71_membership`). By the kernel identity of `prelim:homomorphism-kernels` their normal closure
   is `K`.
3. `basis`: the closure of their span of additive coordinates under conjugation by the generators
   and their inverses (`kerB`), a list of elements of `K` whose coordinates span `η(K)`.
4. `Jinst`: the permutation-group instance for `J` acting on `Q / E`, `E = c(K)` the translations
   of the kernel (`prelim:translations-from-linear-kernel`: "Define `τ : K_lin → W⁺` by `τ(u) = c_u`, and put
   `E = τ(K_lin)`"): the same tensor data, the group `⟨lamGens⟩` and the denominator `P + E`.
5. The answer of `A` on `Jinst`, lifted to `H` (`transport:translation-kernel`): an element over
   each answered permutation (`liftE`), corrected by an element of `K` so that it maps `x` to
   the target modulo `P` exactly (`fixE`, a linear equation in the translations of the basis), and
   generators of `ker τ` (`kerGensC`).
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2

variable {S : GrpEncScheme} (memb : PermGrp × List ℕ → Option SLP)
  (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (A : QTMTInst → TransOut)
  (I : QTMTSymInst S)

/-- The presentation of `J`. -/
def presO : ElemsOut × List QuotGrp.Word := pres ⟨mX I, lamGens I, []⟩

/-- The lifts `e_j ∈ H` of the generators of the presentation. -/
def lifts : List (Car S) := cEval (par I) (carGens I) (presO pres I).1.2

/-- The relators evaluated on the lifts. -/
def relC : List (Car S) := (presO pres I).2.map (cWord (par I) (lifts pres I))

/-- The element `w_σ(e)` over `σ ∈ J`, for a membership program in the presentation generators. -/
def overE (σ : List ℕ) : Car S :=
  (cEval (par I) (lifts pres I) (slpOf memb ⟨mX I, (presO pres I).1.1⟩ σ)).headD (cOne (par I))

/-- The corrections `s w_s(e)⁻¹` of the generators. -/
def corrC : List (Car S) :=
  (List.range I.gensE.length).map fun j =>
    cMul (par I) ((carGens I).getD j (cOne (par I)))
      (cInv (par I) (overE memb pres I ((lamGens I).getD j [])))

/-- The generators and their inverses. -/
def gsPM : List (Car S) := carGens I ++ (carGens I).map (cInv (par I))

/-- **A basis of the additive kernel `K = ker λ`**, with its elements. -/
def basis : List (Car S) :=
  kerB (par I) I.a (gsPM I) (relC pres I ++ corrC memb pres I)

/-- The translations of the basis elements. -/
def vB : List FVec := (basis memb pres I).map fun b => b.2.2.2

/-- **The permutation-group instance for `J` acting on `N / (P + E)`.** -/
def Jinst : QTMTInst :=
  { I.B with m := mX I, gens := lamGens I, P := I.B.P ++ vB memb pres I }

/-- An element of `H` over `σ ∈ J`, by a membership program in the generators. -/
def liftE (σ : List ℕ) : Car S :=
  (cEval (par I) (carGens I) (slpOf memb (jGrp I) σ)).headD (cOne (par I))

/-- The dimension `D` of `Z`, read from `x`. -/
abbrev dimD : ℕ := I.B.x.length

/-- `α_h(z) - w = L_h z + c_h - w` for the carried element `h`. -/
def resid (h : Car S) (z w : FVec) : FVec :=
  vecAddP I.B.field.p (dimD I) (vecAddP I.B.field.p (dimD I)
    (matVecP I.B.field.p (dimD I)
      (tensorMatP I.B.field.p (dimD I) I.B.dims h.2.1 h.2.2.1 (shapeT I.B.shape)) z) h.2.2.2)
    (vecNegP I.B.field.p (dimD I) w)

/-- The matrix with the listed columns. -/
def colsMat (D : ℕ) (cols : List FVec) : FMat :=
  (List.range D).map fun i => cols.map fun v => v.getD i []

/-- The matrix with columns the translations of the basis and the spanning vectors of `P`. -/
def corrM : FMat := colsMat (dimD I) (vB memb pres I ++ I.B.P)

/-- The number of its columns. -/
def corrN : ℕ := (vB memb pres I ++ I.B.P).length

/-- **The correction** of a carried element `h` with `α_h(z) - w ∈ P + E`: `k h` for `k ∈ K` with
`c_k ≡ -(α_h(z) - w)` modulo `P`. -/
def fixE (h : Car S) (z w : FVec) : Car S :=
  match FpLA.solve I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)
      (vecNegP I.B.field.p (dimD I) (resid I h z w)) with
  | some γ => cMul (par I) (cComb (par I) (basis memb pres I) γ) h
  | none => h

/-- **Generators of `ker τ`** (`τ(k) = c_k` modulo `P`): the products `∏ b_i^{γ_i}` for the
kernel vectors `γ` of `corrM`. -/
def kerGensC : List (Car S) :=
  (FpLA.kernel I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)).map
    (cComb (par I) (basis memb pres I))

/-- **The algorithm.** -/
def symAlg : QTMTSymInst.Out S :=
  (A (Jinst memb pres I)).map fun wg =>
    ((fixE memb pres I (liftE memb I wg.1) I.B.x I.B.y).1,
      wg.2.map (fun σ => (fixE memb pres I (liftE memb I σ) I.B.x I.B.x).1) ++
        (kerGensC memb pres I).map Prod.fst)

end GroupIso.F2Enc
