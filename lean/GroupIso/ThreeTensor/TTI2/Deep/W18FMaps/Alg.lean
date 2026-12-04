import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Kap
import GroupIso.MTC.Alg.Arith

/-!
# The compatible field-value systems of Step T3: the list algorithm

The construction of `tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`) as used in
`tensor:ordinary-field-maps` (`tensor:T3-proof`), as a list algorithm.

* **Field quotients.** For the algebra `𝔽 = End_D(A₂)` (basis `bF`) and for the algebras
  `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` of the singletons `S = (eᵢ)` and pairs `S = (eₖ, eᵢ)` of unit vectors of
  `A₁`, for both tensors, `struct:algebra` (`Cited.ron90_quotient`) gives the matrix factors of
  `𝓑_S / rad 𝓑_S`; we select the first factor of size one whose annihilator has dimension at least
  `f (a - r)` (`selJ`, as in the test of Step T2), and for `𝔽` the first factor of size one.
* **The field `𝕂`** (`tensor:compatible-field-quotients`). Starting from `F_p`, each selected field `F_p[x]/(g)` is
  adjoined in turn: the commutative algebra spanned by the Kronecker products of the regular
  representations of the current field `F_p[z]/(G)` and of `F_p[x]/(g)` (the tensor product of the
  two fields) is decomposed by `struct:algebra`, and its first factor is the new field `F_p[z]/(G')`,
  a compositum of degree `lcm(deg G, deg g)` (`tensStep`). The images of the old generator and of
  the root of `g` are recorded, so that every adjoined field comes with one root of its defining
  polynomial in `𝕂` (`kField`).
* **Embeddings** (`tensor:compatible-field-quotients`). The embedding `ε : 𝔽 → 𝕂` evaluates the quotient of `𝔽` at
  its recorded root. For each unit vector `eᵢ` in turn, the candidates for `λ(eᵢ)` are the values
  `τ(O(eᵢ))` for the embeddings `τ` of the singleton quotient that extend `ε` (the Frobenius
  conjugates of the recorded root); the first candidate compatible with every earlier `λ(eₖ)` (the
  pair quotient of `(eₖ, eᵢ)` has an embedding extending `ε` with these two values) is chosen
  (`greedy`). This replaces the explicit Frobenius corrections by the Chinese remainder theorem
  (used in the proof, `W18FMaps.Greedy`).
* `fsAlg`: the size `L = [𝕂 : F_p]`, the images `ε(bᵢ)` and the values `λ_T(eᵢ)`, `λ_{T'}(eᵢ)` as
  matrices of the regular representation of `𝕂`.

Not a numbered environment.
-/

namespace GroupIso.W18FMaps

open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.W15T23 (trL fBL nL quotA needL entL degL annDim)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP matInvP elt unitV)
open GroupIso.GroupIsoSec.ModAlg (velt)
open GroupIso.MTC.Alg (rd addE mulE)
open GroupIso.ThreeTensor.Alg2 (envBasis flatM)

/-! ### Arithmetic in a presented field -/

/-- `Σᵢ cᵢ eᵢ` for listed coefficients `cᵢ ∈ F_p` and field elements `eᵢ`, the first `N`
coefficients, each reduced modulo `p`. -/
def combE (p N : ℕ) (cs : FVec) (es : List FElt) : FElt :=
  (List.range N).map fun k =>
    (List.range es.length).foldl (fun acc i => (acc + velt cs i * (es.getD i []).getD k 0) % max p 1) 0

/-- The value `e(y) = Σ_k e_k y^k` of a polynomial `e` over `F_p` at an element `y` of the field
`F`, by Horner's rule, in normal form. -/
def evalE (F : FieldPres) (e y : FElt) : FElt :=
  e.reverse.foldl (fun acc c => rd F (addE (mulE F acc y) [c])) (rd F [])

/-- `y^p`. -/
def frobE (F : FieldPres) (y : FElt) : FElt :=
  (List.range F.p).foldl (fun acc _ => mulE F acc y) (rd F [1])

/-- `y^(p^k)`. -/
def frobIt (F : FieldPres) (k : ℕ) (y : FElt) : FElt :=
  (List.range k).foldl (fun acc _ => frobE F acc) (rd F y)

/-- **The regular representation**: the matrix of multiplication by `e` in the power basis
`1, θ, …, θ^(f-1)` of `F`. -/
def regL (F : FieldPres) (e : FElt) : FMat :=
  (List.range F.deg).map fun k => (List.range F.deg).map fun j =>
    [(FqLA.red F (List.replicate j 0 ++ e)).getD k 0]

/-- The Kronecker product of an `n₁ × n₁` and an `n₂ × n₂` matrix over `F_p` (index
`i = i₁ n₂ + i₂`). -/
def kronL (p n1 n2 : ℕ) (A B : FMat) : FMat :=
  (List.range (n1 * n2)).map fun i => (List.range (n1 * n2)).map fun j =>
    [(elt A (i / n2) (j / n2) * elt B (i % n2) (j % n2)) % max p 1]

/-- The power `θ^a` as a field element. -/
def powL (a : ℕ) : FElt := List.replicate a 0 ++ [1]

/-! ### Adjoining a field -/

/-- The basis `θ^a ⊗ θ'^b` (index `a m + b`) of the tensor product of `F` and `F'` (degrees `D`
and `m`), as Kronecker products of the regular representations. -/
def tensBasis (F F' : FieldPres) : List FMat :=
  (List.range (F.deg * F'.deg)).map fun i =>
    kronL F.p F.deg F'.deg (regL F (powL (i / F'.deg))) (regL F' (powL (i % F'.deg)))

/-- The matrix factors of the tensor product (`struct:algebra`). -/
noncomputable def tensQ (F F' : FieldPres) (budget : ℕ) : AlgInst.QuotOut :=
  quotA ⟨F.p, F.deg * F'.deg, tensBasis F F', budget⟩

/-- The image in the first factor of the element `Σ_a z_a θ^a` of `F` (images of `θ^a ⊗ 1`). -/
def transE (F F' : FieldPres) (q : AlgInst.QuotOut) (z : FElt) : FElt :=
  combE F.p (degL q 0) (z.map fun a => [a])
    ((List.range F.deg).map fun a => entL q (a * F'.deg) 0)

/-- The image in the first factor of the root `θ'` of `F'` (images of `1 ⊗ θ'^b`). -/
def newRoot (F F' : FieldPres) (q : AlgInst.QuotOut) : FElt :=
  combE F.p (degL q 0) ((FqLA.red F' [0, 1]).map fun a => [a])
    ((List.range F'.deg).map fun b => entL q b 0)

/-- **One adjunction step.** The state is the defining polynomial `G` of the current field and
the recorded roots. For a polynomial `g` of positive degree, if the first factor of the tensor
product has size one and degree at most `cap`, the new field is that factor, the old roots are
transported, and the root of `g` is recorded; otherwise the field is kept and a dummy root is
recorded. -/
noncomputable def tensStep (p cap budget : ℕ) (st : List ℕ × List FElt) (g : List ℕ) :
    List ℕ × List FElt :=
  if 0 < (FieldPres.deg ⟨p, g⟩) ∧ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget).1.getD 0 0 = 1 ∧
      degL (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) 0 ≤ cap then
    ((((tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget).2.1.getD 0 []).map fun a => a % max p 1),
      (st.2.map fun z => transE ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) z) ++
        [newRoot ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget)])
  else (st.1, st.2 ++ [[]])

/-- **The field `𝕂`** generated by the listed fields, with one recorded root of each. -/
noncomputable def kField (p cap budget : ℕ) (gs : List (List ℕ)) : List ℕ × List FElt :=
  gs.foldl (tensStep p cap budget) ([0, 1], [])

/-! ### The field quotients of the listed algebras -/

variable (C : ℕ)

/-- **The operator `O(v) = (Nᵀ)^{-1} C_v(X)ᵀ`** for a listed tensor `X`. -/
noncomputable def opX (I : QTMTInst) (X v : FVec) : FMat :=
  matMulP I.field.p (I.d 1) (matInvP I.field.p (I.d 1) (trL (I.d 1) (nL C I)))
    (trL (I.d 1) (GroupIso.W11DeepT.cM I.field.p (I.d 0) (I.d 1) (I.d 2) v X))

/-- A basis of `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` for the tensor `X`. -/
noncomputable def bX (I : QTMTInst) (X : FVec) (S : FVec × FVec) : List FMat :=
  envBasis I.field.p (I.d 1) (fBL C I ++ [opX C I X S.1, opX C I X S.2, opX C I X []])

/-- The matrix factors of `𝓑_S / rad 𝓑_S` (`struct:algebra`). -/
noncomputable def qX (I : QTMTInst) (X : FVec) (S : FVec × FVec) : AlgInst.QuotOut :=
  quotA ⟨I.field.p, I.d 1, bX C I X S, I.budget⟩

/-- **The selected factor**: the first factor of size one with an annihilator of dimension at least
`need` (its index, or `t` if there is none). -/
noncomputable def selJ (need p n : ℕ) (Bs : List FMat) (out : AlgInst.QuotOut) : ℕ :=
  ((List.range out.1.length).filter fun j =>
    (out.1.getD j 0 == 1) && decide (need ≤ annDim p n Bs out j)).headD out.1.length

/-- The selected factor of `𝓑_S`. -/
noncomputable def jX (I : QTMTInst) (X : FVec) (S : FVec × FVec) : ℕ :=
  selJ (needL C I) I.field.p (I.d 1) (bX C I X S) (qX C I X S)

/-- The defining polynomial of the selected factor of `𝓑_S` (`[]` if there is none). -/
noncomputable def gX (I : QTMTInst) (X : FVec) (S : FVec × FVec) : List ℕ :=
  (qX C I X S).2.1.getD (jX C I X S) []

/-- The matrix factors of `𝔽` (`struct:algebra`, for the basis `bF`). -/
noncomputable def qF (I : QTMTInst) : AlgInst.QuotOut :=
  quotA ⟨I.field.p, I.d 1, W17FMaps.bF C I, I.budget⟩

/-- The first factor of size one of `𝔽`. -/
noncomputable def jF (I : QTMTInst) : ℕ :=
  ((List.range (qF C I).1.length).filter fun j => ((qF C I).1.getD j 0 == 1)).headD
    (qF C I).1.length

/-- The coordinates of the listed matrix `M` in the listed basis `Bs` (`F_p`-linear solve). -/
noncomputable def coordL (p n : ℕ) (Bs : List FMat) (M : FMat) : FVec :=
  (FpLA.solve p (n * n) Bs.length
    ((List.range (n * n)).map fun r => Bs.map fun B => [velt (flatM p n B) r]) (flatM p n M)).getD []

/-- The image `π_j(M) ∈ K_j` of a listed matrix `M` of the algebra with basis `Bs`, in the
factor `j` of size one: `Σᵢ cᵢ π_j(bᵢ)` for the coordinates `cᵢ` of `M`. -/
noncomputable def piE (p n : ℕ) (Bs : List FMat) (q : AlgInst.QuotOut) (j : ℕ) (M : FMat) : FElt :=
  combE p (degL q j) (coordL p n Bs M) ((List.range Bs.length).map fun i => entL q i j)

/-! ### The data of the field `𝕂` -/

/-- The unit vector `eᵢ` of `A₁`. -/
def eV (d0 i : ℕ) : FVec := unitV d0 i

/-- The polynomials of the adjoined fields: `𝔽`, the singletons for `T` and `T'`, then the
ordered pairs for `T` and `T'` (index `k d₀ + i`). -/
noncomputable def polysL (I : QTMTInst) : List (List ℕ) :=
  [(qF C I).2.1.getD (jF C I) []] ++
    ((List.range (I.d 0)).map fun i => gX C I I.x (eV (I.d 0) i, [])) ++
    ((List.range (I.d 0)).map fun i => gX C I I.y (eV (I.d 0) i, [])) ++
    ((List.range (I.d 0 * I.d 0)).map fun t =>
      gX C I I.x (eV (I.d 0) (t / I.d 0), eV (I.d 0) (t % I.d 0))) ++
    ((List.range (I.d 0 * I.d 0)).map fun t =>
      gX C I I.y (eV (I.d 0) (t / I.d 0), eV (I.d 0) (t % I.d 0)))

/-- The degree cap `budget⁸` (`lcm(1, …, n) ≤ 2^{8n} ≤ (p^n)^8`). -/
def capL (I : QTMTInst) : ℕ := I.budget ^ 8

/-- **The field `𝕂` with the recorded roots.** -/
noncomputable def kData (I : QTMTInst) : List ℕ × List FElt :=
  kField I.field.p (capL I) I.budget (polysL C I)

/-- The presentation of `𝕂`. -/
noncomputable def kPres (I : QTMTInst) : FieldPres := ⟨I.field.p, (kData C I).1⟩

theorem kPres_eq (I : QTMTInst) : kPres C I = ⟨I.field.p, (kData C I).1⟩ := rfl

/-- The recorded root with index `t`. -/
noncomputable def rootL (I : QTMTInst) (t : ℕ) : FElt := (kData C I).2.getD t []

/-- The image `ε(bᵢ)` of the `i`-th basis element of `𝔽`. -/
noncomputable def epsE (I : QTMTInst) (i : ℕ) : FElt :=
  evalE (kPres C I) (entL (qF C I) i (jF C I)) (rootL C I 0)

/-! ### The tests -/

/-- The value `τ_y(π(M))` in `𝕂` of a listed matrix of `𝓑_S`, for the embedding `τ_y` of the
selected factor sending its generator to `y`. -/
noncomputable def valE (I : QTMTInst) (X : FVec) (S : FVec × FVec) (y : FElt) (M : FMat) : FElt :=
  evalE (kPres C I) (piE I.field.p (I.d 1) (bX C I X S) (qX C I X S) (jX C I X S) M) y

/-- The embedding `τ_y` extends `ε` on the basis of `𝔽`. -/
noncomputable def extOK (I : QTMTInst) (X : FVec) (S : FVec × FVec) (y : FElt) : Bool :=
  (List.range (W17FMaps.bF C I).length).all fun l =>
    valE C I X S y ((W17FMaps.bF C I).getD l []) == epsE C I l

/-- The candidate generator images: the Frobenius conjugates `r^(p^k)` of the recorded root,
`k < deg g`. -/
noncomputable def candY (I : QTMTInst) (X : FVec) (S : FVec × FVec) (t : ℕ) : List FElt :=
  (List.range (FieldPres.deg ⟨I.field.p, gX C I X S⟩)).map fun k =>
    frobIt (kPres C I) k (rootL C I t)

/-- The candidate values of `λ(eᵢ)`: `τ_y(O(eᵢ))` for the conjugates `y` with `τ_y` extending `ε`. -/
noncomputable def candX (I : QTMTInst) (X : FVec) (i t : ℕ) : List FElt :=
  ((candY C I X (eV (I.d 0) i, []) t).filter fun y => extOK C I X (eV (I.d 0) i, []) y).map
    fun y => valE C I X (eV (I.d 0) i, []) y (opX C I X (eV (I.d 0) i))

/-- **The pair test**: the pair quotient of `(eₖ, eᵢ)` has an embedding extending `ε` with the values
`xk`, `x` (recorded root with index `t`). -/
noncomputable def pairOK (I : QTMTInst) (X : FVec) (k i t : ℕ) (xk x : FElt) : Bool :=
  (candY C I X (eV (I.d 0) k, eV (I.d 0) i) t).any fun y =>
    extOK C I X (eV (I.d 0) k, eV (I.d 0) i) y &&
      (valE C I X (eV (I.d 0) k, eV (I.d 0) i) y (opX C I X (eV (I.d 0) k)) == xk) &&
      (valE C I X (eV (I.d 0) k, eV (I.d 0) i) y (opX C I X (eV (I.d 0) i)) == x)

/-- One greedy step: the first candidate value of `λ(eᵢ)` compatible with the chosen values. The
singleton roots of `X` have indices `o₁ + i`, the pair roots `o₂ + k d₀ + i`. -/
noncomputable def greedyStep (I : QTMTInst) (X : FVec) (o1 o2 : ℕ) (xs : List FElt) (i : ℕ) :
    List FElt :=
  xs ++ [((candX C I X i (o1 + i)).filter fun x => (List.range i).all fun k =>
    pairOK C I X k i (o2 + k * I.d 0 + i) (xs.getD k []) x).headD []]

/-- **The values `λ(eᵢ)`**, `i < d₀`, chosen greedily. -/
noncomputable def greedy (I : QTMTInst) (X : FVec) (o1 o2 : ℕ) : List FElt :=
  (List.range (I.d 0)).foldl (greedyStep C I X o1 o2) []

/-- **The algorithm**: `L = [𝕂 : F_p]`, the matrices `ε(bᵢ)`, `λ_T(eᵢ)` and `λ_{T'}(eᵢ)`. -/
noncomputable def fsAlg (g : CallSt) : ℕ × List FMat × List FMat × List FMat :=
  ((kPres C g.1).deg,
    (List.range (W17FMaps.bF C g.1).length).map (fun i => regL (kPres C g.1) (epsE C g.1 i)),
    (greedy C g.1 g.1.x 1 (1 + 2 * g.1.d 0)).map (regL (kPres C g.1)),
    (greedy C g.1 g.1.y (1 + g.1.d 0) (1 + 2 * g.1.d 0 + g.1.d 0 * g.1.d 0)).map
      (regL (kPres C g.1)))

end GroupIso.W18FMaps
