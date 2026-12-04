import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Alg

/-!
# Compatible field-value systems from listed operators: the list algorithm

The construction of `tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`, the construction
`tensor:compatible-field-quotients`), as the list algorithm of `W18FMaps.fsAlg` made independent of the tensor
reductions: its input is an `FSIn`, holding the prime `p`, the matrix size `n`, the number `d₀` of
unit vectors of the marks, the budget, the threshold `need` of the annihilators, a listed basis
`bF` of the scalar field `𝔽 ≤ Mat_n(F_p)`, and, for each of the two tensors, the listed operators
`O(e_t)` of the unit vectors `e_t` of the marks.

* `FSIn`, `FSIn.enc`: the instances and their encoding;
* `gbX`, `gqX`, `gjX`, `ggX`: the basis of the algebra `⟨𝔽, A, B⟩` of two listed operators, its
  matrix factors (`struct:algebra`, `Cited.ron90_quotient`), the selected factor of size one with
  an annihilator of dimension at least `need`, and its defining polynomial;
* `gqF`, `gjF`: the factors of `𝔽` and the first one of size one;
* `gpolys`, `gkData`, `gkPres`, `grootL`: the polynomials of the adjoined fields, the field `𝕂`
  with one recorded root of each (`W18FMaps.kField`);
* `gepsE`, `gvalE`, `gextOK`, `gcandY`, `gcandX`, `gpairOK`, `gstep`, `ggreedy`: the embedding of
  `𝔽`, the embedding tests and the greedy choice of the values on the unit vectors;
* `fsGen`: the size `L = [𝕂 : F_p]`, the images `ε(bᵢ)` and the two lists of values.

Not a numbered environment.
-/

namespace GroupIso.W19FSys

open Turing.MultiTapeTM
open GroupIso.W15T23 (quotA entL)
open GroupIso.W18FMaps (selJ piE evalE frobIt regL kField)
open GroupIso.ThreeTensor.Alg2 (envBasis)

/-- **An instance of the construction**: the prime `p`, the matrix size `n`, the number `d₀` of unit
vectors of the marks, the budget, the annihilator threshold `need`, a listed basis `bF` of the
scalar field `𝔽`, and the listed operators `O_x(e_t)`, `O_y(e_t)` of the unit vectors for the two
tensors. -/
structure FSIn where
  p : ℕ
  n : ℕ
  d0 : ℕ
  budget : ℕ
  need : ℕ
  bF : List FMat
  ox : List FMat
  oy : List FMat

namespace FSIn

/-- Instances as tuples. -/
def equivTuple : FSIn ≃ ℕ × ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat where
  toFun P := (P.p, P.n, P.d0, P.budget, P.need, P.bF, P.ox, P.oy)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of the tuples. -/
noncomputable abbrev encTuple : ℕ × ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
      (encList QTMTInst.encFMat)))))))

/-- The encoding of instances. -/
noncomputable def enc : FSIn ↪ List Bool := encOfEquiv equivTuple encTuple

end FSIn

variable (P : FSIn)

/-! ### The field quotients of the listed algebras -/

/-- A basis of `⟨𝔽, A, B, 0⟩` for two listed operators `S = (A, B)`. -/
noncomputable def gbX (S : FMat × FMat) : List FMat :=
  envBasis P.p P.n (P.bF ++ [S.1, S.2, []])

/-- The matrix factors of the algebra (`struct:algebra`). -/
noncomputable def gqX (S : FMat × FMat) : AlgInst.QuotOut :=
  quotA ⟨P.p, P.n, gbX P S, P.budget⟩

/-- The selected factor: the first factor of size one with an annihilator of dimension at least
`need`. -/
noncomputable def gjX (S : FMat × FMat) : ℕ :=
  selJ P.need P.p P.n (gbX P S) (gqX P S)

/-- The defining polynomial of the selected factor (`[]` if there is none). -/
noncomputable def ggX (S : FMat × FMat) : List ℕ :=
  (gqX P S).2.1.getD (gjX P S) []

/-- The matrix factors of `𝔽` (`struct:algebra`, for the basis `bF`). -/
noncomputable def gqF : AlgInst.QuotOut :=
  quotA ⟨P.p, P.n, P.bF, P.budget⟩

/-- The first factor of size one of `𝔽`. -/
noncomputable def gjF : ℕ :=
  ((List.range (gqF P).1.length).filter fun j => ((gqF P).1.getD j 0 == 1)).headD
    (gqF P).1.length

/-! ### The field `𝕂` -/

/-- The polynomials of the adjoined fields: `𝔽`, the singletons for the two tensors, then the
ordered pairs for the two tensors (index `k d₀ + i`). -/
noncomputable def gpolys : List (List ℕ) :=
  [(gqF P).2.1.getD (gjF P) []] ++
    ((List.range P.d0).map fun i => ggX P (P.ox.getD i [], [])) ++
    ((List.range P.d0).map fun i => ggX P (P.oy.getD i [], [])) ++
    ((List.range (P.d0 * P.d0)).map fun t =>
      ggX P (P.ox.getD (t / P.d0) [], P.ox.getD (t % P.d0) [])) ++
    ((List.range (P.d0 * P.d0)).map fun t =>
      ggX P (P.oy.getD (t / P.d0) [], P.oy.getD (t % P.d0) []))

/-- The degree cap `budget⁸`. -/
def gcap : ℕ := P.budget ^ 8

/-- **The field `𝕂` with the recorded roots.** -/
noncomputable def gkData : List ℕ × List FElt :=
  kField P.p (gcap P) P.budget (gpolys P)

/-- The presentation of `𝕂`. -/
noncomputable def gkPres : FieldPres := ⟨P.p, (gkData P).1⟩

theorem gkPres_eq : gkPres P = ⟨P.p, (gkData P).1⟩ := rfl

/-- The recorded root with index `t`. -/
noncomputable def grootL (t : ℕ) : FElt := (gkData P).2.getD t []

/-- The image `ε(bᵢ)` of the `i`-th basis element of `𝔽`. -/
noncomputable def gepsE (i : ℕ) : FElt :=
  evalE (gkPres P) (entL (gqF P) i (gjF P)) (grootL P 0)

/-! ### The tests and the greedy choice -/

/-- The value `τ_y(π(M))` in `𝕂` of a listed matrix of the algebra of `S`. -/
noncomputable def gvalE (S : FMat × FMat) (y : FElt) (M : FMat) : FElt :=
  evalE (gkPres P) (piE P.p P.n (gbX P S) (gqX P S) (gjX P S) M) y

/-- The embedding `τ_y` extends `ε` on the basis of `𝔽`. -/
noncomputable def gextOK (S : FMat × FMat) (y : FElt) : Bool :=
  (List.range P.bF.length).all fun l => gvalE P S y (P.bF.getD l []) == gepsE P l

/-- The candidate generator images: the Frobenius conjugates of the recorded root `t`. -/
noncomputable def gcandY (S : FMat × FMat) (t : ℕ) : List FElt :=
  (List.range (FieldPres.deg ⟨P.p, ggX P S⟩)).map fun k => frobIt (gkPres P) k (grootL P t)

/-- The candidate values of `λ(eᵢ)` for the listed operators `os`. -/
noncomputable def gcandX (os : List FMat) (i t : ℕ) : List FElt :=
  ((gcandY P (os.getD i [], []) t).filter fun y => gextOK P (os.getD i [], []) y).map
    fun y => gvalE P (os.getD i [], []) y (os.getD i [])

/-- **The pair test**: the pair quotient of `(eₖ, eᵢ)` has an embedding extending `ε` with the
values `xk`, `x`. -/
noncomputable def gpairOK (os : List FMat) (k i t : ℕ) (xk x : FElt) : Bool :=
  (gcandY P (os.getD k [], os.getD i []) t).any fun y =>
    gextOK P (os.getD k [], os.getD i []) y &&
      (gvalE P (os.getD k [], os.getD i []) y (os.getD k []) == xk) &&
      (gvalE P (os.getD k [], os.getD i []) y (os.getD i []) == x)

/-- One greedy step. -/
noncomputable def gstep (os : List FMat) (o1 o2 : ℕ) (xs : List FElt) (i : ℕ) : List FElt :=
  xs ++ [((gcandX P os i (o1 + i)).filter fun x => (List.range i).all fun k =>
    gpairOK P os k i (o2 + k * P.d0 + i) (xs.getD k []) x).headD []]

/-- **The values `λ(eᵢ)`**, `i < d₀`, chosen greedily. -/
noncomputable def ggreedy (os : List FMat) (o1 o2 : ℕ) : List FElt :=
  (List.range P.d0).foldl (gstep P os o1 o2) []

/-- **The algorithm**: `L = [𝕂 : F_p]`, the matrices `ε(bᵢ)`, `λ_x(eᵢ)` and `λ_y(eᵢ)`. -/
noncomputable def fsGen : ℕ × List FMat × List FMat × List FMat :=
  ((gkPres P).deg,
    (List.range P.bF.length).map (fun i => regL (gkPres P) (gepsE P i)),
    (ggreedy P P.ox 1 (1 + 2 * P.d0)).map (regL (gkPres P)),
    (ggreedy P P.oy (1 + P.d0) (1 + 2 * P.d0 + P.d0 * P.d0)).map (regL (gkPres P)))

end GroupIso.W19FSys
