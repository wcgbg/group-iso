import GroupIso.Classical.Alg.ReprRed
import GroupIso.MatrixGroup.Alg.HomogLists

/-!
# The kernel presentation of Step 1 of `family:representation-reduction`: the algorithm

The last paragraph of the characteristic-two construction in the proof of
`family:representation-reduction` ("The kernel presentation and bounds"):
once `I`, `E` and `π` are computed and `ker π` is known to be a direct sum of natural, dual and
trivial modules, "for each such type `U`, solve intertwining equations for a basis of
`Hom_D(U, ker π)`, and successively choose maps whose images are not contained in the sum already
constructed. Simplicity makes each new image disjoint from that sum. Gaussian elimination
therefore computes the direct-sum isomorphism in the statement in polynomial time."

Here `ker π = K / den(I)` with `K = {y ∈ num(I) : π y ∈ den(E)}`, and a map `U → ker π` is an
`n × u` matrix `X` (`n = dim I`, `u = dim U`) with

* `X x ∈ num(I)` for all `x` (`N_A X = 0`, where the rows of `N_A` span the annihilator of the
  numerator vectors: `annL`);
* `π X x ∈ den(E)` (`N_E π X = 0`);
* for every listed generator `g_j`: `X ρ_U(g_j) x - ρ_I(g_j) X x ∈ den(I)` (`N_I X Q_j - N_I A_j X
  Q'_j = 0` with `(Q_j, Q'_j) = (g_j, 1)` for the natural type, `(1, g_jᵀ)` for the dual type, which
  avoids inverting `g_j`, and `(1, 1)` for the trivial type).

All conditions have the form `P X Q - P' X Q' = 0` and are solved by one linear system
(`pqRows`, `solMats`). The greedy choice (`kerStep`) keeps a map when one of its columns is
outside the span of `den(I)` and of the columns kept so far.

* `annL`, `trL`, `rmulW`, `pqCoef`, `pqRow`, `pqRows`, `solMats`, `condsOf`;
* `qsTriv`, `qsNat`, `qsDual`: the generator conditions of the three kinds of type;
* `kerItems`: all candidate maps, with their types and column counts;
* `kerStep`, `kerAlgT`, `kerAlg`: the greedy choice and the computed kernel presentation.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg

/-- The rows of a basis of the annihilator `{w : s ⬝ w = 0 for all listed s}` of the listed vectors
of length `n`. -/
def annL (p n : ℕ) (S : List FVec) : FMat := FpLA.kernel p S.length n S

/-- The transpose of a listed `u × u` matrix. -/
def trL (u : ℕ) (M : FMat) : FMat :=
  (List.range u).map fun i => (List.range u).map fun j => [velt (M.getD j []) i]

/-- The product of a listed `n × m` matrix and a listed `m × k` matrix over `F_p`. -/
def rmulW (p n m k : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun i => (List.range k).map fun j => [dotRow p A i (colOf m B j) m]

/-- The coefficient of the unknown `X_{s c}` in the entry `(k, l)` of `P X Q - P' X Q'`. -/
def pqCoef (p : ℕ) (P Q P' Q' : FMat) (k l s c : ℕ) : ℕ :=
  (FpLA.entry p P k s * FpLA.entry p Q c l + (p - FpLA.entry p P' k s * FpLA.entry p Q' c l % p)) %
    max p 1

/-- The coefficient row of the entry `(k, l)` of `P X Q - P' X Q'` in the unknowns `X_{s c}` of an
`n × u` matrix, `t = s u + c`. -/
def pqRow (p n u : ℕ) (P Q P' Q' : FMat) (k l : ℕ) : FVec :=
  (List.range (n * u)).map fun t => [pqCoef p P Q P' Q' k l (t / u) (t % u)]

/-- The linear system `P X Q = P' X Q'` for the listed conditions `(r, P, Q, P', Q')`, where `P`
and `P'` have `r` rows. -/
def pqRows (p n u : ℕ) (cs : List (ℕ × FMat × FMat × FMat × FMat)) : FMat :=
  cs.flatMap fun c => (List.range c.1).flatMap fun k => (List.range u).map fun l =>
    pqRow p n u c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 k l

/-- A basis of the solutions `X` (`n × u` matrices) of the system. -/
def solMats (p n u : ℕ) (cs : List (ℕ × FMat × FMat × FMat × FMat)) : List FMat :=
  (FpLA.kernel p (pqRows p n u cs).length (n * u) (pqRows p n u cs)).map (vecToMatR n u)

/-- The conditions for a map `X : U → ker π` with `u = dim U`: `N_A X = 0`, `N_E π X = 0` (with `rA`
and `rE` rows), and the listed generator conditions `rest`. -/
def condsOf (u rA : ℕ) (NA : FMat) (rE : ℕ) (NEpi : FMat)
    (rest : List (ℕ × FMat × FMat × FMat × FMat)) : List (ℕ × FMat × FMat × FMat × FMat) :=
  (rA, NA, idMatL u, [], []) :: (rE, NEpi, idMatL u, [], []) :: rest

/-- The generator conditions `N_I X = (N_I A_j) X` of the trivial type (`NIA` lists the products
`N_I A_j`). -/
def qsTriv (G : ℕ) (NI : FMat) (NIA : List FMat) : List (ℕ × FMat × FMat × FMat × FMat) :=
  (List.range G).map fun j => (NI.length, NI, idMatL 1, NIA.getD j [], idMatL 1)

/-- The generator conditions `N_I X g_j = (N_I A_j) X` of the natural type of a factor
(dimension `d`), whose generator matrices `g_j` are listed in `col`. -/
def qsNat (col : List FMat) (d : ℕ) (NI : FMat) (NIA : List FMat) :
    List (ℕ × FMat × FMat × FMat × FMat) :=
  (List.range col.length).map fun j => (NI.length, NI, col.getD j [], NIA.getD j [], idMatL d)

/-- The generator conditions `N_I X = (N_I A_j) X g_jᵀ` of the dual type of a factor
(dimension `d`), whose generator matrices `g_j` are listed in `col`. -/
def qsDual (col : List FMat) (d : ℕ) (NI : FMat) (NIA : List FMat) :
    List (ℕ × FMat × FMat × FMat × FMat) :=
  (List.range col.length).map fun j =>
    (NI.length, NI, idMatL d, NIA.getD j [], trL d (col.getD j []))

/-- The candidate maps of one type: each solution `X`, with the type and the number `u` of
columns. -/
def itemsOf (τ : Option (ℕ × Bool)) (u : ℕ) (Xs : List FMat) :
    List (Option (ℕ × Bool) × ℕ × FMat) :=
  Xs.map fun X => (τ, u, X)

/-- **All candidate maps** `U → ker π`, for the trivial type and the natural and dual types of
every factor: the bases of the solution spaces. The arguments are `p`, the dimensions `d_i`, the
generators, `dim I`, `dim E`, the action matrices on `I`, the numerator and denominator vectors of
`I`, the denominator vectors of `E`, and `π`. -/
def kerItemsT (p : ℕ) (dims : List ℕ) (gens : List (List FMat)) (n nE : ℕ) (acts : List FMat)
    (A BI BE : List FVec) (pi : FMat) : List (Option (ℕ × Bool) × ℕ × FMat) :=
  let NA := annL p n A
  let NE := annL p nE BE
  let NI := annL p n BI
  let NEpi := rmulW p NE.length nE n NE pi
  let NIA := (List.range gens.length).map fun j => rmulW p NI.length n n NI (acts.getD j [])
  itemsOf none 1 (solMats p n 1
      (condsOf 1 NA.length NA NE.length NEpi (qsTriv gens.length NI NIA))) ++
    (List.range dims.length).flatMap fun i =>
      itemsOf (some (i, false)) (dims.getD i 0) (solMats p n (dims.getD i 0)
          (condsOf (dims.getD i 0) NA.length NA NE.length NEpi
            (qsNat (gens.map fun r => r.getD i []) (dims.getD i 0) NI NIA))) ++
        itemsOf (some (i, true)) (dims.getD i 0) (solMats p n (dims.getD i 0)
          (condsOf (dims.getD i 0) NA.length NA NE.length NEpi
            (qsDual (gens.map fun r => r.getD i []) (dims.getD i 0) NI NIA)))

/-- **One step of the greedy choice**: keep the candidate `(τ, u, X)`, as the kernel summand
`(τ, 1, X)`, when one of its `u` columns is outside the span of the vectors kept so far (initially
the denominator vectors of `I`); then add its columns. New summands are put in front. -/
def kerStep (p n : ℕ) (st : List (Option (ℕ × Bool) × ℕ × FMat) × List FVec)
    (it : Option (ℕ × Bool) × ℕ × FMat) : List (Option (ℕ × Bool) × ℕ × FMat) × List FVec :=
  if (List.range it.2.1).all fun c => FpLA.memSpan p n st.2 (colOfR n it.2.2 c) then st
  else ((it.1, 1, it.2.2) :: st.1, st.2 ++ (List.range it.2.1).map (colOfR n it.2.2))

/-- The greedy choice among all candidates, from the denominator vectors `BI` of `I`. -/
def kerAlgT (p : ℕ) (dims : List ℕ) (gens : List (List FMat)) (n nE : ℕ) (acts : List FMat)
    (A BI BE : List FVec) (pi : FMat) : List (Option (ℕ × Bool) × ℕ × FMat) :=
  ((kerItemsT p dims gens n nE acts A BI BE pi).foldl (kerStep p n) ([], BI)).1

/-- **The computed kernel presentation** of an answer `o` of an instance `I`. -/
def kerAlg (I : ReprRedInst) (o : ReprRedOut) : List (Option (ℕ × Bool) × ℕ × FMat) :=
  kerAlgT I.p I.dims I.gens o.modI.dim o.modE.dim o.modI.act o.modI.A o.modI.B o.modE.B o.pi

end GroupIso.W7Cogen
