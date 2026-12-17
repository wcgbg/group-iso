import GroupIso.MatrixGroup.Alternating
import GroupIso.MatrixGroup.Alg.Defs
import GroupIso.Repr.PermSLP
import GroupIso.GroupIsoSec.ModuleTransport.ListMat

/-!
# `app:matrix-alternating-realization`: the algorithm

`app:matrix-alternating-dominant`. The list-level algorithm realising the full alternating block action, for
`P = ⟨gP⟩ ≤ GL(n, p)` with a normal subgroup `S = ⟨gS⟩` acting as `U_a ⊗ F_p^m`, and a unary
budget at least `p^n`. Every candidate pair `(v, w)` of vectors is tried; a candidate is accepted
only after all the tests below pass, and the output is read from the first accepted candidate.

* **The roots and the letters** (`app:matrix-alternating-realization`). `O` is the `S`-orbit of `v` (for the genuine
  candidate, the coordinate differences `ε((e_j - e_k) ⊗ x)`), `G` the `S`-orbit of the pair
  `(v, w)` in `W ⊕ W` (`orbG`, through the block-diagonal matrices `dmat`). For a pair `(x, y) ∈ G`
  the star `starC x y` lists `x`, `y` and the `z ∈ O` with `(x, z), (y, z) ∈ G`, `z ≠ x + y`; the
  distinct stars are the letters (`starsOf`), and a matrix acts on them by images (`actSt`). This
  replaces the pairing graph of `app:matrix-alternating-realization` by the orbital of the pair `(v, w)`.
* **Coordinates** (`app:matrix-alternating-realization`). With the letter permutations `σ` of the
  generators of `S`, the maps `Φ : F_p^a → W` with `Φ e_{a-1} = 0`, `g Φ y = Φ (σ_g y)` for
  `y ∈ P_aug` and `Φ (P_aug ∩ F_p 1) = 0` are the kernel of a linear system (`phiRows`,
  `phiBasis`); a basis gives `ε : F_p^a ⊗ F_p^m → W` (`epsMat`).
* **The tests**: `ε` maps `P_aug ⊗ M` onto `W` (`kMat`, rank `n`) with kernel the constant tensors
  (`constPat`), `a ≥ 8`, `3 a m ≤ 4 n`, the letter permutations generate a group of order `a!/2`
  (with an order algorithm `ordA`, for `Cited.sims71_order`), and every generator `h` of `P` or `S`
  satisfies `h ε = ε (perm(π_h) ⊗ μ_h)` on `P_aug ⊗ M` (`chkEq`).
* **The letter permutation of a generator of `P`** (`app:matrix-alternating-realization`): the letter permutations
  `τ` of the conjugates `h s h⁻¹` of the generators of `S`, and the pair orbit of `(0, k)` under
  `(σ_s, τ_s)` (`pairOrb`, `psiOf`); `μ_h` by linear equations (`muOf`).
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup

/-! ### Vectors -/

/-- `x - y` modulo `p`. -/
def zsub (p x y : ℕ) : ℕ := (x + (p - y % p)) % max p 1

/-- The sum of two vectors. -/
def vadd (p n : ℕ) (v w : FVec) : FVec :=
  (List.range n).map fun i => [(velt v i + velt w i) % max p 1]

/-- Entrywise equality of two vectors of length `n` modulo `p`. -/
def vecEq (p n : ℕ) (v w : FVec) : Bool :=
  (List.range n).all fun i => velt v i % max p 1 == velt w i % max p 1

/-- The block-diagonal matrix `diag(g, g)` of size `2n`. -/
def dmat (p n : ℕ) (g : FMat) : FMat :=
  (List.range (n + n)).map fun i => (List.range (n + n)).map fun j =>
    [if i < n then (if j < n then FpLA.entry p g i j else 0)
      else (if j < n then 0 else FpLA.entry p g (i - n) (j - n))]

/-! ### Roots and letters -/

/-- The orbit of the pair `(v, w)` in `W ⊕ W`. -/
def orbG (p n bud : ℕ) (gS : List FMat) (v w : FVec) : List FVec :=
  Alg.orbit p (n + n) (bud * bud) (gS.map (dmat p n)) (v ++ w)

/-- The star through the pair `(x, y)`, as a sublist of `O`. -/
def starC (p n : ℕ) (O G : List FVec) (x y : FVec) : List FVec :=
  O.filter fun z => decide (z = x) || decide (z = y) ||
    (decide (x ++ z ∈ G) && decide (y ++ z ∈ G) && !decide (z = vadd p n x y))

/-- One step of erasing duplicates: keep `X` unless it was kept before. -/
def dedupStep {α : Type} [DecidableEq α] (acc : List α) (X : α) : List α :=
  if decide (X ∈ acc) then acc else acc ++ [X]

/-- The list without repetitions, in order of first occurrence. -/
def dedupL {α : Type} [DecidableEq α] (l : List α) : List α := l.foldl dedupStep []

/-- The distinct stars through the pairs of `G`. -/
def starsOf (p n : ℕ) (O G : List FVec) : List (List FVec) :=
  dedupL (G.map fun xy => starC p n O G (xy.take n) (xy.drop n))

/-- The image of a sublist of `O` under a matrix, as a sublist of `O`. -/
def imgC (p n : ℕ) (O : List FVec) (g : FMat) (X : List FVec) : List FVec :=
  O.filter fun z => X.any fun u => decide (mulVecF p n g u = z)

/-- The action of a matrix on the stars, as a list of images of `0, …, a - 1`. -/
def actSt (p n : ℕ) (O : List FVec) (st : List (List FVec)) (g : FMat) : List ℕ :=
  (List.range st.length).map fun i =>
    @List.idxOf _ instBEqOfDecidableEq (imgC p n O g (st.getD i [])) st

/-! ### Coordinates -/

/-- `1` or `0`. -/
def ind (b : Bool) : ℕ := if b then 1 else 0

/-- The row of the equation `(g Φ (e_k - e_{a-1}) - Φ (e_{σ k} - e_{σ (a-1)}))_i = 0`; the
unknown `Φ_{i' j}` has index `i' a + j`. -/
def eqRow (p n a : ℕ) (g : FMat) (σ : List ℕ) (k i : ℕ) : FVec :=
  (List.range (n * a)).map fun t =>
    [zsub p (FpLA.entry p g i (t / a) * ind (t % a == k) +
        ind (t / a == i && t % a == σ.getD (a - 1) 0))
      (FpLA.entry p g i (t / a) * ind (t % a == a - 1) + ind (t / a == i && t % a == σ.getD k 0))]

/-- The row of `Φ_{i, a-1} = 0`. -/
def lastRow (n a i : ℕ) : FVec := (List.range (n * a)).map fun t => [ind (t == i * a + (a - 1))]

/-- The row of `(Φ 1)_i = 0`. -/
def sumRow (n a i : ℕ) : FVec := (List.range (n * a)).map fun t => [ind (t / a == i)]

/-- The linear system of the coordinate maps `Φ`. -/
def phiRows (p n a : ℕ) (gS : List FMat) (σs : List (List ℕ)) : List FVec :=
  ((List.range gS.length).flatMap fun q => (List.range (a - 1)).flatMap fun k =>
      (List.range n).map fun i => eqRow p n a (gS.getD q []) (σs.getD q []) k i) ++
    (List.range n).map (lastRow n a) ++
    (if a % p == 0 then (List.range n).map (sumRow n a) else [])

/-- A basis of the coordinate maps. -/
def phiBasis (p n a : ℕ) (gS : List FMat) (σs : List (List ℕ)) : List FVec :=
  FpLA.kernel p (phiRows p n a gS σs).length (n * a) (phiRows p n a gS σs)

/-- The `n × a m` matrix of `ε`: the column `r + m j` is `Φ_r e_j`. -/
def epsMat (n a : ℕ) (N : List FVec) : FMat :=
  (List.range n).map fun i => (List.range (a * N.length)).map fun c =>
    [velt (N.getD (c % N.length) []) (i * a + c / N.length)]

/-- The entry `(i, r + m k)` of `kMat`. -/
def kEnt (p a m : ℕ) (E : FMat) (i c : ℕ) : ℕ :=
  zsub p (FpLA.entry p E i c) (FpLA.entry p E i (c % m + m * (a - 1)))

/-- The column `r + m k` of `kMat`: `ε ((e_k - e_{a-1}) ⊗ f_r)`. -/
def kCol (p n a m : ℕ) (E : FMat) (c : ℕ) : FVec :=
  (List.range n).map fun i => [kEnt p a m E i c]

/-- The `n × (a-1) m` matrix of `ε` on the basis `(e_k - e_{a-1}) ⊗ f_r` of `P_aug ⊗ M`. -/
def kMat (p n a m : ℕ) (E : FMat) : FMat :=
  (List.range n).map fun i => (List.range ((a - 1) * m)).map fun c => [kEnt p a m E i c]

/-- The coordinates `c` of `Σ c_{r + m k} (e_k - e_{a-1}) ⊗ f_r` describe a constant tensor. -/
def constPat (p a m : ℕ) (c : FVec) : Bool :=
  (List.range ((a - 1) * m)).all (fun t => velt c t % max p 1 == velt c (t % m) % max p 1) &&
    (List.range m).all fun r => a * velt c r % max p 1 == 0

/-- The `n × m` matrix of `z ↦ ε ((e_u - e_v) ⊗ z)`. -/
def rootMat (p n m : ℕ) (E : FMat) (u v : ℕ) : FMat :=
  (List.range n).map fun i => (List.range m).map fun r =>
    [zsub p (FpLA.entry p E i (r + m * u)) (FpLA.entry p E i (r + m * v))]

/-- The indicator vector of the columns `r + m k`, `k < a - 1`, of `kMat`. -/
def indV (m L r : ℕ) : FVec := (List.range L).map fun t => [ind (t % m == r)]

/-- When `p ∣ a`, the constant tensors `1 ⊗ f_r = Σ_k (e_k - e_{a-1}) ⊗ f_r` lie in `P_aug ⊗ M`;
the test that `ε` kills them. -/
def constZero (p n a m : ℕ) (K : FMat) : Bool :=
  !(a % p == 0) || (List.range m).all fun r => (List.range n).all fun i =>
    dotRow p K i (indV m ((a - 1) * m) r) ((a - 1) * m) == 0

/-- `ε ((e_{ψ k} - e_{ψ (a-1)}) ⊗ μ f_r)`. -/
def rhsVec (p n a m : ℕ) (E : FMat) (ψ : List ℕ) (μ : FMat) (k r : ℕ) : FVec :=
  (List.range n).map fun i =>
    [dotRow p (rootMat p n m E (ψ.getD k 0) (ψ.getD (a - 1) 0)) i (colOf m μ r) m]

/-- The test `h ε = ε (perm(ψ) ⊗ μ)` on the basis of `P_aug ⊗ M`. -/
def chkEq (p n a m : ℕ) (E h : FMat) (ψ : List ℕ) (μ : FMat) : Bool :=
  (List.range (a - 1)).all fun k => (List.range m).all fun r =>
    vecEq p n (mulVecF p n h (kCol p n a m E (r + m * k))) (rhsVec p n a m E ψ μ k r)

/-- The list lists a permutation of `0, …, a - 1`. -/
def isPerm (a : ℕ) (ψ : List ℕ) : Bool :=
  ψ.length == a && ψ.all (fun i => decide (i < a)) &&
    (List.range a).all fun i => (List.range a).all fun j => i == j || !(ψ.getD i 0 == ψ.getD j 0)

/-! ### The letter permutations of the generators of `P` -/

/-- All pairs of letters. -/
def allPairs (a : ℕ) : List (ℕ × ℕ) := (List.range a).flatMap fun i => (List.range a).map (i, ·)

/-- Membership of a pair in a list of pairs. -/
def pMem (P : List (ℕ × ℕ)) (ij : ℕ × ℕ) : Bool := P.any fun xy => xy.1 == ij.1 && xy.2 == ij.2

/-- The image of the pair `xy` under `(σ_q, τ_q)` is `ij`. -/
def pImg (σs τs : List (List ℕ)) (q : ℕ) (xy ij : ℕ × ℕ) : Bool :=
  (σs.getD q []).getD xy.1 0 == ij.1 && (τs.getD q []).getD xy.2 0 == ij.2

/-- The pair `ij` is the image of a pair of `P` under some `(σ_q, τ_q)`. -/
def pHit (σs τs : List (List ℕ)) (P : List (ℕ × ℕ)) (ij : ℕ × ℕ) : Bool :=
  (List.range σs.length).any fun q => P.any fun xy => pImg σs τs q xy ij

/-- One closure step of the orbit of pairs under `(σ_q, τ_q)`. -/
def pairStep (a : ℕ) (σs τs : List (List ℕ)) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (allPairs a).filter fun ij => pMem P ij || pHit σs τs P ij

/-- The orbit of the pair `(0, k₀)`. -/
def pairOrb (a : ℕ) (σs τs : List (List ℕ)) (k₀ : ℕ) : List (ℕ × ℕ) :=
  (List.range (a * a)).foldl (fun P _ => pairStep a σs τs P)
    ((allPairs a).filter fun ij => ij.1 == 0 && ij.2 == k₀)

/-- The map read from a list of pairs. -/
def psiOf (a : ℕ) (P : List (ℕ × ℕ)) : List ℕ :=
  (List.range a).map fun i => ((P.filter fun xy => xy.1 == i).headD (0, 0)).2

/-- `μ_h` by linear equations: the column `r` solves
`ε ((e_{ψ 0} - e_{ψ (a-1)}) ⊗ z) = h ε ((e_0 - e_{a-1}) ⊗ f_r)`. -/
def muOf (p n a m : ℕ) (E h : FMat) (ψ : List ℕ) : FMat :=
  colsMatR m ((List.range m).map fun r =>
    (FpLA.solve p n m (rootMat p n m E (ψ.getD 0 0) (ψ.getD (a - 1) 0))
      (mulVecF p n h (kCol p n a m E r))).getD [])

/-- The candidate `ψ` from the pair orbit of `(0, k₀)`, `μ`, and whether they pass the test. -/
def tryPi (p n a m : ℕ) (E h : FMat) (σs τs : List (List ℕ)) (k₀ : ℕ) :
    Bool × List ℕ × FMat :=
  (isPerm a (psiOf a (pairOrb a σs τs k₀)) &&
      chkEq p n a m E h (psiOf a (pairOrb a σs τs k₀))
        (muOf p n a m E h (psiOf a (pairOrb a σs τs k₀))),
    psiOf a (pairOrb a σs τs k₀), muOf p n a m E h (psiOf a (pairOrb a σs τs k₀)))

/-- The letter permutations of the conjugates `h g h⁻¹` of the generators `g` of `S`. -/
def tauOf (p n : ℕ) (O : List FVec) (st : List (List FVec)) (gS : List FMat) (h : FMat) :
    List (List ℕ) :=
  gS.map fun g => actSt p n O st (matMulF p n (matMulF p n h g) (invL p n h))

/-- `π_h` and `μ_h` for a generator `h` of `P`, with a flag. -/
def piMu (p n a m : ℕ) (E h : FMat) (σs τs : List (List ℕ)) : Bool × List ℕ × FMat :=
  (((List.range a).map (tryPi p n a m E h σs τs)).filter (·.1)).headD (false, [], [])

/-! ### The candidates -/

section Cand

variable (I : AltRealInst) (v w : FVec)

/-- The orbit `O` of `v`. -/
def cO : List FVec := Alg.orbit I.base.p I.base.d I.base.budget I.S v

/-- The orbit `G` of `(v, w)`. -/
def cG : List FVec := orbG I.base.p I.base.d I.base.budget I.S v w

/-- The letters. -/
def cSt : List (List FVec) := starsOf I.base.p I.base.d (cO I v) (cG I v w)

/-- The number of letters `a`. -/
def cA : ℕ := (cSt I v w).length

/-- The letter permutations of the generators of `S`. -/
def cSig : List (List ℕ) := I.S.map (actSt I.base.p I.base.d (cO I v) (cSt I v w))

/-- A basis of the coordinate maps. -/
def cN : List FVec := phiBasis I.base.p I.base.d (cA I v w) I.S (cSig I v w)

/-- The multiplicity `m`. -/
def cM : ℕ := (cN I v w).length

/-- The matrix of `ε`. -/
def cE : FMat := epsMat I.base.d (cA I v w) (cN I v w)

/-- The matrix of `ε` on `P_aug ⊗ M`. -/
def cK : FMat := kMat I.base.p I.base.d (cA I v w) (cM I v w) (cE I v w)

/-- `π_h`, `μ_h` for the generators `h` of `P`. -/
def cPM : List (Bool × List ℕ × FMat) :=
  I.base.gens.map fun h => piMu I.base.p I.base.d (cA I v w) (cM I v w) (cE I v w) h
    (cSig I v w) (tauOf I.base.p I.base.d (cO I v) (cSt I v w) I.S h)

/-- The test of the generators of `S`. -/
def okS : Bool :=
  (List.range I.S.length).all fun q => isPerm (cA I v w) ((cSig I v w).getD q []) &&
    chkEq I.base.p I.base.d (cA I v w) (cM I v w) (cE I v w) (I.S.getD q []) ((cSig I v w).getD q [])
      (idMatL (cM I v w))

/-- All the tests, for an order algorithm `ordA`. -/
def okAll (ordA : GroupIso.PermGrp → ℕ) : Bool :=
  decide (8 ≤ cA I v w) && decide (3 * (cA I v w * cM I v w) ≤ 4 * I.base.d) &&
    ordA (GroupIso.PermGrp.mk (cA I v w) (cSig I v w)) * 2 == (cA I v w).factorial &&
    FpLA.rank I.base.p I.base.d ((cA I v w - 1) * cM I v w) (cK I v w) == I.base.d &&
    (FpLA.kernel I.base.p I.base.d ((cA I v w - 1) * cM I v w) (cK I v w)).all
      (constPat I.base.p (cA I v w) (cM I v w)) &&
    constZero I.base.p I.base.d (cA I v w) (cM I v w) (cK I v w) &&
    okS I v w && (cPM I v w).all (·.1)

/-- The output read from a candidate. -/
def outOf : AltRealOut :=
  (cA I v w, cM I v w, cSig I v w, cE I v w, (cPM I v w).map (·.2.1), (cPM I v w).map (·.2.2))

end Cand

/-- The candidate pairs. -/
def cands (I : AltRealInst) : List (FVec × FVec) :=
  (allVecs I.base.p I.base.d I.base.budget).flatMap fun v =>
    (allVecs I.base.p I.base.d I.base.budget).map (v, ·)

/-- **The algorithm of `app:matrix-alternating-realization`**, for an order algorithm `ordA`: the
output of the first accepted candidate. -/
def realize (ordA : GroupIso.PermGrp → ℕ) (I : AltRealInst) : AltRealOut :=
  (((cands I).filter fun vw => okAll I vw.1 vw.2 ordA).map fun vw => outOf I vw.1 vw.2).headD
    (0, 0, [], [], [], [])

end GroupIso.W4AltDom
