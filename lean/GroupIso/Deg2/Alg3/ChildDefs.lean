import GroupIso.Deg2.Alg3.LblCall
import GroupIso.Deg2.Alg3.Corr
import GroupIso.Deg2.Alg2.Fibre

/-!
# The children of step R3: the algorithm

`rewrite:common-algorithm` (steps R3(c)–(d) of `rewrite:common-algorithm`) and `transport:r3-selected-summands-exact-fibers`
(`transport:reset`). For the selection `(i, A, gA)` of `sel_stab` and a coset representative
`r_j`:

* `g1Of`: the restriction of the call to `⟨gA⟩` with target `α_{r_j⁻¹}(y)`, presented as the
  fibre call on all of `Q` (source `0`, target `α_{r_j⁻¹}(y) - x`, translations `α_k(x) - x`), by
  `fibCall` with `F = N`;
* `qsAlg`: the quotient child, the label projection of `g1Of` onto the blocks with label in `A`
  (`Q_A = pr_A(N)/pr_A(P)`);
* `faOf`: a basis of `(N ∩ ker pr_A) + P`, the preimage of `ker q_A`;
* `corrCall`: the restriction of a call to `ker pr_A` (`N ∩ ker pr_A`, `P ∩ ker pr_A`, and the
  points and translations moved into `ker pr_A` modulo `P`);
* `fsAlg`: the fibre child after the answer `a_j K_j` of the quotient child: the fibre call on
  `faOf` with group `K_j`, restricted to `ker pr_A` and projected onto the blocks with label in
  `I_i \ A` (`compS`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- A basis of `N`. -/
def nbOf (f : CallSt) : List FVec := FpLA.spanBasis f.1.field.p f.1.x.length f.1.N

/-- The restriction of the call `f` to `⟨gA⟩` with target `α_{r⁻¹}(y)`, as a fibre call on `N`. -/
def g1Of (memb : PermGrp × List ℕ → Option SLP) (f : CallSt) (gA : List (List ℕ)) (rl : List ℕ) :
    CallSt :=
  fibCall memb (f, nbOf f, (rl, gA))

/-- The coordinates with label in `A`, in position `i`. -/
def srcAOf (f : CallSt) (i : ℕ) (A : List (ℕ × ℕ)) : List ℕ := srcList (lblData f) i A (capOf f)

/-- The matrix whose column `j` is the vector `vs_j` read at the coordinates `sl`. -/
def colsAt (sl : List ℕ) (vs : List FVec) : FMat := sl.map fun s => vs.map fun v => v.getD s []

/-- The linear combination `Σ_j λ_j vs_j` in `F_p^D`. -/
def lincomb (p D : ℕ) (vs : List FVec) (lam : FVec) : FVec :=
  (List.range D).map fun k => [FpA.dotP p vs.length (vs.map fun v => v.getD k []) lam]

/-- Spanning vectors of `span(vs) ∩ {z : z_s = 0 for s ∈ sl}`. -/
def kerCombos (p D : ℕ) (sl : List ℕ) (vs : List FVec) : List FVec :=
  (FpLA.kernel p sl.length vs.length (colsAt sl vs)).map (lincomb p D vs)

/-- The vector `v` minus an element of `span(ps)` with the same coordinates `sl` (when one
exists). -/
def movedV (p D : ℕ) (sl : List ℕ) (ps : List FVec) (v : FVec) : FVec :=
  FpA.vecAddP p D v (FpA.vecNegP p D (lincomb p D ps
    ((FpLA.solve p sl.length ps.length (colsAt sl ps) (selV sl v)).getD [])))

/-- **The restriction of a call to `ker pr`** for the coordinates `sl` of `pr`. -/
def corrCall (g : CallSt) (sl : List ℕ) : CallSt :=
  (withData g.1 (kerCombos g.1.field.p g.1.x.length sl g.1.P)
    (kerCombos g.1.field.p g.1.x.length sl g.1.N)
    (g.1.c.map (movedV g.1.field.p g.1.x.length sl g.1.P))
    (movedV g.1.field.p g.1.x.length sl g.1.P g.1.x)
    (movedV g.1.field.p g.1.x.length sl g.1.P g.1.y), g.2)

/-- A basis of `(N ∩ ker pr_A) + P`. -/
def faOf (f : CallSt) (i : ℕ) (A : List (ℕ × ℕ)) : List FVec :=
  FpLA.spanBasis f.1.field.p f.1.x.length
    (kerCombos f.1.field.p f.1.x.length (srcAOf f i A) (nbOf f) ++ f.1.P)

/-- The labels `I_i \ A`. -/
def compS (f : CallSt) (i : ℕ) (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (Stab.lbl f i).filter fun l => !memL A l

/-- **The quotient child** for the coset representative `rl` (`rewrite:common-algorithm`). -/
def qsAlg (memb : PermGrp × List ℕ → Option SLP) (r : ℕ) (x : CallSt × SelData × List ℕ) :
    CallSt :=
  lblCall r (g1Of memb x.1 x.2.1.2.2 x.2.2) x.2.1.1 x.2.1.2.1

/-- **The fibre child** after the answer `(a, gs)` of the quotient child (`rewrite:step-split`). -/
def fsAlg (memb : PermGrp × List ℕ → Option SLP) (r : ℕ)
    (x : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ))) : CallSt :=
  lblCall r (corrCall (fibCall memb (g1Of memb x.1 x.2.1.2.2 x.2.2.1,
      faOf x.1 x.2.1.1 x.2.1.2.1, x.2.2.2)) (srcAOf x.1 x.2.1.1 x.2.1.2.1))
    x.2.1.1 (compS x.1 x.2.1.1 x.2.1.2.1)

end GroupIso.Deg2.Alg3
