import GroupIso.GroupIsoSec.ModuleTransport.PairDecode
import GroupIso.GroupIsoSec.CohomTransport

/-!
# The liftable triples by `group:h1-transport`: the instance

`group:lifting-the-triples`, in the proof of `group:module-transport`: "the liftable triples form exactly
`h₀ Trans_Δ([z], h₀⁻¹ [z'])`. Compute this transporter by Theorem `group:h1-transport` on
`X = U ⊗ V^*`, whose two arguments have total dimension `a`."

The instance of `group:cohomology-problem` (`liftInst`), for adapted bases `P`, `P'` and
`X_q = P⁻¹ θ(q) P = [[θ_U(q), d_q], [0, θ_V(q)]]`:

* degree `j = 1`, arguments `U = F_p^s` and `V = F_p^{a - s}`, shape `[[U, V^*]]`, so that
  `Z_B = U ⊗ V^* = Hom(V, U)`, listed as `s × (a - s)` matrices read row by row (`vecM`);
  `N_B = Z_B` (the unit vectors), `P_B = 0`;
* `Q` acts by `θ_U` and `θ_V` (upper left and lower right blocks of `X_{q_r}`); the group `Δ`,
  given by listed triples `(u, v, g)`, is a permutation group on `F_p^s ⊔ F_p^{a - s} ⊔ Ω`
  (`tripPerm`, two nested `pairPerm`s), acting by `u` and `v` on the arguments and by `β_g` on `Q`;
* `N = Z^1(Q, Z_B)`: a basis of the kernel of the matrix of `δ : C^1 → C^2` (`d1Mat`), whose
  blocks are the tensor matrices `θ_U(q) ⊗ θ_V(q)^{-t}` (`lqMat`, by `tensorMatP`), `P = 0`, zero
  translations;
* the points `x = z`, `z(q) = d_q θ_V(q)⁻¹` (`zCoch`), and `y = h₀⁻¹ z'`,
  `y(q) = u₀⁻¹ z'(β_{g₀} q) v₀` (`yCoch`), with `θ(q)` on all of `Q` by straight-line programs
  (`thetaAt`).

The answer, a coset of permutations of `F_p^s ⊔ F_p^{a - s} ⊔ Ω`, decodes into listed triples
(`decTrip`); the triples act faithfully on that set (`tripHom`, `tripHom_injective`).

The validity and the semantics of the instance are in `LiftCohValid.lean` and `LiftCohSem.lean`,
the correctness and polynomial time of the algorithm in `LiftCohInst.lean`.
-/

namespace GroupIso.GroupIsoSec.ModAlg4

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3 Matrix
  Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable

/-! ### List-level blocks and products -/

/-- The lower right `(a - s) × (a - s)` block of a listed `a × a` matrix, reduced modulo `p`. -/
def lrMat (p a s : ℕ) (A : FMat) : FMat :=
  (List.range (a - s)).map fun i => (List.range (a - s)).map fun j =>
    [FpLA.entry p A (s + i) (s + j)]

/-- The upper right `s × (a - s)` block of a listed `a × a` matrix, reduced modulo `p`. -/
def urMat (p a s : ℕ) (A : FMat) : FMat :=
  (List.range s).map fun i => (List.range (a - s)).map fun j => [FpLA.entry p A i (s + j)]

/-- The product of a listed `n × m` matrix and a listed `m × k` matrix over `F_p`. -/
def rmul (p n m k : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun i => (List.range k).map fun j => [dotRow p A i (colOf m B j) m]

/-- A listed `s × t` matrix as a vector of length `s t`, the entry `(i, j)` at `i t + j`. -/
def vecM (s t : ℕ) (Z : FMat) : FVec :=
  (List.range (s * t)).map fun k => [velt (Z.getD (k / t) []) (k % t)]

/-- The cocycle value `d b⁻¹` of `X = [[*, d], [0, b]]`. -/
def zMat (p a s : ℕ) (X : FMat) : FMat :=
  rmul p s (a - s) (a - s) (urMat p a s X) (invL p (a - s) (lrMat p a s X))

/-- The block `t` of length `D` of a vector, entries reduced modulo `p`. -/
def chunkL (p D : ℕ) (v : FVec) (t : ℕ) : FVec :=
  (List.range D).map fun i => [velt v (t * D + i) % p]

/-- The shape `U ⊗ V^*` in tuple form. -/
def liftShapeT : List (List (ℕ × Bool × ℕ)) := [[(0, false, 0), (1, true, 0)]]

/-- The matrix `θ_U(q) ⊗ θ_V(q)^{-t}` of `q` on `U ⊗ V^*`, from `X_q`. -/
def lqMat (p a s : ℕ) (X : FMat) : FMat :=
  CohomAlg2.tensorMatP p (s * (a - s)) [s, a - s] [ulMat p s X, lrMat p a s X]
    [invL p s (ulMat p s X), invL p (a - s) (lrMat p a s X)] liftShapeT

/-- The term `q₁ · f(q₂)` of `(δf)(q₁, q₂)` at row `r = (q₁ n + q₂) D + i`, column `c = q D + j`. -/
def d1A (n D : ℕ) (lqs : List FMat) (r c : ℕ) : ℕ :=
  if c / D == r / D % n then velt ((lqs.getD (r / D / n) []).getD (r % D) []) (c % D) else 0

/-- The term `-f(q₁ q₂)` of `(δf)(q₁, q₂)`. -/
def d1B (p n D : ℕ) (Q : CayleyTable) (r c : ℕ) : ℕ :=
  if c == Q.mulD (r / D / n) (r / D % n) * D + r % D then p - 1 else 0

/-- The term `f(q₁)` of `(δf)(q₁, q₂)`. -/
def d1C (n D : ℕ) (r c : ℕ) : ℕ :=
  if c == r / D / n * D + r % D then 1 else 0

/-- The entry `(r, c)` of the matrix of `δ : C^1(Q, Z) → C^2(Q, Z)`,
`(δf)(q₁, q₂) = q₁ · f(q₂) - f(q₁ q₂) + f(q₁)`: row `r = (q₁ n + q₂) D + i`, column
`c = q D + j`; `lqs[q]` is the matrix of `q`. -/
def d1Entry (p n D : ℕ) (Q : CayleyTable) (lqs : List FMat) (r c : ℕ) : ℕ :=
  (d1A n D lqs r c + d1B p n D Q r c + d1C n D r c) % p

/-- The matrix of `δ : C^1(Q, Z) → C^2(Q, Z)`, `n = |Q|`, `D = dim Z`. -/
def d1Mat (p n D : ℕ) (Q : CayleyTable) (lqs : List FMat) : FMat :=
  (List.range (n * n * D)).map fun r => (List.range (n * D)).map fun c => [d1Entry p n D Q lqs r c]

/-- **A basis of `Z^1(Q, Z)`**: the kernel of `δ`, as listed cochains. -/
def z1Basis (p n D : ℕ) (Q : CayleyTable) (lqs : List FMat) : List (List FVec) :=
  (FpLA.kernel p (n * n * D) (n * D) (d1Mat p n D Q lqs)).map fun v =>
    (List.range n).map (chunkL p D v)

/-- The permutation of `F_p^s ⊔ F_p^{a - s} ⊔ Ω` of a listed triple `(u, v, g)`. -/
def tripPerm (p s t budget m : ℕ) (e : TripleL) : List ℕ :=
  pairPerm p s budget ((allVecs p t budget).length + m) (e.1, pairPerm p t budget m (e.2.1, e.2.2))

/-- The listed triple of a permutation of `F_p^s ⊔ F_p^{a - s} ⊔ Ω`, the inverse of `tripPerm`. -/
def decTrip (p s t budget m : ℕ) (l : List ℕ) : TripleL :=
  ((decPairP p s budget ((allVecs p t budget).length + m) l).1,
    decPairP p t budget m (decPairP p s budget ((allVecs p t budget).length + m) l).2)

/-! ### The instance -/

section Inst

variable (memb : PermGrp × List ℕ → Option SLP)

/-- `X_q = P⁻¹ θ(q) P` for an element `q` of `Q`, `θ` given on the generators by `θs`. -/
def xAt (I : ModuleCompatInst) (P : FMat) (θs : List FMat) (q : ℕ) : FMat :=
  conjL I.base.p I.a P (thetaAt memb I.base.p I.a I.base.Q I.base.qgens θs q)

/-- **The cocycle `z`** (`group:lifting-the-triples`): `z(q) = d_q θ_V(q)⁻¹` for all `q ∈ Q`. -/
def zCoch (I : ModuleCompatInst) (d : SocleOut × SocleOut) : List FVec :=
  (List.range I.base.Q.length).map fun q =>
    vecM d.1.s (I.a - d.1.s) (zMat I.base.p I.a d.1.s (xAt memb I d.1.P I.θ q))

/-- **The pulled-back target cocycle `h₀⁻¹ z'`** (`group:lifting-the-triples`):
`y(q) = u₀⁻¹ z'(β_{g₀} q) v₀`, for the witness `h₀ = (u₀, v₀, g₀)`. -/
def yCoch (I : ModuleCompatInst) (d : SocleOut × SocleOut) (w : TripleL) : List FVec :=
  (List.range I.base.Q.length).map fun q =>
    vecM d.1.s (I.a - d.1.s) (rmul I.base.p d.1.s d.1.s (I.a - d.1.s) (invL I.base.p d.1.s w.1)
      (rmul I.base.p d.1.s (I.a - d.1.s) (I.a - d.1.s)
        (zMat I.base.p I.a d.1.s (xAt memb I d.2.P I.θ'
          ((betaOf memb I.base.Q.length I.base.m I.base.Γgens I.base.βgens w.2.2).getD q 0)))
        w.2.1))

/-- The matrices `θ_U(q) ⊗ θ_V(q)^{-t}` for all `q ∈ Q`. -/
def lqList (I : ModuleCompatInst) (d : SocleOut × SocleOut) : List FMat :=
  (List.range I.base.Q.length).map fun q => lqMat I.base.p I.a d.1.s (xAt memb I d.1.P I.θ q)

/-- **The instance of `group:h1-transport`** (`group:lifting-the-triples`) on `Z_B = U ⊗ V^*`, for the
witness `w = h₀` and the listed generators `ks` of `Δ`. -/
abbrev liftInst (I : ModuleCompatInst) (d : SocleOut × SocleOut) (w : TripleL)
    (ks : List TripleL) : CohomTransInst where
  base :=
    { p := I.base.p
      Q := I.base.Q
      qgens := I.base.qgens
      m := (allVecs I.base.p d.1.s I.budget).length +
        ((allVecs I.base.p (I.a - d.1.s) I.budget).length + I.base.m)
      Γgens := ks.map (tripPerm I.base.p d.1.s (I.a - d.1.s) I.budget I.base.m)
      βgens := ks.map fun e =>
        betaOf memb I.base.Q.length I.base.m I.base.Γgens I.base.βgens e.2.2 }
  j := 1
  dims := [d.1.s, I.a - d.1.s]
  rhoQ := I.θ.map fun T => [ulMat I.base.p d.1.s (conjL I.base.p I.a d.1.P T),
    lrMat I.base.p I.a d.1.s (conjL I.base.p I.a d.1.P T)]
  alphaΓ := ks.map fun e => [e.1, e.2.1]
  shape := [[⟨0, false, 0⟩, ⟨1, true, 0⟩]]
  PB := []
  NB := units (d.1.s * (I.a - d.1.s))
  N := z1Basis I.base.p I.base.Q.length (d.1.s * (I.a - d.1.s)) I.base.Q (lqList memb I d)
  P := []
  c := ks.map fun _ =>
    List.replicate I.base.Q.length (List.replicate (d.1.s * (I.a - d.1.s)) [0])
  x := zCoch memb I d
  y := yCoch memb I d w
  budget := I.budget

/-- The parameters `(p, s, a - s, budget, m)` of the decoding. -/
def tripPar (I : ModuleCompatInst) (d : SocleOut × SocleOut) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (I.base.p, d.1.s, I.a - d.1.s, I.budget, I.base.m)

/-- **The algorithm of `liftTransport_step`**, for an algorithm `h1` for `group:h1-transport`
and a membership algorithm `memb`. -/
def ltAlg (h1 : CohomTransInst → TransOut)
    (x : (ModuleCompatInst × (SocleOut × SocleOut)) × (TripleL × List TripleL)) : TripleOut :=
  (h1 (liftInst memb x.1.1 x.1.2 x.2.1 x.2.2)).map fun o =>
    (decTrip (tripPar x.1.1 x.1.2).1 (tripPar x.1.1 x.1.2).2.1 (tripPar x.1.1 x.1.2).2.2.1
        (tripPar x.1.1 x.1.2).2.2.2.1 (tripPar x.1.1 x.1.2).2.2.2.2 o.1,
      o.2.map (decTrip (tripPar x.1.1 x.1.2).1 (tripPar x.1.1 x.1.2).2.1
        (tripPar x.1.1 x.1.2).2.2.1 (tripPar x.1.1 x.1.2).2.2.2.1 (tripPar x.1.1 x.1.2).2.2.2.2))

end Inst

/-! ### The triples as permutations -/

section Triples

variable {I : ModuleCompatInst} {d : SocleOut × SocleOut} [Fact I.base.p.Prime]
  (hbs : I.base.p ^ d.1.s ≤ I.budget) (hbt : I.base.p ^ (I.a - d.1.s) ≤ I.budget)

/-- **The faithful action of the triples** on `F_p^s ⊔ F_p^{a - s} ⊔ Ω` (`group:lifting-the-triples`). -/
noncomputable def tripHom : Triple I d →* Equiv.Perm (Fin ((allVecs I.base.p d.1.s I.budget).length +
    ((allVecs I.base.p (I.a - d.1.s) I.budget).length + I.base.m))) :=
  (pairHom hbs _).comp (MonoidHom.prodMap (MonoidHom.id _) (pairHom hbt I.base.m))

theorem tripHom_injective : Function.Injective (tripHom hbs hbt) :=
  (pairHom_injective hbs _).comp
    (Function.Injective.prodMap (fun _ _ h => h) (pairHom_injective hbt _))

theorem tripPerm_rep {e : TripleL} {x : Triple I d} (h : TripleRep I d e x) :
    PermRep _ (tripPerm I.base.p d.1.s (I.a - d.1.s) I.budget I.base.m e) (tripHom hbs hbt x) :=
  pairPerm_rep hbs h.1 (pairPerm_rep hbt h.2.1 h.2.2)

/-- **Decoding a triple** from its permutation of `F_p^s ⊔ F_p^{a - s} ⊔ Ω`. -/
theorem decTrip_spec {l : List ℕ} {x : Triple I d}
    (h : PermRep _ l (tripHom hbs hbt x)) :
    TripleRep I d (decTrip I.base.p d.1.s (I.a - d.1.s) I.budget I.base.m l) x := by
  obtain ⟨h1, h2⟩ := decPairP_spec hbs h
  obtain ⟨h3, h4⟩ := decPairP_spec hbt h2
  exact ⟨h1, h3, h4⟩

/-- **The group of the instance is `Δ`**, through its faithful action. -/
theorem liftInst_Γ (memb : PermGrp × List ℕ → Option SLP) (w : TripleL) {ks : List TripleL}
    {kTs : List (Triple I d)} (hks : List.Forall₂ (TripleRep I d) ks kTs) :
    (liftInst memb I d w ks).base.Γ = (Subgroup.closure {k | k ∈ kTs}).map (tripHom hbs hbt) := by
  refine genGroup_eq_map ?_
  rw [List.forall₂_map_left_iff]
  exact hks.imp fun e k h => tripPerm_rep hbs hbt h

end Triples

end GroupIso.GroupIsoSec.ModAlg4
