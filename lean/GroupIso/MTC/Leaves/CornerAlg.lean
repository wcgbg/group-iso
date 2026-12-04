import GroupIso.MTC.Leaves.CornerInst
import GroupIso.MTC.Leaves.CoordsPolyTime

/-!
# `struct:corner-isomorphism`: the algorithm

`prelim:algebra-structures`: "Given the quotient in Lemma `struct:algebra`, one can find such `u, v` by
linear algebra." For an instance `I : CornerInst` (an algebra `E ≤ M(m, F_p)` with basis
`B_b`, the quotient map `π : E → ∏_j Mat(a_j, K_j)` by the images of the basis, and an
idempotent `e`):

1. solve `e = Σ_b c_b B_b` over `F_p` (`spanEqs`), so that `π(e) = Σ_b c_b π(B_b)`;
2. in each factor, with `P = π(e)_j` (`cornerP`), take bases `x_i` of the column space of `P` and
   `y_i` of that of `1 - P` (`FqLA.spanBasis`), and solve for the rows of a matrix `U_j` with
   `U_j x_i = 0` and `U_j y_i = x_i` (`cornerU`);
3. lift `U = (U_j)_j` to `u₀ = Σ_b d_b B_b ∈ E` by linear equations over `F_p` in the coordinates
   of the factors (`liftEqs`), and put `u = e u₀ (1 - e)`;
4. solve the linear equations `(1 - e) v e = v`, `u v = e`, `v u = 1 - e` for `v ∈ E`
   (`pairEqs`); return `(u, v)`, or `none` if they have no solution.

The rank test of the paper is not needed by the algorithm: when no pair exists, the equations of
step 4 have no solution. It is used in the proof (`CornerSpec.lean`) to show that the equations
are solvable when a pair exists.
-/

namespace GroupIso.MTC.Leaves

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA

/-! ### Definitions -/

/-- The coefficients of a vector over `F_p`, as naturals. -/
def coeffs (v : FVec) : List ℕ := v.map fun e => e.headD 0

/-- The equations `Σ_b y_b Cs[b] = X` over `F_p`, entrywise for `m × m` matrices. -/
def spanEqs (m : ℕ) (Cs : List FMat) (X : FMat) : List (FVec × FElt) :=
  (List.range m).flatMap fun r => (List.range m).map fun c =>
    (Cs.map fun C => (C.getD r []).getD c [], (X.getD r []).getD c [])

/-- `1 - A` over `F_p`. -/
def oneSub (p m : ℕ) (A : FMat) : FMat := lcMat p 1 m m [1, p - 1] [idF m, A]

/-- `1 - A` over the field `⟨p, poly⟩`. -/
def oneSubK (p : ℕ) (poly : List ℕ) (a : ℕ) (A : FMat) : FMat :=
  lcMat p (poly.length - 1) a a [1, p - 1] [idF a, A]

/-- The `j`-th component `Σ_b cs[b] π(B_b)_j` of the image of an element with coefficients `cs`. -/
def cornerP (p : ℕ) (sizes : List ℕ) (fields : List (List ℕ)) (images : List (List FMat))
    (cs : List ℕ) (j : ℕ) : FMat :=
  lcMat p ((fields.getD j []).length - 1) (sizes.getD j 0) (sizes.getD j 0) cs
    (images.map fun img => img.getD j [])

/-- The right-hand side for row `r` of `U`: `0` on the `x_i`, `(x_i)_r` on the `y_i`. -/
def cornerRhs (X : List FVec) (r : ℕ) : FVec :=
  X.map (fun _ => []) ++ X.map fun v => v.getD r []

/-- The matrix `U` of one factor: with `x_i` a basis of the column space of `P` and `y_i` one of
`1 - P`, the rows `u_r` solve `x_i · u_r = 0` and `y_i · u_r = (x_i)_r`, so that `U x_i = 0` and
`U y_i = x_i`. -/
def cornerU (p : ℕ) (poly : List ℕ) (a : ℕ) (P : FMat) : FMat :=
  (List.range a).map fun r =>
    (solve ⟨p, poly⟩ (spanBasis ⟨p, poly⟩ a (cols a a P) ++
        spanBasis ⟨p, poly⟩ a (cols a a (oneSubK p poly a P))).length a
      (spanBasis ⟨p, poly⟩ a (cols a a P) ++ spanBasis ⟨p, poly⟩ a (cols a a (oneSubK p poly a P)))
      (cornerRhs (spanBasis ⟨p, poly⟩ a (cols a a P)) r)).getD []

/-- The matrices `U_j` of all factors, for `e` with coefficients `cs`. -/
def cornerUs (p : ℕ) (sizes : List ℕ) (fields : List (List ℕ)) (images : List (List FMat))
    (cs : List ℕ) : List FMat :=
  (List.range sizes.length).map fun j =>
    cornerU p (fields.getD j []) (sizes.getD j 0) (cornerP p sizes fields images cs j)

/-- The equations `Σ_b y_b π(B_b) = Z` over `F_p`, in the coordinates of the factors: for each
factor `j`, entry `(r, c)` and power `θ^k`. -/
def liftEqs (p : ℕ) (sizes : List ℕ) (fields : List (List ℕ)) (images : List (List FMat))
    (Z : List FMat) : List (FVec × FElt) :=
  (List.range sizes.length).flatMap fun j =>
    (List.range (sizes.getD j 0)).flatMap fun r => (List.range (sizes.getD j 0)).flatMap fun c =>
      (List.range ((fields.getD j []).length - 1)).map fun k =>
        (images.map fun img =>
            [(red ⟨p, fields.getD j []⟩ (((img.getD j []).getD r []).getD c [])).getD k 0],
          [(red ⟨p, fields.getD j []⟩ (((Z.getD j []).getD r []).getD c [])).getD k 0])

/-- The equations `(1 - e) v e - v = 0`, `u v = e`, `v u = 1 - e` for `v = Σ_b y_b B_b`. -/
def pairEqs (p m : ℕ) (Bs : List FMat) (e u : FMat) : List (FVec × FElt) :=
  spanEqs m (Bs.map fun B => lcMat p 1 m m [1, p - 1]
      [mulF p m (mulF p m (oneSub p m e) B) e, B]) [] ++
    spanEqs m (Bs.map fun B => mulF p m u B) e ++
    spanEqs m (Bs.map fun B => mulF p m B u) (oneSub p m e)

/-- The lift `u₀ = Σ_b d_b B_b` of `U` (step 3). -/
def cornerU0 (p m : ℕ) (Bs : List FMat) (sizes : List ℕ) (fields : List (List ℕ))
    (images : List (List FMat)) (e : FMat) : FMat :=
  lcMat p 1 m m (coeffs ((eqSolve p Bs.length (liftEqs p sizes fields images
    (cornerUs p sizes fields images (coeffs ((eqSolve p Bs.length (spanEqs m Bs e)).getD [])))
    )).getD [])) Bs

/-- `u = e u₀ (1 - e)`. -/
def cornerUU (p m : ℕ) (Bs : List FMat) (sizes : List ℕ) (fields : List (List ℕ))
    (images : List (List FMat)) (e : FMat) : FMat :=
  mulF p m (mulF p m e (cornerU0 p m Bs sizes fields images e)) (oneSub p m e)

/-- The algorithm on the components of an instance. -/
def cornerAlgT (p m : ℕ) (Bs : List FMat) (sizes : List ℕ) (fields : List (List ℕ))
    (images : List (List FMat)) (e : FMat) : Option (FMat × FMat) :=
  (eqSolve p Bs.length (pairEqs p m Bs e (cornerUU p m Bs sizes fields images e))).map fun g =>
    (cornerUU p m Bs sizes fields images e, lcMat p 1 m m (coeffs g) Bs)

/-- **The algorithm of `struct:corner-isomorphism`** (`prelim:algebra-structures`). -/
def cornerAlg (I : CornerInst) : Option (FMat × FMat) :=
  cornerAlgT I.alg.p I.alg.m I.alg.basis I.sizes I.fields I.images I.e

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem coeffs_polyTime : ComputableInPolyTime coeffs encFVec (encList encUnary) := by
  unfold coeffs
  fun_prop

@[fun_prop]
theorem coeffs_polyTime' {v : γ → FVec} (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => coeffs (v x)) enc (encList encUnary) :=
  coeffs_polyTime.comp hv

theorem spanEqs_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FMat × FMat => spanEqs x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encFMat) encFMat))
    (encList (encPair encFVec (encList encUnary))) := by
  unfold spanEqs
  fun_prop

@[fun_prop]
theorem spanEqs_polyTime' {m : γ → ℕ} {Cs : γ → List FMat} {X : γ → FMat}
    (hm : ComputableInPolyTime m enc encUnary) (hC : ComputableInPolyTime Cs enc (encList encFMat))
    (hX : ComputableInPolyTime X enc encFMat) :
    ComputableInPolyTime (fun x => spanEqs (m x) (Cs x) (X x)) enc
      (encList (encPair encFVec (encList encUnary))) :=
  spanEqs_polyTime.comp (g := fun x => (m x, Cs x, X x)) (hm.prod (hC.prod hX))

theorem oneSub_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => oneSub x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold oneSub
  fun_prop

@[fun_prop]
theorem oneSub_polyTime' {p m : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => oneSub (p x) (m x) (A x)) enc encFMat :=
  oneSub_polyTime.comp (g := fun x => (p x, m x, A x)) (hp.prod (hm.prod hA))

theorem oneSubK_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ × FMat => oneSubK x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat))) encFMat := by
  unfold oneSubK
  fun_prop

@[fun_prop]
theorem oneSubK_polyTime' {p a : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => oneSubK (p x) (poly x) (a x) (A x)) enc encFMat :=
  oneSubK_polyTime.comp (g := fun x => (p x, poly x, a x, A x)) (hp.prod (hpoly.prod (ha.prod hA)))

/-- The encoding of `(p, sizes, fields, images)`. -/
abbrev encQ : ℕ × List ℕ × List (List ℕ) × List (List FMat) ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encList (encList encFMat))))

theorem cornerP_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List ℕ) × List (List FMat)) × List ℕ × ℕ =>
      cornerP x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair encQ (encPair (encList encUnary) encUnary)) encFMat := by
  unfold cornerP
  fun_prop

@[fun_prop]
theorem cornerP_polyTime' {p j : γ → ℕ} {sizes cs : γ → List ℕ} {fields : γ → List (List ℕ)}
    {images : γ → List (List FMat)} (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hi : ComputableInPolyTime images enc (encList (encList encFMat)))
    (hcs : ComputableInPolyTime cs enc (encList encUnary))
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => cornerP (p x) (sizes x) (fields x) (images x) (cs x) (j x)) enc
      encFMat :=
  cornerP_polyTime.comp (g := fun x => ((p x, sizes x, fields x, images x), cs x, j x))
    ((hp.prod (hs.prod (hf.prod hi))).prod (hcs.prod hj))

theorem cornerRhs_polyTime : ComputableInPolyTime (fun x : List FVec × ℕ => cornerRhs x.1 x.2)
    (encPair (encList encFVec) encUnary) encFVec := by
  unfold cornerRhs
  fun_prop

@[fun_prop]
theorem cornerRhs_polyTime' {X : γ → List FVec} {r : γ → ℕ}
    (hX : ComputableInPolyTime X enc (encList encFVec)) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => cornerRhs (X x) (r x)) enc encFVec :=
  cornerRhs_polyTime.comp (g := fun x => (X x, r x)) (hX.prod hr)

@[fun_prop]
theorem spanBasisK_polyTime' {p a : γ → ℕ} {poly : γ → List ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encUnary) (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => spanBasis ⟨p x, poly x⟩ (a x) (vs x)) enc (encList encFVec) :=
  spanBasis_polyTime' hp hpoly ha hvs

@[fun_prop]
theorem colsK_polyTime' {n m : γ → ℕ} {A : γ → FMat}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => cols (n x) (m x) (A x)) enc (encList encFVec) :=
  cols_polyTime hn hm hA

@[fun_prop]
theorem solveK_polyTime' {p n m : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat} {b : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hb : ComputableInPolyTime b enc encFVec) :
    ComputableInPolyTime (fun x => solve ⟨p x, poly x⟩ (n x) (m x) (A x) (b x)) enc
      (encOption encFVec) :=
  solve_polyTime' hp hpoly hn hm hA hb

@[fun_prop]
theorem redK_polyTime' {p : γ → ℕ} {poly e : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (he : ComputableInPolyTime e enc (encList encUnary)) :
    ComputableInPolyTime (fun x => red ⟨p x, poly x⟩ (e x)) enc (encList encUnary) :=
  red_polyTime hp hpoly he

theorem cornerU_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ × FMat => cornerU x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat))) encFMat := by
  unfold cornerU
  fun_prop

@[fun_prop]
theorem cornerU_polyTime' {p a : γ → ℕ} {poly : γ → List ℕ} {P : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encUnary) (hP : ComputableInPolyTime P enc encFMat) :
    ComputableInPolyTime (fun x => cornerU (p x) (poly x) (a x) (P x)) enc encFMat :=
  cornerU_polyTime.comp (g := fun x => (p x, poly x, a x, P x)) (hp.prod (hpoly.prod (ha.prod hP)))

theorem cornerUs_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List ℕ) × List (List FMat)) × List ℕ =>
      cornerUs x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encQ (encList encUnary)) (encList encFMat) := by
  unfold cornerUs
  fun_prop

@[fun_prop]
theorem cornerUs_polyTime' {p : γ → ℕ} {sizes cs : γ → List ℕ} {fields : γ → List (List ℕ)}
    {images : γ → List (List FMat)} (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hi : ComputableInPolyTime images enc (encList (encList encFMat)))
    (hcs : ComputableInPolyTime cs enc (encList encUnary)) :
    ComputableInPolyTime (fun x => cornerUs (p x) (sizes x) (fields x) (images x) (cs x)) enc
      (encList encFMat) :=
  cornerUs_polyTime.comp (g := fun x => ((p x, sizes x, fields x, images x), cs x))
    ((hp.prod (hs.prod (hf.prod hi))).prod hcs)

theorem liftEqs_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List ℕ) × List (List FMat)) × List FMat =>
      liftEqs x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encQ (encList encFMat)) (encList (encPair encFVec (encList encUnary))) := by
  unfold liftEqs
  fun_prop

@[fun_prop]
theorem liftEqs_polyTime' {p : γ → ℕ} {sizes : γ → List ℕ} {fields : γ → List (List ℕ)}
    {images : γ → List (List FMat)} {Z : γ → List FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hi : ComputableInPolyTime images enc (encList (encList encFMat)))
    (hZ : ComputableInPolyTime Z enc (encList encFMat)) :
    ComputableInPolyTime (fun x => liftEqs (p x) (sizes x) (fields x) (images x) (Z x)) enc
      (encList (encPair encFVec (encList encUnary))) :=
  liftEqs_polyTime.comp (g := fun x => ((p x, sizes x, fields x, images x), Z x))
    ((hp.prod (hs.prod (hf.prod hi))).prod hZ)

theorem pairEqs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × FMat × FMat => pairEqs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair encFMat encFMat))))
    (encList (encPair encFVec (encList encUnary))) := by
  unfold pairEqs
  fun_prop

@[fun_prop]
theorem pairEqs_polyTime' {p m : γ → ℕ} {Bs : γ → List FMat} {e u : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hB : ComputableInPolyTime Bs enc (encList encFMat)) (he : ComputableInPolyTime e enc encFMat)
    (hu : ComputableInPolyTime u enc encFMat) :
    ComputableInPolyTime (fun x => pairEqs (p x) (m x) (Bs x) (e x) (u x)) enc
      (encList (encPair encFVec (encList encUnary))) :=
  pairEqs_polyTime.comp (g := fun x => (p x, m x, Bs x, e x, u x))
    (hp.prod (hm.prod (hB.prod (he.prod hu))))

/-- The encoding of the components of an instance. -/
abbrev encT : ℕ × ℕ × List FMat × List ℕ × List (List ℕ) × List (List FMat) × FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair (encList encUnary)
    (encPair (encList (encList encUnary)) (encPair (encList (encList encFMat)) encFMat)))))

theorem cornerUU_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × List ℕ × List (List ℕ) × List (List FMat) × FMat =>
      cornerUU x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    encT encFMat := by
  unfold cornerUU cornerU0
  fun_prop

theorem cornerAlgT_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × List ℕ × List (List ℕ) × List (List FMat) × FMat =>
      cornerAlgT x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    encT (encOption (encPair encFMat encFMat)) := by
  have h := cornerUU_polyTime
  unfold cornerAlgT
  polytime

end PolyTime

/-- The encoding of the tuples of `CornerInst`. -/
noncomputable abbrev encCT : AlgInst × List ℕ × List (List ℕ) × List (List FMat) × FMat ↪ List Bool :=
  encPair AlgInst.enc (encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encPair (encList (encList encFMat)) encFMat)))

theorem cornerTuple_polyTime : ComputableInPolyTime
    (fun t : AlgInst × List ℕ × List (List ℕ) × List (List FMat) × FMat =>
      (t.1.p, t.1.m, t.1.basis, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) encCT encT := by
  have ha : ComputableInPolyTime AlgInst.equivTuple AlgInst.enc
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) encUnary))) :=
    ComputableInPolyTime.of_eq fun _ => by rw [AlgInst.enc, encOfEquiv_apply]
  have h1 : ComputableInPolyTime
      (fun t : AlgInst × List ℕ × List (List ℕ) × List (List FMat) × FMat =>
        AlgInst.equivTuple t.1) encCT
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) encUnary))) :=
    ha.comp (g := fun t : AlgInst × List ℕ × List (List ℕ) × List (List FMat) × FMat => t.1)
      (fst _ _)
  have h2 : ComputableInPolyTime
      (fun t : AlgInst × List ℕ × List (List ℕ) × List (List FMat) × FMat => t.2) encCT
      (encPair (encList encUnary) (encPair (encList (encList encUnary))
        (encPair (encList (encList encFMat)) encFMat))) := snd _ _
  exact h1.fst'.prod (h1.snd'.fst'.prod (h1.snd'.snd'.fst'.prod (h2.fst'.prod
    (h2.snd'.fst'.prod (h2.snd'.snd'.fst'.prod h2.snd'.snd'.snd')))))

/-- **The algorithm of `struct:corner-isomorphism` is polynomial-time.** -/
theorem cornerAlg_polyTime : ComputableInPolyTime cornerAlg CornerInst.enc CornerInst.encOut := by
  have ht : ComputableInPolyTime CornerInst.equivTuple CornerInst.enc encCT :=
    ComputableInPolyTime.of_eq fun _ => by rw [CornerInst.enc, encOfEquiv_apply]
  exact cornerAlgT_polyTime.comp (g := fun I : CornerInst =>
    (I.alg.p, I.alg.m, I.alg.basis, I.sizes, I.fields, I.images, I.e))
    (cornerTuple_polyTime.comp (g := CornerInst.equivTuple) ht)

end GroupIso.MTC.Leaves
