import GroupIso.ThreeTensor.Alg3.CubicDefs
import GroupIso.ThreeTensor.Alg3.PairingPolyTime

/-!
# The cubic targets of `cubic:detection`: the construction

`cubic:detection` (proof of `cubic:detection`: "Take all triples from the natural and dual
catalogue needed by the input, allowing repetitions") and `tensor:defining-fields-prime-field-pairing-coordinates` (the prime-field pairing
coordinates: `B_i = (X_j^* ⊗ X_k^*)^D`, whose insertion image is the prime-field `J(T)`), for the
comparison on the semisimple head in the cover (`Alg3.HeadInst`).

* `catalog L`, `triples L`: the slots `(k, b)` (the natural module `X_k`, or its dual when `b`),
  and all ordered triples of slots.
* `tgtInst y τ`: the target of the triple `τ`, a `PairingInst` over the field and the group `Ĥ`
  of `y`: its argument spaces are the three slots (`slotMat`: the listed matrix, or its inverse
  transpose for a dual slot), its tensor module is `T = X₁^* ⊗ X₂^* ⊗ X₃^*`, the spaces of forms
  `B_i` are bases of the invariant bilinear forms (`formsAt`, the kernel of the linear system
  `invRows`: `ρ_j(s)ᵀ β ρ_k(s) = β` on the generators `s`), its denominator `P` is spanned by the
  insertions `e_a^* ⊗ β` (`insVecs`), so that `P = J(T)`, and `N = T` (`unitsN`). Its points are
  zero and its budget is `budget^6`.
* `cubicTargets y`: the targets of all triples.
* `cubicTargets_polyTime`: the construction runs in polynomial time.
-/

namespace GroupIso.W4Cubic

open Turing.MultiTapeTM ComputableInPolyTime GroupIso GroupIso.ThreeTensor
open GroupIso.ThreeTensor.Alg3 GroupIso.GroupIsoSec.CohomAlg2

/-! ### Slots and triples -/

/-- A slot `(k, b)`: the natural module `X_k` (`b = false`) or its dual `X_k^*` (`b = true`), as
an argument space of a target. -/
abbrev Slot : Type := ℕ × Bool

/-- A triple of slots. -/
abbrev Trip : Type := Slot × Slot × Slot

/-- The slots of `L` natural modules. -/
def catalog (L : ℕ) : List Slot := (List.range L).flatMap fun k => [(k, false), (k, true)]

/-- All ordered triples of slots, with repetitions. -/
def triples (L : ℕ) : List Trip :=
  (catalog L).flatMap fun a => (catalog L).flatMap fun b => (catalog L).map fun c => (a, b, c)

/-! ### The argument spaces -/

/-- The transpose of an `n × n` matrix. -/
def trP (n : ℕ) (A : FMat) : FMat := (List.range n).map fun i => colL n i A

/-- The matrix of a slot: the listed matrix (natural) or its inverse transpose (dual), in normal
form. -/
def slotMat (p n : ℕ) (b : Bool) (A : FMat) : FMat :=
  if b then trP n (matInvP p n (normMatP p n A)) else normMatP p n A

/-- The dimensions of the three argument spaces. -/
def tdims (nd : List ℕ) (τ : Trip) : List ℕ :=
  [nd.getD τ.1.1 0, nd.getD τ.2.1.1 0, nd.getD τ.2.2.1 0]

/-- The matrices of one generator on the three argument spaces, from its matrices `r` on the
natural modules. -/
def trep (p : ℕ) (nd : List ℕ) (τ : Trip) (r : List FMat) : List FMat :=
  [slotMat p (nd.getD τ.1.1 0) τ.1.2 (r.getD τ.1.1 []),
    slotMat p (nd.getD τ.2.1.1 0) τ.2.1.2 (r.getD τ.2.1.1 []),
    slotMat p (nd.getD τ.2.2.1 0) τ.2.2.2 (r.getD τ.2.2.1 [])]

/-- The matrices of all generators on the three argument spaces. -/
def treps (p : ℕ) (nd : List ℕ) (nr : List (List FMat)) (τ : Trip) : List (List FMat) :=
  nr.map (trep p nd τ)

/-! ### The invariant forms -/

/-- The entry `(r, c)` of the block of a generator with matrices `A`, `B` in `invRows`. -/
def invEnt (p dk : ℕ) (A B : FMat) (r c : ℕ) : ℕ :=
  md p (elt A (c / dk) (r / dk) * elt B (c % dk) (r % dk) + (if c == r then p - 1 else 0))

/-- The linear system of the invariant forms: for each generator `s` (matrices `A_s`, `B_s` on the
two arguments), the rows of `β ↦ A_sᵀ β B_s - β` on `dj × dk` forms flattened row-major (row
`r = x dk + y`, column `c = u dk + v`, entry `A_s[u, x] B_s[v, y] - [c = r]`). -/
def invRows (p dj dk : ℕ) (As Bs : List FMat) : FMat :=
  (List.range As.length).flatMap fun s => (List.range (dj * dk)).map fun r =>
    (List.range (dj * dk)).map fun c => [invEnt p dk (As.getD s []) (Bs.getD s []) r c]

/-- The `r × c` matrix of a vector flattened row-major, in normal form. -/
def unflatL (p r c : ℕ) (v : FVec) : FMat :=
  (List.range r).map fun x => (List.range c).map fun y => [md p (vel v (x * c + y))]

/-- A basis of the invariant `dj × dk` forms. -/
def formsJK (p dj dk : ℕ) (As Bs : List FMat) : List FMat :=
  (FpLA.kernel p (invRows p dj dk As Bs).length (dj * dk) (invRows p dj dk As Bs)).map
    (unflatL p dj dk)

/-- A basis of `B_{i+1}`: the invariant forms on `X_{j+1} × X_{k+1}` (`j = fj i`, `k = fk i`). -/
def formsAt (p : ℕ) (ds : List ℕ) (R : List (List FMat)) (i : ℕ) : List FMat :=
  formsJK p (ds.getD (fj i) 0) (ds.getD (fk i) 0) (R.map fun r => r.getD (fj i) [])
    (R.map fun r => r.getD (fk i) [])

/-- The three bases. -/
def tforms (p : ℕ) (ds : List ℕ) (R : List (List FMat)) : List (List FMat) :=
  [formsAt p ds R 0, formsAt p ds R 1, formsAt p ds R 2]

/-! ### The pairing submodule -/

/-- The entry `t` of the insertion of the form `β` at position `i` with the basis vector `a₀`
in the remaining position. -/
def insEnt (p : ℕ) (ds : List ℕ) (i a₀ : ℕ) (β : FMat) (t : ℕ) : ℕ :=
  if i == 0 then (if tA ds t == a₀ then md p (elt β (tB ds t) (tC ds t)) else 0)
  else if i == 1 then (if tB ds t == a₀ then md p (elt β (tA ds t) (tC ds t)) else 0)
  else (if tC ds t == a₀ then md p (elt β (tA ds t) (tB ds t)) else 0)

/-- The insertion vector `e_{a₀}^* ⊗ β` (position `i`). -/
def insVec (p : ℕ) (ds : List ℕ) (i a₀ : ℕ) (β : FMat) : FVec :=
  (List.range (dimT ds)).map fun t => [insEnt p ds i a₀ β t]

/-- The insertion vectors of the forms `fs` at position `i`. -/
def insAt (p : ℕ) (ds : List ℕ) (fs : List FMat) (i : ℕ) : List FVec :=
  (List.range (ds.getD i 0)).flatMap fun a => fs.map fun β => insVec p ds i a β

/-- The insertion vectors spanning `J(T)`. -/
def insVecs (p : ℕ) (ds : List ℕ) (fs : List (List FMat)) : List FVec :=
  (List.range 3).flatMap fun i => insAt p ds (fs.getD i []) i

/-- The unit vectors of `F_p^n`. -/
def unitsN (p n : ℕ) : List FVec := (List.range n).map (unitN p n)

/-! ### The targets -/

/-- The budget of a target. -/
def bud6 (B : ℕ) : ℕ := B * B * B * B * B * B

/-- **The target of a triple** (`cubic:detection`, `tensor:defining-fields-prime-field-pairing-coordinates`). -/
def tgtInst (y : HeadInst) (τ : Trip) : PairingInst where
  base :=
    { field := y.base.field
      m := y.base.m
      gens := y.base.gens
      dims := tdims y.natDims τ
      reps := treps y.p y.natDims y.natReps τ
      shape := [[⟨0, true, 0⟩, ⟨1, true, 0⟩, ⟨2, true, 0⟩]]
      P := insVecs y.p (tdims y.natDims τ)
        (tforms y.p (tdims y.natDims τ) (treps y.p y.natDims y.natReps τ))
      N := unitsN y.p (dimT (tdims y.natDims τ))
      c := []
      x := zeroN y.p (dimT (tdims y.natDims τ))
      y := zeroN y.p (dimT (tdims y.natDims τ))
      budget := bud6 y.base.budget }
  forms := tforms y.p (tdims y.natDims τ) (treps y.p y.natDims y.natReps τ)

/-- **The cubic targets** (`cubic:detection`): the targets of all triples of slots. -/
def cubicTargets (y : HeadInst) : List PairingInst := (triples y.natDims.length).map (tgtInst y)

/-! ### Polynomial time -/

/-- The encoding of triples. -/
abbrev encTrip : Trip ↪ List Bool :=
  encPair (encPair encUnary encBool) (encPair (encPair encUnary encBool) (encPair encUnary encBool))

/-- The data of a head instance read by the construction. -/
abbrev YIn : Type := (ℕ × List ℕ) × ℕ × List (List ℕ) × List ℕ × List (List FMat) × ℕ

/-- The encoding of the data. -/
abbrev encYIn : YIn ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair (encList (encList encUnary))
    (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat)) encUnary))))

/-- The data of a head instance. -/
def yinOf (y : HeadInst) : YIn :=
  ((y.base.field.p, y.base.field.poly), y.base.m, y.base.gens, y.natDims, y.natReps, y.base.budget)

/-- The target of a triple, in tuple form. -/
def tgtT (z : YIn) (τ : Trip) : QTMTInst.Tuple :=
  (z.1, z.2.1, z.2.2.1, tdims z.2.2.2.1 τ, treps z.1.1 z.2.2.2.1 z.2.2.2.2.1 τ,
    [[(0, true, 0), (1, true, 0), (2, true, 0)]],
    insVecs z.1.1 (tdims z.2.2.2.1 τ) (tforms z.1.1 (tdims z.2.2.2.1 τ)
      (treps z.1.1 z.2.2.2.1 z.2.2.2.2.1 τ)),
    unitsN z.1.1 (dimT (tdims z.2.2.2.1 τ)), [], zeroN z.1.1 (dimT (tdims z.2.2.2.1 τ)),
    zeroN z.1.1 (dimT (tdims z.2.2.2.1 τ)), bud6 z.2.2.2.2.2)

/-- The forms of a target, from the data. -/
def tgtF (z : YIn) (τ : Trip) : List (List FMat) :=
  tforms z.1.1 (tdims z.2.2.2.1 τ) (treps z.1.1 z.2.2.2.1 z.2.2.2.2.1 τ)

theorem tgtInst_eq (y : HeadInst) (τ : Trip) :
    tgtInst y τ = PairingInst.equivPair.symm
      (QTMTInst.equivTuple.symm (tgtT (yinOf y) τ), tgtF (yinOf y) τ) := rfl

section Poly

variable {γ : Type} {enc : γ ↪ List Bool}

theorem trP_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => trP x.1 x.2)
    (encPair encUnary encFMat) encFMat := by
  unfold trP; polytime

@[fun_prop]
theorem trP_polyTime' {n : γ → ℕ} {A : γ → FMat} (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => trP (n x) (A x)) enc encFMat :=
  trP_polyTime.comp (g := fun x => (n x, A x)) (hn.prod hA)

theorem slotMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × Bool × FMat => slotMat x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encBool encFMat))) encFMat := by
  unfold slotMat; polytime

@[fun_prop]
theorem slotMat_polyTime' {p n : γ → ℕ} {b : γ → Bool} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encBool) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => slotMat (p x) (n x) (b x) (A x)) enc encFMat :=
  slotMat_polyTime.comp (g := fun x => (p x, n x, b x, A x)) (hp.prod (hn.prod (hb.prod hA)))

theorem tdims_polyTime : ComputableInPolyTime (fun x : List ℕ × Trip => tdims x.1 x.2)
    (encPair (encList encUnary) encTrip) (encList encUnary) := by
  unfold tdims; polytime

@[fun_prop]
theorem tdims_polyTime' {nd : γ → List ℕ} {τ : γ → Trip}
    (hnd : ComputableInPolyTime nd enc (encList encUnary)) (hτ : ComputableInPolyTime τ enc encTrip) :
    ComputableInPolyTime (fun x => tdims (nd x) (τ x)) enc (encList encUnary) :=
  tdims_polyTime.comp (g := fun x => (nd x, τ x)) (hnd.prod hτ)

theorem trep_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × Trip × List FMat => trep x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encTrip (encList encFMat))))
    (encList encFMat) := by
  unfold trep; polytime

theorem treps_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) × Trip => treps x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat)) encTrip)))
    (encList (encList encFMat)) := by
  have h := trep_polyTime
  unfold treps; polytime

@[fun_prop]
theorem treps_polyTime' {p : γ → ℕ} {nd : γ → List ℕ} {nr : γ → List (List FMat)} {τ : γ → Trip}
    (hp : ComputableInPolyTime p enc encUnary) (hnd : ComputableInPolyTime nd enc (encList encUnary))
    (hnr : ComputableInPolyTime nr enc (encList (encList encFMat)))
    (hτ : ComputableInPolyTime τ enc encTrip) :
    ComputableInPolyTime (fun x => treps (p x) (nd x) (nr x) (τ x)) enc (encList (encList encFMat)) :=
  treps_polyTime.comp (g := fun x => (p x, nd x, nr x, τ x)) (hp.prod (hnd.prod (hnr.prod hτ)))

theorem invEnt_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FMat × ℕ × ℕ => invEnt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat (encPair encFMat (encPair encUnary
      encUnary))))) encUnary := by
  unfold invEnt; polytime

@[fun_prop]
theorem invEnt_polyTime' {p dk r c : γ → ℕ} {A B : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime dk enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hB : ComputableInPolyTime B enc encFMat)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => invEnt (p x) (dk x) (A x) (B x) (r x) (c x)) enc encUnary :=
  invEnt_polyTime.comp (g := fun x => (p x, dk x, A x, B x, r x, c x))
    (hp.prod (hd.prod (hA.prod (hB.prod (hr.prod hc)))))

theorem invRows_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × List FMat => invRows x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encList encFMat))))) encFMat := by
  unfold invRows; polytime

@[fun_prop]
theorem invRows_polyTime' {p dj dk : γ → ℕ} {As Bs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hj : ComputableInPolyTime dj enc encUnary)
    (hk : ComputableInPolyTime dk enc encUnary) (hA : ComputableInPolyTime As enc (encList encFMat))
    (hB : ComputableInPolyTime Bs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => invRows (p x) (dj x) (dk x) (As x) (Bs x)) enc encFMat :=
  invRows_polyTime.comp (g := fun x => (p x, dj x, dk x, As x, Bs x))
    (hp.prod (hj.prod (hk.prod (hA.prod hB))))

theorem unflatL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec => unflatL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFVec))) encFMat := by
  unfold unflatL; polytime

@[fun_prop]
theorem unflatL_polyTime' {p r c : γ → ℕ} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => unflatL (p x) (r x) (c x) (v x)) enc encFMat :=
  unflatL_polyTime.comp (g := fun x => (p x, r x, c x, v x)) (hp.prod (hr.prod (hc.prod hv)))

theorem formsJK_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × List FMat => formsJK x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encList encFMat))))) (encList encFMat) := by
  unfold formsJK; polytime

theorem tforms_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) => tforms x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList (encList encFMat))))
    (encList (encList encFMat)) := by
  have h := formsJK_polyTime
  unfold tforms formsAt fj fk; polytime

@[fun_prop]
theorem tforms_polyTime' {p : γ → ℕ} {ds : γ → List ℕ} {R : γ → List (List FMat)}
    (hp : ComputableInPolyTime p enc encUnary) (hds : ComputableInPolyTime ds enc (encList encUnary))
    (hR : ComputableInPolyTime R enc (encList (encList encFMat))) :
    ComputableInPolyTime (fun x => tforms (p x) (ds x) (R x)) enc (encList (encList encFMat)) :=
  tforms_polyTime.comp (g := fun x => (p x, ds x, R x)) (hp.prod (hds.prod hR))

theorem insEnt_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ × ℕ × FMat × ℕ => insEnt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair encUnary
      (encPair encFMat encUnary))))) encUnary := by
  unfold insEnt; polytime

@[fun_prop]
theorem insEnt_polyTime' {p i a t : γ → ℕ} {ds : γ → List ℕ} {β : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hds : ComputableInPolyTime ds enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hβ : ComputableInPolyTime β enc encFMat) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => insEnt (p x) (ds x) (i x) (a x) (β x) (t x)) enc encUnary :=
  insEnt_polyTime.comp (g := fun x => (p x, ds x, i x, a x, β x, t x))
    (hp.prod (hds.prod (hi.prod (ha.prod (hβ.prod ht)))))

theorem insVec_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ × ℕ × FMat => insVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair encUnary encFMat))))
    encFVec := by
  unfold insVec; polytime

@[fun_prop]
theorem insVec_polyTime' {p i a : γ → ℕ} {ds : γ → List ℕ} {β : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hds : ComputableInPolyTime ds enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hβ : ComputableInPolyTime β enc encFMat) :
    ComputableInPolyTime (fun x => insVec (p x) (ds x) (i x) (a x) (β x)) enc encFVec :=
  insVec_polyTime.comp (g := fun x => (p x, ds x, i x, a x, β x))
    (hp.prod (hds.prod (hi.prod (ha.prod hβ))))

theorem insAt_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FMat × ℕ => insAt x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat) encUnary)))
    (encList encFVec) := by
  unfold insAt; polytime

@[fun_prop]
theorem insAt_polyTime' {p i : γ → ℕ} {ds : γ → List ℕ} {fs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hds : ComputableInPolyTime ds enc (encList encUnary))
    (hfs : ComputableInPolyTime fs enc (encList encFMat)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => insAt (p x) (ds x) (fs x) (i x)) enc (encList encFVec) :=
  insAt_polyTime.comp (g := fun x => (p x, ds x, fs x, i x)) (hp.prod (hds.prod (hfs.prod hi)))

theorem insVecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) => insVecs x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList (encList encFMat)))) (encList encFVec) := by
  unfold insVecs; polytime

@[fun_prop]
theorem insVecs_polyTime' {p : γ → ℕ} {ds : γ → List ℕ} {fs : γ → List (List FMat)}
    (hp : ComputableInPolyTime p enc encUnary) (hds : ComputableInPolyTime ds enc (encList encUnary))
    (hfs : ComputableInPolyTime fs enc (encList (encList encFMat))) :
    ComputableInPolyTime (fun x => insVecs (p x) (ds x) (fs x)) enc (encList encFVec) :=
  insVecs_polyTime.comp (g := fun x => (p x, ds x, fs x)) (hp.prod (hds.prod hfs))

theorem unitsN_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => unitsN x.1 x.2)
    (encPair encUnary encUnary) (encList encFVec) := by
  unfold unitsN; polytime

@[fun_prop]
theorem unitsN_polyTime' {p n : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => unitsN (p x) (n x)) enc (encList encFVec) :=
  unitsN_polyTime.comp (g := fun x => (p x, n x)) (hp.prod hn)

theorem bud6_polyTime : ComputableInPolyTime bud6 encUnary encUnary := by
  unfold bud6; polytime

@[fun_prop]
theorem bud6_polyTime' {B : γ → ℕ} (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun x => bud6 (B x)) enc encUnary :=
  bud6_polyTime.comp hB

end Poly

theorem tgtT_polyTime : ComputableInPolyTime (fun x : YIn × Trip => tgtT x.1 x.2)
    (encPair encYIn encTrip) Alg2.encQT := by
  unfold tgtT; polytime

theorem tgtF_polyTime : ComputableInPolyTime (fun x : YIn × Trip => tgtF x.1 x.2)
    (encPair encYIn encTrip) (encList (encList QTMTInst.encFMat)) := by
  unfold tgtF; polytime

theorem ptupSymm_polyTime' : ComputableInPolyTime PairingInst.equivPair.symm
    (encPair QTMTInst.enc (encList (encList QTMTInst.encFMat))) PairingInst.enc :=
  of_eq fun t => by simp only [PairingInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem yin_tuple_polyTime : ComputableInPolyTime
    (fun w : QTMTInst.Tuple × (List ℕ × List (List FMat)) =>
      ((w.1.1, w.1.2.1, w.1.2.2.1, w.2.1, w.2.2, w.1.2.2.2.2.2.2.2.2.2.2.2) : YIn))
    (encPair GroupIso.ThreeTensor.Alg2.encQT (encPair (encList encUnary)
      (encList (encList QTMTInst.encFMat)))) encYIn := by
  polytime

theorem yinOf_polyTime : ComputableInPolyTime yinOf HeadInst.enc encYIn := by
  have ht : ComputableInPolyTime (fun y : HeadInst => QTMTInst.equivTuple y.base) HeadInst.enc
      GroupIso.ThreeTensor.Alg2.encQT :=
    GroupIso.ThreeTensor.Alg2.qtup_polyTime.comp headBase_polyTime
  have hn : ComputableInPolyTime (fun y : HeadInst => (y.natDims, y.natReps)) HeadInst.enc
      (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))) :=
    (snd _ _).comp headTriple_polyTime
  exact yin_tuple_polyTime.comp (g := fun y : HeadInst =>
    (QTMTInst.equivTuple y.base, (y.natDims, y.natReps))) (ht.prod hn)

theorem catalog_polyTime : ComputableInPolyTime catalog encUnary
    (encList (encPair encUnary encBool)) := by
  unfold catalog; polytime

@[fun_prop]
theorem catalog_polyTime' {γ : Type} {enc : γ ↪ List Bool} {L : γ → ℕ}
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun x => catalog (L x)) enc (encList (encPair encUnary encBool)) :=
  catalog_polyTime.comp hL

theorem triples_polyTime : ComputableInPolyTime triples encUnary (encList encTrip) := by
  unfold triples; polytime

theorem tgtInst_polyTime : ComputableInPolyTime (fun q : HeadInst × Trip => tgtInst q.1 q.2)
    (encPair HeadInst.enc encTrip) PairingInst.enc := by
  have hy : ComputableInPolyTime (fun q : HeadInst × Trip => (yinOf q.1, q.2))
      (encPair HeadInst.enc encTrip) (encPair encYIn encTrip) :=
    (yinOf_polyTime.comp (fst _ _)).prod (snd _ _)
  have h1 : ComputableInPolyTime (fun q : HeadInst × Trip => tgtT (yinOf q.1) q.2)
      (encPair HeadInst.enc encTrip) GroupIso.ThreeTensor.Alg2.encQT :=
    tgtT_polyTime.comp (g := fun q : HeadInst × Trip => (yinOf q.1, q.2)) hy
  have h2 : ComputableInPolyTime (fun q : HeadInst × Trip => tgtF (yinOf q.1) q.2)
      (encPair HeadInst.enc encTrip) (encList (encList QTMTInst.encFMat)) :=
    tgtF_polyTime.comp (g := fun q : HeadInst × Trip => (yinOf q.1, q.2)) hy
  have h3 : ComputableInPolyTime
      (fun q : HeadInst × Trip => QTMTInst.equivTuple.symm (tgtT (yinOf q.1) q.2))
      (encPair HeadInst.enc encTrip) QTMTInst.enc :=
    GroupIso.ThreeTensor.Alg2.qtupSymm_polyTime.comp
      (g := fun q : HeadInst × Trip => tgtT (yinOf q.1) q.2) h1
  have h := ptupSymm_polyTime'.comp (g := fun q : HeadInst × Trip =>
    (QTMTInst.equivTuple.symm (tgtT (yinOf q.1) q.2), tgtF (yinOf q.1) q.2)) (h3.prod h2)
  have e : (fun q : HeadInst × Trip => tgtInst q.1 q.2) = fun q =>
      PairingInst.equivPair.symm (QTMTInst.equivTuple.symm (tgtT (yinOf q.1) q.2),
        tgtF (yinOf q.1) q.2) := funext fun q => tgtInst_eq q.1 q.2
  rw [e]
  exact h

/-- **The construction runs in polynomial time.** -/
theorem cubicTargets_polyTime :
    ComputableInPolyTime cubicTargets HeadInst.enc (encList PairingInst.enc) := by
  have hnd : ComputableInPolyTime (fun y : HeadInst => y.natDims.length) HeadInst.enc
      encUnary := by
    have : ComputableInPolyTime (fun y : HeadInst => y.natDims) HeadInst.enc
        (encList encUnary) := (fst _ _).comp ((snd _ _).comp headTriple_polyTime)
    polytime
  have hL : ComputableInPolyTime (fun y : HeadInst => triples y.natDims.length) HeadInst.enc
      (encList encTrip) := triples_polyTime.comp hnd
  unfold cubicTargets
  exact mapWithInput (f := fun (y : HeadInst) τ => tgtInst y τ) hL tgtInst_polyTime

end GroupIso.W4Cubic
