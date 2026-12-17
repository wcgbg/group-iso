import GroupIso.MTC.Leaves.StarQ
import GroupIso.MTC.Leaves.RestrictPolyTime
import GroupIso.MTC.Leaves.CornerAlg

/-!
# The semisimple step of `lem:semisimple-quotient`: coordinates and lifts

`lem:semisimple-quotient`. Given the instance `x` and the quotient map of `F` in
coordinates (`QuotOK x Q`), the semisimple step

1. computes the involution in the coordinates of `π` (`lem:semisimple-quotient`): for every `F_p`-basis
   element `c = θ^k b_i` of `F`, the image `π(c^*)`, and also `h̄ = π(h)` (`toStarQ`). An element
   `θ^k z` of `F` is expressed in the basis `θ^m b_j` by linear equations over `F_p` on the
   restriction of scalars (`fpCoef`), and `π` is applied to the coefficients (`piOf`);
2. runs the computation in `∏_j Mat(a_j, K_j)` (`starq_semisimple`, a parameter `core` here);
3. lifts the answers to `F` (`lem:semisimple-quotient`): `Σ_s y_s π(c_s) = w` is solved over `F_p` in the
   coordinates of the factors (`liftEqs`), and `Σ_s y_s c_s` is formed over `F_q` (`liftT`).
-/

namespace GroupIso.MTC.Leaves

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA

/-! ### Definitions -/

/-- The transpose of an `n × n` matrix. -/
def transF (n : ℕ) (A : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c => (A.getD c []).getD r []

/-- `(U, V)^* = (Vᵗ, Uᵗ)`. -/
def starPairL (n : ℕ) (b : FPair) : FPair := (transF n b.2, transF n b.1)

/-- The coordinates over `F_p` of `θ^k z ∈ F` in the basis `θ^m b_j` (position `j f + m`): the
equations `Σ_s y_s ι(θ^m b_j) = ι(θ^k z)` over `F_p` on the restriction of scalars. -/
def fpCoef (F : FieldPres) (n : ℕ) (basis : List FPair) (z : FPair) (k : ℕ) : List ℕ :=
  coeffs ((eqSolve F.p (restrictBasis F n basis).length
    (spanEqs (n * F.deg + n * F.deg) (restrictBasis F n basis) (restrictPair F n z k))).getD [])

/-- `π(θ^k z)` in the coordinates of `Q`. -/
def piOf (F : FieldPres) (n : ℕ) (basis : List FPair) (Q : AlgInst.QuotOut) (z : FPair)
    (k : ℕ) : List FMat :=
  (List.range Q.1.length).map fun j => cornerP F.p Q.1 Q.2.1 Q.2.2 (fpCoef F n basis z k) j

/-- The images `π((θ^k b_i)^*)`, at position `i f + k`. -/
def starsOf (F : FieldPres) (n : ℕ) (basis : List FPair) (Q : AlgInst.QuotOut) :
    List (List FMat) :=
  basis.flatMap fun b => (List.range F.deg).map fun k => piOf F n basis Q (starPairL n b) k

/-- The instance of the computation in coordinates. -/
def toStarQ (x : SSQInst) (Q : AlgInst.QuotOut) : StarQInst :=
  ⟨x.field.p, Q.1, Q.2.1, Q.2.2, starsOf x.field x.n x.basis Q, piOf x.field x.n x.basis Q x.h 0⟩

/-- The shifted components `θ^k b_i.1` (or `.2`) of the `F_p`-basis, at position `i f + k`. -/
def shiftedL (F : FieldPres) (basis : List FPair) (sel : FPair → FMat) : List FMat :=
  basis.flatMap fun b => (List.range F.deg).map fun k => shiftMat k (sel b)

/-- `Σ_s y_s θ^k b_i` (position `s = i f + k`), over `F_q`. -/
def liftL (F : FieldPres) (n : ℕ) (basis : List FPair) (y : List ℕ) : FPair :=
  (lcMat F.p (F.deg + F.deg) n n y (shiftedL F basis Prod.fst),
    lcMat F.p (F.deg + F.deg) n n y (shiftedL F basis Prod.snd))

/-- The lift to `F` of an element of `∏_j Mat(a_j, K_j)`. -/
def liftT (F : FieldPres) (n : ℕ) (basis : List FPair) (Q : AlgInst.QuotOut) (w : List FMat) :
    FPair :=
  liftL F n basis (coeffs ((eqSolve F.p Q.2.2.length (liftEqs F.p Q.1 Q.2.1 Q.2.2 w)).getD []))

/-- **The semisimple step**, from the computation in coordinates `core`. -/
def ssqStep (core : StarQInst → StarQOut) (xQ : SSQInst × AlgInst.QuotOut) : SSQOut :=
  ((core (toStarQ xQ.1 xQ.2)).1.map (liftT xQ.1.field xQ.1.n xQ.1.basis xQ.2),
    (core (toStarQ xQ.1 xQ.2)).2.map (liftT xQ.1.field xQ.1.n xQ.1.basis xQ.2))

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem restrictPair_polyTime' {p n k : γ → ℕ} {poly : γ → List ℕ} {b : γ → FPair}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encFPair)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => restrictPair ⟨p x, poly x⟩ (n x) (b x) (k x)) enc encFMat :=
  restrictPair_polyTime.comp (g := fun x => (((p x, poly x), n x, b x), k x))
    (((hp.prod hpoly).prod (hn.prod hb)).prod hk)

@[fun_prop]
theorem restrictBasis_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {basis : γ → List FPair}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime basis enc (encList encFPair)) :
    ComputableInPolyTime (fun x => restrictBasis ⟨p x, poly x⟩ (n x) (basis x)) enc
      (encList encFMat) :=
  restrictBasis_polyTime.comp (g := fun x => ((p x, poly x), n x, basis x))
    ((hp.prod hpoly).prod (hn.prod hb))

@[fun_prop]
theorem shiftMat_polyTime' {k : γ → ℕ} {A : γ → FMat} (hk : ComputableInPolyTime k enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => shiftMat (k x) (A x)) enc encFMat :=
  shiftMat_polyTime.comp (g := fun x => (k x, A x)) (hk.prod hA)

theorem transF_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => transF x.1 x.2)
    (encPair encUnary encFMat) encFMat := by
  unfold transF
  fun_prop

@[fun_prop]
theorem transF_polyTime' {n : γ → ℕ} {A : γ → FMat} (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => transF (n x) (A x)) enc encFMat :=
  transF_polyTime.comp (g := fun x => (n x, A x)) (hn.prod hA)

/-- The encoding of `((p, poly), n, basis)`. -/
abbrev encFNBs : (ℕ × List ℕ) × ℕ × List FPair ↪ List Bool :=
  encPair encField (encPair encUnary (encList encFPair))

theorem fpCoef_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FPair) × FPair × ℕ =>
      fpCoef ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair encFNBs (encPair encFPair encUnary)) (encList encUnary) := by
  unfold fpCoef FieldPres.deg
  fun_prop

@[fun_prop]
theorem fpCoef_polyTime' {p n k : γ → ℕ} {poly : γ → List ℕ} {basis : γ → List FPair}
    {z : γ → FPair} (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime basis enc (encList encFPair))
    (hz : ComputableInPolyTime z enc encFPair) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => fpCoef ⟨p x, poly x⟩ (n x) (basis x) (z x) (k x)) enc
      (encList encUnary) :=
  fpCoef_polyTime.comp (g := fun x => (((p x, poly x), n x, basis x), z x, k x))
    (((hp.prod hpoly).prod (hn.prod hb)).prod (hz.prod hk))

theorem piOf_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut × FPair × ℕ =>
      piOf ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encFNBs (encPair AlgInst.encQuotOut (encPair encFPair encUnary)))
    (encList encFMat) := by
  unfold piOf
  dsimp only
  fun_prop

@[fun_prop]
theorem piOf_polyTime' {p n k : γ → ℕ} {poly : γ → List ℕ} {basis : γ → List FPair}
    {Q : γ → AlgInst.QuotOut} {z : γ → FPair} (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime basis enc (encList encFPair))
    (hQ : ComputableInPolyTime Q enc AlgInst.encQuotOut)
    (hz : ComputableInPolyTime z enc encFPair) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => piOf ⟨p x, poly x⟩ (n x) (basis x) (Q x) (z x) (k x)) enc
      (encList encFMat) :=
  piOf_polyTime.comp (g := fun x => (((p x, poly x), n x, basis x), Q x, z x, k x))
    (((hp.prod hpoly).prod (hn.prod hb)).prod (hQ.prod (hz.prod hk)))

theorem starsOf_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut =>
      starsOf ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2)
    (encPair encFNBs AlgInst.encQuotOut) (encList (encList encFMat)) := by
  unfold starsOf starPairL FieldPres.deg
  fun_prop

theorem liftL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FPair) × List ℕ =>
      liftL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2)
    (encPair encFNBs (encList encUnary)) encFPair := by
  unfold liftL shiftedL FieldPres.deg
  dsimp only
  fun_prop

theorem liftT_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut × List FMat =>
      liftT ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair encFNBs (encPair AlgInst.encQuotOut (encList encFMat))) encFPair := by
  have h := liftL_polyTime
  unfold liftT
  dsimp only
  exact h.comp (g := fun x : ((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut × List FMat =>
    (x.1, coeffs ((eqSolve x.1.1.1 x.2.1.2.2.length
      (liftEqs x.1.1.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2)).getD []))) (by fun_prop)

end PolyTime

/-- The tuples of `SSQInst` with a quotient. -/
abbrev encSQ : SSQInst.Tuple × AlgInst.QuotOut ↪ List Bool :=
  encPair (encPair encField (encPair encUnary (encPair (encList encFMat)
    (encPair (encList encFPair) encFPair)))) AlgInst.encQuotOut

theorem toStarQTuple_polyTime : ComputableInPolyTime
    (fun y : SSQInst.Tuple × AlgInst.QuotOut =>
      ((y.1.1.1, y.2.1, y.2.2.1, y.2.2.2,
        starsOf ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2.2.1 y.2,
        piOf ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2.2.1 y.2 y.1.2.2.2.2 0) : StarQInst.Tuple))
    encSQ StarQInst.encTuple := by
  have hg : ComputableInPolyTime (fun y : SSQInst.Tuple × AlgInst.QuotOut =>
      (((y.1.1.1, y.1.1.2), y.1.2.1, y.1.2.2.2.1), y.2)) encSQ
      (encPair encFNBs AlgInst.encQuotOut) := by fun_prop
  have hs := starsOf_polyTime.comp (g := fun y : SSQInst.Tuple × AlgInst.QuotOut =>
    (((y.1.1.1, y.1.1.2), y.1.2.1, y.1.2.2.2.1), y.2)) hg
  have hp : ComputableInPolyTime (fun y : SSQInst.Tuple × AlgInst.QuotOut =>
      piOf ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2.2.1 y.2 y.1.2.2.2.2 0) encSQ (encList encFMat) := by
    fun_prop
  exact (fst _ _).fst'.fst'.prod ((snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod
    ((snd _ _).snd'.snd'.prod (hs.prod hp))))

/-- **The semisimple step is polynomial-time**, for a polynomial-time computation in
coordinates. -/
theorem ssqStep_polyTime {core : StarQInst → StarQOut}
    (hcore : ComputableInPolyTime core StarQInst.enc StarQInst.encOut) :
    ComputableInPolyTime (ssqStep core) (encPair SSQInst.enc AlgInst.encQuotOut)
      SSQInst.encOut := by
  have ht : ComputableInPolyTime (fun xQ : SSQInst × AlgInst.QuotOut =>
      (SSQInst.equivTuple xQ.1, xQ.2)) (encPair SSQInst.enc AlgInst.encQuotOut) encSQ := by
    have h1 : ComputableInPolyTime SSQInst.equivTuple SSQInst.enc
        (encPair encField (encPair encUnary (encPair (encList encFMat)
          (encPair (encList encFPair) encFPair)))) :=
      ComputableInPolyTime.of_eq fun _ => by rw [SSQInst.enc, encOfEquiv_apply]
    exact (h1.comp (fst _ _)).prod (snd _ _)
  have hs : ComputableInPolyTime StarQInst.equivTuple.symm StarQInst.encTuple StarQInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [StarQInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hout := hcore.comp (hs.comp (toStarQTuple_polyTime.comp ht))
  have hlift : ComputableInPolyTime (fun z : (SSQInst × AlgInst.QuotOut) × List FMat =>
      liftT z.1.1.field z.1.1.n z.1.1.basis z.1.2 z.2)
      (encPair (encPair SSQInst.enc AlgInst.encQuotOut) (encList encFMat)) encFPair := by
    have hg : ComputableInPolyTime (fun z : (SSQInst.Tuple × AlgInst.QuotOut) × List FMat =>
        ((z.1.1.1, z.1.1.2.1, z.1.1.2.2.2.1), z.1.2, z.2)) (encPair encSQ (encList encFMat))
        (encPair encFNBs (encPair AlgInst.encQuotOut (encList encFMat))) := by fun_prop
    have h2 := liftT_polyTime.comp (g := fun z : (SSQInst.Tuple × AlgInst.QuotOut) × List FMat =>
      ((z.1.1.1, z.1.1.2.1, z.1.1.2.2.2.1), z.1.2, z.2)) hg
    exact h2.comp (g := fun z : (SSQInst × AlgInst.QuotOut) × List FMat =>
      ((SSQInst.equivTuple z.1.1, z.1.2), z.2)) ((ht.comp (fst _ _)).prod (snd _ _))
  have h1 := optionMapWithInput (f := fun (xQ : SSQInst × AlgInst.QuotOut) w =>
    liftT xQ.1.field xQ.1.n xQ.1.basis xQ.2 w) ((fst _ _).comp hout) hlift
  have h2 := mapWithInput (f := fun (xQ : SSQInst × AlgInst.QuotOut) w =>
    liftT xQ.1.field xQ.1.n xQ.1.basis xQ.2 w) ((snd _ _).comp hout) hlift
  exact h1.prod h2

end GroupIso.MTC.Leaves
