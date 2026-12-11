import GroupIso.Algo.FpArith.Tensor
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# Arithmetic over `F_p` on lists: polynomial time

Certificates for the operations of `Arith.lean` and `Tensor.lean`, with unary
encodings of the modulus, dimensions and entries and composed `@[fun_prop]` rules.
The folds (`dotP`, `compEntry`, `capDim`, `shapeEntry`) use
`ComputableInPolyTime.foldlWith_of_bounded_growth`: every step stores numbers below `p` or `D + 1`,
or quotients of numbers already stored.
-/

namespace GroupIso.FpArith

open Turing.MultiTapeTM ComputableInPolyTime

/-- The tuple form of shapes. -/
abbrev encShapeT : List (List (ℕ × Bool × ℕ)) ↪ List Bool :=
  encList (encList (encPair encUnary (encPair encBool encUnary)))

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Scalars -/

theorem md_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => md x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold md; polytime

@[fun_prop]
theorem md_polyTime' {p x : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a => md (p a) (x a)) enc encUnary :=
  md_polyTime.comp (g := fun a => (p a, x a)) (hp.prod hx)

theorem elt_polyTime : ComputableInPolyTime (fun x : FMat × ℕ × ℕ => elt x.1 x.2.1 x.2.2)
    (encPair encFMat (encPair encUnary encUnary)) encUnary := by
  unfold elt; fun_prop

@[fun_prop]
theorem elt_polyTime' {A : γ → FMat} {i j : γ → ℕ} (hA : ComputableInPolyTime A enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => elt (A a) (i a) (j a)) enc encUnary :=
  elt_polyTime.comp (g := fun a => (A a, i a, j a)) (hA.prod (hi.prod hj))

theorem vel_polyTime : ComputableInPolyTime (fun x : FVec × ℕ => vel x.1 x.2)
    (encPair encFVec encUnary) encUnary := by
  unfold vel; fun_prop

@[fun_prop]
theorem vel_polyTime' {v : γ → FVec} {i : γ → ℕ} (hv : ComputableInPolyTime v enc encFVec)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => vel (v a) (i a)) enc encUnary :=
  vel_polyTime.comp (g := fun a => (v a, i a)) (hv.prod hi)

/-! ### Dot products -/

/-- `dotStep` with its parameters as one argument. -/
def dotStepQ (par : ℕ × FVec × FVec) (acc l : ℕ) : ℕ := dotStep par.1 par.2.1 par.2.2 acc l

theorem dotStepQ_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × FVec × FVec) × ℕ) × ℕ => dotStepQ q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encUnary (encPair encFVec encFVec)) encUnary) encUnary)
    encUnary := by
  unfold dotStepQ dotStep; fun_prop

theorem dotP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × FVec => dotP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) encUnary := by
  have hpar : ComputableInPolyTime (fun x : ℕ × ℕ × FVec × FVec => (x.1, x.2.2.1, x.2.2.2))
      (encPair encUnary (encPair encUnary (encPair encFVec encFVec)))
      (encPair encUnary (encPair encFVec encFVec)) := by polytime
  have hlist : ComputableInPolyTime (fun x : ℕ × ℕ × FVec × FVec => List.range x.2.1)
      (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) (encList encUnary) := by
    polytime
  have hgrowth : PolyBounded (fun x : ℕ × ℕ × FVec × FVec =>
      (encPair encUnary (encPair encUnary (encPair encFVec encFVec)) x).length)
      (fun x => x.1) := by
    have h1 : ComputableInPolyTime (fun x : ℕ × ℕ × FVec × FVec => x.1)
        (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) encUnary := by polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (encP := encPair encUnary (encPair encFVec encFVec)) hpar hlist
    (const 0) dotStepQ_polyTime hgrowth fun x state l _ => by
      simp only [dotStepQ, dotStep, encUnary_apply, List.length_replicate]
      have := md_le x.1 (state + vel x.2.2.1 l * vel x.2.2.2 l)
      omega

@[fun_prop]
theorem dotP_polyTime' {p n : γ → ℕ} {r v : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => dotP (p a) (n a) (r a) (v a)) enc encUnary :=
  dotP_polyTime.comp (g := fun a => (p a, n a, r a, v a)) (hp.prod (hn.prod (hr.prod hv)))

/-! ### Matrices and vectors -/

@[fun_prop]
theorem ent_polyTime' {A : γ → FMat} {i j : γ → ℕ} (hA : ComputableInPolyTime A enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => ent (A a) (i a) (j a)) enc (encList encUnary) :=
  listGetDWithInput (listGetDWithInput hA hi []) hj []

theorem colL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => colL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFVec := by
  unfold colL; polytime

@[fun_prop]
theorem colL_polyTime' {n j : γ → ℕ} {B : γ → FMat} (hn : ComputableInPolyTime n enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun a => colL (n a) (j a) (B a)) enc encFVec :=
  colL_polyTime.comp (g := fun a => (n a, j a, B a)) (hn.prod (hj.prod hB))

theorem matMulP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FMat => matMulP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold matMulP; polytime

@[fun_prop]
theorem matMulP_polyTime' {p d : γ → ℕ} {A B : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun a => matMulP (p a) (d a) (A a) (B a)) enc encFMat :=
  matMulP_polyTime.comp (g := fun a => (p a, d a, A a, B a)) (hp.prod (hd.prod (hA.prod hB)))

theorem matVecP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FVec => matVecP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFVec))) encFVec := by
  unfold matVecP; polytime

@[fun_prop]
theorem matVecP_polyTime' {p D : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => matVecP (p a) (D a) (A a) (v a)) enc encFVec :=
  matVecP_polyTime.comp (g := fun a => (p a, D a, A a, v a)) (hp.prod (hD.prod (hA.prod hv)))

theorem normMatP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => normMatP x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold normMatP; polytime

@[fun_prop]
theorem normMatP_polyTime' {p d : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => normMatP (p a) (d a) (A a)) enc encFMat :=
  normMatP_polyTime.comp (g := fun a => (p a, d a, A a)) (hp.prod (hd.prod hA))

theorem idMatP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => idMatP x.1 x.2)
    (encPair encUnary encUnary) encFMat := by
  unfold idMatP; polytime

@[fun_prop]
theorem idMatP_polyTime' {p d : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a => idMatP (p a) (d a)) enc encFMat :=
  idMatP_polyTime.comp (g := fun a => (p a, d a)) (hp.prod hd)

theorem unitV_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => unitV x.1 x.2)
    (encPair encUnary encUnary) encFVec := by
  unfold unitV; polytime

@[fun_prop]
theorem unitV_polyTime' {d k : γ → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => unitV (d a) (k a)) enc encFVec :=
  unitV_polyTime.comp (g := fun a => (d a, k a)) (hd.prod hk)

@[fun_prop]
theorem solve_polyTime' {p n m : γ → ℕ} {A : γ → FMat} {b : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hb : ComputableInPolyTime b enc encFVec) :
    ComputableInPolyTime (fun a => FpLA.solve (p a) (n a) (m a) (A a) (b a)) enc
      (encOption encFVec) :=
  FpLA.solve_polyTime.comp (g := fun a => ((p a, n a, m a, A a), b a))
    ((hp.prod (hn.prod (hm.prod hA))).prod hb)

theorem matInvP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => matInvP x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold matInvP; polytime

@[fun_prop]
theorem matInvP_polyTime' {p d : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => matInvP (p a) (d a) (A a)) enc encFMat :=
  matInvP_polyTime.comp (g := fun a => (p a, d a, A a)) (hp.prod (hd.prod hA))

theorem vecAddP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × FVec => vecAddP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) encFVec := by
  unfold vecAddP; polytime

@[fun_prop]
theorem vecAddP_polyTime' {p D : γ → ℕ} {u v : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hu : ComputableInPolyTime u enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => vecAddP (p a) (D a) (u a) (v a)) enc encFVec :=
  vecAddP_polyTime.comp (g := fun a => (p a, D a, u a, v a)) (hp.prod (hD.prod (hu.prod hv)))

theorem vecNegP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => vecNegP x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFVec := by
  unfold vecNegP; polytime

@[fun_prop]
theorem vecNegP_polyTime' {p D : γ → ℕ} {u : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hu : ComputableInPolyTime u enc encFVec) :
    ComputableInPolyTime (fun a => vecNegP (p a) (D a) (u a)) enc encFVec :=
  vecNegP_polyTime.comp (g := fun a => (p a, D a, u a)) (hp.prod (hD.prod hu))

theorem normVecP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => normVecP x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFVec := by
  unfold normVecP; polytime

@[fun_prop]
theorem normVecP_polyTime' {p D : γ → ℕ} {u : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hu : ComputableInPolyTime u enc encFVec) :
    ComputableInPolyTime (fun a => normVecP (p a) (D a) (u a)) enc encFVec :=
  normVecP_polyTime.comp (g := fun a => (p a, D a, u a)) (hp.prod (hD.prod hu))

theorem cochAddP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec × List FVec => cochAddP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFVec)
      (encList encFVec))))) (encList encFVec) := by
  unfold cochAddP; polytime

@[fun_prop]
theorem cochAddP_polyTime' {p D L : γ → ℕ} {f g : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hf : ComputableInPolyTime f enc (encList encFVec))
    (hg : ComputableInPolyTime g enc (encList encFVec)) :
    ComputableInPolyTime (fun a => cochAddP (p a) (D a) (L a) (f a) (g a)) enc (encList encFVec) :=
  cochAddP_polyTime.comp (g := fun a => (p a, D a, L a, f a, g a))
    (hp.prod (hD.prod (hL.prod (hf.prod hg))))

theorem cochNegP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec => cochNegP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec))))
    (encList encFVec) := by
  unfold cochNegP; polytime

@[fun_prop]
theorem cochNegP_polyTime' {p D L : γ → ℕ} {f : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun a => cochNegP (p a) (D a) (L a) (f a)) enc (encList encFVec) :=
  cochNegP_polyTime.comp (g := fun a => (p a, D a, L a, f a)) (hp.prod (hD.prod (hL.prod hf)))

theorem cochZeroP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ => cochZeroP x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList encFVec) := by
  unfold cochZeroP; polytime

@[fun_prop]
theorem cochZeroP_polyTime' {p D L : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun a => cochZeroP (p a) (D a) (L a)) enc (encList encFVec) :=
  cochZeroP_polyTime.comp (g := fun a => (p a, D a, L a)) (hp.prod (hD.prod hL))

theorem normCochP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec => normCochP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec))))
    (encList encFVec) := by
  unfold normCochP; polytime

@[fun_prop]
theorem normCochP_polyTime' {p D L : γ → ℕ} {f : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun a => normCochP (p a) (D a) (L a) (f a)) enc (encList encFVec) :=
  normCochP_polyTime.comp (g := fun a => (p a, D a, L a, f a)) (hp.prod (hD.prod (hL.prod hf)))

/-! ### Permutations -/

theorem pmul_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => pmul x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  unfold pmul; polytime

@[fun_prop]
theorem pmul_polyTime' {m : γ → ℕ} {σ τ : γ → List ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hσ : ComputableInPolyTime σ enc (encList encUnary))
    (hτ : ComputableInPolyTime τ enc (encList encUnary)) :
    ComputableInPolyTime (fun a => pmul (m a) (σ a) (τ a)) enc (encList encUnary) :=
  pmul_polyTime.comp (g := fun a => (m a, σ a, τ a)) (hm.prod (hσ.prod hτ))

theorem pnorm_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => pnorm x.1 x.2)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold pnorm; polytime

@[fun_prop]
theorem pnorm_polyTime' {m : γ → ℕ} {σ : γ → List ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hσ : ComputableInPolyTime σ enc (encList encUnary)) :
    ComputableInPolyTime (fun a => pnorm (m a) (σ a)) enc (encList encUnary) :=
  pnorm_polyTime.comp (g := fun a => (m a, σ a)) (hm.prod hσ)

/-! ### The matrix of a tensor module -/

/-- The parameters of the factor entries: `(p, dims, as, ais)`. -/
abbrev encFacPar : ℕ × List ℕ × List FMat × List FMat ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat) (encList encFMat)))

theorem facEntry_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List FMat × List FMat) × (ℕ × Bool × ℕ) × ℕ × ℕ =>
      facEntry x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encFacPar (encPair (encPair encUnary (encPair encBool encUnary))
      (encPair encUnary encUnary))) encUnary := by
  unfold facEntry; polytime

@[fun_prop]
theorem facEntry_polyTime' {p a b : γ → ℕ} {dims : γ → List ℕ} {as ais : γ → List FMat}
    {f : γ → ℕ × Bool × ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (has : ComputableInPolyTime as enc (encList encFMat))
    (hais : ComputableInPolyTime ais enc (encList encFMat))
    (hf : ComputableInPolyTime f enc (encPair encUnary (encPair encBool encUnary)))
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => facEntry (p x) (dims x) (as x) (ais x) (f x) (a x) (b x))
      enc encUnary :=
  facEntry_polyTime.comp (g := fun x => ((p x, dims x, as x, ais x), f x, a x, b x))
    ((hp.prod (hdims.prod (has.prod hais))).prod (hf.prod (ha.prod hb)))

/-- `compStep` with its parameters as one argument. -/
def compStepQ (par : ℕ × List ℕ × List FMat × List FMat) (st : ℕ × ℕ × ℕ) (f : ℕ × Bool × ℕ) :
    ℕ × ℕ × ℕ :=
  compStep par.1 par.2.1 par.2.2.1 par.2.2.2 st f

theorem compStepQ_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) × (ℕ × Bool × ℕ) =>
      compStepQ q.1.1 q.1.2 q.2)
    (encPair (encPair encFacPar (encPair encUnary (encPair encUnary encUnary)))
      (encPair encUnary (encPair encBool encUnary))) (encPair encUnary (encPair encUnary encUnary)) := by
  unfold compStepQ compStep
  polytime

theorem compEntry_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List FMat × List FMat) × List (ℕ × Bool × ℕ) × ℕ × ℕ =>
      compEntry x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encFacPar (encPair (encList (encPair encUnary (encPair encBool encUnary)))
      (encPair encUnary encUnary))) encUnary := by
  let E := encPair encFacPar (encPair (encList (encPair encUnary (encPair encBool encUnary)))
      (encPair encUnary encUnary))
  have hfold : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List FMat × List FMat) × List (ℕ × Bool × ℕ) × ℕ × ℕ =>
        x.2.1.reverse.foldl (compStepQ x.1) (x.2.2.1, x.2.2.2, md x.1.1 1)) E
      (encPair encUnary (encPair encUnary encUnary)) := by
    have hgrowth : PolyBounded (fun x : (ℕ × List ℕ × List FMat × List FMat) ×
        List (ℕ × Bool × ℕ) × ℕ × ℕ => (E x).length) (fun x => x.1.1) := by
      have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ × List FMat × List FMat) ×
          List (ℕ × Bool × ℕ) × ℕ × ℕ => x.1.1) E encUnary := by polytime
      exact h1.polyBounded
    refine foldlWith_of_bounded_growth (encA := encPair encUnary (encPair encBool encUnary))
      (encL := encList (encPair encUnary (encPair encBool encUnary)))
      (encB := encPair encUnary (encPair encUnary encUnary)) (encP := encFacPar)
      (by polytime) (by polytime) (by polytime) compStepQ_polyTime hgrowth ?_
    intro x st f _
    have h1 : st.1 / x.1.2.1.getD f.1 0 ≤ st.1 := Nat.div_le_self _ _
    have h2 : st.2.1 / x.1.2.1.getD f.1 0 ≤ st.2.1 := Nat.div_le_self _ _
    have h3 := md_le x.1.1 (st.2.2 * facEntry x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 f
      (st.1 % x.1.2.1.getD f.1 0) (st.2.1 % x.1.2.1.getD f.1 0))
    simp only [compStepQ, compStep, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ × ℕ => st.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
  exact hsnd.comp hfold

@[fun_prop]
theorem compEntry_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {as ais : γ → List FMat}
    {c : γ → List (ℕ × Bool × ℕ)} {i j : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (has : ComputableInPolyTime as enc (encList encFMat))
    (hais : ComputableInPolyTime ais enc (encList encFMat))
    (hc : ComputableInPolyTime c enc (encList (encPair encUnary (encPair encBool encUnary))))
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => compEntry (p a) (dims a) (as a) (ais a) (c a) (i a) (j a))
      enc encUnary :=
  compEntry_polyTime.comp (g := fun a => ((p a, dims a, as a, ais a), c a, i a, j a))
    ((hp.prod (hdims.prod (has.prod hais))).prod (hc.prod (hi.prod hj)))

/-- One step of `capDim`, with its parameters as one argument. -/
def capStep (par : ℕ × List ℕ) (acc : ℕ) (f : ℕ × Bool × ℕ) : ℕ :=
  min (acc * par.2.getD f.1 0) (par.1 + 1)

theorem capDim_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (ℕ × Bool × ℕ) => capDim x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList (encPair encUnary
      (encPair encBool encUnary))))) encUnary := by
  let E := encPair encUnary (encPair (encList encUnary) (encList (encPair encUnary
      (encPair encBool encUnary))))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × Bool × ℕ) => capStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary)
        (encPair encUnary (encPair encBool encUnary))) encUnary := by
    unfold capStep; polytime
  have hgrowth : PolyBounded (fun x : ℕ × List ℕ × List (ℕ × Bool × ℕ) => (E x).length)
      (fun x => x.1 + 1) := by
    have h1 : ComputableInPolyTime (fun x : ℕ × List ℕ × List (ℕ × Bool × ℕ) => x.1 + 1) E
        encUnary := by polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encPair encUnary (encPair encBool encUnary))
    (encL := encList (encPair encUnary (encPair encBool encUnary))) (encB := encUnary)
    (encP := encPair encUnary (encList encUnary)) (par := fun x => (x.1, x.2.1))
    (list := fun x => x.2.2) (init := fun _ => 1) (step := capStep)
    (by polytime) (by polytime) (by polytime) hstep hgrowth fun x acc f _ => by
      simp only [capStep, encUnary_apply, List.length_replicate]
      omega

@[fun_prop]
theorem capDim_polyTime' {D : γ → ℕ} {dims : γ → List ℕ} {c : γ → List (ℕ × Bool × ℕ)}
    (hD : ComputableInPolyTime D enc encUnary)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (hc : ComputableInPolyTime c enc (encList (encPair encUnary (encPair encBool encUnary)))) :
    ComputableInPolyTime (fun a => capDim (D a) (dims a) (c a)) enc encUnary :=
  capDim_polyTime.comp (g := fun a => (D a, dims a, c a)) (hD.prod (hdims.prod hc))

theorem capDim_le (D : ℕ) (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : capDim D dims c ≤ D + 1 := by
  rw [capDim, capFold_eq D (fun f => dims.getD f.1 0) c 1 (by omega)]
  exact min_le_right _ _

theorem compEntry_le (p : ℕ) (dims : List ℕ) (as ais : List FMat) (c : List (ℕ × Bool × ℕ))
    (i j : ℕ) : compEntry p dims as ais c i j ≤ p := by
  have key : ∀ (l : List (ℕ × Bool × ℕ)) (st : ℕ × ℕ × ℕ), st.2.2 ≤ p →
      (l.foldl (compStep p dims as ais) st).2.2 ≤ p := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons f l ih => intro st _; exact ih _ (md_le _ _)
  exact key _ _ (md_le _ _)

/-- `shapeStep` with its parameters as one argument. -/
def shapeStepQ (par : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) (st : ℕ × ℕ)
    (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ :=
  shapeStep par.1.1 par.2.1 par.1.2.1 par.1.2.2.1 par.1.2.2.2 par.2.2.1 par.2.2.2 st c

/-- The parameters of the entries of a tensor matrix: `((p, dims, as, ais), D, i, j)`. -/
abbrev encShPar : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encFacPar (encPair encUnary (encPair encUnary encUnary))

theorem shapeStepQ_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) × ℕ × ℕ) ×
        List (ℕ × Bool × ℕ) => shapeStepQ q.1.1 q.1.2 q.2)
    (encPair (encPair encShPar (encPair encUnary encUnary))
      (encList (encPair encUnary (encPair encBool encUnary)))) (encPair encUnary encUnary) := by
  unfold shapeStepQ shapeStep
  polytime

theorem shapeEntry_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) × List (List (ℕ × Bool × ℕ)) =>
      shapeEntry x.1.1.1 x.1.2.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.2 x.1.2.2.1 x.1.2.2.2)
    (encPair encShPar encShapeT) encUnary := by
  let E := encPair encShPar encShapeT
  have hfold : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) ×
          List (List (ℕ × Bool × ℕ)) => x.2.foldl (shapeStepQ x.1) (0, 0)) E
      (encPair encUnary encUnary) := by
    have hgrowth : PolyBounded (fun x : ((ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) ×
        List (List (ℕ × Bool × ℕ)) => (E x).length) (fun x => 2 * (x.1.2.1 + 1) + 2 * x.1.1.1) := by
      have h1 : ComputableInPolyTime (fun x : ((ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ) ×
          List (List (ℕ × Bool × ℕ)) => 2 * (x.1.2.1 + 1) + 2 * x.1.1.1) E encUnary := by
        polytime
      exact h1.polyBounded
    refine foldlWith_of_bounded_growth (encA := encList (encPair encUnary (encPair encBool encUnary)))
      (encL := encShapeT) (encB := encPair encUnary encUnary) (encP := encShPar)
      (by polytime) (by polytime) (by polytime) shapeStepQ_polyTime hgrowth ?_
    intro x st c _
    have h1 := capDim_le x.1.2.1 x.1.1.2.1 c
    have h2 := compEntry_le x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 c
      (x.1.2.2.1 - st.1) (x.1.2.2.2 - st.1)
    simp only [shapeStepQ, shapeStep, length_encPair, encUnary_apply, List.length_replicate]
    split_ifs <;> omega
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ => st.2) (encPair encUnary encUnary) encUnary :=
    by polytime
  exact hsnd.comp hfold

@[fun_prop]
theorem shapeEntry_polyTime' {p D i j : γ → ℕ} {dims : γ → List ℕ} {as ais : γ → List FMat}
    {sh : γ → List (List (ℕ × Bool × ℕ))} (hp : ComputableInPolyTime p enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (has : ComputableInPolyTime as enc (encList encFMat))
    (hais : ComputableInPolyTime ais enc (encList encFMat))
    (hsh : ComputableInPolyTime sh enc encShapeT)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => shapeEntry (p a) (D a) (dims a) (as a) (ais a) (sh a) (i a)
      (j a)) enc encUnary :=
  shapeEntry_polyTime.comp (g := fun a => (((p a, dims a, as a, ais a), D a, i a, j a), sh a))
    (((hp.prod (hdims.prod (has.prod hais))).prod (hD.prod (hi.prod hj))).prod hsh)

theorem tensorMatP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ × List FMat × List FMat × List (List (ℕ × Bool × ℕ)) =>
      tensorMatP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat)
      (encPair (encList encFMat) encShapeT))))) encFMat := by
  unfold tensorMatP; polytime

@[fun_prop]
theorem tensorMatP_polyTime' {p D : γ → ℕ} {dims : γ → List ℕ} {as ais : γ → List FMat}
    {sh : γ → List (List (ℕ × Bool × ℕ))} (hp : ComputableInPolyTime p enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (has : ComputableInPolyTime as enc (encList encFMat))
    (hais : ComputableInPolyTime ais enc (encList encFMat))
    (hsh : ComputableInPolyTime sh enc encShapeT) :
    ComputableInPolyTime (fun a => tensorMatP (p a) (D a) (dims a) (as a) (ais a) (sh a)) enc
      encFMat :=
  tensorMatP_polyTime.comp (g := fun a => (p a, D a, dims a, as a, ais a, sh a))
    (hp.prod (hD.prod (hdims.prod (has.prod (hais.prod hsh)))))

end Compositional

end GroupIso.FpArith
