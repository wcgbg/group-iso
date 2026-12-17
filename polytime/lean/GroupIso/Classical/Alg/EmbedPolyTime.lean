import GroupIso.Classical.Alg.Embed
import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# The embedding of `family:cogenerator`: polynomial time

`embAlg` (`Embed.lean`) runs in time polynomial in the encoded pair (instance, module): one
kernel computation over `F_p` in `c D` unknowns, with `c` the dimension of the module and `D` the
length of the listed vectors of `N` and `P`, plus block-diagonal assembly. Every step is a
composition of certified routines; there is no loop with a growing state.
-/

namespace GroupIso.Classical.Alg

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem fpKernel_polyTime' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => FpLA.kernel (p x) (n x) (m x) (A x)) enc (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

end Compositional

/-! ### The linear system -/

theorem coefRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec × FVec => coefRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFVec encFVec)))) encFVec := by
  unfold coefRow
  polytime

theorem eqRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec × FVec × FVec × FVec =>
      eqRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFVec (encPair encFVec
      (encPair encFVec encFVec)))))) encFVec := by
  unfold eqRow
  polytime

theorem vecMatP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × FMat => vecMatP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec encFMat))) encFVec := by
  unfold vecMatP
  polytime

theorem annL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => annL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encFVec) := by
  unfold annL
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem coefRow_polyTime' {p c D : γ → ℕ} {z n : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hz : ComputableInPolyTime z enc encFVec)
    (hn : ComputableInPolyTime n enc encFVec) :
    ComputableInPolyTime (fun x => coefRow (p x) (c x) (D x) (z x) (n x)) enc encFVec :=
  coefRow_polyTime.comp (g := fun x => (p x, c x, D x, z x, n x))
    (hp.prod (hc.prod (hD.prod (hz.prod hn))))

@[fun_prop]
theorem eqRow_polyTime' {p c D : γ → ℕ} {z zA gn n : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hz : ComputableInPolyTime z enc encFVec)
    (hzA : ComputableInPolyTime zA enc encFVec) (hgn : ComputableInPolyTime gn enc encFVec)
    (hn : ComputableInPolyTime n enc encFVec) :
    ComputableInPolyTime (fun x => eqRow (p x) (c x) (D x) (z x) (zA x) (gn x) (n x)) enc
      encFVec :=
  eqRow_polyTime.comp (g := fun x => (p x, c x, D x, z x, zA x, gn x, n x))
    (hp.prod (hc.prod (hD.prod (hz.prod (hzA.prod (hgn.prod hn))))))

@[fun_prop]
theorem vecMatP_polyTime' {p c : γ → ℕ} {z : γ → FVec} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hz : ComputableInPolyTime z enc encFVec) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => vecMatP (p x) (c x) (z x) (A x)) enc encFVec :=
  vecMatP_polyTime.comp (g := fun x => (p x, c x, z x, A x)) (hp.prod (hc.prod (hz.prod hA)))

@[fun_prop]
theorem annL_polyTime' {p c : γ → ℕ} {S : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encFVec)) :
    ComputableInPolyTime (fun x => annL (p x) (c x) (S x)) enc (encList encFVec) :=
  annL_polyTime.comp (g := fun x => (p x, c x, S x)) (hp.prod (hc.prod hS))

end Compositional

theorem homRowsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × List FMat × List FVec × List FVec × List FVec × List FVec =>
      homRowsL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFMat) (encPair (encList encFVec) (encPair (encList encFVec)
        (encPair (encList encFVec) (encList encFVec))))))))) encFMat := by
  unfold homRowsL
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem homRowsL_polyTime' {p c D : γ → ℕ} {G acts : γ → List FMat} {N P A B : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hG : ComputableInPolyTime G enc (encList encFMat))
    (hacts : ComputableInPolyTime acts enc (encList encFMat))
    (hN : ComputableInPolyTime N enc (encList encFVec))
    (hP : ComputableInPolyTime P enc (encList encFVec))
    (hA : ComputableInPolyTime A enc (encList encFVec))
    (hB : ComputableInPolyTime B enc (encList encFVec)) :
    ComputableInPolyTime (fun x => homRowsL (p x) (c x) (D x) (G x) (acts x) (N x) (P x) (A x)
      (B x)) enc encFMat :=
  homRowsL_polyTime.comp (g := fun x => (p x, c x, D x, G x, acts x, N x, P x, A x, B x))
    (hp.prod (hc.prod (hD.prod (hG.prod (hacts.prod (hN.prod (hP.prod (hA.prod hB))))))))

end Compositional

theorem homSolsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × List FMat × List FVec × List FVec × List FVec × List FVec =>
      homSolsL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFMat) (encPair (encList encFVec) (encPair (encList encFVec)
        (encPair (encList encFVec) (encList encFVec))))))))) (encList encFVec) := by
  unfold homSolsL
  polytime

/-! ### Generators and blocks -/

theorem genMatsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ × List (List FMat) × List (List (ℕ × Bool × ℕ)) =>
      genMatsL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary)
      (encPair (encList (encList encFMat)) encShapeT)))) (encList encFMat) := by
  unfold genMatsL invsL untwistT
  polytime

theorem iotaL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × List FVec => iotaL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) encFMat := by
  unfold iotaL
  polytime

/-- The row `i` of `blockDiagL s r c A`. -/
def bdRow (s r c : ℕ) (A : FMat) (i : ℕ) : FVec :=
  (List.range (s * c)).map fun j =>
    if (i / r == j / c) = true then GroupIso.MTC.Alg.entry A (i % r) (j % c) else []

theorem bdRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat) × ℕ => bdRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encUnary) encFVec := by
  unfold bdRow
  polytime

theorem blockDiagL_eq (s r c : ℕ) (A : FMat) :
    blockDiagL s r c A = (List.range (s * r)).map fun i => bdRow s r c A i := by
  simp [blockDiagL, bdRow, GroupIso.MTC.Alg.entry]

theorem blockDiagL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => blockDiagL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFMat := by
  simp only [blockDiagL_eq]
  exact mapWithInput (f := fun (x : ℕ × ℕ × ℕ × FMat) i => bdRow x.1 x.2.1 x.2.2.1 x.2.2.2 i)
    (by polytime) bdRow_polyTime

theorem blockVecL_eq (s n i : ℕ) (v : FVec) : blockVecL s n i v =
    (List.range (s * n)).map fun k => if (k / n == i) = true then v.getD (k % n) [] else [] := by
  simp [blockVecL]

theorem blockVecL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec => blockVecL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFVec))) encFVec := by
  simp only [blockVecL_eq]
  polytime

theorem blockRowsL_eq (s n i : ℕ) (X : FMat) : blockRowsL s n i X =
    (List.range (s * n)).map fun k => if (k / n == i) = true then X.getD (k % n) [] else [] := by
  simp [blockRowsL]

theorem blockRowsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => blockRowsL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFMat := by
  simp only [blockRowsL_eq]
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem homSolsL_polyTime' {p c D : γ → ℕ} {G acts : γ → List FMat} {N P A B : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hG : ComputableInPolyTime G enc (encList encFMat))
    (hacts : ComputableInPolyTime acts enc (encList encFMat))
    (hN : ComputableInPolyTime N enc (encList encFVec))
    (hP : ComputableInPolyTime P enc (encList encFVec))
    (hA : ComputableInPolyTime A enc (encList encFVec))
    (hB : ComputableInPolyTime B enc (encList encFVec)) :
    ComputableInPolyTime (fun x => homSolsL (p x) (c x) (D x) (G x) (acts x) (N x) (P x) (A x)
      (B x)) enc (encList encFVec) :=
  homSolsL_polyTime.comp (g := fun x => (p x, c x, D x, G x, acts x, N x, P x, A x, B x))
    (hp.prod (hc.prod (hD.prod (hG.prod (hacts.prod (hN.prod (hP.prod (hA.prod hB))))))))

@[fun_prop]
theorem genMatsL_polyTime' {p D : γ → ℕ} {dims : γ → List ℕ} {gens : γ → List (List FMat)}
    {sh : γ → List (List (ℕ × Bool × ℕ))}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (hgens : ComputableInPolyTime gens enc (encList (encList encFMat)))
    (hsh : ComputableInPolyTime sh enc encShapeT) :
    ComputableInPolyTime (fun x => genMatsL (p x) (D x) (dims x) (gens x) (sh x)) enc
      (encList encFMat) :=
  genMatsL_polyTime.comp (g := fun x => (p x, D x, dims x, gens x, sh x))
    (hp.prod (hD.prod (hdims.prod (hgens.prod hsh))))

@[fun_prop]
theorem iotaL_polyTime' {c D : γ → ℕ} {sols : γ → List FVec}
    (hc : ComputableInPolyTime c enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hs : ComputableInPolyTime sols enc (encList encFVec)) :
    ComputableInPolyTime (fun x => iotaL (c x) (D x) (sols x)) enc encFMat :=
  iotaL_polyTime.comp (g := fun x => (c x, D x, sols x)) (hc.prod (hD.prod hs))

@[fun_prop]
theorem blockDiagL_polyTime' {s r c : γ → ℕ} {A : γ → FMat}
    (hs : ComputableInPolyTime s enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => blockDiagL (s x) (r x) (c x) (A x)) enc encFMat :=
  blockDiagL_polyTime.comp (g := fun x => (s x, r x, c x, A x)) (hs.prod (hr.prod (hc.prod hA)))

@[fun_prop]
theorem blockVecL_polyTime' {s n i : γ → ℕ} {v : γ → FVec}
    (hs : ComputableInPolyTime s enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => blockVecL (s x) (n x) (i x) (v x)) enc encFVec :=
  blockVecL_polyTime.comp (g := fun x => (s x, n x, i x, v x)) (hs.prod (hn.prod (hi.prod hv)))

@[fun_prop]
theorem blockRowsL_polyTime' {s n i : γ → ℕ} {X : γ → FMat}
    (hs : ComputableInPolyTime s enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hX : ComputableInPolyTime X enc encFMat) :
    ComputableInPolyTime (fun x => blockRowsL (s x) (n x) (i x) (X x)) enc encFMat :=
  blockRowsL_polyTime.comp (g := fun x => (s x, n x, i x, X x)) (hs.prod (hn.prod (hi.prod hX)))

end Compositional

/-! ### Powers of a presented target model -/

/-- One step of `sumNat` (with an unused parameter). -/
def sumNatStep (_ acc a : ℕ) : ℕ := acc + a

/-- The sum of a list, as a fold. -/
def sumNat (l : List ℕ) : ℕ := l.foldl (sumNatStep 0) 0

theorem sumNat_eq (l : List ℕ) : sumNat l = l.sum := by
  rw [sumNat, List.sum_eq_foldl]
  rfl

theorem sumNatStep_polyTime : ComputableInPolyTime
    (fun q : (ℕ × ℕ) × ℕ => sumNatStep q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold sumNatStep; polytime

theorem sumNat_polyTime : ComputableInPolyTime sumNat (encList encUnary) encUnary := by
  have hgrowth : PolyBounded (fun l : List ℕ => (encList encUnary l).length)
      (fun l => (encList encUnary l).length) := PolyBounded.self
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encUnary) (par := fun _ => 0) (step := sumNatStep) (const 0) id' (const 0)
    sumNatStep_polyTime hgrowth fun l acc a ha => by
      simp only [encUnary_apply, List.length_replicate, sumNatStep]
      have := GroupIso.FqLA.le_length_encList_unary ha
      omega

theorem size_polyTime : ComputableInPolyTime SumPres.size SumPres.enc encUnary := by
  have h : ComputableInPolyTime SumPres.equivTuple SumPres.enc SumPres.encTup :=
    of_eq fun _ => rfl
  have h2 : ComputableInPolyTime
      (fun t : SumPres.Tuple => 2 * (t.2.1 * t.2.2.1 * (t.1.2.length - 1))) SumPres.encTup
      encUnary := by
    polytime
  exact h2.comp h

theorem dim_eq (M : ModelPres) : M.dim = sumNat (M.summands.map SumPres.size) := by
  rw [sumNat_eq, ModelPres.dim]

/-- The encoding of the tuple form of a presented model. -/
abbrev encMTup : List SumPres × List FVec ↪ List Bool :=
  encPair (encList SumPres.enc) (encList encFVec)

theorem model_tup : ComputableInPolyTime (fun M : ModelPres => (M.summands, M.rel)) ModelPres.enc
    encMTup :=
  of_eq fun _ => rfl

theorem dim_polyTime : ComputableInPolyTime ModelPres.dim ModelPres.enc encUnary := by
  have h : ComputableInPolyTime (fun t : List SumPres × List FVec =>
      sumNat (t.1.map SumPres.size)) encMTup encUnary :=
    sumNat_polyTime.comp ((mapWithInput (f := fun _ S => SumPres.size S) (fst _ _)
      (size_polyTime.comp (snd _ _))))
  have heq : ModelPres.dim = (fun t : List SumPres × List FVec => sumNat (t.1.map SumPres.size)) ∘
      (fun M : ModelPres => (M.summands, M.rel)) := by
    funext M
    exact dim_eq M
  rw [heq]
  exact h.comp model_tup

/-- `powModel` on tuples. -/
def powModelT (s : ℕ) (t : List SumPres × List FVec) : List SumPres × List FVec :=
  ((List.range s).flatMap fun _ => t.1,
    (List.range s).flatMap fun i => t.2.map (blockVecL s (sumNat (t.1.map SumPres.size)) i))

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem size_polyTime' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).size) enc encUnary := size_polyTime.comp hS

@[fun_prop]
theorem sumNat_polyTime' {l : γ → List ℕ} (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun x => sumNat (l x)) enc encUnary := sumNat_polyTime.comp hl

@[fun_prop]
theorem dim_polyTime' {M : γ → ModelPres} (hM : ComputableInPolyTime M enc ModelPres.enc) :
    ComputableInPolyTime (fun x => (M x).dim) enc encUnary := dim_polyTime.comp hM

end Compositional

theorem powModelT_polyTime : ComputableInPolyTime
    (fun x : ℕ × (List SumPres × List FVec) => powModelT x.1 x.2)
    (encPair encUnary encMTup) encMTup := by
  unfold powModelT
  polytime

theorem powModel_polyTime : ComputableInPolyTime (fun x : ℕ × ModelPres => powModel x.1 x.2)
    (encPair encUnary ModelPres.enc) ModelPres.enc := by
  have hin : ComputableInPolyTime (fun x : ℕ × ModelPres => (x.1, (x.2.summands, x.2.rel)))
      (encPair encUnary ModelPres.enc) (encPair encUnary encMTup) :=
    of_eq fun _ => rfl
  have hout : ComputableInPolyTime (fun t : List SumPres × List FVec => (⟨t.1, t.2⟩ : ModelPres))
      encMTup ModelPres.enc :=
    of_eq fun _ => rfl
  have heq : (fun x : ℕ × ModelPres => powModel x.1 x.2) =
      (fun t : List SumPres × List FVec => (⟨t.1, t.2⟩ : ModelPres)) ∘
        (fun x : ℕ × (List SumPres × List FVec) => powModelT x.1 x.2) ∘
          (fun x : ℕ × ModelPres => (x.1, (x.2.summands, x.2.rel))) := by
    funext x
    simp only [Function.comp_apply, powModel, powModelT, dim_eq]
  rw [heq]
  exact hout.comp (powModelT_polyTime.comp hin)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem powModel_polyTime' {s : γ → ℕ} {M : γ → ModelPres}
    (hs : ComputableInPolyTime s enc encUnary) (hM : ComputableInPolyTime M enc ModelPres.enc) :
    ComputableInPolyTime (fun x => powModel (s x) (M x)) enc ModelPres.enc :=
  powModel_polyTime.comp (g := fun x => (s x, M x)) (hs.prod hM)

end Compositional

/-! ### The algorithm -/

/-- The encoding of instances as tuples. -/
abbrev encTI : ReprRedInst.Tuple ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
    (encPair encShapeT (encPair (encList encFVec) (encPair (encList encFVec) encUnary)))))

/-- The encoding of a presented subquotient as a tuple. -/
abbrev encTQ : ℕ × List FMat × List FVec × List FVec ↪ List Bool :=
  encPair encUnary (encPair (encList encFMat) (encPair (encList encFVec) (encList encFVec)))

/-- The encoding of answers as tuples. -/
noncomputable abbrev encTO : ReprRedOut.Tuple ↪ List Bool :=
  encPair (encPair encTQ encTQ) (encPair encFMat (encPair encFMat
    (encPair (encList (encPair (encOption (encPair encUnary encBool)) (encPair encUnary encFMat)))
      (encPair ModelPres.enc encFMat))))

/-- The admissible maps, on tuples. -/
def embSolsT (x : ReprRedInst.Tuple × ReprRedOut.Tuple) : List FVec :=
  homSolsL x.1.1 x.2.1.1.1 (dimML x.1.2.2.2.2.1 x.1.2.2.2.2.2.1)
    (genMatsL x.1.1 (dimML x.1.2.2.2.2.1 x.1.2.2.2.2.2.1) x.1.2.1 x.1.2.2.1 x.1.2.2.2.1)
    x.2.1.1.2.1 x.1.2.2.2.2.2.1 x.1.2.2.2.2.1 x.2.1.1.2.2.1 x.2.1.1.2.2.2

/-- The powers of a presented subquotient, on tuples. -/
def powQT (s : ℕ) (Q : ℕ × List FMat × List FVec × List FVec) : ℕ × List FMat × List FVec × List FVec :=
  (s * Q.1, Q.2.1.map (blockDiagL s Q.1 Q.1),
    (List.range s).flatMap (fun i => Q.2.2.1.map (blockVecL s Q.1 i)),
    (List.range s).flatMap (fun i => Q.2.2.2.map (blockVecL s Q.1 i)))

/-- The answer, on tuples, for a given number `s` of copies and solutions `sols`. -/
def embOutT (x : ReprRedInst.Tuple × ReprRedOut.Tuple) (sols : List FVec) : ReprRedOut.Tuple :=
  ((powQT sols.length x.2.1.1, powQT sols.length x.2.1.2),
    iotaL x.2.1.1.1 (dimML x.1.2.2.2.2.1 x.1.2.2.2.2.2.1) sols,
    blockDiagL sols.length x.2.1.2.1 x.2.1.1.1 x.2.2.2.1,
    (List.range sols.length).flatMap (fun i =>
      x.2.2.2.2.1.map fun e => (e.1, e.2.1, blockRowsL sols.length x.2.1.1.1 i e.2.2)),
    powModel sols.length x.2.2.2.2.2.1,
    blockDiagL sols.length x.2.2.2.2.2.1.dim x.2.1.2.1 x.2.2.2.2.2.2)

theorem powQT_polyTime : ComputableInPolyTime
    (fun x : ℕ × (ℕ × List FMat × List FVec × List FVec) => powQT x.1 x.2)
    (encPair encUnary encTQ) encTQ := by
  unfold powQT
  polytime

theorem dimML_eq_getD (P N : List FVec) : dimML P N = ((P ++ N).getD 0 []).length := by
  cases h : P ++ N <;> simp [dimML, h]

theorem dimML_polyTime : ComputableInPolyTime (fun x : List FVec × List FVec => dimML x.1 x.2)
    (encPair (encList encFVec) (encList encFVec)) encUnary := by
  simp only [dimML_eq_getD]
  have happ : ComputableInPolyTime (fun x : List FVec × List FVec => x.1 ++ x.2)
      (encPair (encList encFVec) (encList encFVec)) (encList encFVec) := by
    polytime
  exact (length_list _).comp' (listGetDWithInput happ (const 0) [])

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem powQT_polyTime' {s : γ → ℕ} {Q : γ → ℕ × List FMat × List FVec × List FVec}
    (hs : ComputableInPolyTime s enc encUnary) (hQ : ComputableInPolyTime Q enc encTQ) :
    ComputableInPolyTime (fun x => powQT (s x) (Q x)) enc encTQ :=
  powQT_polyTime.comp (g := fun x => (s x, Q x)) (hs.prod hQ)

@[fun_prop]
theorem dimML_polyTime' {P N : γ → List FVec} (hP : ComputableInPolyTime P enc (encList encFVec))
    (hN : ComputableInPolyTime N enc (encList encFVec)) :
    ComputableInPolyTime (fun x => dimML (P x) (N x)) enc encUnary :=
  dimML_polyTime.comp (g := fun x => (P x, N x)) (hP.prod hN)

end Compositional

theorem embOutT_polyTime : ComputableInPolyTime
    (fun x : (ReprRedInst.Tuple × ReprRedOut.Tuple) × List FVec => embOutT x.1 x.2)
    (encPair (encPair encTI encTO) (encList encFVec)) encTO := by
  unfold embOutT
  polytime

theorem embSolsT_polyTime : ComputableInPolyTime embSolsT (encPair encTI encTO)
    (encList encFVec) := by
  unfold embSolsT
  polytime

theorem equivTuple_embAlg (x : ReprRedInst × ReprRedOut) :
    ReprRedOut.equivTuple (embAlg x) =
      embOutT (ReprRedInst.equivTuple x.1, ReprRedOut.equivTuple x.2)
        (embSolsT (ReprRedInst.equivTuple x.1, ReprRedOut.equivTuple x.2)) := by
  obtain ⟨⟨p, dims, gens, shape, P, N, budget⟩, o⟩ := x
  rfl

/-- **`embAlg` runs in polynomial time.** -/
theorem embAlg_polyTime : ComputableInPolyTime embAlg (encPair ReprRedInst.enc ReprRedOut.enc)
    ReprRedOut.enc := by
  have hin : ComputableInPolyTime
      (fun x : ReprRedInst × ReprRedOut => (ReprRedInst.equivTuple x.1, ReprRedOut.equivTuple x.2))
      (encPair ReprRedInst.enc ReprRedOut.enc) (encPair encTI encTO) :=
    ComputableInPolyTime.of_eq fun _ => by
      simp only [encPair_apply, ReprRedInst.enc, ReprRedOut.enc, encOfEquiv_apply]
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hT : ComputableInPolyTime (fun y : ReprRedInst.Tuple × ReprRedOut.Tuple =>
      embOutT y (embSolsT y)) (encPair encTI encTO) encTO :=
    embOutT_polyTime.comp (g := fun y => (y, embSolsT y)) ((ComputableInPolyTime.id').prod
      embSolsT_polyTime)
  have heq : embAlg = fun x => ReprRedOut.equivTuple.symm
      (embOutT (ReprRedInst.equivTuple x.1, ReprRedOut.equivTuple x.2)
        (embSolsT (ReprRedInst.equivTuple x.1, ReprRedOut.equivTuple x.2))) := by
    funext x
    rw [← equivTuple_embAlg, Equiv.symm_apply_apply]
  rw [heq]
  exact hout.comp (hT.comp hin)

end GroupIso.Classical.Alg
