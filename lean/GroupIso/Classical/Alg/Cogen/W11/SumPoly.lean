import GroupIso.Classical.Alg.Cogen.W11.SumList

/-!
# The direct sum of two answers in polynomial time

A helper for `W9Cogen.twoEnvCover_alg_sq`, namespace `GroupIso.W11Cogen`: `sumOut` (`SumList.lean`)
is computed in polynomial time from the encoded pair of answers (`sumOut_polyTime`); it is
list assembly (block copies of vectors and block-diagonal matrices).
-/

namespace GroupIso.W11Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Classical.Alg

theorem inlL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => inlL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFVec := by
  unfold inlL
  polytime

theorem inrL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => inrL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFVec := by
  unfold inrL
  polytime

/-- The row `i` of `diagL r₁ c₁ r₂ c₂ A B`. -/
def dgRow (r₁ c₁ c₂ : ℕ) (A B : FMat) (i : ℕ) : FVec :=
  (List.range (c₁ + c₂)).map fun j =>
    if i < r₁ then (if j < c₁ then GroupIso.MTC.Alg.entry A i j else [])
    else (if j < c₁ then [] else GroupIso.MTC.Alg.entry B (i - r₁) (j - c₁))

theorem dgRow_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × ℕ) × FMat × FMat) × ℕ => dgRow x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFMat encFMat))
      encUnary) encFVec := by
  unfold dgRow
  polytime

theorem diagL_eq (r₁ c₁ r₂ c₂ : ℕ) (A B : FMat) :
    diagL r₁ c₁ r₂ c₂ A B = (List.range (r₁ + r₂)).map fun i => dgRow r₁ c₁ c₂ A B i := by
  simp [diagL, dgRow, GroupIso.MTC.Alg.entry]

theorem diagL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × FMat × FMat => diagL x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encFMat encFMat)) encFMat := by
  simp only [diagL_eq]
  exact mapWithInput (f := fun (x : (ℕ × ℕ × ℕ × ℕ) × FMat × FMat) i =>
      dgRow x.1.1 x.1.2.1 x.1.2.2.2 x.2.1 x.2.2 i)
    (by polytime) (dgRow_polyTime.comp (g := fun y : ((ℕ × ℕ × ℕ × ℕ) × FMat × FMat) × ℕ =>
      (((y.1.1.1, y.1.1.2.1, y.1.1.2.2.2), y.1.2.1, y.1.2.2), y.2)) (by polytime))

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem inlL_polyTime' {m n : γ → ℕ} {v : γ → FVec} (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => inlL (m x) (n x) (v x)) enc encFVec :=
  inlL_polyTime.comp (g := fun x => (m x, n x, v x)) (hm.prod (hn.prod hv))

@[fun_prop]
theorem inrL_polyTime' {m n : γ → ℕ} {v : γ → FVec} (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => inrL (m x) (n x) (v x)) enc encFVec :=
  inrL_polyTime.comp (g := fun x => (m x, n x, v x)) (hm.prod (hn.prod hv))

@[fun_prop]
theorem diagL_polyTime' {r₁ c₁ r₂ c₂ : γ → ℕ} {A B : γ → FMat}
    (h1 : ComputableInPolyTime r₁ enc encUnary) (h2 : ComputableInPolyTime c₁ enc encUnary)
    (h3 : ComputableInPolyTime r₂ enc encUnary) (h4 : ComputableInPolyTime c₂ enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun x => diagL (r₁ x) (c₁ x) (r₂ x) (c₂ x) (A x) (B x)) enc encFMat :=
  diagL_polyTime.comp (g := fun x => ((r₁ x, c₁ x, r₂ x, c₂ x), A x, B x))
    ((h1.prod (h2.prod (h3.prod h4))).prod (hA.prod hB))

end Compositional

/-- `sumQ` on tuples. -/
def sumQT (Q₁ Q₂ : ℕ × List FMat × List FVec × List FVec) : ℕ × List FMat × List FVec × List FVec :=
  (Q₁.1 + Q₂.1, (List.range (max Q₁.2.1.length Q₂.2.1.length)).map (fun j =>
      diagL Q₁.1 Q₁.1 Q₂.1 Q₂.1 (Q₁.2.1.getD j []) (Q₂.2.1.getD j [])),
    Q₁.2.2.1.map (inlL Q₁.1 Q₂.1) ++ Q₂.2.2.1.map (inrL Q₁.1 Q₂.1),
    Q₁.2.2.2.map (inlL Q₁.1 Q₂.1) ++ Q₂.2.2.2.map (inrL Q₁.1 Q₂.1))

theorem sumQT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List FMat × List FVec × List FVec) × (ℕ × List FMat × List FVec × List FVec) =>
      sumQT x.1 x.2) (encPair encTQ encTQ) encTQ := by
  unfold sumQT
  polytime

/-- `sumModel` on tuples. -/
def sumModelT (t₁ t₂ : List SumPres × List FVec) : List SumPres × List FVec :=
  (t₁.1 ++ t₂.1, t₁.2.map (inlL (sumNat (t₁.1.map SumPres.size)) (sumNat (t₂.1.map SumPres.size))) ++
    t₂.2.map (inrL (sumNat (t₁.1.map SumPres.size)) (sumNat (t₂.1.map SumPres.size))))

theorem sumModelT_polyTime : ComputableInPolyTime
    (fun x : (List SumPres × List FVec) × (List SumPres × List FVec) => sumModelT x.1 x.2)
    (encPair encMTup encMTup) encMTup := by
  unfold sumModelT
  polytime

theorem sumModel_polyTime : ComputableInPolyTime (fun x : ModelPres × ModelPres => sumModel x.1 x.2)
    (encPair ModelPres.enc ModelPres.enc) ModelPres.enc := by
  have hin : ComputableInPolyTime
      (fun x : ModelPres × ModelPres => ((x.1.summands, x.1.rel), (x.2.summands, x.2.rel)))
      (encPair ModelPres.enc ModelPres.enc) (encPair encMTup encMTup) :=
    of_eq fun _ => rfl
  have hout : ComputableInPolyTime (fun t : List SumPres × List FVec => (⟨t.1, t.2⟩ : ModelPres))
      encMTup ModelPres.enc :=
    of_eq fun _ => rfl
  have heq : (fun x : ModelPres × ModelPres => sumModel x.1 x.2) =
      (fun t : List SumPres × List FVec => (⟨t.1, t.2⟩ : ModelPres)) ∘
        (fun x : (List SumPres × List FVec) × (List SumPres × List FVec) => sumModelT x.1 x.2) ∘
          (fun x : ModelPres × ModelPres => ((x.1.summands, x.1.rel), (x.2.summands, x.2.rel))) := by
    funext x
    simp only [Function.comp_apply, sumModel, sumModelT, dim_eq]
  rw [heq]
  exact hout.comp (sumModelT_polyTime.comp hin)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem sumModel_polyTime' {M₁ M₂ : γ → ModelPres} (h₁ : ComputableInPolyTime M₁ enc ModelPres.enc)
    (h₂ : ComputableInPolyTime M₂ enc ModelPres.enc) :
    ComputableInPolyTime (fun x => sumModel (M₁ x) (M₂ x)) enc ModelPres.enc :=
  sumModel_polyTime.comp (g := fun x => (M₁ x, M₂ x)) (h₁.prod h₂)

@[fun_prop]
theorem sumQT_polyTime' {Q₁ Q₂ : γ → ℕ × List FMat × List FVec × List FVec}
    (h₁ : ComputableInPolyTime Q₁ enc encTQ) (h₂ : ComputableInPolyTime Q₂ enc encTQ) :
    ComputableInPolyTime (fun x => sumQT (Q₁ x) (Q₂ x)) enc encTQ :=
  sumQT_polyTime.comp (g := fun x => (Q₁ x, Q₂ x)) (h₁.prod h₂)

end Compositional

/-- `sumOut` on tuples. -/
noncomputable def sumOutT (x : ReprRedOut.Tuple × ReprRedOut.Tuple) : ReprRedOut.Tuple :=
  ((sumQT x.1.1.2 x.2.1.2, sumQT x.1.1.2 x.2.1.2), [],
    diagL x.1.1.2.1 x.1.1.2.1 x.2.1.2.1 x.2.1.2.1 x.1.2.2.1 x.2.2.2.1, [],
    sumModel x.1.2.2.2.2.1 x.2.2.2.2.2.1,
    diagL x.1.2.2.2.2.1.dim x.1.1.2.1 x.2.2.2.2.2.1.dim x.2.1.2.1 x.1.2.2.2.2.2 x.2.2.2.2.2.2)

theorem sumOutT_polyTime : ComputableInPolyTime sumOutT (encPair encTO encTO) encTO := by
  unfold sumOutT
  polytime

theorem equivTuple_sumOut (o₁ o₂ : ReprRedOut) :
    ReprRedOut.equivTuple (sumOut o₁ o₂) =
      sumOutT (ReprRedOut.equivTuple o₁, ReprRedOut.equivTuple o₂) := rfl

/-- **`sumOut` runs in polynomial time.** -/
theorem sumOut_polyTime : ComputableInPolyTime (fun x : ReprRedOut × ReprRedOut => sumOut x.1 x.2)
    (encPair ReprRedOut.enc ReprRedOut.enc) ReprRedOut.enc := by
  have hin : ComputableInPolyTime
      (fun x : ReprRedOut × ReprRedOut => (ReprRedOut.equivTuple x.1, ReprRedOut.equivTuple x.2))
      (encPair ReprRedOut.enc ReprRedOut.enc) (encPair encTO encTO) :=
    ComputableInPolyTime.of_eq fun _ => by
      simp only [encPair_apply, ReprRedOut.enc, encOfEquiv_apply]
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heq : (fun x : ReprRedOut × ReprRedOut => sumOut x.1 x.2) = fun x => ReprRedOut.equivTuple.symm
      (sumOutT (ReprRedOut.equivTuple x.1, ReprRedOut.equivTuple x.2)) := by
    funext x
    rw [← equivTuple_sumOut, Equiv.symm_apply_apply]
  rw [heq]
  exact hout.comp (sumOutT_polyTime.comp hin)

end GroupIso.W11Cogen
