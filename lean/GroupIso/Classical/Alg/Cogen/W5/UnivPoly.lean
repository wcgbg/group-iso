import GroupIso.Classical.Alg.Cogen.W5.UnivDefs
import GroupIso.Classical.Alg.Cogen.W4.FieldPolyTime

/-!
# The odd-characteristic cogenerator: the universal model in polynomial time

`univOut_polyTime`: the answer `univOut` of `UnivDefs.lean` is computed in time polynomial in the
encoded length of the instance (namespace `GroupIso.Classical.W5Cogen`; `family:representation-reduction`).
Every helper is certified with a composed `@[fun_prop]` form; the field data are recomputed in
polynomial time (`W4Cogen.fieldDataT_polyTime`), and the module `I` uses `Alg.genMatsL`.
-/

namespace GroupIso.Classical.W5Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.MatrixGroup.W3Coords
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.GroupIsoSec.CohomAlg2

/-- The encoding of factors in tuple form. -/
abbrev encF3 : ℕ × Bool × ℕ ↪ List Bool := encPair encUnary (encPair encBool encUnary)

/-- The encoding of a field data entry. -/
abbrev encFE : List ℕ × ℕ × FMat × FMat ↪ List Bool :=
  encPair (encList encUnary) (encPair encUnary (encPair encFMat encFMat))

section Base

theorem idxL_polyTime : ComputableInPolyTime (fun x : List (ℕ × Bool × ℕ) × ℕ => idxL x.1 x.2)
    (encPair (encList encF3) encUnary) encUnary := by
  unfold idxL
  have h1 : ComputableInPolyTime (fun x : List (ℕ × Bool × ℕ) × ℕ => x.1.map fun f => f.1)
      (encPair (encList encF3) encUnary) (encList encUnary) := by polytime
  have h2 : ComputableInPolyTime (fun x : List (ℕ × Bool × ℕ) × ℕ => x.2)
      (encPair (encList encF3) encUnary) encUnary := by polytime
  exact listGetDWithInput h1 h2 0

theorem dualL_polyTime : ComputableInPolyTime (fun x : List (ℕ × Bool × ℕ) × ℕ => dualL x.1 x.2)
    (encPair (encList encF3) encUnary) encBool := by
  unfold dualL
  have h1 : ComputableInPolyTime (fun x : List (ℕ × Bool × ℕ) × ℕ => x.1.map fun f => f.2.1)
      (encPair (encList encF3) encUnary) (encList encBool) := by polytime
  have h2 : ComputableInPolyTime (fun x : List (ℕ × Bool × ℕ) × ℕ => x.2)
      (encPair (encList encF3) encUnary) encUnary := by polytime
  exact listGetDWithInput h1 h2 false

theorem fdE_polyTime : ComputableInPolyTime (fun x : W4Cogen.FieldData × ℕ => fdE x.1 x.2)
    (encPair W4Cogen.encFD encUnary) encFE := by
  unfold fdE W4Cogen.fdAt
  have h1 : ComputableInPolyTime (fun x : W4Cogen.FieldData × ℕ => x.1)
      (encPair W4Cogen.encFD encUnary) W4Cogen.encFD := by polytime
  have h2 : ComputableInPolyTime (fun x : W4Cogen.FieldData × ℕ => x.2)
      (encPair W4Cogen.encFD encUnary) encUnary := by polytime
  exact listGetDWithInput h1 h2 _

theorem unitVec_polyTime'' {γ : Type} {enc : γ ↪ List Bool} {n l : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => unitVec (n x) (l x)) enc encFVec :=
  unitVec_polyTime.comp (g := fun x => (n x, l x)) (hn.prod hl)

end Base

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem idxL_polyTime' {c : γ → List (ℕ × Bool × ℕ)} {k : γ → ℕ}
    (hc : ComputableInPolyTime c enc (encList encF3)) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => idxL (c x) (k x)) enc encUnary :=
  idxL_polyTime.comp (g := fun x => (c x, k x)) (hc.prod hk)

@[fun_prop]
theorem dualL_polyTime' {c : γ → List (ℕ × Bool × ℕ)} {k : γ → ℕ}
    (hc : ComputableInPolyTime c enc (encList encF3)) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => dualL (c x) (k x)) enc encBool :=
  dualL_polyTime.comp (g := fun x => (c x, k x)) (hc.prod hk)

@[fun_prop]
theorem fdE_polyTime' {fd : γ → W4Cogen.FieldData} {i : γ → ℕ}
    (hfd : ComputableInPolyTime fd enc W4Cogen.encFD) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => fdE (fd x) (i x)) enc encFE :=
  fdE_polyTime.comp (g := fun x => (fd x, i x)) (hfd.prod hi)

@[fun_prop]
theorem unitVec_polyTime''' {n l : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => unitVec (n x) (l x)) enc encFVec :=
  unitVec_polyTime'' hn hl

end Compositional

section Base2

theorem cAL_polyTime : ComputableInPolyTime (fun x : List ℕ × List (ℕ × Bool × ℕ) => cAL x.1 x.2)
    (encPair (encList encUnary) (encList encF3)) encUnary := by
  unfold cAL
  polytime

theorem cBL_polyTime : ComputableInPolyTime (fun x : List ℕ × List (ℕ × Bool × ℕ) => cBL x.1 x.2)
    (encPair (encList encUnary) (encList encF3)) encUnary := by
  unfold cBL
  polytime

theorem src1L_polyTime : ComputableInPolyTime src1L (encList encF3)
    (encOption (encPair encUnary encBool)) := by
  unfold src1L
  polytime

theorem src2L_polyTime : ComputableInPolyTime src2L (encList encF3)
    (encOption (encPair encUnary encBool)) := by
  unfold src2L
  polytime

theorem chainEntry_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × FMat × FMat × ℕ × ℕ =>
      chainEntry x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair encFMat (encPair encUnary encUnary))))))) encUnary := by
  unfold chainEntry
  polytime

end Base2

section Compositional2

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem cAL_polyTime' {dims : γ → List ℕ} {c : γ → List (ℕ × Bool × ℕ)}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => cAL (dims x) (c x)) enc encUnary :=
  cAL_polyTime.comp (g := fun x => (dims x, c x)) (hd.prod hc)

@[fun_prop]
theorem cBL_polyTime' {dims : γ → List ℕ} {c : γ → List (ℕ × Bool × ℕ)}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => cBL (dims x) (c x)) enc encUnary :=
  cBL_polyTime.comp (g := fun x => (dims x, c x)) (hd.prod hc)

@[fun_prop]
theorem src1L_polyTime' {c : γ → List (ℕ × Bool × ℕ)}
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => src1L (c x)) enc (encOption (encPair encUnary encBool)) :=
  src1L_polyTime.comp hc

@[fun_prop]
theorem src2L_polyTime' {c : γ → List (ℕ × Bool × ℕ)}
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => src2L (c x)) enc (encOption (encPair encUnary encBool)) :=
  src2L_polyTime.comp hc

@[fun_prop]
theorem chainEntry_polyTime' {p n f d r k : γ → ℕ} {E Einv : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hEi : ComputableInPolyTime Einv enc encFMat)
    (hr : ComputableInPolyTime r enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => chainEntry (p x) (n x) (f x) (d x) (E x) (Einv x) (r x) (k x))
      enc encUnary :=
  chainEntry_polyTime.comp (g := fun x => (p x, n x, f x, d x, E x, Einv x, r x, k x))
    (hp.prod (hn.prod (hf.prod (hd.prod (hE.prod (hEi.prod (hr.prod hk)))))))

@[fun_prop]
theorem chainRow_polyTime' {p n f d r : γ → ℕ} {E Einv : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hEi : ComputableInPolyTime Einv enc encFMat)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => chainRow (p x) (n x) (f x) (d x) (E x) (Einv x) (r x))
      enc encFVec := by
  unfold chainRow
  polytime

end Compositional2

section Base3

theorem compDimL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (ℕ × Bool × ℕ) => compDimL x.1 x.2)
    (encPair (encList encUnary) (encList encF3)) encUnary := by
  unfold compDimL
  polytime

end Base3

section Compositional3

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem compDimL_polyTime' {dims : γ → List ℕ} {c : γ → List (ℕ × Bool × ℕ)}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => compDimL (dims x) (c x)) enc encUnary :=
  compDimL_polyTime.comp (g := fun x => (dims x, c x)) (hd.prod hc)

end Compositional3

section Base4

theorem colOffL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List (ℕ × Bool × ℕ)) × ℕ => colOffL x.1 x.2.1 x.2.2)
    (encPair (encList encUnary) (encPair encShapeT encUnary)) encUnary := by
  unfold colOffL
  polytime

theorem placeL_polyTime : ComputableInPolyTime (fun x : ℕ × FVec => placeL x.1 x.2)
    (encPair encUnary encFVec) encFVec := by
  unfold placeL
  polytime

theorem shapeSumL_tuple (p : ℕ) (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) :
    shapeSumL p dims c = SumPres.equivTuple.symm ((p, [0, 1]), cAL dims c, cBL dims c, src1L c,
      idMatL (cAL dims c), src2L c, idMatL (cBL dims c), 0, []) := rfl

theorem chainSumL_tuple (p : ℕ) (fd : W4Cogen.FieldData) (i : ℕ) :
    chainSumL p fd i = SumPres.equivTuple.symm ((p, (fdE fd i).1), (fdE fd i).2.1,
      (fdE fd i).2.1, some (i, false), (fdE fd i).2.2.1, some (i, true), (fdE fd i).2.2.2, 0,
      []) := rfl

theorem sumPres_symm_polyTime : ComputableInPolyTime SumPres.equivTuple.symm SumPres.encTup
    SumPres.enc :=
  ComputableInPolyTime.of_eq fun _ => by rw [SumPres.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

end Base4

section Compositional4

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem colOffL_polyTime' {dims : γ → List ℕ} {Z : γ → List (List (ℕ × Bool × ℕ))} {j : γ → ℕ}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hZ : ComputableInPolyTime Z enc encShapeT) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => colOffL (dims x) (Z x) (j x)) enc encUnary :=
  colOffL_polyTime.comp (g := fun x => (dims x, Z x, j x)) (hd.prod (hZ.prod hj))

@[fun_prop]
theorem placeL_polyTime' {off : γ → ℕ} {w : γ → FVec}
    (ho : ComputableInPolyTime off enc encUnary) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun x => placeL (off x) (w x)) enc encFVec :=
  placeL_polyTime.comp (g := fun x => (off x, w x)) (ho.prod hw)

@[fun_prop]
theorem sumPres_symm_polyTime' {t : γ → SumPres.Tuple}
    (ht : ComputableInPolyTime t enc SumPres.encTup) :
    ComputableInPolyTime (fun x => SumPres.equivTuple.symm (t x)) enc SumPres.enc :=
  sumPres_symm_polyTime.comp ht

end Compositional4

section Base5

theorem shapeSumL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (ℕ × Bool × ℕ) => shapeSumL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encF3))) SumPres.enc := by
  simp only [shapeSumL_tuple]
  polytime

theorem chainSumL_polyTime : ComputableInPolyTime
    (fun x : ℕ × W4Cogen.FieldData × ℕ => chainSumL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair W4Cogen.encFD encUnary)) SumPres.enc := by
  simp only [chainSumL_tuple]
  polytime

theorem shapeTL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (ℕ × Bool × ℕ) => shapeTL x.1 x.2)
    (encPair (encList encUnary) (encList encF3)) encFMat := by
  unfold shapeTL
  polytime

theorem chainTL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × W4Cogen.FieldData × ℕ => chainTL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair W4Cogen.encFD encUnary))) encFMat := by
  unfold chainTL
  polytime

theorem thetaL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) × ℕ × ℕ => thetaL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
      (encPair encUnary encUnary)))) encFMat := by
  unfold thetaL W4Cogen.fθ W4Cogen.fCb W4Cogen.facMats
  polytime

theorem vecPowL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × ℕ => vecPowL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encUnary))) encFVec := by
  unfold vecPowL
  polytime

theorem vecPowCL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × ℕ => vecPowCL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encUnary))) encFVec := by
  unfold vecPowCL
  polytime

theorem vecScalL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => vecScalL x.1 x.2)
    (encPair encUnary encUnary) encFVec := by
  unfold vecScalL
  polytime

theorem addVL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × FVec => addVL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) encFVec := by
  unfold addVL
  polytime

theorem mulVecRL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => mulVecRL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFVec)))) encFVec := by
  unfold mulVecRL
  polytime

theorem modelMk_polyTime : ComputableInPolyTime
    (fun t : List SumPres × List FVec => (⟨t.1, t.2⟩ : ModelPres))
    (encPair (encList SumPres.enc) (encList encFVec)) ModelPres.enc :=
  ComputableInPolyTime.of_eq fun _ => by rw [ModelPres.enc, encOfEquiv_apply]; rfl

end Base5

section Compositional5

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem shapeSumL_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {c : γ → List (ℕ × Bool × ℕ)}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => shapeSumL (p x) (dims x) (c x)) enc SumPres.enc :=
  shapeSumL_polyTime.comp (g := fun x => (p x, dims x, c x)) (hp.prod (hd.prod hc))

@[fun_prop]
theorem chainSumL_polyTime' {p : γ → ℕ} {fd : γ → W4Cogen.FieldData} {i : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hfd : ComputableInPolyTime fd enc W4Cogen.encFD)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => chainSumL (p x) (fd x) (i x)) enc SumPres.enc :=
  chainSumL_polyTime.comp (g := fun x => (p x, fd x, i x)) (hp.prod (hfd.prod hi))

@[fun_prop]
theorem shapeTL_polyTime' {dims : γ → List ℕ} {c : γ → List (ℕ × Bool × ℕ)}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hc : ComputableInPolyTime c enc (encList encF3)) :
    ComputableInPolyTime (fun x => shapeTL (dims x) (c x)) enc encFMat :=
  shapeTL_polyTime.comp (g := fun x => (dims x, c x)) (hd.prod hc)

@[fun_prop]
theorem chainTL_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {fd : γ → W4Cogen.FieldData}
    {i : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hfd : ComputableInPolyTime fd enc W4Cogen.encFD) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => chainTL (p x) (dims x) (fd x) (i x)) enc encFMat :=
  chainTL_polyTime.comp (g := fun x => (p x, dims x, fd x, i x)) (hp.prod (hd.prod (hfd.prod hi)))

@[fun_prop]
theorem thetaL_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {gens : γ → List (List FMat)}
    {b i : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hg : ComputableInPolyTime gens enc (encList (encList encFMat)))
    (hb : ComputableInPolyTime b enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => thetaL (p x) (dims x) (gens x) (b x) (i x)) enc encFMat :=
  thetaL_polyTime.comp (g := fun x => (p x, dims x, gens x, b x, i x))
    (hp.prod (hd.prod (hg.prod (hb.prod hi))))

@[fun_prop]
theorem vecPowL_polyTime' {p d s : γ → ℕ} {Θ : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hΘ : ComputableInPolyTime Θ enc encFMat) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => vecPowL (p x) (d x) (Θ x) (s x)) enc encFVec :=
  vecPowL_polyTime.comp (g := fun x => (p x, d x, Θ x, s x)) (hp.prod (hd.prod (hΘ.prod hs)))

@[fun_prop]
theorem vecPowCL_polyTime' {p d s : γ → ℕ} {Θ : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hΘ : ComputableInPolyTime Θ enc encFMat) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => vecPowCL (p x) (d x) (Θ x) (s x)) enc encFVec :=
  vecPowCL_polyTime.comp (g := fun x => (p x, d x, Θ x, s x)) (hp.prod (hd.prod (hΘ.prod hs)))

@[fun_prop]
theorem vecScalL_polyTime' {d c : γ → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => vecScalL (d x) (c x)) enc encFVec :=
  vecScalL_polyTime.comp (g := fun x => (d x, c x)) (hd.prod hc)

@[fun_prop]
theorem addVL_polyTime' {p N : γ → ℕ} {u v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hN : ComputableInPolyTime N enc encUnary)
    (hu : ComputableInPolyTime u enc encFVec) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => addVL (p x) (N x) (u x) (v x)) enc encFVec :=
  addVL_polyTime.comp (g := fun x => (p x, N x, u x, v x)) (hp.prod (hN.prod (hu.prod hv)))

@[fun_prop]
theorem mulVecRL_polyTime' {p m n : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => mulVecRL (p x) (m x) (n x) (A x) (v x)) enc encFVec :=
  mulVecRL_polyTime.comp (g := fun x => (p x, m x, n x, A x, v x))
    (hp.prod (hm.prod (hn.prod (hA.prod hv))))

@[fun_prop]
theorem modelMk_polyTime' {S : γ → List SumPres} {R : γ → List FVec}
    (hS : ComputableInPolyTime S enc (encList SumPres.enc))
    (hR : ComputableInPolyTime R enc (encList encFVec)) :
    ComputableInPolyTime (fun x => (⟨S x, R x⟩ : ModelPres)) enc ModelPres.enc :=
  modelMk_polyTime.comp (g := fun x => (S x, R x)) (hS.prod hR)

end Compositional5

/-! ### The answer -/

/-- The input of the construction as a tuple `(p, dims, gens, shape, budget, fieldData)`. -/
abbrev UIn : Type := ℕ × List ℕ × List (List FMat) × List (List (ℕ × Bool × ℕ)) × ℕ ×
  W4Cogen.FieldData

/-- The encoding of `UIn`. -/
noncomputable abbrev encUIn : UIn ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
    (encPair encShapeT (encPair encUnary W4Cogen.encFD))))

theorem extShape_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List (ℕ × Bool × ℕ)) => extShape x.1 x.2)
    (encPair encUnary encShapeT) encShapeT := by
  unfold extShape chainT
  polytime

@[fun_prop]
theorem extShape_polyTime' {γ : Type} {enc : γ ↪ List Bool} {t : γ → ℕ}
    {sh : γ → List (List (ℕ × Bool × ℕ))} (ht : ComputableInPolyTime t enc encUnary)
    (hsh : ComputableInPolyTime sh enc encShapeT) :
    ComputableInPolyTime (fun x => extShape (t x) (sh x)) enc encShapeT :=
  extShape_polyTime.comp (g := fun x => (t x, sh x)) (ht.prod hsh)

theorem sumsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List (ℕ × Bool × ℕ)) × W4Cogen.FieldData =>
      sumsL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encShapeT W4Cogen.encFD)))
    (encList SumPres.enc) := by
  unfold sumsL
  polytime

theorem tblksL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List (ℕ × Bool × ℕ)) × W4Cogen.FieldData =>
      tblksL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair encShapeT W4Cogen.encFD)))
    (encList encFMat) := by
  unfold tblksL
  polytime

theorem pairsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) × List (List (ℕ × Bool × ℕ)) × ℕ =>
      pairsL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
      (encPair encShapeT encUnary)))) (encList (encList (encPair encFMat encFMat))) := by
  unfold pairsL
  polytime

theorem dimIL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List (ℕ × Bool × ℕ)) => dimIL x.1 x.2)
    (encPair (encList encUnary) encShapeT) encUnary := by
  unfold dimIL
  polytime

section Compositional6

variable {γ : Type} {enc : γ ↪ List Bool} {p b : γ → ℕ} {dims : γ → List ℕ}
  {gens : γ → List (List FMat)} {sh : γ → List (List (ℕ × Bool × ℕ))} {fd : γ → W4Cogen.FieldData}

@[fun_prop]
theorem sumsL_polyTime' (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hsh : ComputableInPolyTime sh enc encShapeT) (hfd : ComputableInPolyTime fd enc W4Cogen.encFD) :
    ComputableInPolyTime (fun x => sumsL (p x) (dims x) (sh x) (fd x)) enc (encList SumPres.enc) :=
  sumsL_polyTime.comp (g := fun x => (p x, dims x, sh x, fd x)) (hp.prod (hd.prod (hsh.prod hfd)))

@[fun_prop]
theorem tblksL_polyTime' (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hsh : ComputableInPolyTime sh enc encShapeT) (hfd : ComputableInPolyTime fd enc W4Cogen.encFD) :
    ComputableInPolyTime (fun x => tblksL (p x) (dims x) (sh x) (fd x)) enc (encList encFMat) :=
  tblksL_polyTime.comp (g := fun x => (p x, dims x, sh x, fd x)) (hp.prod (hd.prod (hsh.prod hfd)))

@[fun_prop]
theorem pairsL_polyTime' (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hg : ComputableInPolyTime gens enc (encList (encList encFMat)))
    (hsh : ComputableInPolyTime sh enc encShapeT) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => pairsL (p x) (dims x) (gens x) (sh x) (b x)) enc
      (encList (encList (encPair encFMat encFMat))) :=
  pairsL_polyTime.comp (g := fun x => (p x, dims x, gens x, sh x, b x))
    (hp.prod (hd.prod (hg.prod (hsh.prod hb))))

@[fun_prop]
theorem dimIL_polyTime' (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hsh : ComputableInPolyTime sh enc encShapeT) :
    ComputableInPolyTime (fun x => dimIL (dims x) (sh x)) enc encUnary :=
  dimIL_polyTime.comp (g := fun x => (dims x, sh x)) (hd.prod hsh)

end Compositional6

theorem numVecsL_polyTime : ComputableInPolyTime
    (fun x : UIn => numVecsL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) encUIn (encList encFVec) := by
  unfold numVecsL
  polytime

theorem powVecsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × ℕ × Bool => powVecsL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat (encPair encUnary encBool))))
    (encList encFVec) := by
  unfold powVecsL
  polytime

@[fun_prop]
theorem powVecsL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p d off : γ → ℕ} {Θ : γ → FMat}
    {c : γ → Bool} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hΘ : ComputableInPolyTime Θ enc encFMat)
    (ho : ComputableInPolyTime off enc encUnary) (hc : ComputableInPolyTime c enc encBool) :
    ComputableInPolyTime (fun x => powVecsL (p x) (d x) (Θ x) (off x) (c x)) enc
      (encList encFVec) :=
  powVecsL_polyTime.comp (g := fun x => (p x, d x, Θ x, off x, c x))
    (hp.prod (hd.prod (hΘ.prod (ho.prod hc))))

theorem den1L_polyTime : ComputableInPolyTime
    (fun x : UIn × ℕ => den1L x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.2)
    (encPair encUIn encUnary) (encList encFVec) := by
  unfold den1L
  polytime

theorem den2L_polyTime : ComputableInPolyTime
    (fun x : UIn × ℕ => den2L x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.2)
    (encPair encUIn encUnary) (encList encFVec) := by
  unfold den2L
  polytime

theorem den3L_polyTime : ComputableInPolyTime
    (fun x : UIn × ℕ => den3L x.1.1 x.1.2.1 x.1.2.2.2.1 x.2)
    (encPair encUIn encUnary) encFVec := by
  unfold den3L
  polytime

theorem placeRowsL_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => placeRowsL x.1 x.2)
    (encPair encUnary encFMat) encFMat := by
  unfold placeRowsL
  polytime

section Compositional7

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem den1L_polyTime' {u : γ → UIn} {m : γ → ℕ} (hu : ComputableInPolyTime u enc encUIn)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => den1L (u x).1 (u x).2.1 (u x).2.2.1 (u x).2.2.2.1
      (u x).2.2.2.2.1 (m x)) enc (encList encFVec) :=
  den1L_polyTime.comp (g := fun x => (u x, m x)) (hu.prod hm)

@[fun_prop]
theorem den2L_polyTime' {u : γ → UIn} {m : γ → ℕ} (hu : ComputableInPolyTime u enc encUIn)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => den2L (u x).1 (u x).2.1 (u x).2.2.1 (u x).2.2.2.1
      (u x).2.2.2.2.1 (m x)) enc (encList encFVec) :=
  den2L_polyTime.comp (g := fun x => (u x, m x)) (hu.prod hm)

@[fun_prop]
theorem den3L_polyTime' {u : γ → UIn} {m : γ → ℕ} (hu : ComputableInPolyTime u enc encUIn)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => den3L (u x).1 (u x).2.1 (u x).2.2.2.1 (m x)) enc encFVec :=
  den3L_polyTime.comp (g := fun x => (u x, m x)) (hu.prod hm)

@[fun_prop]
theorem placeRowsL_polyTime' {off : γ → ℕ} {T : γ → FMat}
    (ho : ComputableInPolyTime off enc encUnary) (hT : ComputableInPolyTime T enc encFMat) :
    ComputableInPolyTime (fun x => placeRowsL (off x) (T x)) enc encFMat :=
  placeRowsL_polyTime.comp (g := fun x => (off x, T x)) (ho.prod hT)

end Compositional7

theorem denVecsL_polyTime : ComputableInPolyTime
    (fun x : UIn => denVecsL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) encUIn (encList encFVec) := by
  unfold denVecsL
  have h1 : ComputableInPolyTime (fun x : UIn => (List.range x.2.1.length).flatMap
      (den1L x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)) encUIn (encList encFVec) := by
    have := den1L_polyTime' (enc := encPair encUIn encUnary) (u := fun y : UIn × ℕ => y.1) (m := fun y => y.2) (by polytime)
      (by polytime)
    polytime
  have h2 : ComputableInPolyTime (fun x : UIn => (List.range x.2.1.length).flatMap
      (den2L x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)) encUIn (encList encFVec) := by
    have := den2L_polyTime' (enc := encPair encUIn encUnary) (u := fun y : UIn × ℕ => y.1) (m := fun y => y.2) (by polytime)
      (by polytime)
    polytime
  have h3 : ComputableInPolyTime (fun x : UIn => (List.range (x.2.1.length - 1)).map
      (den3L x.1 x.2.1 x.2.2.2.1)) encUIn (encList encFVec) := by
    have := den3L_polyTime' (enc := encPair encUIn encUnary) (u := fun y : UIn × ℕ => y.1) (m := fun y => y.2) (by polytime)
      (by polytime)
    polytime
  exact (listAppend encFVec).comp (g := fun x => (_ ++ _, _))
    ((listAppend encFVec).comp (g := fun x => (_, _)) (h1.prod h2) |>.prod h3)

theorem toModelL_polyTime : ComputableInPolyTime
    (fun x : UIn => toModelL x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.2) encUIn encFMat := by
  unfold toModelL
  polytime

theorem modelL_polyTime : ComputableInPolyTime
    (fun x : UIn => modelL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encUIn
    ModelPres.enc := by
  have h1 := denVecsL_polyTime
  have h2 := toModelL_polyTime
  have h3 : ComputableInPolyTime (fun x : UIn => sumsL x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.2) encUIn
      (encList SumPres.enc) := by polytime
  have h4 : ComputableInPolyTime (fun x : UIn => dimIL x.2.1 x.2.2.2.1) encUIn encUnary := by
    polytime
  have h5 : ComputableInPolyTime
      (fun x : UIn => Alg.sumNat ((sumsL x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.2).map SumPres.size)) encUIn
      encUnary := by polytime
  have h6 : ComputableInPolyTime (fun y : UIn × FVec => mulVecRL y.1.1
      (Alg.sumNat ((sumsL y.1.1 y.1.2.1 y.1.2.2.2.1 y.1.2.2.2.2.2).map SumPres.size))
      (dimIL y.1.2.1 y.1.2.2.2.1) (toModelL y.1.1 y.1.2.1 y.1.2.2.2.1 y.1.2.2.2.2.2) y.2)
      (encPair encUIn encFVec) encFVec :=
    mulVecRL_polyTime' (by polytime) (h5.comp (by polytime)) (h4.comp (by polytime))
      (h2.comp (by polytime)) (by polytime)
  have h7 : ComputableInPolyTime (fun x : UIn => (denVecsL x.1 x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1).map (mulVecRL x.1
      (Alg.sumNat ((sumsL x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.2).map SumPres.size))
      (dimIL x.2.1 x.2.2.2.1) (toModelL x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.2))) encUIn
      (encList encFVec) := mapWith h6 ComputableInPolyTime.id' h1
  exact modelMk_polyTime' h3 h7

/-- The answer on tuples. -/
def univOutT (t : ReprRedInst.Tuple) : ReprRedOut.Tuple :=
  let u : UIn := (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2, W4Cogen.fieldDataT t)
  (((dimIL u.2.1 u.2.2.2.1, Alg.genMatsL u.1 (dimIL u.2.1 u.2.2.2.1) u.2.1 u.2.2.1
      (extShape u.2.1.length u.2.2.2.1), numVecsL u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1,
      denVecsL u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1),
    (dimIL u.2.1 u.2.2.2.1, Alg.genMatsL u.1 (dimIL u.2.1 u.2.2.2.1) u.2.1 u.2.2.1
      (extShape u.2.1.length u.2.2.2.1), numVecsL u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1,
      denVecsL u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1)), [], idMatL (dimIL u.2.1 u.2.2.2.1), [],
    modelL u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2,
    toModelL u.1 u.2.1 u.2.2.2.1 u.2.2.2.2.2)

theorem univOutT_polyTime : ComputableInPolyTime univOutT Alg.encTI Alg.encTO := by
  have hu : ComputableInPolyTime (fun t : ReprRedInst.Tuple =>
      ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2, W4Cogen.fieldDataT t) : UIn))
      Alg.encTI encUIn := by
    have := W4Cogen.fieldDataT_polyTime
    polytime
  have h1 := numVecsL_polyTime.comp hu
  have h2 := denVecsL_polyTime.comp hu
  have h3 := modelL_polyTime.comp hu
  have h4 := toModelL_polyTime.comp hu
  have h5 : ComputableInPolyTime (fun u : UIn => dimIL u.2.1 u.2.2.2.1) encUIn encUnary := by
    polytime
  have h6 : ComputableInPolyTime (fun u : UIn => Alg.genMatsL u.1 (dimIL u.2.1 u.2.2.2.1) u.2.1
      u.2.2.1 (extShape u.2.1.length u.2.2.2.1)) encUIn (encList encFMat) := by
    polytime
  have h7 := h5.comp hu
  have h8 := h6.comp hu
  have hQ := h7.prod (h8.prod (h1.prod h2))
  unfold univOutT
  exact (hQ.prod hQ).prod ((ComputableInPolyTime.const _).prod
    ((idMatL_polyTime' h7).prod ((ComputableInPolyTime.const _).prod (h3.prod h4))))

theorem equivTuple_univOut (I : ReprRedInst) :
    ReprRedOut.equivTuple (univOut I) = univOutT (ReprRedInst.equivTuple I) := by
  obtain ⟨p, dims, gens, shape, P, N, budget⟩ := I
  rfl

/-- **The universal model is computed in polynomial time.** -/
theorem univOut_polyTime : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
    univOut x.1) (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc := by
  have hin : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      ReprRedInst.equivTuple x.1) (encPair ReprRedInst.enc W4Cogen.encFD) Alg.encTI :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.fst _ _)
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm Alg.encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heq : (fun x : ReprRedInst × W4Cogen.FieldData => univOut x.1) =
      fun x => ReprRedOut.equivTuple.symm (univOutT (ReprRedInst.equivTuple x.1)) := by
    funext x
    rw [← equivTuple_univOut, Equiv.symm_apply_apply]
  rw [heq]
  exact hout.comp (univOutT_polyTime.comp hin)

end GroupIso.Classical.W5Cogen
