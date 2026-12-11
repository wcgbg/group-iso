import GroupIso.MTC.Leaves.W7.SQTau

/-!
# The involution in coordinates and its orbits: polynomial time

Polynomial-time certificates for the routines of `SQTau.lean` (`lem:semisimple-quotient`): `tauT`
(`τ` in coordinates) and `piT` (the orbit partner of a factor).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves GroupIso.FqLA Turing.MultiTapeTM

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The encoding of `(p, sizes, fields, gens, stars)`. -/
abbrev encD : ℕ × List ℕ × List (List ℕ) × List (List FMat) × List (List FMat) ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encUnary))
    (encPair (encList (encList encFMat)) (encList (encList encFMat)))))

theorem redM_polyTime : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FMat => redM ⟨x.1.1, x.1.2⟩ x.2)
    (encPair (encPair encUnary (encList encUnary)) encFMat) encFMat := by
  unfold redM
  fun_prop

@[fun_prop]
theorem redM_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => redM ⟨p x, poly x⟩ (A x)) enc encFMat :=
  redM_polyTime.comp (g := fun x => ((p x, poly x), A x)) ((hp.prod hpoly).prod hA)

theorem coefT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List ℕ) × List (List FMat)) × List FMat =>
      coefT x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encUnary))
      (encList (encList encFMat))))) (encList encFMat)) (encList encUnary) := by
  unfold coefT
  fun_prop

@[fun_prop]
theorem coefT_polyTime' {p : γ → ℕ} {sizes : γ → List ℕ} {fields : γ → List (List ℕ)}
    {gens : γ → List (List FMat)} {Z : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hg : ComputableInPolyTime gens enc (encList (encList encFMat)))
    (hZ : ComputableInPolyTime Z enc (encList encFMat)) :
    ComputableInPolyTime (fun x => coefT (p x) (sizes x) (fields x) (gens x) (Z x)) enc
      (encList encUnary) :=
  coefT_polyTime.comp (g := fun x => ((p x, sizes x, fields x, gens x), Z x))
    ((hp.prod (hs.prod (hf.prod hg))).prod hZ)

theorem starComp_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ) × List (List FMat)) × ℕ => starComp x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair (encList (encList encUnary)) (encList (encList encFMat))))
      encUnary) (encList encFMat) := by
  unfold starComp
  fun_prop

@[fun_prop]
theorem starComp_polyTime' {p k : γ → ℕ} {fields : γ → List (List ℕ)}
    {stars : γ → List (List FMat)}
    (hp : ComputableInPolyTime p enc encUnary)
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hs : ComputableInPolyTime stars enc (encList (encList encFMat)))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => starComp (p x) (fields x) (stars x) (k x)) enc
      (encList encFMat) :=
  starComp_polyTime.comp (g := fun x => ((p x, fields x, stars x), k x))
    ((hp.prod (hf.prod hs)).prod hk)

theorem tauT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List ℕ) × List (List FMat) × List (List FMat)) × List FMat =>
      tauT x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encD (encList encFMat)) (encList encFMat) := by
  unfold tauT
  fun_prop

@[fun_prop]
theorem tauT_polyTime' {p : γ → ℕ} {sizes : γ → List ℕ} {fields : γ → List (List ℕ)}
    {gens stars : γ → List (List FMat)} {Z : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hg : ComputableInPolyTime gens enc (encList (encList encFMat)))
    (hst : ComputableInPolyTime stars enc (encList (encList encFMat)))
    (hZ : ComputableInPolyTime Z enc (encList encFMat)) :
    ComputableInPolyTime (fun x => tauT (p x) (sizes x) (fields x) (gens x) (stars x) (Z x)) enc
      (encList encFMat) :=
  tauT_polyTime.comp (g := fun x => ((p x, sizes x, fields x, gens x, stars x), Z x))
    ((hp.prod (hs.prod (hf.prod (hg.prod hst)))).prod hZ)

theorem eL_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => eL x.1 x.2)
    (encPair (encList encUnary) encUnary) (encList encFMat) := by
  unfold eL
  fun_prop

@[fun_prop]
theorem eL_polyTime' {sizes : γ → List ℕ} {j : γ → ℕ}
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => eL (sizes x) (j x)) enc (encList encFMat) :=
  eL_polyTime.comp (g := fun x => (sizes x, j x)) (hs.prod hj)

theorem nzT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ)) × List FMat × ℕ => nzT x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encList (encList encUnary))) (encPair (encList encFMat) encUnary))
    encBool := by
  unfold nzT nzE
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.beq (redK_polyTime' (by fun_prop) (by fun_prop) (by fun_prop))
      (redK_polyTime' (by fun_prop) (by fun_prop) (by fun_prop)))

@[fun_prop]
theorem nzT_polyTime' {p k : γ → ℕ} {fields : γ → List (List ℕ)} {Z : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hZ : ComputableInPolyTime Z enc (encList encFMat))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => nzT (p x) (fields x) (Z x) (k x)) enc encBool :=
  nzT_polyTime.comp (g := fun x => ((p x, fields x), Z x, k x)) ((hp.prod hf).prod (hZ.prod hk))

theorem piT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List ℕ) × List (List FMat) × List (List FMat)) × ℕ =>
      piT x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encD encUnary) encUnary := by
  unfold piT firstT
  polytime

@[fun_prop]
theorem piT_polyTime' {p j : γ → ℕ} {sizes : γ → List ℕ} {fields : γ → List (List ℕ)}
    {gens stars : γ → List (List FMat)}
    (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime sizes enc (encList encUnary))
    (hf : ComputableInPolyTime fields enc (encList (encList encUnary)))
    (hg : ComputableInPolyTime gens enc (encList (encList encFMat)))
    (hst : ComputableInPolyTime stars enc (encList (encList encFMat)))
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => piT (p x) (sizes x) (fields x) (gens x) (stars x) (j x)) enc
      encUnary :=
  piT_polyTime.comp (g := fun x => ((p x, sizes x, fields x, gens x, stars x), j x))
    ((hp.prod (hs.prod (hf.prod (hg.prod hst)))).prod hj)

end PolyTime

end GroupIso.W7MTC
