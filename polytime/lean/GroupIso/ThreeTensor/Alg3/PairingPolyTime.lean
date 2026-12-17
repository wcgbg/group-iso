import GroupIso.ThreeTensor.Alg3.PairingDefs

/-!
# Transport modulo pairing insertions: polynomial time of the construction

The list-level construction of `PairingDefs.lean` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`) runs in polynomial time:
`buildL_polyTime`, and `postL_polyTime` for a polynomial-time solver of
`prop:affine-transporter-flag`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Forms -/

theorem flatL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat => flatL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFVec := by
  unfold flatL
  polytime

@[fun_prop]
theorem flatL_polyTime' {p r c : γ → ℕ} {β : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hβ : ComputableInPolyTime β enc encFMat) :
    ComputableInPolyTime (fun x => flatL (p x) (r x) (c x) (β x)) enc encFVec :=
  flatL_polyTime.comp (g := fun x => (p x, r x, c x, β x)) (hp.prod (hr.prod (hc.prod hβ)))

@[fun_prop]
theorem spanBasis_polyTime'' {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => FpLA.spanBasis (p x) (n x) (vs x)) enc (encList encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun x => (p x, n x, vs x)) (hp.prod (hn.prod hvs))

@[fun_prop]
theorem kernel_polyTime''' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => FpLA.kernel (p x) (n x) (m x) (A x)) enc (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

theorem flatAll_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => flatAll x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) (encList encFVec) := by
  unfold flatAll
  polytime

@[fun_prop]
theorem flatAll_polyTime' {p r c : γ → ℕ} {fs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hfs : ComputableInPolyTime fs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => flatAll (p x) (r x) (c x) (fs x)) enc (encList encFVec) :=
  flatAll_polyTime.comp (g := fun x => (p x, r x, c x, fs x)) (hp.prod (hr.prod (hc.prod hfs)))

theorem basL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) × ℕ => basL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat)) encUnary)))
    (encList encFVec) := by
  unfold basL fj fk
  polytime

@[fun_prop]
theorem basL_polyTime' {p i : γ → ℕ} {dims : γ → List ℕ} {forms : γ → List (List FMat)}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hf : ComputableInPolyTime forms enc (encList (encList encFMat)))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => basL (p x) (dims x) (forms x) (i x)) enc (encList encFVec) :=
  basL_polyTime.comp (g := fun x => (p x, dims x, forms x, i x)) (hp.prod (hd.prod (hf.prod hi)))

theorem rowL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => rowL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFVec := by
  unfold rowL
  polytime

@[fun_prop]
theorem rowL_polyTime' {c x' : γ → ℕ} {β : γ → FVec} (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x' enc encUnary) (hβ : ComputableInPolyTime β enc encFVec) :
    ComputableInPolyTime (fun x => rowL (c x) (x' x) (β x)) enc encFVec :=
  rowL_polyTime.comp (g := fun x => (c x, x' x, β x)) (hc.prod (hx.prod hβ))

theorem formColL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × FMat × FVec => formColL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      encFVec))))) encFVec := by
  unfold formColL
  polytime

@[fun_prop]
theorem formColL_polyTime' {p r c y : γ → ℕ} {B : γ → FMat} {β : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hy : ComputableInPolyTime y enc encUnary)
    (hB : ComputableInPolyTime B enc encFMat) (hβ : ComputableInPolyTime β enc encFVec) :
    ComputableInPolyTime (fun x => formColL (p x) (r x) (c x) (y x) (B x) (β x)) enc encFVec :=
  formColL_polyTime.comp (g := fun x => (p x, r x, c x, y x, B x, β x))
    (hp.prod (hr.prod (hc.prod (hy.prod (hB.prod hβ)))))

theorem congrL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FMat × FVec => congrL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat (encPair encFMat
      encFVec))))) encFVec := by
  unfold congrL
  polytime

@[fun_prop]
theorem congrL_polyTime' {p r c : γ → ℕ} {A B : γ → FMat} {β : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) (hβ : ComputableInPolyTime β enc encFVec) :
    ComputableInPolyTime (fun x => congrL (p x) (r x) (c x) (A x) (B x) (β x)) enc encFVec :=
  congrL_polyTime.comp (g := fun x => (p x, r x, c x, A x, B x, β x))
    (hp.prod (hr.prod (hc.prod (hA.prod (hB.prod hβ)))))

theorem colsM_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => colsM x.1 x.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colsM
  polytime

@[fun_prop]
theorem colsM_polyTime' {n : γ → ℕ} {bs : γ → List FVec} (hn : ComputableInPolyTime n enc encUnary)
    (hbs : ComputableInPolyTime bs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => colsM (n x) (bs x)) enc encFMat :=
  colsM_polyTime.comp (g := fun x => (n x, bs x)) (hn.prod hbs)

theorem coordsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × FVec => coordsL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) encFVec))) encFVec := by
  unfold coordsL
  polytime

@[fun_prop]
theorem coordsL_polyTime' {p n : γ → ℕ} {bs : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hbs : ComputableInPolyTime bs enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun x => coordsL (p x) (n x) (bs x) (w x)) enc encFVec :=
  coordsL_polyTime.comp (g := fun x => (p x, n x, bs x, w x)) (hp.prod (hn.prod (hbs.prod hw)))

theorem coordLs_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FVec × List FMat × ℕ => coordLs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encFVec) (encPair (encList encFMat)
      encUnary)))) (encList encFVec) := by
  unfold coordLs fj fk
  polytime

@[fun_prop]
theorem coordLs_polyTime' {p i : γ → ℕ} {dims : γ → List ℕ} {bas : γ → List FVec} {R : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hb : ComputableInPolyTime bas enc (encList encFVec))
    (hR : ComputableInPolyTime R enc (encList encFMat)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => coordLs (p x) (dims x) (bas x) (R x) (i x)) enc (encList encFVec) :=
  coordLs_polyTime.comp (g := fun x => (p x, dims x, bas x, R x, i x))
    (hp.prod (hd.prod (hb.prod (hR.prod hi))))

theorem entD_polyTime : ComputableInPolyTime
    (fun x : ℕ × FMat × List FVec × ℕ × ℕ => entD x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encFMat (encPair (encList encFVec) (encPair encUnary encUnary))))
    encUnary := by
  unfold entD
  polytime

@[fun_prop]
theorem entD_polyTime' {d a b : γ → ℕ} {inv : γ → FMat} {co : γ → List FVec}
    (hd : ComputableInPolyTime d enc encUnary) (hinv : ComputableInPolyTime inv enc encFMat)
    (hco : ComputableInPolyTime co enc (encList encFVec)) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => entD (d x) (inv x) (co x) (a x) (b x)) enc encUnary :=
  entD_polyTime.comp (g := fun x => (d x, inv x, co x, a x, b x))
    (hd.prod (hinv.prod (hco.prod (ha.prod hb))))

theorem ndim_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FVec => ndim x.1 x.2)
    (encPair encUnary (encList encFVec)) encUnary := by
  unfold ndim
  polytime

@[fun_prop]
theorem ndim_polyTime' {a0 : γ → ℕ} {a1 : γ → List FVec}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encFVec)) :
    ComputableInPolyTime (fun x => ndim (a0 x) (a1 x)) enc encUnary :=
  ndim_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem codeDL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FVec × List FMat × ℕ => codeDL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encFVec) (encPair (encList encFMat) encUnary)))) encFMat := by
  unfold codeDL
  polytime

@[fun_prop]
theorem codeDL_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List FVec} {a3 : γ → List FMat} {a4 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList encFVec)) (h3 : ComputableInPolyTime a3 enc (encList encFMat)) (h4 : ComputableInPolyTime a4 enc encUnary) :
    ComputableInPolyTime (fun x => codeDL (a0 x) (a1 x) (a2 x) (a3 x) (a4 x)) enc encFMat :=
  codeDL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x, a4 x)) (h0.prod (h1.prod (h2.prod (h3.prod h4))))

theorem offR_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List ℕ × ℕ => offR x.1 x.2.1 x.2.2)
    (encPair (encList encUnary) (encPair (encList encUnary) encUnary)) encUnary := by
  unfold offR dd
  fun_prop

@[fun_prop]
theorem offR_polyTime' {a0 : γ → List ℕ} {a1 : γ → List ℕ} {a2 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc encUnary) :
    ComputableInPolyTime (fun x => offR (a0 x) (a1 x) (a2 x)) enc encUnary :=
  offR_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem dimS_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List ℕ => dimS x.1 x.2)
    (encPair (encList encUnary) (encList encUnary)) encUnary := by
  unfold dimS dd
  fun_prop

@[fun_prop]
theorem dimS_polyTime' {a0 : γ → List ℕ} {a1 : γ → List ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => dimS (a0 x) (a1 x)) enc encUnary :=
  dimS_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem dimT_polyTime : ComputableInPolyTime
    (fun x : List ℕ => dimT x)
    (encList encUnary) encUnary := by
  unfold dimT
  polytime

@[fun_prop]
theorem dimT_polyTime' {a0 : γ → List ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => dimT (a0 x)) enc encUnary :=
  dimT_polyTime.comp (g := fun x => (a0 x)) (h0)

theorem blkS_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List ℕ × ℕ => blkS x.1 x.2.1 x.2.2)
    (encPair (encList encUnary) (encPair (encList encUnary) encUnary)) encUnary := by
  unfold blkS
  polytime

@[fun_prop]
theorem blkS_polyTime' {a0 : γ → List ℕ} {a1 : γ → List ℕ} {a2 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc encUnary) :
    ComputableInPolyTime (fun x => blkS (a0 x) (a1 x) (a2 x)) enc encUnary :=
  blkS_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem lens_polyTime : ComputableInPolyTime
    (fun x : List (List FVec) => lens x)
    (encList (encList encFVec)) (encList encUnary) := by
  unfold lens
  polytime

@[fun_prop]
theorem lens_polyTime' {a0 : γ → List (List FVec)}
    (h0 : ComputableInPolyTime a0 enc (encList (encList encFVec))) :
    ComputableInPolyTime (fun x => lens (a0 x)) enc (encList encUnary) :=
  lens_polyTime.comp (g := fun x => (a0 x)) (h0)

theorem tA_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => tA x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold tA
  polytime

@[fun_prop]
theorem tA_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => tA (a0 x) (a1 x)) enc encUnary :=
  tA_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem tB_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => tB x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold tB
  polytime

@[fun_prop]
theorem tB_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => tB (a0 x) (a1 x)) enc encUnary :=
  tB_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem tC_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => tC x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold tC
  polytime

@[fun_prop]
theorem tC_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => tC (a0 x) (a1 x)) enc encUnary :=
  tC_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem tIdxL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ × ℕ × ℕ => tIdxL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList encUnary) (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold tIdxL dd
  fun_prop

@[fun_prop]
theorem tIdxL_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) (h2 : ComputableInPolyTime a2 enc encUnary) (h3 : ComputableInPolyTime a3 enc encUnary) :
    ComputableInPolyTime (fun x => tIdxL (a0 x) (a1 x) (a2 x) (a3 x)) enc encUnary :=
  tIdxL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))

theorem phiB_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × ℕ × ℕ => phiB x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encPair encUnary encUnary)))) encUnary := by
  unfold phiB
  polytime

@[fun_prop]
theorem phiB_polyTime' {a0 : γ → ℕ} {a1 : γ → ℕ} {a2 : γ → List FVec} {a3 : γ → ℕ} {a4 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc encUnary) (h2 : ComputableInPolyTime a2 enc (encList encFVec)) (h3 : ComputableInPolyTime a3 enc encUnary) (h4 : ComputableInPolyTime a4 enc encUnary) :
    ComputableInPolyTime (fun x => phiB (a0 x) (a1 x) (a2 x) (a3 x) (a4 x)) enc encUnary :=
  phiB_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x, a4 x)) (h0.prod (h1.prod (h2.prod (h3.prod h4))))

theorem phiEnt_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List FVec) × ℕ × ℕ => phiEnt x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList encUnary) (encPair (encList (encList encFVec)) (encPair encUnary encUnary))) encUnary := by
  unfold phiEnt
  fun_prop

@[fun_prop]
theorem phiEnt_polyTime' {a0 : γ → List ℕ} {a1 : γ → List (List FVec)} {a2 : γ → ℕ} {a3 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList (encList encFVec))) (h2 : ComputableInPolyTime a2 enc encUnary) (h3 : ComputableInPolyTime a3 enc encUnary) :
    ComputableInPolyTime (fun x => phiEnt (a0 x) (a1 x) (a2 x) (a3 x)) enc encUnary :=
  phiEnt_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))

theorem phiCols_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List FVec) × List FVec => phiCols x.1 x.2.1 x.2.2)
    (encPair (encList encUnary) (encPair (encList (encList encFVec)) (encList encFVec))) encUnary := by
  unfold phiCols
  polytime

@[fun_prop]
theorem phiCols_polyTime' {a0 : γ → List ℕ} {a1 : γ → List (List FVec)} {a2 : γ → List FVec}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList (encList encFVec))) (h2 : ComputableInPolyTime a2 enc (encList encFVec)) :
    ComputableInPolyTime (fun x => phiCols (a0 x) (a1 x) (a2 x)) enc encUnary :=
  phiCols_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem phiCol_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List FVec) × List FVec × ℕ × ℕ => phiCol x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair (encList encUnary) (encPair (encList (encList encFVec)) (encPair (encList encFVec) (encPair encUnary encUnary)))) encUnary := by
  unfold phiCol
  polytime

@[fun_prop]
theorem phiCol_polyTime' {a0 : γ → List ℕ} {a1 : γ → List (List FVec)} {a2 : γ → List FVec} {a3 : γ → ℕ} {a4 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList (encList encFVec))) (h2 : ComputableInPolyTime a2 enc (encList encFVec)) (h3 : ComputableInPolyTime a3 enc encUnary) (h4 : ComputableInPolyTime a4 enc encUnary) :
    ComputableInPolyTime (fun x => phiCol (a0 x) (a1 x) (a2 x) (a3 x) (a4 x)) enc encUnary :=
  phiCol_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x, a4 x)) (h0.prod (h1.prod (h2.prod (h3.prod h4))))

theorem phiL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FVec) × List FVec => phiL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFVec)) (encList encFVec)))) encFMat := by
  unfold phiL
  polytime

@[fun_prop]
theorem phiL_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List (List FVec)} {a3 : γ → List FVec}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList (encList encFVec))) (h3 : ComputableInPolyTime a3 enc (encList encFVec)) :
    ComputableInPolyTime (fun x => phiL (a0 x) (a1 x) (a2 x) (a3 x)) enc encFMat :=
  phiL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))

theorem takeAll_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FVec => takeAll x.1 x.2)
    (encPair encUnary (encList encFVec)) (encList encFVec) := by
  unfold takeAll
  polytime

@[fun_prop]
theorem takeAll_polyTime' {a0 : γ → ℕ} {a1 : γ → List FVec}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encFVec)) :
    ComputableInPolyTime (fun x => takeAll (a0 x) (a1 x)) enc (encList encFVec) :=
  takeAll_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem rL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FVec) × List FVec => rL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFVec)) (encList encFVec)))) (encList encFVec) := by
  unfold rL
  polytime

@[fun_prop]
theorem rL_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List (List FVec)} {a3 : γ → List FVec}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList (encList encFVec))) (h3 : ComputableInPolyTime a3 enc (encList encFVec)) :
    ComputableInPolyTime (fun x => rL (a0 x) (a1 x) (a2 x) (a3 x)) enc (encList encFVec) :=
  rL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))

theorem entS_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × ℕ × ℕ => entS x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec (encPair encUnary encUnary)))) encUnary := by
  unfold entS
  polytime

@[fun_prop]
theorem entS_polyTime' {a0 : γ → ℕ} {a1 : γ → ℕ} {a2 : γ → FVec} {a3 : γ → ℕ} {a4 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc encUnary) (h2 : ComputableInPolyTime a2 enc encFVec) (h3 : ComputableInPolyTime a3 enc encUnary) (h4 : ComputableInPolyTime a4 enc encUnary) :
    ComputableInPolyTime (fun x => entS (a0 x) (a1 x) (a2 x) (a3 x) (a4 x)) enc encUnary :=
  entS_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x, a4 x)) (h0.prod (h1.prod (h2.prod (h3.prod h4))))

theorem nsz_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List ℕ × ℕ => nsz x.1 x.2.1 x.2.2)
    (encPair (encList encUnary) (encPair (encList encUnary) encUnary)) encUnary := by
  unfold nsz
  polytime

@[fun_prop]
theorem nsz_polyTime' {a0 : γ → List ℕ} {a1 : γ → List ℕ} {a2 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc encUnary) :
    ComputableInPolyTime (fun x => nsz (a0 x) (a1 x) (a2 x)) enc encUnary :=
  nsz_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem codeSL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ × FVec × ℕ => codeSL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary) (encPair encFVec encUnary)))) encFMat := by
  unfold codeSL
  polytime

@[fun_prop]
theorem codeSL_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List ℕ} {a3 : γ → FVec} {a4 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList encUnary)) (h3 : ComputableInPolyTime a3 enc encFVec) (h4 : ComputableInPolyTime a4 enc encUnary) :
    ComputableInPolyTime (fun x => codeSL (a0 x) (a1 x) (a2 x) (a3 x) (a4 x)) enc encFMat :=
  codeSL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x, a4 x)) (h0.prod (h1.prod (h2.prod (h3.prod h4))))

theorem entA_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List (List FVec) × FVec × ℕ × ℕ × ℕ => entA x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair (encList encUnary) (encPair (encList (encList encFVec)) (encPair encFVec (encPair encUnary (encPair encUnary encUnary))))) encUnary := by
  unfold entA
  fun_prop

@[fun_prop]
theorem entA_polyTime' {a0 : γ → List ℕ} {a1 : γ → List (List FVec)} {a2 : γ → FVec} {a3 : γ → ℕ} {a4 : γ → ℕ} {a5 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList (encList encFVec))) (h2 : ComputableInPolyTime a2 enc encFVec) (h3 : ComputableInPolyTime a3 enc encUnary) (h4 : ComputableInPolyTime a4 enc encUnary) (h5 : ComputableInPolyTime a5 enc encUnary) :
    ComputableInPolyTime (fun x => entA (a0 x) (a1 x) (a2 x) (a3 x) (a4 x) (a5 x)) enc encUnary :=
  entA_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x, a4 x, a5 x)) (h0.prod (h1.prod (h2.prod (h3.prod (h4.prod h5)))))

theorem augL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FVec) × FVec => augL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFVec)) encFVec))) (encList (encList encFVec)) := by
  unfold augL
  polytime

@[fun_prop]
theorem augL_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List (List FVec)} {a3 : γ → FVec}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList (encList encFVec))) (h3 : ComputableInPolyTime a3 enc encFVec) :
    ComputableInPolyTime (fun x => augL (a0 x) (a1 x) (a2 x) (a3 x)) enc (encList (encList encFVec)) :=
  augL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))


theorem basesT_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) => basesT x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList (encList encFMat)))) (encList (encList encFVec)) := by
  unfold basesT
  polytime

@[fun_prop]
theorem basesT_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List (List FMat)}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList (encList encFMat))) :
    ComputableInPolyTime (fun x => basesT (a0 x) (a1 x) (a2 x)) enc (encList (encList encFVec)) :=
  basesT_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem tripD_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FVec) × List FMat => tripD x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFVec)) (encList encFMat)))) TI3CosetInst.encTriple := by
  unfold tripD
  polytime

@[fun_prop]
theorem tripD_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List (List FVec)} {a3 : γ → List FMat}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList (encList encFVec))) (h3 : ComputableInPolyTime a3 enc (encList encFMat)) :
    ComputableInPolyTime (fun x => tripD (a0 x) (a1 x) (a2 x) (a3 x)) enc TI3CosetInst.encTriple :=
  tripD_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))

theorem tripS_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ × FVec => tripS x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary) encFVec))) TI3CosetInst.encTriple := by
  unfold tripS
  polytime

@[fun_prop]
theorem tripS_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List ℕ} {a3 : γ → FVec}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList encUnary)) (h3 : ComputableInPolyTime a3 enc encFVec) :
    ComputableInPolyTime (fun x => tripS (a0 x) (a1 x) (a2 x) (a3 x)) enc TI3CosetInst.encTriple :=
  tripS_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))

theorem gensT_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) × List FVec × List (List FVec) => gensT x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat)) (encPair (encList encFVec) (encList (encList encFVec)))))) (encList TI3CosetInst.encTriple) := by
  unfold gensT
  polytime

@[fun_prop]
theorem gensT_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List (List FMat)} {a3 : γ → List FVec} {a4 : γ → List (List FVec)}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList (encList encFMat))) (h3 : ComputableInPolyTime a3 enc (encList encFVec)) (h4 : ComputableInPolyTime a4 enc (encList (encList encFVec))) :
    ComputableInPolyTime (fun x => gensT (a0 x) (a1 x) (a2 x) (a3 x) (a4 x)) enc (encList TI3CosetInst.encTriple) :=
  gensT_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x, a4 x)) (h0.prod (h1.prod (h2.prod (h3.prod h4))))


/-- The encoding of the flat data. -/
abbrev encPIn : PIn ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat)) (encPair
    (encList encFVec) (encPair encFVec (encPair encFVec (encPair encUnary
      (encList (encList encFMat))))))))

/-- The tuple encoding of `TI3CosetInst`. -/
noncomputable abbrev encTI3Tup : TI3CosetInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair (encList (encList encFVec))
      (encPair (encList (encList encFVec)) (encPair (encList TI3CosetInst.encTriple) encUnary))))))

theorem buildT_polyTime : ComputableInPolyTime buildT encPIn encTI3Tup := by
  unfold buildT
  polytime

/-- The flat data from the tuple form of the base instance and the forms. -/
def pinT (z : QTMTInst.Tuple × List (List FMat)) : PIn :=
  (z.1.1.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.1.2.2.2.2.2.2.1, z.1.2.2.2.2.2.2.2.2.2.1,
    z.1.2.2.2.2.2.2.2.2.2.2.1, z.1.2.2.2.2.2.2.2.2.2.2.2, z.2)

theorem pinT_polyTime : ComputableInPolyTime pinT (encPair MTC.Alg.encQTup (encList (encList encFMat)))
    encPIn := by
  unfold pinT
  polytime

theorem pairPair_polyTime : ComputableInPolyTime
    (fun I : PairingInst => (QTMTInst.equivTuple I.base, I.forms)) PairingInst.enc
    (encPair MTC.Alg.encQTup (encList (encList encFMat))) := of_eq fun _ => rfl

theorem pinOf_polyTime : ComputableInPolyTime pinOf PairingInst.enc encPIn :=
  pinT_polyTime.comp pairPair_polyTime

theorem ti3Symm_polyTime : ComputableInPolyTime TI3CosetInst.equivTuple.symm encTI3Tup
    TI3CosetInst.enc :=
  of_eq fun t => by simp only [TI3CosetInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

/-- **The construction of the augmented instance is polynomial-time.** -/
theorem buildL_polyTime : ComputableInPolyTime buildL PairingInst.enc TI3CosetInst.enc := by
  have h := ti3Symm_polyTime.comp (buildT_polyTime.comp pinOf_polyTime)
  convert h using 1
  funext I
  exact buildL_eq I

/-! ### The lifting instance -/

theorem offQ_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => offQ x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold offQ dd
  fun_prop

@[fun_prop]
theorem offQ_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => offQ (a0 x) (a1 x)) enc encUnary :=
  offQ_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem dimQ_polyTime : ComputableInPolyTime
    (fun x : List ℕ => dimQ x)
    (encList encUnary) encUnary := by
  unfold dimQ
  polytime

@[fun_prop]
theorem dimQ_polyTime' {a0 : γ → List ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => dimQ (a0 x)) enc encUnary :=
  dimQ_polyTime.comp (g := fun x => (a0 x)) (h0)

theorem blkQ_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => blkQ x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold blkQ
  polytime

@[fun_prop]
theorem blkQ_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => blkQ (a0 x) (a1 x)) enc encUnary :=
  blkQ_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem colQ_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => colQ x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold colQ
  polytime

@[fun_prop]
theorem colQ_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => colQ (a0 x) (a1 x)) enc encUnary :=
  colQ_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem rowQ_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => rowQ x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold rowQ
  polytime

@[fun_prop]
theorem rowQ_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => rowQ (a0 x) (a1 x)) enc encUnary :=
  rowQ_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem entL_polyTime : ComputableInPolyTime
    (fun x : List ℕ × List FMat × ℕ × ℕ => entL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList encUnary) (encPair (encList encFMat) (encPair encUnary encUnary))) encUnary := by
  unfold entL
  polytime

@[fun_prop]
theorem entL_polyTime' {a0 : γ → List ℕ} {a1 : γ → List FMat} {a2 : γ → ℕ} {a3 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc (encList encFMat)) (h2 : ComputableInPolyTime a2 enc encUnary) (h3 : ComputableInPolyTime a3 enc encUnary) :
    ComputableInPolyTime (fun x => entL (a0 x) (a1 x) (a2 x) (a3 x)) enc encUnary :=
  entL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x, a3 x)) (h0.prod (h1.prod (h2.prod h3)))

theorem lmatL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FMat => lmatL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encFMat))) encFMat := by
  unfold lmatL
  polytime

@[fun_prop]
theorem lmatL_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List FMat}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList encFMat)) :
    ComputableInPolyTime (fun x => lmatL (a0 x) (a1 x) (a2 x)) enc encFMat :=
  lmatL_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem endQ_polyTime : ComputableInPolyTime
    (fun x : List ℕ × ℕ => endQ x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold endQ dd
  fun_prop

@[fun_prop]
theorem endQ_polyTime' {a0 : γ → List ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => endQ (a0 x) (a1 x)) enc encUnary :=
  endQ_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem unitN_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ => unitN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encFVec := by
  unfold unitN
  polytime

@[fun_prop]
theorem unitN_polyTime' {a0 : γ → ℕ} {a1 : γ → ℕ} {a2 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc encUnary) (h2 : ComputableInPolyTime a2 enc encUnary) :
    ComputableInPolyTime (fun x => unitN (a0 x) (a1 x) (a2 x)) enc encFVec :=
  unitN_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem zeroN_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ => zeroN x.1 x.2)
    (encPair encUnary encUnary) encFVec := by
  unfold zeroN
  polytime

@[fun_prop]
theorem zeroN_polyTime' {a0 : γ → ℕ} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => zeroN (a0 x) (a1 x)) enc encFVec :=
  zeroN_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem ncols_polyTime : ComputableInPolyTime
    (fun x : List ℕ => ncols x)
    (encList encUnary) encUnary := by
  unfold ncols dd
  fun_prop

@[fun_prop]
theorem ncols_polyTime' {a0 : γ → List ℕ}
    (h0 : ComputableInPolyTime a0 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => ncols (a0 x)) enc encUnary :=
  ncols_polyTime.comp (g := fun x => (a0 x)) (h0)


theorem flagL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ => flagL x.1 x.2)
    (encPair encUnary (encList encUnary)) (encList (encList encFVec)) := by
  unfold flagL
  polytime

@[fun_prop]
theorem flagL_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => flagL (a0 x) (a1 x)) enc (encList (encList encFVec)) :=
  flagL_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem tripAt_polyTime : ComputableInPolyTime
    (fun x : MatTriple × ℕ => tripAt x.1 x.2)
    (encPair TI3CosetInst.encTriple encUnary) encFMat := by
  unfold tripAt
  polytime

@[fun_prop]
theorem tripAt_polyTime' {a0 : γ → MatTriple} {a1 : γ → ℕ}
    (h0 : ComputableInPolyTime a0 enc TI3CosetInst.encTriple) (h1 : ComputableInPolyTime a1 enc encUnary) :
    ComputableInPolyTime (fun x => tripAt (a0 x) (a1 x)) enc encFMat :=
  tripAt_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem srcQ_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × MatTriple => srcQ x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) TI3CosetInst.encTriple)) encFVec := by
  unfold srcQ
  polytime

@[fun_prop]
theorem srcQ_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → MatTriple}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc TI3CosetInst.encTriple) :
    ComputableInPolyTime (fun x => srcQ (a0 x) (a1 x) (a2 x)) enc encFVec :=
  srcQ_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem tgtQ_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ => tgtQ x.1 x.2)
    (encPair encUnary (encList encUnary)) encFVec := by
  unfold tgtQ
  polytime

@[fun_prop]
theorem tgtQ_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => tgtQ (a0 x) (a1 x)) enc encFVec :=
  tgtQ_polyTime.comp (g := fun x => (a0 x, a1 x)) (h0.prod h1)

theorem lmats_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) => lmats x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList (encList encFMat)))) (encList encFMat) := by
  unfold lmats
  polytime

@[fun_prop]
theorem lmats_polyTime' {a0 : γ → ℕ} {a1 : γ → List ℕ} {a2 : γ → List (List FMat)}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc (encList encUnary)) (h2 : ComputableInPolyTime a2 enc (encList (encList encFMat))) :
    ComputableInPolyTime (fun x => lmats (a0 x) (a1 x) (a2 x)) enc (encList encFMat) :=
  lmats_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))

theorem zeros_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List (List ℕ) => zeros x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList (encList encUnary)))) (encList encFVec) := by
  unfold zeros
  polytime

@[fun_prop]
theorem zeros_polyTime' {a0 : γ → ℕ} {a1 : γ → ℕ} {a2 : γ → List (List ℕ)}
    (h0 : ComputableInPolyTime a0 enc encUnary) (h1 : ComputableInPolyTime a1 enc encUnary) (h2 : ComputableInPolyTime a2 enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => zeros (a0 x) (a1 x) (a2 x)) enc (encList encFVec) :=
  zeros_polyTime.comp (g := fun x => (a0 x, a1 x, a2 x)) (h0.prod (h1.prod h2))


/-- The encoding of the lifting data. -/
abbrev encLIn : LIn ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
    (encPair (encList (encList encFMat)) encUnary))))

theorem atT_polyTime : ComputableInPolyTime atT (encPair encLIn TI3CosetInst.encTriple)
    MTC.Alg.encATTup := by
  unfold atT
  polytime

/-- The lifting data from the tuple form of the base instance. -/
def linT (t : QTMTInst.Tuple) : LIn :=
  (t.1.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2)

theorem linT_polyTime : ComputableInPolyTime linT MTC.Alg.encQTup encLIn := by
  unfold linT
  polytime

theorem linOf_polyTime : ComputableInPolyTime linOf PairingInst.enc encLIn := by
  have h : ComputableInPolyTime (fun I : PairingInst => QTMTInst.equivTuple I.base) PairingInst.enc
      MTC.Alg.encQTup :=
    (fst _ _).comp pairPair_polyTime
  exact linT_polyTime.comp h

theorem atSymm_polyTime : ComputableInPolyTime MTC.ATInst.equivTuple.symm MTC.Alg.encATTup
    MTC.ATInst.enc :=
  of_eq fun t => by simp only [MTC.ATInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

/-- The lifting instance is computed in polynomial time. -/
theorem atL_polyTime : ComputableInPolyTime (fun z : PairingInst × MatTriple => atL z.1 z.2)
    (encPair PairingInst.enc TI3CosetInst.encTriple) MTC.ATInst.enc := by
  have h := atSymm_polyTime.comp (atT_polyTime.comp (g := fun z : PairingInst × MatTriple =>
    (linOf z.1, z.2)) ((linOf_polyTime.comp (fst _ _)).prod (snd _ _)))
  convert h using 1
  funext z
  exact atL_eq z.1 z.2

section Post

variable {atA : MTC.ATInst → TransOut}

/-- The lifted witness of a triple, or `[]`. -/
def liftW (atA : MTC.ATInst → TransOut) (z : PairingInst × MatTriple) : List ℕ :=
  ((atA (atL z.1 z.2)).map Prod.fst).getD []

theorem fstGetD_polyTime : ComputableInPolyTime (fun o : TransOut => (o.map Prod.fst).getD [])
    QTMTInst.encOut (encList encUnary) := by
  polytime

theorem liftW_polyTime (hat : ComputableInPolyTime atA MTC.ATInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (liftW atA) (encPair PairingInst.enc TI3CosetInst.encTriple)
      (encList encUnary) :=
  fstGetD_polyTime.comp (hat.comp atL_polyTime)

theorem postL_eq (x : PairingInst × TI3CosetInst.Out) :
    postL atA x = x.2.elim none fun wg => (atA (atL x.1 wg.1)).map fun hk =>
      (hk.1, wg.2.map (fun g => liftW atA (x.1, g)) ++ hk.2) := by
  rcases x with ⟨I, _ | wg⟩ <;> rfl

/-- **The recovery is polynomial-time**, for a polynomial-time solver of
`prop:affine-transporter-flag`. -/
theorem postL_polyTime (hat : ComputableInPolyTime atA MTC.ATInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (postL atA) (encPair PairingInst.enc TI3CosetInst.encOut)
      QTMTInst.encOut := by
  let E := encPair PairingInst.enc TI3CosetInst.encOut
  let EW := encPair E (encPair TI3CosetInst.encTriple (encList TI3CosetInst.encTriple))
  have hl := hat.comp atL_polyTime
  -- the value of the body: the lift of the witness
  have hval : ComputableInPolyTime
      (fun q : (PairingInst × TI3CosetInst.Out) × (MatTriple × List MatTriple) =>
        atA (atL q.1.1 q.2.1)) EW QTMTInst.encOut :=
    hl.comp (g := fun q : (PairingInst × TI3CosetInst.Out) × (MatTriple × List MatTriple) =>
      (q.1.1, q.2.1)) (((fst _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _)))
  -- the lifted generators
  have hgens : ComputableInPolyTime
      (fun q : (PairingInst × TI3CosetInst.Out) × (MatTriple × List MatTriple) =>
        q.2.2.map fun g => liftW atA (q.1.1, g)) EW (encList (encList encUnary)) :=
    mapWith (liftW_polyTime hat) ((fst _ _).comp (fst _ _)) ((snd _ _).comp (snd _ _))
  have hbody : ComputableInPolyTime
      (fun r : ((PairingInst × TI3CosetInst.Out) × (MatTriple × List MatTriple)) ×
          (List ℕ × List (List ℕ)) =>
        (r.2.1, (r.1.2.2.map fun g => liftW atA (r.1.1.1, g)) ++ r.2.2))
      (encPair EW (encPair (encList encUnary) (encList (encList encUnary))))
      (encPair (encList encUnary) (encList (encList encUnary))) :=
    ((fst _ _).comp (snd _ _)).prod ((listAppend (encList encUnary)).comp
      ((hgens.comp (fst _ _)).prod ((snd _ _).comp (snd _ _))))
  have hb := optionMapWithInput (f := fun (q : (PairingInst × TI3CosetInst.Out) ×
      (MatTriple × List MatTriple)) (hk : List ℕ × List (List ℕ)) =>
        (hk.1, (q.2.2.map fun g => liftW atA (q.1.1, g)) ++ hk.2)) hval hbody
  have h := optionElimWithInput (body := fun (x : PairingInst × TI3CosetInst.Out)
      (wg : MatTriple × List MatTriple) => (atA (atL x.1 wg.1)).map fun hk =>
        (hk.1, (wg.2.map fun g => liftW atA (x.1, g)) ++ hk.2)) (snd _ _)
    (const (none : TransOut)) hb
  convert h using 1
  funext x
  exact postL_eq x

end Post

end GroupIso.ThreeTensor.Alg3
