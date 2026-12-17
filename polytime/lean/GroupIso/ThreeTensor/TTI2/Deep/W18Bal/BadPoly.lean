import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadCos
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.T23Poly

/-!
# The bad-tuple family: polynomial time

Not a section of the paper: the candidate cosets of the bad-tuple family (`W18Bal.cosB alg2`) are
computed in polynomial time when the algorithm `alg2` of `transport:degree-two-evaluation` is
(`cosB_polyTime`): at most `budget³` listed triples of marks, and for each one degree-2 instance
(`W18Bal.instB`), a list-level edit of the call whose relations are the listed elements of `𝕂`
(at most `budget`) times `N₀`.
-/

namespace GroupIso.W18Bal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal
open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime compress compress_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W9Deep (othJ othL lcC1 qp_polyTime qdk_polyTime qx_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime evalOfTuple_polyTime)
open GroupIso.W5Deep (sgT sgT_polyTime)
open GroupIso.W11DeepT (TCore encTCore vec2 zeroV cat0 vec2_polyTime zeroV_polyTime cList
  cList_polyTime)

/-! ### Explicit forms -/

/-- The shape of the observation module in tuple form. -/
def shBT (i : ℕ) : List (List (ℕ × Bool × ℕ)) :=
  (shB3 i).map (List.map fun f => (f.idx, f.dual, f.twist))

/-- The instance `instB` in tuple form. -/
def instBT (i : ℕ) (t : QTMTInst.Tuple) (P : List FVec) (n : ℕ) (x y : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, shBT i, P, unitRows n, cList t.2.2.1 n, x, y,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem instB_eq (C : ℕ) (I : QTMTInst) (i : ℕ) (S S' : FVec × FVec × FVec) :
    instB C I i S S' = QTMTInst.equivTuple.symm (instBT i (QTMTInst.equivTuple I) (pB3 C I i)
      (dB I i) (xB3 C I i I.x S) (xB3 C I i I.y S')) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  rfl

/-- The relations, explicitly. -/
theorem pB3_eq (C : ℕ) (I : QTMTInst) (i : ℕ) :
    pB3 C I i = (kAll C I i).flatMap fun c =>
      [vec2 I.field.p (I.d i) (zeroV (I.d i)) (pzL C I i c) ++
          (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
            (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++ [])),
        vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
          (vec2 I.field.p (I.d i) (zeroV (I.d i)) (pzL C I i c) ++
            (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++ [])),
        vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
          (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
            (vec2 I.field.p (I.d i) (zeroV (I.d i)) (pzL C I i c) ++ []))] := by
  unfold pB3
  congr 1

/-! ### Certificates -/

theorem flatM_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ × FMat => flatM q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFVec := by
  have hm := GroupIso.Deg2.Alg2.FpA.md_polyTime
  have he := GroupIso.Deg2.Alg2.FpA.elt_polyTime
  have e : (fun q : ℕ × ℕ × ℕ × FMat => flatM q.1 q.2.1 q.2.2.1 q.2.2.2) = fun q =>
      (List.range q.2.1).flatMap fun b => (List.range q.2.2.1).map fun c =>
        [GroupIso.Deg2.Alg2.FpA.md q.1 (GroupIso.Deg2.Alg2.FpA.elt q.2.2.2 b c)] := rfl
  rw [e]
  polytime

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem resI_polyTime' {γ : Type} {enc : γ ↪ List Bool} (i : ℕ) {I : γ → QTMTInst}
    {t ξ : γ → FVec} {c : γ → FMat} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec) (hξ : ComputableInPolyTime ξ enc encFVec)
    (hc : ComputableInPolyTime c enc encFMat) :
    ComputableInPolyTime (fun x => resI C (I x) i (ξ x) (t x) (c x)) enc encFMat :=
  (resL_polyTime i).comp (g := fun x => ((((I x).field.p, (I x).d 1, (I x).d 2, (I x).d i,
      (I x).d (othJ i), (I x).d (othL i)), ξ x, t x, c x, n0L C (I x) i) : RIn))
    (((parI_polyTime i).comp hI).prod (hξ.prod (ht.prod (hc.prod ((n0L_polyTime hC i).comp hI)))))

omit hC in
theorem flatM_polyTime' {γ : Type} {enc : γ ↪ List Bool} (i : ℕ) {I : γ → QTMTInst}
    {M : γ → FMat} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (hM : ComputableInPolyTime M enc encFMat) :
    ComputableInPolyTime (fun x => flatM (I x).field.p ((I x).d (othJ i)) ((I x).d (othL i)) (M x))
      enc encFVec :=
  flatM_polyTime.comp (g := fun x => ((I x).field.p, (I x).d (othJ i), (I x).d (othL i), M x))
    ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod (((qdk_polyTime _).comp hI).prod
      hM)))

theorem obsL_polyTime' {γ : Type} {enc : γ ↪ List Bool} (i : ℕ) {I : γ → QTMTInst}
    {t ξ : γ → FVec} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec) (hξ : ComputableInPolyTime ξ enc encFVec) :
    ComputableInPolyTime (fun x => obsL C (I x) i (t x) (ξ x)) enc encFVec :=
  flatM_polyTime' i hI (resI_polyTime' hC i hI ht hξ (const _))

omit hC in
theorem vec2_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p n : γ → ℕ} {w D : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encFVec) (hD : ComputableInPolyTime D enc encFVec) :
    ComputableInPolyTime (fun x => vec2 (p x) (n x) (w x) (D x)) enc encFVec :=
  vec2_polyTime.comp (g := fun x => (p x, n x, w x, D x)) (hp.prod (hn.prod (hw.prod hD)))

theorem xB3_polyTime' {γ : Type} {enc : γ ↪ List Bool} (i : ℕ) {I : γ → QTMTInst}
    {t : γ → FVec} {S : γ → FVec × FVec × FVec} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec)
    (hS : ComputableInPolyTime S enc (encPair encFVec (encPair encFVec encFVec))) :
    ComputableInPolyTime (fun x => xB3 C (I x) i (t x) (S x)) enc encFVec := by
  have h1 : ComputableInPolyTime (fun x => (S x).1) enc encFVec := (fst _ _).comp hS
  have h2 : ComputableInPolyTime (fun x => (S x).2.1) enc encFVec :=
    (fst _ _).comp ((snd _ _).comp hS)
  have h3 : ComputableInPolyTime (fun x => (S x).2.2) enc encFVec :=
    (snd _ _).comp ((snd _ _).comp hS)
  have hp := qp_polyTime.comp hI
  have hn := (qdk_polyTime i).comp hI
  have v1 := vec2_polyTime' hp hn h1 (obsL_polyTime' hC i hI ht h1)
  have v2 := vec2_polyTime' hp hn h2 (obsL_polyTime' hC i hI ht h2)
  have v3 := vec2_polyTime' hp hn h3 (obsL_polyTime' hC i hI ht h3)
  have e : (fun x => xB3 C (I x) i (t x) (S x)) = fun x =>
      vec2 (I x).field.p ((I x).d i) (S x).1 (obsL C (I x) i (t x) (S x).1) ++
        (vec2 (I x).field.p ((I x).d i) (S x).2.1 (obsL C (I x) i (t x) (S x).2.1) ++
          (vec2 (I x).field.p ((I x).d i) (S x).2.2 (obsL C (I x) i (t x) (S x).2.2) ++ [])) :=
    funext fun x => rfl
  rw [e]
  clear e hp hn h1 h2 h3 hI ht hS
  polytime

theorem pB3_polyTime (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => pB3 C I i) QTMTInst.enc (encList encFVec) := by
  have e : (fun I : QTMTInst => pB3 C I i) = fun I => (kAll C I i).flatMap fun c =>
      [vec2 I.field.p (I.d i) (zeroV (I.d i)) (pzL C I i c) ++
          (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
            (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++ [])),
        vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
          (vec2 I.field.p (I.d i) (zeroV (I.d i)) (pzL C I i c) ++
            (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++ [])),
        vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
          (vec2 I.field.p (I.d i) (zeroV (I.d i)) (zeroV (I.d (othJ i) * I.d (othL i))) ++
            (vec2 I.field.p (I.d i) (zeroV (I.d i)) (pzL C I i c) ++ []))] :=
    funext fun I => pB3_eq C I i
  rw [e]
  have hI : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1) (encPair QTMTInst.enc encFMat)
      QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hn := (qdk_polyTime i).comp hI
  have hz := zeroV_polyTime.comp hn
  have hdd : ComputableInPolyTime (fun q : QTMTInst × FMat =>
      q.1.d (othJ i) * q.1.d (othL i)) (encPair QTMTInst.enc encFMat) encUnary :=
    GroupIso.MatrixGroup.LCLinks.mulU_polyTime' ((qdk_polyTime _).comp hI) ((qdk_polyTime _).comp hI)
  have hzz := zeroV_polyTime.comp hdd
  have hpz : ComputableInPolyTime (fun q : QTMTInst × FMat => pzL C q.1 i q.2)
      (encPair QTMTInst.enc encFMat) encFVec :=
    flatM_polyTime' i hI (resI_polyTime' hC i hI (qx_polyTime.comp hI) hz (snd _ _))
  have a1 := vec2_polyTime' hp hn hz hpz
  have a0 := vec2_polyTime' hp hn hz hzz
  have hf : ComputableInPolyTime (fun q : QTMTInst × FMat =>
      [vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i)) (pzL C q.1 i q.2) ++
          (vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i)) (zeroV (q.1.d (othJ i) * q.1.d (othL i))) ++
            (vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i))
              (zeroV (q.1.d (othJ i) * q.1.d (othL i))) ++ [])),
        vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i)) (zeroV (q.1.d (othJ i) * q.1.d (othL i))) ++
          (vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i)) (pzL C q.1 i q.2) ++
            (vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i))
              (zeroV (q.1.d (othJ i) * q.1.d (othL i))) ++ [])),
        vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i)) (zeroV (q.1.d (othJ i) * q.1.d (othL i))) ++
          (vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i)) (zeroV (q.1.d (othJ i) * q.1.d (othL i))) ++
            (vec2 q.1.field.p (q.1.d i) (zeroV (q.1.d i)) (pzL C q.1 i q.2) ++ []))])
      (encPair QTMTInst.enc encFMat) (encList encFVec) := by
    clear hI hp hn hz hdd hzz hpz
    polytime
  exact flatMapWithInput (kAll_polyTime hC i) hf

omit hC in
theorem dB_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => dB I i) QTMTInst.enc
    encUnary := by
  have h1 := qdk_polyTime i
  have h2 := qdk_polyTime (othJ i)
  have h3 := qdk_polyTime (othL i)
  unfold dB
  polytime

omit hC in
theorem instBT_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × List FVec × ℕ × FVec × FVec =>
      instBT i z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encQT (encPair (encList encFVec) (encPair encUnary (encPair encFVec encFVec))))
    encQT := by
  have hu := unitRows_polyTime
  have hc := cList_polyTime
  unfold instBT
  polytime

theorem evalB_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => evalB C z.1 i z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair (encPair encFVec (encPair encFVec encFVec))
      (encPair encFVec (encPair encFVec encFVec)))) EvalQTMTInst.enc := by
  have hI : ComputableInPolyTime
      (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => z.1)
      (encPair QTMTInst.enc (encPair (encPair encFVec (encPair encFVec encFVec))
        (encPair encFVec (encPair encFVec encFVec)))) QTMTInst.enc := fst _ _
  have hX := xB3_polyTime' hC i hI (qx_polyTime.comp hI) ((fst _ _).comp (snd _ _))
  have hY := xB3_polyTime' hC i hI (GroupIso.W15Alt.qy_polyTime.comp hI) ((snd _ _).comp (snd _ _))
  have hinst : ComputableInPolyTime
      (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => instB C z.1 i z.2.1 z.2.2)
      (encPair QTMTInst.enc (encPair (encPair encFVec (encPair encFVec encFVec))
        (encPair encFVec (encPair encFVec encFVec)))) QTMTInst.enc := by
    have e : (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
        instB C z.1 i z.2.1 z.2.2) = fun z => QTMTInst.equivTuple.symm (instBT i
          (QTMTInst.equivTuple z.1) (pB3 C z.1 i) (dB z.1 i) (xB3 C z.1 i z.1.x z.2.1)
          (xB3 C z.1 i z.1.y z.2.2)) := funext fun z => instB_eq C z.1 i z.2.1 z.2.2
    rw [e]
    have hT := (instBT_polyTime i).comp
      (g := fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
        (QTMTInst.equivTuple z.1, pB3 C z.1 i, dB z.1 i, xB3 C z.1 i z.1.x z.2.1,
          xB3 C z.1 i z.1.y z.2.2))
      ((tuple_polyTime.comp hI).prod
        (((pB3_polyTime hC i).comp hI).prod (((dB_polyTime i).comp hI).prod (hX.prod hY))))
    exact qtmtOfTuple_polyTime.comp
      (g := fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
        instBT i (QTMTInst.equivTuple z.1) (pB3 C z.1 i) (dB z.1 i) (xB3 C z.1 i z.1.x z.2.1)
          (xB3 C z.1 i z.1.y z.2.2)) hT
  have e : (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
      evalB C z.1 i z.2.1 z.2.2) = fun z =>
      EvalQTMTInst.equivTuple.symm (instB C z.1 i z.2.1 z.2.2, z.1.dims.length, cat0) := rfl
  rw [e]
  have hl : ComputableInPolyTime
      (fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) => z.1.dims.length)
      (encPair QTMTInst.enc (encPair (encPair encFVec (encPair encFVec encFVec))
        (encPair encFVec (encPair encFVec encFVec)))) encUnary :=
    (length_list _).comp (GroupIso.W9Deep.qdims_polyTime.comp hI)
  exact evalOfTuple_polyTime.comp
    (g := fun z : QTMTInst × (FVec × FVec × FVec) × (FVec × FVec × FVec) =>
      (instB C z.1 i z.2.1 z.2.2, z.1.dims.length, cat0))
    (hinst.prod (hl.prod (const _)))

variable {alg2 : EvalQTMTInst → TransOut}
  (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
include halg2

theorem ansB_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × (FVec × FVec × FVec) => ansB alg2 C z.1 i z.2)
    (encPair QTMTInst.enc (encPair encFVec (encPair encFVec encFVec)))
    (encList (encPair encPermL encPermLs)) := by
  have e : (fun z : QTMTInst × (FVec × FVec × FVec) => ansB alg2 C z.1 i z.2) = fun z =>
      (triplesI z.1 i).flatMap fun S' => (alg2 (evalB C z.1 i z.2 S')).elim [] fun x => [x] := by
    funext z
    rw [ansB, List.filterMap_eq_flatMap_toList]
    congr 1
    funext S'
    cases alg2 (evalB C z.1 i z.2 S') <;> rfl
  rw [e]
  have ha : ComputableInPolyTime
      (fun q : (QTMTInst × (FVec × FVec × FVec)) × (FVec × FVec × FVec) =>
        alg2 (evalB C q.1.1 i q.1.2 q.2))
      (encPair (encPair QTMTInst.enc (encPair encFVec (encPair encFVec encFVec)))
        (encPair encFVec (encPair encFVec encFVec))) QTMTInst.encOut :=
    halg2.comp ((evalB_polyTime hC i).comp
      (g := fun q : (QTMTInst × (FVec × FVec × FVec)) × (FVec × FVec × FVec) =>
        (q.1.1, q.1.2, q.2)) (by polytime))
  refine flatMapWithInput ((triplesI_polyTime i).comp (fst _ _)) ?_
  exact optionElimWithInput (value := fun q : (QTMTInst × (FVec × FVec × FVec)) ×
      (FVec × FVec × FVec) => alg2 (evalB C q.1.1 i q.1.2 q.2)) (fallback := fun _ => [])
    (body := fun _ x => [x]) ha (const _) (by polytime)

/-- **The candidate cosets of the bad-tuple family are computed in polynomial time** when the
degree-2 algorithm is. -/
theorem cosB_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × (FVec × FVec × FVec) => cosB alg2 C z.1 i z.2)
    (encPair QTMTInst.enc (encPair encFVec (encPair encFVec encFVec))) encTCore := by
  have ha := ansB_polyTime hC halg2 i
  have hm := GroupIso.W5Deep.qm_polyTime.comp
    (fst QTMTInst.enc (encPair encFVec (encPair encFVec encFVec)))
  have hc := compress_polyTime sgT_polyTime
  have hfst : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) =>
      (ansB alg2 C z.1 i z.2).map Prod.fst)
      (encPair QTMTInst.enc (encPair encFVec (encPair encFVec encFVec))) encPermLs := by polytime
  have hhd : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) =>
      ((ansB alg2 C z.1 i z.2).headD ([], [])).2)
      (encPair QTMTInst.enc (encPair encFVec (encPair encFVec encFVec))) encPermLs :=
    (snd _ _).comp (listHeadDWithInput ha (const _))
  have hk := hc.comp (g := fun z : QTMTInst × (FVec × FVec × FVec) =>
    (z.1.m, ((ansB alg2 C z.1 i z.2).headD ([], [])).2)) (hm.prod hhd)
  exact (const _).prod (hfst.prod hk)

end GroupIso.W18Bal
