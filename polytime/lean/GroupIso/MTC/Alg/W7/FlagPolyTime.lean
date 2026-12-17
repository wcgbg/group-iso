import GroupIso.MTC.Alg.W7.FlagAlg
import GroupIso.MTC.Alg.W7.LayerPolyTime

/-!
# The radical powers and the obstruction flag of one layer: polynomial time

The list routines of `FlagAlg.lean` are polynomial-time. The powers `powL` iterate `powStep`
`i` times (`i` in unary); every iterate is a list of at most `2n²` pairs in normal form
(`redP`), which bounds the states. Hence `flagAlg qA` is polynomial-time for a polynomial-time
quotient algorithm `qA` (`flagAlg_polyTime`).
-/

namespace GroupIso.W7MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.W5MTC GroupIso.FqLA ComputableInPolyTime

/-- The encoding of a field, a size and two pairs. -/
abbrev encFN2 : (ℕ × List ℕ) × ℕ × FPair × FPair ↪ List Bool :=
  encPair FqLA.encField (encPair encUnary (encPair encFPair encFPair))

/-- The encoding of a field, a size and two lists of pairs. -/
abbrev encFNL2 : (ℕ × List ℕ) × ℕ × List FPair × List FPair ↪ List Bool :=
  encPair FqLA.encField (encPair encUnary (encPair (encList encFPair) (encList encFPair)))

section Gen

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}

theorem conjP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair × FPair => conjP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    encFN2 encFPair := by
  unfold conjP
  polytime

@[fun_prop]
theorem conjP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {af : α → FPair}
    (haf : ComputableInPolyTime af encIn encFPair) {zf : α → FPair}
    (hzf : ComputableInPolyTime zf encIn encFPair) :
    ComputableInPolyTime (fun a => conjP ⟨p a, poly a⟩ (nf a) (af a) (zf a)) encIn encFPair :=
  conjP_polyTime.comp (g := fun a => ((p a, poly a), nf a, af a, zf a))
    ((hp.prod hpoly).prod (hnf.prod (haf.prod hzf)))

theorem nrmP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair => nrmP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary encFPair)) encFPair := by
  unfold nrmP
  polytime

@[fun_prop]
theorem nrmP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {af : α → FPair}
    (haf : ComputableInPolyTime af encIn encFPair) :
    ComputableInPolyTime (fun a => nrmP ⟨p a, poly a⟩ (nf a) (af a)) encIn encFPair :=
  nrmP_polyTime.comp (g := fun a => ((p a, poly a), nf a, af a))
    ((hp.prod hpoly).prod (hnf.prod haf))

theorem redP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair => redP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary (encList encFPair))) (encList encFPair) := by
  unfold redP NN
  polytime

@[fun_prop]
theorem redP_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Lf : α → List FPair}
    (hLf : ComputableInPolyTime Lf encIn (encList encFPair)) :
    ComputableInPolyTime (fun a => redP ⟨p a, poly a⟩ (nf a) (Lf a)) encIn (encList encFPair) :=
  redP_polyTime.comp (g := fun a => ((p a, poly a), nf a, Lf a))
    ((hp.prod hpoly).prod (hnf.prod hLf))

theorem powStep_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair × List FPair =>
      powStep ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2) encFNL2 (encList encFPair) := by
  unfold powStep prodsP
  polytime

/-! ### The powers of the radical -/

/-- The encoding of the inputs of `powL`. -/
abbrev encPowIn : (ℕ × List ℕ) × ℕ × List FPair × ℕ ↪ List Bool :=
  encPair FqLA.encField (encPair encUnary (encPair (encList encFPair) encUnary))

/-- The size of a normalized `n × n` matrix. -/
def matBd (F : FieldPres) (n : ℕ) : ℕ :=
  n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1)

theorem length_encFPair_nrmP (F : FieldPres) (n : ℕ) (w : FPair) :
    (encFPair (nrmP F n w)).length ≤ 3 * matBd F n + 1 := by
  have h1 : (MTC.encFMat (normMat F n w.1)).length ≤ matBd F n := length_encFMat_normMat F n w.1
  have h2 : (MTC.encFMat (normMat F n w.2)).length ≤ matBd F n := length_encFMat_normMat F n w.2
  simp only [nrmP, length_encPair]
  omega

/-- The size bound of the states of `powL`. -/
def powBd (F : FieldPres) (n : ℕ) : ℕ := (NN n + 1) * (2 * (3 * matBd F n + 1) + 1)

theorem length_encList_nrm (F : FieldPres) (n : ℕ) {L : List FPair}
    (hL : L.length ≤ NN n + 1) (hnrm : ∀ e ∈ L, ∃ w, e = nrmP F n w) :
    (encList encFPair L).length ≤ powBd F n := by
  have h := length_encList_le encFPair L (b := 3 * matBd F n + 1) fun e he => by
    obtain ⟨w, rfl⟩ := hnrm e he
    exact length_encFPair_nrmP F n w
  exact h.trans (Nat.mul_le_mul_right _ hL)

theorem redP_nrm (F : FieldPres) (n : ℕ) (L : List FPair) :
    (redP F n L).length ≤ NN n + 1 ∧ ∀ e ∈ redP F n L, ∃ w, e = nrmP F n w := by
  refine ⟨?_, fun e he => ?_⟩
  · simp only [redP, List.length_map]
    exact (List.length_take_le (NN n) _).trans (Nat.le_succ _)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he
    exact ⟨_, rfl⟩

theorem powL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair × ℕ => powL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    encPowIn (encList encFPair) := by
  unfold powL
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ × List FPair) × List FPair =>
        powStep ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair FqLA.encField (encPair encUnary (encList encFPair))) (encList encFPair))
      (encList encFPair) :=
    powStep_polyTime.comp (g := fun q : ((ℕ × List ℕ) × ℕ × List FPair) × List FPair =>
      (q.1.1, q.1.2.1, q.1.2.2, q.2)) (by polytime)
  refine iterateWith (par := fun z : (ℕ × List ℕ) × ℕ × List FPair × ℕ => (z.1, z.2.1, z.2.2.1))
    (count := fun z => z.2.2.2)
    (step := fun q G => powStep ⟨q.1.1, q.1.2⟩ q.2.1 q.2.2 G)
    (init := fun z => [nrmP ⟨z.1.1, z.1.2⟩ z.2.1 (oneP ⟨z.1.1, z.1.2⟩ z.2.1)])
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun z => powBd ⟨z.1.1, z.1.2⟩ z.2.1) ?_ ?_
  · have hsz : ∀ z : (ℕ × List ℕ) × ℕ × List FPair × ℕ,
        z.1.1 ≤ (encPowIn z).length ∧ z.1.2.length ≤ (encPowIn z).length ∧
          z.2.1 ≤ (encPowIn z).length := by
      intro z
      refine ⟨?_, ?_, ?_⟩
      · refine le_trans ?_ (length_le_encPair_left _ _ _)
        refine le_trans ?_ (length_le_encPair_left _ _ _)
        simp
      · refine le_trans ?_ (length_le_encPair_left _ _ _)
        refine le_trans ?_ (length_le_encPair_right _ _ _)
        exact length_le_length_encList _ _
      · refine le_trans ?_ (length_le_encPair_right _ _ _)
        refine le_trans ?_ (length_le_encPair_left _ _ _)
        simp
    have hn : PolyBounded (fun z => (encPowIn z).length) (fun z => z.2.1) :=
      PolyBounded.self.mono fun z => (hsz z).2.2
    have hp : PolyBounded (fun z => (encPowIn z).length) (fun z => z.1.1) :=
      PolyBounded.self.mono fun z => (hsz z).1
    have hd : PolyBounded (fun z => (encPowIn z).length) (fun z => z.1.2.length - 1) :=
      PolyBounded.self.mono fun z => (Nat.sub_le _ _).trans (hsz z).2.1
    have hm : PolyBounded (fun z => (encPowIn z).length)
        (fun z => matBd ⟨z.1.1, z.1.2⟩ z.2.1) := by
      unfold matBd
      exact hn.mul (((PolyBounded.const 2).mul (hn.mul (((PolyBounded.const 2).mul
        (hd.mul (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1))
    unfold powBd NN
    exact (((hn.mul hn).add (hn.mul hn)).add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul (((PolyBounded.const 3).mul hm).add
        (PolyBounded.const 1))).add (PolyBounded.const 1))
  · intro z i _
    rcases i with _ | i
    · refine length_encList_nrm _ _ (by simp) fun e he => ?_
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at he
      exact ⟨_, he⟩
    · rw [Function.iterate_succ_apply']
      exact length_encList_nrm _ _ (redP_nrm _ _ _).1 (redP_nrm _ _ _).2

/-! ### The other routines -/

@[fun_prop]
theorem fqKernel_polyTime' {nf mf : α → ℕ} {Af : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hnf : ComputableInPolyTime nf encIn encUnary) (hmf : ComputableInPolyTime mf encIn encUnary)
    (hAf : ComputableInPolyTime Af encIn encFMat) :
    ComputableInPolyTime (fun a => kernel ⟨p a, poly a⟩ (nf a) (mf a) (Af a)) encIn
      (encList encFVec) :=
  FqLA.kernel_polyTime' hp hpoly hnf hmf hAf

@[fun_prop]
theorem fqMemSpan_polyTime' {nf : α → ℕ} {vs : α → List FVec} {w : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hnf : ComputableInPolyTime nf encIn encUnary)
    (hvs : ComputableInPolyTime vs encIn (encList encFVec))
    (hw : ComputableInPolyTime w encIn encFVec) :
    ComputableInPolyTime (fun a => memSpan ⟨p a, poly a⟩ (nf a) (vs a) (w a)) encIn encBool :=
  FqLA.memSpan_polyTime' hp hpoly hnf hvs hw

@[fun_prop]
theorem fpKernel_polyTime' {pf nf mf : α → ℕ} {Af : α → FMat}
    (hpf : ComputableInPolyTime pf encIn encUnary) (hnf : ComputableInPolyTime nf encIn encUnary)
    (hmf : ComputableInPolyTime mf encIn encUnary) (hAf : ComputableInPolyTime Af encIn encFMat) :
    ComputableInPolyTime (fun a => FpLA.kernel (pf a) (nf a) (mf a) (Af a)) encIn
      (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun a => (pf a, nf a, mf a, Af a))
    (hpf.prod (hnf.prod (hmf.prod hAf)))

@[fun_prop]
theorem liftL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {bsf : α → List FPair}
    (hbsf : ComputableInPolyTime bsf encIn (encList encFPair)) {yf : α → List ℕ}
    (hyf : ComputableInPolyTime yf encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => liftL ⟨p a, poly a⟩ (nf a) (bsf a) (yf a)) encIn encFPair :=
  liftL_polyTime.comp (g := fun a => (((p a, poly a), nf a, bsf a), yf a))
    (((hp.prod hpoly).prod (hnf.prod hbsf)).prod hyf)

@[fun_prop]
theorem liftT_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {bsf : α → List FPair}
    (hbsf : ComputableInPolyTime bsf encIn (encList encFPair)) {Qf : α → AlgInst.QuotOut}
    (hQf : ComputableInPolyTime Qf encIn AlgInst.encQuotOut) {wf : α → List FMat}
    (hwf : ComputableInPolyTime wf encIn (encList encFMat)) :
    ComputableInPolyTime (fun a => liftT ⟨p a, poly a⟩ (nf a) (bsf a) (Qf a) (wf a)) encIn
      encFPair :=
  liftT_polyTime.comp (g := fun a => (((p a, poly a), nf a, bsf a), Qf a, wf a))
    (((hp.prod hpoly).prod (hnf.prod hbsf)).prod (hQf.prod hwf))

theorem radL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut =>
      radL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2)
    (encPair encFNBs AlgInst.encQuotOut) (encList encFPair) := by
  unfold radL radEqs
  polytime

theorem kerSL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair × List FPair =>
      kerSL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2) encFNL2 (encList encFPair) := by
  unfold kerSL NN
  polytime

theorem imSL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair × List FPair =>
      imSL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2) encFNL2 (encList encFPair) := by
  unfold imSL
  polytime

theorem e11T_polyTime : ComputableInPolyTime (fun z : AlgInst.QuotOut × ℕ => e11T z.1 z.2)
    (encPair AlgInst.encQuotOut encUnary) (encList encFMat) := by
  unfold e11T e11L
  polytime

theorem epsL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut =>
      epsL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2)
    (encPair encFNBs AlgInst.encQuotOut) (encList encFPair) := by
  have he : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut) × ℕ => e11T q.1.2 q.2)
      (encPair (encPair encFNBs AlgInst.encQuotOut) encUnary) (encList encFMat) :=
    e11T_polyTime.comp (g := fun q : (((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut) × ℕ =>
      (q.1.2, q.2)) (by polytime)
  unfold epsL
  polytime

theorem candL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair × List FPair =>
      candL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2) encFNL2 (encList encFPair) := by
  unfold candL
  polytime

/-- The encoding of the inputs of `flL`. -/
abbrev encFlIn : (ℕ × List ℕ) × ℕ × List FPair × List FPair × List FPair ↪ List Bool :=
  encPair FqLA.encField (encPair encUnary (encPair (encList encFPair)
    (encPair (encList encFPair) (encList encFPair))))

theorem preL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × ℕ × List FPair × List FPair × List FPair) × ℕ =>
      preL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2)
    (encPair encFlIn encUnary) (encList encFPair) := by
  unfold preL tL
  polytime

@[fun_prop]
theorem preL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {bsf U0f cf : α → List FPair}
    (hbsf : ComputableInPolyTime bsf encIn (encList encFPair))
    (hU0f : ComputableInPolyTime U0f encIn (encList encFPair))
    (hcf : ComputableInPolyTime cf encIn (encList encFPair)) {kf : α → ℕ}
    (hkf : ComputableInPolyTime kf encIn encUnary) :
    ComputableInPolyTime (fun a => preL ⟨p a, poly a⟩ (nf a) (bsf a) (U0f a) (cf a) (kf a)) encIn
      (encList encFPair) :=
  preL_polyTime.comp (g := fun a => (((p a, poly a), nf a, bsf a, U0f a, cf a), kf a))
    (((hp.prod hpoly).prod (hnf.prod (hbsf.prod (hU0f.prod hcf)))).prod hkf)

theorem flL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair × List FPair × List FPair =>
      flL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) encFlIn
      (encList (encList encFPair)) := by
  unfold flL NN
  polytime

@[fun_prop]
theorem powL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {Jf : α → List FPair}
    (hJf : ComputableInPolyTime Jf encIn (encList encFPair)) {kf : α → ℕ}
    (hkf : ComputableInPolyTime kf encIn encUnary) :
    ComputableInPolyTime (fun a => powL ⟨p a, poly a⟩ (nf a) (Jf a) (kf a)) encIn
      (encList encFPair) :=
  powL_polyTime.comp (g := fun a => ((p a, poly a), nf a, Jf a, kf a))
    ((hp.prod hpoly).prod (hnf.prod (hJf.prod hkf)))

@[fun_prop]
theorem radL_polyTime' (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) {nf : α → ℕ}
    (hnf : ComputableInPolyTime nf encIn encUnary) {bsf : α → List FPair}
    (hbsf : ComputableInPolyTime bsf encIn (encList encFPair)) {Qf : α → AlgInst.QuotOut}
    (hQf : ComputableInPolyTime Qf encIn AlgInst.encQuotOut) :
    ComputableInPolyTime (fun a => radL ⟨p a, poly a⟩ (nf a) (bsf a) (Qf a)) encIn
      (encList encFPair) :=
  radL_polyTime.comp (g := fun a => (((p a, poly a), nf a, bsf a), Qf a))
    (((hp.prod hpoly).prod (hnf.prod hbsf)).prod hQf)

/-- The inputs of `flagOfJ`. -/
abbrev FJ : Type := ((ℕ × List ℕ) × ℕ × List FPair) × AlgInst.QuotOut × List FPair × List FPair

/-- The encoding of the inputs of `flagOfJ`. -/
abbrev encFJ : FJ ↪ List Bool :=
  encPair encFNBs (encPair AlgInst.encQuotOut (encPair (encList encFPair) (encList encFPair)))

theorem flagOfJ_polyTime : ComputableInPolyTime
    (fun z : FJ => flagOfJ ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2) encFJ
    encFlagOut := by
  have hI : ComputableInPolyTime
      (fun z : FJ => imSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2) encFJ (encList encFPair) :=
    imSL_polyTime.comp (g := fun z : FJ => (z.1.1, z.1.2.1, z.2.2.1, z.2.2.2)) (by polytime)
  have hK : ComputableInPolyTime
      (fun z : FJ => kerSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2) encFJ (encList encFPair) :=
    kerSL_polyTime.comp (g := fun z : FJ => (z.1.1, z.1.2.1, z.2.2.1, z.2.2.2)) (by polytime)
  have hE : ComputableInPolyTime
      (fun z : FJ => epsL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2.1) encFJ (encList encFPair) :=
    epsL_polyTime.comp (g := fun z : FJ => (z.1, z.2.1)) (by polytime)
  have hC : ComputableInPolyTime
      (fun z : FJ => candL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1
        (epsL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2.1)
        (kerSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2)) encFJ (encList encFPair) :=
    candL_polyTime.comp (g := fun z : FJ => (z.1.1, z.1.2.1,
      epsL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2.1,
      kerSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2)) (by polytime)
  have hF : ComputableInPolyTime
      (fun z : FJ => flL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2
        (imSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2)
        (candL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 (epsL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2.1)
          (kerSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2))) encFJ
      (encList (encList encFPair)) :=
    flL_polyTime.comp (g := fun z : FJ => (z.1.1, z.1.2.1, z.1.2.2,
      imSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2,
      candL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 (epsL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2 z.2.1)
        (kerSL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.2.1 z.2.2.2))) (by polytime)
  have h1 : ComputableInPolyTime (fun z : FJ => z.2.2.1) encFJ (encList encFPair) := by polytime
  have h2 : ComputableInPolyTime (fun z : FJ => z.2.2.2) encFJ (encList encFPair) := by polytime
  unfold flagOfJ
  exact h1.prod (h2.prod (hI.prod hF))

end Gen

/-- `x ↦ x.toSSQ` is polynomial-time. -/
theorem toSSQ_polyTime : ComputableInPolyTime (fun x : NormInst => x.toSSQ) NormInst.enc
    SSQInst.enc := by
  have hs : ComputableInPolyTime SSQInst.equivTuple.symm
      (encPair MTC.encField (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFPair) encFPair)))) SSQInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [SSQInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have htup : ComputableInPolyTime (fun t : NormInst.Tuple =>
      ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1) : SSQInst.Tuple)) NormInst.encTuple
      (encPair MTC.encField (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFPair) encFPair)))) :=
    (fst _ _).prod ((snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod ((snd _ _).snd'.snd'.fst'.prod
      (snd _ _).snd'.snd'.snd'.fst')))
  have e : (fun x : NormInst => x.toSSQ) = fun x => SSQInst.equivTuple.symm
      ((fun t : NormInst.Tuple => ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1) : SSQInst.Tuple))
        (NormInst.equivTuple x)) := rfl
  rw [e]
  exact hs.comp (htup.comp normInst_equivTuple_polyTime)

/-- **Polynomial time of `flagAlg`**, for a polynomial-time quotient algorithm `qA`. -/
theorem flagAlg_polyTime {qA : AlgInst → AlgInst.QuotOut}
    (hqA : ComputableInPolyTime qA AlgInst.enc AlgInst.encQuotOut) :
    ComputableInPolyTime (flagAlg qA) encFlagIn encFlagOut := by
  have hT : ComputableInPolyTime (fun z : NormInst × ℕ => NormInst.equivTuple z.1) encFlagIn
      NormInst.encTuple := normInst_equivTuple_polyTime.comp (fst _ _)
  have hQ : ComputableInPolyTime (fun z : NormInst × ℕ => qA (toAlgInst z.1.toSSQ)) encFlagIn
      AlgInst.encQuotOut := hqA.comp (toAlgInst_polyTime.comp (toSSQ_polyTime.comp (fst _ _)))
  have hi : ComputableInPolyTime (fun z : NormInst × ℕ => z.2) encFlagIn encUnary := snd _ _
  have hp : ComputableInPolyTime (fun z : NormInst × ℕ => z.1.field.p) encFlagIn encUnary :=
    hT.fst'.fst'
  have hpoly : ComputableInPolyTime (fun z : NormInst × ℕ => z.1.field.poly) encFlagIn
      (encList encUnary) := hT.fst'.snd'
  have hn : ComputableInPolyTime (fun z : NormInst × ℕ => z.1.n) encFlagIn encUnary :=
    hT.snd'.fst'
  have hbs : ComputableInPolyTime (fun z : NormInst × ℕ => z.1.basis) encFlagIn
      (encList encFPair) := hT.snd'.snd'.snd'.fst'
  have hJ := radL_polyTime' hp hpoly hn hbs hQ
  have h1 := powL_polyTime' hp hpoly hn hJ hi
  have h2 := powL_polyTime' hp hpoly hn hJ (unary_add' hi (const 1))
  have h := flagOfJ_polyTime.comp (g := fun z : NormInst × ℕ =>
    (((z.1.field.p, z.1.field.poly), z.1.n, z.1.basis), qA (toAlgInst z.1.toSSQ),
      powL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n
        (radL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n z.1.basis (qA (toAlgInst z.1.toSSQ))) z.2,
      powL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n
        (radL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n z.1.basis (qA (toAlgInst z.1.toSSQ))) (z.2 + 1)))
    (((hp.prod hpoly).prod (hn.prod hbs)).prod (hQ.prod (h1.prod h2)))
  exact h

end GroupIso.W7MTC
