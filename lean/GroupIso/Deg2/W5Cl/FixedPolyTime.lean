import GroupIso.Deg2.W5Cl.FixedAlg
import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.Deg2.Cl.Access

/-!
# The fixed-shift branch of the classical solver: polynomial time

Certificates for the list algorithm of `W5Cl/FixedAlg.lean`. The folds (`gamEnt`, `applyHom`)
store numbers below `p`; every constructed matrix has polynomially many entries in the dimensions
`w = 2 Σ_i d_i + 1` and `a b f`, which are unary in the input.
-/

namespace GroupIso.W5Cl

open Turing.MultiTapeTM ComputableInPolyTime Deg2.Alg2.FpA GroupIso.Classical

theorem o_model : ComputableInPolyTime (fun o : ReprRedOut => o.model) ReprRedOut.enc
    ModelPres.enc :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.2.2.2.2.1) Deg2.Cl.encOTup
    ModelPres.enc).comp Deg2.Cl.o_tup

theorem o_toModel : ComputableInPolyTime (fun o : ReprRedOut => o.toModel) ReprRedOut.enc
    QTMTInst.encFMat :=
  (by polytime : ComputableInPolyTime (fun t : ReprRedOut.Tuple => t.2.2.2.2.2) Deg2.Cl.encOTup
    QTMTInst.encFMat).comp Deg2.Cl.o_tup

theorem m_summands : ComputableInPolyTime (fun M : ModelPres => M.summands) ModelPres.enc
    (encList SumPres.enc) :=
  (by polytime : ComputableInPolyTime (fun t : List SumPres × List FVec => t.1)
      (encPair (encList SumPres.enc) (encList QTMTInst.encFVec)) (encList SumPres.enc)).comp
    (of_eq (f := fun M : ModelPres => (M.summands, M.rel)) fun _ => rfl)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Offsets -/

theorem dN_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => dN x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold dN; polytime

@[fun_prop]
theorem dN_polyTime' {dims : γ → List ℕ} {i : γ → ℕ}
    (hd : ComputableInPolyTime dims enc (encList encUnary)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => dN (dims a) (i a)) enc encUnary :=
  dN_polyTime.comp (g := fun a => (dims a, i a)) (hd.prod hi)

@[fun_prop]
theorem sumN_polyTime' {l : γ → List ℕ} (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun a => sumN (l a)) enc encUnary :=
  MTC.Alg.sumL_polyTime' hl

theorem offV_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => offV x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold offV; polytime

@[fun_prop]
theorem offV_polyTime' {dims : γ → List ℕ} {i : γ → ℕ}
    (hd : ComputableInPolyTime dims enc (encList encUnary)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => offV (dims a) (i a)) enc encUnary :=
  offV_polyTime.comp (g := fun a => (dims a, i a)) (hd.prod hi)

@[fun_prop]
theorem wN_polyTime' {dims : γ → List ℕ} (hd : ComputableInPolyTime dims enc (encList encUnary)) :
    ComputableInPolyTime (fun a => wN (dims a)) enc encUnary := by
  unfold wN; polytime

/-! ### The action of a generator on `W⁺` -/

/-- The parameters of `blkEnt`. -/
abbrev encBlk : (ℕ × List ℕ × List FMat × List FMat) ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat) (encList encFMat)))

theorem blkEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ × ℕ =>
      blkEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encBlk (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold blkEnt; polytime

@[fun_prop]
theorem blkEnt_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {gk invs : γ → List FMat}
    {r c i : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hg : ComputableInPolyTime gk enc (encList encFMat))
    (hv : ComputableInPolyTime invs enc (encList encFMat))
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => blkEnt (p a) (dims a) (gk a) (invs a) (r a) (c a) (i a)) enc
      encUnary :=
  blkEnt_polyTime.comp (g := fun a => ((p a, dims a, gk a, invs a), r a, c a, i a))
    ((hp.prod (hd.prod (hg.prod hv))).prod (hr.prod (hc.prod hi)))

/-- `gamStep` with its parameters as one argument. -/
def gamStepQ (par : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ) (acc i : ℕ) : ℕ :=
  gamStep par.1.1 par.1.2.1 par.1.2.2.1 par.1.2.2.2 par.2.1 par.2.2 acc i

theorem gamStepQ_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ) × ℕ) × ℕ =>
      gamStepQ q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encBlk (encPair encUnary encUnary)) encUnary) encUnary) encUnary := by
  unfold gamStepQ gamStep; fun_prop

theorem gamFold_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ =>
      (List.range x.1.2.1.length).foldl (gamStepQ x) 0)
    (encPair encBlk (encPair encUnary encUnary)) encUnary := by
  have hlist : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ => List.range x.1.2.1.length)
      (encPair encBlk (encPair encUnary encUnary)) (encList encUnary) := by polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ =>
      (encPair encBlk (encPair encUnary encUnary) x).length) (fun x => x.1.1) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ => x.1.1)
        (encPair encBlk (encPair encUnary encUnary)) encUnary := by polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (encP := encPair encBlk (encPair encUnary encUnary)) id' hlist
    (const 0) gamStepQ_polyTime hgrowth fun x state l _ => by
      simp only [gamStepQ, gamStep, encUnary_apply, List.length_replicate]
      have := md_le x.1.1 (state + blkEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2 l)
      omega

theorem gamEnt_eq (p : ℕ) (dims : List ℕ) (gk invs : List FMat) (r c : ℕ) :
    gamEnt p dims gk invs r c = if r = 2 * sumN dims ∧ c = 2 * sumN dims then md p 1
      else (List.range dims.length).foldl (gamStepQ ((p, dims, gk, invs), r, c)) 0 := rfl

theorem gamEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List FMat × List FMat) × ℕ × ℕ =>
      gamEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair encBlk (encPair encUnary encUnary)) encUnary := by
  simp only [gamEnt_eq]
  have := gamFold_polyTime
  polytime

@[fun_prop]
theorem gamEnt_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {gk invs : γ → List FMat}
    {r c : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hg : ComputableInPolyTime gk enc (encList encFMat))
    (hv : ComputableInPolyTime invs enc (encList encFMat))
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => gamEnt (p a) (dims a) (gk a) (invs a) (r a) (c a)) enc
      encUnary :=
  gamEnt_polyTime.comp (g := fun a => ((p a, dims a, gk a, invs a), r a, c a))
    ((hp.prod (hd.prod (hg.prod hv))).prod (hr.prod hc))

theorem invsL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FMat => invsL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encFMat))) (encList encFMat) := by
  unfold invsL; polytime

@[fun_prop]
theorem invsL_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {gk : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hg : ComputableInPolyTime gk enc (encList encFMat)) :
    ComputableInPolyTime (fun a => invsL (p a) (dims a) (gk a)) enc (encList encFMat) :=
  invsL_polyTime.comp (g := fun a => (p a, dims a, gk a)) (hp.prod (hd.prod hg))

theorem gamL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List FMat => gamL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encFMat))) encFMat := by
  unfold gamL; polytime

@[fun_prop]
theorem gamL_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {gk : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hg : ComputableInPolyTime gk enc (encList encFMat)) :
    ComputableInPolyTime (fun a => gamL (p a) (dims a) (gk a)) enc encFMat :=
  gamL_polyTime.comp (g := fun a => (p a, dims a, gk a)) (hp.prod (hd.prod hg))

/-! ### Forms and summands -/

theorem sysInvEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × ℕ × ℕ => sysInvEnt x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFMat))) (encPair encUnary encUnary))
    encUnary := by
  unfold sysInvEnt; polytime

@[fun_prop]
theorem sysInvEnt_polyTime' {p w : γ → ℕ} {gams : γ → List FMat} {r c : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hg : ComputableInPolyTime gams enc (encList encFMat))
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => sysInvEnt (p a) (w a) (gams a) (r a) (c a)) enc encUnary :=
  sysInvEnt_polyTime.comp (g := fun a => ((p a, w a, gams a), r a, c a))
    ((hp.prod (hw.prod hg)).prod (hr.prod hc))

theorem sysInv_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat => sysInv x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) encFMat := by
  unfold sysInv; polytime

theorem reshapeL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec => reshapeL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFMat := by
  unfold reshapeL; polytime

@[fun_prop]
theorem reshapeL_polyTime' {p w : γ → ℕ} {v : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => reshapeL (p a) (w a) (v a)) enc encFMat :=
  reshapeL_polyTime.comp (g := fun a => (p a, w a, v a)) (hp.prod (hw.prod hv))

@[fun_prop]
theorem kernel_polyTime' {p n m : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => FpLA.kernel (p a) (n a) (m a) (A a)) enc (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun a => (p a, n a, m a, A a)) (hp.prod (hn.prod (hm.prod hA)))

theorem invForms_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat => invForms x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) (encList encFMat) := by
  unfold invForms
  have := sysInv_polyTime
  polytime

theorem transL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat => transL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold transL; polytime

@[fun_prop]
theorem transL_polyTime' {p n : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => transL (p a) (n a) (A a)) enc encFMat :=
  transL_polyTime.comp (g := fun a => (p a, n a, A a)) (hp.prod (hn.prod hA))

theorem cmatL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × Option (ℕ × Bool) × FMat × List FMat =>
      cmatL x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary encUnary) (encPair (encOption (encPair encUnary encBool))
      (encPair encFMat (encList encFMat)))) encFMat := by
  unfold cmatL
  refine optionElimWithInput (encB := encPair encUnary encBool) (by polytime) (by polytime) ?_
  polytime

@[fun_prop]
theorem cmatL_polyTime' {p n : γ → ℕ} {src : γ → Option (ℕ × Bool)} {E : γ → FMat}
    {gk : γ → List FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime src enc (encOption (encPair encUnary encBool)))
    (hE : ComputableInPolyTime E enc encFMat) (hg : ComputableInPolyTime gk enc (encList encFMat)) :
    ComputableInPolyTime (fun a => cmatL (p a) (n a) (src a) (E a) (gk a)) enc encFMat :=
  cmatL_polyTime.comp (g := fun a => ((p a, n a), src a, E a, gk a))
    ((hp.prod hn).prod (hs.prod (hE.prod hg)))

theorem rcolEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat) × ℕ × ℕ => rcolEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat)))
      (encPair encUnary encUnary)) encUnary := by
  unfold rcolEnt; polytime

theorem rrowEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat) × ℕ × ℕ => rrowEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat)))
      (encPair encUnary encUnary)) encUnary := by
  unfold rrowEnt; polytime

@[fun_prop]
theorem rcolEnt_polyTime' {p b f r c : γ → ℕ} {C : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hC : ComputableInPolyTime C enc encFMat)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => rcolEnt (p a) (b a) (f a) (C a) (r a) (c a)) enc encUnary :=
  rcolEnt_polyTime.comp (g := fun a => ((p a, b a, f a, C a), r a, c a))
    ((hp.prod (hb.prod (hf.prod hC))).prod (hr.prod hc))

@[fun_prop]
theorem rrowEnt_polyTime' {p b f r c : γ → ℕ} {C : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hC : ComputableInPolyTime C enc encFMat)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => rrowEnt (p a) (b a) (f a) (C a) (r a) (c a)) enc encUnary :=
  rrowEnt_polyTime.comp (g := fun a => ((p a, b a, f a, C a), r a, c a))
    ((hp.prod (hb.prod (hf.prod hC))).prod (hr.prod hc))

theorem rcolL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × FMat => rcolL x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encFMat)
    encFMat := by
  unfold rcolL; polytime

theorem rrowL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × FMat => rrowL x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encFMat)
    encFMat := by
  unfold rrowL; polytime

@[fun_prop]
theorem rcolL_polyTime' {p a b f : γ → ℕ} {C : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hC : ComputableInPolyTime C enc encFMat) :
    ComputableInPolyTime (fun x => rcolL (p x) (a x) (b x) (f x) (C x)) enc encFMat :=
  rcolL_polyTime.comp (g := fun x => ((p x, a x, b x, f x), C x))
    ((hp.prod (ha.prod (hb.prod hf))).prod hC)

@[fun_prop]
theorem rrowL_polyTime' {p a b f : γ → ℕ} {C : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hC : ComputableInPolyTime C enc encFMat) :
    ComputableInPolyTime (fun x => rrowL (p x) (a x) (b x) (f x) (C x)) enc encFMat :=
  rrowL_polyTime.comp (g := fun x => ((p x, a x, b x, f x), C x))
    ((hp.prod (ha.prod (hb.prod hf))).prod hC)

theorem sumPres_tup : ComputableInPolyTime SumPres.equivTuple SumPres.enc SumPres.encTup :=
  of_eq fun _ => rfl

@[fun_prop] theorem sp_a' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).a) enc encUnary :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.1) SumPres.encTup
    encUnary).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_b' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).b) enc encUnary :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.2.1) SumPres.encTup
    encUnary).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_deg' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => degL (S x)) enc encUnary :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.1.2.length - 1) SumPres.encTup
    encUnary).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_src₁' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).src₁) enc (encOption (encPair encUnary encBool)) :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.2.2.1) SumPres.encTup
    (encOption (encPair encUnary encBool))).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_coord₁' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).coord₁) enc encFMat :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.2.2.2.1) SumPres.encTup
    encFMat).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_src₂' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).src₂) enc (encOption (encPair encUnary encBool)) :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.2.2.2.2.1) SumPres.encTup
    (encOption (encPair encUnary encBool))).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_coord₂' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).coord₂) enc encFMat :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.2.2.2.2.2.2.1) SumPres.encTup
    encFMat).comp sumPres_tup).comp hS

theorem ractL_polyTime : ComputableInPolyTime
    (fun x : ℕ × SumPres × List FMat => ractL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair SumPres.enc (encList encFMat))) encFMat := by
  unfold ractL; polytime

@[fun_prop]
theorem ractL_polyTime' {p : γ → ℕ} {S : γ → SumPres} {gk : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hS : ComputableInPolyTime S enc SumPres.enc)
    (hg : ComputableInPolyTime gk enc (encList encFMat)) :
    ComputableInPolyTime (fun a => ractL (p a) (S a) (gk a)) enc encFMat :=
  ractL_polyTime.comp (g := fun a => (p a, S a, gk a)) (hp.prod (hS.prod hg))

theorem sysHomA_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × ℕ × ℕ => sysHomA x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFMat))) (encPair encUnary encUnary))
    encUnary := by
  unfold sysHomA; polytime

theorem sysHomB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat) × ℕ × ℕ => sysHomB x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat))))
      (encPair encUnary encUnary)) encUnary := by
  unfold sysHomB; polytime

@[fun_prop]
theorem sysHomA_polyTime' {w m : γ → ℕ} {racts : γ → List FMat} {r c : γ → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hR : ComputableInPolyTime racts enc (encList encFMat))
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => sysHomA (w a) (m a) (racts a) (r a) (c a)) enc encUnary :=
  sysHomA_polyTime.comp (g := fun a => ((w a, m a, racts a), r a, c a))
    ((hw.prod (hm.prod hR)).prod (hr.prod hc))

@[fun_prop]
theorem sysHomB_polyTime' {p w m : γ → ℕ} {gams : γ → List FMat} {r c : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hg : ComputableInPolyTime gams enc (encList encFMat))
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => sysHomB (p a) (w a) (m a) (gams a) (r a) (c a)) enc encUnary :=
  sysHomB_polyTime.comp (g := fun a => ((p a, w a, m a, gams a), r a, c a))
    ((hp.prod (hw.prod (hm.prod hg))).prod (hr.prod hc))

theorem sysHomEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FMat) × ℕ × ℕ =>
      sysHomEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encList encFMat))))) (encPair encUnary encUnary)) encUnary := by
  unfold sysHomEnt; polytime

@[fun_prop]
theorem sysHomEnt_polyTime' {p w m : γ → ℕ} {gams racts : γ → List FMat} {r c : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hg : ComputableInPolyTime gams enc (encList encFMat))
    (hR : ComputableInPolyTime racts enc (encList encFMat))
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => sysHomEnt (p a) (w a) (m a) (gams a) (racts a) (r a) (c a))
      enc encUnary :=
  sysHomEnt_polyTime.comp (g := fun a => ((p a, w a, m a, gams a, racts a), r a, c a))
    ((hp.prod (hw.prod (hm.prod (hg.prod hR)))).prod (hr.prod hc))

theorem homKer_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × List FMat => homKer x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encList encFMat))))) (encList encFVec) := by
  unfold homKer sysHom; polytime

@[fun_prop]
theorem homKer_polyTime' {p w m : γ → ℕ} {gams racts : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hg : ComputableInPolyTime gams enc (encList encFMat))
    (hR : ComputableInPolyTime racts enc (encList encFMat)) :
    ComputableInPolyTime (fun a => homKer (p a) (w a) (m a) (gams a) (racts a)) enc
      (encList encFVec) :=
  homKer_polyTime.comp (g := fun a => (p a, w a, m a, gams a, racts a))
    (hp.prod (hw.prod (hm.prod (hg.prod hR))))

/-- One step of `applyEnt` with its parameters as one argument. -/
def applyStepQ (par : (ℕ × ℕ × FVec × FVec) × ℕ) (acc mm : ℕ) : ℕ :=
  applyStep par.1.1 par.1.2.1 par.1.2.2.1 par.1.2.2.2 par.2 acc mm

abbrev encApp : ((ℕ × ℕ × FVec × FVec) × ℕ) ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encFVec encFVec))) encUnary

theorem applyStepQ_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × ℕ × FVec × FVec) × ℕ) × ℕ) × ℕ => applyStepQ q.1.1 q.1.2 q.2)
    (encPair (encPair encApp encUnary) encUnary) encUnary := by
  unfold applyStepQ applyStep; fun_prop

theorem applyEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FVec × FVec) × ℕ => applyEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    encApp encUnary := by
  have hlist : ComputableInPolyTime (fun x : (ℕ × ℕ × FVec × FVec) × ℕ => List.range x.1.2.1)
      encApp (encList encUnary) := by polytime
  have hgrowth : PolyBounded (fun x : (ℕ × ℕ × FVec × FVec) × ℕ => (encApp x).length)
      (fun x => x.1.1) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ × FVec × FVec) × ℕ => x.1.1) encApp encUnary := by
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (encP := encApp) id' hlist (const 0) applyStepQ_polyTime hgrowth
    fun x state l _ => by
      simp only [applyStep, encUnary_apply, List.length_replicate]
      have := md_le x.1.1 (state + vel x.1.2.2.1 (x.2 * x.1.2.1 + l) * vel x.1.2.2.2 l)
      omega

@[fun_prop]
theorem applyEnt_polyTime' {p m u : γ → ℕ} {φ v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hφ : ComputableInPolyTime φ enc encFVec) (hv : ComputableInPolyTime v enc encFVec)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun a => applyEnt (p a) (m a) (φ a) (v a) (u a)) enc encUnary :=
  applyEnt_polyTime.comp (g := fun a => ((p a, m a, φ a, v a), u a))
    ((hp.prod (hm.prod (hφ.prod hv))).prod hu)

theorem applyHom_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FVec × FVec => applyHom x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFVec encFVec)))) encFVec := by
  unfold applyHom; polytime

@[fun_prop]
theorem applyHom_polyTime' {p w m : γ → ℕ} {φ v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hφ : ComputableInPolyTime φ enc encFVec)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => applyHom (p a) (w a) (m a) (φ a) (v a)) enc encFVec :=
  applyHom_polyTime.comp (g := fun a => (p a, w a, m a, φ a, v a))
    (hp.prod (hw.prod (hm.prod (hφ.prod hv))))

theorem sliceL_polyTime : ComputableInPolyTime (fun x : FVec × ℕ × ℕ => sliceL x.1 x.2.1 x.2.2)
    (encPair encFVec (encPair encUnary encUnary)) encFVec := by
  unfold sliceL; polytime

@[fun_prop]
theorem sliceL_polyTime' {v : γ → FVec} {o m : γ → ℕ} (hv : ComputableInPolyTime v enc encFVec)
    (ho : ComputableInPolyTime o enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => sliceL (v a) (o a) (m a)) enc encFVec :=
  sliceL_polyTime.comp (g := fun a => (v a, o a, m a)) (hv.prod (ho.prod hm))

theorem sizeS_polyTime : ComputableInPolyTime (fun S : SumPres => 2 * (S.a * S.b * degL S))
    SumPres.enc encUnary := by
  have := sp_a' (enc := SumPres.enc) id'
  have := sp_b' (enc := SumPres.enc) id'
  have := sp_deg' (enc := SumPres.enc) id'
  polytime

theorem offM_polyTime : ComputableInPolyTime (fun x : List SumPres × ℕ => offM x.1 x.2)
    (encPair (encList SumPres.enc) encUnary) encUnary := by
  unfold offM
  have := sizeS_polyTime
  polytime

@[fun_prop]
theorem offM_polyTime' {S : γ → List SumPres} {j : γ → ℕ}
    (hS : ComputableInPolyTime S enc (encList SumPres.enc)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => offM (S a) (j a)) enc encUnary :=
  offM_polyTime.comp (g := fun a => (S a, j a)) (hS.prod hj)

theorem dataPair_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × FVec × FVec × FVec =>
      dataPair x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encFVec (encPair encFVec encFVec))) (encPair encFMat encFMat) := by
  unfold dataPair; polytime

@[fun_prop]
theorem dataPair_polyTime' {p w m o : γ → ℕ} {x z φ : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hx : ComputableInPolyTime x enc encFVec) (hz : ComputableInPolyTime z enc encFVec)
    (hφ : ComputableInPolyTime φ enc encFVec) :
    ComputableInPolyTime (fun a => dataPair (p a) (w a) (m a) (o a) (x a) (z a) (φ a)) enc
      (encPair encFMat encFMat) :=
  dataPair_polyTime.comp (g := fun a => ((p a, w a, m a, o a), x a, z a, φ a))
    ((hp.prod (hw.prod (hm.prod ho))).prod (hx.prod (hz.prod hφ)))

/-- The parameters of `dataS`. -/
abbrev encDataIn : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
    (encList SumPres.enc)))) (encPair (encPair encFVec encFVec) encUnary)

theorem dataS_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
      dataS x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1.1 x.2.1.2 x.2.2)
    encDataIn (encList (encPair encFMat encFMat)) := by
  have hS : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.2.getD x.2.2 defS) encDataIn SumPres.enc := by polytime
  have hp : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.1)
      encDataIn encUnary := by polytime
  have hd : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.1)
      encDataIn (encList encUnary) := by polytime
  have hr : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.2.1)
      encDataIn (encList (encList encFMat)) := by polytime
  have hsm : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.1.2.2.2)
      encDataIn (encList SumPres.enc) := by polytime
  have hj : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.2)
      encDataIn encUnary := by polytime
  have hx : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.1.1)
      encDataIn encFVec := by polytime
  have hz : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ => x.2.1.2)
      encDataIn encFVec := by polytime
  have hm := unary_mul' (unary_mul' (sp_a' hS) (sp_b' hS)) (sp_deg' hS)
  have hw := wN_polyTime' hd
  have hgam : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.1.map (gamL x.1.1 x.1.2.1)) encDataIn (encList encFMat) :=
    mapWithInput hr (gamL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))
  have hract : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List (List FMat) × List SumPres) × (FVec × FVec) × ℕ =>
        x.1.2.2.1.map (ractL x.1.1 (x.1.2.2.2.getD x.2.2 defS))) encDataIn (encList encFMat) :=
    mapWithInput hr (ractL_polyTime' (hp.comp (fst _ _)) (hS.comp (fst _ _)) (snd _ _))
  have hker := homKer_polyTime' hp hw hm hgam hract
  have ho := offM_polyTime' hsm hj
  unfold dataS
  exact mapWithInput hker (dataPair_polyTime' (hp.comp (fst _ _)) (hw.comp (fst _ _))
    (hm.comp (fst _ _)) (ho.comp (fst _ _)) (hx.comp (fst _ _)) (hz.comp (fst _ _)) (snd _ _))

theorem prL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × FMat => prL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) encFMat)) (encList encFMat) := by
  unfold prL; polytime

end Compositional
/-! ### The instance and the algorithm -/

theorem mtcInst_polyTime : ComputableInPolyTime
    (fun q : QTMTInst × ReprRedOut × FVec × FVec => mtcInst q.1 q.2.1 q.2.2.1 q.2.2.2)
    encStepIn MTC.MTCInst.enc := by
  have hJ : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.1)
      encStepIn QTMTInst.enc := by polytime
  have ho : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.1)
      encStepIn ReprRedOut.enc := by polytime
  have hx : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.2.1)
      encStepIn encFVec := by polytime
  have hz : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.2.2)
      encStepIn encFVec := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hr := Deg2.Cl.q_reps' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hsm := m_summands.comp (o_model.comp ho)
  have hw := wN_polyTime' hd
  have hgam : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      q.1.reps.map (gamL q.1.field.p q.1.dims)) encStepIn (encList encFMat) :=
    mapWithInput hr (gamL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))
  have hF := invForms_polyTime.comp (g := fun q : QTMTInst × ReprRedOut × FVec × FVec =>
    (q.1.field.p, wN q.1.dims, q.1.reps.map (gamL q.1.field.p q.1.dims))) (hp.prod (hw.prod hgam))
  have hdat : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      (List.range q.2.1.model.summands.length).flatMap
        (dataS q.1.field.p q.1.dims q.1.reps q.2.1.model.summands q.2.2.1 q.2.2.2)) encStepIn
      (encList (encPair encFMat encFMat)) := by
    refine flatMapWithInput (by polytime) ?_
    exact dataS_polyTime.comp ((((hp.comp (fst _ _)).prod ((hd.comp (fst _ _)).prod
      ((hr.comp (fst _ _)).prod (hsm.comp (fst _ _))))).prod (((hx.comp (fst _ _)).prod
        (hz.comp (fst _ _))).prod (snd _ _))))
  have htup : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      MTC.MTCInst.equivTuple (mtcInst q.1 q.2.1 q.2.2.1 q.2.2.2)) encStepIn
      MTC.MTCInst.encTuple := by
    simp only [mtcInst, MTC.MTCInst.equivTuple, Equiv.coe_fn_mk]
    polytime
  have hs : ComputableInPolyTime MTC.MTCInst.equivTuple.symm MTC.MTCInst.encTuple
      MTC.MTCInst.enc :=
    of_eq fun t => by rw [MTC.MTCInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  convert hs.comp htup using 1
  funext q
  exact (MTC.MTCInst.equivTuple.symm_apply_apply _).symm

theorem fixedAlg_polyTime {alg : MTC.MTCInst → MTC.MatCosetOut}
    (halg : ComputableInPolyTime alg MTC.MTCInst.enc MTC.encMatCosetOut) :
    ComputableInPolyTime (fixedAlg alg) encStepIn Deg2.W3Cl.encAmbOut := by
  have hJ : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.1)
      encStepIn QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  unfold fixedAlg
  refine optionElimWithInput (encB := encPair encFMat (encList encFMat))
    (halg.comp mtcInst_polyTime) (by polytime) ?_
  have hpr := prL_polyTime
  polytime


end GroupIso.W5Cl
