import GroupIso.Deg2.W6Cl.ShiftAlg
import GroupIso.Deg2.W5Cl.FixedPolyTime
import GroupIso.MTC.Alg.ArithPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# The scalar-shift tuples in odd characteristic: polynomial time

Certificates for the list algorithm of `W6Cl/ShiftAlg.lean`. The two folds (`factorSearch` over
the summands, `combineL` over the factors) keep at most `d_i²`, resp. `budget²`, states, each of
polynomial size: vectors of length `mdim` with entries below `p`, and at most `d_i²` vectors of
length `d_i²` with entries below `p`.
-/

namespace GroupIso.W6Cl

open Turing.MultiTapeTM ComputableInPolyTime Deg2.Alg2.FpA GroupIso.Classical GroupIso.W5Cl
  GroupIso.GroupIsoSec.ModAlg

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem matSubP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FMat => matSubP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold matSubP; polytime

@[fun_prop]
theorem matSubP_polyTime' {p d : γ → ℕ} {A B : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun a => matSubP (p a) (d a) (A a) (B a)) enc encFMat :=
  matSubP_polyTime.comp (g := fun a => (p a, d a, A a, B a)) (hp.prod (hd.prod (hA.prod hB)))

theorem matAddP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FMat => matAddP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold matAddP; polytime

@[fun_prop]
theorem matAddP_polyTime' {p d : γ → ℕ} {A B : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun a => matAddP (p a) (d a) (A a) (B a)) enc encFMat :=
  matAddP_polyTime.comp (g := fun a => (p a, d a, A a, B a)) (hp.prod (hd.prod (hA.prod hB)))

theorem isNZv_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => isNZv x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encBool := by
  unfold isNZv; polytime

@[fun_prop]
theorem isNZv_polyTime' {p n : γ → ℕ} {v : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => isNZv (p a) (n a) (v a)) enc encBool :=
  isNZv_polyTime.comp (g := fun a => (p a, n a, v a)) (hp.prod (hn.prod hv))

theorem commEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × ℕ × ℕ => commEnt x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFMat))) (encPair encUnary encUnary))
    encUnary := by
  unfold commEnt; polytime

@[fun_prop]
theorem commEnt_polyTime' {p d row u : γ → ℕ} {Gs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hG : ComputableInPolyTime Gs enc (encList encFMat)) (hr : ComputableInPolyTime row enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun a => commEnt (p a) (d a) (Gs a) (row a) (u a)) enc encUnary :=
  commEnt_polyTime.comp (g := fun a => ((p a, d a, Gs a), row a, u a))
    ((hp.prod (hd.prod hG)).prod (hr.prod hu))

theorem kernel_polyTime' {p n m : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => FpLA.kernel (p x) (n x) (m x) (A x)) enc (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun x => (p x, n x, m x, A x)) (hp.prod (hn.prod (hm.prod hA)))

theorem commVecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat => commVecs x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) (encList encFVec) := by
  have := @kernel_polyTime'
  unfold commVecs commSys; polytime

@[fun_prop]
theorem commVecs_polyTime' {p d : γ → ℕ} {Gs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hG : ComputableInPolyTime Gs enc (encList encFMat)) :
    ComputableInPolyTime (fun a => commVecs (p a) (d a) (Gs a)) enc (encList encFVec) :=
  commVecs_polyTime.comp (g := fun a => (p a, d a, Gs a)) (hp.prod (hd.prod hG))

theorem dcommVecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat => dcommVecs x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) (encList encFVec) := by
  unfold dcommVecs; polytime

@[fun_prop]
theorem dcommVecs_polyTime' {p d : γ → ℕ} {Gs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hG : ComputableInPolyTime Gs enc (encList encFMat)) :
    ComputableInPolyTime (fun a => dcommVecs (p a) (d a) (Gs a)) enc (encList encFVec) :=
  dcommVecs_polyTime.comp (g := fun a => (p a, d a, Gs a)) (hp.prod (hd.prod hG))

theorem thetaPow_polyTime : ComputableInPolyTime thetaPow encUnary encFElt := by
  unfold thetaPow; polytime

@[fun_prop]
theorem thetaPow_polyTime' {t : γ → ℕ} (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => thetaPow (t a)) enc encFElt := thetaPow_polyTime.comp ht

theorem lmulEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × ℕ × FMat) × ℕ × ℕ => lmulEnt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat)))
      (encPair encUnary encUnary)) encUnary := by
  have hp : ComputableInPolyTime (fun x : (ℕ × List ℕ × ℕ × FMat) × ℕ × ℕ => x.1.1)
      (encPair (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat)))
        (encPair encUnary encUnary)) encUnary := by polytime
  have hpoly : ComputableInPolyTime (fun x : (ℕ × List ℕ × ℕ × FMat) × ℕ × ℕ => x.1.2.1)
      (encPair (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat)))
        (encPair encUnary encUnary)) (encList encUnary) := by polytime
  have ha : ComputableInPolyTime (fun x : (ℕ × List ℕ × ℕ × FMat) × ℕ × ℕ =>
      ent x.1.2.2.2 (x.2.1 / x.1.2.2.1) (x.2.2 / x.1.2.2.1))
      (encPair (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat)))
        (encPair encUnary encUnary)) encFElt := by polytime
  have hb : ComputableInPolyTime (fun x : (ℕ × List ℕ × ℕ × FMat) × ℕ × ℕ =>
      thetaPow (x.2.2 % x.1.2.2.1))
      (encPair (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat)))
        (encPair encUnary encUnary)) encFElt := by polytime
  have hm := MTC.Alg.mulE_polyTime' hp hpoly ha hb
  unfold lmulEnt
  polytime

@[fun_prop]
theorem lmulEnt_polyTime' {p f r c : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hf : ComputableInPolyTime f enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => lmulEnt (p a) (poly a) (f a) (A a) (r a) (c a)) enc encUnary :=
  lmulEnt_polyTime.comp (g := fun a => ((p a, poly a, f a, A a), r a, c a))
    ((hp.prod (hpoly.prod (hf.prod hA))).prod (hr.prod hc))

theorem lmulMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × (ℕ × ℕ) × FMat => lmulMat x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair (encPair encUnary encUnary) encFMat))
    encFMat := by
  unfold lmulMat; polytime

@[fun_prop]
theorem lmulMat_polyTime' {p D f : γ → ℕ} {poly : γ → List ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hD : ComputableInPolyTime D enc encUnary) (hf : ComputableInPolyTime f enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => lmulMat (p a) (poly a) (D a) (f a) (A a)) enc encFMat :=
  lmulMat_polyTime.comp (g := fun a => ((p a, poly a), (D a, f a), A a))
    ((hp.prod hpoly).prod ((hD.prod hf).prod hA))

theorem xMat_polyTime : ComputableInPolyTime
    (fun x : FVec × ℕ × ℕ × ℕ × ℕ => xMat x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encFVec (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) encFMat := by
  unfold xMat xEnt; polytime

@[fun_prop]
theorem xMat_polyTime' {x : γ → FVec} {off a b f : γ → ℕ} (hx : ComputableInPolyTime x enc encFVec)
    (ho : ComputableInPolyTime off enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun c => xMat (x c) (off c) (a c) (b c) (f c)) enc encFMat :=
  xMat_polyTime.comp (g := fun c => (x c, off c, a c, b c, f c)) (hx.prod (ho.prod (ha.prod (hb.prod hf))))

theorem scalMat_polyTime : ComputableInPolyTime (fun x : ℕ × FElt => scalMat x.1 x.2)
    (encPair encUnary encFElt) encFMat := by
  unfold scalMat; polytime

@[fun_prop]
theorem scalMat_polyTime' {a : γ → ℕ} {l : γ → FElt} (ha : ComputableInPolyTime a enc encUnary)
    (hl : ComputableInPolyTime l enc encFElt) :
    ComputableInPolyTime (fun c => scalMat (a c) (l c)) enc encFMat :=
  scalMat_polyTime.comp (g := fun c => (a c, l c)) (ha.prod hl)

@[fun_prop] theorem sp_fp' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).field.p) enc encUnary :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.1.1) SumPres.encTup
    encUnary).comp sumPres_tup).comp hS
@[fun_prop] theorem sp_fpoly' {S : γ → SumPres} (hS : ComputableInPolyTime S enc SumPres.enc) :
    ComputableInPolyTime (fun x => (S x).field.poly) enc (encList encUnary) :=
  ((by polytime : ComputableInPolyTime (fun t : SumPres.Tuple => t.1.2) SumPres.encTup
    (encList encUnary)).comp sumPres_tup).comp hS

theorem uMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × SumPres × FMat => uMat x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encUnary encUnary) (encPair SumPres.enc encFMat)) encFMat := by
  have hS : ComputableInPolyTime (fun x : (ℕ × ℕ) × SumPres × FMat => x.2.1)
      (encPair (encPair encUnary encUnary) (encPair SumPres.enc encFMat)) SumPres.enc := by polytime
  have := sp_fp' hS
  have := sp_fpoly' hS
  have := sp_deg' hS
  have := sp_coord₁' hS
  unfold uMat; polytime

@[fun_prop]
theorem uMat_polyTime' {p D : γ → ℕ} {S : γ → SumPres} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hS : ComputableInPolyTime S enc SumPres.enc) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => uMat (p a) (D a) (S a) (A a)) enc encFMat :=
  uMat_polyTime.comp (g := fun a => ((p a, D a), S a, A a)) ((hp.prod hD).prod (hS.prod hA))

theorem trIf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × Bool) × FMat => trIf x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encBool)) encFMat) encFMat := by
  unfold trIf; polytime

@[fun_prop]
theorem trIf_polyTime' {p D : γ → ℕ} {δ : γ → Bool} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hδ : ComputableInPolyTime δ enc encBool) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => trIf (p a) (D a) (δ a) (A a)) enc encFMat :=
  trIf_polyTime.comp (g := fun a => ((p a, D a, δ a), A a)) ((hp.prod (hD.prod hδ)).prod hA)

theorem resid_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × FMat × FMat × FMat => resid x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary encUnary) (encPair encFMat (encPair encFMat encFMat))) encFMat := by
  unfold resid; polytime

@[fun_prop]
theorem resid_polyTime' {p D : γ → ℕ} {U W N : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hU : ComputableInPolyTime U enc encFMat) (hW : ComputableInPolyTime W enc encFMat)
    (hN : ComputableInPolyTime N enc encFMat) :
    ComputableInPolyTime (fun a => resid (p a) (D a) (U a) (W a) (N a)) enc encFMat :=
  resid_polyTime.comp (g := fun a => ((p a, D a), U a, W a, N a))
    ((hp.prod hD).prod (hU.prod (hW.prod hN)))

theorem newB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × FMat × FMat × List FVec => newB x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary encUnary) (encPair encFMat (encPair encFMat (encList encFVec))))
    (encList encFVec) := by
  have := @kernel_polyTime'
  unfold newB solSys; polytime

@[fun_prop]
theorem newB_polyTime' {p D : γ → ℕ} {U W : γ → FMat} {B : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hU : ComputableInPolyTime U enc encFMat) (hW : ComputableInPolyTime W enc encFMat)
    (hB : ComputableInPolyTime B enc (encList encFVec)) :
    ComputableInPolyTime (fun a => newB (p a) (D a) (U a) (W a) (B a)) enc (encList encFVec) :=
  newB_polyTime.comp (g := fun a => ((p a, D a), U a, W a, B a))
    ((hp.prod hD).prod (hU.prod (hW.prod hB)))

theorem embedVec_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × FElt =>
      embedVec x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encUnary (encPair encUnary encUnary)) encFElt)) encFVec := by
  unfold embedVec; polytime

@[fun_prop]
theorem embedVec_polyTime' {p mdim off a b f : γ → ℕ} {l : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime mdim enc encUnary)
    (ho : ComputableInPolyTime off enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hf : ComputableInPolyTime f enc encUnary)
    (hl : ComputableInPolyTime l enc encFElt) :
    ComputableInPolyTime (fun c => embedVec (p c) (mdim c) (off c) (a c) (b c) (f c) (l c)) enc
      encFVec :=
  embedVec_polyTime.comp (g := fun c => ((p c, mdim c, off c), (a c, b c, f c), l c))
    ((hp.prod (hm.prod ho)).prod ((ha.prod (hb.prod hf)).prod hl))

theorem zeroV_polyTime : ComputableInPolyTime zeroV encUnary encFVec := by
  unfold zeroV; polytime

@[fun_prop]
theorem zeroV_polyTime' {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => zeroV (n a)) enc encFVec := zeroV_polyTime.comp hn

theorem candL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => candL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList encFElt) := by
  have := @allVecs_polyTime'
  unfold candL; polytime

@[fun_prop]
theorem candL_polyTime' {p f b : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun a => candL (p a) (f a) (b a)) enc (encList encFElt) :=
  candL_polyTime.comp (g := fun a => (p a, f a, b a)) (hp.prod (hf.prod hb))

theorem mdimS_polyTime : ComputableInPolyTime mdimS (encList SumPres.enc) encUnary := by
  unfold mdimS; polytime

@[fun_prop]
theorem mdimS_polyTime' {S : γ → List SumPres} (hS : ComputableInPolyTime S enc (encList SumPres.enc)) :
    ComputableInPolyTime (fun a => mdimS (S a)) enc encUnary := mdimS_polyTime.comp hS

theorem relHit_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FVec × ℕ × ℕ => relHit x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encFVec) (encPair encUnary encUnary))) encBool := by
  unfold relHit; polytime

@[fun_prop]
theorem relHit_polyTime' {p off sz : γ → ℕ} {rel : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime rel enc (encList encFVec))
    (ho : ComputableInPolyTime off enc encUnary) (hs : ComputableInPolyTime sz enc encUnary) :
    ComputableInPolyTime (fun a => relHit (p a) (rel a) (off a) (sz a)) enc encBool :=
  relHit_polyTime.comp (g := fun a => (p a, rel a, off a, sz a)) (hp.prod (hr.prod (ho.prod hs)))

theorem activeS_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FVec × List SumPres × ℕ => activeS x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc) encUnary)))
    encBool := by
  have hS : ComputableInPolyTime (fun x : ℕ × List FVec × List SumPres × ℕ =>
      x.2.2.1.getD x.2.2.2 defS)
      (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc) encUnary)))
      SumPres.enc := by polytime
  have hsm : ComputableInPolyTime (fun x : ℕ × List FVec × List SumPres × ℕ => x.2.2.1)
      (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc) encUnary)))
      (encList SumPres.enc) := by polytime
  have hj : ComputableInPolyTime (fun x : ℕ × List FVec × List SumPres × ℕ => x.2.2.2)
      (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc) encUnary)))
      encUnary := by polytime
  have hp : ComputableInPolyTime (fun x : ℕ × List FVec × List SumPres × ℕ => x.1)
      (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc) encUnary)))
      encUnary := by polytime
  have hr : ComputableInPolyTime (fun x : ℕ × List FVec × List SumPres × ℕ => x.2.1)
      (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc) encUnary)))
      (encList encFVec) := by polytime
  exact relHit_polyTime' hp hr (offM_polyTime' hsm hj)
    (unary_mul' (unary_mul' (sp_a' hS) (sp_b' hS)) (sp_deg' hS))

@[fun_prop]
theorem activeS_polyTime' {p j : γ → ℕ} {rel : γ → List FVec} {S : γ → List SumPres}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime rel enc (encList encFVec))
    (hS : ComputableInPolyTime S enc (encList SumPres.enc)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => activeS (p a) (rel a) (S a) (j a)) enc encBool :=
  activeS_polyTime.comp (g := fun a => (p a, rel a, S a, j a)) (hp.prod (hr.prod (hS.prod hj)))

theorem isJob_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FVec × List SumPres × ℕ × ℕ => isJob x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc)
      (encPair encUnary encUnary)))) encBool := by
  have hS : ComputableInPolyTime (fun x : ℕ × List FVec × List SumPres × ℕ × ℕ =>
      x.2.2.1.getD x.2.2.2.2 defS)
      (encPair encUnary (encPair (encList encFVec) (encPair (encList SumPres.enc)
        (encPair encUnary encUnary)))) SumPres.enc := by polytime
  have := sp_src₁' hS
  have := activeS_polyTime
  unfold isJob; polytime

@[fun_prop]
theorem isJob_polyTime' {p i j : γ → ℕ} {rel : γ → List FVec} {S : γ → List SumPres}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime rel enc (encList encFVec))
    (hS : ComputableInPolyTime S enc (encList SumPres.enc)) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => isJob (p a) (rel a) (S a) (i a) (j a)) enc encBool :=
  isJob_polyTime.comp (g := fun a => (p a, rel a, S a, i a, j a))
    (hp.prod (hr.prod (hS.prod (hi.prod hj))))

theorem candsS_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × ℕ =>
      candsS x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encList SumPres.enc) encUnary)) (encList (encPair encFVec encFMat)) := by
  have hS : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × List SumPres × ℕ =>
      x.2.1.getD x.2.2 defS)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair (encList SumPres.enc) encUnary)) SumPres.enc := by polytime
  have := sp_a' hS
  have := sp_b' hS
  have := sp_deg' hS
  have := sp_src₁' hS
  unfold candsS; polytime

@[fun_prop]
theorem candsS_polyTime' {p D md b j : γ → ℕ} {S : γ → List SumPres}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hm : ComputableInPolyTime md enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hS : ComputableInPolyTime S enc (encList SumPres.enc)) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => candsS (p a) (D a) (md a) (b a) (S a) (j a)) enc
      (encList (encPair encFVec encFMat)) :=
  candsS_polyTime.comp (g := fun a => ((p a, D a, md a, b a), S a, j a))
    ((hp.prod (hD.prod (hm.prod hb))).prod (hS.prod hj))

/-- The encoding of the states of the factor search. -/
abbrev encSt : List (FVec × List FVec) ↪ List Bool := encList (encPair encFVec (encList encFVec))

theorem pickS_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × FVec × FVec × List FVec => pickS x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFVec (encPair encFVec
      (encList encFVec)))) encSt := by
  have hc : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × FVec × FVec × List FVec =>
      x.2.2.2.any (isNZv x.1.1 (x.1.2.1 * x.1.2.1)))
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFVec (encPair encFVec
        (encList encFVec)))) encBool := by polytime
  unfold pickS
  exact ComputableInPolyTime.ite hc (by polytime) (by polytime)

@[fun_prop]
theorem pickS_polyTime' {p D md : γ → ℕ} {c e : γ → FVec} {nb : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hm : ComputableInPolyTime md enc encUnary) (hc : ComputableInPolyTime c enc encFVec)
    (he : ComputableInPolyTime e enc encFVec) (hn : ComputableInPolyTime nb enc (encList encFVec)) :
    ComputableInPolyTime (fun a => pickS (p a) (D a) (md a) (c a) (e a) (nb a)) enc encSt :=
  pickS_polyTime.comp (g := fun a => ((p a, D a, md a), c a, e a, nb a))
    ((hp.prod (hD.prod hm)).prod (hc.prod (he.prod hn)))

theorem stepS_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × ℕ × ℕ) × FMat × FMat × List (FVec × FMat)) × List (FVec × List FVec) =>
      stepS x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encFMat (encPair encFMat (encList (encPair encFVec encFMat))))) encSt) encSt := by
  unfold stepS; polytime

@[fun_prop]
theorem stepS_polyTime' {p D md cap : γ → ℕ} {U W : γ → FMat} {cs : γ → List (FVec × FMat)}
    {st : γ → List (FVec × List FVec)}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hm : ComputableInPolyTime md enc encUnary) (hc : ComputableInPolyTime cap enc encUnary)
    (hU : ComputableInPolyTime U enc encFMat) (hW : ComputableInPolyTime W enc encFMat)
    (hcs : ComputableInPolyTime cs enc (encList (encPair encFVec encFMat)))
    (hst : ComputableInPolyTime st enc encSt) :
    ComputableInPolyTime (fun a => stepS (p a) (D a) (md a) (cap a) (U a) (W a) (cs a) (st a)) enc
      encSt :=
  stepS_polyTime.comp (g := fun a => (((p a, D a, md a, cap a), U a, W a, cs a), st a))
    (((hp.prod (hD.prod (hm.prod hc))).prod (hU.prod (hW.prod hcs))).prod hst)

end Compositional

/-! ### Sizes of the states -/

/-- A vector of length `n` with entries `[c]`, `c ≤ p`. -/
def GoodV (p n : ℕ) (v : FVec) : Prop := v.length = n ∧ ∀ e ∈ v, ∃ c ≤ p, e = [c]

theorem goodV_map_range (p n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k ≤ p) :
    GoodV p n ((List.range n).map fun k => [f k]) := by
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  exact ⟨f k, hf k, rfl⟩

theorem goodV_zeroV (p n : ℕ) : GoodV p n (zeroV n) := goodV_map_range p n (fun _ => 0) fun _ => by omega

theorem goodV_vecAddP (p n : ℕ) (u v : FVec) : GoodV p n (vecAddP p n u v) :=
  goodV_map_range p n _ fun _ => md_le _ _

theorem foldl_le_of_step {β : Type*} (f : ℕ → β → ℕ) (B : ℕ) (hf : ∀ a b, f a b ≤ B) :
    ∀ (l : List β) (init : ℕ), init ≤ B → l.foldl f init ≤ B := by
  intro l
  induction l with
  | nil => intro init h; exact h
  | cons b l ih => intro init _; exact ih _ (hf _ _)

theorem mod_max_le (x p : ℕ) : x % max p 1 ≤ p := by
  have := Nat.mod_lt x (lt_of_lt_of_le Nat.zero_lt_one (le_max_right p 1))
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp at this ⊢; omega
  · rw [max_eq_left hp] at this ⊢; omega

theorem goodV_combo (p N : ℕ) (c : FVec) (vs : List FVec) : GoodV p N (combo p N c vs) := by
  refine goodV_map_range p N _ fun k => ?_
  unfold dotRow
  exact foldl_le_of_step _ p (fun _ _ => mod_max_le _ _) _ 0 (Nat.zero_le _)

theorem goodV_of_wf {p n : ℕ} {v : FVec} (h : WellFormedVec p 1 n v) : GoodV p n v := by
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨hl, ha⟩ := h.2 e he
  match e, hl with
  | [c], _ => exact ⟨c, (ha c (by simp)).le, rfl⟩

theorem length_kernel_le' (p n m : ℕ) (A : FMat) : (FpLA.kernel p n m A).length ≤ m := by
  have key : ∀ (vs : List (List ℕ)) (st : FpLA.Basis × List (List ℕ)),
      (vs.foldl (FpLA.elimStep p n) st).2.length ≤ st.2.length + vs.length := by
    intro vs
    induction vs with
    | nil => intro st; simp
    | cons v vs ih =>
      intro st
      simp only [List.foldl_cons, List.length_cons]
      refine (ih _).trans ?_
      unfold FpLA.elimStep
      dsimp only
      split_ifs
      · simp
      · simp only [List.length_append, List.length_singleton]; omega
  have := key ((List.range m).map (FpLA.augCol p n m A)) ([], [])
  simpa [FpLA.kernel, FpLA.elimCols, FpLA.elim] using this

theorem length_encFVec_good {p n : ℕ} {v : FVec} (h : GoodV p n v) :
    (encFVec v).length ≤ n * (2 * (2 * p + 1) + 1) := by
  refine (length_encList_le _ _ (b := 2 * p + 1) fun e he => ?_).trans (by rw [h.1])
  obtain ⟨c, hc, rfl⟩ := h.2 e he
  simp only [encFElt, encList_cons, encList_nil, List.length_append, length_frame,
    encUnary_apply, List.length_replicate, List.length_nil]
  omega

theorem goodV_normVecP (p n : ℕ) (v : FVec) : GoodV p n (normVecP p n v) :=
  goodV_map_range p n _ fun _ => md_le _ _

/-- The states of the factor search. -/
def GoodSt (p n D : ℕ) (st : List (FVec × List FVec)) : Prop :=
  st.length ≤ max (D * D) 1 ∧ ∀ s ∈ st, GoodV p n s.1 ∧ s.2.length ≤ D * D ∧
    ∀ w ∈ s.2, GoodV p (D * D) w

theorem newB_good (p D : ℕ) (U W : FMat) (B : List FVec) :
    (newB p D U W B).length ≤ B.length ∧ ∀ w ∈ newB p D U W B, GoodV p (D * D) w := by
  refine ⟨?_, fun w hw => ?_⟩
  · unfold newB; rw [List.length_map]; exact length_kernel_le' _ _ _ _
  · unfold newB at hw
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hw
    exact goodV_combo _ _ _ _

theorem stepS_good (p D md : ℕ) (U W : FMat) (cs : List (FVec × FMat))
    (st : List (FVec × List FVec)) (hst : ∀ s ∈ st, s.2.length ≤ D * D) :
    GoodSt p md D (stepS p D md (D * D) U W cs st) := by
  refine ⟨(List.length_take_le _ _).trans (le_max_left _ _), fun s hs => ?_⟩
  obtain ⟨s', hs', hs⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hs)
  obtain ⟨q, -, hs⟩ := List.mem_flatMap.1 hs
  unfold pickS at hs
  split_ifs at hs
  · rcases List.mem_singleton.1 hs with rfl
    obtain ⟨h1, h2⟩ := newB_good p D U (matAddP p D W q.2) s'.2
    exact ⟨goodV_vecAddP _ _ _ _, h1.trans (hst s' hs'), h2⟩
  · simp at hs

theorem searchStep_good (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (i : ℕ) (st : List (FVec × List FVec)) (j : ℕ)
    (hst : GoodSt J.field.p (mdimS summ) (dN J.dims i) st) :
    GoodSt J.field.p (mdimS summ) (dN J.dims i) (searchStep J summ rel x y i st j) := by
  unfold searchStep
  split_ifs
  · exact stepS_good _ _ _ _ _ _ _ fun s hs => (hst.2 s hs).2.1
  · exact hst

theorem factorSearch_good (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (i : ℕ) (l : List ℕ) :
    GoodSt J.field.p (mdimS summ) (dN J.dims i) (l.foldl (searchStep J summ rel x y i)
      [(zeroV (mdimS summ), (dcommVecs J.field.p (dN J.dims i) (J.reps.map fun gk => gk.getD i [])).map
        (normVecP J.field.p (dN J.dims i * dN J.dims i)))]) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun s hs => ?_⟩
    rcases List.mem_singleton.1 hs with rfl
    refine ⟨goodV_zeroV _ _, ?_, fun w hw => ?_⟩
    · rw [List.length_map]; exact length_kernel_le' _ _ _ _
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
      exact goodV_normVecP _ _ _
  | append_singleton l j ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact searchStep_good _ _ _ _ _ _ _ _ ih

/-- The size bound of the states of the factor search. -/
def stBound (p n D : ℕ) : ℕ :=
  max (D * D) 1 * (2 * (2 * (n * (2 * (2 * p + 1) + 1)) + 1 +
    D * D * (2 * (D * D * (2 * (2 * p + 1) + 1)) + 1)) + 1)

theorem length_encSt_good {p n D : ℕ} {st : List (FVec × List FVec)} (h : GoodSt p n D st) :
    (encSt st).length ≤ stBound p n D := by
  unfold stBound
  refine (length_encList_le _ _ (b := 2 * (n * (2 * (2 * p + 1) + 1)) + 1 +
    D * D * (2 * (D * D * (2 * (2 * p + 1) + 1)) + 1)) fun s hs => ?_).trans
      (Nat.mul_le_mul_right _ h.1)
  obtain ⟨h1, h2, h3⟩ := h.2 s hs
  rw [length_encPair]
  have e1 := length_encFVec_good h1
  have e2 : (encList encFVec s.2).length ≤ D * D * (2 * (D * D * (2 * (2 * p + 1) + 1)) + 1) :=
    (length_encList_le _ _ (b := D * D * (2 * (2 * p + 1) + 1)) fun w hw =>
      length_encFVec_good (h3 w hw)).trans (Nat.mul_le_mul_right _ h2)
  omega

/-! ### The factor search -/

/-- The parameters of the factor search. -/
noncomputable abbrev encFS : (QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ↪ List Bool :=
  encPair QTMTInst.enc (encPair (encList SumPres.enc) (encPair (encList encFVec)
    (encPair encFVec (encPair encFVec encUnary))))

theorem searchStep_polyTime : ComputableInPolyTime
    (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
        List (FVec × List FVec)) × ℕ =>
      searchStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2 q.1.2 q.2)
    (encPair (encPair encFS encSt) encUnary) encSt := by
  have hJ : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
      List (FVec × List FVec)) × ℕ => q.1.1.1) (encPair (encPair encFS encSt) encUnary)
      QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hS : ComputableInPolyTime (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
      List (FVec × List FVec)) × ℕ => q.1.1.2.1.getD q.2 defS)
      (encPair (encPair encFS encSt) encUnary) SumPres.enc := by polytime
  have := sp_a' hS
  have := sp_b' hS
  have := sp_deg' hS
  have := sp_src₁' hS
  unfold searchStep
  refine ComputableInPolyTime.ite (by polytime) ?_ (by polytime)
  polytime

theorem factorSearch_polyTime : ComputableInPolyTime
    (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      factorSearch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encFS (encList encFVec) := by
  have hJ : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.1) encFS QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hr := Deg2.Cl.q_reps' hJ
  have hsm : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.2.1) encFS (encList SumPres.enc) := by polytime
  have hi : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.2.2.2.2.2) encFS encUnary := by polytime
  have hn := mdimS_polyTime' hsm
  have hD := dN_polyTime' hd hi
  have hgens : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      x.1.reps.map fun gk => gk.getD x.2.2.2.2.2 []) encFS (encList encFMat) :=
    mapWithInput hr (by polytime)
  have hinit : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
      [(zeroV (mdimS x.2.1), (dcommVecs x.1.field.p (dN x.1.dims x.2.2.2.2.2)
        (x.1.reps.map fun gk => gk.getD x.2.2.2.2.2 [])).map
          (normVecP x.1.field.p (dN x.1.dims x.2.2.2.2.2 * dN x.1.dims x.2.2.2.2.2)))])
      encFS encSt := by
    have h1 := dcommVecs_polyTime' hp hD hgens
    have h2 : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
        (dcommVecs x.1.field.p (dN x.1.dims x.2.2.2.2.2)
          (x.1.reps.map fun gk => gk.getD x.2.2.2.2.2 [])).map
            (normVecP x.1.field.p (dN x.1.dims x.2.2.2.2.2 * dN x.1.dims x.2.2.2.2.2)))
        encFS (encList encFVec) :=
      mapWithInput h1 (normVecP_polyTime' (hp.comp (fst _ _))
        (unary_mul' (hD.comp (fst _ _)) (hD.comp (fst _ _))) (snd _ _))
    polytime
  have hstep : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ) ×
          List (FVec × List FVec)) × ℕ =>
        (fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ)
            (st : List (FVec × List FVec)) (j : ℕ) =>
          searchStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2.1 par.2.2.2.2.2 st j)
          q.1.1 q.1.2 q.2) (encPair (encPair encFS encSt) encUnary) encSt := searchStep_polyTime
  have hlist : ComputableInPolyTime
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ => List.range x.2.1.length)
      encFS (encList encUnary) := by polytime
  have hB : PolyBounded (fun x => (encFS x).length)
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ =>
        stBound x.1.field.p (mdimS x.2.1) (dN x.1.dims x.2.2.2.2.2)) := by
    unfold stBound
    growth_poly
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ => x)
    (step := fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec × ℕ)
      (st : List (FVec × List FVec)) (j : ℕ) =>
        searchStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2.1 par.2.2.2.2.2 st j) id' hlist hinit
    hstep hB fun x k _ => length_encSt_good (factorSearch_good _ _ _ _ _ _ _)
  have hmap : ComputableInPolyTime (fun st : List (FVec × List FVec) => st.map Prod.fst) encSt
      (encList encFVec) := by polytime
  unfold factorSearch
  exact hmap.comp hfold

/-! ### The forced shifts -/

theorem forcedL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × FVec × FVec => forcedL x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFVec encFVec)) encFElt := by
  unfold forcedL; polytime

/-- The parameters of `trivVec`. -/
abbrev encTV : (ℕ × List SumPres × List FVec × FVec × FVec) ↪ List Bool :=
  encPair encUnary (encPair (encList SumPres.enc) (encPair (encList encFVec) (encPair encFVec encFVec)))

theorem trivStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      trivStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2 q.2)
    (encPair (encPair encTV encFVec) encUnary) encFVec := by
  have hS : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      q.1.1.2.1.getD q.2 defS) (encPair (encPair encTV encFVec) encUnary) SumPres.enc := by polytime
  have := sp_a' hS
  have := sp_b' hS
  have := sp_deg' hS
  have := sp_src₁' hS
  have hf : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      forcedL q.1.1.1 (offM q.1.1.2.1 q.2) (degL (q.1.1.2.1.getD q.2 defS)) q.1.1.2.2.2.1 q.1.1.2.2.2.2)
      (encPair (encPair encTV encFVec) encUnary) encFElt := by
    refine forcedL_polyTime.comp (g := fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      ((q.1.1.1, offM q.1.1.2.1 q.2,
      degL (q.1.1.2.1.getD q.2 defS)), q.1.1.2.2.2.1, q.1.1.2.2.2.2)) ?_
    polytime
  have hact : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      activeS q.1.1.1 q.1.1.2.2.1 q.1.1.2.1 q.2) (encPair (encPair encTV encFVec) encUnary) encBool :=
    activeS_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
  have hsome : ComputableInPolyTime (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
      (q.1.1.2.1.getD q.2 defS).src₁.isSome) (encPair (encPair encTV encFVec) encUnary) encBool := by
    polytime
  unfold trivStep
  refine ComputableInPolyTime.ite hact (ComputableInPolyTime.ite hsome (by polytime) ?_) (by polytime)
  polytime

theorem goodV_trivVec (p : ℕ) (summ : List SumPres) (rel : List FVec) (x y : FVec) :
    GoodV p (mdimS summ) (trivVec p summ rel x y) := by
  unfold trivVec
  suffices h : ∀ (l : List ℕ) (acc : FVec), GoodV p (mdimS summ) acc →
      GoodV p (mdimS summ) (l.foldl (trivStep p summ rel x y) acc) from
    h _ _ (goodV_zeroV _ _)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons j l ih =>
    intro acc h
    refine ih _ ?_
    unfold trivStep
    split_ifs
    · exact h
    · exact goodV_vecAddP _ _ _ _
    · exact h

theorem trivVec_polyTime : ComputableInPolyTime
    (fun x : ℕ × List SumPres × List FVec × FVec × FVec =>
      trivVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encTV encFVec := by
  have hsm : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × FVec × FVec => x.2.1)
      encTV (encList SumPres.enc) := by polytime
  have hn := mdimS_polyTime' hsm
  have hp : ComputableInPolyTime (fun x : ℕ × List SumPres × List FVec × FVec × FVec => x.1)
      encTV encUnary := by polytime
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List SumPres × List FVec × FVec × FVec) × FVec) × ℕ =>
        (fun (par : ℕ × List SumPres × List FVec × FVec × FVec) (acc : FVec) (j : ℕ) =>
          trivStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc j) q.1.1 q.1.2 q.2)
      (encPair (encPair encTV encFVec) encUnary) encFVec := trivStep_polyTime
  have hB : PolyBounded (fun x => (encTV x).length)
      (fun x : ℕ × List SumPres × List FVec × FVec × FVec =>
        mdimS x.2.1 * (2 * (2 * x.1 + 1) + 1)) := by growth_poly
  unfold trivVec
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (par := fun x : ℕ × List SumPres × List FVec × FVec × FVec => x)
    (step := fun (par : ℕ × List SumPres × List FVec × FVec × FVec) (acc : FVec) (j : ℕ) =>
      trivStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc j)
    id' (by polytime) (zeroV_polyTime' hn) hstep hB fun x acc j _ => by
      unfold trivStep
      split_ifs
      · exact Nat.le_add_right _ _
      · exact (length_encFVec_good (goodV_vecAddP _ _ _ _)).trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _

/-! ### The combinations -/

/-- The parameters of `combineL`. -/
noncomputable abbrev encCL : (QTMTInst × List SumPres × List FVec × FVec × FVec) ↪ List Bool :=
  encPair QTMTInst.enc (encPair (encList SumPres.enc) (encPair (encList encFVec)
    (encPair encFVec encFVec)))

theorem combStep_polyTime : ComputableInPolyTime
    (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
      combStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2 q.2)
    (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := by
  have hJ : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ => q.1.1.1)
      (encPair (encPair encCL (encList encFVec)) encUnary) QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hsm : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ => q.1.1.2.1)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList SumPres.enc) := by polytime
  have hn := mdimS_polyTime' hsm
  have hfs : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
        factorSearch q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.2)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) :=
    factorSearch_polyTime.comp (g := fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) ×
      List FVec) × ℕ => (q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2.1, q.1.1.2.2.2.2, q.2))
      (by polytime)
  have hacc : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ => q.1.2)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := by polytime
  have hflat : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
        q.1.2.flatMap fun u => (factorSearch q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
          q.1.1.2.2.2.2 q.2).map (vecAddP q.1.1.1.field.p (mdimS q.1.1.2.1) u))
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := by
    refine flatMapWithInput hacc ?_
    refine mapWithInput (hfs.comp (fst _ _)) ?_
    exact vecAddP_polyTime' ((hp.comp (fst _ _)).comp (fst _ _)) ((hn.comp (fst _ _)).comp (fst _ _))
      ((snd _ _).comp (fst _ _)) (snd _ _)
  unfold combStep
  polytime

/-- The states of `combineL`. -/
def GoodCL (p n b : ℕ) (acc : List FVec) : Prop :=
  acc.length ≤ max (b * b) 1 ∧ ∀ u ∈ acc, GoodV p n u

theorem combineL_good (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (l : List ℕ) : GoodCL J.field.p (mdimS summ) J.budget
      (l.foldl (combStep J summ rel x y) [trivVec J.field.p summ rel x y]) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun u hu => ?_⟩
    rcases List.mem_singleton.1 hu with rfl
    exact goodV_trivVec _ _ _ _ _
  | append_singleton l i ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨(List.length_take_le _ _).trans (le_max_left _ _), fun u hu => ?_⟩
    obtain ⟨u', -, hu⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hu)
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
    exact goodV_vecAddP _ _ _ _

theorem combineL_polyTime : ComputableInPolyTime
    (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
      combineL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encCL (encList encFVec) := by
  have hJ : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => x.1)
      encCL QTMTInst.enc := by polytime
  have hp := Deg2.Cl.q_p' hJ
  have hd := Deg2.Cl.q_dims' hJ
  have hb := Deg2.Cl.q_budget' hJ
  have hsm : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => x.2.1)
      encCL (encList SumPres.enc) := by polytime
  have hn := mdimS_polyTime' hsm
  have hinit : ComputableInPolyTime (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
      [trivVec x.1.field.p x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2]) encCL (encList encFVec) := by
    have := trivVec_polyTime.comp (g := fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
      (x.1.field.p, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by polytime)
    polytime
  have hstep : ComputableInPolyTime
      (fun q : ((QTMTInst × List SumPres × List FVec × FVec × FVec) × List FVec) × ℕ =>
        (fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec) (acc : List FVec) (i : ℕ) =>
          combStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc i) q.1.1 q.1.2 q.2)
      (encPair (encPair encCL (encList encFVec)) encUnary) (encList encFVec) := combStep_polyTime
  have hlist : ComputableInPolyTime
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => List.range x.1.dims.length)
      encCL (encList encUnary) := by polytime
  have hB : PolyBounded (fun x => (encCL x).length)
      (fun x : QTMTInst × List SumPres × List FVec × FVec × FVec =>
        max (x.1.budget * x.1.budget) 1 *
          (2 * (mdimS x.2.1 * (2 * (2 * x.1.field.p + 1) + 1)) + 1)) := by growth_poly
  unfold combineL
  exact ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : QTMTInst × List SumPres × List FVec × FVec × FVec => x)
    (step := fun (par : QTMTInst × List SumPres × List FVec × FVec × FVec) (acc : List FVec)
      (i : ℕ) => combStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc i)
    id' hlist hinit hstep hB fun x k _ => by
      have h := combineL_good x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ((List.range x.1.dims.length).take k)
      exact (length_encList_le _ _ (b := mdimS x.2.1 * (2 * (2 * x.1.field.p + 1) + 1))
        fun u hu => length_encFVec_good (h.2 u hu)).trans (Nat.mul_le_mul_right _ h.1)

/-! ### The algorithm -/

theorem shiftAlg_polyTime : ComputableInPolyTime shiftAlg W5Cl.encStepIn
    (encList QTMTInst.encFVec) := by
  have hJ : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.1)
      encStepIn QTMTInst.enc := by polytime
  have ho : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec => q.2.1)
      encStepIn ReprRedOut.enc := by polytime
  have hsm := m_summands.comp (o_model.comp ho)
  have hrel : ComputableInPolyTime (fun q : QTMTInst × ReprRedOut × FVec × FVec =>
      q.2.1.model.rel) encStepIn (encList encFVec) :=
    ((by polytime : ComputableInPolyTime (fun t : List SumPres × List FVec => t.2)
      (encPair (encList SumPres.enc) (encList QTMTInst.encFVec)) (encList encFVec)).comp
        (of_eq (f := fun M : ModelPres => (M.summands, M.rel)) fun _ => rfl)).comp (o_model.comp ho)
  have hp := Deg2.Cl.q_p' hJ
  have hn := mdimS_polyTime' hsm
  have hc := combineL_polyTime.comp (g := fun q : QTMTInst × ReprRedOut × FVec × FVec =>
    (q.1, q.2.1.model.summands, q.2.1.model.rel, q.2.2.1, q.2.2.2)) (by polytime)
  unfold shiftAlg
  refine filterWithInput hc ?_
  exact FpLA.memSpan_polyTime.comp (g := fun q : (QTMTInst × ReprRedOut × FVec × FVec) × FVec =>
    (q.1.1.field.p, mdimS q.1.2.1.model.summands, q.1.2.1.model.rel, q.2))
    ((hp.comp (fst _ _)).prod ((hn.comp (fst _ _)).prod ((hrel.comp (fst _ _)).prod (snd _ _))))

end GroupIso.W6Cl
