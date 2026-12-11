import GroupIso.MTC.Alg.W6.Frame
import GroupIso.MTC.Alg.ArithPolyTime
import GroupIso.MTC.Leaves.RestrictPolyTime
import GroupIso.MTC.Leaves.SSQGlue

/-!
# The augmented equivalence step of §4.2: polynomial time

`frameAlg quotA cornerA` is polynomial-time when `quotA` and `cornerA` are: the instance `eInst x`
(the tuple `C`, the kernel of `kerMatL`), the corner instance and the read-back `recoverL` are
list computations of polynomial size.
-/

namespace GroupIso.W6MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA
  ComputableInPolyTime

attribute [local fun_prop] kernel_polyTime'

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem diagL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FMat => diagL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair MTC.encField (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold diagL
  fun_prop

@[fun_prop]
theorem diagL_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {A B : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun x => diagL ⟨p x, poly x⟩ (n x) (A x) (B x)) enc encFMat :=
  diagL_polyTime.comp (g := fun x => ((p x, poly x), n x, A x, B x))
    ((hp.prod hpoly).prod (hn.prod (hA.prod hB)))

theorem hatL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat × List FMat =>
      hatL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair MTC.encField (encPair encUnary (encPair (encList encFMat) (encList encFMat))))
    (encList encFMat) := by
  unfold hatL
  fun_prop

@[fun_prop]
theorem hatL_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {As Bs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime As enc (encList encFMat))
    (hB : ComputableInPolyTime Bs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => hatL ⟨p x, poly x⟩ (n x) (As x) (Bs x)) enc (encList encFMat) :=
  hatL_polyTime.comp (g := fun x => ((p x, poly x), n x, As x, Bs x))
    ((hp.prod hpoly).prod (hn.prod (hA.prod hB)))

theorem augT_polyTime : ComputableInPolyTime (fun x : ℕ × List FMat => augT x.1 x.2)
    (encPair encUnary (encList encFMat)) (encList encFMat) := by
  unfold augT
  fun_prop

theorem kerEntry_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × ℕ × ℕ × ℕ => kerEntry ⟨x.1, []⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat (encPair encUnary (encPair encUnary
      encUnary))))) (encList encUnary) := by
  unfold kerEntry
  fun_prop

@[fun_prop]
theorem kerEntry_polyTime' {p n r s col : γ → ℕ} {C : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hC : ComputableInPolyTime C enc encFMat) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hcol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun x => kerEntry ⟨p x, []⟩ (n x) (C x) (r x) (s x) (col x)) enc
      (encList encUnary) :=
  kerEntry_polyTime.comp (g := fun x => (p x, n x, C x, r x, s x, col x))
    (hp.prod (hn.prod (hC.prod (hr.prod (hs.prod hcol)))))

@[fun_prop]
theorem augT_polyTime' {n : γ → ℕ} {Bs : γ → List FMat} (hn : ComputableInPolyTime n enc encUnary)
    (hB : ComputableInPolyTime Bs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => augT (n x) (Bs x)) enc (encList encFMat) :=
  augT_polyTime.comp (g := fun x => (n x, Bs x)) (hn.prod hB)

theorem kerMatL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat => kerMatL ⟨x.1, []⟩ x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) encFMat := by
  unfold kerMatL
  fun_prop

theorem vecToPair_polyTime : ComputableInPolyTime (fun x : ℕ × FVec => vecToPair x.1 x.2)
    (encPair encUnary QTMTInst.encFVec) encFPair := by
  unfold vecToPair
  fun_prop

theorem fBasisL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => fBasisL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair MTC.encField (encPair encUnary (encList encFMat))) (encList encFPair) := by
  unfold fBasisL
  rw [show (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      List.map (vecToPair x.2.1) (kernel ⟨x.1.1, x.1.2⟩ ((augT x.2.1 x.2.2).length * (x.2.1 * x.2.1))
        (x.2.1 * x.2.1 + x.2.1 * x.2.1) (kerMatL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2))) =
      (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      List.map (vecToPair x.2.1) (kernel ⟨x.1.1, x.1.2⟩ ((augT x.2.1 x.2.2).length * (x.2.1 * x.2.1))
        (x.2.1 * x.2.1 + x.2.1 * x.2.1) (kerMatL ⟨x.1.1, []⟩ x.2.1 x.2.2))) from rfl]
  have hK : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      kerMatL ⟨x.1.1, []⟩ x.2.1 x.2.2) (encPair MTC.encField (encPair encUnary (encList encFMat)))
      encFMat :=
    kerMatL_polyTime.comp (g := fun x : (ℕ × List ℕ) × ℕ × List FMat => (x.1.1, x.2.1, x.2.2))
      (by fun_prop)
  have hker := kernel_polyTime' (p := fun x : (ℕ × List ℕ) × ℕ × List FMat => x.1.1)
    (poly := fun x => x.1.2) (n := fun x => (augT x.2.1 x.2.2).length * (x.2.1 * x.2.1))
    (m := fun x => x.2.1 * x.2.1 + x.2.1 * x.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) hK
  exact mapWithInput (f := fun (x : (ℕ × List ℕ) × ℕ × List FMat) v => vecToPair x.2.1 v) hker
    (vecToPair_polyTime.comp (g := fun z : ((ℕ × List ℕ) × ℕ × List FMat) × FVec =>
      (z.1.2.1, z.2)) (by fun_prop))

@[fun_prop]
theorem fBasisL_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {Bs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary)
    (hB : ComputableInPolyTime Bs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => fBasisL ⟨p x, poly x⟩ (n x) (Bs x)) enc (encList encFPair) :=
  fBasisL_polyTime.comp (g := fun x => ((p x, poly x), n x, Bs x))
    ((hp.prod hpoly).prod (hn.prod hB))

theorem recoverL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × List FPair) × FMat =>
      recoverL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2)
    (encPair encFNBs encFMat) encFPair := by
  have h := liftL_polyTime
  unfold recoverL FieldPres.deg
  dsimp only
  exact h.comp (g := fun x : ((ℕ × List ℕ) × ℕ × List FPair) × FMat =>
    (x.1, coeffs ((eqSolve x.1.1.1 (restrictBasis ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2).length
      (spanEqs (x.1.2.1 * (x.1.1.2.length - 1) + x.1.2.1 * (x.1.1.2.length - 1))
        (restrictBasis ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2) x.2)).getD []))) (by fun_prop)

theorem trL_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => trL x.1 x.2)
    (encPair encUnary encFMat) encFMat := by
  unfold trL
  fun_prop

end PolyTime

/-- The forward map of `FormInst`. -/
theorem FormInst.equivTuple_polyTime :
    ComputableInPolyTime FormInst.equivTuple FormInst.enc FormInst.encTuple :=
  ComputableInPolyTime.of_eq fun _ => by rw [FormInst.enc, encOfEquiv_apply]

theorem SSQInst.equivTuple_symm_polyTime : ComputableInPolyTime SSQInst.equivTuple.symm
    (encPair MTC.encField (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFPair) encFPair)))) SSQInst.enc :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [SSQInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem eInst_polyTime : ComputableInPolyTime eInst FormInst.enc SSQInst.enc := by
  have hp : ComputableInPolyTime (fun t : FormInst.Tuple => t.1.1) FormInst.encTuple encUnary :=
    (fst _ _).fst'
  have hpoly : ComputableInPolyTime (fun t : FormInst.Tuple => t.1.2) FormInst.encTuple
      (encList encUnary) := (fst _ _).snd'
  have hn : ComputableInPolyTime (fun t : FormInst.Tuple => t.2.1) FormInst.encTuple encUnary :=
    (snd _ _).fst'
  have hA : ComputableInPolyTime (fun t : FormInst.Tuple => t.2.2.1) FormInst.encTuple
      (encList encFMat) := (snd _ _).snd'.fst'
  have hB : ComputableInPolyTime (fun t : FormInst.Tuple => t.2.2.2.1) FormInst.encTuple
      (encList encFMat) := (snd _ _).snd'.snd'.fst'
  have hN := unary_add' hn hn
  have hH := hatL_polyTime' hp hpoly hn hA hB
  have hFB := fBasisL_polyTime' hp hpoly hN hH
  have hId := idMat_polyTime' (p := fun t : FormInst.Tuple => t.1.1) (poly := fun t => t.1.2)
    hp hpoly hN
  have htup : ComputableInPolyTime (fun t : FormInst.Tuple =>
      ((t.1, t.2.1 + t.2.1, hatL ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1,
        fBasisL ⟨t.1.1, t.1.2⟩ (t.2.1 + t.2.1) (hatL ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1),
        (idMat ⟨t.1.1, t.1.2⟩ (t.2.1 + t.2.1), idMat ⟨t.1.1, t.1.2⟩ (t.2.1 + t.2.1))) :
        SSQInst.Tuple)) FormInst.encTuple
      (encPair MTC.encField (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFPair) encFPair)))) :=
    (fst _ _).prod (hN.prod (hH.prod (hFB.prod (hId.prod hId))))
  have e : eInst = fun x => SSQInst.equivTuple.symm ((fun t : FormInst.Tuple =>
      ((t.1, t.2.1 + t.2.1, hatL ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1,
        fBasisL ⟨t.1.1, t.1.2⟩ (t.2.1 + t.2.1) (hatL ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1),
        (idMat ⟨t.1.1, t.1.2⟩ (t.2.1 + t.2.1), idMat ⟨t.1.1, t.1.2⟩ (t.2.1 + t.2.1))) :
        SSQInst.Tuple)) (FormInst.equivTuple x)) := funext fun _ => rfl
  rw [e]
  exact SSQInst.equivTuple_symm_polyTime.comp (htup.comp FormInst.equivTuple_polyTime)

theorem CornerInst.equivTuple_symm_polyTime : ComputableInPolyTime CornerInst.equivTuple.symm
    (encPair AlgInst.enc (encPair (encList encUnary) (encPair (encList (encList encUnary))
      (encPair (encList (encList QTMTInst.encFMat)) QTMTInst.encFMat)))) CornerInst.enc :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [CornerInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

/-- **The augmented equivalence step is polynomial-time**, for polynomial-time `quotA` and
`cornerA`. -/
theorem frameAlg_polyTime {quotA : AlgInst → AlgInst.QuotOut}
    {cornerA : CornerInst → Option (FMat × FMat)}
    (hq : ComputableInPolyTime quotA AlgInst.enc AlgInst.encQuotOut)
    (hc : ComputableInPolyTime cornerA CornerInst.enc CornerInst.encOut) :
    ComputableInPolyTime (frameAlg quotA cornerA) FormInst.enc
      (encOption (encPair encFMat encFMat)) := by
  have hT := FormInst.equivTuple_polyTime
  have hE := eInst_polyTime
  have hA : ComputableInPolyTime (fun x : FormInst => toAlgInst (eInst x)) FormInst.enc
      AlgInst.enc := toAlgInst_polyTime.comp hE
  have hQ := hq.comp hA
  have hp : ComputableInPolyTime (fun x : FormInst => x.field.p) FormInst.enc encUnary :=
    (fst _ _).fst'.comp hT
  have hpoly : ComputableInPolyTime (fun x : FormInst => x.field.poly) FormInst.enc
      (encList encUnary) := (fst _ _).snd'.comp hT
  have hn : ComputableInPolyTime (fun x : FormInst => x.n) FormInst.enc encUnary :=
    (snd _ _).fst'.comp hT
  have he : ComputableInPolyTime (fun x : FormInst =>
      restrictPair ⟨x.field.p, x.field.poly⟩ (x.n + x.n) (ePairL ⟨x.field.p, x.field.poly⟩ x.n) 0)
      FormInst.enc encFMat := by
    unfold ePairL
    fun_prop
  have hI : ComputableInPolyTime (fun x : FormInst => cornerI x (quotA (toAlgInst (eInst x))))
      FormInst.enc CornerInst.enc := by
    have h := CornerInst.equivTuple_symm_polyTime.comp (g := fun x : FormInst =>
      (toAlgInst (eInst x), (quotA (toAlgInst (eInst x))).1, (quotA (toAlgInst (eInst x))).2.1,
        (quotA (toAlgInst (eInst x))).2.2,
        restrictPair ⟨x.field.p, x.field.poly⟩ (x.n + x.n) (ePairL ⟨x.field.p, x.field.poly⟩ x.n) 0))
      (hA.prod ((fst _ _).comp hQ |>.prod ((snd _ _).fst'.comp hQ |>.prod
        ((snd _ _).snd'.comp hQ |>.prod he))))
    exact h
  have hC := hc.comp hI
  have hbasis : ComputableInPolyTime (fun x : FormInst => (eInst x).basis) FormInst.enc
      (encList encFPair) := by
    have h := (ComputableInPolyTime.of_eq (f := SSQInst.equivTuple) fun y => by
      rw [SSQInst.enc, encOfEquiv_apply] :
      ComputableInPolyTime SSQInst.equivTuple SSQInst.enc
        (encPair MTC.encField (encPair encUnary (encPair (encList encFMat)
          (encPair (encList encFPair) encFPair))))).comp hE
    exact (snd _ _).snd'.snd'.fst'.comp h
  have hout : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => frameOut z.1 z.2)
      (encPair FormInst.enc (encPair encFMat encFMat)) (encPair encFMat encFMat) := by
    have hz1 : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.1)
        (encPair FormInst.enc (encPair encFMat encFMat)) FormInst.enc := fst _ _
    have hz2 : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.2.1)
        (encPair FormInst.enc (encPair encFMat encFMat)) encFMat := (snd _ _).fst'
    have hr := recoverL_polyTime.comp (g := fun z : FormInst × (FMat × FMat) =>
      (((z.1.field.p, z.1.field.poly), z.1.n + z.1.n, (eInst z.1).basis), z.2.1))
      ((((hp.comp hz1).prod (hpoly.comp hz1)).prod
        ((unary_add' (hn.comp hz1) (hn.comp hz1)).prod (hbasis.comp hz1))).prod hz2)
    have h1 := trL_polyTime.comp (g := fun z : FormInst × (FMat × FMat) =>
      (z.1.n, (recoverL ⟨z.1.field.p, z.1.field.poly⟩ (z.1.n + z.1.n) (eInst z.1).basis z.2.1).1))
      ((hn.comp hz1).prod ((fst _ _).comp hr))
    have h2 := trL_polyTime.comp (g := fun z : FormInst × (FMat × FMat) =>
      (z.1.n, (recoverL ⟨z.1.field.p, z.1.field.poly⟩ (z.1.n + z.1.n) (eInst z.1).basis z.2.1).2))
      ((hn.comp hz1).prod ((snd _ _).comp hr))
    exact h1.prod h2
  exact optionMapWithInput (f := fun (x : FormInst) uv => frameOut x uv) hC hout

end GroupIso.W6MTC
