import GroupIso.Classical.Alg.Characters
import GroupIso.Classical.Alg.DetPolyTime

/-!
# The characters of the classical groups: polynomial time

`charAlg` (`Characters.lean`) runs in time polynomial in the encoded instance (`CharInst.enc`,
all numbers in unary). The two loops of the square test, `powE` (`k ≤ p` multiplications) and
`frobProdE` (`deg` steps), keep their states in normal form, so their states are bounded
uniformly and the fold rule `foldlWith_of_bounded_growth` applies; everything else is a
composition of certified routines.
-/

namespace GroupIso.Classical.Alg

open Turing.MultiTapeTM GroupIso.FqLA GroupIso.MTC.Alg ComputableInPolyTime

attribute [local fun_prop] GroupIso.FqLA.memSpan_polyTime' GroupIso.FqLA.cols_polyTime
  GroupIso.FqLA.rank_polyTime'

/-! ### Powers -/

/-- The step of `powE` with its parameters `(field, a)` as one argument. -/
def powStepP (par : (ℕ × List ℕ) × FElt) (acc : FElt) (_ : ℕ) : FElt :=
  mulE ⟨par.1.1, par.1.2⟩ acc par.2

theorem powStepP_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × FElt) × FElt) × ℕ => powStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encField encFElt) encFElt) encUnary) encFElt := by
  unfold powStepP
  polytime

theorem powE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt × ℕ => powE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encFElt encUnary)) encFElt := by
  let enc := encPair encField (encPair encFElt encUnary)
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => (x.1, x.2.1)) enc
      (encPair encField encFElt) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => List.range x.2.2) enc
      (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ => rd ⟨x.1.1, x.1.2⟩ [1])
      enc encFElt := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × FElt × ℕ => (enc x).length)
      (fun x => eltBound ⟨x.1.1, x.1.2⟩) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × ℕ =>
        eltBound ⟨x.1.1, x.1.2⟩) enc encUnary := by
      unfold eltBound
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encFElt) (encP := encPair encField encFElt) hpar hlist hinit powStepP_polyTime
    hgrowth fun x state s _ =>
      (length_encFElt_mulE ⟨x.1.1, x.1.2⟩ state x.2.1).trans (Nat.le_add_left _ _)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem powE_polyTime' {a : α → FElt} {k : α → ℕ} (ha : ComputableInPolyTime a encIn encFElt)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => powE ⟨p x, poly x⟩ (a x) (k x)) encIn encFElt :=
  powE_polyTime.comp (g := fun x => ((p x, poly x), a x, k x)) ((hp.prod hpoly).prod (ha.prod hk))

end Compositional

theorem powE_eq_rd (F : FieldPres) (a : FElt) (k : ℕ) : ∃ e, powE F a k = rd F e := by
  rw [powE]
  induction (List.range k) using List.reverseRecOn with
  | nil => exact ⟨_, rfl⟩
  | append_singleton l c _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact mulE_eq_rd F _ _

/-! ### The Frobenius product -/

/-- `frobStep` with the field as an argument. -/
def frobStepP (par : ℕ × List ℕ) (st : FElt × FElt) (s : ℕ) : FElt × FElt :=
  frobStep ⟨par.1, par.2⟩ st s

theorem frobStepP_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ) × FElt × FElt) × ℕ => frobStepP q.1.1 q.1.2 q.2)
    (encPair (encPair encField (encPair encFElt encFElt)) encUnary) (encPair encFElt encFElt) := by
  unfold frobStepP frobStep
  polytime

theorem frobProdE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => frobProdE ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encFElt) encFElt := by
  let enc := encPair encField encFElt
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => x.1) enc encField := by
    polytime
  have hlist : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × FElt => List.range (FieldPres.deg ⟨x.1.1, x.1.2⟩)) enc
      (encList encUnary) := by
    unfold FieldPres.deg
    polytime
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × FElt => (rd ⟨x.1.1, x.1.2⟩ [1], rd ⟨x.1.1, x.1.2⟩ x.2))
      enc (encPair encFElt encFElt) := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × FElt => (enc x).length)
      (fun x => 2 * eltBound ⟨x.1.1, x.1.2⟩ + 1 + eltBound ⟨x.1.1, x.1.2⟩) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt =>
        2 * eltBound ⟨x.1.1, x.1.2⟩ + 1 + eltBound ⟨x.1.1, x.1.2⟩) enc encUnary := by
      unfold eltBound
      polytime
    exact h1.polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encFElt encFElt) (encP := encField) hpar hlist hinit frobStepP_polyTime
    hgrowth fun x state s _ => by
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [length_encPair]
      have h1 := length_encFElt_mulE ⟨x.1.1, x.1.2⟩ state.1 state.2
      obtain ⟨e, he⟩ := powE_eq_rd ⟨x.1.1, x.1.2⟩ state.2 x.1.1
      have h2 := length_encFElt_rd ⟨x.1.1, x.1.2⟩ e
      rw [← he] at h2
      simp only [frobStepP, frobStep]
      unfold eltBound at h1 ⊢
      omega
  exact (ComputableInPolyTime.fst _ _).comp hfold

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem frobProdE_polyTime' {a : α → FElt} (ha : ComputableInPolyTime a encIn encFElt) :
    ComputableInPolyTime (fun x => frobProdE ⟨p x, poly x⟩ (a x)) encIn encFElt :=
  frobProdE_polyTime.comp (g := fun x => ((p x, poly x), a x)) ((hp.prod hpoly).prod ha)

end Compositional

/-! ### The algorithm -/

theorem isSqE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => isSqE ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encFElt) encBool := by
  unfold isSqE eulerE
  polytime

theorem oneSubL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => oneSubL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) encFMat := by
  unfold oneSubL
  polytime

theorem symL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => symL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) encFMat := by
  unfold symL
  polytime

theorem colIdx_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => colIdx ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) (encList encUnary) := by
  unfold colIdx
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem isSqE_polyTime' {a : α → FElt} (ha : ComputableInPolyTime a encIn encFElt) :
    ComputableInPolyTime (fun x => isSqE ⟨p x, poly x⟩ (a x)) encIn encBool :=
  isSqE_polyTime.comp (g := fun x => ((p x, poly x), a x)) ((hp.prod hpoly).prod ha)

@[fun_prop]
theorem oneSubL_polyTime' {n : α → ℕ} {G : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hG : ComputableInPolyTime G encIn encFMat) :
    ComputableInPolyTime (fun x => oneSubL ⟨p x, poly x⟩ (n x) (G x)) encIn encFMat :=
  oneSubL_polyTime.comp (g := fun x => ((p x, poly x), n x, G x)) ((hp.prod hpoly).prod (hn.prod hG))

@[fun_prop]
theorem symL_polyTime' {n : α → ℕ} {M : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hM : ComputableInPolyTime M encIn encFMat) :
    ComputableInPolyTime (fun x => symL ⟨p x, poly x⟩ (n x) (M x)) encIn encFMat :=
  symL_polyTime.comp (g := fun x => ((p x, poly x), n x, M x)) ((hp.prod hpoly).prod (hn.prod hM))

@[fun_prop]
theorem colIdx_polyTime' {n : α → ℕ} {C : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hC : ComputableInPolyTime C encIn encFMat) :
    ComputableInPolyTime (fun x => colIdx ⟨p x, poly x⟩ (n x) (C x)) encIn (encList encUnary) :=
  colIdx_polyTime.comp (g := fun x => ((p x, poly x), n x, C x)) ((hp.prod hpoly).prod (hn.prod hC))

end Compositional

theorem wallL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FMat => wallL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold wallL
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem wallL_polyTime' {n : α → ℕ} {M G : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hM : ComputableInPolyTime M encIn encFMat)
    (hG : ComputableInPolyTime G encIn encFMat) :
    ComputableInPolyTime (fun x => wallL ⟨p x, poly x⟩ (n x) (M x) (G x)) encIn encFMat :=
  wallL_polyTime.comp (g := fun x => ((p x, poly x), n x, M x, G x))
    ((hp.prod hpoly).prod (hn.prod (hM.prod hG)))

end Compositional

theorem charAlgT_polyTime : ComputableInPolyTime charAlgT
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair encUnary (encPair encFMat encFMat))))
    (encPair encFElt encBool) := by
  unfold charAlgT spinBit dicksonBit
  polytime

/-- **`charAlg` runs in polynomial time.** -/
theorem charAlg_polyTime : ComputableInPolyTime charAlg CharInst.enc CharInst.encOut := by
  have ht : ComputableInPolyTime CharInst.equivTuple CharInst.enc
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))) :=
    ComputableInPolyTime.of_eq fun _ => by rw [CharInst.enc, encOfEquiv_apply]
  exact charAlgT_polyTime.comp ht

end GroupIso.Classical.Alg
