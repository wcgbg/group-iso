import GroupIso.Classical.Alg.Det
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# Determinants over `F_q`: polynomial-time certificates

The operations of `Det.lean` run in time polynomial in the encoded input, with the field encoded
as `(p, poly)` and all numbers in unary. The elimination loop of `detL` has its state in normal
form: an accumulator and at most `n` rows of at most `n` entries, each an `rd`-form, so the state
is bounded by a polynomial in `p`, `deg` and `n` whatever the previous state was, and the fold rule
`foldlWith_of_bounded_growth` applies.
-/

namespace GroupIso.Classical.Alg

open Turing.MultiTapeTM GroupIso.FqLA GroupIso.MTC.Alg ComputableInPolyTime

/-! ### Field elements -/

theorem subE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt × FElt => subE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encFElt encFElt)) encFElt := by
  unfold subE
  polytime

theorem negE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => negE ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encFElt) encFElt := by
  unfold negE
  polytime

theorem invE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => invE ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encFElt) encFElt := by
  unfold invE
  polytime

theorem isZeroE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => isZeroE ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encFElt) encBool := by
  unfold isZeroE
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem subE_polyTime' {a b : α → FElt} (ha : ComputableInPolyTime a encIn encFElt)
    (hb : ComputableInPolyTime b encIn encFElt) :
    ComputableInPolyTime (fun x => subE ⟨p x, poly x⟩ (a x) (b x)) encIn encFElt :=
  subE_polyTime.comp (g := fun x => ((p x, poly x), a x, b x)) ((hp.prod hpoly).prod (ha.prod hb))

@[fun_prop]
theorem negE_polyTime' {a : α → FElt} (ha : ComputableInPolyTime a encIn encFElt) :
    ComputableInPolyTime (fun x => negE ⟨p x, poly x⟩ (a x)) encIn encFElt :=
  negE_polyTime.comp (g := fun x => ((p x, poly x), a x)) ((hp.prod hpoly).prod ha)

@[fun_prop]
theorem invE_polyTime' {a : α → FElt} (ha : ComputableInPolyTime a encIn encFElt) :
    ComputableInPolyTime (fun x => invE ⟨p x, poly x⟩ (a x)) encIn encFElt :=
  invE_polyTime.comp (g := fun x => ((p x, poly x), a x)) ((hp.prod hpoly).prod ha)

@[fun_prop]
theorem isZeroE_polyTime' {a : α → FElt} (ha : ComputableInPolyTime a encIn encFElt) :
    ComputableInPolyTime (fun x => isZeroE ⟨p x, poly x⟩ (a x)) encIn encBool :=
  isZeroE_polyTime.comp (g := fun x => ((p x, poly x), a x)) ((hp.prod hpoly).prod ha)

end Compositional

/-! ### Rows and pivots -/

theorem elimRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FElt × FVec × FVec =>
      elimRow ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encFElt (encPair encFVec encFVec)))) encFVec := by
  unfold elimRow
  polytime

theorem pivotRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => pivotRow ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) encUnary := by
  unfold pivotRow
  polytime

theorem signedPivot_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FElt => signedPivot ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFElt)) encFElt := by
  unfold signedPivot
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem elimRow_polyTime' {m : α → ℕ} {c : α → FElt} {r0 r : α → FVec}
    (hm : ComputableInPolyTime m encIn encUnary) (hc : ComputableInPolyTime c encIn encFElt)
    (hr0 : ComputableInPolyTime r0 encIn encFVec) (hr : ComputableInPolyTime r encIn encFVec) :
    ComputableInPolyTime (fun x => elimRow ⟨p x, poly x⟩ (m x) (c x) (r0 x) (r x)) encIn
      encFVec :=
  elimRow_polyTime.comp (g := fun x => ((p x, poly x), m x, c x, r0 x, r x))
    ((hp.prod hpoly).prod (hm.prod (hc.prod (hr0.prod hr))))

@[fun_prop]
theorem pivotRow_polyTime' {m : α → ℕ} {M : α → FMat}
    (hm : ComputableInPolyTime m encIn encUnary) (hM : ComputableInPolyTime M encIn encFMat) :
    ComputableInPolyTime (fun x => pivotRow ⟨p x, poly x⟩ (m x) (M x)) encIn encUnary :=
  pivotRow_polyTime.comp (g := fun x => ((p x, poly x), m x, M x)) ((hp.prod hpoly).prod (hm.prod hM))

@[fun_prop]
theorem signedPivot_polyTime' {i : α → ℕ} {a : α → FElt}
    (hi : ComputableInPolyTime i encIn encUnary) (ha : ComputableInPolyTime a encIn encFElt) :
    ComputableInPolyTime (fun x => signedPivot ⟨p x, poly x⟩ (i x) (a x)) encIn encFElt :=
  signedPivot_polyTime.comp (g := fun x => ((p x, poly x), i x, a x))
    ((hp.prod hpoly).prod (hi.prod ha))

end Compositional

theorem reduceRows_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat => reduceRows ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary encFMat))) encFMat := by
  unfold reduceRows
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem reduceRows_polyTime' {m i : α → ℕ} {M : α → FMat}
    (hm : ComputableInPolyTime m encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hM : ComputableInPolyTime M encIn encFMat) :
    ComputableInPolyTime (fun x => reduceRows ⟨p x, poly x⟩ (m x) (i x) (M x)) encIn encFMat :=
  reduceRows_polyTime.comp (g := fun x => ((p x, poly x), m x, i x, M x))
    ((hp.prod hpoly).prod (hm.prod (hi.prod hM)))

end Compositional

/-- `detStep` with its parameters `(field, n)` as one argument. -/
def detStepP (par : (ℕ × List ℕ) × ℕ) (st : FElt × FMat) (s : ℕ) : FElt × FMat :=
  detStep ⟨par.1.1, par.1.2⟩ par.2 st s

theorem detStepP_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × ℕ) × FElt × FMat) × ℕ => detStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encField encUnary) (encPair encFElt encFMat)) encUnary)
    (encPair encFElt encFMat) := by
  unfold detStepP detStep
  polytime

/-! ### Sizes -/

/-- The encoded size bound of a field element in normal form. -/
abbrev eltBound (F : FieldPres) : ℕ := (F.poly.length - 1) * (2 * F.p + 1)

theorem mulE_eq_rd (F : FieldPres) (a b : FElt) : ∃ e, mulE F a b = rd F e := by
  rw [mulE]
  induction a.reverse using List.reverseRecOn with
  | nil => exact ⟨_, rfl⟩
  | append_singleton l c _ => rw [List.foldl_append]; exact ⟨_, rfl⟩

theorem length_encFElt_mulE (F : FieldPres) (a b : FElt) :
    (encFElt (mulE F a b)).length ≤ eltBound F := by
  obtain ⟨e, he⟩ := mulE_eq_rd F a b
  rw [he]; exact length_encFElt_rd F e

/-- A list of at most `m` rows of at most `m` entries in normal form. -/
theorem length_encFMat_le' (F : FieldPres) (m : ℕ) (A : FMat) (hlen : A.length ≤ m)
    (hrow : ∀ r ∈ A, r.length ≤ m ∧ ∀ e ∈ r, ∃ e', e = rd F e') :
    (encFMat A).length ≤ m * (2 * (m * (2 * eltBound F + 1)) + 1) := by
  have hr : ∀ r ∈ A, (encFVec r).length ≤ m * (2 * eltBound F + 1) := fun r hr' => by
    have h := length_encList_le encFElt r (b := eltBound F) fun e he => by
      obtain ⟨e', rfl⟩ := (hrow r hr').2 e he
      exact length_encFElt_rd F e'
    exact h.trans (Nat.mul_le_mul_right _ (hrow r hr').1)
  exact (length_encList_le encFVec A hr).trans (Nat.mul_le_mul_right _ hlen)

/-- The state of the elimination after any step. -/
abbrev detBound (F : FieldPres) (n : ℕ) : ℕ :=
  2 * eltBound F + 1 + n * (2 * (n * (2 * eltBound F + 1)) + 1)

theorem length_detStep (F : FieldPres) (n : ℕ) (st : FElt × FMat) (s : ℕ) :
    (encPair encFElt encFMat (detStep F n st s)).length ≤ detBound F n := by
  rw [length_encPair]
  unfold detStep
  split_ifs
  · have h1 := length_encFElt_mulE F st.1
      (signedPivot F (pivotRow F (n - s) st.2) (entry st.2 (pivotRow F (n - s) st.2) 0))
    have h2 : (encFMat (reduceRows F (n - s - 1) (pivotRow F (n - s) st.2) st.2)).length ≤
        n * (2 * (n * (2 * eltBound F + 1)) + 1) := by
      refine length_encFMat_le' F n _ (by simp [reduceRows]; omega) fun r hr => ?_
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
      refine ⟨by simp [elimRow]; omega, fun e he => ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      exact ⟨_, rfl⟩
    simp only at h1 h2 ⊢
    unfold detBound
    omega
  · have h1 := length_encFElt_rd F []
    have h2 : 2 * (encFElt (rd F [])).length + 1 ≤ 2 * eltBound F + 1 := by
      unfold eltBound; omega
    simp only [encFMat, encList_nil, List.length_nil, add_zero]
    exact h2.trans (Nat.le_add_right _ _)

theorem detL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => detL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) encFElt := by
  let enc := encPair encField (encPair encUnary encFMat)
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FMat => (x.1, x.2.1)) enc
      (encPair encField encUnary) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FMat => List.range x.2.1) enc
      (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × ℕ × FMat => (rd ⟨x.1.1, x.1.2⟩ [1], normMat ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2))
      enc (encPair encFElt encFMat) := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × ℕ × FMat => (enc x).length)
      (fun x => detBound ⟨x.1.1, x.1.2⟩ x.2.1) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FMat =>
        detBound ⟨x.1.1, x.1.2⟩ x.2.1) enc encUnary := by
      unfold detBound eltBound
      polytime
    exact h1.polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encFElt encFMat) (encP := encPair encField encUnary) hpar hlist hinit
    detStepP_polyTime hgrowth fun x state s _ =>
      (length_detStep ⟨x.1.1, x.1.2⟩ x.2.1 state s).trans (Nat.le_add_left _ _)
  exact (ComputableInPolyTime.fst _ _).comp hfold

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem detL_polyTime' {n : α → ℕ} {A : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => detL ⟨p x, poly x⟩ (n x) (A x)) encIn encFElt :=
  detL_polyTime.comp (g := fun x => ((p x, poly x), n x, A x)) ((hp.prod hpoly).prod (hn.prod hA))

end Compositional

end GroupIso.Classical.Alg
