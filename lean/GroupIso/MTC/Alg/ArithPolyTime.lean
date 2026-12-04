import GroupIso.MTC.Alg.Arith
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# Arithmetic over `F_q` on lists: polynomial-time certificates

The operations of `Arith.lean` run in time polynomial in the encoded input, with the field
encoded as the pair `(p, poly)` (`FqLA.encField`) and all numbers in unary, as in the instance
formats of the project.

The two loops, Horner's rule in `mulE` and the sum in `dotE`, have their state in normal form
(`rd`): `deg` entries at most `p`, so their states are bounded and the fold rule
`ComputableInPolyTime.foldlWith_of_bounded_growth` applies. Every certificate has a composed
`@[fun_prop]` form, so that `polytime` certifies the larger routines from their definitions.
-/

namespace GroupIso.MTC.Alg

open Turing.MultiTapeTM GroupIso.FqLA ComputableInPolyTime

/-- The encoded size of a field element in normal form. -/
theorem length_encFElt_rd (F : FieldPres) (e : FElt) :
    (encFElt (rd F e)).length ≤ (F.poly.length - 1) * (2 * F.p + 1) := by
  have h := length_encList_unary_le (l := rd F e) (B := F.p) fun a ha => le_of_mem_rd ha
  rwa [length_rd] at h

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem rd_polyTime' {p : α → ℕ} {poly : α → List ℕ} {e : α → FElt}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (he : ComputableInPolyTime e encIn encFElt) :
    ComputableInPolyTime (fun x => rd ⟨p x, poly x⟩ (e x)) encIn encFElt := by
  have hmin : ComputableInPolyTime (fun z : α × ℕ => min z.2 (p z.1)) (encPair encIn encUnary)
      encUnary := by
    clear he hpoly
    polytime
  exact mapWithInput (f := fun x a => min a (p x)) (red_polyTime hp hpoly he) hmin

theorem addE_polyTime : ComputableInPolyTime (fun x : FElt × FElt => addE x.1 x.2)
    (encPair encFElt encFElt) encFElt := by
  unfold addE
  polytime

@[fun_prop]
theorem addE_polyTime' {a b : α → FElt} (ha : ComputableInPolyTime a encIn encFElt)
    (hb : ComputableInPolyTime b encIn encFElt) :
    ComputableInPolyTime (fun x => addE (a x) (b x)) encIn encFElt :=
  addE_polyTime.comp (g := fun x => (a x, b x)) (ha.prod hb)

theorem scaleE_polyTime : ComputableInPolyTime (fun x : ℕ × FElt => scaleE x.1 x.2)
    (encPair encUnary encFElt) encFElt := by
  unfold scaleE
  polytime

@[fun_prop]
theorem scaleE_polyTime' {c : α → ℕ} {b : α → FElt} (hc : ComputableInPolyTime c encIn encUnary)
    (hb : ComputableInPolyTime b encIn encFElt) :
    ComputableInPolyTime (fun x => scaleE (c x) (b x)) encIn encFElt :=
  scaleE_polyTime.comp (g := fun x => (c x, b x)) (hc.prod hb)

end Compositional

/-! ### The product -/

/-- `mulStep` with its parameters `(field, b)` as one argument. -/
def mulStepP (par : (ℕ × List ℕ) × FElt) (r : FElt) (c : ℕ) : FElt :=
  mulStep ⟨par.1.1, par.1.2⟩ par.2 r c

theorem mulStepP_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × FElt) × FElt) × ℕ => mulStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encField encFElt) encFElt) encUnary) encFElt := by
  unfold mulStepP mulStep
  polytime

theorem mulE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt × FElt => mulE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encFElt encFElt)) encFElt := by
  have hpar : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × FElt × FElt => (x.1, rd ⟨x.1.1, x.1.2⟩ x.2.2))
      (encPair encField (encPair encFElt encFElt)) (encPair encField encFElt) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => x.2.1.reverse)
      (encPair encField (encPair encFElt encFElt)) (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt => rd ⟨x.1.1, x.1.2⟩ [])
      (encPair encField (encPair encFElt encFElt)) encFElt := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × FElt × FElt =>
      (encPair encField (encPair encFElt encFElt) x).length)
      (fun x => (x.1.2.length - 1) * (2 * x.1.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt × FElt =>
        (x.1.2.length - 1) * (2 * x.1.1 + 1))
        (encPair encField (encPair encFElt encFElt)) encUnary := by
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encFElt) (encP := encPair encField encFElt) hpar hlist hinit mulStepP_polyTime
    hgrowth fun x state c _ => (length_encFElt_rd ⟨x.1.1, x.1.2⟩ _).trans (Nat.le_add_left _ _)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem mulE_polyTime' {p : α → ℕ} {poly : α → List ℕ} {a b : α → FElt}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn encFElt) (hb : ComputableInPolyTime b encIn encFElt) :
    ComputableInPolyTime (fun x => mulE ⟨p x, poly x⟩ (a x) (b x)) encIn encFElt :=
  mulE_polyTime.comp (g := fun x => ((p x, poly x), a x, b x)) ((hp.prod hpoly).prod (ha.prod hb))

end Compositional

/-! ### Dot products -/

/-- `dotStep` with its parameters `(field, x, y)` as one argument. -/
def dotStepP (par : (ℕ × List ℕ) × FVec × FVec) (acc : FElt) (i : ℕ) : FElt :=
  dotStep ⟨par.1.1, par.1.2⟩ par.2.1 par.2.2 acc i

theorem dotStepP_polyTime : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ) × FVec × FVec) × FElt) × ℕ => dotStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encField (encPair encFVec encFVec)) encFElt) encUnary) encFElt := by
  unfold dotStepP dotStep
  polytime

theorem dotE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FVec × FVec => dotE ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encFVec encFVec))) encFElt := by
  have hpar : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × ℕ × FVec × FVec => (x.1, x.2.2.1, x.2.2.2))
      (encPair encField (encPair encUnary (encPair encFVec encFVec)))
      (encPair encField (encPair encFVec encFVec)) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FVec × FVec => List.range x.2.1)
      (encPair encField (encPair encUnary (encPair encFVec encFVec))) (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × ℕ × FVec × FVec => rd ⟨x.1.1, x.1.2⟩ [])
      (encPair encField (encPair encUnary (encPair encFVec encFVec))) encFElt := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × ℕ × FVec × FVec =>
      (encPair encField (encPair encUnary (encPair encFVec encFVec)) x).length)
      (fun x => (x.1.2.length - 1) * (2 * x.1.1 + 1)) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FVec × FVec =>
        (x.1.2.length - 1) * (2 * x.1.1 + 1))
        (encPair encField (encPair encUnary (encPair encFVec encFVec))) encUnary := by
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encFElt) (encP := encPair encField (encPair encFVec encFVec)) hpar hlist hinit
    dotStepP_polyTime hgrowth fun x state c _ =>
      (length_encFElt_rd ⟨x.1.1, x.1.2⟩ _).trans (Nat.le_add_left _ _)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem dotE_polyTime' {p : α → ℕ} {poly : α → List ℕ} {n : α → ℕ} {a b : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn encFVec) (hb : ComputableInPolyTime b encIn encFVec) :
    ComputableInPolyTime (fun x => dotE ⟨p x, poly x⟩ (n x) (a x) (b x)) encIn encFElt :=
  dotE_polyTime.comp (g := fun x => ((p x, poly x), n x, a x, b x))
    ((hp.prod hpoly).prod (hn.prod (ha.prod hb)))

end Compositional

/-! ### Matrices -/

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem entry_polyTime' {A : α → FMat} {i j : α → ℕ} (hA : ComputableInPolyTime A encIn encFMat)
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => entry (A x) (i x) (j x)) encIn encFElt :=
  listGetDWithInput (listGetDWithInput hA hi []) hj []

end Compositional

theorem colL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => colL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFVec := by
  unfold colL
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem colL_polyTime' {n k : α → ℕ} {B : α → FMat} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hB : ComputableInPolyTime B encIn encFMat) :
    ComputableInPolyTime (fun x => colL (n x) (k x) (B x)) encIn encFVec :=
  colL_polyTime.comp (g := fun x => (n x, k x, B x)) (hn.prod (hk.prod hB))

end Compositional

theorem matMul_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FMat => matMul ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold matMul
  polytime

theorem mulVecR_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat × FVec =>
      mulVecR ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary (encPair encFMat encFVec)))) encFVec := by
  unfold mulVecR
  polytime

theorem normMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => normMat ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) encFMat := by
  unfold normMat
  polytime

theorem idMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ => idMat ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encUnary) encFMat := by
  unfold idMat
  polytime

theorem unitV_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => unitV x.1 x.2)
    (encPair encUnary encUnary) encFVec := by
  unfold unitV
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem unitV_polyTime' {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => unitV (n x) (k x)) encIn encFVec :=
  unitV_polyTime.comp (g := fun x => (n x, k x)) (hn.prod hk)

@[fun_prop]
theorem solve_polyTime'' {p : α → ℕ} {poly : α → List ℕ} {n m : α → ℕ} {A : α → FMat}
    {b : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) (hb : ComputableInPolyTime b encIn encFVec) :
    ComputableInPolyTime (fun x => solve ⟨p x, poly x⟩ (n x) (m x) (A x) (b x)) encIn
      (encOption encFVec) :=
  solve_polyTime' hp hpoly hn hm hA hb

end Compositional

theorem invMat_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => invMat ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) encFMat := by
  unfold invMat
  polytime

theorem affL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FVec => affL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encFMat encFVec))) encFMat := by
  unfold affL
  polytime

theorem extL_polyTime : ComputableInPolyTime (fun x : ℕ × FVec => extL x.1 x.2)
    (encPair encUnary encFVec) encFVec := by
  unfold extL
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem matMul_polyTime' {n : α → ℕ} {A B : α → FMat} (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) (hB : ComputableInPolyTime B encIn encFMat) :
    ComputableInPolyTime (fun x => matMul ⟨p x, poly x⟩ (n x) (A x) (B x)) encIn encFMat :=
  matMul_polyTime.comp (g := fun x => ((p x, poly x), n x, A x, B x))
    ((hp.prod hpoly).prod (hn.prod (hA.prod hB)))

@[fun_prop]
theorem mulVecR_polyTime' {r c : α → ℕ} {A : α → FMat} {v : α → FVec}
    (hr : ComputableInPolyTime r encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => mulVecR ⟨p x, poly x⟩ (r x) (c x) (A x) (v x)) encIn encFVec :=
  mulVecR_polyTime.comp (g := fun x => ((p x, poly x), r x, c x, A x, v x))
    ((hp.prod hpoly).prod (hr.prod (hc.prod (hA.prod hv))))

@[fun_prop]
theorem normMat_polyTime' {n : α → ℕ} {A : α → FMat} (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => normMat ⟨p x, poly x⟩ (n x) (A x)) encIn encFMat :=
  normMat_polyTime.comp (g := fun x => ((p x, poly x), n x, A x)) ((hp.prod hpoly).prod (hn.prod hA))

@[fun_prop]
theorem idMat_polyTime' {n : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => idMat ⟨p x, poly x⟩ (n x)) encIn encFMat :=
  idMat_polyTime.comp (g := fun x => ((p x, poly x), n x)) ((hp.prod hpoly).prod hn)

@[fun_prop]
theorem invMat_polyTime' {n : α → ℕ} {A : α → FMat} (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => invMat ⟨p x, poly x⟩ (n x) (A x)) encIn encFMat :=
  invMat_polyTime.comp (g := fun x => ((p x, poly x), n x, A x)) ((hp.prod hpoly).prod (hn.prod hA))

@[fun_prop]
theorem affL_polyTime' {D : α → ℕ} {L : α → FMat} {c : α → FVec}
    (hD : ComputableInPolyTime D encIn encUnary) (hL : ComputableInPolyTime L encIn encFMat)
    (hc : ComputableInPolyTime c encIn encFVec) :
    ComputableInPolyTime (fun x => affL ⟨p x, poly x⟩ (D x) (L x) (c x)) encIn encFMat :=
  affL_polyTime.comp (g := fun x => ((p x, poly x), D x, L x, c x))
    ((hp.prod hpoly).prod (hD.prod (hL.prod hc)))

end Compositional

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem extL_polyTime' {D : α → ℕ} {v : α → FVec} (hD : ComputableInPolyTime D encIn encUnary)
    (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => extL (D x) (v x)) encIn encFVec :=
  extL_polyTime.comp (g := fun x => (D x, v x)) (hD.prod hv)

end Compositional

/-! ### Sizes of results in normal form -/

/-- A matrix whose entries are in normal form: `n` rows of `n` entries. -/
theorem length_encFMat_le (F : FieldPres) (n : ℕ) (A : FMat) (hlen : A.length = n)
    (hrow : ∀ r ∈ A, r.length = n ∧ ∀ e ∈ r, ∃ e', e = rd F e') :
    (encFMat A).length ≤ n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1) := by
  have hr : ∀ r ∈ A, (encFVec r).length ≤ n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1) :=
    fun r hr' => by
      have h := length_encList_le encFElt r (b := (F.poly.length - 1) * (2 * F.p + 1))
        fun e he => by
          obtain ⟨e', rfl⟩ := (hrow r hr').2 e he
          exact length_encFElt_rd F e'
      rwa [(hrow r hr').1] at h
  have h := length_encList_le encFVec A hr
  rwa [hlen] at h

theorem length_encFMat_normMat (F : FieldPres) (n : ℕ) (A : FMat) :
    (encFMat (normMat F n A)).length ≤
      n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1) := by
  refine length_encFMat_le F n _ (by simp [normMat]) fun r hr => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

theorem length_encFMat_matMul (F : FieldPres) (n : ℕ) (A B : FMat) :
    (encFMat (matMul F n A B)).length ≤
      n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1) := by
  refine length_encFMat_le F n _ (by simp [matMul]) fun r hr => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  rw [dotE]
  induction (List.range n) using List.reverseRecOn with
  | nil => exact ⟨_, rfl⟩
  | append_singleton l a _ => rw [List.foldl_append]; exact ⟨_, rfl⟩

theorem length_encFMat_invMat (F : FieldPres) (n : ℕ) (A : FMat) :
    (encFMat (invMat F n A)).length ≤
      n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1) := by
  refine length_encFMat_le F n _ (by simp [invMat]) fun r hr => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

theorem length_encFMat_idMat (F : FieldPres) (n : ℕ) :
    (encFMat (idMat F n)).length ≤
      n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1) := by
  refine length_encFMat_le F n _ (by simp [idMat]) fun r hr => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

end GroupIso.MTC.Alg
