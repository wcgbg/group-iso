import GroupIso.ThreeTensor.ProblemDefs
import GroupIso.GroupIsoSec.ModuleTransport.SocleLists
import GroupIso.Algo.FqLinAlg.Spec
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# `thm:tensor-iso` from `tensor:three-tensor`

`thm:tensor-iso` and `tensor:three-tensor` ("a strengthening of
Theorem `thm:tensor-iso`", `tensor:problem-and-main-results`). Two arrays `A`, `B` are isomorphic exactly when the
transporter `Trans_Γ(B, A)` in the whole group `Γ = GL(ℓ) × GL(m) × GL(n)` is nonempty. The
algorithm writes down generators of `Γ`, runs `tensor:three-tensor`, and tests whether the answer
is nonempty.

* `glGens`: generators of `GL(k, q)`: the transvections `1 + c e_{ij}` (`i ≠ j`, all `c ∈ F_q`)
  and the diagonal matrices `diag(1, …, c, …, 1)` (`c ≠ 0`), with the field elements enumerated by
  `allVecs` (there are `q ≤ budget` of them).
* `gl_closure_eq_top`: they generate `GL(k, K)` over any field (every invertible matrix is a
  product of transvections, a diagonal matrix and transvections,
  `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`).
* `thm_tensor_iso_of`: `thm:tensor-iso` from the statement of `tensor:three-tensor`
  (`GroupIso.ThreeTensor.thm_tensor_iso` in `ThreeTensor/Problem.lean` applies it).
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM Matrix
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_state allVecs_complete allVecs_polyTime')

/-! ### Generators of `GL(k, K)` -/

section Gen

variable {K : Type*} [Field K] {k : ℕ}

/-- **Transvections and diagonal matrices generate `GL(k, K)`.** A set of invertible matrices
containing every transvection `1 + c e_{ij}` (`i ≠ j`) and every `diag(1, …, c, …, 1)` (`c ≠ 0`)
generates `GL(k, K)`. -/
theorem gl_closure_eq_top (S : Set (GL (Fin k) K))
    (hT : ∀ i j : Fin k, i ≠ j → ∀ (c : K) (g : GL (Fin k) K),
      (g : Matrix (Fin k) (Fin k) K) = transvection i j c → g ∈ S)
    (hD : ∀ (i : Fin k) (c : K), c ≠ 0 → ∀ g : GL (Fin k) K,
      (g : Matrix (Fin k) (Fin k) K) = diagonal (Pi.mulSingle i c) → g ∈ S) :
    Subgroup.closure S = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  obtain ⟨L, L', D, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (M : Matrix (Fin k) (Fin k) K)
  have hTu : ∀ t : TransvectionStruct (Fin k) K, ∃ g ∈ Subgroup.closure S,
      (g : Matrix (Fin k) (Fin k) K) = t.toMatrix := fun t =>
    ⟨nonsingInvUnit t.toMatrix (by simp [TransvectionStruct.toMatrix,
      det_transvection_of_ne _ _ t.hij]), Subgroup.subset_closure (hT t.i t.j t.hij t.c _ rfl),
      rfl⟩
  have hL : ∀ L : List (TransvectionStruct (Fin k) K), ∃ g ∈ Subgroup.closure S,
      (g : Matrix (Fin k) (Fin k) K) = (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | cons t L ih =>
      obtain ⟨g, hg, hge⟩ := ih
      obtain ⟨u, hu, hue⟩ := hTu t
      exact ⟨u * g, Subgroup.mul_mem _ hu hg, by simp [hue, hge]⟩
  have hdetM : (M : Matrix (Fin k) (Fin k) K).det ≠ 0 :=
    (Matrix.isUnits_det_units M).ne_zero
  have hD0 : ∀ i, D i ≠ 0 := by
    have : ∏ i, D i ≠ 0 := by
      rw [hM, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
        TransvectionStruct.det_toMatrix_prod, det_diagonal, one_mul, mul_one] at hdetM
      exact hdetM
    exact fun i => Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ i)
  have hDs : ∀ s : Finset (Fin k), ∃ g ∈ Subgroup.closure S,
      (g : Matrix (Fin k) (Fin k) K) = diagonal (∏ i ∈ s, Pi.mulSingle i (D i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | insert a s ha ih =>
      obtain ⟨g, hg, hge⟩ := ih
      have hdet : IsUnit (diagonal (Pi.mulSingle a (D a) : Fin k → K)).det := by
        rw [det_diagonal]
        refine isUnit_iff_ne_zero.2 ?_
        rw [Finset.prod_ne_zero_iff]
        intro i _
        by_cases hi : i = a
        · subst hi; simp [hD0]
        · simp [Pi.mulSingle_eq_of_ne hi]
      refine ⟨nonsingInvUnit _ hdet * g, Subgroup.mul_mem _
        (Subgroup.subset_closure (hD a (D a) (hD0 a) _ rfl)) hg, ?_⟩
      rw [Units.val_mul, hge, Finset.prod_insert ha]
      change diagonal (Pi.mulSingle a (D a)) * diagonal (∏ i ∈ s, Pi.mulSingle i (D i)) = _
      rw [diagonal_mul_diagonal]
      rfl
  obtain ⟨g1, hg1, e1⟩ := hL L
  obtain ⟨g2, hg2, e2⟩ := hDs Finset.univ
  obtain ⟨g3, hg3, e3⟩ := hL L'
  rw [Finset.univ_prod_mulSingle] at e2
  have : M = g1 * g2 * g3 := Units.ext (by rw [Units.val_mul, Units.val_mul, e1, e2, e3, ← hM])
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg1 hg2) hg3

end Gen

/-! ### Generators as lists -/

/-- The field element `1`, as `f` coefficients. -/
def oneE (f : ℕ) : FElt := 1 :: List.replicate (f - 1) 0

/-- The field element `0`, as `f` coefficients. -/
def zeroE (f : ℕ) : FElt := List.replicate f 0

/-- The elements of `F_q`, `q = p^f ≤ budget`, as coefficient lists. -/
def feltsOf (p f budget : ℕ) : List FElt :=
  (allVecs p f budget).map fun v => v.map fun e => e.headD 0

/-- A coefficient list is nonzero. -/
def isNZ (c : FElt) : Bool := c.any fun a => 0 < a

/-- The transvection `1 + c e_{ij}` of size `k`. -/
def transvM (f k i j : ℕ) (c : FElt) : FMat :=
  (List.range k).map fun r => (List.range k).map fun s =>
    if r = s then oneE f else if r = i ∧ s = j then c else zeroE f

/-- The diagonal matrix `diag(1, …, c, …, 1)` of size `k`, with `c` in position `i`. -/
def diagM (f k i : ℕ) (c : FElt) : FMat :=
  (List.range k).map fun r => (List.range k).map fun s =>
    if r = s then (if r = i then c else oneE f) else zeroE f

/-- The identity matrix of size `k`. -/
def idM (f k : ℕ) : FMat :=
  (List.range k).map fun r => (List.range k).map fun s => if r = s then oneE f else zeroE f

/-- **Generators of `GL(k, q)`**: all transvections and all `diag(1, …, c, …, 1)`, `c ≠ 0`. -/
def glGens (p f budget k : ℕ) : List FMat :=
  ((List.range k).flatMap fun i => (List.range k).flatMap fun j =>
    if i = j then [] else (feltsOf p f budget).map (transvM f k i j)) ++
  ((List.range k).flatMap fun i => ((feltsOf p f budget).filter isNZ).map (diagM f k i))

/-- Generator triples of `GL(ℓ, q) × GL(m, q) × GL(n, q)`. -/
def tripleGens (p f budget l m n : ℕ) : List MatTriple :=
  (glGens p f budget l).map (fun g => (g, idM f m, idM f n)) ++
  (glGens p f budget m).map (fun g => (idM f l, g, idM f n)) ++
  (glGens p f budget n).map (fun g => (idM f l, idM f m, g))

/-- **The instance of `tensor:three-tensor`** for an instance of `thm:tensor-iso`: the source
`B`, the target `A`, and generators of the whole group `Γ`. -/
def toCoset (I : TI3Inst) : TI3CosetInst :=
  ⟨I.field, I.l, I.m, I.n, I.B, I.A, tripleGens I.field.p I.field.deg I.budget I.l I.m I.n,
    I.budget⟩

/-! ### Polynomial time -/

section PT

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem oneE_polyTime' {f : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => oneE (f x)) enc (encList encUnary) := by
  unfold oneE; polytime

@[fun_prop]
theorem zeroE_polyTime' {f : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => zeroE (f x)) enc (encList encUnary) := by
  unfold zeroE; polytime

theorem transvM_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × FElt => transvM x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary)))))
    QTMTInst.encFMat := by
  unfold transvM; polytime

@[fun_prop]
theorem transvM_polyTime' {f k i j : γ → ℕ} {c : γ → FElt}
    (hf : ComputableInPolyTime f enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hc : ComputableInPolyTime c enc (encList encUnary)) :
    ComputableInPolyTime (fun x => transvM (f x) (k x) (i x) (j x) (c x)) enc QTMTInst.encFMat :=
  transvM_polyTime.comp (g := fun x => (f x, k x, i x, j x, c x))
    (hf.prod (hk.prod (hi.prod (hj.prod hc))))

theorem diagM_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FElt => diagM x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary))))
    QTMTInst.encFMat := by
  unfold diagM; polytime

@[fun_prop]
theorem diagM_polyTime' {f k i : γ → ℕ} {c : γ → FElt}
    (hf : ComputableInPolyTime f enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime c enc (encList encUnary)) :
    ComputableInPolyTime (fun x => diagM (f x) (k x) (i x) (c x)) enc QTMTInst.encFMat :=
  diagM_polyTime.comp (g := fun x => (f x, k x, i x, c x)) (hf.prod (hk.prod (hi.prod hc)))

theorem idM_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => idM x.1 x.2)
    (encPair encUnary encUnary) QTMTInst.encFMat := by
  unfold idM; polytime

@[fun_prop]
theorem idM_polyTime' {f k : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => idM (f x) (k x)) enc QTMTInst.encFMat :=
  idM_polyTime.comp (g := fun x => (f x, k x)) (hf.prod hk)

theorem feltsOf_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => feltsOf x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList (encList encUnary)) := by
  have h := allVecs_polyTime' (enc := encPair encUnary (encPair encUnary encUnary))
    (p := fun x : ℕ × ℕ × ℕ => x.1) (a := fun x => x.2.1) (b := fun x => x.2.2)
    (by polytime) (by polytime) (by polytime)
  unfold feltsOf; polytime

@[fun_prop]
theorem feltsOf_polyTime' {p f b : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => feltsOf (p x) (f x) (b x)) enc (encList (encList encUnary)) :=
  feltsOf_polyTime.comp (g := fun x => (p x, f x, b x)) (hp.prod (hf.prod hb))

theorem glGens_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ => glGens x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encList QTMTInst.encFMat) := by
  unfold glGens isNZ; polytime

@[fun_prop]
theorem glGens_polyTime' {p f b k : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => glGens (p x) (f x) (b x) (k x)) enc (encList QTMTInst.encFMat) :=
  glGens_polyTime.comp (g := fun x => (p x, f x, b x, k x)) (hp.prod (hf.prod (hb.prod hk)))

theorem tripleGens_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      tripleGens x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary encUnary))))) (encList TI3CosetInst.encTriple) := by
  unfold tripleGens; polytime

end PT

/-- The tuple form of `toCoset`. -/
def toCosetT (t : TI3Inst.Tuple) : TI3CosetInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.1,
    tripleGens t.1.1 (t.1.2.length - 1) t.2.2.2.2.2.2 t.2.1 t.2.2.1 t.2.2.2.1, t.2.2.2.2.2.2)

theorem toCoset_eq (I : TI3Inst) :
    toCoset I = TI3CosetInst.equivTuple.symm (toCosetT (TI3Inst.equivTuple I)) := by
  rcases I with ⟨⟨p, poly⟩, l, m, n, A, B, budget⟩
  rfl

theorem toCoset_polyTime : ComputableInPolyTime toCoset TI3Inst.enc TI3CosetInst.enc := by
  have h1 : ComputableInPolyTime TI3Inst.equivTuple TI3Inst.enc
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
        (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
          (encPair (encList (encList QTMTInst.encFVec)) encUnary)))))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h3 : ComputableInPolyTime TI3CosetInst.equivTuple.symm
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
        (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
          (encPair (encList (encList QTMTInst.encFVec))
            (encPair (encList TI3CosetInst.encTriple) encUnary)))))))
      TI3CosetInst.enc :=
    ComputableInPolyTime.of_eq fun t => by
      simp only [TI3CosetInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hg := tripleGens_polyTime
  have h2 : ComputableInPolyTime toCosetT
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
        (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
          (encPair (encList (encList QTMTInst.encFVec)) encUnary))))))
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
        (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
          (encPair (encList (encList QTMTInst.encFVec))
            (encPair (encList TI3CosetInst.encTriple) encUnary))))))) := by
    have hg' : ComputableInPolyTime (fun t : TI3Inst.Tuple =>
        tripleGens t.1.1 (t.1.2.length - 1) t.2.2.2.2.2.2 t.2.1 t.2.2.1 t.2.2.2.1)
        (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
          (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
            (encPair (encList (encList QTMTInst.encFVec)) encUnary))))))
        (encList TI3CosetInst.encTriple) :=
      hg.comp (g := fun t : TI3Inst.Tuple =>
        (t.1.1, t.1.2.length - 1, t.2.2.2.2.2.2, t.2.1, t.2.2.1, t.2.2.2.1)) (by clear hg; polytime)
    clear hg h1 h3
    unfold toCosetT
    polytime
  have e : toCoset = TI3CosetInst.equivTuple.symm ∘ toCosetT ∘ TI3Inst.equivTuple :=
    funext toCoset_eq
  rw [e]
  exact h3.comp (h2.comp h1)

/-! ### Semantics of the generators -/

section Sem

variable {F : FieldPres}

theorem dec_zeroE (k : ℕ) : F.dec (zeroE k) = 0 := by
  have := FqLA.dec_replicate_append (F := F) k []
  rw [List.append_nil, FqLA.dec_nil, mul_zero] at this
  exact this

theorem dec_oneE (f : ℕ) : F.dec (oneE f) = 1 := by
  rw [oneE, FqLA.dec_cons, show List.replicate (f - 1) 0 = zeroE (f - 1) from rfl, dec_zeroE,
    mul_zero, add_zero, Nat.cast_one]

theorem decMat_transvM {k i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) (f : ℕ) (c : FElt) :
    decMat F.dec k k (transvM f k i j c) = transvection (⟨i, hi⟩ : Fin k) ⟨j, hj⟩ (F.dec c) := by
  ext r s
  simp only [decMat, transvM, FqLA.getD_map_range _ _ _ r.2, FqLA.getD_map_range _ _ _ s.2,
    transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.ext_iff]
  rcases r with ⟨r, hr⟩
  rcases s with ⟨s, hs⟩
  simp only
  by_cases h1 : r = s
  · subst h1
    have h3 : ¬ (i = r ∧ j = r) := fun h => hij (h.1.trans h.2.symm)
    simp only [h3, ↓reduceIte, dec_oneE, add_zero]
  · by_cases h2 : r = i ∧ s = j
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [h1, ↓reduceIte, and_self, zero_add]
    · have h3 : ¬ (i = r ∧ j = s) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
      simp only [h1, h2, h3, ↓reduceIte, dec_zeroE, add_zero]

theorem decMat_diagM {k i : ℕ} (hi : i < k) (f : ℕ) (c : FElt) :
    decMat F.dec k k (diagM f k i c) = diagonal (Pi.mulSingle (⟨i, hi⟩ : Fin k) (F.dec c)) := by
  ext r s
  simp only [decMat, diagM, FqLA.getD_map_range _ _ _ r.2, FqLA.getD_map_range _ _ _ s.2,
    diagonal_apply, Pi.mulSingle_apply, Fin.ext_iff]
  rcases r with ⟨r, hr⟩
  rcases s with ⟨s, hs⟩
  simp only
  by_cases h1 : r = s
  · subst h1
    by_cases h2 : r = i
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte, dec_oneE]
  · simp only [h1, ↓reduceIte, dec_zeroE]

theorem decMat_idM (k f : ℕ) : decMat F.dec k k (idM f k) = 1 := by
  ext r s
  simp only [decMat, idM, FqLA.getD_map_range _ _ _ r.2, FqLA.getD_map_range _ _ _ s.2,
    Matrix.one_apply, Fin.ext_iff]
  by_cases hrs : (r : ℕ) = s
  · simp [hrs, dec_oneE]
  · simp [hrs, dec_zeroE]

/-- The listed field elements are well formed. -/
theorem wf_of_mem_feltsOf {p f budget : ℕ} {c : FElt} (hc : c ∈ feltsOf p f budget) :
    c.length = f ∧ ∀ a ∈ c, a < p := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hlen, he⟩ := (allVecs_state p budget (List.range f)).2 v hv
  refine ⟨by simpa using hlen, fun a ha => ?_⟩
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha
  obtain ⟨c', hc', rfl⟩ := he e he'
  simpa using hc'

variable (hF : F.Valid)
include hF

/-- Every element of `F_q` is listed, when `q ≤ budget`. -/
theorem exists_mem_feltsOf {budget : ℕ} (hb : F.p ^ F.deg ≤ budget) (x : F.K) :
    ∃ c ∈ feltsOf F.p F.deg budget, F.dec c = x := by
  have := Fact.mk hF.prime
  obtain ⟨w, hw, hwx⟩ := allVecs_complete hb (FqLA.coord hF x)
  have hlen : w.length = F.deg := by
    simpa using ((allVecs_state F.p budget (List.range F.deg)).2 w hw).1
  refine ⟨w.map fun e => e.headD 0, List.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
  apply (FqLA.coord hF).injective
  rw [FqLA.coord_dec_of_length_le hF (by simp [hlen]), ← hwx]
  funext k
  simp only [decVec, decFp]
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getD_eq_getElem _ _ (by simp [hlen]),
    List.getElem_map]

/-- A listed field element is nonzero exactly when its decoding is. -/
theorem isNZ_iff {budget : ℕ} {c : FElt} (hc : c ∈ feltsOf F.p F.deg budget) :
    isNZ c = true ↔ F.dec c ≠ 0 := by
  obtain ⟨hlen, hlt⟩ := wf_of_mem_feltsOf hc
  constructor
  · intro h h0
    obtain ⟨a, ha, hpos⟩ := List.any_eq_true.1 h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hco := congrFun (FqLA.coord_dec_of_length_le hF hlen.le) ⟨k, hlen ▸ hk⟩
    rw [h0, map_zero, List.getD_eq_getElem _ _ hk] at hco
    have hdvd : F.p ∣ c[k] := (ZMod.natCast_eq_zero_iff _ _).1 hco.symm
    have := hlt _ (List.getElem_mem hk)
    have := Nat.eq_zero_of_dvd_of_lt hdvd this
    simp at hpos; omega
  · intro h
    by_contra hz
    simp only [isNZ, Bool.not_eq_true, List.any_eq_false, decide_eq_true_eq, not_lt,
      Nat.le_zero] at hz
    have : c = zeroE F.deg := List.eq_replicate_iff.2 ⟨hlen, fun a ha => hz a ha⟩
    exact h (this ▸ dec_zeroE _)

omit hF in
/-- Membership in `glGens`. -/
theorem mem_glGens {p f budget k : ℕ} {A : FMat} (hA : A ∈ glGens p f budget k) :
    (∃ i < k, ∃ j < k, i ≠ j ∧ ∃ c ∈ feltsOf p f budget, A = transvM f k i j c) ∨
      (∃ i < k, ∃ c ∈ feltsOf p f budget, isNZ c = true ∧ A = diagM f k i c) := by
  rcases List.mem_append.1 hA with h | h
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
    split_ifs at h with hij
    · simp at h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact Or.inl ⟨i, List.mem_range.1 hi, j, List.mem_range.1 hj, hij, c, hc, rfl⟩
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    obtain ⟨hc, hnz⟩ := List.mem_filter.1 hc
    exact Or.inr ⟨i, List.mem_range.1 hi, c, hc, hnz, rfl⟩

omit hF in
theorem transvM_mem_glGens {p f budget k i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j)
    {c : FElt} (hc : c ∈ feltsOf p f budget) : transvM f k i j c ∈ glGens p f budget k :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2
    ⟨j, List.mem_range.2 hj, by simp only [hij, ↓reduceIte]; exact List.mem_map.2 ⟨c, hc, rfl⟩⟩⟩)

omit hF in
theorem diagM_mem_glGens {p f budget k i : ℕ} (hi : i < k) {c : FElt}
    (hc : c ∈ feltsOf p f budget) (hnz : isNZ c = true) : diagM f k i c ∈ glGens p f budget k :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, hnz⟩, rfl⟩⟩)

/-- **The listed generators generate `GL(k, q)`** when `q ≤ budget` (or `k = 0`). -/
theorem closure_glGens {k budget : ℕ} (hb : 0 < k → F.p ^ F.deg ≤ budget) :
    Subgroup.closure {g : GL (Fin k) F.K | ∃ A ∈ glGens F.p F.deg budget k,
      (g : Matrix (Fin k) (Fin k) F.K) = decMat F.dec k k A} = ⊤ := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  refine gl_closure_eq_top (K := F.K) _ (fun i j hij c g hg => ?_) (fun i c hc g hg => ?_)
  · obtain ⟨c', hc', rfl⟩ := exists_mem_feltsOf hF (hb (i.pos)) c
    refine ⟨_, transvM_mem_glGens i.2 j.2 (fun h => hij (Fin.ext h)) hc', ?_⟩
    rw [hg, decMat_transvM i.2 j.2 (fun h => hij (Fin.ext h))]
  · obtain ⟨c', hc', rfl⟩ := exists_mem_feltsOf hF (hb (i.pos)) c
    refine ⟨_, diagM_mem_glGens i.2 hc' ((isNZ_iff hF hc').2 hc), ?_⟩
    rw [hg, decMat_diagM i.2]

end Sem

/-! ### The instance of `tensor:three-tensor` -/

section Inst

variable {F : FieldPres}

/-- A matrix built entrywise from well-formed field elements is well formed. -/
theorem wfMat_build {p f k : ℕ} (E : ℕ → ℕ → FElt)
    (hE : ∀ r < k, ∀ s < k, (E r s).length = f ∧ ∀ a ∈ E r s, a < p) :
    WellFormedMat p f k k ((List.range k).map fun r => (List.range k).map fun s => E r s) := by
  refine ⟨by simp, fun row hrow => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
  exact hE r (List.mem_range.1 hr) s (List.mem_range.1 hs)

theorem wf_oneE {p f : ℕ} (hp : 1 < p) (hf : 1 ≤ f) :
    (oneE f).length = f ∧ ∀ a ∈ oneE f, a < p := by
  refine ⟨by simp [oneE]; omega, fun a ha => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hp
  · rw [(List.eq_of_mem_replicate ha)]; omega

theorem wf_zeroE {p f : ℕ} (hp : 1 < p) : (zeroE f).length = f ∧ ∀ a ∈ zeroE f, a < p :=
  ⟨by simp [zeroE], fun a ha => by rw [List.eq_of_mem_replicate ha]; omega⟩

theorem wf_idM {p f k : ℕ} (hp : 1 < p) (hf : 1 ≤ f) : WellFormedMat p f k k (idM f k) :=
  wfMat_build _ fun r _ s _ => by
    split_ifs
    · exact wf_oneE hp hf
    · exact wf_zeroE hp

theorem wf_of_mem_glGens {p f budget k : ℕ} (hp : 1 < p) (hf : 1 ≤ f) {A : FMat}
    (hA : A ∈ glGens p f budget k) : WellFormedMat p f k k A := by
  rcases mem_glGens hA with ⟨i, -, j, -, -, c, hc, rfl⟩ | ⟨i, -, c, hc, -, rfl⟩
  · refine wfMat_build _ fun r _ s _ => ?_
    split_ifs
    · exact wf_oneE hp hf
    · exact wf_of_mem_feltsOf hc
    · exact wf_zeroE hp
  · refine wfMat_build _ fun r _ s _ => ?_
    split_ifs
    · exact wf_of_mem_feltsOf hc
    · exact wf_oneE hp hf
    · exact wf_zeroE hp

/-- The listed generators decode to invertible matrices. -/
theorem exists_unit_of_mem_glGens (hF : F.Valid) {k budget : ℕ} {A : FMat}
    (hA : A ∈ glGens F.p F.deg budget k) :
    ∃ g : GL (Fin k) F.K, (g : Matrix (Fin k) (Fin k) F.K) = decMat F.dec k k A := by
  rcases mem_glGens hA with ⟨i, hi, j, hj, hij, c, hc, rfl⟩ | ⟨i, hi, c, hc, hnz, rfl⟩
  · rw [decMat_transvM hi hj hij]
    have hdet : IsUnit (transvection (⟨i, hi⟩ : Fin k) ⟨j, hj⟩ (F.dec c)).det := by
      rw [det_transvection_of_ne _ _ (fun h => hij (Fin.mk.inj_iff.1 h))]
      exact isUnit_one
    exact ⟨nonsingInvUnit _ hdet, rfl⟩
  · rw [decMat_diagM hi]
    have hc0 := (isNZ_iff hF hc).1 hnz
    refine ⟨nonsingInvUnit (diagonal (Pi.mulSingle (⟨i, hi⟩ : Fin k) (F.dec c))) ?_, rfl⟩
    rw [det_diagonal]
    have := Fact.mk hF.prime
    have := Fact.mk hF.irreducible
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun r _ => ?_)
    by_cases hr : r = ⟨i, hi⟩
    · subst hr; simpa using hc0
    · rw [Pi.mulSingle_eq_of_ne hr]; exact one_ne_zero

variable {I : TI3Inst}

theorem toCoset_gens {t : MatTriple} (ht : t ∈ (toCoset I).gens) :
    (∃ A ∈ glGens I.field.p I.field.deg I.budget I.l,
      t = (A, idM I.field.deg I.m, idM I.field.deg I.n)) ∨
    (∃ A ∈ glGens I.field.p I.field.deg I.budget I.m,
      t = (idM I.field.deg I.l, A, idM I.field.deg I.n)) ∨
    (∃ A ∈ glGens I.field.p I.field.deg I.budget I.n,
      t = (idM I.field.deg I.l, idM I.field.deg I.m, A)) := by
  simp only [toCoset, tripleGens, List.mem_append, List.mem_map] at ht
  rcases ht with (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩) | ⟨A, hA, rfl⟩
  · exact Or.inl ⟨A, hA, rfl⟩
  · exact Or.inr (Or.inl ⟨A, hA, rfl⟩)
  · exact Or.inr (Or.inr ⟨A, hA, rfl⟩)

/-- **The instance of `tensor:three-tensor` is valid.** -/
theorem toCoset_valid (hI : I.Valid) : (toCoset I).Valid := by
  obtain ⟨⟨hF, hA, hB⟩, hb⟩ := hI
  have hp : 1 < I.field.p := hF.prime.one_lt
  have hf : 1 ≤ I.field.deg := hF.deg_pos
  refine ⟨hF, hB, hA, fun t ht => ?_, fun t ht => ?_, hb⟩
  · rcases toCoset_gens ht with ⟨A, hA', rfl⟩ | ⟨A, hA', rfl⟩ | ⟨A, hA', rfl⟩
    · obtain ⟨u, hu⟩ := exists_unit_of_mem_glGens hF hA'
      exact ⟨(u, 1, 1), hu, (decMat_idM _ _).symm, (decMat_idM _ _).symm⟩
    · obtain ⟨u, hu⟩ := exists_unit_of_mem_glGens hF hA'
      exact ⟨(1, u, 1), (decMat_idM _ _).symm, hu, (decMat_idM _ _).symm⟩
    · obtain ⟨u, hu⟩ := exists_unit_of_mem_glGens hF hA'
      exact ⟨(1, 1, u), (decMat_idM _ _).symm, (decMat_idM _ _).symm, hu⟩
  · rcases toCoset_gens ht with ⟨A, hA', rfl⟩ | ⟨A, hA', rfl⟩ | ⟨A, hA', rfl⟩
    · exact ⟨wf_of_mem_glGens hp hf hA', wf_idM hp hf, wf_idM hp hf⟩
    · exact ⟨wf_idM hp hf, wf_of_mem_glGens hp hf hA', wf_idM hp hf⟩
    · exact ⟨wf_idM hp hf, wf_idM hp hf, wf_of_mem_glGens hp hf hA'⟩

/-- `q ≤ budget` when some dimension is positive. -/
theorem q_le_budget (hI : I.Valid) (hpos : 0 < I.l + I.m + I.n) :
    I.field.p ^ I.field.deg ≤ I.budget := by
  have hq : 1 ≤ I.field.q := Nat.one_le_pow _ _ hI.1.1.prime.pos
  calc I.field.p ^ I.field.deg = I.field.q ^ 1 := by rw [pow_one]; rfl
    _ ≤ I.field.q ^ (I.l + I.m + I.n) := Nat.pow_le_pow_right hq hpos
    _ ≤ I.budget := hI.2

/-- **The generators of the instance generate the whole group** `Γ = GL(ℓ) × GL(m) × GL(n)`. -/
theorem toCoset_Γin (hI : I.Valid) : (toCoset I).Γin = ⊤ := by
  have hF := hI.1.1
  set Gen := {g : (toCoset I).G | ∃ t ∈ (toCoset I).gens, (toCoset I).Codes t g}
  have hsub : ∀ {k : ℕ} (φ : GL (Fin k) I.field.K →* (toCoset I).G),
      (∀ A ∈ glGens I.field.p I.field.deg I.budget k, ∀ g : GL (Fin k) I.field.K,
        (g : Matrix (Fin k) (Fin k) I.field.K) = decMat I.field.dec k k A → φ g ∈ Gen) →
      (0 < k → I.field.p ^ I.field.deg ≤ I.budget) → ∀ g, φ g ∈ (toCoset I).Γin := by
    intro k φ hφ hb g
    have hg : g ∈ Subgroup.closure {g : GL (Fin k) I.field.K | ∃ A ∈ glGens I.field.p
        I.field.deg I.budget k,
          (g : Matrix (Fin k) (Fin k) I.field.K) = decMat I.field.dec k k A} :=
      (closure_glGens hF hb).symm ▸ Subgroup.mem_top g
    have : (Subgroup.closure {g : GL (Fin k) I.field.K | ∃ A ∈ glGens I.field.p I.field.deg
        I.budget k, (g : Matrix (Fin k) (Fin k) I.field.K) = decMat I.field.dec k k A}).map φ ≤
        (toCoset I).Γin := by
      rw [MonoidHom.map_closure, TI3CosetInst.Γin, Subgroup.closure_le]
      rintro _ ⟨g, ⟨A, hA, hgA⟩, rfl⟩
      exact Subgroup.subset_closure (hφ A hA g hgA)
    exact this ⟨g, hg, rfl⟩
  have h1 := hsub (MonoidHom.inl _ _) (fun A hA g hg => ⟨_, List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨A, hA, rfl⟩)), hg, (decMat_idM _ _).symm,
      (decMat_idM _ _).symm⟩)
    (fun hk => q_le_budget hI (by have : (toCoset I).n₁ = I.l := rfl; omega))
  have h2 := hsub ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _)) (fun A hA g hg => ⟨_,
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨A, hA, rfl⟩)),
      (decMat_idM _ _).symm, hg, (decMat_idM _ _).symm⟩)
    (fun hk => q_le_budget hI (by have : (toCoset I).n₂ = I.m := rfl; omega))
  have h3 := hsub ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _)) (fun A hA g hg => ⟨_,
      List.mem_append_right _ (List.mem_map.2 ⟨A, hA, rfl⟩), (decMat_idM _ _).symm,
      (decMat_idM _ _).symm, hg⟩)
    (fun hk => q_le_budget hI (by have : (toCoset I).n₃ = I.n := rfl; omega))
  refine eq_top_iff.2 fun g _ => ?_
  have e : g = MonoidHom.inl _ _ g.1 * (MonoidHom.inr _ _).comp (MonoidHom.inl _ _) g.2.1 *
      (MonoidHom.inr _ _).comp (MonoidHom.inr _ _) g.2.2 := by
    obtain ⟨a, b, c⟩ := g
    simp
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (h1 _) (h2 _)) (h3 _)

/-- **The answer of `tensor:three-tensor` decides `thm:tensor-iso`.** -/
theorem spec_of_coset (hI : I.Valid) {out : TI3CosetInst.Out} (h : (toCoset I).Spec out) :
    I.Spec out.isSome := by
  have hΓ := toCoset_Γin hI
  have hiso : I.Iso ↔ ∃ g : (toCoset I).G, g • (toCoset I).src = (toCoset I).tgt :=
    def_3TI_iff_orbit _ _
  unfold TI3Inst.Spec
  rw [hiso]
  rcases out with _ | ⟨w, gs⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro g hg
    exact h g (hΓ ▸ Subgroup.mem_top g) hg
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨w', -, -, hw', -⟩ := h
    exact ⟨w', hw'⟩

end Inst

/-- **`thm:tensor-iso` from `tensor:three-tensor`** (`thm:tensor-iso`, `tensor:problem-and-main-results`): run the
algorithm of `tensor:three-tensor` with the generators `tripleGens` of the whole group
`Γ = GL(ℓ) × GL(m) × GL(n)` (there are at most `(ℓ² + m² + n²) q` of them), source `B` and
target `A`, and answer whether the transporter is nonempty. -/
theorem thm_tensor_iso_of
    (h : ∃ alg : TI3CosetInst → TI3CosetInst.Out,
      ComputableInPolyTime alg TI3CosetInst.enc TI3CosetInst.encOut ∧
        ∀ I : TI3CosetInst, I.Valid → I.Spec (alg I)) :
    ∃ alg : TI3Inst → Bool,
      ComputableInPolyTime alg TI3Inst.enc encBool ∧ ∀ I : TI3Inst, I.Valid → I.Spec (alg I) := by
  obtain ⟨tti, hpt, hspec⟩ := h
  refine ⟨fun I => (tti (toCoset I)).isSome, ?_, fun I hI => spec_of_coset hI
    (hspec _ (toCoset_valid hI))⟩
  exact ComputableInPolyTime.optionIsSome (encB := encPair TI3CosetInst.encTriple
    (encList TI3CosetInst.encTriple)) (hpt.comp toCoset_polyTime)

end GroupIso.ThreeTensor.TTI
