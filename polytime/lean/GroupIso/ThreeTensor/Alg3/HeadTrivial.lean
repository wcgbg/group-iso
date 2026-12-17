import GroupIso.ThreeTensor.Alg3.HeadInst
import GroupIso.ThreeTensor.Alg2.Fibre

/-!
# The comparison on the semisimple head when `D = 1`

`tensor:completing-equation-m`: "If `D = 1`, the coset comparisons are simply equality tests." When every
generator of `Ĥ` acts trivially on every natural module (`natTriv`), every element of `Ĥ` acts
trivially on `M = N/P` with zero cocycle (`HeadInst.Valid.kernel`), so the transporter is all of
`Ĥ` when `x ≡ y` modulo `P`, and empty otherwise.

* `isIdP`, `natTriv`: the test `D = 1` on the listed natural matrices, with `natTriv_true` and
  `natTriv_false` (the latter gives `HeadInst.NonTrivial`).
* `trivAlg`: the equality test; `trivAlg_spec`, `trivAlg_polyTime`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso Matrix
open GroupIso.GroupIsoSec.CohomAlg2

/-! ### Definitions -/

/-- Whether the listed `d × d` matrix is the identity over `F_p`. -/
def isIdP (p d : ℕ) (A : FMat) : Bool :=
  (List.range d).all fun i => (List.range d).all fun j =>
    md p (elt A i j) == md p (if i = j then 1 else 0)

/-- The test `D = 1`: every listed natural matrix of every generator is the identity. -/
def natTriv (y : HeadInst) : Bool :=
  y.natReps.all fun r => (List.range y.natDims.length).all fun k =>
    isIdP y.p (y.natDims.getD k 0) (r.getD k [])

/-- **The equality test** (`tensor:completing-equation-m`): the transporter is all of `Ĥ` (witness `1`,
the generators of `Ĥ`) when `x - y ∈ P`, and empty otherwise. -/
def trivAlg (y : HeadInst) : TransOut :=
  if FpLA.memSpan y.p y.base.x.length y.base.P
      (vecAddP y.p y.base.x.length y.base.x (vecNegP y.p y.base.x.length y.base.y)) then
    some (List.range y.base.m, y.base.gens)
  else none

/-! ### The test `D = 1` -/

section Test

variable {p : ℕ} [Fact p.Prime]

theorem md_eq_val (x : ℕ) : md p x = (x : ZMod p).val := by
  rw [md_eq, ZMod.val_natCast]

theorem isIdP_iff (d : ℕ) (A : FMat) :
    isIdP p d A = true ↔ decMat (decFp p) d d A = 1 := by
  simp only [isIdP, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h
    ext i j
    have hij := h i i.2 j j.2
    rw [md_eq_val, md_eq_val] at hij
    have e := congrArg (fun n : ℕ => (n : ZMod p)) hij
    simp only [ZMod.natCast_val, ZMod.cast_id', id] at e
    show ((elt A i j : ℕ) : ZMod p) = (1 : Matrix (Fin d) (Fin d) (ZMod p)) i j
    rw [e, Matrix.one_apply]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  · intro h i hi j hj
    have e := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
    change ((elt A i j : ℕ) : ZMod p) = (1 : Matrix (Fin d) (Fin d) (ZMod p)) ⟨i, hi⟩ ⟨j, hj⟩ at e
    rw [Matrix.one_apply] at e
    rw [md_eq_val, md_eq_val, e]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]

end Test

namespace HeadInst

variable {y : HeadInst} (hy : y.Valid)

include hy in
/-- **`D = 1`**: if the test succeeds, every representation of `Ĥ` on the natural modules with the
listed matrices is trivial. -/
theorem natTriv_true (h : natTriv y = true) {ρN} (hρN : y.NatRepOK ρN) (k : ℕ)
    (hk : k < y.natDims.length) : ρN k = 1 := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  simp only [natTriv, List.all_eq_true, List.mem_range] at h
  refine Alg2.homOnGens_unique' (hρN k hk) fun j hj σ hσ => ?_
  have hj' : j < y.natReps.length := by rw [hy.natReps_len]; exact hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
  exact ((isIdP_iff _ _).1 (h _ (List.getElem_mem hj') k hk)).symm

include hy in
/-- **`D ≠ 1`**: if the test fails, some generator of `Ĥ` acts nontrivially on some natural
module. -/
theorem natTriv_false (h : natTriv y = false) : y.NonTrivial := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  obtain ⟨ρN, hρN⟩ := hy.natRep
  rw [natTriv, List.all_eq_false] at h
  obtain ⟨r, hr, h'⟩ := h
  rw [Bool.not_eq_true, List.all_eq_false] at h'
  obtain ⟨k, hk, hid⟩ := h'
  rw [List.mem_range] at hk
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hr
  have hj : j < y.base.gens.length := by rw [← hy.natReps_len]; exact hj'
  obtain ⟨σ, hσ⟩ := hy.base.2.2.perms _ (List.getElem_mem hj)
  refine ⟨ρN, hρN, k, hk, ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩, fun h1 => ?_⟩
  have e := hρN k hk j hj σ hσ
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map] at e
  exact hid ((isIdP_iff _ _).2 (e.symm.trans h1))

end HeadInst

/-! ### Correctness of the equality test -/

namespace HeadInst

variable {y : HeadInst} (hy : y.Valid)

include hy in
/-- When `D = 1`, every element of `Ĥ` acts on `x + P` as the identity:
`α_g(x) - y ≡ x - y` modulo `P`. -/
theorem triv_mem_iff (h : natTriv y = true) {ρ} (hρ : y.base.RepOK (decFp y.p) ρ) {ch}
    (hch : y.base.CocycleOK (decFp y.p) ρ ch) (g : y.base.H) :
    (y.base.L ρ g).mulVec (decVec (decFp y.p) y.base.D y.base.x) + ch g -
        decVec (decFp y.p) y.base.D y.base.y ∈ y.base.Psp (decFp y.p) ↔
      decVec (decFp y.p) y.base.D y.base.x - decVec (decFp y.p) y.base.D y.base.y ∈
        y.base.Psp (decFp y.p) := by
  obtain ⟨ρN, hρN⟩ := hy.natRep
  have htriv : ∀ k < y.natDims.length, ρN k g = 1 := fun k hk => by
    rw [natTriv_true hy h hρN k hk]; rfl
  obtain ⟨hL, hc⟩ := hy.kernel ρ hρ ρN hρN g htriv
  have hx := hL _ hy.base.2.2.x_mem
  have hcg := hc ch hch
  set X := decVec (decFp y.p) y.base.D y.base.x
  set Y := decVec (decFp y.p) y.base.D y.base.y
  have e : (y.base.L ρ g).mulVec X + ch g - Y =
      (X - Y) + (((y.base.L ρ g).mulVec X - X) + ch g) := by
    abel
  rw [e]
  exact Submodule.add_mem_iff_left _ (add_mem hx hcg)

include hy in
/-- **Correctness of the equality test** when `D = 1` (`tensor:completing-equation-m`). -/
theorem trivAlg_spec (h : natTriv y = true) : y.base.SpecFp (trivAlg y) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  intro ρ hρ ch hch
  have hD : y.base.x.length = y.base.D := (hy.base.2.2.vecs_wf y.base.x (by simp)).1
  have hmem : FpLA.memSpan y.p y.base.x.length y.base.P
      (vecAddP y.p y.base.x.length y.base.x (vecNegP y.p y.base.x.length y.base.y)) = true ↔
      decVec (decFp y.p) y.base.D y.base.x - decVec (decFp y.p) y.base.D y.base.y ∈
        y.base.Psp (decFp y.p) := by
    rw [FpLA.memSpan_iff, hD, decVec_vecAddP, decVec_vecNegP, ← sub_eq_add_neg]
    rfl
  have hperms := hy.base.2.2.perms
  unfold trivAlg
  split_ifs with hs
  · have hXY := hmem.1 hs
    have hT : ∀ σ ∈ y.base.H, σ ∈ y.base.Trans (decFp y.p) ρ ch := fun σ hσ =>
      ⟨⟨σ, hσ⟩, rfl, (triv_mem_iff hy h hρ hch ⟨σ, hσ⟩).2 hXY⟩
    have hgs := Alg.forall₂_decPerm hperms
    refine ⟨1, permRep_range, y.base.H.one_mem, hT 1 y.base.H.one_mem,
      y.base.gens.map (decPerm y.base.m), hgs, fun g hg => ?_, fun g => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      obtain ⟨σ, hσ⟩ := hperms l hl
      rw [decPerm_eq hσ]
      exact mem_genGroup_of_permRep hl hσ
    · rw [← Alg2.genGroup_eq_closure_of_forall₂ hgs]
      refine ⟨fun hg => ⟨hg, ?_⟩, fun hg => hg.1⟩
      rw [one_mul]
      exact hT g hg
  · rintro σ - ⟨g, -, hm⟩
    exact hs (hmem.2 ((triv_mem_iff hy h hρ hch g).1 hm))

end HeadInst

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem memSpan_polyTime' {p n : γ → ℕ} {vs : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec))
    (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun x => FpLA.memSpan (p x) (n x) (vs x) (w x)) enc encBool :=
  FpLA.memSpan_polyTime.comp (g := fun x => (p x, n x, vs x, w x)) (hp.prod (hn.prod (hvs.prod hw)))

theorem isIdP_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => isIdP x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encBool := by
  unfold isIdP
  polytime

@[fun_prop]
theorem isIdP_polyTime' {p d : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => isIdP (p x) (d x) (A x)) enc encBool :=
  isIdP_polyTime.comp (g := fun x => (p x, d x, A x)) (hp.prod (hd.prod hA))

end PolyTime

/-- The test `D = 1` on the components. -/
def natTrivT (x : ℕ × List ℕ × List (List FMat)) : Bool :=
  x.2.2.all fun r => (List.range x.2.1.length).all fun k =>
    isIdP x.1 (x.2.1.getD k 0) (r.getD k [])

theorem natTrivT_polyTime : ComputableInPolyTime natTrivT
    (encPair encUnary (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))))
    encBool := by
  unfold natTrivT
  polytime

/-- The equality test on an instance. -/
def trivB (I : QTMTInst) : TransOut :=
  if FpLA.memSpan I.field.p I.x.length I.P
      (vecAddP I.field.p I.x.length I.x (vecNegP I.field.p I.x.length I.y)) then
    some (List.range I.m, I.gens)
  else none

/-- The equality test on the tuple form of an instance. -/
def trivT (t : QTMTInst.Tuple) : TransOut :=
  if FpLA.memSpan t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.1
      (vecAddP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.2.2.2.1
        (vecNegP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.2.2.2.2.1)) then
    some (List.range t.2.1, t.2.2.1)
  else none

theorem trivT_polyTime : ComputableInPolyTime trivT Alg2.encQT QTMTInst.encOut := by
  unfold trivT
  exact ite' (by polytime) (by polytime) (const _)

theorem trivB_eq : trivB = trivT ∘ QTMTInst.equivTuple := funext fun _ => rfl

theorem trivB_polyTime : ComputableInPolyTime trivB QTMTInst.enc QTMTInst.encOut := by
  rw [trivB_eq]
  exact trivT_polyTime.comp Alg2.qtup_polyTime

theorem natTriv_polyTime : ComputableInPolyTime natTriv HeadInst.enc encBool := by
  have h : ComputableInPolyTime (fun y : HeadInst => (y.p, y.natDims, y.natReps)) HeadInst.enc
      (encPair encUnary (encPair (encList encUnary) (encList (encList QTMTInst.encFMat)))) :=
    (Alg2.qp_polyTime.comp headBase_polyTime).prod ((snd _ _).comp headTriple_polyTime)
  exact natTrivT_polyTime.comp h

theorem trivAlg_polyTime : ComputableInPolyTime trivAlg HeadInst.enc QTMTInst.encOut :=
  trivB_polyTime.comp headBase_polyTime


end GroupIso.ThreeTensor.Alg3
