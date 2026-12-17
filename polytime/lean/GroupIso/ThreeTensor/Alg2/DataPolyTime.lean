import GroupIso.ThreeTensor.Alg2.Data

/-!
# The action data of elements of `H`: polynomial time

`adataOf_polyTime`: the data of a listed element (`Data.lean`) are computed in polynomial time,
for a polynomial-time membership algorithm. The operations return data in normal form, of size
polynomial in the parameters (`size_adOne`, `size_adMul`, `size_adInv`), so the evaluation of
straight-line programs (`GroupIso.GroupIsoSec.CohomAlg2.slpEval_polyTime`) applies.

The bounded nested lists (`BL`, `BV`, `BM`, `BLM`) and their size bounds are copies of the
generic part of `GroupIsoSec/CohomTransport/Restrict/Size.lean`, which lies downstream of
`thm:deg3`.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2

/-! ### Encodings -/

/-- The encoding of the matrices of an element. -/
abbrev encRData : RData ↪ List Bool := encPair (encList encFMat) (encList encFMat)

/-- The encoding of the data of an element. -/
abbrev encAData : AData ↪ List Bool := encPair encRData encFVec

/-- The encoding of the parameters `(p, dims, D, shape)`. -/
abbrev encAPar : APar ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair encUnary encShapeT))

/-- The tuple encoding of `QTMTInst`. -/
abbrev encQT : QTMTInst.Tuple ↪ List Bool := MTC.Alg.encQTup

theorem qtup_polyTime : ComputableInPolyTime QTMTInst.equivTuple QTMTInst.enc encQT :=
  of_eq fun _ => rfl

theorem qtupSymm_polyTime : ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
  of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem qx_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.x) QTMTInst.enc encFVec := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.1) encQT encFVec := by
    polytime
  exact h.comp qtup_polyTime

theorem qy_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.y) QTMTInst.enc encFVec := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.2.1) encQT
      encFVec := by
    polytime
  exact h.comp qtup_polyTime

theorem qp_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.field.p) QTMTInst.enc
    encUnary := by
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.1.1) encQT encUnary := by
    polytime
  exact h.comp qtup_polyTime

/-! ### The operations -/

theorem adOne_polyTime : ComputableInPolyTime adOne encAPar encAData := by
  unfold adOne rdOne
  polytime

theorem adMul_polyTime : ComputableInPolyTime (fun x : APar × AData × AData => adMul x.1 x.2.1 x.2.2)
    (encPair encAPar (encPair encAData encAData)) encAData := by
  unfold adMul rdMul lMat
  polytime

theorem adInv_polyTime : ComputableInPolyTime (fun x : APar × AData => adInv x.1 x.2)
    (encPair encAPar encAData) encAData := by
  unfold adInv rdInv lMat
  polytime

/-! ### Bounded nested lists -/

/-- A list of naturals of length and entries at most `N`. -/
def BL (N : ℕ) (l : List ℕ) : Prop := l.length ≤ N ∧ ∀ x ∈ l, x ≤ N

/-- A vector of length at most `N` with entries `BL N`. -/
def BV (N : ℕ) (v : FVec) : Prop := v.length ≤ N ∧ ∀ e ∈ v, BL N e

/-- A matrix with at most `N` rows `BV N`. -/
def BM (N : ℕ) (A : FMat) : Prop := A.length ≤ N ∧ ∀ r ∈ A, BV N r

/-- At most `N` matrices `BM N`. -/
def BLM (N : ℕ) (as : List FMat) : Prop := as.length ≤ N ∧ ∀ A ∈ as, BM N A

theorem step_le {L b N c k : ℕ} (hL : L ≤ N + 1) (hb : b ≤ c * (N + 1) ^ k) :
    L * (2 * b + 1) ≤ (2 * c + 1) * (N + 1) ^ (k + 1) := by
  have h1 : 1 ≤ (N + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  calc L * (2 * b + 1) ≤ (N + 1) * (2 * (c * (N + 1) ^ k) + (N + 1) ^ k) :=
        Nat.mul_le_mul hL (by omega)
    _ = (2 * c + 1) * (N + 1) ^ (k + 1) := by ring

theorem size_BL {N : ℕ} {l : List ℕ} (h : BL N l) :
    (encList encUnary l).length ≤ 3 * (N + 1) ^ 2 := by
  refine (length_encList_le encUnary l (b := 1 * (N + 1) ^ 1) fun x hx => ?_).trans
    ((step_le (h.1.trans (by omega)) le_rfl).trans (by norm_num))
  simpa using (h.2 x hx).trans (by omega)

theorem size_BV {N : ℕ} {v : FVec} (h : BV N v) : (encFVec v).length ≤ 7 * (N + 1) ^ 3 :=
  (length_encList_le _ v fun e he => size_BL (h.2 e he)).trans
    ((step_le (h.1.trans (by omega)) le_rfl).trans (by norm_num))

theorem size_BM {N : ℕ} {A : FMat} (h : BM N A) : (encFMat A).length ≤ 15 * (N + 1) ^ 4 :=
  (length_encList_le _ A fun r hr => size_BV (h.2 r hr)).trans
    ((step_le (h.1.trans (by omega)) le_rfl).trans (by norm_num))

theorem size_BLM {N : ℕ} {as : List FMat} (h : BLM N as) :
    (encList encFMat as).length ≤ 31 * (N + 1) ^ 5 :=
  (length_encList_le _ as fun A hA => size_BM (h.2 A hA)).trans
    ((step_le (h.1.trans (by omega)) le_rfl).trans (by norm_num))

theorem BV_singletons {N k : ℕ} (hN : 1 ≤ N) {f : ℕ → ℕ} (hk : k ≤ N) (hf : ∀ i < k, f i ≤ N) :
    BV N ((List.range k).map fun i => [f i]) := by
  refine ⟨by simpa using hk, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  exact ⟨by simpa using hN, fun x hx => by
    rw [List.mem_singleton.1 hx]; exact hf i (List.mem_range.1 hi)⟩

theorem BM_grid {N d : ℕ} (hN : 1 ≤ N) {f : ℕ → ℕ → ℕ} (hd : d ≤ N) (hf : ∀ i j, f i j ≤ N) :
    BM N ((List.range d).map fun i => (List.range d).map fun j => [f i j]) := by
  refine ⟨by simpa using hd, fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact BV_singletons hN hd fun j _ => hf i j

theorem BLM_map_range {N s : ℕ} {F : ℕ → FMat} (hs : s ≤ N) (hF : ∀ k < s, BM N (F k)) :
    BLM N ((List.range s).map F) := by
  refine ⟨by simpa using hs, fun A hA => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hA
  exact hF k (List.mem_range.1 hk)

theorem dotP_le (p n : ℕ) (r v : FVec) : dotP p n r v ≤ p := by
  have key : ∀ (l : List ℕ) (a : ℕ), a ≤ p → l.foldl (dotStep p r v) a ≤ p := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons x l ih => intro a _; exact ih _ (md_le _ _)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · unfold dotP
    have : ∀ (l : List ℕ) (a : ℕ), a = 0 → l.foldl (dotStep 0 r v) a = 0 := by
      intro l
      induction l with
      | nil => intro a h; exact h
      | cons x l ih => intro a _; exact ih _ (by simp [dotStep, md])
    rw [this _ 0 rfl]
  · exact key _ 0 (Nat.zero_le _)

theorem BM_matMulP {N p d : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hd : d ≤ N) (A B : FMat) :
    BM N (matMulP p d A B) :=
  BM_grid hN hd fun _ _ => (dotP_le _ _ _ _).trans hp

theorem BM_normMatP {N p d : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hd : d ≤ N) (A : FMat) :
    BM N (normMatP p d A) :=
  BM_grid hN hd fun _ _ => (md_le _ _).trans hp

theorem BM_idMatP {N p d : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hd : d ≤ N) :
    BM N (idMatP p d) :=
  BM_grid hN hd fun _ _ => (md_le _ _).trans hp

theorem BV_vecAddP {N p D : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hD : D ≤ N) (u v : FVec) :
    BV N (vecAddP p D u v) :=
  BV_singletons hN hD fun _ _ => (md_le _ _).trans hp

theorem BV_vecNegP {N p D : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hD : D ≤ N) (u : FVec) :
    BV N (vecNegP p D u) :=
  BV_singletons hN hD fun _ _ => (md_le _ _).trans hp

theorem BV_normVecP {N p D : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hD : D ≤ N) (u : FVec) :
    BV N (normVecP p D u) :=
  BV_singletons hN hD fun _ _ => (md_le _ _).trans hp

/-! ### The parameters bound their components -/

section Par

variable (par : APar)

theorem apar_N_pos : 1 ≤ (encAPar par).length := by
  simp only [encAPar, length_encPair]; omega

theorem apar_p_le : par.1 ≤ (encAPar par).length := by
  simp only [encAPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem apar_D_le : par.2.2.1 ≤ (encAPar par).length := by
  simp only [encAPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem apar_dims_len_le : par.2.1.length ≤ (encAPar par).length := by
  have := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) par.2.1
  simp only [encAPar, length_encPair]; omega

theorem apar_dims_le (k : ℕ) : par.2.1.getD k 0 ≤ (encAPar par).length := by
  by_cases hk : k < par.2.1.length
  · rw [List.getD_eq_getElem _ _ hk]
    have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      par.2.1 _ (List.getElem_mem hk)
    simp only [encUnary_apply, List.length_replicate] at this
    simp only [encAPar, length_encPair]; omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact Nat.zero_le _

theorem size_AD {N : ℕ} {a : AData} (h1 : BLM N a.1.1) (h2 : BLM N a.1.2) (h3 : BV N a.2) :
    (encAData a).length ≤ 200 * (N + 1) ^ 5 := by
  have e1 := size_BLM h1
  have e2 := size_BLM h2
  have e3 := size_BV h3
  have p3 : (N + 1) ^ 3 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p1 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  simp only [encAData, encRData, length_encPair]
  omega

theorem size_adOne : (encAData (adOne par)).length ≤ 200 * ((encAPar par).length + 1) ^ 5 := by
  have hN := apar_N_pos par
  have hp := apar_p_le par
  refine size_AD ?_ ?_ (BV_normVecP hN hp (apar_D_le par) _) <;>
  exact BLM_map_range (apar_dims_len_le par) fun k _ => BM_idMatP hN hp (apar_dims_le par k)

theorem size_adMul (a b : AData) :
    (encAData (adMul par a b)).length ≤ 200 * ((encAPar par).length + 1) ^ 5 := by
  have hN := apar_N_pos par
  have hp := apar_p_le par
  refine size_AD ?_ ?_ (BV_vecAddP hN hp (apar_D_le par) _ _) <;>
  exact BLM_map_range (apar_dims_len_le par) fun k _ => BM_matMulP hN hp (apar_dims_le par k) _ _

theorem size_adInv (a : AData) :
    (encAData (adInv par a)).length ≤ 200 * ((encAPar par).length + 1) ^ 5 := by
  have hN := apar_N_pos par
  have hp := apar_p_le par
  refine size_AD ?_ ?_ (BV_vecNegP hN hp (apar_D_le par) _) <;>
  exact BLM_map_range (apar_dims_len_le par) fun k _ => BM_normMatP hN hp (apar_dims_le par k) _

end Par

/-- **Evaluation of the data of elements along a straight-line program** is polynomial-time. -/
theorem slpEvalA_polyTime : ComputableInPolyTime
    (fun x : (APar × List AData) × SLP => slpEval adOne adMul adInv x.1.1 x.1.2 x.2)
    (encPair (encPair encAPar (encList encAData)) SLP.enc) (encList encAData) :=
  slpEval_polyTime adOne_polyTime adMul_polyTime adInv_polyTime
    (bound := fun par => 200 * ((encAPar par).length + 1) ^ 5)
    (PolyBounded.of_forall_le 200 5 fun _ => le_rfl) size_adOne size_adMul size_adInv

/-! ### The instance -/

/-- `aparOf` on the tuple form of instances. -/
def aparT (t : QTMTInst.Tuple) : APar :=
  (t.1.1, t.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1.length,
    untwistT t.2.2.2.2.2.1)

theorem aparOf_eq_aparT (I : QTMTInst) : aparOf I = aparT (QTMTInst.equivTuple I) := by
  simp only [aparOf, aparT, QTMTInst.equivTuple, Equiv.coe_fn_mk, shapeT]
  rfl

/-- `genAData` on the tuple form of instances. -/
def genAT (t : QTMTInst.Tuple) : List AData :=
  (List.range t.2.2.1.length).map (adGen (aparT t) t.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1)

theorem genAData_eq_genAT (I : QTMTInst) : genAData I = genAT (QTMTInst.equivTuple I) := by
  rw [genAData, genAT, ← aparOf_eq_aparT]
  rfl

theorem aparT_polyTime : ComputableInPolyTime aparT encQT encAPar := by
  unfold aparT untwistT
  polytime

theorem aparOf_polyTime : ComputableInPolyTime aparOf QTMTInst.enc encAPar := by
  have h := aparT_polyTime.comp qtup_polyTime
  convert h using 1
  funext I
  exact aparOf_eq_aparT I

theorem matAtQ_polyTime : ComputableInPolyTime
    (fun x : List (List FMat) × ℕ × ℕ => matAtQ x.1 x.2.1 x.2.2)
    (encPair (encList (encList encFMat)) (encPair encUnary encUnary)) encFMat :=
  ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []) (by polytime) []

@[fun_prop]
theorem matAtQ_polyTime' {γ : Type} {enc : γ ↪ List Bool} {L : γ → List (List FMat)}
    {g k : γ → ℕ} (hL : ComputableInPolyTime L enc (encList (encList encFMat)))
    (hg : ComputableInPolyTime g enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => matAtQ (L x) (g x) (k x)) enc encFMat :=
  matAtQ_polyTime.comp (g := fun x => (L x, g x, k x)) (hL.prod (hg.prod hk))

theorem adGen_polyTime : ComputableInPolyTime
    (fun x : APar × List (List FMat) × List FVec × ℕ => adGen x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encAPar (encPair (encList (encList encFMat)) (encPair (encList encFVec) encUnary)))
    encAData := by
  unfold adGen rdGen genMatQ
  polytime

theorem genAT_polyTime : ComputableInPolyTime genAT encQT (encList encAData) := by
  have hpar := aparT_polyTime
  have hg := adGen_polyTime
  unfold genAT
  polytime

theorem genAData_polyTime : ComputableInPolyTime genAData QTMTInst.enc (encList encAData) := by
  have h := genAT_polyTime.comp qtup_polyTime
  convert h using 1
  funext I
  exact genAData_eq_genAT I

theorem hGrp_polyTime : ComputableInPolyTime hGrp QTMTInst.enc PermGrp.enc := by
  have h1 : ComputableInPolyTime (fun t : QTMTInst.Tuple => (t.2.1, t.2.2.1)) encQT
      (encPair encUnary encPermLs) := by polytime
  have h2 : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact (h2.comp h1).comp qtup_polyTime

theorem headD_eq_getOr' {β' : Type} [Inhabited β'] (l : List β') (d : β') :
    l.headD d = getOr l 0 d := by
  rw [getOr_eq]; cases l <;> rfl

section Memb

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

/-- **The data of a listed element are computed in polynomial time.** -/
theorem adataOf_polyTime : ComputableInPolyTime (fun x : QTMTInst × List ℕ => adataOf memb x.1 x.2)
    (encPair QTMTInst.enc encPermL) encAData := by
  let E := encPair QTMTInst.enc encPermL
  have hI : ComputableInPolyTime (fun x : QTMTInst × List ℕ => x.1) E QTMTInst.enc := fst _ _
  have hP : ComputableInPolyTime (fun x : QTMTInst × List ℕ =>
      (memb (hGrp x.1, x.2)).getD ⟨[], []⟩) E SLP.enc :=
    optionGetDWithInput (hmembPT.comp (g := fun x : QTMTInst × List ℕ => (hGrp x.1, x.2))
      ((hGrp_polyTime.comp hI).prod (snd _ _))) (const _)
  have hpar := aparOf_polyTime.comp hI
  have hev := slpEvalA_polyTime.comp (g := fun x : QTMTInst × List ℕ =>
    ((aparOf x.1, genAData x.1), (memb (hGrp x.1, x.2)).getD ⟨[], []⟩))
    ((hpar.prod (genAData_polyTime.comp hI)).prod hP)
  have hone := adOne_polyTime.comp hpar
  have h := getOr_polyTime hev (const 0) hone
  convert h using 1
  funext x
  simp only [adataOf, headD_eq_getOr', Function.comp_def]

end Memb

end GroupIso.ThreeTensor.Alg2
