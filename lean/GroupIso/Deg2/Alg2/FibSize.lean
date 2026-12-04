import GroupIso.Deg2.Alg2.FibData
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# The data of group elements: sizes and polynomial time

The operations on element data (`qdOne`, `qdMul`, `qdInv`, `Deg2/Alg2/FibData.lean`) return data
in normal form: every list has length at most `N` and every entry is at most `N`, where `N` is
the encoded size of the parameters. Such data have encoded size at most `200 (N + 1)^5`
(`size_BQ`), so the evaluation of straight-line programs (`slpEval_polyTime`) is polynomial-time
(`qEvalS_polyTime`). The bounded-list lemmas repeat those of
`GroupIsoSec/CohomTransport/Restrict/Size.lean`, which cannot be imported here.
-/

namespace GroupIso.Deg2.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2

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

/-! ### Normal forms -/

theorem BL_map_range {N k : ℕ} {f : ℕ → ℕ} (hk : k ≤ N) (hf : ∀ i < k, f i ≤ N) :
    BL N ((List.range k).map f) := by
  refine ⟨by simpa using hk, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hf i (List.mem_range.1 hi)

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

theorem BM_matInvP {N p d : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hd : d ≤ N) (A : FMat) :
    BM N (matInvP p d A) :=
  BM_grid hN hd fun _ _ => (md_le _ _).trans hp


/-! ### Element data -/

/-- The encoding of the parameters `(p, dims, shape, D)`. -/
abbrev encQPar : QPar ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair encShapeT encUnary))

/-- The encoding of element data. -/
abbrev encQData : QData ↪ List Bool :=
  encPair (encList encFMat) (encPair (encList encFMat) encFVec)

/-- Element data in normal form for the bound `N`. -/
def BQ (N : ℕ) (a : QData) : Prop := BLM N a.1 ∧ BLM N a.2.1 ∧ BV N a.2.2

theorem size_BQ {N : ℕ} {a : QData} (h : BQ N a) : (encQData a).length ≤ 200 * (N + 1) ^ 5 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := size_BLM h1
  have e2 := size_BLM h2
  have e3 := size_BV h3
  have p3 : (N + 1) ^ 3 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p1 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  simp only [encQData, length_encPair]
  omega

section Par

variable (par : QPar)

theorem qpar_N_pos : 1 ≤ (encQPar par).length := by
  simp only [encQPar, length_encPair]; omega

theorem qpar_p_le : par.1 ≤ (encQPar par).length := by
  simp only [encQPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem qpar_D_le : par.2.2.2 ≤ (encQPar par).length := by
  simp only [encQPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem qpar_dims_len_le : par.2.1.length ≤ (encQPar par).length := by
  have := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) par.2.1
  simp only [encQPar, length_encPair]; omega

theorem qpar_dims_le (k : ℕ) : par.2.1.getD k 0 ≤ (encQPar par).length := by
  by_cases hk : k < par.2.1.length
  · rw [List.getD_eq_getElem _ _ hk]
    have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      par.2.1 _ (List.getElem_mem hk)
    simp only [encUnary_apply, List.length_replicate] at this
    simp only [encQPar, length_encPair]; omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact Nat.zero_le _

theorem BV_md {N p D : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hD : D ≤ N) (f : ℕ → ℕ) :
    BV N ((List.range D).map fun i => [md p (f i)]) :=
  BV_singletons hN hD fun _ _ => (md_le _ _).trans hp

theorem BQ_qdOne : BQ (encQPar par).length (qdOne par) := by
  have hN := qpar_N_pos par
  refine ⟨?_, ?_, BV_md hN (qpar_p_le par) (qpar_D_le par) _⟩ <;>
  exact BLM_map_range (qpar_dims_len_le par) fun k _ =>
    BM_idMatP hN (qpar_p_le par) (qpar_dims_le par k)

theorem BQ_qdMul (a b : QData) : BQ (encQPar par).length (qdMul par a b) := by
  have hN := qpar_N_pos par
  refine ⟨?_, ?_, BV_md hN (qpar_p_le par) (qpar_D_le par) _⟩ <;>
  exact BLM_map_range (qpar_dims_len_le par) fun k _ =>
    BM_matMulP hN (qpar_p_le par) (qpar_dims_le par k) _ _

theorem BQ_qdInv (a : QData) : BQ (encQPar par).length (qdInv par a) := by
  have hN := qpar_N_pos par
  refine ⟨?_, ?_, BV_md hN (qpar_p_le par) (qpar_D_le par) _⟩ <;>
  exact BLM_map_range (qpar_dims_len_le par) fun k _ =>
    BM_normMatP hN (qpar_p_le par) (qpar_dims_le par k) _

end Par

/-! ### Polynomial time -/

theorem qdOne_polyTime : ComputableInPolyTime qdOne encQPar encQData := by
  unfold qdOne
  polytime

theorem qdMul_polyTime : ComputableInPolyTime (fun x : QPar × QData × QData => qdMul x.1 x.2.1 x.2.2)
    (encPair encQPar (encPair encQData encQData)) encQData := by
  unfold qdMul
  polytime

theorem qdInv_polyTime : ComputableInPolyTime (fun x : QPar × QData => qdInv x.1 x.2)
    (encPair encQPar encQData) encQData := by
  unfold qdInv
  polytime

/-- **Evaluation of element data along a straight-line program** is polynomial-time. -/
theorem qEvalS_polyTime : ComputableInPolyTime
    (fun x : (QPar × List QData) × SLP => slpEval qdOne qdMul qdInv x.1.1 x.1.2 x.2)
    (encPair (encPair encQPar (encList encQData)) SLP.enc) (encList encQData) := by
  refine slpEval_polyTime qdOne_polyTime qdMul_polyTime qdInv_polyTime
    (bound := fun par => 200 * ((encQPar par).length + 1) ^ 5)
    (PolyBounded.of_forall_le 200 5 fun _ => le_rfl) (fun par => size_BQ (BQ_qdOne par))
    (fun par a b => size_BQ (BQ_qdMul par a b)) (fun par a => size_BQ (BQ_qdInv par a))

end GroupIso.Deg2.Alg2
