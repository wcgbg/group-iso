import GroupIso.GroupIsoSec.CohomTransport.Restrict.Data
import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime

/-!
# Size bounds for the action data

The operations on action data (`edOne`, `edMul`, `edInv`) return data in normal form: every
list has length at most `N` and every entry is at most `N`, where `N` is the encoded size of the
parameters (`BE`). Such data have encoded size at most `200 (N + 1)^5` (`size_BE`), so the
evaluation of straight-line programs (`slpEval_polyTime`) applies.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg

/-- The encoding of the parameters `(p, m, n, j, dims, shape, D, L)`. -/
abbrev encEPar : EPar ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList encUnary) (encPair encShapeT (encPair encUnary encUnary))))))

/-- The encoding of action data. -/
abbrev encEData : EData ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList encUnary) (encPair (encList encFMat)
    (encPair (encList encFMat) (encList encFVec))))

/-! ### Bounded nested lists -/

/-- A list of naturals of length and entries at most `N`. -/
def BL (N : ℕ) (l : List ℕ) : Prop := l.length ≤ N ∧ ∀ x ∈ l, x ≤ N

/-- A vector of length at most `N` with entries `BL N`. -/
def BV (N : ℕ) (v : FVec) : Prop := v.length ≤ N ∧ ∀ e ∈ v, BL N e

/-- A matrix with at most `N` rows `BV N`. -/
def BM (N : ℕ) (A : FMat) : Prop := A.length ≤ N ∧ ∀ r ∈ A, BV N r

/-- At most `N` matrices `BM N`. -/
def BLM (N : ℕ) (as : List FMat) : Prop := as.length ≤ N ∧ ∀ A ∈ as, BM N A

/-- At most `N` vectors `BV N`. -/
def BC (N : ℕ) (c : List FVec) : Prop := c.length ≤ N ∧ ∀ v ∈ c, BV N v

/-- Action data in normal form for the bound `N`. -/
def BE (N : ℕ) (a : EData) : Prop :=
  BL N a.1 ∧ BL N a.2.1 ∧ BLM N a.2.2.1 ∧ BLM N a.2.2.2.1 ∧ BC N a.2.2.2.2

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

theorem size_BC {N : ℕ} {c : List FVec} (h : BC N c) :
    (encList encFVec c).length ≤ 15 * (N + 1) ^ 4 :=
  (length_encList_le _ c fun v hv => size_BV (h.2 v hv)).trans
    ((step_le (h.1.trans (by omega)) le_rfl).trans (by norm_num))

theorem size_BE {N : ℕ} {a : EData} (h : BE N a) : (encEData a).length ≤ 200 * (N + 1) ^ 5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 := size_BL h1
  have e2 := size_BL h2
  have e3 := size_BLM h3
  have e4 := size_BLM h4
  have e5 := size_BC h5
  have p2 : (N + 1) ^ 2 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p4 : (N + 1) ^ 4 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p1 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  simp only [encEData, length_encPair]
  omega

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

theorem BC_map_range {N L : ℕ} {F : ℕ → FVec} (hL : L ≤ N) (hF : ∀ t < L, BV N (F t)) :
    BC N ((List.range L).map F) := by
  refine ⟨by simpa using hL, fun v hv => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  exact hF t (List.mem_range.1 ht)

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

theorem BC_cochAddP {N p D L : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hD : D ≤ N) (hL : L ≤ N)
    (f g : List FVec) : BC N (cochAddP p D L f g) :=
  BC_map_range hL fun _ _ => BV_singletons hN hD fun _ _ => (md_le _ _).trans hp

theorem BC_cochNegP {N p D L : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hD : D ≤ N) (hL : L ≤ N)
    (f : List FVec) : BC N (cochNegP p D L f) :=
  BC_map_range hL fun _ _ => BV_singletons hN hD fun _ _ => (md_le _ _).trans hp

theorem BC_cochZeroP {N p D L : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hD : D ≤ N) (hL : L ≤ N) :
    BC N (cochZeroP p D L) :=
  BC_map_range hL fun _ _ => BV_singletons hN hD fun _ _ => (md_le _ _).trans hp

theorem BL_pmul {N m : ℕ} (hm : m ≤ N) (σ τ : List ℕ) : BL N (pmul m σ τ) :=
  BL_map_range hm fun i hi => ((Nat.mod_lt _ (by omega)).le).trans hm

theorem BL_range {N m : ℕ} (hm : m ≤ N) : BL N (List.range m) := by
  have := BL_map_range (f := id) hm fun i hi => (le_of_lt hi).trans hm
  simpa using this

theorem BL_permInv {N m : ℕ} (hm : m ≤ N) (σ : List ℕ) : BL N (permInv m σ) := by
  refine BL_map_range hm fun i _ => ?_
  cases h : (List.range m).filter (fun j => σ.getD j 0 == i) with
  | nil => simp
  | cons x rest =>
    have hx : x ∈ (List.range m).filter (fun j => σ.getD j 0 == i) := by
      rw [h]; exact List.mem_cons_self ..
    simp only [List.mem_filter, List.mem_range] at hx
    simp only [List.headD_cons]
    omega

/-! ### The parameters bound their components -/

section Par

variable (par : EPar)

theorem par_N_pos : 1 ≤ (encEPar par).length := by
  simp only [encEPar, length_encPair]; omega

theorem par_p_le : par.1 ≤ (encEPar par).length := by
  simp only [encEPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem par_m_le : par.2.1 ≤ (encEPar par).length := by
  simp only [encEPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem par_n_le : par.2.2.1 ≤ (encEPar par).length := by
  simp only [encEPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem par_D_le : par.2.2.2.2.2.2.1 ≤ (encEPar par).length := by
  simp only [encEPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem par_L_le : par.2.2.2.2.2.2.2 ≤ (encEPar par).length := by
  simp only [encEPar, length_encPair, encUnary_apply, List.length_replicate]; omega

theorem par_dims_len_le : par.2.2.2.2.1.length ≤ (encEPar par).length := by
  have := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) par.2.2.2.2.1
  simp only [encEPar, length_encPair]; omega

theorem par_dims_le (k : ℕ) : par.2.2.2.2.1.getD k 0 ≤ (encEPar par).length := by
  by_cases hk : k < par.2.2.2.2.1.length
  · rw [List.getD_eq_getElem _ _ hk]
    have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      par.2.2.2.2.1 _ (List.getElem_mem hk)
    simp only [encUnary_apply, List.length_replicate] at this
    simp only [encEPar, length_encPair]; omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact Nat.zero_le _

theorem BE_edOne : BE (encEPar par).length (edOne par) := by
  have hN := par_N_pos par
  refine ⟨BL_range (par_m_le par), BL_range (par_n_le par), ?_, ?_,
    BC_cochZeroP hN (par_p_le par) (par_D_le par) (par_L_le par)⟩ <;>
  exact BLM_map_range (par_dims_len_le par) fun k _ =>
    BM_idMatP hN (par_p_le par) (par_dims_le par k)

theorem BE_edMul (a b : EData) : BE (encEPar par).length (edMul par a b) := by
  have hN := par_N_pos par
  refine ⟨BL_pmul (par_m_le par) _ _, BL_pmul (par_n_le par) _ _, ?_, ?_,
    BC_cochAddP hN (par_p_le par) (par_D_le par) (par_L_le par) _ _⟩ <;>
  exact BLM_map_range (par_dims_len_le par) fun k _ =>
    BM_matMulP hN (par_p_le par) (par_dims_le par k) _ _

theorem BE_edInv (a : EData) : BE (encEPar par).length (edInv par a) := by
  have hN := par_N_pos par
  refine ⟨BL_permInv (par_m_le par) _, BL_permInv (par_n_le par) _, ?_, ?_,
    BC_cochNegP hN (par_p_le par) (par_D_le par) (par_L_le par) _⟩ <;>
  exact BLM_map_range (par_dims_len_le par) fun k _ =>
    BM_normMatP hN (par_p_le par) (par_dims_le par k) _

end Par

end GroupIso.GroupIsoSec.CohomAlg2
