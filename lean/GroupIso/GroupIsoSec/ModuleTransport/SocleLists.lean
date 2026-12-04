import GroupIso.GroupIsoSec.ModuleTransport.SocleAlg
import GroupIso.Algo.FpLinAlg.Spec
import GroupIso.GroupIsoSec.ModuleTransport.SocleTheory

/-!
# Finding the socle: the list-level facts

Correctness of the list-level pieces of the socle algorithm (`SocleAlg.lean`) over `F_p`, `p`
prime: matrix–vector products, cleaning, the enumeration of all vectors, and echelon insertion
of a concatenation (the basis of the first part is a prefix of the basis of the whole).
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Arithmetic -/

theorem foldl_mod_cast (q : ℕ) (t : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    ((l.foldl (fun acc j => (acc + t j) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) + (l.map fun j => (t j : ZMod q)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, ZMod.natCast_mod, Nat.cast_add]
    ring

theorem sum_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem dotRow_cast [Fact p.Prime] (A : FMat) (i : ℕ) (v : FVec) (n : ℕ) :
    ((dotRow p A i v n : ℕ) : ZMod p) =
      ∑ j : Fin n, (((A.getD i []).getD j []).headD 0 : ZMod p) * (velt v j : ZMod p) := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  unfold dotRow
  rw [hp, foldl_mod_cast, Nat.cast_zero, zero_add, sum_range_eq_sum_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [FpLA.entry, ZMod.natCast_mod]

/-- **`mulVecF` computes `A v`.** -/
theorem mulVecF_dec [Fact p.Prime] (n : ℕ) (A : FMat) (v : FVec) :
    (V[n] (mulVecF p n A v)) = decMat (decFp p) n n A *ᵥ (V[n] v) := by
  funext i
  simp only [decVec, mulVecF, Matrix.mulVec, dotProduct, decMat]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [decFp, List.headD_cons]
  rw [dotRow_cast]
  rfl

/-! ### Cleaning -/

theorem cleanVec_eq_of_wf {n : ℕ} {v : FVec} (h : WellFormedVec p 1 n v) : cleanVec p n v = v := by
  obtain ⟨hlen, hent⟩ := h
  apply List.ext_getElem
  · simp [cleanVec, FpLA.toFVec, FpLA.vecN, hlen]
  intro i h1 h2
  have hi : i < n := by simpa [cleanVec, FpLA.toFVec, FpLA.vecN] using h1
  simp only [cleanVec, FpLA.toFVec, FpLA.vecN, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨hel, hlt⟩ := hent (v[i]) (List.getElem_mem _)
  match he : v[i], hel, hlt with
  | [x], _, hlt =>
    have hx : x < p := hlt x (by simp)
    simp [Nat.mod_eq_of_lt (by omega : x < p + 1)]

theorem cleanVecs_eq {n k : ℕ} {vs : List FVec} (hwf : ∀ v ∈ vs, WellFormedVec p 1 n v)
    (hk : vs.length ≤ k) : cleanVecs p n k vs = vs := by
  unfold cleanVecs
  rw [List.take_of_length_le hk]
  conv_rhs => rw [← List.map_id vs]
  exact List.map_congr_left fun v hv => cleanVec_eq_of_wf (hwf v hv)

theorem spanBasis_length_le [Fact p.Prime] (n : ℕ) (vs : List FVec) :
    (FpLA.spanBasis p n vs).length ≤ n := by
  have h := (FpLA.spanBasis_linearIndependent (p := p) n vs).fintype_card_le_finrank
  simpa using h

theorem cleanVecs_spanBasis [Fact p.Prime] (n : ℕ) (vs : List FVec) :
    cleanVecs p n n (FpLA.spanBasis p n vs) = FpLA.spanBasis p n vs :=
  cleanVecs_eq (FpLA.spanBasis_wellFormed n vs) (spanBasis_length_le n vs)

/-! ### Echelon insertion of a concatenation -/

theorem foldl_elimStep_prefix (p k : ℕ) (ws : List (List ℕ)) (st : FpLA.Basis × List (List ℕ)) :
    ∃ t, (ws.foldl (FpLA.elimStep p k) st).1 = st.1 ++ t := by
  induction ws generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons w ws ih =>
    obtain ⟨t, ht⟩ := ih (FpLA.elimStep p k st w)
    simp only [List.foldl_cons]
    unfold FpLA.elimStep at ht ⊢
    dsimp only at ht ⊢
    split_ifs at ht ⊢
    · exact ⟨_, ht.trans (List.append_assoc _ _ _)⟩
    · exact ⟨t, ht⟩

/-- The basis of a concatenation starts with the basis of the first part. -/
theorem spanBasis_append (n : ℕ) (vs ws : List FVec) :
    ∃ t, FpLA.spanBasis p n (vs ++ ws) = FpLA.spanBasis p n vs ++ t := by
  unfold FpLA.spanBasis FpLA.elim
  rw [List.map_append, List.foldl_append]
  obtain ⟨t, ht⟩ := foldl_elimStep_prefix p n (ws.map (FpLA.vecN p n))
    ((vs.map (FpLA.vecN p n)).foldl (FpLA.elimStep p n) ([], []))
  exact ⟨t.map fun b => FpLA.toFVec b.2, by rw [ht, List.map_append]⟩

/-! ### Enumeration of all vectors -/

/-- The vectors of length `k` with entries `[c]`, `c < p`. -/
def IsDigitVec (p k : ℕ) (w : FVec) : Prop := w.length = k ∧ ∀ e ∈ w, ∃ c < p, e = [c]

theorem allVecs_iter (budget : ℕ) (hp : 1 ≤ p) :
    ∀ k, p ^ k ≤ budget →
      ((List.range k).foldl (fun acc _ => extendVecs p budget acc) [[]]).length = p ^ k ∧
      ∀ w, w ∈ (List.range k).foldl (fun acc _ => extendVecs p budget acc) [[]] ↔ IsDigitVec p k w
  | 0, _ => ⟨by simp, fun w => by
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton, IsDigitVec]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h⟩
  | k + 1, hk => by
    have hk' : p ^ k ≤ budget := le_trans (Nat.pow_le_pow_right hp (Nat.le_succ k)) hk
    obtain ⟨ih1, ih2⟩ := allVecs_iter budget hp k hk'
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range k).foldl (fun acc _ => extendVecs p budget acc) [[]]
    have hlen : (acc.flatMap fun v => (List.range p).map fun c => [c] :: v).length = p ^ (k + 1) := by
      rw [List.length_flatMap]
      simp [List.map_const', List.sum_replicate, ih1, pow_succ]
    unfold extendVecs
    rw [List.take_of_length_le (by omega)]
    refine ⟨hlen, fun w => ?_⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨v, hv, c, hc, rfl⟩
      obtain ⟨h1, h2⟩ := (ih2 v).1 hv
      refine ⟨by simp [h1], fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨c, hc, rfl⟩
      · exact h2 e he
    · rintro ⟨h1, h2⟩
      match w, h1, h2 with
      | e :: v, h1, h2 =>
        obtain ⟨c, hc, rfl⟩ := h2 e (by simp)
        exact ⟨v, (ih2 v).2 ⟨by simpa using h1, fun e he => h2 e (by simp [he])⟩, c, hc, rfl⟩

/-- **Every vector of `F_p^a` is listed** when `p^a ≤ budget`. -/
theorem allVecs_complete [Fact p.Prime] {a budget : ℕ} (hb : p ^ a ≤ budget) (x : Fin a → ZMod p) :
    ∃ w ∈ allVecs p a budget, (V[a] w) = x := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  refine ⟨List.ofFn fun i => [(x i).val], ((allVecs_iter budget hp a hb).2 _).2
    ⟨by simp, fun e he => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨_, ZMod.val_lt _, rfl⟩
  · funext i
    simp [decVec, decFp]

end GroupIso.GroupIsoSec.ModAlg
