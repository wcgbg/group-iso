import GroupIso.Prelim.AffineCocycle
import GroupIso.Prelim.Transporter
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The recursive quadratic transporter: call data and the mathematics of its steps

`transport:state`, `rewrite:common-algorithm`, `transport:conditional-interface-later-sections`
(`transport:tree`), `transport:section`, `transport:a-balanced-split` (`transport:balanced`), `quadratic:completion`
(`transport:quadratic-terminal`).

The algorithm `rewrite:common-algorithm` itself is defined in `Deg2/Alg/` (`Alg.solve`), with its
correctness and running time proved from named steps. This module formalizes its data
(`CallData`, **`transport:state`**) and the mathematical facts its steps rely on:

* `callAnswer_eq_iUnion` (identity `quadratic:coset-update`, used by R3 and R4): restricting to a
  subgroup splits the transporter into coset cases;
* `atrans_trivial_linear` (base case B2), `atrans_center` (R4 centring), `atrans_pullback`
  (classical cover in R4 and `prop:deg2-classical`);
* `transport_balanced` and `transport_balanced_index` (**`transport:balanced`**): the choice of
  the split position and the bounds `b_child ≤ (1 - 1/(3r)) b`, `[H : H_A] ≤ 2^{b_i}`;
* `WTree.size_le` (**`transport:tree`**, counting core): a tree with positive integer weights,
  child weights summing to at most the parent's and strictly decreasing along unary edges, has
  fewer than `2Φ` vertices; `transport_tree_conversion`, `transport_tree_split` give the weight
  decrease for conversions and splits.

Internal steps (bookkeeping about the execution of `rewrite:common-algorithm`):

* `transport:tree-general` as a statement about the
  algorithm. The recursion of
  `transport:tree` is `Alg.recursion_template`, `transport:quadratic-terminal` is the named step
  `Alg.quadratic_terminal`, and the size part of `transport:local-size` is `Alg.frame_size`.
-/

namespace GroupIso.Deg2

open Pointwise

section CallData

variable {k Q : Type*} [CommRing k] [AddCommGroup Q] [Module k Q]

/-- **`transport:state`**: the affine data of a recursive call
`D(t, H; U, R, S; N, P, c; x, y)`, for an original group `Γ`. The call carries a multiplier
`t ∈ Γ`, a subgroup `H ≤ Γ`, the linear action `L` of `H` on the current quotient `Q = N/P`, a
translation cocycle `c : H → Q` (`c_{hk} = c_h + L_h c_k`), and points `x, y ∈ Q`. The lists
`U, R, S` and the tensor layout only specify how `Q` is presented; they do not affect the
answer and are bookkeeping of the algorithm. -/
structure CallData (Γ : Type*) [Group Γ] (k Q : Type*) [CommRing k] [AddCommGroup Q]
    [Module k Q] where
  /-- The accumulated left multiplier. -/
  t : Γ
  /-- The current subgroup. -/
  H : Subgroup Γ
  /-- The linear action on the current quotient. -/
  L : Representation k H Q
  /-- The translations. -/
  c : H → Q
  /-- The translations form a 1-cocycle, so `α_h(z) = L_h z + c_h` is an action
  (`transport:affine-equation`). -/
  cocycle : AffCocycle L c
  /-- Source and target. -/
  x : Q
  y : Q

/-- The answer of a call (`transport:original-invariant`): `t · Trans_{H,α}(x, y) ⊆ Γ`. -/
def CallData.answer {Γ : Type*} [Group Γ] (D : CallData Γ k Q) : Set Γ :=
  (fun h : D.H => D.t * h) '' ATrans D.L D.c D.x D.y

end CallData

section AffineSteps

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
  {L : Representation k G W} {c : G → W}

/-- Base case B2 of `rewrite:common-algorithm`: when the linear action is
trivial, `c` is additive and `Trans(x, y) = {h : c_h = y - x}`. -/
theorem atrans_trivial_linear (hc : AffCocycle L c) (hL : ∀ h, L h = 1) (x y : W) :
    (∀ g h, c (g * h) = c g + c h) ∧ ATrans L c x y = {h | c h = y - x} := by
  refine ⟨fun g h => by rw [hc g h, hL g, one_apply_eq_self], ?_⟩
  ext h
  simp only [ATrans, affAct, hL h, one_apply_eq_self, Set.mem_ofPred_eq]
  constructor
  · intro e; rw [← e]; abel
  · intro e; rw [e]; abel

/-- R4(b) (`rewrite:step-local`, `quadratic:completion`): centring the source. With
`c°_h = L_h x + c_h - x` (again a cocycle) and `y° = y - x`,
`Trans(x, y) = Trans°(0, y°)`. -/
theorem atrans_center (hc : AffCocycle L c) (x y : W) :
    AffCocycle L (fun h => L h x + c h - x) ∧
      ATrans L c x y = ATrans L (fun h => L h x + c h - x) 0 (y - x) := by
  refine ⟨fun g h => ?_, ?_⟩
  · simp only [hc g h, map_mul, mul_apply_eq_comp, map_add, map_sub]; abel
  · ext h
    simp only [ATrans, affAct, map_zero, zero_add, Set.mem_ofPred_eq]
    constructor
    · intro e; rw [← e]
    · intro e; rw [show L h x + c h = L h x + c h - x + x by abel, e]; abel

/-- Pulling back along a surjection `λ : D̃ ↠ D` (`transport:quadratic-terminal`, `prop:deg2-classical`): the
transporter of the pulled-back action is the full preimage of the transporter. -/
theorem atrans_pullback {G' : Type*} [Group G'] (lam : G' →* G) (x y : W) :
    ATrans (L.comp lam) (c ∘ lam) x y = lam ⁻¹' ATrans L c x y := rfl

end AffineSteps

section Cosets

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- Identity `quadratic:coset-update` (`transport:subgroup-restriction`): if the left cosets `r_j H'` cover
`G`, then `Trans_G(x, y) = ⋃_j r_j · Trans_{H'}(x, r_j⁻¹ y)`. Used for the split in R3 and the
coset enumeration in R4. -/
theorem trans_eq_iUnion_cosets {ι : Type*} (H' : Subgroup G) (r : ι → G)
    (hr : ⋃ j, r j • (H' : Set G) = Set.univ) (x y : Ω) :
    Trans G x y = ⋃ j, r j • {h ∈ (H' : Set G) | h • x = (r j)⁻¹ • y} := by
  rw [← Set.inter_univ (Trans G x y), ← hr, Set.inter_iUnion]
  exact Set.iUnion_congr fun j => trans_inter_smul_subgroup H' (r j) x y

end Cosets

section Balanced

/-- **`transport:balanced`** (proof of `transport:balanced`), counting core. Let
`b = Σ_{i<r} b_i ≥ 3r`. There is a position `i` with `b_i ≥ b/r`, and every child that keeps at
most `⌈b_i/2⌉ = b_i - ⌊b_i/2⌋` indices in position `i` and at most `b_j` in every other position
has at most `(1 - 1/(3r)) b` indices in total. -/
theorem transport_balanced {r : ℕ} (hr : 0 < r) (b : Fin r → ℕ) (hb : 3 * r ≤ ∑ i, b i) :
    ∃ i, ∑ j, b j ≤ r * b i ∧
      ∀ c : Fin r → ℕ, c i ≤ b i - b i / 2 → (∀ j, j ≠ i → c j ≤ b j) →
        3 * r * ∑ j, c j ≤ (3 * r - 1) * ∑ j, b j := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ∑ j, b j ≤ r * b i := by
    by_contra hne
    push Not at hne
    have : ∑ j : Fin r, r * b j < ∑ j : Fin r, ∑ j', b j' :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun j _ => hne j
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact lt_irrefl _ this
  refine ⟨i, hi, fun c hci hcj => ?_⟩
  set B := ∑ j, b j
  have hsum : ∑ j, c j ≤ B - b i / 2 := by
    have h1 : ∑ j, c j ≤ ∑ j, Function.update b i (b i - b i / 2) j :=
      Finset.sum_le_sum fun j _ => by
        by_cases hj : j = i
        · subst hj; simpa using hci
        · simpa [Function.update_of_ne hj] using hcj j hj
    have h2 : ∑ j, Function.update b i (b i - b i / 2) j = B - b i / 2 := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
      have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) b
      have hle : b i / 2 ≤ b i := Nat.div_le_self _ _
      omega
    omega
  have hbi : b i ≤ B := Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)
  have hhalf : b i ≤ 2 * (b i / 2) + 1 := by omega
  -- `3r ⌊b_i/2⌋ ≥ B`, from `r b_i ≥ B ≥ 3r`.
  have key : B ≤ 3 * r * (b i / 2) := by nlinarith
  have hle : B - b i / 2 ≤ B := Nat.sub_le _ _
  calc 3 * r * ∑ j, c j ≤ 3 * r * (B - b i / 2) := Nat.mul_le_mul_left _ hsum
    _ = 3 * r * B - 3 * r * (b i / 2) := Nat.mul_sub _ _ _
    _ ≤ 3 * r * B - B := Nat.sub_le_sub_left key _
    _ = (3 * r - 1) * B := by rw [Nat.sub_mul, one_mul]

/-- **`transport:balanced`**, the index bound (`transport:balanced`): the set stabilizer of
`A ⊆ I_i` has index at most `2^{|I_i|}`, the number of subsets of `I_i`. -/
theorem transport_balanced_index {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    (A : Set X) : (MulAction.stabilizer G A).index ≤ 2 ^ Fintype.card X := by
  classical
  rw [MulAction.index_stabilizer, ← Fintype.card_set, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

end Balanced

section Tree

/-- A finite rooted tree whose vertices carry natural-number weights. -/
inductive WTree where
  | node (w : ℕ) (cs : List WTree)

namespace WTree

/-- The weight of the root. -/
def weight : WTree → ℕ
  | node w _ => w

/-- The children of the root. -/
def children : WTree → List WTree
  | node _ cs => cs

mutual
/-- The number of vertices. -/
def size : WTree → ℕ
  | node _ cs => 1 + sizeList cs
/-- The total number of vertices of a forest. -/
def sizeList : List WTree → ℕ
  | [] => 0
  | c :: cs => size c + sizeList cs
end

mutual
/-- The weight conditions of the proof of `transport:tree`: every weight is
positive, the child weights sum to at most the parent weight, and a unique child has strictly
smaller weight. -/
def Good : WTree → Prop
  | node w cs =>
    1 ≤ w ∧ (cs.map weight).sum ≤ w ∧ (cs.length = 1 → ∀ c ∈ cs, c.weight < w) ∧ GoodList cs
/-- Every tree of the forest satisfies the weight conditions. -/
def GoodList : List WTree → Prop
  | [] => True
  | c :: cs => Good c ∧ GoodList cs
end

mutual
/-- **`transport:tree`** (proof of `transport:tree`), counting core: a tree satisfying the
weight conditions has at most `2Φ - 1` vertices, `Φ` the root weight. (Leaves and strict unary
vertices are charged to distinct units of weight; branching vertices are fewer than leaves.) -/
theorem size_le : ∀ t : WTree, t.Good → t.size + 1 ≤ 2 * t.weight
  | node w cs, ⟨hw, hsum, hunary, hgood⟩ => by
    have hsz := sizeList_le cs hgood
    simp only [size, weight]
    rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩
    · simp only [sizeList]; omega
    · have hlt := hunary rfl a (List.mem_singleton_self a)
      simp only [sizeList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil] at hsz ⊢
      omega
    · simp only [List.length_cons] at hsz
      simp only [List.map_cons, List.sum_cons] at hsz hsum ⊢
      omega

/-- The forest version of `size_le`. -/
theorem sizeList_le : ∀ cs : List WTree, GoodList cs →
    sizeList cs + cs.length ≤ 2 * (cs.map weight).sum
  | [], _ => by simp [sizeList]
  | c :: cs, ⟨hc, hcs⟩ => by
    have h1 := size_le c hc
    have h2 := sizeList_le cs hcs
    simp only [sizeList, List.length_cons, List.map_cons, List.sum_cons]
    omega
end

end WTree

/-- **`transport:tree`**, conversions (`transport:tree`): if a conversion of dimension `c`
gives `v' = v - c` and `b' ≤ b + a c`, then for `λ ≥ a + 1` the exponent `b + λ v` drops by at
least `c`. -/
theorem transport_tree_conversion {a lam b b' v c : ℕ} (hlam : a + 1 ≤ lam) (hcv : c ≤ v)
    (hb : b' ≤ b + a * c) : b' + lam * (v - c) + c ≤ b + lam * v := by
  have : lam * (v - c) + lam * c = lam * v := by rw [← Nat.mul_add, Nat.sub_add_cancel hcv]
  nlinarith

/-- **`transport:tree`**, splits (`transport:tree`): if every child exponent is at most
`e - s`, with `b + 1 ≤ s`, then the at most `2^b` coset cases, each with total child weight at most
`p^{e-s} m`, have total weight at most half the parent's `p^e m`. -/
theorem transport_tree_split {p b s e m : ℕ} (hp : 2 ≤ p) (hbs : b + 1 ≤ s) (hse : s ≤ e) :
    2 * (2 ^ b * (p ^ (e - s) * m)) ≤ p ^ e * m := by
  have h1 : 2 ^ (b + 1) ≤ p ^ s :=
    (Nat.pow_le_pow_right (by norm_num) hbs).trans (Nat.pow_le_pow_left hp s)
  have h2 : p ^ e = p ^ s * p ^ (e - s) := by rw [← pow_add, Nat.add_sub_cancel' hse]
  calc 2 * (2 ^ b * (p ^ (e - s) * m)) = 2 ^ (b + 1) * (p ^ (e - s) * m) := by ring
    _ ≤ p ^ s * (p ^ (e - s) * m) := Nat.mul_le_mul_right _ h1
    _ = p ^ e * m := by rw [h2]; ring

end Tree

end GroupIso.Deg2
