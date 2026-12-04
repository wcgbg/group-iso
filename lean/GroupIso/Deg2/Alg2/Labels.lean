import GroupIso.Deg2.Alg2.Basic

/-!
# Selected summand indices in one position

`transport:selected-coordinates-splitting-parameter` (the selected coordinates and the splitting parameter) and `rewrite:step-evaluate` (step R3(b)
of `rewrite:common-algorithm`). For a position `j < r`, the index set `I_j` is the disjoint union
of the selected summands `{ν} × S_{j,ν}` of the auxiliary factors used in position `j`, together
with the fixed symbol `⊥_j` when some tensor summand has an active factor or no factor in position
`j`. In a call state the selected parts are factor modules of kind `1` (at most one per parent
and position, `BookOK.uniq`), so the labels are pairs `(μ, α)` of such a factor module `μ` used in
position `j` and a block `α` of it, and `⊥_j` is the pair `(nmod f, 0)`.

* `bAt f j = |I_j|`; `bDef f r = Σ_{j < r} bAt f j` (`bDef_eq_sum`).
* `lblSet f j`: the labels `I_j`.
* `StabIn f i A gA`: every element of `⟨gA⟩` maps the blocks with labels in `A` to blocks with
  labels in `A` (`⟨gA⟩ ≤ H_A`, the set stabilizer of `A` in the action of `H` on `I_i`).
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg

variable (f : CallSt)

open Classical in
/-- **`b_j = |I_j|`** (`transport:selected-coordinates-splitting-parameter`): the selected summand indices of the auxiliary factors used
in position `j`, and the fixed symbol `⊥_j` (`transport:selected-coordinates-splitting-parameter`). -/
noncomputable def bAt (j : ℕ) : ℕ :=
  (∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j),
    (blocksOf f i).length) + if botAt f j then 1 else 0

theorem bDef_eq_sum (r : ℕ) : bDef f r = ∑ j ∈ Finset.range r, bAt f j := rfl

open Classical in
/-- **The index set `I_j`** (`transport:selected-coordinates-splitting-parameter`): the labels `(μ, α)` of the blocks `α` of the
selected parts `μ` used in position `j`, and `⊥_j = (nmod f, 0)` when some tensor summand has an
active factor or no factor in position `j`. -/
noncomputable def lblSet (j : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j)).biUnion
      (fun i => (Finset.range (blocksOf f i).length).image (fun α => (i, α))) ∪
    if botAt f j then {(nmod f, 0)} else ∅

variable (R : RootPar)

/-- **`⟨gA⟩` stabilizes the labels `A ⊆ I_i`** (`rewrite:step-evaluate`, the set stabilizer
`H_A = {h ∈ H : hA = A}`): every element of `⟨gA⟩` maps each block `α` of a selected part `μ` used
in position `i` with `(μ, α) ∈ A` onto a block `β` with `(μ, β) ∈ A`. The fixed symbol `⊥_i` is
fixed by every element. -/
def StabIn (i : ℕ) (A : List (ℕ × ℕ)) (gA : List (List ℕ)) : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ h : f.1.H, h.1 ∈ genGroup f.1.m gA →
    ∀ μ α, (μ, α) ∈ A → μ < nmod f → kindOf f μ = 1 → usedAt f μ i →
      ∃ β, (μ, β) ∈ A ∧
        (blockSub R.p (f.1.d μ) (blocksOf f μ) α).map (Matrix.toLin' (ρ μ h)) =
          blockSub R.p (f.1.d μ) (blocksOf f μ) β

variable {f R}

/-- The stored `b` is the sum of the `b_j` (`transport:selected-coordinates-splitting-parameter`). -/
theorem bnum_eq_sum (hf : Pre f R) : bnum f = ∑ j ∈ Finset.range R.r, bAt f j := by
  rw [hf.bnum_eq, bDef_eq_sum]

theorem bAt_le_bnum (hf : Pre f R) {i : ℕ} (hi : i < R.r) : bAt f i ≤ bnum f := by
  rw [bnum_eq_sum hf]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem bnum_le_mul (hf : Pre f R) {i : ℕ} (hmax : ∀ j < R.r, bAt f j ≤ bAt f i) :
    bnum f ≤ R.r * bAt f i := by
  rw [bnum_eq_sum hf]
  calc ∑ j ∈ Finset.range R.r, bAt f j ≤ ∑ _j ∈ Finset.range R.r, bAt f i :=
        Finset.sum_le_sum fun j hj => hmax j (Finset.mem_range.1 hj)
    _ = R.r * bAt f i := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **`transport:balanced`**, for the chosen position (`transport:a-balanced-split`): if
`b = Σ_{j<r} b_j ≥ 3r`, `b ≤ r b_i`, and a child has `c + ⌊b_i/2⌋ ≤ b`, then
`3r c ≤ (3r - 1) b`. -/
theorem balanced_child {r B bi c : ℕ} (hB : 3 * r ≤ B) (hmax : B ≤ r * bi) (hc : c + bi / 2 ≤ B) :
    3 * r * c ≤ (3 * r - 1) * B := by
  set t := bi / 2 with ht
  have hbi : bi ≤ 2 * t + 1 := by omega
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp
  have h1 : B ≤ 2 * (r * t) + r := by
    calc B ≤ r * bi := hmax
      _ ≤ r * (2 * t + 1) := Nat.mul_le_mul_left _ hbi
      _ = 2 * (r * t) + r := by ring
  have ht1 : 1 ≤ t := by
    by_contra h0
    push Not at h0
    have : t = 0 := by omega
    rw [this] at h1
    omega
  have h2 : r ≤ r * t := Nat.le_mul_of_pos_right _ ht1
  have h3 : B ≤ 3 * (r * t) := by omega
  have h4 : r * c + r * t ≤ r * B := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hc
  have h5 : 3 * r * c + B ≤ 3 * r * B := by nlinarith
  rw [Nat.sub_mul, one_mul]
  omega

end GroupIso.Deg2.Alg2
