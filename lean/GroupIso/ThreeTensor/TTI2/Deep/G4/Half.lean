import GroupIso.ThreeTensor.TTI2.Deep.G4.Find

/-!
# Step G4: the balanced subspace

Step G4 of Algorithm `tensor:algorithm` (`tensor:G4`) and `tensor:balanced-subspace`
(`tensor:G4-proof`): for a decomposition `V_k = D_1 ⊕ ⋯ ⊕ D_s` into `s ≥ 2` blocks permuted
transitively by `H`, the sum `L` of the first `⌊s/2⌋` blocks.

* `sumT T`: the sum of the blocks indexed by `T ⊆ {1, …, s}`; `finrank_sumT`: the blocks have a
  common dimension `b` and `dim (sumT T) = |T| b`; `s b = dim V_k`.
* `span_subL`, `isBasisL_subL`: `subL` is a basis of `L = sumT {a < ⌊s/2⌋}`.
* `half_dims`: `0 < dim L < dim V_k`, and `L` and `V_k/L` have dimension at most `2 dim V_k / 3`
  (the bound on the two new arguments of `tensor:balanced-subspace`); `s ≤ dim V_k`.
* `map_L_mem`: the images of `L` under `H` are sums of blocks, so there are at most `2^s` of them
  (the orbit bound of `tensor:balanced-subspace`).
-/

namespace GroupIso.W5Deep

open Matrix Module
open GroupIso.MatrixGroup (vecSpan)
open GroupIso.MatrixGroup.Alg (IsBasisL vecSpan_append vecSpan_nil)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (dims_pos')

/-! ### Spans of lists of lists -/

theorem vecSpan_flatten_take {p : ℕ} [Fact p.Prime] {d : ℕ} :
    ∀ (ls : List (List FVec)) (n : ℕ),
      vecSpan p d (ls.take n).flatten = ⨆ (a : ℕ) (_ : a < min n ls.length), vecSpan p d (ls.getD a [])
  | [], n => by simp [vecSpan_nil]
  | l :: ls, 0 => by simp [vecSpan_nil]
  | l :: ls, n + 1 => by
    rw [List.take_succ_cons, List.flatten_cons, vecSpan_append, vecSpan_flatten_take ls n]
    apply le_antisymm
    · refine sup_le ?_ (iSup₂_le fun a ha => ?_)
      · exact le_iSup₂_of_le 0 (by simp) (by simp)
      · exact le_iSup₂_of_le (a + 1) (by simp at ha ⊢; omega) (by simp)
    · refine iSup₂_le fun a ha => ?_
      rcases a with _ | a
      · exact le_sup_of_le_left (by simp)
      · exact le_sup_of_le_right (le_iSup₂_of_le a (by simp at ha ⊢; omega) (by simp))

section Half

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {k : ℕ} (hk : k < 3) (hz : ¬ ZeroN f)
  (hirr : IrredArg f k)

/-- The sum of the blocks indexed by `T`. -/
noncomputable def sumT (I : QTMTInst) (k : ℕ) (T : Finset (Fin (blocksK I k).length)) :
    Submodule (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p) :=
  ⨆ a ∈ T, Yb I k a

include hf hk hz hirr

/-- The blocks have a common dimension. -/
theorem finrank_Yb_eq (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)))
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) (a b : Fin (blocksK f.1 k).length) :
    finrank (ZMod (pOf f)) (Yb f.1 k a) = finrank (ZMod (pOf f)) (Yb f.1 k b) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  obtain ⟨-, -, -, -, htr⟩ := blocks_spec hf hk hz hirr
  obtain ⟨h, hab⟩ := htr ρ hρ a b
  rw [← hab]
  have hinj : Function.Injective (Matrix.toLin' (ρ k h)) := by
    intro u v huv
    have e : ρ k h⁻¹ * ρ k h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have := congrArg (Matrix.toLin' (ρ k h⁻¹)) huv
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, e] using this
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))

/-- **The dimension of a sum of blocks** is the number of blocks times their common dimension. -/
theorem finrank_sumT (a₀ : Fin (blocksK f.1 k).length) (T : Finset (Fin (blocksK f.1 k).length)) :
    finrank (ZMod (pOf f)) (sumT f.1 k T) = T.card * finrank (ZMod (pOf f)) (Yb f.1 k a₀) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  obtain ⟨ρ, hρ⟩ := hf.ok.1.2.2.rep
  obtain ⟨-, hind, -, -, -⟩ := blocks_spec hf hk hz hirr
  classical
  induction T using Finset.induction_on with
  | empty =>
    have e : sumT f.1 k ∅ = ⊥ :=
      iSup_eq_bot.2 fun a => iSup_eq_bot.2 fun h => absurd h (Finset.notMem_empty a)
    rw [e, finrank_bot, Finset.card_empty, zero_mul]
  | insert a T ha ih =>
    have e : sumT f.1 k (insert a T) = Yb f.1 k a ⊔ sumT f.1 k T := by
      simp only [sumT, Finset.iSup_insert]
    have hdis : Disjoint (Yb f.1 k a) (sumT f.1 k T) := by
      have := hind.disjoint_biSup (y := (T : Set (Fin (blocksK f.1 k).length))) (x := a)
        (by simpa using ha)
      simpa [sumT] using this
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Yb f.1 k a) (sumT f.1 k T)
    rw [disjoint_iff.1 hdis, finrank_bot, add_zero, ← e] at h1
    rw [h1, ih, Finset.card_insert_of_notMem ha, finrank_Yb_eq hf hk hz hirr ρ hρ a a₀]
    ring

theorem sumT_univ : sumT f.1 k Finset.univ = ⊤ := by
  obtain ⟨-, -, htop, -, -⟩ := blocks_spec hf hk hz hirr
  simpa [sumT] using htop

/-- The first `⌊s/2⌋` blocks. -/
def halfT (s : ℕ) : Finset (Fin s) := Finset.univ.filter fun a => (a : ℕ) < s / 2

omit hf hk hz hirr in
theorem card_halfT (s : ℕ) : (halfT s).card = s / 2 := by
  rw [halfT, Fin.card_filter_val_lt]; omega

omit hk hz hirr in
/-- **`subL` spans the sum of the first `⌊s/2⌋` blocks.** -/
theorem span_subL :
    vecSpan (pOf f) (f.1.d k) (subL f.1 k) = sumT f.1 k (halfT (blocksK f.1 k).length) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  rw [subL, vecSpan, FpLA.spanBasis_span, ← vecSpan, vecSpan_flatten_take]
  apply le_antisymm
  · refine iSup₂_le fun a ha => ?_
    have ha' : a < (blocksK f.1 k).length := by omega
    exact le_iSup₂_of_le (⟨a, ha'⟩ : Fin _) (by simp [halfT]; omega) le_rfl
  · refine iSup₂_le fun a ha => ?_
    simp only [halfT, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact le_iSup₂_of_le (a : ℕ) (by omega) le_rfl

omit hf hk hz hirr in
theorem isBasisL_subL [Fact (pOf f).Prime] : IsBasisL (p := pOf f) (f.1.d k) (subL f.1 k) := by
  exact ⟨FpLA.spanBasis_linearIndependent _ _, FpLA.spanBasis_wellFormed _ _⟩

/-- **The dimensions of the balanced split** (`tensor:G4-proof`): with `s ≥ 2` blocks,
`0 < dim L < dim V_k`, both `L` and `V_k/L` have dimension at most `2 dim V_k / 3`, and
`s ≤ dim V_k`. -/
theorem half_dims (hs : 2 ≤ (blocksK f.1 k).length) :
    0 < (subL f.1 k).length ∧ (subL f.1 k).length < f.1.d k ∧
      3 * (subL f.1 k).length ≤ 2 * f.1.d k ∧ 3 * (f.1.d k - (subL f.1 k).length) ≤ 2 * f.1.d k ∧
      (blocksK f.1 k).length ≤ f.1.d k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  obtain ⟨hpos, -, -, -, -⟩ := blocks_spec hf hk hz hirr
  set s := (blocksK f.1 k).length
  let a₀ : Fin s := ⟨0, by omega⟩
  set b := finrank (ZMod (pOf f)) (Yb f.1 k a₀)
  have hb : 0 < b := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact (hpos a₀).ne'
  have hd : f.1.d k = s * b := by
    have h := finrank_sumT hf hk hz hirr a₀ Finset.univ
    rw [sumT_univ hf hk hz hirr, finrank_top, Finset.card_univ, Fintype.card_fin] at h
    simpa using h
  have hl : (subL f.1 k).length = s / 2 * b := by
    rw [← (isBasisL_subL (f := f) (k := k)).finrank_eq, span_subL hf, finrank_sumT hf hk hz hirr a₀,
      card_halfT]
  rw [hl, hd]
  have h1 : 1 ≤ s / 2 := by omega
  have h2 : s / 2 < s := by omega
  have h3 : 3 * (s / 2) ≤ 2 * s := by omega
  have h4 : 3 * (s - s / 2) ≤ 2 * s := by omega
  refine ⟨Nat.mul_pos (by omega) hb, Nat.mul_lt_mul_of_pos_right h2 hb, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ h3
  · rw [← Nat.sub_mul, ← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ h4
  · exact Nat.le_mul_of_pos_right _ hb

/-- **The images of `L` under `H` are sums of blocks** (`tensor:G4-proof`). -/
theorem map_L_mem (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)))
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) (h : f.1.H) :
    (sumT f.1 k (halfT (blocksK f.1 k).length)).map (Matrix.toLin' (ρ k h)) ∈
      (Finset.univ : Finset (Finset (Fin (blocksK f.1 k).length))).image (sumT f.1 k) := by
  classical
  obtain ⟨-, -, -, hperm, -⟩ := blocks_spec hf hk hz hirr
  choose π hπ using hperm ρ hρ h
  refine Finset.mem_image.2 ⟨(halfT (blocksK f.1 k).length).image π, Finset.mem_univ _, ?_⟩
  rw [sumT, sumT, Finset.iSup_finset_image, Submodule.map_iSup]
  refine iSup_congr fun a => ?_
  rw [Submodule.map_iSup]
  exact iSup_congr fun _ => (hπ a).symm

omit hf hk hz hirr in
/-- A duplicate-free list of sums of blocks has at most `2^s` members. -/
theorem length_le_of_nodup {s : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod (pOf f)) M]
    (Y : Finset (Fin s) → Submodule (ZMod (pOf f)) M) {l : List (Submodule (ZMod (pOf f)) M)}
    (hl : l.Nodup) (hmem : ∀ W ∈ l, W ∈ (Finset.univ : Finset (Finset (Fin s))).image Y) :
    l.length ≤ 2 ^ s := by
  classical
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl).symm
    _ ≤ ((Finset.univ : Finset (Finset (Fin s))).image Y).card :=
        Finset.card_le_card fun W hW => hmem W (List.mem_toFinset.1 hW)
    _ ≤ (Finset.univ : Finset (Finset (Fin s))).card := Finset.card_image_le
    _ = 2 ^ s := by simp

end Half

end GroupIso.W5Deep
