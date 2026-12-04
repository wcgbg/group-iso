import GroupIso.ThreeTensor.TTI2.Deep.G5.Main
import GroupIso.MatrixGroup.LC.Local

/-!
# Step G5: the test is that of the paper

Step G5 of Algorithm `tensor:algorithm` (`tensor:G5`) applies to an argument `A_k` when
`thm:large-component` presents it as `B ⊗_K K^m` with `m > 1` copies of a large natural module
`B`. This file proves that the test `test5` of `g5A` is this condition, read on the local data
of `thm:large-component` for the block `V_k`, on every call reaching Step G5 (irreducible
arguments without permuted decomposition), up to the length of the orbit search, which
`tensor:balanced-subspace` bounds by `p^{dim V_k} ≤ budget` (not
formalized here).

* `t_eq_one`, `L_zero`, `U_zero`: the flag of `thm:group-1` on such an argument has one block,
  `V_k` itself.
* `locK_spec`: `locK` meets item 1 of `thm:large-component` for this block (`LocalSpec`);
  `ordK_eq`: `ordK` is `|S/Z(S)|`; `clsK_iff`: `clsK` is the classical test (item 4).
* `subL5_length`: with coordinates `V_k ≅ X^{⊕ m}`, `L` has dimension `⌊m/2⌋ dim X`, and
  `dim V_k = m dim X`.
* `test5_iff`: on such an argument, if the orbit search lists at most `budget` representatives,
  the test passes exactly when the local component is classical, `|S/Z(S)| > p^{C d}` with `d` the
  stored original dimension, and there are at least two copies of `X`.
-/

namespace GroupIso.W6Deep

open Module
open GroupIso.MatrixGroup (MatGrpInst FlagOut LargeCompInst LocalOut CoordOut LocalSpec CoordsOK
  CoordSpec IsClassicalLocal localS blockKer centralQuotCard coordN coordM coordVec)
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (matK flagA blocksK Yb matK_valid flagK_spec len_one blocks_spec primArg_iff
  nblocks_eq block_eq flag_zero)

/-! ### Coordinates of a whole space -/

theorem length_flatten_of_forall {α : Type*} {n : ℕ} :
    ∀ ws : List (List α), (∀ l ∈ ws, l.length = n) → ws.flatten.length = ws.length * n
  | [], _ => by simp
  | l :: ws, h => by
    rw [List.flatten_cons, List.length_append, h l List.mem_cons_self,
      length_flatten_of_forall ws fun l' hl' => h l' (List.mem_cons_of_mem _ hl'),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- **The dimension of a sum of copies**: for explicit coordinates `F_p^d ≅ X^{⊕ m}` (lists of
`m` lists of `n` vectors spanning `F_p^d`, with `m n = d`), a basis of the sum of the first `j`
copies has `j n` vectors. -/
theorem length_spanBasis_take {p d : ℕ} [Fact p.Prime] {w : List (List FVec)}
    (hco : CoordsOK (p := p) (d := d) ⊥ ⊤ d w) {j : ℕ} (hj : j ≤ w.length) :
    (FpLA.spanBasis p d (w.take j).flatten).length = j * coordN w := by
  set n := coordN w
  have hlen : ∀ l ∈ w, l.length = n := fun l hl => (hco.wf l hl).1
  set flat := w.flatten
  have hflat : flat.length = d := by
    rw [length_flatten_of_forall w hlen]; exact hco.card
  -- the listed vectors span `F_p^d`, so they are independent
  let F : Fin flat.length → (Fin d → ZMod p) := fun i => decVec (decFp p) d flat[i]
  have hspan : ⊤ ≤ Submodule.span (ZMod p) (Set.range F) := by
    have h := hco.span
    rw [bot_sup_eq] at h
    rw [← h]
    refine Submodule.span_mono ?_
    rintro v ⟨a, ha, k, hk, rfl⟩
    have haw : a < w.length := ha
    have hk' : k < w[a].length := by rw [hlen _ (List.getElem_mem haw)]; exact hk
    have hmem : w[a][k] ∈ flat := List.mem_flatten.2 ⟨w[a], List.getElem_mem haw,
      List.getElem_mem hk'⟩
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [F, coordVec]
    rw [List.getD_eq_getElem _ _ haw, List.getD_eq_getElem _ _ hk', ← hie]
    rfl
  have hind : LinearIndependent (ZMod p) F :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by
      rw [Fintype.card_fin, hflat, Module.finrank_fin_fun])
  -- the first `j` copies
  set L' := (w.take j).flatten
  have hsplit : flat = L' ++ (w.drop j).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hL'le : L'.length ≤ flat.length := by rw [hsplit, List.length_append]; omega
  have hindL : LinearIndependent (ZMod p) fun i : Fin L'.length => decVec (decFp p) d L'[i] := by
    have h := hind.comp (Fin.castLE hL'le) (Fin.castLE_injective hL'le)
    convert h using 2 with i
    simp only [Function.comp, F]
    congr 1
    simp [flat, hsplit, List.getElem_append_left]
  have hwf : ∀ v ∈ L', WellFormedVec p 1 d v := by
    intro v hv
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
    exact (hco.wf l (List.mem_of_mem_take hl)).2 v hvl
  have hB : GroupIso.MatrixGroup.Alg.IsBasisL (p := p) d L' := ⟨hindL, hwf⟩
  have hB' : GroupIso.MatrixGroup.Alg.IsBasisL (p := p) d (FpLA.spanBasis p d L') :=
    ⟨FpLA.spanBasis_linearIndependent _ _, FpLA.spanBasis_wellFormed _ _⟩
  have e1 := hB'.finrank_eq
  rw [GroupIso.MatrixGroup.vecSpan, FpLA.spanBasis_span, ← GroupIso.MatrixGroup.vecSpan,
    hB.finrank_eq] at e1
  rw [← e1, length_flatten_of_forall (w.take j) fun l hl => hlen l (List.mem_of_mem_take hl),
    List.length_take, Nat.min_eq_left hj]

/-! ### The block of an argument reaching Step G5 -/

section Block

variable {R : TRoot} {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ} (hk : k < 3)
  (hirr : IrredArg f k) (hprim : PrimArg f k)
include hf hz hk hirr hprim

theorem blocks_one : (blocksK f.1 k).length = 1 := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have h2 := (primArg_iff hf hk hz hirr).1 hprim
  obtain ⟨-, -, htop, -, -⟩ := blocks_spec hf hk hz hirr
  have hd := GroupIso.W4Deep.dims_pos' hf hz k hk
  have : Nonempty (Fin (f.1.d k)) := ⟨⟨0, hd⟩⟩
  have hne : (blocksK f.1 k).length ≠ 0 := by
    intro h0
    have : (⨆ a : Fin (blocksK f.1 k).length, Yb f.1 k a) = ⊥ := by
      rw [h0]; simp
    rw [htop] at this
    exact top_ne_bot this
  omega

theorem blockIdx_eq : FlagOut.blockIdx (flagA (matK f.1 k)) = [(0, 0)] := by
  have hlen := (len_one hf hk hz hirr).1
  have h1 := blocks_one hf hz hk hirr hprim
  rw [FlagOut.blockIdx, hlen]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [nblocks_eq, h1]
  rfl

/-- The flag of `thm:group-1` on an argument reaching Step G5 has one block. -/
theorem t_eq_one : FlagOut.t (flagA (matK f.1 k)) = 1 := by
  rw [FlagOut.t, blockIdx_eq hf hz hk hirr hprim]; rfl

theorem L_zero : FlagOut.L (pOf f) (f.1.d k) (flagA (matK f.1 k)) 0 = ⊥ := by
  rw [FlagOut.L, blockIdx_eq hf hz hk hirr hprim]
  exact flag_zero f.1 k

/-- The single block is `V_k` itself. -/
theorem U_zero : FlagOut.U (pOf f) (f.1.d k) (flagA (matK f.1 k)) 0 = ⊤ := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  rw [FlagOut.U, blockIdx_eq hf hz hk hirr hprim]
  show FlagOut.block f.1.field.p (f.1.d k) (flagA (matK f.1 k)) 0 0 = ⊤
  rw [block_eq]
  obtain ⟨-, -, htop, -, -⟩ := blocks_spec hf hk hz hirr
  have h1 := blocks_one hf hz hk hirr hprim
  rw [← htop]
  apply le_antisymm (le_iSup (fun a : Fin (blocksK f.1 k).length => Yb f.1 k a) ⟨0, by omega⟩)
  refine iSup_le fun a => ?_
  have : (a : ℕ) = 0 := by omega
  rw [this]

theorem dim_zero : FlagOut.dim (pOf f) (f.1.d k) (flagA (matK f.1 k)) 0 = f.1.d k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  rw [FlagOut.dim, U_zero hf hz hk hirr hprim, L_zero hf hz hk hirr hprim, finrank_top,
    finrank_bot, Module.finrank_fin_fun]; rfl

omit hz hirr hprim in
theorem jK_valid : (jK f.1 k).Valid := ⟨matK_valid hf hk, flagK_spec hf hk⟩

theorem t_pos : 0 < FlagOut.t (jK f.1 k).flag := by
  show 0 < FlagOut.t (flagA (matK f.1 k))
  rw [t_eq_one hf hz hk hirr hprim]; omega

/-- **The local output is item 1 of `thm:large-component`** for the block `V_k`. -/
theorem locK_spec : LocalSpec (matK f.1 k).H (flagA (matK f.1 k)) c0 0 (locK f.1 k) :=
  GroupIso.MatrixGroup.LC.locStep_spec
    (Classical.choose_spec GroupIso.Cited.jzp11_largePrimitive) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (Classical.choose_spec GroupIso.MatrixGroup.LC.block_action).2
    (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_layer).2
    (Classical.choose_spec GroupIso.Cited.sims71_order).2
    (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_homogeneous).2
    (Classical.choose_spec GroupIso.MatrixGroup.LC.lift_gens).2 (jK f.1 k)
    (jK_valid hf hk) 0 (t_pos hf hz hk hirr hprim)

/-- **`ordK` is the order `|S/Z(S)|`** of the central quotient of the local component (`thm:large-component`). -/
theorem ordK_eq (hsome : locK f.1 k ≠ none) :
    ordK f.1 k = centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
      (blockKer (matK f.1 k).H (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
        (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)) :=
  GroupIso.MatrixGroup.LC.locOrd_spec
    (Classical.choose_spec GroupIso.Cited.jzp11_largePrimitive) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (Classical.choose_spec GroupIso.MatrixGroup.LC.block_action).2
    (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_layer).2
    (Classical.choose_spec GroupIso.Cited.sims71_order).2
    (Classical.choose_spec GroupIso.MatrixGroup.LC.lift_gens).2 (jK f.1 k)
    (jK_valid hf hk) 0 (t_pos hf hz hk hirr hprim) [locK f.1 k] rfl hsome

/-- **`clsK` is the classical test** (item 4 of `thm:large-component`): the local component is a
classical group in its natural representation. -/
theorem clsK_iff :
    clsK f.1 k = true ↔ IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 := by
  have h := (Classical.choose_spec (Classical.choose_spec
    GroupIso.MatrixGroup.LC.classical_coords c0 c0_ge_coords)).2 (jK f.1 k)
    (jK_valid hf hk) [locK f.1 k] 0 (t_pos hf hz hk hirr hprim)
    (locK_spec hf hz hk hirr hprim)
  unfold clsK
  constructor
  · intro hs
    by_contra hn
    have := h.2 hn
    simp only [clsA] at hs
    rw [this] at hs
    exact Bool.false_ne_true hs
  · intro hc
    have := h.1 hc
    simp only [clsA]
    revert this
    cases (Classical.choose (Classical.choose_spec GroupIso.MatrixGroup.LC.classical_coords c0
      c0_ge_coords)) ((jK f.1 k, [locK f.1 k]), 0) with
    | none => intro h; exact absurd h id
    | some _ => intro _; rfl

/-- **The dimensions of the split of Step G5**: with coordinates `V_k ≅ X^{⊕ m}` from the local
step, `L` has dimension `⌊m/2⌋ dim X`, and `dim V_k = m dim X`. -/
theorem subL5_length {sg : List GroupIso.FMat} {w : List (List FVec)}
    (hw : locK f.1 k = some (sg, w)) :
    (subL5 f.1 k).length = w.length / 2 * coordN w ∧ coordM w * coordN w = f.1.d k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hloc := locK_spec hf hz hk hirr hprim
  rw [hw] at hloc
  obtain ⟨-, -, hrest⟩ := hloc
  obtain ⟨-, -, -, -, hco, -⟩ := hrest
  have hL : FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊥ :=
    L_zero hf hz hk hirr hprim
  have hU : FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊤ :=
    U_zero hf hz hk hirr hprim
  have hD : FlagOut.dim (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = f.1.d k :=
    dim_zero hf hz hk hirr hprim
  rw [hL, hU, hD] at hco
  have : Fact (matK f.1 k).p.Prime := ⟨hf.ok.1.1⟩
  have hwK : wK f.1 k = w := by simp [wK, hw]
  refine ⟨?_, hco.card⟩
  unfold subL5
  rw [hwK]
  exact length_spanBasis_take hco (Nat.div_le_self _ _)

/-- **The test of Step G5 is the paper's**, up to the length of the orbit search: on an argument
reaching Step G5, if the orbit search lists at most `budget` representatives (which holds when
the paper's condition does, `tensor:balanced-subspace`), the test passes
exactly when the local component of `V_k` under `thm:large-component` is classical (its standard
module `X` is natural), `|S/Z(S)| > T_cl = p^{C d}` with `d` the stored original dimension, and
`V_k ≅ X^{⊕ m}` with `m ≥ 2` (`tensor:G5`, with the large classical components of `tensor:the-group-reductions`). -/
theorem test5_iff (C : ℕ) (hN : (orbL5 f.1 k (subL5 f.1 k)).length ≤ f.1.budget) :
    test5 C f k = true ↔ ∃ sg w, locK f.1 k = some (sg, w) ∧
      IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
      pOf f ^ (C * origDim f) <
        centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
          (blockKer (matK f.1 k).H
            (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
            (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)) ∧
      2 ≤ w.length := by
  have hcls := clsK_iff hf hz hk hirr hprim
  constructor
  · intro h
    simp only [test5, dimOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hc, hbig⟩, hm⟩, -⟩, -⟩ := h
    have hex : ∃ sg w, locK f.1 k = some (sg, w) := by
      cases hl : locK f.1 k with
      | none => simp [wK, hl] at hm
      | some sw => exact ⟨sw.1, sw.2, rfl⟩
    obtain ⟨sg, w, hl⟩ := hex
    have hwK : wK f.1 k = w := by simp [wK, hl]
    refine ⟨sg, w, hl, hcls.1 hc, ?_, hwK ▸ hm⟩
    rw [← ordK_eq hf hz hk hirr hprim (by rw [hl]; simp)]
    exact hbig
  · rintro ⟨sg, w, hl, hc, hbig, hm⟩
    have hwK : wK f.1 k = w := by simp [wK, hl]
    obtain ⟨hL, hcard⟩ := subL5_length hf hz hk hirr hprim hl
    have hn : 0 < coordN w := by
      have hd := GroupIso.W4Deep.dims_pos' hf hz k hk
      rcases Nat.eq_zero_or_pos (coordN w) with h0 | h0
      · rw [h0, mul_zero] at hcard; omega
      · exact h0
    have hM : coordM w = w.length := rfl
    rw [hM] at hcard
    simp only [test5, dimOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hcls.2 hc, ?_⟩, hwK ▸ hm⟩, ?_⟩, hN⟩
    · rw [ordK_eq hf hz hk hirr hprim (by rw [hl]; simp)]
      exact hbig
    · rw [hL, ← hcard]
      set m := w.length
      set n := coordN w
      have h1 : 1 ≤ m / 2 := by omega
      have h3 : 3 * (m / 2) ≤ 2 * m := by omega
      have h4 : 3 * (m - m / 2) ≤ 2 * m := by omega
      refine ⟨⟨Nat.mul_pos (by omega) hn, ?_⟩, ?_⟩
      · calc 3 * (m / 2 * n) = 3 * (m / 2) * n := by ring
          _ ≤ 2 * m * n := Nat.mul_le_mul_right _ h3
          _ = 2 * (m * n) := by ring
      · calc 3 * (m * n - m / 2 * n) = 3 * (m - m / 2) * n := by
              rw [← Nat.sub_mul]; ring
          _ ≤ 2 * m * n := Nat.mul_le_mul_right _ h4
          _ = 2 * (m * n) := by ring

end Block

end GroupIso.W6Deep
