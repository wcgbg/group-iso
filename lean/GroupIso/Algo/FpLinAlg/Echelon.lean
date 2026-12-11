import GroupIso.Algo.FpLinAlg.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Linear algebra over `F_p`: echelon insertion

The list-level facts behind `Spec.lean`. A list of naturals `v` is read as the finitely supported
vector `decL p v : ℕ → ZMod p`. On vectors of a common length `L`:

* `subMul`, `scale` and `inv` are `u - c • v`, `c • v` and the inverse modulo `p`;
* `reduce p B v` differs from `v` by an element of the span of the basis `B`, and vanishes at
  every pivot of `B` (`reduce_spec`);
* `elim` keeps the invariant `Inv`: an echelon basis (later vectors vanish at earlier pivots),
  and the basis together with the rejected vectors (shifted back to their place) spans the
  processed vectors (`inv_elim`, `Inv.span_eq`);
* an echelon family is linearly independent, and an element of its span vanishing at every pivot
  is zero (`tri_coef`, `tri_linearIndependent`, `tri_mem_of_mem_sup`).
-/

namespace GroupIso.FpLA

/-! ### Folds that keep or replace the accumulator -/

/-- A fold whose step keeps the accumulator or replaces it by the current element (when `P`
holds) returns either its start, with `P` false everywhere, or an element satisfying `P`. -/
theorem foldl_keep_or_replace {α : Type*} (P : α → Prop) (f : α → α → α)
    (hf : ∀ acc b, (f acc b = acc ∧ ¬ P b) ∨ (f acc b = b ∧ P b)) :
    ∀ (l : List α) (acc : α),
      (l.foldl f acc = acc ∧ ∀ b ∈ l, ¬ P b) ∨ (l.foldl f acc ∈ l ∧ P (l.foldl f acc))
  | [], acc => Or.inl ⟨rfl, by simp⟩
  | a :: l, acc => by
    rw [List.foldl_cons]
    rcases foldl_keep_or_replace P f hf l (f acc a) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hf acc a with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · refine Or.inl ⟨h1.trans h3, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h4
        · exact h2 b hb
      · right
        rw [h1, h3]
        exact ⟨List.mem_cons_self, h4⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem pivotIdx_spec (k : ℕ) (v : List ℕ) :
    (pivotIdx k v = k ∧ ∀ i < k, v.getD i 0 = 0) ∨
      (pivotIdx k v < k ∧ v.getD (pivotIdx k v) 0 ≠ 0) := by
  unfold pivotIdx
  rcases foldl_keep_or_replace (fun i => v.getD i 0 ≠ 0)
      (fun acc i => if v.getD i 0 = 0 then acc else i)
      (fun acc b => by
        by_cases h : v.getD b 0 = 0
        · exact Or.inl ⟨ite_eq_left h, fun hn => hn h⟩
        · exact Or.inr ⟨ite_eq_right h, h⟩) (List.range k).reverse k with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, fun i hi => by simpa using h2 i (by simpa using hi)⟩
  · exact Or.inr ⟨by simpa using h1, h2⟩

theorem mul_inv_eq_one {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    (a : ZMod p) * (inv p a : ZMod p) = 1 := by
  have key : ∀ b : ℕ, a * b % p = 1 ↔ ((a * b : ℕ) : ZMod p) = 1 := fun b => by
    have := ZMod.natCast_eq_natCast_iff' (a * b) 1 p
    rw [Nat.cast_one, Nat.mod_eq_of_lt hp.out.one_lt] at this
    exact this.symm
  unfold inv
  rcases foldl_keep_or_replace (fun b => a * b % p = 1)
      (fun acc b => if a * b % p = 1 then b else acc)
      (fun acc b => by
        by_cases h : a * b % p = 1
        · exact Or.inr ⟨ite_eq_left h, h⟩
        · exact Or.inl ⟨ite_eq_right h, h⟩) (List.range p) 0 with
    ⟨_, h2⟩ | ⟨_, h2⟩
  · refine absurd ?_ (h2 ((a : ZMod p)⁻¹).val (List.mem_range.2 (ZMod.val_lt _)))
    rw [key]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ ha
  · simpa using (key _).1 h2

/-! ### Decoding lists of naturals -/

/-- A list of naturals as a finitely supported vector over `ZMod p`. -/
def decL (p : ℕ) (v : List ℕ) : ℕ → ZMod p := fun i => (v.getD i 0 : ZMod p)

/-- All entries are below `p`. -/
def Bnd (p : ℕ) (v : List ℕ) : Prop := ∀ a ∈ v, a < p

theorem getD_lt {p : ℕ} [NeZero p] {v : List ℕ} (hv : Bnd p v) (i : ℕ) : v.getD i 0 < p := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < v.length
  · rw [List.getElem?_eq_getElem hi]
    exact hv _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]
    exact NeZero.pos p

theorem natCast_eq_zero_iff_of_lt {p a : ℕ} (ha : a < p) : (a : ZMod p) = 0 ↔ a = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h ha, fun h => h ▸ dvd_zero p⟩

theorem decL_eq_zero_iff {p : ℕ} [NeZero p] {v : List ℕ} (hv : Bnd p v) (i : ℕ) :
    decL p v i = 0 ↔ v.getD i 0 = 0 :=
  natCast_eq_zero_iff_of_lt (getD_lt hv i)

theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem getD_drop (v : List ℕ) (k i : ℕ) : (v.drop k).getD i 0 = v.getD (k + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem length_subMul (p c : ℕ) (u v : List ℕ) :
    (subMul p c u v).length = min u.length v.length := by
  simp [subMul]

theorem decL_subMul {p : ℕ} [NeZero p] (c : ℕ) {u v : List ℕ} (h : u.length = v.length) :
    decL p (subMul p c u v) = decL p u - (c : ZMod p) • decL p v := by
  funext i
  simp only [decL, subMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith]
  by_cases hi : i < u.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
    simp only [Option.getD_some]
    rw [ZMod.natCast_mod]
    push_cast [Nat.cast_sub (Nat.mod_lt c (NeZero.pos p)).le]
    rw [ZMod.natCast_self, ZMod.natCast_mod]
    ring
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    simp

theorem bnd_subMul (p c : ℕ) [NeZero p] (u v : List ℕ) : Bnd p (subMul p c u v) := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simp only [subMul, List.getElem_zipWith]
  exact Nat.mod_lt _ (NeZero.pos p)

theorem decL_scale (p c : ℕ) (v : List ℕ) : decL p (scale p c v) = (c : ZMod p) • decL p v := by
  funext i
  simp only [decL, scale, List.getD_eq_getElem?_getD, List.getElem?_map, Pi.smul_apply,
    smul_eq_mul]
  cases v[i]? <;> simp

theorem bnd_scale (p c : ℕ) [NeZero p] (v : List ℕ) : Bnd p (scale p c v) := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact Nat.mod_lt _ (NeZero.pos p)

/-! ### Reduction against an echelon basis -/

variable {p : ℕ}

/-- The span of the vectors of a basis. -/
abbrev spanB (p : ℕ) (B : Basis) : Submodule (ZMod p) (ℕ → ZMod p) :=
  Submodule.span (ZMod p) {f | ∃ x ∈ B, decL p x.2 = f}

theorem spanB_mono {B B' : Basis} (h : ∀ x ∈ B, x ∈ B') : spanB p B ≤ spanB p B' :=
  Submodule.span_mono fun _ ⟨x, hx, hf⟩ => ⟨x, h x hx, hf⟩

theorem mem_spanB {B : Basis} {x : ℕ × List ℕ} (hx : x ∈ B) : decL p x.2 ∈ spanB p B :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem reduce_append (B : Basis) (x : ℕ × List ℕ) (v : List ℕ) :
    reduce p (B ++ [x]) v = subMul p ((reduce p B v).getD x.1 0) (reduce p B v) x.2 := by
  simp [reduce, List.foldl_append]

theorem bnd_reduce [NeZero p] : ∀ (B : Basis) {v : List ℕ}, Bnd p v → Bnd p (reduce p B v)
  | [], _, hv => hv
  | _ :: B, _, _ => bnd_reduce B (bnd_subMul _ _ _ _)

/-- `reduce` moves `v` within its class modulo the span of `B`, to a vector vanishing at every
pivot of `B`. -/
theorem reduce_spec [NeZero p] {L : ℕ} (B : Basis) (hlen : ∀ x ∈ B, x.2.length = L)
    (hone : ∀ x ∈ B, decL p x.2 x.1 = 1) (hpw : B.Pairwise fun a b => decL p b.2 a.1 = 0)
    {v : List ℕ} (hv : v.length = L) :
    (reduce p B v).length = L ∧ decL p (reduce p B v) - decL p v ∈ spanB p B ∧
      ∀ x ∈ B, decL p (reduce p B v) x.1 = 0 := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨hv, by simp [reduce], by simp⟩
  | append_singleton B x ih =>
    rw [List.pairwise_append] at hpw
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => hlen y (by simp [hy]))
      (fun y hy => hone y (by simp [hy])) hpw.1
    have hx : x.2.length = L := hlen x (by simp)
    have hdec : decL p (reduce p (B ++ [x]) v) =
        decL p (reduce p B v) - decL p (reduce p B v) x.1 • decL p x.2 := by
      rw [reduce_append, decL_subMul _ (h1.trans hx.symm)]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [reduce_append, length_subMul, h1, hx, min_self]
    · rw [hdec, sub_right_comm]
      exact Submodule.sub_mem _ (spanB_mono (fun y hy => by simp [hy]) h2)
        (Submodule.smul_mem _ _ (mem_spanB (by simp)))
    · intro y hy
      rw [hdec]
      rcases List.mem_append.1 hy with hy | hy
      · simp [h3 y hy, hpw.2.2 y hy x (by simp)]
      · rw [List.mem_singleton] at hy
        subst hy
        simp [hone y (by simp)]

/-! ### The invariant of echelon insertion -/

/-- Shift a vector `k` places to the right, filling with zeros. -/
def shiftR (p k : ℕ) : (ℕ → ZMod p) →ₗ[ZMod p] (ℕ → ZMod p) where
  toFun f i := if i < k then 0 else f (i - k)
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

theorem shiftR_apply_of_lt {k i : ℕ} (f : ℕ → ZMod p) (h : i < k) : shiftR p k f i = 0 := by
  simp [shiftR, h]

theorem shiftR_decL_drop {k : ℕ} {w : List ℕ} (hw : ∀ i < k, w.getD i 0 = 0) :
    shiftR p k (decL p (w.drop k)) = decL p w := by
  funext i
  by_cases h : i < k
  · simp only [decL, hw i h, Nat.cast_zero]
    exact shiftR_apply_of_lt _ h
  · simp only [shiftR, LinearMap.coe_mk, AddHom.coe_mk, h, ite_false, decL, getD_drop]
    rw [Nat.add_sub_cancel' (by omega)]

/-- The span of the rejected vectors, shifted back to their place. -/
abbrev spanR (p k : ℕ) (R : List (List ℕ)) : Submodule (ZMod p) (ℕ → ZMod p) :=
  Submodule.span (ZMod p) {f | ∃ r ∈ R, shiftR p k (decL p r) = f}

/-- The span of a list of vectors. -/
abbrev spanV (p : ℕ) (vs : List (List ℕ)) : Submodule (ZMod p) (ℕ → ZMod p) :=
  Submodule.span (ZMod p) {f | ∃ v ∈ vs, decL p v = f}

/-- The invariant of `elim p k` on vectors of length `L`, after processing `vs`. -/
structure Inv (p k L : ℕ) (vs : List (List ℕ)) (st : Basis × List (List ℕ)) : Prop where
  piv : ∀ x ∈ st.1, x.1 < k
  len : ∀ x ∈ st.1, x.2.length = L
  one : ∀ x ∈ st.1, decL p x.2 x.1 = 1
  pw : st.1.Pairwise fun a b => decL p b.2 a.1 = 0
  bndB : ∀ x ∈ st.1, Bnd p x.2
  lenR : ∀ r ∈ st.2, r.length = L - k
  bndR : ∀ r ∈ st.2, Bnd p r
  memB : ∀ x ∈ st.1, decL p x.2 ∈ spanV p vs
  memR : ∀ r ∈ st.2, shiftR p k (decL p r) ∈ spanV p vs
  memV : ∀ v ∈ vs, decL p v ∈ spanB p st.1 ⊔ spanR p k st.2
  card : st.1.length + st.2.length = vs.length

theorem spanV_mono {vs vs' : List (List ℕ)} (h : ∀ v ∈ vs, v ∈ vs') : spanV p vs ≤ spanV p vs' :=
  Submodule.span_mono fun _ ⟨v, hv, hf⟩ => ⟨v, h v hv, hf⟩

theorem spanR_mono {k : ℕ} {R R' : List (List ℕ)} (h : ∀ r ∈ R, r ∈ R') :
    spanR p k R ≤ spanR p k R' :=
  Submodule.span_mono fun _ ⟨r, hr, hf⟩ => ⟨r, h r hr, hf⟩

theorem Inv.spanB_le {k L : ℕ} {vs : List (List ℕ)} {st : Basis × List (List ℕ)}
    (h : Inv p k L vs st) : spanB p st.1 ≤ spanV p vs :=
  Submodule.span_le.2 fun _ ⟨x, hx, hf⟩ => hf ▸ h.memB x hx

theorem Inv.spanR_le {k L : ℕ} {vs : List (List ℕ)} {st : Basis × List (List ℕ)}
    (h : Inv p k L vs st) : spanR p k st.2 ≤ spanV p vs :=
  Submodule.span_le.2 fun _ ⟨r, hr, hf⟩ => hf ▸ h.memR r hr

theorem Inv.span_eq {k L : ℕ} {vs : List (List ℕ)} {st : Basis × List (List ℕ)}
    (h : Inv p k L vs st) : spanV p vs = spanB p st.1 ⊔ spanR p k st.2 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨v, hv, hf⟩ => hf ▸ h.memV v hv)
    (sup_le h.spanB_le h.spanR_le)

theorem Inv.reduce_spec [NeZero p] {k L : ℕ} {vs : List (List ℕ)} {st : Basis × List (List ℕ)}
    (h : Inv p k L vs st) {v : List ℕ} (hv : v.length = L) :
    (reduce p st.1 v).length = L ∧ decL p (reduce p st.1 v) - decL p v ∈ spanB p st.1 ∧
      ∀ x ∈ st.1, decL p (reduce p st.1 v) x.1 = 0 :=
  FpLA.reduce_spec st.1 h.len h.one h.pw hv

theorem inv_nil (k L : ℕ) : Inv p k L [] ([], []) where
  piv := by simp
  len := by simp
  one := by simp
  pw := List.Pairwise.nil
  bndB := by simp
  lenR := by simp
  bndR := by simp
  memB := by simp
  memR := by simp
  memV := by simp
  card := rfl

theorem inv_step [Fact p.Prime] {k L : ℕ} {vs : List (List ℕ)} {B : Basis} {R : List (List ℕ)}
    (h : Inv p k L vs (B, R)) {v : List ℕ} (hv : v.length = L) (hvb : Bnd p v) :
    Inv p k L (vs ++ [v]) (elimStep p k (B, R) v) := by
  obtain ⟨hwl, hws, hwp⟩ := h.reduce_spec hv
  have hwb : Bnd p (reduce p B v) := bnd_reduce B hvb
  have hvs : ∀ u ∈ vs, u ∈ vs ++ [v] := fun u hu => by simp [hu]
  have hvmem : decL p v ∈ spanV p (vs ++ [v]) := Submodule.subset_span ⟨v, by simp, rfl⟩
  have hdiff : decL p (reduce p B v) - decL p v ∈ spanV p (vs ++ [v]) :=
    spanV_mono hvs (h.spanB_le hws)
  have hwmem : decL p (reduce p B v) ∈ spanV p (vs ++ [v]) := by
    simpa using Submodule.add_mem _ hdiff hvmem
  -- `v` is the reduced vector plus an element of the span of the old basis
  have hv_eq : decL p v = decL p (reduce p B v) - (decL p (reduce p B v) - decL p v) := by
    abel
  simp only [elimStep]
  rcases pivotIdx_spec k (reduce p B v) with ⟨hj, hz⟩ | ⟨hj, hnz⟩
  · -- the reduced vector vanishes on the first `k` coordinates: it is rejected
    rw [hj, ite_eq_right (lt_irrefl k)]
    have hshift := shiftR_decL_drop (p := p) hz
    refine
      { piv := h.piv, len := h.len, one := h.one, pw := h.pw, bndB := h.bndB, lenR := ?_,
        bndR := ?_, memB := ?_, memR := ?_, memV := ?_, card := ?_ }
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact h.lenR r hr
      · rw [List.mem_singleton.1 hr, List.length_drop, hwl]
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact h.bndR r hr
      · rw [List.mem_singleton.1 hr]
        exact fun a ha => hwb a (List.mem_of_mem_drop ha)
    · exact fun x hx => spanV_mono hvs (h.memB x hx)
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact spanV_mono hvs (h.memR r hr)
      · rw [List.mem_singleton.1 hr, hshift]
        exact hwmem
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · have hle : spanB p B ⊔ spanR p k R ≤ spanB p B ⊔ spanR p k (R ++ [(reduce p B v).drop k]) :=
          sup_le_sup le_rfl (spanR_mono fun r hr => by simp [hr])
        exact hle (h.memV u hu)
      · rw [List.mem_singleton.1 hu, hv_eq]
        refine Submodule.sub_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left hws)
        rw [← hshift]
        exact Submodule.subset_span ⟨_, by simp, rfl⟩
    · simp only [List.length_append, List.length_singleton]
      have hc : B.length + R.length = vs.length := h.card
      omega
  · -- a new pivot
    rw [ite_eq_left hj]
    set w := reduce p B v with hw
    set j := pivotIdx k w with hjdef
    set c := inv p (w.getD j 0) with hc
    have hwj : decL p w j ≠ 0 := by
      rw [Ne, decL_eq_zero_iff hwb]
      exact hnz
    have hcw : decL p w j * (c : ZMod p) = 1 := mul_inv_eq_one hwj
    have hb : decL p (scale p c w) = (c : ZMod p) • decL p w := decL_scale _ _ _
    have hw_eq : decL p w = decL p w j • decL p (scale p c w) := by
      rw [hb, smul_smul, hcw, one_smul]
    have hBs : ∀ x ∈ B, x ∈ B ++ [(j, scale p c w)] := fun x hx => by simp [hx]
    refine
      { piv := ?_, len := ?_, one := ?_, pw := ?_, bndB := ?_, lenR := h.lenR, bndR := h.bndR,
        memB := ?_, memR := fun r hr => spanV_mono hvs (h.memR r hr), memV := ?_, card := ?_ }
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.piv x hx
      · rw [List.mem_singleton.1 hx]; exact hj
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.len x hx
      · rw [List.mem_singleton.1 hx]; simpa [scale] using hwl
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.one x hx
      · rw [List.mem_singleton.1 hx, hb]
        simpa [mul_comm] using hcw
    · rw [List.pairwise_append]
      refine ⟨h.pw, List.pairwise_singleton _ _, fun a ha b hb' => ?_⟩
      rw [List.mem_singleton.1 hb', hb]
      simp [hwp a ha]
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.bndB x hx
      · rw [List.mem_singleton.1 hx]; exact bnd_scale _ _ _
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact spanV_mono hvs (h.memB x hx)
      · rw [List.mem_singleton.1 hx, hb]
        exact Submodule.smul_mem _ _ hwmem
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · have hle : spanB p B ⊔ spanR p k R ≤ spanB p (B ++ [(j, scale p c w)]) ⊔ spanR p k R :=
          sup_le_sup (spanB_mono hBs) le_rfl
        exact hle (h.memV u hu)
      · rw [List.mem_singleton.1 hu, hv_eq]
        refine Submodule.mem_sup_left (Submodule.sub_mem _ ?_ (spanB_mono hBs hws))
        rw [hw_eq]
        exact Submodule.smul_mem _ _ (mem_spanB (x := (j, scale p c w)) (by simp))
    · simp only [List.length_append, List.length_singleton]
      have hc : B.length + R.length = vs.length := h.card
      omega

theorem inv_elim [Fact p.Prime] (k L : ℕ) (vs : List (List ℕ))
    (hvs : ∀ v ∈ vs, v.length = L ∧ Bnd p v) : Inv p k L vs (elim p k vs) := by
  induction vs using List.reverseRecOn with
  | nil => exact inv_nil k L
  | append_singleton vs v ih =>
    have he : elim p k (vs ++ [v]) = elimStep p k (elim p k vs) v := by
      simp [elim, List.foldl_append]
    rw [he]
    have hv := hvs v (by simp)
    exact inv_step (ih fun u hu => hvs u (by simp [hu])) hv.1 hv.2

/-! ### Echelon families -/

section Tri

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

/-- The triangular argument: if `e i (v i) = 1` and `e i (v t) = 0` for `i < t`, a combination of
the `v t` killed by every `e i` has zero coefficients (look at the first nonzero one). -/
theorem tri_coef {s : ℕ} (v : Fin s → M) (e : Fin s → M →ₗ[F] F)
    (h1 : ∀ i, e i (v i) = 1) (h0 : ∀ i t, i < t → e i (v t) = 0) (c : Fin s → F)
    (hc : ∀ i, e i (∑ t, c t • v t) = 0) : ∀ i, c i = 0 := by
  suffices H : ∀ i : ℕ, ∀ hi : i < s, c ⟨i, hi⟩ = 0 from fun i => H i.1 i.2
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have := hc ⟨i, hi⟩
    rw [map_sum, Finset.sum_eq_single ⟨i, hi⟩] at this
    · simpa [h1] using this
    · intro t _ hti
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hti) with h | h
      · simp [ih t.1 h t.2]
      · simp [h0 ⟨i, hi⟩ t h]
    · simp

theorem tri_linearIndependent {s : ℕ} (v : Fin s → M) (e : Fin s → M →ₗ[F] F)
    (h1 : ∀ i, e i (v i) = 1) (h0 : ∀ i t, i < t → e i (v t) = 0) : LinearIndependent F v :=
  Fintype.linearIndependent_iff.2 fun g hg => tri_coef v e h1 h0 g fun i => by rw [hg, map_zero]

theorem tri_eq_zero {s : ℕ} (v : Fin s → M) (e : Fin s → M →ₗ[F] F)
    (h1 : ∀ i, e i (v i) = 1) (h0 : ∀ i t, i < t → e i (v t) = 0) {f : M}
    (hf : f ∈ Submodule.span F (Set.range v)) (he : ∀ i, e i f = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hf
  have hc := tri_coef v e h1 h0 c he
  simp [hc]

/-- An element of `span v ⊔ T` killed by every `e i` lies in `T`, if `T` is killed by every
`e i`. -/
theorem tri_mem_of_mem_sup {s : ℕ} (v : Fin s → M) (e : Fin s → M →ₗ[F] F)
    (h1 : ∀ i, e i (v i) = 1) (h0 : ∀ i t, i < t → e i (v t) = 0) {T : Submodule F M}
    (hT : ∀ t ∈ T, ∀ i, e i t = 0) {f : M} (hf : f ∈ Submodule.span F (Set.range v) ⊔ T)
    (he : ∀ i, e i f = 0) : f ∈ T := by
  obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.1 hf
  have : a = 0 := tri_eq_zero v e h1 h0 ha fun i => by
    have := he i
    rwa [map_add, hT t ht i, add_zero] at this
  simpa [this] using ht

end Tri

theorem setOf_mem_eq_range {α β : Type*} (l : List α) (g : α → β) :
    {f | ∃ x ∈ l, g x = f} = Set.range fun i : Fin l.length => g l[i] := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.getElem_mem i.2, rfl⟩

theorem image_setOf_mem {α β γ : Type*} (l : List α) (g : α → β) (φ : β → γ) :
    φ '' {f | ∃ x ∈ l, g x = f} = {f | ∃ x ∈ l, φ (g x) = f} := by
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem linearIndependent_map_iff {R M α β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (l : List α) (g : α → β) (φ : β → M) :
    LinearIndependent R (fun i : Fin (l.map g).length => φ (l.map g)[i]) ↔
      LinearIndependent R fun i : Fin l.length => φ (g l[i]) := by
  rw [← linearIndependent_equiv (finCongr (List.length_map g).symm)]
  apply iff_of_eq
  congr 1
  funext i
  simp

/-! ### Restriction to the first coordinates -/

/-- The first `k` coordinates. -/
abbrev resK (p k : ℕ) : (ℕ → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) :=
  LinearMap.funLeft (ZMod p) (ZMod p) fun i : Fin k => (i : ℕ)

theorem resK_apply (k : ℕ) (f : ℕ → ZMod p) (i : Fin k) : resK p k f i = f i := rfl

theorem mem_ker_resK {k : ℕ} {f : ℕ → ZMod p} :
    f ∈ LinearMap.ker (resK p k) ↔ ∀ i < k, f i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.2

theorem resK_shiftR (k : ℕ) (f : ℕ → ZMod p) : resK p k (shiftR p k f) = 0 := by
  funext i
  exact shiftR_apply_of_lt f i.2

theorem spanR_le_ker {k : ℕ} (R : List (List ℕ)) : spanR p k R ≤ LinearMap.ker (resK p k) :=
  Submodule.span_le.2 fun _ ⟨_, _, hf⟩ => hf ▸ resK_shiftR k _

/-! ### Consequences of the invariant -/

section InvLemmas

variable {k L : ℕ} {vs : List (List ℕ)} {st : Basis × List (List ℕ)}

/-- The basis vectors, as a family. -/
abbrev vB (p : ℕ) (B : Basis) : Fin B.length → ℕ → ZMod p := fun i => decL p B[i].2

/-- Evaluation at the pivots. -/
abbrev eB (p : ℕ) (B : Basis) : Fin B.length → (ℕ → ZMod p) →ₗ[ZMod p] ZMod p :=
  fun i => LinearMap.proj (R := ZMod p) (φ := fun _ : ℕ => ZMod p) B[i].1

theorem Inv.spanB_eq (_h : Inv p k L vs st) :
    spanB p st.1 = Submodule.span (ZMod p) (Set.range (vB p st.1)) := by
  rw [spanB, setOf_mem_eq_range st.1 fun x => decL p x.2]

theorem Inv.tri_one (h : Inv p k L vs st) (i : Fin st.1.length) : eB p st.1 i (vB p st.1 i) = 1 :=
  h.one _ (List.getElem_mem _)

theorem Inv.tri_zero (h : Inv p k L vs st) (i t : Fin st.1.length) (hit : i < t) :
    eB p st.1 i (vB p st.1 t) = 0 :=
  List.pairwise_iff_getElem.1 h.pw i t i.2 t.2 hit

/-- An element of `spanB ⊔ T` vanishing at the pivots lies in `T`, if `T` vanishes at the
pivots. -/
theorem Inv.mem_of_mem_sup [Fact p.Prime] (h : Inv p k L vs st) {T : Submodule (ZMod p) (ℕ → ZMod p)}
    (hT : ∀ t ∈ T, ∀ x ∈ st.1, t x.1 = 0) {f : ℕ → ZMod p} (hf : f ∈ spanB p st.1 ⊔ T)
    (he : ∀ x ∈ st.1, f x.1 = 0) : f ∈ T := by
  rw [h.spanB_eq] at hf
  exact tri_mem_of_mem_sup (vB p st.1) (eB p st.1) h.tri_one h.tri_zero
    (fun t ht i => hT t ht _ (List.getElem_mem _)) hf fun i => he _ (List.getElem_mem _)

theorem Inv.vanish_of_mem_ker (h : Inv p k L vs st) {t : ℕ → ZMod p}
    (ht : t ∈ LinearMap.ker (resK p k)) : ∀ x ∈ st.1, t x.1 = 0 :=
  fun x hx => mem_ker_resK.1 ht x.1 (h.piv x hx)

/-- The basis vectors, restricted to the first `k` coordinates, are linearly independent. -/
theorem Inv.linearIndependent_resK [Fact p.Prime] (h : Inv p k L vs st) :
    LinearIndependent (ZMod p) fun i : Fin st.1.length => resK p k (decL p st.1[i].2) := by
  have hli := tri_linearIndependent (vB p st.1) (eB p st.1) h.tri_one h.tri_zero
  refine hli.map (f := resK p k) (Submodule.disjoint_def.2 fun f hf hk => ?_)
  exact tri_eq_zero (vB p st.1) (eB p st.1) h.tri_one h.tri_zero hf fun i =>
    h.vanish_of_mem_ker hk _ (List.getElem_mem _)

theorem Inv.map_resK (h : Inv p k L vs st) :
    Submodule.map (resK p k) (spanV p vs) = Submodule.map (resK p k) (spanB p st.1) := by
  rw [h.span_eq, Submodule.map_sup]
  have : Submodule.map (resK p k) (spanR p k st.2) = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
    exact spanR_le_ker _
  rw [this, sup_bot_eq]

theorem Inv.finrank_map_resK [Fact p.Prime] (h : Inv p k L vs st) :
    Module.finrank (ZMod p) (Submodule.map (resK p k) (spanB p st.1)) = st.1.length := by
  rw [h.spanB_eq, Submodule.map_span, ← Set.range_comp]
  exact (finrank_span_eq_card h.linearIndependent_resK).trans (Fintype.card_fin _)

end InvLemmas

/-! ### Decoding the inputs and outputs -/

section Decode

open Matrix

theorem length_vecN (n : ℕ) (v : FVec) : (vecN p n v).length = n := by
  simp [vecN]

theorem bnd_vecN [NeZero p] (n : ℕ) (v : FVec) : Bnd p (vecN p n v) := by
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  exact Nat.mod_lt _ (NeZero.pos p)

theorem decVec_vecN (n : ℕ) (v : FVec) :
    decVec (decFp p) n v = resK p n (decL p (vecN p n v)) := by
  funext i
  simp [decVec, decFp, decL, vecN, i.2]

theorem decVec_toFVec (n : ℕ) (u : List ℕ) :
    decVec (decFp p) n (toFVec u) = resK p n (decL p u) := by
  funext i
  simp only [decVec, decFp, toFVec, resK_apply, decL, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases u[(i : ℕ)]? <;> rfl

theorem wellFormed_toFVec {n : ℕ} {u : List ℕ} (hl : u.length = n) (hb : Bnd p u) :
    WellFormedVec p 1 n (toFVec u) := by
  refine ⟨by simpa [toFVec] using hl, fun e he => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun b hb' => by rw [List.mem_singleton.1 hb']; exact hb a ha⟩

theorem all_take_eq_zero_iff (w : List ℕ) (n : ℕ) :
    ((w.take n).all fun a => decide (a = 0)) = true ↔ ∀ i < n, w.getD i 0 = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    rw [List.getD_eq_getElem?_getD]
    by_cases hw : i < w.length
    · rw [List.getElem?_eq_getElem hw]
      have hi' : i < (w.take n).length := by simp [hi, hw]
      have := h (w.take n)[i] (List.getElem_mem hi')
      simpa using this
    · rw [List.getElem?_eq_none (by omega)]
      rfl
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_take] at hi
    have := h i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this

theorem all_eq_zero_iff {w : List ℕ} {n : ℕ} (hl : w.length = n) :
    (w.all fun a => decide (a = 0)) = true ↔ ∀ i < n, w.getD i 0 = 0 := by
  rw [← all_take_eq_zero_iff, List.take_of_length_le hl.le]

theorem getD_map_of_zero (g : ℕ → ℕ) (hg : g 0 = 0) (l : List ℕ) (i : ℕ) :
    (l.map g).getD i 0 = g (l.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hg]

theorem natCast_sub_mod {a : ℕ} (ha : a ≤ p) : (((p - a) % p : ℕ) : ZMod p) = -(a : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_sub ha, ZMod.natCast_self, zero_sub]

/-- The coordinates `n, …, n + m - 1`. -/
abbrev shiftM (p n m : ℕ) : (ℕ → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
  LinearMap.funLeft (ZMod p) (ZMod p) fun j : Fin m => n + (j : ℕ)

theorem shiftM_apply (n m : ℕ) (f : ℕ → ZMod p) (j : Fin m) : shiftM p n m f j = f (n + j) := rfl

theorem shiftM_shiftR (n m : ℕ) (f : ℕ → ZMod p) : shiftM p n m (shiftR p n f) = resK p m f := by
  funext j
  simp [shiftR]

/-- The augmented columns of `A`. -/
abbrev colsA (p n m : ℕ) (A : FMat) : List (List ℕ) := (List.range m).map (augCol p n m A)

theorem length_augCol (n m : ℕ) (A : FMat) (j : ℕ) : (augCol p n m A j).length = n + m := by
  simp [augCol]

theorem bnd_augCol [hp : Fact p.Prime] (n m : ℕ) (A : FMat) (j : ℕ) : Bnd p (augCol p n m A j) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    exact Nat.mod_lt _ hp.out.pos
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
    split_ifs
    · exact hp.out.one_lt
    · exact hp.out.pos

theorem inv_elimCols [Fact p.Prime] (n m : ℕ) (A : FMat) :
    Inv p n (n + m) (colsA p n m A) (elimCols p n m A) :=
  inv_elim n (n + m) _ fun v hv => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv
    exact ⟨length_augCol n m A j, bnd_augCol n m A j⟩

theorem inv_elimN [Fact p.Prime] (n : ℕ) (vs : List FVec) :
    Inv p n n (vs.map (vecN p n)) (elim p n (vs.map (vecN p n))) :=
  inv_elim n n _ fun v hv => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hv
    exact ⟨length_vecN n u, bnd_vecN n u⟩

theorem resK_augCol (n m : ℕ) (A : FMat) (j : Fin m) :
    resK p n (decL p (augCol p n m A j)) = (decMat (decFp p) n m A).col j := by
  funext i
  rw [resK_apply, Matrix.col_apply]
  simp only [decL, augCol]
  rw [List.getD_append _ _ _ _ (by simp), getD_map_range, ite_eq_left i.2]
  simp [entry, decFp, decMat]

theorem shiftM_augCol (n m : ℕ) (A : FMat) (j : Fin m) :
    shiftM p n m (decL p (augCol p n m A j)) = Pi.single j 1 := by
  funext i
  rw [shiftM_apply]
  simp only [decL, augCol]
  rw [List.getD_append_right _ _ _ _ (by simp), getD_map_range]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, i.2, ite_eq_left,
    Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp

/-- The kernel of `f ↦ (first n coordinates) - A (next m coordinates)` contains the augmented
columns, hence their span. -/
theorem resK_eq_mulVec_shiftM (n m : ℕ) (A : FMat) {f : ℕ → ZMod p}
    (hf : f ∈ spanV p (colsA p n m A)) :
    resK p n f = decMat (decFp p) n m A *ᵥ shiftM p n m f := by
  let Φ := resK p n - (decMat (decFp p) n m A).mulVecLin ∘ₗ shiftM p n m
  suffices h : spanV p (colsA p n m A) ≤ LinearMap.ker Φ by
    have := h hf
    rw [LinearMap.mem_ker] at this
    simpa [Φ, sub_eq_zero] using this
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, hv, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
  have h1 := resK_augCol (p := p) n m A ⟨j, List.mem_range.1 hj⟩
  have h2 := shiftM_augCol (p := p) n m A ⟨j, List.mem_range.1 hj⟩
  simp only at h1 h2
  simp [Φ, h1, h2]

/-- `∑ x_j • (col_j(A), e_j)`, that is, the vector `(A x, x)`. -/
def sumAug (p n m : ℕ) (A : FMat) (x : Fin m → ZMod p) : ℕ → ZMod p :=
  ∑ j : Fin m, x j • decL p (augCol p n m A j)

theorem sumAug_mem (n m : ℕ) (A : FMat) (x : Fin m → ZMod p) :
    sumAug p n m A x ∈ spanV p (colsA p n m A) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩, rfl⟩)

theorem resK_sumAug (n m : ℕ) (A : FMat) (x : Fin m → ZMod p) :
    resK p n (sumAug p n m A x) = decMat (decFp p) n m A *ᵥ x := by
  simp only [sumAug, map_sum, map_smul, resK_augCol]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem shiftM_sumAug (n m : ℕ) (A : FMat) (x : Fin m → ZMod p) :
    shiftM p n m (sumAug p n m A x) = x := by
  simp only [sumAug, map_sum, map_smul, shiftM_augCol]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem spanVecs_eq_map (n : ℕ) (vs : List FVec) :
    spanVecs (decFp p) n vs = Submodule.map (resK p n) (spanV p (vs.map (vecN p n))) := by
  rw [spanVecs, Submodule.map_span, image_setOf_mem]
  congr 1
  ext f
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨vecN p n v, List.mem_map_of_mem hv, (decVec_vecN n v).symm⟩
  · rintro ⟨_, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ⟨v, hv, decVec_vecN n v⟩

/-! ### The right-hand side of a linear system -/

theorem length_rhs (n m : ℕ) (b : FVec) : (vecN p n b ++ List.replicate m 0).length = n + m := by
  simp [length_vecN]

theorem bnd_rhs [NeZero p] (n m : ℕ) (b : FVec) : Bnd p (vecN p n b ++ List.replicate m 0) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact bnd_vecN n b a ha
  · rw [(List.mem_replicate.1 ha).2]
    exact NeZero.pos p

theorem resK_rhs (n m : ℕ) (b : FVec) :
    resK p n (decL p (vecN p n b ++ List.replicate m 0)) = decVec (decFp p) n b := by
  rw [decVec_vecN]
  funext i
  simp only [resK_apply, decL]
  rw [List.getD_append _ _ _ _ (by rw [length_vecN]; exact i.2)]

theorem shiftM_rhs (n m : ℕ) (b : FVec) :
    shiftM p n m (decL p (vecN p n b ++ List.replicate m 0)) = 0 := by
  funext j
  simp only [shiftM_apply, decL]
  rw [List.getD_append_right _ _ _ _ (by rw [length_vecN]; omega), length_vecN,
    Nat.add_sub_cancel_left, List.getD_replicate _ j.2]
  simp

/-- Reducing `(b, 0)` against the basis of the augmented columns gives `(b + A z, z)`. -/
theorem solve_key [Fact p.Prime] (n m : ℕ) (A : FMat) (b : FVec) :
    resK p n (decL p (reduce p (elimCols p n m A).1 (vecN p n b ++ List.replicate m 0))) =
      decVec (decFp p) n b + decMat (decFp p) n m A *ᵥ
        shiftM p n m (decL p (reduce p (elimCols p n m A).1 (vecN p n b ++ List.replicate m 0))) := by
  have h := inv_elimCols (p := p) n m A
  obtain ⟨-, hs, -⟩ := h.reduce_spec (length_rhs (p := p) n m b)
  have hk := resK_eq_mulVec_shiftM n m A (h.spanB_le hs)
  rw [map_sub, map_sub, resK_rhs, shiftM_rhs, sub_zero] at hk
  rw [← hk]
  abel

end Decode

end GroupIso.FpLA
