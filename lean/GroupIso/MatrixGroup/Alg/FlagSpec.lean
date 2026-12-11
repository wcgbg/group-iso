import GroupIso.MatrixGroup.Alg.Defs
import GroupIso.MatrixGroup.Alg.Blocks

/-!
# Invariant composition flags: correctness

Item 1 of `thm:group-1`, the flag part of its proof (`thm:group-1`):
`flagL` lists bases of the terms of an invariant composition flag of `H = ⟨gens⟩ ≤ GL(d, p)`.

* `closed_of_gens`, `invariant_iff_ginv`: a set closed under the generator matrices is closed
  under `H`; a subspace is `H`-invariant exactly when it is invariant under the generator
  matrices (`GInv`).
* `nextSub_spec`: the next term is invariant, strictly larger, and of least dimension among the
  invariant spans `L + ⟨H v⟩`, `v ∉ L`; by `irreducible_of_min` it is an irreducible step.
* `flagL_spec`: the terms form an invariant composition flag.
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg Module Matrix

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Invariance under the generated group -/

section Gens

variable [Fact p.Prime] {d : ℕ}

omit [Fact p.Prime] in
theorem matLin_apply (M : FMat) (x : Vec p d) :
    matLin p d M x = decMat (decFp p) d d M *ᵥ x := by
  rw [matLin, Matrix.toLin'_apply]

theorem image_eq_of_subset (f : Vec p d →ₗ[ZMod p] Vec p d) (hf : Function.Injective f)
    {S : Set (Vec p d)} (h : f '' S ⊆ S) : f '' S = S :=
  Set.eq_of_subset_of_ncard_le h (by rw [Set.ncard_image_of_injective _ hf]) (Set.toFinite S)

/-- A set closed under the generator matrices is closed under the generated group. -/
theorem closed_of_gens (gens : List FMat) (S : Set (Vec p d))
    (hS : ∀ M ∈ gens, ∀ x ∈ S, decMat (decFp p) d d M *ᵥ x ∈ S) :
    ∀ g ∈ matGroup p d gens, ∀ x ∈ S, (g : Vec p d →ₗ[ZMod p] Vec p d) x ∈ S := by
  have key : ∀ g ∈ matGroup p d gens, (g : Vec p d →ₗ[ZMod p] Vec p d) '' S = S := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨M, hM, hgM⟩ := hg
      refine image_eq_of_subset _ (glin_injective g) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hgM, matLin_apply]
      exact hS M hM x hx
    | one => simp
    | mul g h _ _ ihg ihh =>
      rw [Units.val_mul, Module.End.mul_eq_comp, LinearMap.coe_comp, Set.image_comp, ihh, ihg]
    | inv g _ ih =>
      conv_lhs => rw [← ih]
      rw [← Set.image_comp, ← LinearMap.coe_comp, ← Module.End.mul_eq_comp, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Module.End.one_eq_id, LinearMap.id_coe, Set.image_id]
  intro g hg x hx
  rw [← key g hg]
  exact Set.mem_image_of_mem _ hx

/-- A generator matrix is an element of the generated group. -/
theorem gen_mem (gens : List FMat) (hgens : ∀ M ∈ gens, MatOK p d M) {M : FMat} (hM : M ∈ gens) :
    ∃ g ∈ matGroup p d gens, (g : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M := by
  have hu : IsUnit (decMat (decFp p) d d M) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (hgens M hM).2
  have hu' : IsUnit (matLin p d M) := by
    have := hu.map (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) (ZMod p) ≃ₐ[ZMod p] _)
    simpa [matLin, Matrix.toLinAlgEquiv'_apply] using this
  exact ⟨hu'.unit, Subgroup.subset_closure ⟨M, hM, rfl⟩, rfl⟩

/-- **Invariance under the generated group** is invariance under the generator matrices. -/
theorem invariant_iff_ginv (gens : List FMat) (hgens : ∀ M ∈ gens, MatOK p d M)
    (W : Submodule (ZMod p) (Vec p d)) :
    IsInvariant (matGroup p d gens) W ↔ GInv d gens W := by
  constructor
  · intro h M hM w hw
    obtain ⟨g, hg, hgM⟩ := gen_mem gens hgens hM
    have := h g hg w hw
    rwa [hgM, matLin_apply] at this
  · intro h g hg w hw
    exact closed_of_gens gens W (fun M hM x hx => h M hM x hx) g hg w hw

omit [Fact p.Prime] in
theorem ginv_bot (gens : List FMat) : GInv (p := p) d gens ⊥ := by
  intro A _ w hw
  rw [Submodule.mem_bot] at hw ⊢
  rw [hw, Matrix.mulVec_zero]

theorem ginv_sup {gens : List FMat} {W W' : Submodule (ZMod p) (Vec p d)} (h : GInv d gens W)
    (h' : GInv d gens W') : GInv d gens (W ⊔ W') := by
  intro A hA w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (h A hA a ha) (h' A hA b hb)

end Gens

/-! ### Lists of vectors -/

section Lists

variable [Fact p.Prime] {d : ℕ}

theorem vecSpan_append (l l' : List FVec) :
    vecSpan p d (l ++ l') = vecSpan p d l ⊔ vecSpan p d l' := by
  simp only [vecSpan, spanVecs, ← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

theorem vecSpan_nil : vecSpan p d [] = ⊥ := spanVecs_nil d

theorem mem_vecSpan_of_mem {l : List FVec} {v : FVec} (hv : v ∈ l) : (V[d] v) ∈ vecSpan p d l :=
  mem_spanVecs_of_mem hv

theorem vecSpan_le_iff {l : List FVec} {W : Submodule (ZMod p) (Vec p d)} :
    vecSpan p d l ≤ W ↔ ∀ v ∈ l, (V[d] v) ∈ W :=
  spanVecs_le_iff

/-- Linearly independent well-formed lists: the bases produced by the algorithm. -/
structure IsBasisL (d : ℕ) (W : List FVec) : Prop where
  indep : LinearIndependent (ZMod p) fun i : Fin W.length => V[d] W[i]
  wf : ∀ v ∈ W, WellFormedVec p 1 d v

theorem IsBasisL.finrank_eq {W : List FVec} (h : IsBasisL (p := p) d W) :
    finrank (ZMod p) (vecSpan p d W) = W.length := by
  rw [vecSpan, spanVecs_eq_span_range, finrank_span_eq_card h.indep, Fintype.card_fin]

theorem isBasisL_nil : IsBasisL (p := p) d [] :=
  haveI : IsEmpty (Fin ([] : List FVec).length) := Fin.isEmpty'
  ⟨linearIndependent_empty_type, fun _ hv => absurd hv List.not_mem_nil⟩

theorem isBasisL_clean (vs : List FVec) :
    IsBasisL (p := p) d (cleanVecs p d d (FpLA.spanBasis p d vs)) := by
  rw [cleanVecs_spanBasis]
  exact ⟨FpLA.spanBasis_linearIndependent d vs, FpLA.spanBasis_wellFormed d vs⟩

theorem vecSpan_clean (vs : List FVec) :
    vecSpan p d (cleanVecs p d d (FpLA.spanBasis p d vs)) = vecSpan p d vs := by
  rw [cleanVecs_spanBasis, vecSpan, FpLA.spanBasis_span]
  rfl

theorem IsBasisL.length_le {W : List FVec} (h : IsBasisL (p := p) d W) : W.length ≤ d := by
  rw [← h.finrank_eq]
  exact (Submodule.finrank_le _).trans (by simp)

theorem IsBasisL.eq_top {W : List FVec} (h : IsBasisL (p := p) d W) (hd : d ≤ W.length) :
    vecSpan p d W = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw [h.finrank_eq]; simp; have := h.length_le; omega)

end Lists

/-! ### The next flag term -/

section Next

variable [Fact p.Prime] {d : ℕ} (gens : List FMat)

theorem extSub_span (L : List FVec) (v : FVec) :
    vecSpan p d (extSub p d gens L v) = vecSpan p d L ⊔ spanVecs (decFp p) d (cyc p d gens v) := by
  rw [extSub, vecSpan_clean, vecSpan_append]
  rfl

theorem mem_extSub (L : List FVec) (v : FVec) : (V[d] v) ∈ vecSpan p d (extSub p d gens L v) := by
  rw [extSub_span]
  exact Submodule.mem_sup_right (cyc_spec d gens v).2.1

theorem le_extSub (L : List FVec) (v : FVec) : vecSpan p d L ≤ vecSpan p d (extSub p d gens L v) := by
  rw [extSub_span]
  exact le_sup_left

theorem extSub_ginv {L : List FVec} (hL : GInv d gens (vecSpan p d L)) (v : FVec) :
    GInv d gens (vecSpan p d (extSub p d gens L v)) := by
  rw [extSub_span]
  exact ginv_sup hL (cyc_spec d gens v).1

theorem extSub_le {L : List FVec} {v : FVec} {W : Submodule (ZMod p) (Vec p d)}
    (hW : GInv d gens W) (hLW : vecSpan p d L ≤ W) (hv : (V[d] v) ∈ W) :
    vecSpan p d (extSub p d gens L v) ≤ W := by
  rw [extSub_span]
  exact sup_le hLW ((cyc_spec d gens v).2.2 W hW hv)

/-- The invariant of the search for the next flag term. -/
def NextInv (L : List FVec) (processed : List FVec) (best : List FVec) : Prop :=
  IsBasisL (p := p) d best ∧ GInv d gens (vecSpan p d best) ∧ vecSpan p d L < vecSpan p d best ∧
    ∀ v ∈ processed, FpLA.memSpan p d L v = false →
      best.length ≤ (extSub p d gens L v).length

theorem nextInv_fold {L : List FVec} (hL : GInv d gens (vecSpan p d L)) :
    ∀ (l processed best : List FVec), NextInv (p := p) (d := d) gens L processed best →
      NextInv (p := p) (d := d) gens L (processed ++ l) (l.foldl (nextStep p d gens L) best)
  | [], processed, best, h => by simpa using h
  | v :: l, processed, best, h => by
    rw [List.foldl_cons, show processed ++ v :: l = (processed ++ [v]) ++ l by simp]
    refine nextInv_fold hL l _ _ ?_
    obtain ⟨hB, hG, hlt, hmin⟩ := h
    unfold nextStep
    by_cases hv : FpLA.memSpan p d L v = true
    · simp only [hv, ↓reduceIte]
      refine ⟨hB, hG, hlt, fun w hw hwL => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · exact hmin w hw hwL
      · rw [List.mem_singleton.1 hw] at hwL; rw [hwL] at hv; exact absurd hv (by simp)
    · have hv' : FpLA.memSpan p d L v = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, ↓reduceIte]
      have hvL : (V[d] v) ∉ vecSpan p d L := by
        rw [vecSpan, ← FpLA.memSpan_iff]; simpa using hv
      split_ifs with hlen
      · refine ⟨isBasisL_clean _, extSub_ginv gens hL v,
          lt_of_le_of_ne (le_extSub gens L v) fun he => hvL (he ▸ mem_extSub gens L v),
          fun w hw hwL => ?_⟩
        rcases List.mem_append.1 hw with hw | hw
        · exact hlen.le.trans (hmin w hw hwL)
        · rw [List.mem_singleton.1 hw]
      · refine ⟨hB, hG, hlt, fun w hw hwL => ?_⟩
        rcases List.mem_append.1 hw with hw | hw
        · exact hmin w hw hwL
        · rw [List.mem_singleton.1 hw]; omega

/-- **The next flag term** (`thm:group-1`): an invariant subspace strictly containing
`span L`, of least dimension among the invariant spans `L + ⟨H v⟩` with `v ∉ L`. -/
theorem nextSub_spec {budget : ℕ} (hb : p ^ d ≤ budget) {L : List FVec}
    (hLb : IsBasisL (p := p) d L) (hL : GInv d gens (vecSpan p d L)) (hlen : L.length < d) :
    IsBasisL (p := p) d (nextSub p d budget gens L) ∧
      GInv d gens (vecSpan p d (nextSub p d budget gens L)) ∧
      vecSpan p d L < vecSpan p d (nextSub p d budget gens L) ∧
      ∀ x : Vec p d, x ∉ vecSpan p d L → ∃ v : FVec, (V[d] v) = x ∧
        (nextSub p d budget gens L).length ≤ (extSub p d gens L v).length := by
  have h0 : NextInv (p := p) (d := d) gens L [] (cleanVecs p d d (FpLA.spanBasis p d (units d))) := by
    have htop : vecSpan p d (cleanVecs p d d (FpLA.spanBasis p d (units d))) = ⊤ := by
      rw [vecSpan_clean]; exact spanVecs_units d
    refine ⟨isBasisL_clean _, htop ▸ ginv_top d gens, ?_, fun _ hv => absurd hv List.not_mem_nil⟩
    rw [htop]
    refine lt_top_iff_ne_top.2 fun he => ?_
    have := hLb.finrank_eq
    rw [he, finrank_top] at this
    simp at this
    omega
  have h := nextInv_fold gens hL (allVecs p d budget) [] _ h0
  rw [List.nil_append] at h
  obtain ⟨hB, hG, hlt, hmin⟩ := h
  refine ⟨hB, hG, hlt, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := allVecs_complete (p := p) hb x
  refine ⟨v, rfl, hmin v hv ?_⟩
  have : ¬ FpLA.memSpan p d L v = true := by rw [FpLA.memSpan_iff]; exact hx
  simpa using this

/-- The next flag term is an irreducible step over `span L`. -/
theorem nextSub_irreducible (hgens : ∀ M ∈ gens, MatOK p d M) {budget : ℕ} (hb : p ^ d ≤ budget)
    {L : List FVec} (hLb : IsBasisL (p := p) d L) (hL : GInv d gens (vecSpan p d L))
    (hlen : L.length < d) :
    IsIrreducibleRel (matGroup p d gens) (vecSpan p d L)
      (vecSpan p d (nextSub p d budget gens L)) := by
  obtain ⟨hB, -, hlt, hmin⟩ := nextSub_spec gens hb hLb hL hlen
  refine irreducible_of_min _ hlt fun x hx => ?_
  obtain ⟨v, rfl, hv⟩ := hmin x hx
  refine ⟨vecSpan p d (extSub p d gens L v), ?_, fun W hW hLW hxW => ?_⟩
  · have hE : IsBasisL (p := p) d (extSub p d gens L v) := isBasisL_clean _
    rw [hB.finrank_eq, hE.finrank_eq]
    exact hv
  · exact extSub_le gens ((invariant_iff_ginv gens hgens W).1 hW) hLW hxW

end Next

/-! ### The flag -/

section Flag

variable [Fact p.Prime] {d : ℕ} (gens : List FMat)

omit [Fact p.Prime] in
theorem flag_append_of_le (F : List (List FVec)) (L' : List FVec) {i : ℕ} (hi : i ≤ F.length) :
    FlagOut.flag p d (F ++ [L'], ([] : List (List (List FVec)))) i =
      FlagOut.flag p d (F, ([] : List (List (List FVec)))) i := by
  unfold FlagOut.flag
  split_ifs with h0
  · rfl
  · simp only
    rw [List.getD_append _ _ _ _ (by omega)]

omit [Fact p.Prime] in
theorem flag_append_last (F : List (List FVec)) (L' : List FVec) :
    FlagOut.flag p d (F ++ [L'], ([] : List (List (List FVec)))) (F.length + 1) = vecSpan p d L' := by
  unfold FlagOut.flag
  simp

/-- The invariant of the flag loop after `k` steps. -/
def FlagInv (k : ℕ) (st : List FVec × List (List FVec)) : Prop :=
  IsBasisL (p := p) d st.1 ∧ GInv d gens (vecSpan p d st.1) ∧
    vecSpan p d st.1 = FlagOut.flag p d (st.2, ([] : List (List (List FVec)))) st.2.length ∧
    (∀ B ∈ st.2, IsBasisL (p := p) d B) ∧
    (∀ i ≤ st.2.length, GInv d gens (FlagOut.flag p d (st.2, ([] : List (List (List FVec)))) i)) ∧
    (∀ i < st.2.length, IsIrreducibleRel (matGroup p d gens)
      (FlagOut.flag p d (st.2, ([] : List (List (List FVec)))) i)
      (FlagOut.flag p d (st.2, ([] : List (List (List FVec)))) (i + 1))) ∧
    min k d ≤ st.1.length

theorem flagInv_step (hgens : ∀ M ∈ gens, MatOK p d M) {budget : ℕ} (hb : p ^ d ≤ budget)
    (k : ℕ) (st : List FVec × List (List FVec)) (h : FlagInv (p := p) (d := d) gens k st) :
    FlagInv (p := p) (d := d) gens (k + 1) (flagStep p d budget gens st) := by
  obtain ⟨hB, hG, hspan, hBs, hGs, hirr, hk⟩ := h
  unfold flagStep
  split_ifs with hlen
  · obtain ⟨hB', hG', hlt', -⟩ := nextSub_spec gens hb hB hG hlen
    set L' := nextSub p d budget gens st.1
    have hlen' : st.1.length < L'.length := by
      rw [← hB.finrank_eq, ← hB'.finrank_eq]
      exact Submodule.finrank_lt_finrank_of_lt hlt'
    refine ⟨hB', hG', ?_, fun B hB0 => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [flag_append_last]
    · rcases List.mem_append.1 hB0 with hB0 | hB0
      · exact hBs B hB0
      · rw [List.mem_singleton.1 hB0]; exact hB'
    · simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i (st.2.length + 1) with hi' | hi'
      · rw [flag_append_of_le _ _ (by omega)]; exact hGs i (by omega)
      · obtain rfl : i = st.2.length + 1 := by omega
        rw [flag_append_last]; exact hG'
    · simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i st.2.length with hi' | hi'
      · rw [flag_append_of_le _ _ hi'.le, flag_append_of_le _ _ hi']
        exact hirr i hi'
      · obtain rfl : i = st.2.length := by omega
        rw [flag_append_of_le _ _ le_rfl, flag_append_last, ← hspan]
        exact nextSub_irreducible gens hgens hb hB hG hlen
    · show min (k + 1) d ≤ L'.length
      omega
  · exact ⟨hB, hG, hspan, hBs, hGs, hirr, by omega⟩

theorem flagInv_fold (hgens : ∀ M ∈ gens, MatOK p d M) {budget : ℕ} (hb : p ^ d ≤ budget) :
    ∀ k, FlagInv (p := p) (d := d) gens k ((List.range k).foldl (fun st _ => flagStep p d budget gens st) ([], []))
  | 0 => by
    simp only [List.range_zero, List.foldl_nil]
    refine ⟨isBasisL_nil, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun i hi => ?_,
      fun i hi => absurd hi (by simp), by simp⟩
    · rw [vecSpan_nil]; exact ginv_bot gens
    · simp [FlagOut.flag, vecSpan_nil]
    · simp only [List.length_nil, Nat.le_zero] at hi
      subst hi
      simp only [FlagOut.flag, ↓reduceIte]
      exact ginv_bot gens
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact flagInv_step gens hgens hb k _ (flagInv_fold hgens hb k)

/-- **The flag** (item 1 of `thm:group-1`): the terms of `flagL`
form an invariant composition flag of `H`, and they are bases. -/
theorem flagL_spec (hgens : ∀ M ∈ gens, MatOK p d M) {budget : ℕ} (hb : p ^ d ≤ budget)
    (X : List (List (List FVec))) :
    IsCompositionFlag (matGroup p d gens) (flagL p d budget gens).length
      (FlagOut.flag p d (flagL p d budget gens, X)) ∧
      ∀ B ∈ flagL p d budget gens, IsBasisL (p := p) d B := by
  obtain ⟨hB, -, hspan, hBs, hGs, hirr, hk⟩ := flagInv_fold gens hgens hb d
  have hfl : ∀ i, FlagOut.flag p d (flagL p d budget gens, X) i =
      FlagOut.flag p d (flagL p d budget gens, ([] : List (List (List FVec)))) i := fun _ => rfl
  refine ⟨⟨by simp [FlagOut.flag], ?_, fun i hi => ?_, fun i hi => ?_⟩, hBs⟩
  · rw [hfl]
    unfold flagL
    rw [← hspan]
    exact hB.eq_top (by omega)
  · rw [hfl, invariant_iff_ginv gens hgens]
    exact hGs i hi
  · rw [hfl, hfl]
    exact hirr i hi

end Flag

end GroupIso.MatrixGroup.Alg
