import GroupIso.GroupIsoSec.CohomTransport.Grade.Span

/-!
# Listed cochains as vectors

Cochains of degree `i ≤ 2` of a table group `Q` of order `n`, with values in `F_p^D`, are listed by
`cochainIndex` as `n^i` vectors (`CohomTransInst.decCochain`, `group:problem-and-main-results`). For linear
algebra they are flattened to single vectors of length `n^i D`: the value at the tuple with index
`t` occupies coordinates `t D, …, t D + D - 1`.

* `decC p D f`: the decoded cochain of any degree; `CohomTransInst.decCochain` is the case `i = j`.
* `flatC`, `unflatC`: flattening and unflattening, in normal form.
* `cochEquiv`: the linear isomorphism `F_p^{n^i D} ≃ C^i(Q, F_p^D)`; `cochEquiv_flatC` and
  `decC_unflatC` relate it to the listed forms.
* `indC L s v`: the cochain with the value `v` at index `s` and `0` elsewhere; their spans are the
  cochains with values in a subspace (`span_indC`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix

/-! ### Definitions -/

/-- The flattened form of a listed cochain with `L` values of length `D`. -/
def flatC (D L : ℕ) (f : List FVec) : FVec :=
  (List.range (L * D)).map fun k => ent f (k / D) (k % D)

/-- The listed cochain with `L` values of length `D` read from a flattened vector, in normal
form. -/
def unflatC (p D L : ℕ) (v : FVec) : List FVec :=
  (List.range L).map fun t => (List.range D).map fun a => [md p (vel v (t * D + a))]

/-- The listed cochain with value `v` at index `s` and `0` elsewhere. -/
def indC (L s : ℕ) (v : FVec) : List FVec :=
  (List.range L).map fun t => if t = s then v else []

/-- The decoded cochain of degree `i` of a listed cochain. -/
def decC {T : CayleyTable} (p D : ℕ) {i : ℕ} (f : List FVec) :
    (Fin i → TableGroup T) → Fin D → ZMod p :=
  fun q => decVec (decFp p) D (f.getD (cochainIndex T.length q) [])

/-! ### The index of a tuple -/

section Index

theorem cochainIndex_zero {n : ℕ} (q : Fin 0 → Fin n) : cochainIndex n q = 0 := rfl

theorem cochainIndex_one {n : ℕ} (q : Fin 1 → Fin n) : cochainIndex n q = q 0 := by
  simp [cochainIndex]

theorem cochainIndex_two {n : ℕ} (q : Fin 2 → Fin n) : cochainIndex n q = q 0 * n + q 1 := by
  simp [cochainIndex, List.ofFn_succ]

theorem cochainIndex_oneT {T : CayleyTable} (q : Fin 1 → TableGroup T) :
    cochainIndex T.length q = Fin.val (n := T.length) (q 0) := cochainIndex_one q

theorem cochainIndex_twoT {T : CayleyTable} (q : Fin 2 → TableGroup T) :
    cochainIndex T.length q = Fin.val (n := T.length) (q 0) * T.length +
      Fin.val (n := T.length) (q 1) := cochainIndex_two q

theorem cochainIndex_lt' {n i : ℕ} (hi : i ≤ 2) (q : Fin i → Fin n) : cochainIndex n q < n ^ i := by
  interval_cases i
  · rw [cochainIndex_zero]; simp
  · exact cochainIndex_lt (Or.inl rfl) q
  · exact cochainIndex_lt (Or.inr rfl) q

theorem cochainIndex_injective {n i : ℕ} (hi : i ≤ 2) :
    Function.Injective (cochainIndex n (j := i)) := by
  intro q q' h
  interval_cases i
  · exact funext fun t => t.elim0
  · rw [cochainIndex_one, cochainIndex_one] at h
    funext t
    rw [Fin.fin_one_eq_zero t]
    exact Fin.ext h
  · rw [cochainIndex_two, cochainIndex_two] at h
    have h1 := (q 1).2
    have h1' := (q' 1).2
    have e0 : (q 0 : ℕ) = q' 0 := by
      have := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1', zero_add] at this
    have e1 : (q 1 : ℕ) = q' 1 := by rw [e0] at h; omega
    funext t
    fin_cases t
    · exact Fin.ext e0
    · exact Fin.ext e1

/-- The position of the coordinate `a` of the value at `q`, for `L = n^i` values. -/
def flatIdx {n i D L : ℕ} (hi : i ≤ 2) (hL : L = n ^ i) (x : (Fin i → Fin n) × Fin D) :
    Fin (L * D) :=
  ⟨cochainIndex n x.1 * D + x.2, by
    have h1 := cochainIndex_lt' hi x.1
    have h2 := x.2.2
    rw [hL]
    calc cochainIndex n x.1 * D + x.2 < cochainIndex n x.1 * D + D := by omega
      _ = (cochainIndex n x.1 + 1) * D := by ring
      _ ≤ n ^ i * D := Nat.mul_le_mul_right _ h1⟩

theorem flatIdx_injective {n i D L : ℕ} (hi : i ≤ 2) (hL : L = n ^ i) :
    Function.Injective (flatIdx (n := n) (D := D) hi hL) := by
  rintro ⟨q, a⟩ ⟨q', a'⟩ h
  have h' : cochainIndex n q * D + a = cochainIndex n q' * D + a' := congrArg Fin.val h
  have ha := a.2
  have ha' := a'.2
  have e1 : cochainIndex n q = cochainIndex n q' := by
    have := congrArg (· / D) h'
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add,
      Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha', zero_add] at this
  have e2 : (a : ℕ) = a' := by rw [e1] at h'; omega
  rw [cochainIndex_injective hi e1, Fin.ext e2]

/-- The positions of the coordinates of a flattened cochain. -/
noncomputable def flatEquiv {n i D L : ℕ} (hi : i ≤ 2) (hL : L = n ^ i) :
    (Fin i → Fin n) × Fin D ≃ Fin (L * D) :=
  Equiv.ofBijective (flatIdx hi hL) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨flatIdx_injective hi hL, by simp [Fintype.card_prod, hL]⟩)

theorem flatEquiv_apply {n i D L : ℕ} (hi : i ≤ 2) (hL : L = n ^ i)
    (x : (Fin i → Fin n) × Fin D) :
    ((flatEquiv hi hL x : Fin (L * D)) : ℕ) = cochainIndex n x.1 * D + x.2 := rfl

end Index

/-! ### The linear isomorphism -/

section Equiv

variable {T : CayleyTable} {p D i L : ℕ} (hi : i ≤ 2) (hL : L = T.length ^ i)

/-- The cochain of a flattened vector. -/
noncomputable def cochEquiv :
    (Fin (L * D) → ZMod p) ≃ₗ[ZMod p] ((Fin i → TableGroup T) → Fin D → ZMod p) where
  toFun v q a := v (flatEquiv hi hL (q, a))
  invFun f k := f ((flatEquiv hi hL).symm k).1 ((flatEquiv hi hL).symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun k => by simp
  right_inv f := funext fun q => funext fun a => by simp

theorem cochEquiv_apply (v : Fin (L * D) → ZMod p) (q : Fin i → TableGroup T)
    (a : Fin D) : cochEquiv hi hL v q a = v (flatEquiv hi hL (q, a)) := rfl

/-- Flattening is compatible with decoding. -/
theorem cochEquiv_flatC (f : List FVec) :
    cochEquiv hi hL (decVec (decFp p) (L * D) (flatC D L f)) =
      decC (T := T) p D f := by
  funext q a
  rw [cochEquiv_apply]
  simp only [decVec, decC, flatC]
  rw [getD_map_range _ _ (flatEquiv hi hL (q, a)).2, flatEquiv_apply, ent]
  have ha := a.2
  have e1 : (cochainIndex T.length q * D + a) / D = cochainIndex T.length q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  have e2 : (cochainIndex T.length q * D + a) % D = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  simp only at e1 e2 ⊢
  rw [e1, e2]

/-- The cochains with values in a subspace `W`. -/
def valSub (W : Submodule (ZMod p) (Fin D → ZMod p)) :
    Submodule (ZMod p) ((Fin i → TableGroup T) → Fin D → ZMod p) :=
  Submodule.pi Set.univ fun _ => W

theorem mem_valSub {W : Submodule (ZMod p) (Fin D → ZMod p)}
    {f : (Fin i → TableGroup T) → Fin D → ZMod p} : f ∈ valSub W ↔ ∀ q, f q ∈ W := by
  simp [valSub, Submodule.mem_pi]

variable [Fact p.Prime]

/-- Unflattening is compatible with decoding. -/
theorem decC_unflatC (v : FVec) :
    decC (T := T) p D (unflatC p D L v) =
      cochEquiv hi hL (decVec (decFp p) (L * D) v) := by
  funext q a
  rw [cochEquiv_apply]
  simp only [decVec, decC, unflatC]
  rw [getD_map_range _ _ (hL ▸ cochainIndex_lt' hi q), getD_map_range _ _ a.2, decFp_singleton,
    cast_md, flatEquiv_apply]
  rfl

include hi hL in
theorem decC_indC (s : Fin i → TableGroup T) (v : FVec) :
    decC (T := T) p D (indC L (cochainIndex T.length s) v) =
      Pi.single s (decVec (decFp p) D v) := by
  funext q
  simp only [decC, indC]
  rw [getD_map_range _ _ (hL ▸ cochainIndex_lt' hi q)]
  by_cases h : q = s
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (cochainIndex_injective hi h')), Pi.single_eq_of_ne h]
    funext a
    simp [decVec, decFp]

/-- The indicator cochains of the listed vectors, at all indices. -/
def indGens (L : ℕ) (vs : List FVec) : List (List FVec) :=
  ((List.range L).map fun s => vs.map (indC L s)).flatten

include hi hL in
/-- **The indicator cochains span the cochains with values in the span.** -/
theorem span_indGens (vs : List FVec) :
    Submodule.span (ZMod p) {f : (Fin i → TableGroup T) → Fin D → ZMod p |
      ∃ g ∈ indGens L vs, decC (T := T) p D g = f} =
      valSub (spanVecs (decFp p) D vs) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.1 hg
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hgl
    rw [SetLike.mem_coe, mem_valSub]
    intro q
    simp only [decC, indC]
    rw [getD_map_range _ _ (hL ▸ cochainIndex_lt' hi q)]
    split_ifs
    · exact Submodule.subset_span ⟨v, hv, rfl⟩
    · have : decVec (decFp p) D ([] : FVec) = 0 := funext fun a => by simp [decVec, decFp]
      rw [this]
      exact zero_mem _
  · intro f hf
    rw [mem_valSub] at hf
    have hsum : f = ∑ q, Pi.single q (f q) := (Finset.univ_sum_single f).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun q _ => ?_
    have hle : (spanVecs (decFp p) D vs).map (LinearMap.single (ZMod p)
        (fun _ : Fin i → TableGroup T => Fin D → ZMod p) q) ≤
        Submodule.span (ZMod p) {f : (Fin i → TableGroup T) → Fin D → ZMod p |
          ∃ g ∈ indGens L vs, decC (T := T) p D g = f} := by
      rw [spanVecs, Submodule.map_span_le]
      rintro _ ⟨v, hv, rfl⟩
      refine Submodule.subset_span ⟨indC L (cochainIndex T.length q) v, ?_, ?_⟩
      · exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, List.mem_range.2
          (hL ▸ cochainIndex_lt' hi q), rfl⟩, List.mem_map.2 ⟨v, hv, rfl⟩⟩
      · rw [decC_indC hi hL]
        rfl
    exact hle ⟨f q, hf q, rfl⟩

end Equiv

end GroupIso.GroupIsoSec.CohomAlg3
