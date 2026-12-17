import GroupIso.GroupIsoSec.Layer.Quotient
import GroupIso.GroupIsoSec.Layer.TablePolyTime

/-!
# The radical test and the descent step of `group:main` (proof of `group:main`): test whether the solvable radical is trivial, and
otherwise pass to `G / E(G)`, with `E(G)` as in `group:characteristic-selection`.

## Main definitions

* `hasRad T`: whether the solvable radical of the table group is nontrivial.
* `desc T`: the table of `G / E(G)`, relabelled on `0, …, |G / E(G)| - 1` (`quotTable`); the empty
  table when `T` is not a group table or its radical is trivial.

## Main results

* `hasRad_eq_false_iff`, `hasRad_iff`: the radical test (`group:main`, `srad_eq_bot_iff`).
* `hasRad_iso`: the test is invariant under isomorphism.
* `desc_valid`: `G / E(G)` is a group of at most half the order, as `E(G) ≠ 1`.
* `desc_iso`: isomorphic groups have isomorphic quotients, as `E` is characteristic.
* `desc_size`: the quotient table is never longer to encode.
* `hasRad_polyTime`, `desc_polyTime`: both run in polynomial time.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM

/-- Whether the solvable radical of the table group is nontrivial. -/
def hasRad (T : CayleyTable) : Bool := !(sradL T == [idElt T])

/-- The table of `G / E(G)`; the empty table when `T` is not a group table or has a trivial
radical. -/
def desc (T : CayleyTable) : CayleyTable :=
  if isGroupTableB T && hasRad T then quotTable T (eacharL T) else []

/-! ### The radical test -/

theorem hasRad_eq_false_iff {T : CayleyTable} (hT : IsGroupTable T) :
    hasRad T = false ↔ letI := hT.group; srad (TableGroup T) = ⊥ := by
  let _ := hT.group
  have hmul : ∀ a b : TableGroup T, (a * b).1 = T.mulD a.1 b.1 := fun _ _ => rfl
  rw [hasRad, Bool.not_eq_false', beq_iff_eq, sradL_eq hmul, subList_eq_bot_iff hmul]

/-- **The radical test** (`group:main`): the radical is trivial exactly when there is no
nontrivial abelian normal subgroup. -/
theorem hasRad_iff {T : CayleyTable} (hT : IsGroupTable T) :
    hasRad T = false ↔ (letI := hT.group;
      ∀ N : Subgroup (TableGroup T), N.Normal → IsMulCommutative N → N = ⊥) := by
  rw [hasRad_eq_false_iff hT]
  let _ := hT.group
  exact srad_eq_bot_iff

theorem hasRad_iso {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S)
    (h : Nonempty (TableIso hT hS)) : hasRad T = hasRad S := by
  let _ := hT.group
  let _ := hS.group
  obtain ⟨φ⟩ := h
  have key : hasRad T = false ↔ hasRad S = false := by
    rw [hasRad_eq_false_iff hT, hasRad_eq_false_iff hS, ← map_srad φ]
    constructor
    · intro h; rw [h, Subgroup.map_bot]
    · intro h
      exact (Subgroup.map_eq_bot_iff_of_injective _ φ.injective).1 h
  cases hT' : hasRad T <;> cases hS' : hasRad S <;> simp_all

/-! ### The descent step -/

theorem desc_eq {T : CayleyTable} (hT : IsGroupTable T) (hr : hasRad T = true) :
    desc T = quotTable T (eacharL T) := by
  rw [desc, ite_eq_left]
  rw [(isGroupTableB_iff T).2 hT, hr, Bool.and_self]

theorem mem_eacharL {T : CayleyTable} (hT : IsGroupTable T) (u : ℕ) :
    u ∈ eacharL T ↔ ∃ h : u < T.length,
      elt T u h ∈ (letI := hT.group; eachar (TableGroup T)) := by
  let _ := hT.group
  rw [eacharL_eq (fun _ _ => rfl), mem_subList]
  rfl

theorem quot_isGroupTable {T : CayleyTable} (hT : IsGroupTable T) :
    IsGroupTable (quotTable T (eacharL T)) := by
  let _ := hT.group
  have := eachar_characteristic (G := TableGroup T)
  exact quotTable_isGroupTable (fun _ _ => rfl) (eachar (TableGroup T)) (mem_eacharL hT)

/-- `G / E(G)` is a group of at most half the order. -/
theorem desc_valid {T : CayleyTable} (hT : IsGroupTable T) (hr : hasRad T = true) :
    IsGroupTable (desc T) ∧ 2 * (desc T).length ≤ T.length := by
  rw [desc_eq hT hr]
  refine ⟨quot_isGroupTable hT, ?_⟩
  let _ := hT.group
  have := eachar_characteristic (G := TableGroup T)
  rw [card_quotTable (fun _ _ => rfl) (eachar (TableGroup T)) (mem_eacharL hT)]
  have hs : srad (TableGroup T) ≠ ⊥ := fun h => by
    rw [← hasRad_eq_false_iff hT] at h
    rw [h] at hr; exact Bool.false_ne_true hr
  have hE : 2 ≤ Nat.card (eachar (TableGroup T)) := by
    rcases Nat.lt_or_ge (Nat.card (eachar (TableGroup T))) 2 with h | h
    · have h1 : Nat.card (eachar (TableGroup T)) = 1 := by
        have := Nat.card_pos (α := eachar (TableGroup T)); omega
      exact absurd (Subgroup.card_eq_one.1 h1) (eachar_ne_bot hs)
    · exact h
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (eachar (TableGroup T))
  rw [Nat.card_eq_fintype_card (α := TableGroup T),
    show Fintype.card (TableGroup T) = T.length from Fintype.card_fin _] at hcard
  rw [hcard]
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ hE

theorem nonempty_tableIso_congr {T T' S S' : CayleyTable} (eT : T = T') (eS : S = S')
    (hT : IsGroupTable T) (hS : IsGroupTable S) (hT' : IsGroupTable T') (hS' : IsGroupTable S') :
    Nonempty (TableIso hT hS) → Nonempty (TableIso hT' hS') := by
  subst eT; subst eS; exact id

/-- The quotients of isomorphic groups by `E` are isomorphic (`E` is characteristic). -/
theorem quot_iso {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S)
    (h : Nonempty (TableIso hT hS)) :
    Nonempty (TableIso (quot_isGroupTable hT) (quot_isGroupTable hS)) := by
  let _ := hT.group
  let _ := hS.group
  let _ := (quot_isGroupTable hT).group
  let _ := (quot_isGroupTable hS).group
  obtain ⟨φ⟩ := h
  have := eachar_characteristic (G := TableGroup T)
  have := eachar_characteristic (G := TableGroup S)
  let eT := quotEquiv (fun _ _ => rfl) (eachar (TableGroup T)) (mem_eacharL hT)
    (quot_isGroupTable hT)
  let eS := quotEquiv (fun _ _ => rfl) (eachar (TableGroup S)) (mem_eacharL hS)
    (quot_isGroupTable hS)
  let ψ := QuotientGroup.congr (eachar (TableGroup T)) (eachar (TableGroup S)) φ (map_eachar φ)
  exact ⟨(eT.trans ψ).trans eS.symm⟩

theorem desc_iso {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S)
    (hT' : IsGroupTable (desc T)) (hS' : IsGroupTable (desc S)) (hrT : hasRad T = true)
    (hrS : hasRad S = true) (h : Nonempty (TableIso hT hS)) :
    Nonempty (TableIso hT' hS') :=
  nonempty_tableIso_congr (desc_eq hT hrT).symm (desc_eq hS hrS).symm _ _ _ _
    (quot_iso hT hS h)

/-- The quotient table is never longer to encode. -/
theorem desc_size (T : CayleyTable) : (encTable (desc T)).length ≤ (encTable T).length := by
  by_cases h : isGroupTableB T && hasRad T
  · rw [Bool.and_eq_true] at h
    have hT := (isGroupTableB_iff T).1 h.1
    have hv := desc_valid hT h.2
    rw [encTable_length_eq hv.1, encTable_length_eq hT]
    exact tableSize_mono (by omega)
  · rw [desc, ite_eq_right_iff.2 (fun h' => absurd h' h)]
    exact Nat.zero_le _

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem hasRad_polyTime : ComputableInPolyTime hasRad encTable encBool := by
  unfold hasRad; polytime

theorem cosetRep_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ × ℕ => cosetRep x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encL encUnary)) encUnary := by
  unfold cosetRep; polytime

@[fun_prop] theorem cosetRep_polyTime' {T : γ → CayleyTable} {E : γ → List ℕ} {a : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hE : ComputableInPolyTime E enc encL)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => cosetRep (T x) (E x) (a x)) enc encUnary :=
  cosetRep_polyTime.comp (g := fun x => (T x, E x, a x)) (hT.prod (hE.prod ha))

theorem reps_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => reps x.1 x.2) (encPair encTable encL) encL := by
  unfold reps; polytime

@[fun_prop] theorem reps_polyTime' {T : γ → CayleyTable} {E : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hE : ComputableInPolyTime E enc encL) :
    ComputableInPolyTime (fun x => reps (T x) (E x)) enc encL :=
  reps_polyTime.comp (g := fun x => (T x, E x)) (hT.prod hE)

theorem qIdx_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ × ℕ => qIdx x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encL encUnary)) encUnary := by
  unfold qIdx; polytime

@[fun_prop] theorem qIdx_polyTime' {T : γ → CayleyTable} {E : γ → List ℕ} {a : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hE : ComputableInPolyTime E enc encL)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => qIdx (T x) (E x) (a x)) enc encUnary :=
  qIdx_polyTime.comp (g := fun x => (T x, E x, a x)) (hT.prod (hE.prod ha))

theorem quotTable_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ => quotTable x.1 x.2) (encPair encTable encL) encTable := by
  unfold quotTable; polytime

@[fun_prop] theorem quotTable_polyTime' {T : γ → CayleyTable} {E : γ → List ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hE : ComputableInPolyTime E enc encL) :
    ComputableInPolyTime (fun x => quotTable (T x) (E x)) enc encTable :=
  quotTable_polyTime.comp (g := fun x => (T x, E x)) (hT.prod hE)

theorem desc_polyTime : ComputableInPolyTime desc encTable encTable := by
  have := hasRad_polyTime
  have := isGroupTableB_polyTime
  unfold desc; polytime

end PolyTime

end GroupIso.Layer
