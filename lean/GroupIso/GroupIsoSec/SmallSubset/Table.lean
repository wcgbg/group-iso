import GroupIso.GroupIsoSec.SmallSubset.Action
import GroupIso.GroupIsoSec.SmallSubset.PolyTime

/-!
# `group:small-subset`: the whole table

`group:module`. The algorithm of `Defs.lean` is polynomial-time and correct, given the two
black boxes with their certificates and specifications (`algT_polyTime`, `alg_spec`).

* Every entry of the table has size at most `entryBound` (`step_size`), on every input: entries
  are normalized, except the first one, which lists the generators of the input.
* The table has `min(budget, 2^k)` entries, `2^k` on valid inputs. With the size bound as
  invariant, `GroupIso.memoTableWith_spec` certifies it, and `step_spec` proves its entries
  correct on valid inputs.
* The last entry, for the full mask `2^k - 1`, is the transporter of `A + m` onto `B + m` in the
  action on `Ω ⊔ Λ`; `transOutSpec_restrict` transfers it to `Γ`.
-/

namespace GroupIso.GroupIsoSec.SmallSubsetAlg

open Turing.MultiTapeTM Equiv

/-! ### Size of the entries -/

/-- A bound on the entries of the table: the first entry, or a normalized one. -/
def entryBound (par : Par) : ℕ :=
  (encOut (some (List.range par.1, par.2.2.2))).length + 8 * (par.1 + 1) ^ 4

theorem length_normL_le (n : ℕ) (p : List ℕ) :
    (encPermL (normL n p)).length ≤ n * (2 * n + 1) := by
  have h := length_encList_le encUnary (normL n p) (b := n) (fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    simp)
  simpa [normL] using h

theorem combine_size (sg : SgAlg) (n : ℕ) (cs : List Coset) :
    (encOut (combine sg n cs)).length ≤ 8 * (n + 1) ^ 4 := by
  unfold combine
  split
  · simp [encOut, encOption_none]
  · rw [encOut, encOption_some, List.length_cons, length_encPair]
    set L := ((sg (n, unionGens n cs)).take (n * n)).map fun i =>
      normL n ((unionGens n cs).getD i [])
    have h1 : (encList encUnary (normL n (firstRep cs))).length ≤ n * (2 * n + 1) :=
      length_normL_le n (firstRep cs)
    have h2 : (encList (encList encUnary) L).length ≤ L.length * (2 * (n * (2 * n + 1)) + 1) :=
      length_encList_le encPermL L (b := n * (2 * n + 1)) (fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact length_normL_le _ _)
    have h3 : L.length ≤ n * n := by
      simp only [L, List.length_map, List.length_take]
      exact min_le_left _ _
    have h4 : L.length * (2 * (n * (2 * n + 1)) + 1) ≤ n * n * (2 * (n * (2 * n + 1)) + 1) :=
      Nat.mul_le_mul_right _ h3
    have h5 : 1 + (2 * (n * (2 * n + 1)) + 1 + n * n * (2 * (n * (2 * n + 1)) + 1)) ≤
        8 * (n + 1) ^ 4 := by
      ring_nf; nlinarith
    dsimp only
    omega

theorem step_size (tr : TrAlg) (sg : SgAlg) (par : Par) (T : List TransOut) :
    (encOut (step tr sg par T)).length ≤ entryBound par := by
  unfold step entryBound
  split
  · exact (combine_size sg par.1 _).trans (Nat.le_add_left _ _)
  · exact Nat.le_add_right _ _

/-! ### Certificates of the glue -/

/-- Instances as tuples. -/
abbrev encTup : Tup ↪ List Bool :=
  encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
    (encPair (encList (encList encUnary)) (encPair (encList encUnary)
      (encPair (encList encUnary) encUnary)))))

theorem parOf_polyTime : ComputableInPolyTime parOf encTup encPar := by
  unfold parOf
  polytime

theorem countOf_polyTime : ComputableInPolyTime countOf encTup encUnary := by
  unfold countOf
  exact ComputableInPolyTime.binary_min_unary' (by polytime)
    (ComputableInPolyTime.binary_two_pow.comp (g := fun t : Tup => t.2.2.2.2.1.length)
      (by polytime))

theorem restrictOut_polyTime : ComputableInPolyTime (fun x : ℕ × TransOut => restrictOut x.1 x.2)
    (encPair encUnary encOut) encOut := by
  unfold restrictOut
  exact ComputableInPolyTime.optionMapWithInput (ComputableInPolyTime.snd _ _)
    (f := fun (x : ℕ × TransOut) (c : Coset) => (c.1.take x.1, c.2.map (List.take x.1)))
    (by polytime)

theorem entryBase_polyTime : ComputableInPolyTime
    (fun t : Tup => (some (List.range (parOf t).1, (parOf t).2.2.2) : TransOut)) encTup encOut :=
  have := parOf_polyTime
  by polytime

theorem entryBound_polyBounded :
    PolyBounded (fun t : Tup => (encTup t).length) fun t => entryBound (parOf t) := by
  have hn : ComputableInPolyTime (fun t : Tup => (parOf t).1) encTup encUnary :=
    (ComputableInPolyTime.fst _ _).comp parOf_polyTime
  exact entryBase_polyTime.polyBounded_length.add
    ((PolyBounded.const 8).mul ((hn.polyBounded.add (PolyBounded.const 1)).pow 4))

/-! ### The table -/

/-- Validity of a tuple: validity of the instance. -/
def ValidT (t : Tup) : Prop := (SmallSubsetInst.equivTuple.symm t).Valid

/-- The invariant of entry `i`: the size bound, and the transporter of subproblem `i` on valid
inputs. -/
def EntryInv (t : Tup) (i : ℕ) (e : TransOut) : Prop :=
  (encOut e).length ≤ entryBound (parOf t) ∧ (ValidT t → EntryOK (parOf t) i e)

theorem parOK_of_validT {t : Tup} (h : ValidT t) : ParOK (parOf t) := by
  obtain ⟨φ, hφ⟩ := h.act
  exact parOK_of_valid (I := SmallSubsetInst.equivTuple.symm t) h hφ

variable {tr : TrAlg} {sg : SgAlg}

/-- **The table**: polynomial-time, and every entry satisfies its invariant. -/
theorem table_spec (htr : ComputableInPolyTime tr encTrIn encOut)
    (hsg : ComputableInPolyTime sg encSgIn (encList encUnary)) (htrS : TrSpec tr)
    (hsgS : SgSpec sg) :
    ComputableInPolyTime (table tr sg) encTup (encList encOut) ∧
      ∀ t i, i < countOf t → EntryInv t i (List.courseOfValuesVal (step tr sg (parOf t)) i) :=
  memoTableWith_spec parOf_polyTime countOf_polyTime (step_polyTime htr hsg) EntryInv
    (fun _ T _ hT => ⟨step_size tr sg _ T, fun hv =>
      step_spec htrS hsgS (parOK_of_validT hv) T fun i hi => (hT i hi).2 hv⟩)
    entryBound_polyBounded (fun _ _ _ _ h => h.1)

theorem algT_polyTime (htr : ComputableInPolyTime tr encTrIn encOut)
    (hsg : ComputableInPolyTime sg encSgIn (encList encUnary)) (htrS : TrSpec tr)
    (hsgS : SgSpec sg) : ComputableInPolyTime (algT tr sg) encTup encOut := by
  have hT := (table_spec htr hsg htrS hsgS).1
  have hidx : ComputableInPolyTime (fun t : Tup => countOf t - 1) encTup encUnary :=
    ComputableInPolyTime.unary_sub' countOf_polyTime (ComputableInPolyTime.const 1)
  have hget : ComputableInPolyTime (fun t : Tup => (table tr sg t).getD (countOf t - 1) none)
      encTup encOut := ComputableInPolyTime.listGetDWithInput hT hidx none
  exact restrictOut_polyTime.comp (g := fun t : Tup =>
    (t.1, (table tr sg t).getD (countOf t - 1) none)) ((ComputableInPolyTime.fst _ _).prod hget)

/-- The full mask selects all of `A` and `B`. -/
theorem entryOK_full {par : Par} (hpar : ParOK par) {e : TransOut}
    (h : EntryOK par (2 ^ par.2.1.length - 1) e) :
    TransOutSpec (genGroup par.1 par.2.2.2) {h | SetMaps h par.2.1 par.2.2.1} e := by
  have hpopc : popc par.2.1.length (2 ^ par.2.1.length - 1) = par.2.1.length := by
    rw [popc, bitsBelow_full, List.length_range]
  have hsel : sel par.2.2.1 par.2.1.length (2 ^ par.2.1.length - 1) = par.2.2.1 := by
    rw [sel, bitsBelow_full]
    apply List.ext_getElem (by simp [hpar.len])
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem]
  rw [EntryOK, hpopc, hsel, List.take_length] at h
  exact h

/-- **Correctness** on valid instances. -/
theorem alg_spec (htr : ComputableInPolyTime tr encTrIn encOut)
    (hsg : ComputableInPolyTime sg encSgIn (encList encUnary)) (htrS : TrSpec tr)
    (hsgS : SgSpec sg) (I : SmallSubsetInst) (hv : I.Valid) : I.Spec (alg tr sg I) := by
  intro φ hφ
  set t := SmallSubsetInst.equivTuple I with ht
  have hvt : ValidT t := by
    rw [ValidT, ht, Equiv.symm_apply_apply]; exact hv
  have hcount : countOf t = 2 ^ I.A.length := min_eq_right hv.budget
  have hlt : countOf t - 1 < countOf t := by
    rw [hcount]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have hinv := ((table_spec htr hsg htrS hsgS).2 t _ hlt).2 hvt
  rw [← memoTableWith_getD _ none hlt] at hinv
  have hpar := parOK_of_validT hvt
  have hfull := entryOK_full hpar (e := (table tr sg t).getD (countOf t - 1) none) (by
    have hlen : (parOf t).2.1.length = I.A.length := by simp [ht, parOf_eq]
    rw [hlen, ← hcount]
    exact hinv)
  rw [ht, parOf_eq] at hfull
  exact transOutSpec_restrict hv hφ hfull

end GroupIso.GroupIsoSec.SmallSubsetAlg
