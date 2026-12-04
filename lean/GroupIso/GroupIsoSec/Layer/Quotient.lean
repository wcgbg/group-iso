import GroupIso.GroupIsoSec.Layer.Table
import GroupIso.Repr.CayleyPolyTime

/-!
# Quotient tables

The table of `G / N` for a normal subgroup `N` of a table group `G`, relabelled on
`0, …, |G/N| - 1` (`group:main`: "Recursively compute the quotient isomorphism coset").

The cosets are labelled by their least elements, the *representatives*, in increasing order.

## Main definitions

* `cosetRep T E x`: the least element of the coset `x E`.
* `reps T E`: the representatives, in increasing order.
* `qIdx T E x`: the label of the coset of `x`: the number of representatives below its own.
* `quotTable T E`: the quotient table, `(i, j) ↦ qIdx (rᵢ rⱼ)`.

## Main results

* `isGroupTable_of_equiv`, `tableEquivOfEquiv`: a square table whose product corresponds to the
  product of a group under a bijection is a group table isomorphic to that group.
* `quotTable_isGroupTable`, `quotEquiv`: for `E` the list of a normal subgroup `N`, the quotient
  table is a group table, and its group is `G ⧸ N`, through `qIdx` (`quotEquiv_qIdx`).
* `length_quotTable`: `|quotTable| = |G / N|`.
* `encTable_length_eq`: the encoded length of a group table depends only on its order, and
  increases with it (`encTable_length_mono`): its rows are permutations of `0, …, n - 1`.
-/

namespace GroupIso.Layer

open CayleyTable Turing.MultiTapeTM

/-! ### The construction -/

section Defs

variable (T : CayleyTable) (E : List ℕ)

/-- The least element of the coset `x E`. -/
def cosetRep (x : ℕ) : ℕ :=
  ((List.range T.length).filter fun y => E.any fun u => T.mulD x u == y).headD 0

/-- The coset representatives, in increasing order. -/
def reps : List ℕ := (List.range T.length).filter fun x => cosetRep T E x == x

/-- The label of the coset of `x`: the number of representatives below its representative. -/
def qIdx (x : ℕ) : ℕ := ((reps T E).filter fun r => r < cosetRep T E x).length

/-- The quotient table, on the labels `0, …, |reps| - 1`. -/
def quotTable : CayleyTable :=
  (reps T E).map fun r => (reps T E).map fun s => qIdx T E (T.mulD r s)

end Defs

/-! ### Sorted lists -/

/-- In a strictly increasing list, the number of entries below `c ∈ l` is the position of `c`. -/
theorem getElem_length_filter_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) {c : ℕ} (hc : c ∈ l) :
    ∃ h : (l.filter fun r => r < c).length < l.length, l[(l.filter fun r => r < c).length] = c := by
  induction l with
  | nil => simp at hc
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 hc with rfl | hct
    · have : (t.filter fun r => r < c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        have := hl.1 r hr
        simp only [decide_eq_true_eq]; omega
      simp [this]
    · have hac := hl.1 c hct
      obtain ⟨h1, h2⟩ := ih hl.2 hct
      have : ((a :: t).filter fun r => r < c) = a :: t.filter fun r => r < c := by
        simp [hac]
      simp only [this, List.length_cons, List.getElem_cons_succ]
      exact ⟨by omega, h2⟩

/-! ### Tables from bijections -/

section OfEquiv

variable {Q : CayleyTable} {K : Type*} [Group K]

/-- A square table whose product corresponds to that of a group is a group table. -/
theorem isGroupTable_of_equiv (hrows : RowsOK Q) (e : Fin Q.length ≃ K)
    (hmul : ∀ i j : Fin Q.length, e ⟨Q.mulD i j, mulD_lt hrows i.2 j.2⟩ = e i * e j) :
    IsGroupTable Q := by
  have hm : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
      Q.mulD a b = (e.symm (e ⟨a, ha⟩ * e ⟨b, hb⟩)).1 := fun a b ha hb => by
    rw [← hmul ⟨a, ha⟩ ⟨b, hb⟩, Equiv.symm_apply_apply]
  refine ⟨hrows, fun a ha b hb c hc => ?_, ?_⟩
  · rw [hm a b ha hb, hm b c hb hc, hm _ c (Fin.isLt _) hc, hm a _ ha (Fin.isLt _)]
    simp only [Fin.eta, Equiv.apply_symm_apply, mul_assoc]
  · refine ⟨(e.symm 1).1, (e.symm 1).2, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hm _ a (Fin.isLt _) ha, hm a _ ha (Fin.isLt _)]
      simp
    · refine ⟨(e.symm (e ⟨a, ha⟩)⁻¹).1, (e.symm _).2, ?_⟩
      rw [hm _ a (Fin.isLt _) ha]
      simp

/-- The group of such a table is isomorphic to the group. -/
noncomputable def tableEquivOfEquiv (hQ : IsGroupTable Q) (e : Fin Q.length ≃ K)
    (hmul : ∀ i j : Fin Q.length, e ⟨Q.mulD i j, mulD_lt hQ.rows i.2 j.2⟩ = e i * e j) :
    letI := hQ.group; TableGroup Q ≃* K :=
  letI := hQ.group
  { e with map_mul' := fun a b => hmul a b }

end OfEquiv

/-! ### Correctness of the quotient -/

section Correct

theorem mem_reps {T : CayleyTable} {E : List ℕ} {z : ℕ} :
    z ∈ reps T E ↔ z < T.length ∧ cosetRep T E z = z := by
  simp only [reps, List.mem_filter, List.mem_range, beq_iff_eq]

theorem reps_sorted (T : CayleyTable) (E : List ℕ) : (reps T E).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

theorem reps_lt {T : CayleyTable} {E : List ℕ} (i : Fin (reps T E).length) :
    (reps T E)[i] < T.length :=
  (mem_reps.1 (List.getElem_mem i.2)).1

/-- The `i`-th representative, as an element. -/
def repOf (T : CayleyTable) (E : List ℕ) (i : Fin (reps T E).length) : TableGroup T :=
  elt T (reps T E)[i] (reps_lt i)

theorem length_quotTable (T : CayleyTable) (E : List ℕ) :
    (quotTable T E).length = (reps T E).length := by
  simp [quotTable]

theorem cosetRep_repOf {T : CayleyTable} {E : List ℕ} (i : Fin (reps T E).length) :
    cosetRep T E (repOf T E i).1 = (repOf T E i).1 :=
  (mem_reps.1 (List.getElem_mem i.2)).2

theorem quotTable_mulD' {T : CayleyTable} {E : List ℕ} (i j : Fin (reps T E).length) :
    (quotTable T E).mulD i j = qIdx T E (T.mulD (reps T E)[i] (reps T E)[j]) := by
  simp [mulD, quotTable]

variable {T : CayleyTable} [Group (TableGroup T)]
  (hmul : ∀ a b : TableGroup T, (a * b).1 = T.mulD a.1 b.1)
  (N : Subgroup (TableGroup T)) [N.Normal]
  {E : List ℕ} (hE : ∀ u, u ∈ E ↔ ∃ h : u < T.length, elt T u h ∈ N)
include hmul hE

theorem mem_coset_filter (x : TableGroup T) (z : ℕ) :
    z ∈ (List.range T.length).filter (fun y => E.any fun u => T.mulD x.1 u == y) ↔
      ∃ h : z < T.length,
        (QuotientGroup.mk (elt T z h) : TableGroup T ⧸ N) = QuotientGroup.mk x := by
  rw [List.mem_filter, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨hz, u, hu, hxu⟩
    rw [beq_iff_eq] at hxu
    obtain ⟨hu', huN⟩ := (hE u).1 hu
    refine ⟨hz, ?_⟩
    have : elt T z hz = x * elt T u hu' := ext_val (by rw [hmul]; exact hxu.symm)
    rw [this, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 huN, mul_one]
  · rintro ⟨hz, heq⟩
    refine ⟨hz, (x⁻¹ * elt T z hz).1, (hE _).2 ⟨(x⁻¹ * elt T z hz).2, ?_⟩, ?_⟩
    · have : x⁻¹ * elt T z hz ∈ N := by rw [← QuotientGroup.eq]; exact heq.symm
      exact this
    · rw [beq_iff_eq, ← hmul]; simp

theorem cosetRep_spec (x : TableGroup T) :
    ∃ h : cosetRep T E x.1 < T.length,
      (QuotientGroup.mk (elt T (cosetRep T E x.1) h) : TableGroup T ⧸ N) = QuotientGroup.mk x ∧
      ∀ y : TableGroup T, (QuotientGroup.mk y : TableGroup T ⧸ N) = QuotientGroup.mk x →
        cosetRep T E x.1 ≤ y.1 := by
  have hex : ∃ z ∈ List.range T.length, (E.any fun u => T.mulD x.1 u == z) = true := by
    refine ⟨x.1, List.mem_range.2 x.2, ?_⟩
    have := (mem_coset_filter hmul N hE x x.1).2 ⟨x.2, rfl⟩
    exact (List.mem_filter.1 this).2
  have hm := headD_filter_mem 0 hex
  obtain ⟨hlt, hmk⟩ := (mem_coset_filter hmul N hE x _).1 hm
  refine ⟨hlt, hmk, fun y hy => ?_⟩
  have hymem := (mem_coset_filter hmul N hE x y.1).2 ⟨y.2, hy⟩
  have hsorted : ((List.range T.length).filter fun z =>
      E.any fun u => T.mulD x.1 u == z).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  unfold cosetRep
  cases hl : (List.range T.length).filter fun z => E.any fun u => T.mulD x.1 u == z with
  | nil => rw [hl] at hymem; exact absurd hymem List.not_mem_nil
  | cons a t =>
    rw [hl] at hsorted hymem
    simp only [List.headD_cons]
    rw [List.pairwise_cons] at hsorted
    rcases List.mem_cons.1 hymem with h | h
    · omega
    · exact (hsorted.1 _ h).le

theorem cosetRep_lt (x : TableGroup T) : cosetRep T E x.1 < T.length :=
  (cosetRep_spec hmul N hE x).1

/-- The representative of `x`, as an element. -/
noncomputable def repElt (x : TableGroup T) : TableGroup T :=
  elt T (cosetRep T E x.1) (cosetRep_lt hmul N hE x)

theorem mk_repElt (x : TableGroup T) :
    (QuotientGroup.mk (repElt hmul N hE x) : TableGroup T ⧸ N) = QuotientGroup.mk x :=
  (cosetRep_spec hmul N hE x).2.1

theorem cosetRep_congr {x y : TableGroup T}
    (h : (QuotientGroup.mk x : TableGroup T ⧸ N) = QuotientGroup.mk y) :
    cosetRep T E x.1 = cosetRep T E y.1 := by
  have hx := cosetRep_spec hmul N hE x
  have hy := cosetRep_spec hmul N hE y
  exact le_antisymm (hx.2.2 _ (hy.2.1.trans h.symm)) (hy.2.2 _ (hx.2.1.trans h))

theorem cosetRep_mem_reps (x : TableGroup T) : cosetRep T E x.1 ∈ reps T E := by
  refine mem_reps.2 ⟨cosetRep_lt hmul N hE x, ?_⟩
  exact cosetRep_congr hmul N hE (x := repElt hmul N hE x) (mk_repElt hmul N hE x)

theorem qIdx_spec (x : TableGroup T) :
    ∃ h : qIdx T E x.1 < (reps T E).length, (reps T E)[qIdx T E x.1] = cosetRep T E x.1 :=
  getElem_length_filter_lt (reps_sorted T E) (cosetRep_mem_reps hmul N hE x)

theorem qIdx_lt (x : TableGroup T) : qIdx T E x.1 < (reps T E).length :=
  (qIdx_spec hmul N hE x).1

theorem qIdx_repOf (i : Fin (reps T E).length) : qIdx T E (repOf T E i).1 = i := by
  obtain ⟨h, hget⟩ := qIdx_spec hmul N hE (repOf T E i)
  rw [cosetRep_repOf] at hget
  exact ((reps_sorted T E).nodup.getElem_inj_iff).1 hget

theorem qIdx_congr {x y : TableGroup T}
    (h : (QuotientGroup.mk x : TableGroup T ⧸ N) = QuotientGroup.mk y) :
    qIdx T E x.1 = qIdx T E y.1 := by
  rw [qIdx, qIdx, cosetRep_congr hmul N hE h]

theorem mk_repOf_qIdx (x : TableGroup T) :
    (QuotientGroup.mk (repOf T E ⟨_, qIdx_lt hmul N hE x⟩) : TableGroup T ⧸ N) =
      QuotientGroup.mk x := by
  obtain ⟨h, hget⟩ := qIdx_spec hmul N hE x
  rw [← mk_repElt hmul N hE x]
  congr 1
  exact ext_val hget

/-- The labels of the cosets: `Fin |reps| ≃ G ⧸ N`. -/
noncomputable def qEquiv : Fin (reps T E).length ≃ TableGroup T ⧸ N where
  toFun i := QuotientGroup.mk (repOf T E i)
  invFun := Quotient.lift (fun x => (⟨qIdx T E x.1, qIdx_lt hmul N hE x⟩ : Fin (reps T E).length))
    fun x y hxy => Fin.ext (qIdx_congr hmul N hE (Quotient.sound hxy))
  left_inv i := Fin.ext (qIdx_repOf hmul N hE i)
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x => exact mk_repOf_qIdx hmul N hE x

theorem qEquiv_symm_mk (x : TableGroup T) :
    (qEquiv hmul N hE).symm (QuotientGroup.mk x) = ⟨qIdx T E x.1, qIdx_lt hmul N hE x⟩ := rfl

omit [N.Normal] hE in
theorem quotTable_mulD (i j : Fin (reps T E).length) :
    (quotTable T E).mulD i j = qIdx T E (repOf T E i * repOf T E j).1 := by
  rw [quotTable_mulD', hmul]
  rfl

theorem quotTable_rowsOK : RowsOK (quotTable T E) := by
  intro r hr
  rw [quotTable, List.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  refine ⟨by simp [quotTable], fun z hz => ?_⟩
  rw [List.mem_map] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  rw [length_quotTable]
  have ha' := mem_reps.1 ha
  have hb' := mem_reps.1 hb
  have := qIdx_lt hmul N hE (elt T a ha'.1 * elt T b hb'.1)
  rwa [hmul] at this

/-- The labels as a bijection onto `G ⧸ N`, indexed by the quotient table. -/
noncomputable def qEquiv' : Fin (quotTable T E).length ≃ TableGroup T ⧸ N :=
  (finCongr (length_quotTable T E)).trans (qEquiv hmul N hE)

theorem qEquiv'_mul (i j : Fin (quotTable T E).length) :
    qEquiv' hmul N hE ⟨(quotTable T E).mulD i j, mulD_lt (quotTable_rowsOK hmul N hE) i.2 j.2⟩ =
      qEquiv' hmul N hE i * qEquiv' hmul N hE j := by
  set i' : Fin (reps T E).length := finCongr (length_quotTable T E) i
  set j' : Fin (reps T E).length := finCongr (length_quotTable T E) j
  have hmulD : (quotTable T E).mulD i j = qIdx T E (repOf T E i' * repOf T E j').1 :=
    quotTable_mulD hmul i' j'
  have : finCongr (length_quotTable T E)
      ⟨(quotTable T E).mulD i j, mulD_lt (quotTable_rowsOK hmul N hE) i.2 j.2⟩ =
      (qEquiv hmul N hE).symm (QuotientGroup.mk (repOf T E i' * repOf T E j')) := by
    rw [qEquiv_symm_mk]; exact Fin.ext hmulD
  simp only [qEquiv', Equiv.trans_apply]
  rw [this, Equiv.apply_symm_apply, QuotientGroup.mk_mul]
  rfl

/-- **The quotient table is a group table.** -/
theorem quotTable_isGroupTable : IsGroupTable (quotTable T E) :=
  isGroupTable_of_equiv (quotTable_rowsOK hmul N hE) (qEquiv' hmul N hE) (qEquiv'_mul hmul N hE)

/-- **The group of the quotient table is `G ⧸ N`.** -/
noncomputable def quotEquiv (hQ : IsGroupTable (quotTable T E)) :
    letI := hQ.group; TableGroup (quotTable T E) ≃* TableGroup T ⧸ N :=
  tableEquivOfEquiv hQ (qEquiv' hmul N hE) (qEquiv'_mul hmul N hE)

theorem card_quotTable : (quotTable T E).length = Nat.card (TableGroup T ⧸ N) := by
  rw [Nat.card_congr (qEquiv' hmul N hE).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

end Correct

/-! ### Encoded size of group tables -/

section Size

/-- The rows of a group table are permutations of `0, …, n - 1`. -/
theorem row_perm {T : CayleyTable} (hT : IsGroupTable T) {r : List ℕ} (hr : r ∈ T) :
    r.Perm (List.range T.length) := by
  let _ := hT.group
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hr
  have hlen : T[a].length = T.length := (hT.rows _ hr).1
  have hnd : T[a].Nodup := by
    rw [List.nodup_iff_injective_get]
    intro b c hbc
    have e1 : ∀ (d : ℕ) (hd : d < T[a].length),
        T[a].get ⟨d, hd⟩ = (elt T a ha * elt T d (hlen ▸ hd)).1 := fun d hd => by
      rw [IsGroupTable.group_mul_val, elt_val, elt_val, mulD, List.getD_eq_getElem _ _ ha,
        List.getD_eq_getElem _ _ hd]
      rfl
    rw [e1 _ b.2, e1 _ c.2] at hbc
    have := mul_left_cancel (ext_val hbc)
    have h2 := congrArg Fin.val this
    exact Fin.ext h2
  refine List.perm_of_nodup_nodup_toFinset_eq hnd List.nodup_range ?_
  refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_)
  · rw [List.mem_toFinset] at hx ⊢
    exact List.mem_range.2 ((hT.rows _ hr).2 x hx)
  · rw [List.toFinset_card_of_nodup List.nodup_range, List.toFinset_card_of_nodup hnd,
      List.length_range, hlen]

/-- The encoded length of a group table of order `n`. -/
def tableSize (n : ℕ) : ℕ := n * (2 * (encList encUnary (List.range n)).length + 1)

theorem encTable_length_eq {T : CayleyTable} (hT : IsGroupTable T) :
    (encTable T).length = tableSize T.length := by
  rw [length_encList, tableSize]
  have : ∀ r ∈ T, 2 * (encList encUnary r).length + 1 =
      2 * (encList encUnary (List.range T.length)).length + 1 := fun r hr => by
    rw [length_encList, length_encList, ((row_perm hT hr).map _).sum_eq]
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul]

theorem tableSize_mono {m n : ℕ} (h : m ≤ n) : tableSize m ≤ tableSize n := by
  unfold tableSize
  have := length_encList_sublist encUnary (List.range_sublist.2 h)
  exact Nat.mul_le_mul h (by omega)

end Size

end GroupIso.Layer
