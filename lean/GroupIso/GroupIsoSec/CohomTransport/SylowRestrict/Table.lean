import GroupIso.GroupIsoSec.Layer.Quotient
import GroupIso.GroupIsoSec.CohomTransport.SylowDefs

/-!
# The table of a listed subgroup

`group:restriction-sylow-subgroup` (in the proof of `group:h1-transport` and `group:h2-transport`): the instance
over `Q` is restricted to a Sylow subgroup `S`, listed by its elements. Its table is the table of
`Q` on the elements of `S`, relabelled on `0, …, |S| - 1`.

## Main definitions

* `subL n S`: the listed elements of `S` below `n`, in increasing order.
* `posIn L x`: the position of `x` in the increasing list `L`.
* `subTable T L`: the table of the subgroup listed by `L`, `(i, j) ↦ posIn L (L[i] L[j])`.
* `resPerm L b`: an automorphism listed by its images `b`, restricted to `L` and relabelled.

## Main results

For a group structure on `TableGroup T` whose product is the table product, and a subgroup `P`
whose elements are those listed in `S`:

* `subTable_isGroupTable`: the table of `P` is a group table;
* `incl`: its group embeds in `TableGroup T` by `i ↦ L[i]` (`incl_val`, `incl_injective`), with
  image `P` (`incl_mem`, `exists_incl`);
* `length_subTable`: its order is `|P|`;
* `resAut`, `resHom`: an automorphism of `T` (a homomorphism into the automorphisms) that maps `P`
  onto itself restricts to the table of `P` (`incl_resAut`), and `resPerm` lists the restriction
  (`represents_resPerm`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg5

open GroupIso.CayleyTable

/-! ### Definitions -/

/-- The listed elements of `S` below `n`, in increasing order. -/
def subL (n : ℕ) (S : List ℕ) : List ℕ := (List.range n).filter fun z => S.any (· == z)

/-- The position of `x` in an increasing list `L`: the number of entries below `x`. -/
def posIn (L : List ℕ) (x : ℕ) : ℕ := (L.filter fun r => r < x).length

/-- The table of the subgroup listed by `L`, on the labels `0, …, |L| - 1`. -/
def subTable (T : CayleyTable) (L : List ℕ) : CayleyTable :=
  L.map fun a => L.map fun b => posIn L (T.mulD a b)

/-- An automorphism listed by its images `b`, restricted to the subgroup listed by `L`. -/
def resPerm (L : List ℕ) (b : List ℕ) : List ℕ := L.map fun a => posIn L (b.getD a 0)

/-! ### Lists -/

section Lists

theorem mem_subL {n : ℕ} {S : List ℕ} {z : ℕ} : z ∈ subL n S ↔ z < n ∧ z ∈ S := by
  simp [subL, List.mem_filter, List.any_eq_true]

theorem subL_sorted (n : ℕ) (S : List ℕ) : (subL n S).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem subL_nodup (n : ℕ) (S : List ℕ) : (subL n S).Nodup :=
  (subL_sorted n S).imp fun h => Nat.ne_of_lt h

theorem subL_lt {n : ℕ} {S : List ℕ} (i : ℕ) (hi : i < (subL n S).length) : (subL n S)[i] < n :=
  (mem_subL.1 (List.getElem_mem hi)).1

theorem length_subL_le (n : ℕ) (S : List ℕ) : (subL n S).length ≤ n :=
  (List.length_filter_le _ _).trans (List.length_range).le

variable {L : List ℕ} (hL : L.Pairwise (· < ·))
include hL

theorem posIn_lt {x : ℕ} (hx : x ∈ L) : posIn L x < L.length :=
  (Layer.getElem_length_filter_lt hL hx).1

theorem getElem_posIn {x : ℕ} (hx : x ∈ L) : L[posIn L x]'(posIn_lt hL hx) = x :=
  (Layer.getElem_length_filter_lt hL hx).2

theorem posIn_getElem (i : ℕ) (hi : i < L.length) : posIn L L[i] = i := by
  have h := getElem_posIn hL (List.getElem_mem hi)
  have hnd : L.Nodup := hL.imp fun h => Nat.ne_of_lt h
  exact (hnd.getElem_inj_iff).1 h

end Lists

theorem length_subTable (T : CayleyTable) (L : List ℕ) : (subTable T L).length = L.length := by
  simp [subTable]

theorem subTable_mulD (T : CayleyTable) (L : List ℕ) {i k : ℕ} (hi : i < L.length)
    (hk : k < L.length) : (subTable T L).mulD i k = posIn L (T.mulD L[i] L[k]) := by
  have h1 : (subTable T L).getD i [] = L.map fun b => posIn L (T.mulD L[i] b) := by
    rw [subTable, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  show ((subTable T L).getD i []).getD k 0 = _
  rw [h1, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map]

theorem length_resPerm (L b : List ℕ) : (resPerm L b).length = L.length := by
  simp [resPerm]

/-! ### The subgroup table -/

section Sub

variable {T : CayleyTable} [Group (TableGroup T)]
  (hmul : ∀ a b : TableGroup T, (a * b).1 = T.mulD a.1 b.1) {S : List ℕ}
  {P : Subgroup (TableGroup T)} (hPS : ∀ q : TableGroup T, q ∈ P ↔ q.1 ∈ S)

include hPS in
theorem val_mem_subL_iff (q : TableGroup T) : q.1 ∈ subL T.length S ↔ q ∈ P := by
  rw [mem_subL, hPS]
  exact and_iff_right q.2

include hmul hPS in
theorem mulD_mem_subL {a b : ℕ} (ha : a ∈ subL T.length S) (hb : b ∈ subL T.length S) :
    T.mulD a b ∈ subL T.length S := by
  have ha' := (mem_subL.1 ha).1
  have hb' := (mem_subL.1 hb).1
  have hq := (val_mem_subL_iff hPS ⟨a, ha'⟩).1 ha
  have hr := (val_mem_subL_iff hPS ⟨b, hb'⟩).1 hb
  have := (val_mem_subL_iff hPS _).2 (P.mul_mem hq hr)
  convert this using 1
  exact (hmul ⟨a, ha'⟩ ⟨b, hb'⟩).symm

include hmul hPS in
theorem subTable_rowsOK : RowsOK (subTable T (subL T.length S)) := by
  intro r hr
  rw [subTable, List.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  refine ⟨by simp [length_subTable], fun x hx => ?_⟩
  rw [List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  rw [length_subTable]
  exact posIn_lt (subL_sorted _ _) (mulD_mem_subL hmul hPS ha hb)

/-- The element of `P` with label `i`. -/
def eltL (i : Fin (subTable T (subL T.length S)).length) : P :=
  ⟨⟨(subL T.length S)[i.1]'(lt_of_lt_of_eq i.2 (length_subTable _ _)),
    subL_lt _ _⟩, (val_mem_subL_iff hPS _).1 (List.getElem_mem _)⟩

theorem eltL_val (i : Fin (subTable T (subL T.length S)).length) :
    (eltL hPS i).1.1 = (subL T.length S)[i.1]'(lt_of_lt_of_eq i.2 (length_subTable _ _)) := rfl

theorem eltL_bijective : Function.Bijective (eltL hPS) := by
  refine ⟨fun i k h => ?_, fun q => ?_⟩
  · have h' := congrArg (fun x : P => x.1.1) h
    simp only [eltL_val] at h'
    exact Fin.ext (((subL_nodup _ _).getElem_inj_iff).1 h')
  · have hq : q.1.1 ∈ subL T.length S := (val_mem_subL_iff hPS _).2 q.2
    refine ⟨⟨posIn (subL T.length S) q.1.1, by
      rw [length_subTable]; exact posIn_lt (subL_sorted _ _) hq⟩, ?_⟩
    refine Subtype.ext (Fin.ext ?_)
    rw [eltL_val]
    exact getElem_posIn (subL_sorted _ _) hq

/-- The labels of the table of `P`, as elements of `P`. -/
noncomputable def eqvL : Fin (subTable T (subL T.length S)).length ≃ P :=
  Equiv.ofBijective _ (eltL_bijective hPS)

theorem eqvL_apply (i : Fin (subTable T (subL T.length S)).length) :
    eqvL hPS i = eltL hPS i := rfl

include hmul in
theorem eqvL_mul (i k : Fin (subTable T (subL T.length S)).length) :
    eqvL hPS ⟨(subTable T (subL T.length S)).mulD i k,
      mulD_lt (subTable_rowsOK hmul hPS) i.2 k.2⟩ = eqvL hPS i * eqvL hPS k := by
  have hi : i.1 < (subL T.length S).length := lt_of_lt_of_eq i.2 (length_subTable _ _)
  have hk : k.1 < (subL T.length S).length := lt_of_lt_of_eq k.2 (length_subTable _ _)
  refine Subtype.ext (Fin.ext ?_)
  simp only [eqvL_apply, eltL_val, Subgroup.coe_mul]
  rw [hmul, eltL_val, eltL_val]
  simp only [subTable_mulD T _ hi hk]
  exact getElem_posIn (subL_sorted _ _)
    (mulD_mem_subL hmul hPS (List.getElem_mem hi) (List.getElem_mem hk))

include hmul hPS in
/-- **The table of `P` is a group table.** -/
theorem subTable_isGroupTable : IsGroupTable (subTable T (subL T.length S)) :=
  Layer.isGroupTable_of_equiv (subTable_rowsOK hmul hPS) (eqvL hPS) (eqvL_mul hmul hPS)

include hPS in
theorem length_subTable_eq : (subTable T (subL T.length S)).length = Nat.card P := by
  rw [← Nat.card_congr (eqvL hPS), Nat.card_eq_fintype_card, Fintype.card_fin]

variable (hT' : IsGroupTable (subTable T (subL T.length S)))

/-- The group of the table of `P` is `P`. -/
noncomputable def eqvT : (letI := hT'.group; TableGroup (subTable T (subL T.length S)) ≃* P) :=
  Layer.tableEquivOfEquiv hT' (eqvL hPS) (eqvL_mul hmul hPS)

/-- **The inclusion** of the group of the table of `P` into `TableGroup T`. -/
noncomputable def incl :
    (letI := hT'.group; TableGroup (subTable T (subL T.length S)) →* TableGroup T) :=
  letI := hT'.group
  P.subtype.comp (eqvT hmul hPS hT').toMonoidHom

theorem incl_eq (x : TableGroup (subTable T (subL T.length S))) :
    (letI := hT'.group; incl hmul hPS hT' x) = (eqvT hmul hPS hT' x : TableGroup T) := rfl

theorem incl_val (x : TableGroup (subTable T (subL T.length S))) :
    (letI := hT'.group; incl hmul hPS hT' x).1 =
      (subL T.length S)[x.1]'(lt_of_lt_of_eq x.2 (length_subTable _ _)) := rfl

theorem incl_mem (x : TableGroup (subTable T (subL T.length S))) :
    (letI := hT'.group; incl hmul hPS hT' x) ∈ P :=
  (eqvT hmul hPS hT' x).2

theorem incl_injective : (letI := hT'.group; Function.Injective (incl hmul hPS hT')) := by
  let _ := hT'.group
  intro x y h
  exact (eqvT hmul hPS hT').injective (Subtype.ext h)

theorem incl_symm (q : P) :
    (letI := hT'.group; incl hmul hPS hT' ((eqvT hmul hPS hT').symm q) = q) := by
  let _ := hT'.group
  rw [incl_eq, MulEquiv.apply_symm_apply]

theorem exists_incl {q : TableGroup T} (hq : q ∈ P) :
    ∃ x, (letI := hT'.group; incl hmul hPS hT' x) = q :=
  letI := hT'.group
  ⟨(eqvT hmul hPS hT').symm ⟨q, hq⟩, incl_symm hmul hPS hT' ⟨q, hq⟩⟩

/-! ### Restricted automorphisms -/

/-- An automorphism mapping `P` onto itself, restricted to the table of `P`. -/
noncomputable def resAut (a : MulAut (TableGroup T)) (ha : ∀ q, q ∈ P ↔ a q ∈ P) :
    (letI := hT'.group; MulAut (TableGroup (subTable T (subL T.length S)))) :=
  letI := hT'.group
  (eqvT hmul hPS hT').trans (((a.subgroupMap P).trans (MulEquiv.subgroupCongr (by
    ext q
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (ha x).1 hx
    · intro hq
      refine ⟨a.symm q, (ha _).2 (by rwa [MulEquiv.apply_symm_apply]), ?_⟩
      exact MulEquiv.apply_symm_apply a q))).trans (eqvT hmul hPS hT').symm)

theorem incl_resAut (a : MulAut (TableGroup T)) (ha : ∀ q, q ∈ P ↔ a q ∈ P)
    (x : TableGroup (subTable T (subL T.length S))) :
    (letI := hT'.group; incl hmul hPS hT' (resAut hmul hPS hT' a ha x)) =
      a (letI := hT'.group; incl hmul hPS hT' x) := by
  let _ := hT'.group
  rw [resAut, incl_eq]
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

theorem incl_resAut_inv (a : MulAut (TableGroup T)) (ha : ∀ q, q ∈ P ↔ a q ∈ P)
    (x : TableGroup (subTable T (subL T.length S))) :
    (letI := hT'.group; incl hmul hPS hT' ((resAut hmul hPS hT' a ha)⁻¹ x)) =
      a⁻¹ (letI := hT'.group; incl hmul hPS hT' x) := by
  let _ := hT'.group
  have h := incl_resAut hmul hPS hT' a ha ((resAut hmul hPS hT' a ha)⁻¹ x)
  have e : resAut hmul hPS hT' a ha ((resAut hmul hPS hT' a ha)⁻¹ x) = x :=
    MulEquiv.apply_symm_apply _ x
  rw [e] at h
  rw [h]
  exact (MulEquiv.symm_apply_apply a _).symm

/-- A homomorphism into the automorphisms whose values map `P` onto itself, restricted to the
table of `P`. -/
noncomputable def resHom {Γ : Type*} [Group Γ] (β : Γ →* MulAut (TableGroup T))
    (hβ : ∀ g q, q ∈ P ↔ β g q ∈ P) :
    (letI := hT'.group; Γ →* MulAut (TableGroup (subTable T (subL T.length S)))) :=
  letI := hT'.group
  { toFun := fun g => resAut hmul hPS hT' (β g) (hβ g)
    map_one' := by
      ext x
      refine incl_injective hmul hPS hT' ?_
      rw [incl_resAut, map_one]
      rfl
    map_mul' := fun g h => by
      ext x
      refine incl_injective hmul hPS hT' ?_
      rw [incl_resAut, map_mul]
      show (β g) ((β h) (incl hmul hPS hT' x)) = incl hmul hPS hT'
        (resAut hmul hPS hT' (β g) (hβ g) (resAut hmul hPS hT' (β h) (hβ h) x))
      rw [incl_resAut, incl_resAut] }

theorem resHom_apply {Γ : Type*} [Group Γ] (β : Γ →* MulAut (TableGroup T))
    (hβ : ∀ g q, q ∈ P ↔ β g q ∈ P) (g : Γ) :
    (letI := hT'.group; resHom hmul hPS hT' β hβ g) = resAut hmul hPS hT' (β g) (hβ g) := rfl

/-- **The listed restriction**: `resPerm` lists the restricted automorphism. -/
theorem represents_resPerm (a : MulAut (TableGroup T)) (ha : ∀ q, q ∈ P ↔ a q ∈ P)
    {b : List ℕ} (hb : Represents (n := T.length) (m := T.length) b a) :
    Represents (n := (subTable T (subL T.length S)).length)
      (m := (subTable T (subL T.length S)).length) (resPerm (subL T.length S) b)
      (letI := hT'.group; resAut hmul hPS hT' a ha) := by
  let _ := hT'.group
  refine ⟨by rw [length_resPerm, length_subTable], fun i => ?_⟩
  have hi : i.1 < (subL T.length S).length := lt_of_lt_of_eq i.2 (length_subTable _ _)
  rw [resPerm, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  have h1 : b.getD (subL T.length S)[i.1] 0 = (a (incl hmul hPS hT' i)).1 :=
    hb.2 (incl hmul hPS hT' i)
  rw [h1]
  have h2 := congrArg Fin.val (incl_resAut hmul hPS hT' a ha i)
  rw [← h2]
  exact posIn_getElem (subL_sorted _ _) _ _

end Sub

end GroupIso.GroupIsoSec.CohomAlg5
