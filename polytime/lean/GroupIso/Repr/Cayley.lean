import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.End
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Basic

/-!
# Cayley tables

The input model of `thm:headline` and `group:main`: a finite group of
order `n` is given by its multiplication table on the elements `0, …, n - 1`.

A `CayleyTable` is a list of `n` rows; row `a` lists the products `a * b` for `b < n`.
`IsGroupTable T` says that the table is square with entries below `n` and defines a group.
On such a table, `TableGroup T` carries the group structure `IsGroupTable.group`.

`isGroupTableB` is the Boolean validity check used by the algorithm; it agrees with
`IsGroupTable` (`isGroupTableB_iff`).
-/

namespace GroupIso

/-- A multiplication table: row `a` lists the products `a * b`. -/
abbrev CayleyTable := List (List ℕ)

namespace CayleyTable

/-- Table lookup, with default `0` outside the table. -/
def mulD (T : CayleyTable) (a b : ℕ) : ℕ := (T.getD a []).getD b 0

/-- The table is square and its entries are elements. -/
def RowsOK (T : CayleyTable) : Prop :=
  ∀ r ∈ T, r.length = T.length ∧ ∀ x ∈ r, x < T.length

/-- A valid group multiplication table on `{0, …, n-1}`, `n = T.length`. -/
structure IsGroupTable (T : CayleyTable) : Prop where
  rows : RowsOK T
  assoc : ∀ a < T.length, ∀ b < T.length, ∀ c < T.length,
    T.mulD (T.mulD a b) c = T.mulD a (T.mulD b c)
  identity_inverse : ∃ e < T.length,
    (∀ a < T.length, T.mulD e a = a ∧ T.mulD a e = a) ∧
      ∀ a < T.length, ∃ b < T.length, T.mulD b a = e

theorem mulD_lt {T : CayleyTable} (h : RowsOK T) {a b : ℕ} (ha : a < T.length)
    (hb : b < T.length) : T.mulD a b < T.length := by
  have hrow := h (T[a]) (List.getElem_mem ha)
  unfold mulD
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ (hrow.1 ▸ hb)]
  exact hrow.2 _ (List.getElem_mem _)

/-- The elements of the group given by `T`. A type synonym, so that `Fin`'s own arithmetic
instances do not interfere. -/
def TableGroup (T : CayleyTable) : Type := Fin T.length

instance (T : CayleyTable) : Fintype (TableGroup T) := inferInstanceAs (Fintype (Fin T.length))
instance (T : CayleyTable) : DecidableEq (TableGroup T) :=
  inferInstanceAs (DecidableEq (Fin T.length))

namespace IsGroupTable

variable {T : CayleyTable} (h : IsGroupTable T)

/-- The table multiplication. -/
def mul (a b : TableGroup T) : TableGroup T :=
  ⟨T.mulD a.1 b.1, mulD_lt h.rows a.2 b.2⟩

/-- The identity element (chosen). -/
noncomputable def one : TableGroup T :=
  ⟨h.identity_inverse.choose, h.identity_inverse.choose_spec.1⟩

/-- Left inverses (chosen). -/
noncomputable def inv (a : TableGroup T) : TableGroup T :=
  ⟨(h.identity_inverse.choose_spec.2.2 a.1 a.2).choose,
    (h.identity_inverse.choose_spec.2.2 a.1 a.2).choose_spec.1⟩

/-- The group defined by a valid table. -/
@[instance_reducible]
noncomputable def group : Group (TableGroup T) :=
  letI : Mul (TableGroup T) := ⟨h.mul⟩
  letI : One (TableGroup T) := ⟨h.one⟩
  letI : Inv (TableGroup T) := ⟨h.inv⟩
  Group.ofLeftAxioms
    (fun a b c => Fin.ext (h.assoc a.1 a.2 b.1 b.2 c.1 c.2))
    (fun a => Fin.ext (h.identity_inverse.choose_spec.2.1 a.1 a.2).1)
    (fun a => Fin.ext (h.identity_inverse.choose_spec.2.2 a.1 a.2).choose_spec.2)

theorem group_mul_val (a b : TableGroup T) :
    (letI := h.group; (a * b : TableGroup T)).1 = T.mulD a.1 b.1 := rfl

end IsGroupTable

/-- Group isomorphisms between the groups of two valid tables. -/
abbrev TableIso {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S) : Type :=
  letI := hT.group; letI := hS.group; TableGroup T ≃* TableGroup S

/-- Automorphisms of the group of a valid table. -/
abbrev TableAut {T : CayleyTable} (hT : IsGroupTable T) : Type :=
  letI := hT.group; MulAut (TableGroup T)

/-- A list of naturals represents a map `Fin n → Fin m` by listing its values. -/
def Represents {n m : ℕ} (l : List ℕ) (f : Fin n → Fin m) : Prop :=
  l.length = n ∧ ∀ i : Fin n, l.getD i 0 = (f i).1

/-- Boolean check that the table is square with entries below its size. -/
def rowsOKB (T : CayleyTable) : Bool :=
  T.all fun r => r.length == T.length && r.all fun x => decide (x < T.length)

/-- Boolean associativity check. -/
def assocB (T : CayleyTable) : Bool :=
  (List.range T.length).all fun a => (List.range T.length).all fun b =>
    (List.range T.length).all fun c => T.mulD (T.mulD a b) c == T.mulD a (T.mulD b c)

/-- Boolean check for an identity with left inverses. -/
def identityInverseB (T : CayleyTable) : Bool :=
  (List.range T.length).any fun e =>
    ((List.range T.length).all fun a => T.mulD e a == a && T.mulD a e == a) &&
      (List.range T.length).all fun a => (List.range T.length).any fun b => T.mulD b a == e

/-- The Boolean validity check. -/
def isGroupTableB (T : CayleyTable) : Bool :=
  rowsOKB T && assocB T && identityInverseB T

theorem rowsOKB_iff (T : CayleyTable) : rowsOKB T = true ↔ RowsOK T := by
  simp [rowsOKB, RowsOK]

theorem assocB_iff (T : CayleyTable) : assocB T = true ↔
    ∀ a < T.length, ∀ b < T.length, ∀ c < T.length,
      T.mulD (T.mulD a b) c = T.mulD a (T.mulD b c) := by
  simp [assocB]

theorem identityInverseB_iff (T : CayleyTable) : identityInverseB T = true ↔
    ∃ e < T.length, (∀ a < T.length, T.mulD e a = a ∧ T.mulD a e = a) ∧
      ∀ a < T.length, ∃ b < T.length, T.mulD b a = e := by
  simp [identityInverseB]

theorem isGroupTableB_iff (T : CayleyTable) : isGroupTableB T = true ↔ IsGroupTable T := by
  simp only [isGroupTableB, Bool.and_eq_true, rowsOKB_iff, assocB_iff, identityInverseB_iff]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩

end CayleyTable

end GroupIso
