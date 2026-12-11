import GroupIso.Deg2.Ctrl.EvalRootInv
import GroupIso.Deg2.Ctrl.EvalLine
import GroupIso.Deg2.Ctrl.ValidAny

/-!
# The root call of `transport:tree-general` on the evaluation problem: its data

`transport:tree-general`. The accessors of the root call `rootE r κ I` (its instance is the root call
of `I.base` in the bases `adE I`, with the bookkeeping `bookE`), and the invertibility of the basis
matrices (`invOK_adE`): the concatenated bases of the summands of a catalogue module form a basis
(`Deg2/Ctrl/EvalRootInv.lean`), and the other modules keep their coordinates.
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.Deg2.R1
  GroupIso.Deg2.W3Convert GroupIso.GroupIsoSec.ModAlg

variable {r kap : ℕ} {I : EvalQTMTInst}

/-! ### Accessors -/

theorem getD_range_map {α : Type*} (g : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem getD_range_map_ge {α : Type*} (g : ℕ → α) (d : α) {n i : ℕ} (hi : n ≤ i) :
    ((List.range n).map g).getD i d = d := by
  rw [List.getD_eq_default _ _ (by simpa using hi)]

theorem nmod_rootE : nmod (rootE r kap I) = I.base.dims.length := rfl

theorem d_rootE : (rootE r kap I).1.d = I.base.d := rfl

theorem kindOf_rootE {i : ℕ} (hi : i < I.base.dims.length) :
    kindOf (rootE r kap I) i = kindE (rootCall r kap I.base) I.s i :=
  getD_range_map _ _ hi

theorem kindOf_rootE_ge {i : ℕ} (hi : I.base.dims.length ≤ i) : kindOf (rootE r kap I) i = 0 :=
  getD_range_map_ge _ _ hi

theorem blocksOf_rootE {i : ℕ} (hi : i < I.base.dims.length) :
    blocksOf (rootE r kap I) i =
      blocksE I.base.field.p I.base.dims I.s I.cat.nR I.cat.summands (rootCall r kap I.base) i :=
  getD_range_map _ _ hi

theorem parentOf_rootE {i : ℕ} (hi : i < I.base.dims.length) : parentOf (rootE r kap I) i = i := by
  unfold parentOf
  show (List.range I.base.dims.length).getD i 0 = i
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]

theorem shape_rootE : (rootE r kap I).1.shape = I.base.shape := rfl

theorem compLen_rootE (c : ℕ) : compLen (rootE r kap I) c = (I.base.shape.getD c []).length := rfl

theorem facOf_rootE (c t : ℕ) : facOf (rootE r kap I) c t = (I.base.shape.getD c []).getD t ⟨0, false, 0⟩ :=
  rfl

theorem posList_rootE {c : ℕ} (hc : c < I.base.shape.length) :
    (rootE r kap I).2.2.2.2.1.getD c [] = List.range (compLen (rootE r kap I) c) := by
  show (I.base.shape.map fun c => List.range c.length).getD c [] = _
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, compLen_rootE,
    List.getD_eq_getElem _ _ hc]

theorem posOf_rootE {c t : ℕ} (hc : c < I.base.shape.length) (ht : t < compLen (rootE r kap I) c) :
    posOf (rootE r kap I) c t = t := by
  unfold posOf
  rw [posList_rootE hc, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_range]

theorem usedB_rootCall_iff {i : ℕ} :
    usedB (rootCall r kap I.base) i = true ↔ ∃ c ∈ I.base.shape, ∃ x ∈ c, x.idx = i :=
  usedB_iff

/-! ### The basis matrices -/

theorem adE_getD {i : ℕ} (hi : i < I.base.dims.length) :
    (adE I).getD i ([], [], []) =
      adCat I.base.field.p I.base.dims I.s I.cat.nR I.cat.summands i :=
  getD_range_map _ _ hi

/-- The catalogue gives, for each catalogue module, an internal direct sum of nonzero summands. -/
theorem cat_internal {κ β C : ℕ} {ρ} (hcat : CatalogueOK I.base.field.p I.base.m I.base.gens
    I.base.dims I.s I.cat ρ κ β C) {t : ℕ} (ht : t < I.cat.nR) :
    DirectSum.IsInternal (Rsum I.base.field.p (I.base.dims.getD (I.s + t) 0)
      (I.cat.summands.getD t [])) ∧
      ∀ α, Rsum I.base.field.p (I.base.dims.getD (I.s + t) 0) (I.cat.summands.getD t []) α ≠ ⊥ :=
  hcat.2.2.1 t ht

/-- **The basis matrices are invertible**, for a valid instance. -/
theorem invOK_adE {κ β C : ℕ} (hI : I.ValidAny r κ β C) (R : RootPar) (hp : R.p = I.base.field.p) :
    InvOK R (rootCall r kap I.base) (adE I) := by
  obtain ⟨⟨hpr, hfield, hv⟩, hcat⟩ := hI
  obtain ⟨ρ0, hρ0⟩ := hv.rep
  have hc := hcat ρ0 hρ0
  have : Fact I.base.field.p.Prime := ⟨hpr⟩
  refine ⟨fun i => ?_⟩
  unfold bMat biMat
  by_cases hi : i < I.base.dims.length
  · rw [adE_getD hi]
    by_cases hcI : I.s ≤ i ∧ i < I.s + I.cat.nR
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hcI.1
      have ht : t < I.cat.nR := by omega
      rw [adCat, ite_eq_left_of_eq_true _ _ (eq_true hcI)]
      simp only [Nat.add_sub_cancel_left]
      rw [hp]
      obtain ⟨hint, -⟩ := cat_internal hc ht
      have hu := catB_unit hint
      have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
      change catB I.base.field.p (I.base.dims.getD (I.s + t) 0) (I.cat.summands.getD t []) *
        decMat (decFp I.base.field.p) (I.base.dims.getD (I.s + t) 0) (I.base.dims.getD (I.s + t) 0)
          (FpA.matInvP I.base.field.p (I.base.dims.getD (I.s + t) 0)
            (colsMatR (I.base.dims.getD (I.s + t) 0)
              (catBasis I.base.field.p (I.base.dims.getD (I.s + t) 0)
                (I.cat.summands.getD t [])))) = 1
      rw [FpA.decMat_matInvP _ _ (B := (catB I.base.field.p (I.base.dims.getD (I.s + t) 0)
        (I.cat.summands.getD t []))⁻¹) (Matrix.mul_nonsing_inv _ hdet)]
      exact Matrix.mul_nonsing_inv _ hdet
    · rw [adCat, ite_eq_right_of_eq_false _ _ (eq_false hcI), hp]
      change decMat (decFp I.base.field.p) (I.base.dims.getD i 0) (I.base.dims.getD i 0)
          (FpA.idMatP I.base.field.p (I.base.dims.getD i 0)) *
        decMat (decFp I.base.field.p) (I.base.dims.getD i 0) (I.base.dims.getD i 0)
          (FpA.idMatP I.base.field.p (I.base.dims.getD i 0)) = 1
      rw [FpA.decMat_idMatP, mul_one]
  · rw [List.getD_eq_default _ _ (by simp [adE]; omega)]
    have h0 : (rootCall r kap I.base).1.d i = 0 := by
      show I.base.dims.getD i 0 = 0
      rw [List.getD_eq_default _ _ (by omega)]
    ext a
    have := a.2
    simp only [h0] at this
    omega

end GroupIso.Deg2.W4Eval
