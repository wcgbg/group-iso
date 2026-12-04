import GroupIso.MatrixGroup.LC.Block
import GroupIso.MatrixGroup.LC.FacPerm

/-!
# `thm:large-component`, item 1: the action of `H` on its blocks

`app:matrix-operations` ("Additional actions of degree `p^{O(d)}` are
represented on a disjoint union, retaining the original faithful action") and `thm:group-1` ("compute
a block stabiliser and transversal words from the permutation action on the … blocks"). Tools for
`LC.block_action`, below `GroupIso.MatrixGroup.LC.LocalSteps` in the import order:

* `lSpanL`, `uSpanL`: spanning lists of `L_s` and `U_s` (`vecSpan_lSpanL`, `vecSpan_uSpanL`);
* `U_injective`: the blocks are distinct subspaces; `exists_image`: `H` maps blocks onto blocks;
* `blkPermHom`: the action of `H` on the `t` blocks, listed by `blkPerm`
  (`blkPerm_rep`, by subspace comparisons over `F_p`); `blkPermHom_fix_iff`: `h` fixes the block
  `s` exactly when it stabilises `U_s`;
* `pairHomN`: `GL(F_p^d) × Sym(t)` acting faithfully on `F_p^d ⊔ Fin t`, listed by `pairL`
  (`pairL_rep`); `pairHomN_fix_iff`: an element fixes the point of block `s` iff its second
  component fixes `s`.

The block permutation repeats the one of `app:matrix-links` (`LCLinks.blkPerm`,
`MatrixGroup/LC/FacMblkAct.lean`), which sits above the local step in the import order.
All proved.
-/

namespace GroupIso.MatrixGroup.W3Local

open Matrix GroupIso.GroupIsoSec.ModAlg
open LCLinks (IsLift vecPermL vecHom vecHom_injective vecPermL_rep)

/-! ### Spanning lists of the blocks -/

/-- Spanning vectors of the lower subspace `L_s` of the block `s`. -/
def lSpanL (o : FlagOut) (s : ℕ) : List FVec :=
  if ((FlagOut.blockIdx o).getD s (0, 0)).1 == 0 then []
  else o.1.getD (((FlagOut.blockIdx o).getD s (0, 0)).1 - 1) []

/-- Spanning vectors of the upper subspace `U_s` of the block `s`. -/
def uSpanL (o : FlagOut) (s : ℕ) : List FVec :=
  lSpanL o s ++ (o.2.getD ((FlagOut.blockIdx o).getD s (0, 0)).1 []).getD
    ((FlagOut.blockIdx o).getD s (0, 0)).2 []

theorem vecSpan_lSpanL (p d : ℕ) (o : FlagOut) (s : ℕ) :
    vecSpan p d (lSpanL o s) = FlagOut.L p d o s := by
  unfold lSpanL FlagOut.L FlagOut.flag
  split_ifs with h1 h2 h2
  · simp [vecSpan, spanVecs]
  · exact absurd (beq_iff_eq.1 h1) h2
  · exact absurd (beq_iff_eq.2 h2) h1
  · rfl

theorem vecSpan_append' (p d : ℕ) (l l' : List FVec) :
    vecSpan p d (l ++ l') = vecSpan p d l ⊔ vecSpan p d l' := by
  unfold vecSpan spanVecs
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

theorem vecSpan_uSpanL (p d : ℕ) (o : FlagOut) (s : ℕ) :
    vecSpan p d (uSpanL o s) = FlagOut.U p d o s := by
  unfold uSpanL
  rw [vecSpan_append', vecSpan_lSpanL]
  rfl

/-! ### The blocks as subspaces -/

section Blocks

variable {p d : ℕ} (o : FlagOut)

/-- Every block `(i, a)` of a flag factor has an index `s < t`. -/
theorem exists_blockIdx {i a : ℕ} (hi : i < FlagOut.len o) (ha : a < FlagOut.nblocks o i) :
    ∃ s < FlagOut.t o, (FlagOut.blockIdx o).getD s (0, 0) = (i, a) := by
  have hmem : (i, a) ∈ FlagOut.blockIdx o := by
    unfold FlagOut.blockIdx
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩⟩
  obtain ⟨s, hs, he⟩ := List.mem_iff_getElem.1 hmem
  exact ⟨s, hs, by rw [List.getD_eq_getElem _ _ hs, he]⟩

theorem U_eq_of_idx {s i a : ℕ} (h : (FlagOut.blockIdx o).getD s (0, 0) = (i, a)) :
    FlagOut.U p d o s = FlagOut.block p d o i a := by
  simp only [FlagOut.U, h]

theorem blockIdx_nodup : (FlagOut.blockIdx o).Nodup := by
  unfold FlagOut.blockIdx
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun i _ i' _ hii' => ?_
  rw [Function.onFun, List.disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a', -, h⟩ := List.mem_map.1 hx'
  exact hii' (congrArg Prod.fst h).symm

variable {H : Subgroup (GLin (ZMod p) (Vec p d))} {o}

/-- The flag is increasing. -/
theorem flag_mono (hS : FlagOut.Spec p d o H) {i i' : ℕ} (h : i ≤ i')
    (hi' : i' ≤ FlagOut.len o) : FlagOut.flag p d o i ≤ FlagOut.flag p d o i' := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    exact (ih (by omega)).trans (hS.isFlag.irreducible k (by omega)).1.le

variable [Fact p.Prime]

/-- **The blocks are distinct subspaces.** -/
theorem U_injective (hS : FlagOut.Spec p d o H) {s s' : ℕ} (hs : s < FlagOut.t o)
    (hs' : s' < FlagOut.t o) (h : FlagOut.U p d o s = FlagOut.U p d o s') : s = s' := by
  obtain ⟨hi, ha⟩ := blockIdx_getD o s hs
  obtain ⟨hi', ha'⟩ := blockIdx_getD o s' hs'
  set i := ((FlagOut.blockIdx o).getD s (0, 0)).1
  set a := ((FlagOut.blockIdx o).getD s (0, 0)).2
  set i' := ((FlagOut.blockIdx o).getD s' (0, 0)).1
  set a' := ((FlagOut.blockIdx o).getD s' (0, 0)).2
  have hU : FlagOut.U p d o s = FlagOut.block p d o i a := rfl
  have hU' : FlagOut.U p d o s' = FlagOut.block p d o i' a' := rfl
  have hLU := fun s (hs : s < FlagOut.t o) => (flag_U_le H o hS s hs)
  have hpair : (FlagOut.blockIdx o).getD s (0, 0) = (FlagOut.blockIdx o).getD s' (0, 0) := by
    by_contra hne
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · -- `U_s ≤ V_{i+1} ≤ V_{i'} = L_{s'} < U_{s'}`
      have h1 := (hLU s hs).2
      have h2 := flag_mono hS (show i + 1 ≤ i' by omega) hi'.le
      have h3 := (hLU s' hs').1
      have : FlagOut.U p d o s' < FlagOut.U p d o s' := by
        calc FlagOut.U p d o s' = FlagOut.U p d o s := h.symm
          _ ≤ FlagOut.flag p d o (i + 1) := h1
          _ ≤ FlagOut.flag p d o i' := h2
          _ = FlagOut.L p d o s' := rfl
          _ < FlagOut.U p d o s' := h3
      exact lt_irrefl _ this
    · have haa : a ≠ a' := fun h' => hne (Prod.ext heq h')
      have hdec := hS.decomp i hi
      obtain ⟨hlt, -⟩ := hdec.1 ⟨a, ha⟩
      have hY := hdec.2.2 ⟨a, ha⟩
      have hle : FlagOut.block p d o i a ≤ FlagOut.flag p d o i ⊔
          ⨆ (b : Fin (FlagOut.nblocks o i)) (_ : b ≠ ⟨a, ha⟩), FlagOut.block p d o i b := by
        refine le_sup_of_le_right (le_iSup₂_of_le ⟨a', heq ▸ ha'⟩ ?_ ?_)
        · intro hb; exact haa (congrArg Fin.val hb).symm
        · show FlagOut.block p d o i a ≤ FlagOut.block p d o i a'
          rw [← hU, h, hU', heq]
      rw [inf_eq_left.2 hle] at hY
      exact lt_irrefl _ (hY ▸ hlt)
    · have h1 := (hLU s' hs').2
      have h2 := flag_mono hS (show i' + 1 ≤ i by omega) hi.le
      have h3 := (hLU s hs).1
      have : FlagOut.U p d o s < FlagOut.U p d o s := by
        calc FlagOut.U p d o s = FlagOut.U p d o s' := h
          _ ≤ FlagOut.flag p d o (i' + 1) := h1
          _ ≤ FlagOut.flag p d o i := h2
          _ = FlagOut.L p d o s := rfl
          _ < FlagOut.U p d o s := h3
      exact lt_irrefl _ this
  rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hs'] at hpair
  exact (List.Nodup.getElem_inj_iff (blockIdx_nodup o)).1 hpair

/-- An element of `H` maps each block onto a block. -/
theorem exists_image (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {s : ℕ} (hs : s < FlagOut.t o) :
    ∃ s' < FlagOut.t o, (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.U p d o s' := by
  obtain ⟨hi, ha⟩ := blockIdx_getD o s hs
  obtain ⟨b, hb⟩ := hS.permuted _ hi h hh ⟨_, ha⟩
  obtain ⟨s', hs', hs'i⟩ := exists_blockIdx o hi b.2
  exact ⟨s', hs', by rw [U_eq_of_idx o hs'i]; exact hb⟩

end Blocks

/-! ### The action on the blocks -/

section Act

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- The image block. -/
noncomputable def blkFun (hS : FlagOut.Spec p d o H) (h : H) (s : Fin (FlagOut.t o)) :
    Fin (FlagOut.t o) :=
  ⟨Classical.choose (exists_image hS h.2 s.2), (Classical.choose_spec (exists_image hS h.2 s.2)).1⟩

theorem blkFun_spec (hS : FlagOut.Spec p d o H) (h : H) (s : Fin (FlagOut.t o)) :
    (FlagOut.U p d o s).map ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.U p d o (blkFun hS h s) :=
  (Classical.choose_spec (exists_image hS h.2 s.2)).2

theorem blkFun_eq (hS : FlagOut.Spec p d o H) (h : H) (s s' : Fin (FlagOut.t o))
    (hs' : (FlagOut.U p d o s).map ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.U p d o s') : blkFun hS h s = s' :=
  Fin.ext (U_injective hS (blkFun hS h s).2 s'.2 ((blkFun_spec hS h s).symm.trans hs'))

theorem blkFun_mul (hS : FlagOut.Spec p d o H) (g h : H) (s : Fin (FlagOut.t o)) :
    blkFun hS (g * h) s = blkFun hS g (blkFun hS h s) := by
  apply blkFun_eq
  rw [Subgroup.coe_mul, map_mul_eq, blkFun_spec, blkFun_spec]

theorem blkFun_one (hS : FlagOut.Spec p d o H) (s : Fin (FlagOut.t o)) : blkFun hS 1 s = s := by
  apply blkFun_eq
  rw [Subgroup.coe_one, map_one_eq]

/-- **The action of `H` on its blocks.** -/
noncomputable def blkPermHom (hS : FlagOut.Spec p d o H) :
    H →* Equiv.Perm (Fin (FlagOut.t o)) where
  toFun h :=
    { toFun := blkFun hS h
      invFun := blkFun hS h⁻¹
      left_inv := fun s => by rw [← blkFun_mul, inv_mul_cancel, blkFun_one]
      right_inv := fun s => by rw [← blkFun_mul, mul_inv_cancel, blkFun_one] }
  map_one' := by ext s; simp [blkFun_one]
  map_mul' g h := by ext s; simp [blkFun_mul]

theorem blkPermHom_apply (hS : FlagOut.Spec p d o H) (h : H) (s : Fin (FlagOut.t o)) :
    blkPermHom hS h s = blkFun hS h s := rfl

/-- **The stabiliser of a block**: `h ∈ H` fixes the block `s` iff it stabilises `U_s`. -/
theorem blkPermHom_fix_iff (hS : FlagOut.Spec p d o H) (h : H) (s : Fin (FlagOut.t o)) :
    blkPermHom hS h s = s ↔ (h : GLin (ZMod p) (Vec p d)) ∈ stabSub H (FlagOut.U p d o s) := by
  rw [blkPermHom_apply]
  constructor
  · intro h1
    refine ⟨h.2, ?_⟩
    have := blkFun_spec hS h s
    rw [h1] at this
    exact this
  · intro hn
    exact blkFun_eq hS h s s hn.2

/-! ### The listed permutation -/

/-- The two lists span the same subspace. -/
def spanEqL (p d : ℕ) (l1 l2 : List FVec) : Bool :=
  l1.all (fun v => FpLA.memSpan p d l2 v) && l2.all (fun v => FpLA.memSpan p d l1 v)

/-- The index of the block `M U_s`: the first block equal to it. -/
def blkImgL (p d : ℕ) (o : FlagOut) (M : FMat) (s : ℕ) : ℕ :=
  ((List.range (FlagOut.t o)).find? fun s' =>
    spanEqL p d (uSpanL o s') ((uSpanL o s).map (mulVecF p d M))).getD 0

/-- The permutation of the blocks induced by a listed matrix. -/
def blkPerm (p d : ℕ) (o : FlagOut) (M : FMat) : List ℕ :=
  (List.range (FlagOut.t o)).map (blkImgL p d o M)

theorem spanEqL_iff (l1 l2 : List FVec) :
    spanEqL p d l1 l2 = true ↔ vecSpan p d l1 = vecSpan p d l2 := by
  unfold spanEqL
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Alg.vecSpan_le_iff.2 fun v hv => (FpLA.memSpan_iff d l2 v).1 (h1 v hv)
    · exact Alg.vecSpan_le_iff.2 fun v hv => (FpLA.memSpan_iff d l1 v).1 (h2 v hv)
  · intro h
    refine ⟨fun v hv => (FpLA.memSpan_iff d l2 v).2 ?_, fun v hv => (FpLA.memSpan_iff d l1 v).2 ?_⟩
    · rw [← vecSpan, ← h]; exact Alg.mem_vecSpan_of_mem hv
    · rw [← vecSpan, h]; exact Alg.mem_vecSpan_of_mem hv

theorem vecSpan_map_mulVecF (M : FMat) (l : List FVec) :
    vecSpan p d (l.map (mulVecF p d M)) = (vecSpan p d l).map (matLin p d M) := by
  unfold vecSpan spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [mulVecF_dec, matLin, Matrix.toLin'_apply]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [mulVecF_dec, matLin, Matrix.toLin'_apply]

theorem find?_eq_some_of_unique {α : Type*} {P : α → Bool} {l : List α} {a : α} (ha : a ∈ l)
    (hP : ∀ x ∈ l, P x = true ↔ x = a) : l.find? P = some a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.find?_cons]
    by_cases hb : P b = true
    · rw [hb, (hP b List.mem_cons_self).1 hb]
    · simp only [Bool.not_eq_true] at hb
      rw [hb]
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact absurd ((hP a List.mem_cons_self).2 rfl) (by rw [hb]; simp)
      · exact ih ha' fun x hx => hP x (List.mem_cons_of_mem _ hx)

/-- **`blkPerm` lists the action on the blocks.** -/
theorem blkPerm_rep (hS : FlagOut.Spec p d o H) {M : FMat} (h : H)
    (hM : IsLift p d M (h : GLin (ZMod p) (Vec p d))) :
    PermRep (FlagOut.t o) (blkPerm p d o M) (blkPermHom hS h) := by
  refine ⟨by simp [blkPerm], fun s => ?_⟩
  rw [blkPerm, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    blkPermHom_apply, blkImgL]
  have hfind : ((List.range (FlagOut.t o)).find? fun s' =>
      spanEqL p d (uSpanL o s') ((uSpanL o s).map (mulVecF p d M))) = some (blkFun hS h s) := by
    refine find?_eq_some_of_unique (List.mem_range.2 (blkFun hS h s).2) fun x hx => ?_
    rw [spanEqL_iff, vecSpan_uSpanL, vecSpan_map_mulVecF, vecSpan_uSpanL, hM]
    constructor
    · intro hx'
      exact congrArg Fin.val (blkFun_eq hS h s ⟨x, List.mem_range.1 hx⟩ hx'.symm).symm
    · rintro rfl
      exact (blkFun_spec hS h s).symm
  rw [hfind]
  rfl

end Act

/-! ### Permutations of a disjoint union -/

section Pair

variable {N1 N2 : ℕ}

/-- The image list on `Fin (N1 + N2)` of a pair of image lists on `Fin N1` and `Fin N2`. -/
def pairL (N1 : ℕ) (l1 l2 : List ℕ) : List ℕ := l1 ++ l2.map fun i => N1 + i

/-- `Sym(N1) × Sym(N2)` acting on `Fin (N1 + N2)`. -/
def sumPermHom (N1 N2 : ℕ) :
    Equiv.Perm (Fin N1) × Equiv.Perm (Fin N2) →* Equiv.Perm (Fin (N1 + N2)) :=
  (Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp (Equiv.Perm.sumCongrHom _ _)

theorem sumPermHom_injective : Function.Injective (sumPermHom N1 N2) :=
  (Equiv.permCongrHom finSumFinEquiv).injective.comp Equiv.Perm.sumCongrHom_injective

theorem sumPermHom_left (x : Equiv.Perm (Fin N1) × Equiv.Perm (Fin N2)) (i : Fin N1) :
    sumPermHom N1 N2 x (Fin.castAdd N2 i) = Fin.castAdd N2 (x.1 i) := by
  simp [sumPermHom, Equiv.permCongr_apply]

theorem sumPermHom_right (x : Equiv.Perm (Fin N1) × Equiv.Perm (Fin N2)) (i : Fin N2) :
    sumPermHom N1 N2 x (Fin.natAdd N1 i) = Fin.natAdd N1 (x.2 i) := by
  simp [sumPermHom, Equiv.permCongr_apply]

/-- **`pairL` lists the action on the disjoint union.** -/
theorem pairL_rep {l1 l2 : List ℕ} {σ1 : Equiv.Perm (Fin N1)} {σ2 : Equiv.Perm (Fin N2)}
    (h1 : PermRep N1 l1 σ1) (h2 : PermRep N2 l2 σ2) :
    PermRep (N1 + N2) (pairL N1 l1 l2) (sumPermHom N1 N2 (σ1, σ2)) := by
  refine ⟨by simp [pairL, h1.1, h2.1], fun t => ?_⟩
  by_cases ht : (t : ℕ) < N1
  · have hval : (pairL N1 l1 l2).getD t 0 = l1.getD t 0 := by
      rw [pairL, List.getD_append _ _ _ _ (by rw [h1.1]; exact ht)]
    have ht' : t = Fin.castAdd N2 ⟨t, ht⟩ := Fin.ext rfl
    rw [hval, ht', sumPermHom_left]
    simpa using h1.2 ⟨t, ht⟩
  · have hval : (pairL N1 l1 l2).getD t 0 = N1 + l2.getD (t - N1) 0 := by
      rw [pairL, List.getD_append_right _ _ _ _ (by rw [h1.1]; omega), h1.1]
      rw [List.getD_eq_getElem _ _ (by simp [h2.1]; omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [h2.1]; omega)]
    have ht' : t = Fin.natAdd N1 ⟨t - N1, by omega⟩ := Fin.ext (by simp; omega)
    have e := sumPermHom_right (σ1, σ2) ⟨t - N1, by omega⟩
    rw [← ht'] at e
    rw [hval, e, h2.2 ⟨t - N1, by omega⟩]
    simp

end Pair

section NHom

variable {p : ℕ} [Fact p.Prime] {d budget t : ℕ} (hb : p ^ d ≤ budget)

/-- **`GL(F_p^d) × Sym(t)` acting faithfully on `F_p^d ⊔ Fin t`.** -/
noncomputable def pairHomN : GLin (ZMod p) (Vec p d) × Equiv.Perm (Fin t) →*
    Equiv.Perm (Fin ((allVecs p d budget).length + t)) :=
  (sumPermHom _ _).comp (MonoidHom.prodMap (vecHom hb) (MonoidHom.id _))

theorem pairHomN_injective : Function.Injective (pairHomN (t := t) hb) :=
  sumPermHom_injective.comp (Function.Injective.prodMap (vecHom_injective hb) Function.injective_id)

/-- An element fixes the point of block `s` iff its second component fixes `s`. -/
theorem pairHomN_fix_iff (x : GLin (ZMod p) (Vec p d) × Equiv.Perm (Fin t)) (s : Fin t) :
    pairHomN hb x (Fin.natAdd _ s) = Fin.natAdd _ s ↔ x.2 s = s := by
  simp only [pairHomN, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_prodMap, Prod.map,
    sumPermHom_right, MonoidHom.id_apply]
  constructor
  · intro h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro h
    rw [h]

end NHom

end GroupIso.MatrixGroup.W3Local
