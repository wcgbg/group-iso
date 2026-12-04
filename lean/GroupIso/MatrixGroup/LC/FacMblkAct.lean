import GroupIso.MatrixGroup.LC.FacMblkPair

/-!
# `app:matrix-links`: the action of `H` on the blocks

`app:matrix-links`: `N_blk` is the kernel of the action of `H` on its blocks. The blocks are
distinct subspaces (`U_injective`), and `H` permutes them (`exists_conj_block`), so the action is
a homomorphism `blkPermHom : H → Sym(t)` whose kernel is `N_blk` (`blkPermHom_eq_one_iff`).
`blkPerm` lists the permutation of a listed matrix, by subspace comparisons over `F_p`
(`blkPerm_rep`).
-/

namespace GroupIso.MatrixGroup.LCLinks

open Matrix GroupIso.GroupIsoSec.ModAlg

/-! ### The listed permutation -/

/-- The two lists span the same subspace. -/
def spanEqL (p d : ℕ) (l1 l2 : List FVec) : Bool :=
  l1.all (fun v => FpLA.memSpan p d l2 v) && l2.all (fun v => FpLA.memSpan p d l1 v)

/-- The index of the block `M U_s`: the first block equal to it. -/
def blkImgL (p d : ℕ) (o : FlagOut) (M : FMat) (s : ℕ) : ℕ :=
  ((List.range (FlagOut.t o)).find? fun s' =>
    spanEqL p d (uSpan o s') ((uSpan o s).map (mulVecF p d M))).getD 0

/-- The permutation of the blocks induced by a listed matrix. -/
def blkPerm (p d : ℕ) (o : FlagOut) (M : FMat) : List ℕ :=
  (List.range (FlagOut.t o)).map (blkImgL p d o M)

/-- The flag is increasing. -/
theorem flag_mono {p d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}
    (hS : FlagOut.Spec p d o H) {i i' : ℕ} (h : i ≤ i')
    (hi' : i' ≤ FlagOut.len o) : FlagOut.flag p d o i ≤ FlagOut.flag p d o i' := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    exact (ih (by omega)).trans (hS.isFlag.irreducible k (by omega)).1.le

section Act

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

local notation "V[" n "] " v => decVec (decFp p) n v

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
  exact (List.Nodup.getElem_inj_iff blockIdx_nodup).1 hpair

/-! ### The action on the blocks -/

theorem exists_image (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {s : ℕ} (hs : s < FlagOut.t o) :
    ∃ s' < FlagOut.t o, (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.U p d o s' := by
  obtain ⟨s', hs', hU, -⟩ := exists_conj_block H o hS (H.inv_mem hh) hs
  refine ⟨s', hs', ?_⟩
  rw [← hU, ← map_mul_eq, mul_inv_cancel, map_one_eq]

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
noncomputable def blkPermHom (hS : FlagOut.Spec p d o H) : H →* Equiv.Perm (Fin (FlagOut.t o)) where
  toFun h :=
    { toFun := blkFun hS h
      invFun := blkFun hS h⁻¹
      left_inv := fun s => by rw [← blkFun_mul, inv_mul_cancel, blkFun_one]
      right_inv := fun s => by rw [← blkFun_mul, mul_inv_cancel, blkFun_one] }
  map_one' := by ext s; simp [blkFun_one]
  map_mul' g h := by ext s; simp [blkFun_mul]

theorem blkPermHom_apply (hS : FlagOut.Spec p d o H) (h : H) (s : Fin (FlagOut.t o)) :
    blkPermHom hS h s = blkFun hS h s := rfl

/-- **The kernel of the action is `N_blk`.** -/
theorem blkPermHom_eq_one_iff (hS : FlagOut.Spec p d o H) (h : H) :
    blkPermHom hS h = 1 ↔ (h : GLin (ZMod p) (Vec p d)) ∈ nblk p d H o := by
  constructor
  · intro h1
    refine Subgroup.mem_iInf.2 fun s => ⟨h.2, ?_⟩
    have := blkFun_spec hS h s
    rw [← blkPermHom_apply, h1] at this
    exact this
  · intro hn
    ext s
    rw [blkPermHom_apply, Equiv.Perm.one_apply]
    exact congrArg Fin.val (blkFun_eq hS h s s (Subgroup.mem_iInf.1 hn s).2)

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
      spanEqL p d (uSpan o s') ((uSpan o s).map (mulVecF p d M))) = some (blkFun hS h s) := by
    refine find?_eq_some_of_unique (List.mem_range.2 (blkFun hS h s).2) fun x hx => ?_
    rw [spanEqL_iff, vecSpan_uSpan, vecSpan_map_mulVecF, vecSpan_uSpan, hM]
    constructor
    · intro hx'
      exact congrArg Fin.val (blkFun_eq hS h s ⟨x, List.mem_range.1 hx⟩ hx'.symm).symm
    · rintro rfl
      exact (blkFun_spec hS h s).symm
  rw [hfind]
  rfl

end Act

end GroupIso.MatrixGroup.LCLinks
