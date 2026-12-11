import GroupIso.MatrixGroup.LC.LocalCoords
import GroupIso.MatrixGroup.LC.Local

/-!
# `app:matrix-links`: the block steps

`app:matrix-links` (proof of `app:matrix-links`), with `thm:group-1`. The statements
below moved unchanged from `GroupIso.MatrixGroup.Components`; they need the block homomorphism of
`GroupIso.MatrixGroup.LC.Block`.

* `flag_faithful`: `N_blk` acts faithfully on the blocks modulo `O_p(H)` (`thm:group-1`).
* `flag_dim_sum`: `Σ_s d_s = d` (`app:matrix-links`).
* `links_center_card`: `|Z(S_s)| ≤ p^{d_s}` (`app:matrix-links`).
* `links_mblk_index`: `[N_blk : M_blk] ≤ p^{c₀ d}` (`app:matrix-links`).
* `links_mblk_normal`: `M_blk ⊴ H` (`app:matrix-links`).

All proved, with the helpers (namespace `GroupIso.MatrixGroup.LCLinks`):

* `exists_blockIdx`, `decomp_finrank`: every block of a flag factor has an index, and the block
  dimensions of a factor add up (`FlagOut.Spec.decomp`);
* `exists_basOK_block`, `blockImg`, `blockImgEquiv`, `blockImg_props`, `blockImg_relIndex`,
  `eq_of_blockImg_eq`: a subgroup `Ker_s ≤ A ⊴ Stab_H(U_s)` and its image in the block group
  `P_s` (through `LC.stabHom`), with `A/Ker_s ≅` the image;
* `conj_mem_stab`, `conj_mem_blockKer`, `isQuasisimpleMod_map`, `relIndex_map_equiv`,
  `exists_conj_block`: conjugation by `h ∈ H` carries block `s'` onto block `s`;
* `conj_localS_le`: it carries the local component of `s'` into that of `s`, by uniqueness of the
  large component (`LC.comp_eq_of_big`, with `app_matrix_homogeneous_center`).
-/

namespace GroupIso.MatrixGroup

namespace LCLinks

/-! ### The blocks of a flag -/

section Flag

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

theorem L_eq_of_idx {s i a : ℕ} (h : (FlagOut.blockIdx o).getD s (0, 0) = (i, a)) :
    FlagOut.L p d o s = FlagOut.flag p d o i := by
  simp only [FlagOut.L, h]

/-- The dimension count of a decomposition: `dim U - dim L = Σ_a (dim Y_a - dim L)`. -/
theorem decomp_finrank [Fact p.Prime] {k : ℕ} {L U : Submodule (ZMod p) (Vec p d)}
    {Y : Fin k → Submodule (ZMod p) (Vec p d)} (hY : IsDecompRel L U Y) :
    ∑ a : Fin k, (Module.finrank (ZMod p) (Y a) - Module.finrank (ZMod p) L) =
      Module.finrank (ZMod p) U - Module.finrank (ZMod p) L := by
  classical
  obtain ⟨hYa, hsum, hind⟩ := hY
  let A : ℕ → Submodule (ZMod p) (Vec p d) := fun m => L ⊔ ⨆ (a : Fin k) (_ : (a : ℕ) < m), Y a
  have hLY : ∀ a, Module.finrank (ZMod p) L ≤ Module.finrank (ZMod p) (Y a) := fun a =>
    Submodule.finrank_mono (hYa a).1.le
  have hstep : ∀ m (hm : m < k), A (m + 1) = A m ⊔ Y ⟨m, hm⟩ := by
    intro m hm
    apply le_antisymm
    · refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun a ha => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
      · exact (le_iSup₂_of_le (f := fun (b : Fin k) (_ : (b : ℕ) < m) => Y b) a h le_rfl).trans
          (le_sup_right.trans le_sup_left)
      · have : a = ⟨m, hm⟩ := Fin.ext h
        rw [this]; exact le_sup_right
    · refine sup_le (sup_le le_sup_left (iSup₂_le fun a ha => ?_)) ?_
      · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun (b : Fin k) (_ : (b : ℕ) < m + 1) =>
          Y b) a (Nat.lt_succ_of_lt ha) le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun (b : Fin k) (_ : (b : ℕ) < m + 1) =>
          Y b) ⟨m, hm⟩ (Nat.lt_succ_self m) le_rfl)
  have hinf : ∀ m (hm : m < k), A m ⊓ Y ⟨m, hm⟩ = L := by
    intro m hm
    apply le_antisymm
    · rw [inf_comm, ← hind ⟨m, hm⟩]
      refine inf_le_inf_left _ (sup_le_sup_left (iSup₂_le fun a ha => ?_) _)
      exact le_iSup₂_of_le (f := fun (b : Fin k) (_ : b ≠ ⟨m, hm⟩) => Y b) a
        (fun h => by rw [h] at ha; exact lt_irrefl _ ha) le_rfl
    · exact le_inf le_sup_left (hYa _).1.le
  let f : Fin k → ℕ := fun a => Module.finrank (ZMod p) (Y a) - Module.finrank (ZMod p) L
  have hdim : ∀ m ≤ k, Module.finrank (ZMod p) (A m) = Module.finrank (ZMod p) L +
      ∑ a ∈ Finset.univ.filter (fun a : Fin k => (a : ℕ) < m), f a := by
    intro m
    induction m with
    | zero =>
      intro _
      have : A 0 = L := by
        apply le_antisymm (sup_le le_rfl (iSup₂_le fun a ha => absurd ha (Nat.not_lt_zero _)))
          le_sup_left
      rw [this]
      simp
    | succ m ih =>
      intro hm
      have hm' : m < k := hm
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A m) (Y ⟨m, hm'⟩)
      rw [← hstep m hm', hinf m hm'] at h1
      have hfilt : Finset.univ.filter (fun a : Fin k => (a : ℕ) < m + 1) =
          insert ⟨m, hm'⟩ (Finset.univ.filter (fun a : Fin k => (a : ℕ) < m)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | h)
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt h
      rw [hfilt, Finset.sum_insert (by simp)]
      have := ih hm'.le
      have := hLY ⟨m, hm'⟩
      simp only [f] at *
      omega
  have hk := hdim k le_rfl
  have hiSup : (⨆ (a : Fin k) (_ : (a : ℕ) < k), Y a) = ⨆ a, Y a :=
    le_antisymm (iSup₂_le fun a _ => le_iSup Y a)
      (iSup_le fun a => le_iSup₂_of_le (f := fun (b : Fin k) (_ : (b : ℕ) < k) => Y b) a a.2 le_rfl)
  have hAk : A k = U := by
    show L ⊔ (⨆ (a : Fin k) (_ : (a : ℕ) < k), Y a) = U
    rw [hiSup, hsum]
  rw [hAk] at hk
  have hfk : Finset.univ.filter (fun a : Fin k => (a : ℕ) < k) = Finset.univ :=
    Finset.filter_true_of_mem fun a _ => a.2
  rw [hfk] at hk
  show ∑ a : Fin k, f a = _
  omega

theorem sum_list_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- Telescoping for a sequence increasing up to `n`. -/
theorem sum_range_tsub_of_le (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i ≤ f (i + 1)) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih fun i hi => hf i (Nat.lt_succ_of_lt hi)]
    have h1 : f 0 ≤ f n := by
      clear ih
      induction n with
      | zero => exact le_rfl
      | succ m ihm =>
        exact (ihm fun i hi => hf i (Nat.lt_succ_of_lt hi)).trans (hf m (by omega))
    have h2 := hf n (Nat.lt_succ_self n)
    omega

end Flag

/-! ### The block group of one block -/

section BlockGroup

variable {p d : ℕ} [Fact p.Prime]

/-- A basis of `U` modulo `L`, of size `dim U - dim L` (a basis of a complement). -/
theorem exists_basOK {L U : Submodule (ZMod p) (Vec p d)} (hLU : L ≤ U) :
    ∃ bas : Fin (Module.finrank (ZMod p) U - Module.finrank (ZMod p) L) → Vec p d,
      LC.BasOK L U bas := by
  set L' : Submodule (ZMod p) U := L.comap U.subtype with hL'def
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L'
  have hL' : Module.finrank (ZMod p) L' = Module.finrank (ZMod p) L := by
    have : L'.map U.subtype = L := by
      rw [hL'def, Submodule.map_comap_subtype]; exact inf_eq_right.2 hLU
    rw [← this, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ U.injective_subtype L')]
  have hdim : Module.finrank (ZMod p) C =
      Module.finrank (ZMod p) U - Module.finrank (ZMod p) L := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  have : Module.Free (ZMod p) C := Module.Free.of_divisionRing (ZMod p) C
  let b := Module.finBasis (ZMod p) C
  let φ : C →ₗ[ZMod p] Vec p d := U.subtype.comp C.subtype
  let bas : Fin (Module.finrank (ZMod p) U - Module.finrank (ZMod p) L) → Vec p d :=
    fun k => φ (b (finCongr hdim.symm k))
  refine ⟨bas, LC.basOK_of_card hLU ?_ rfl⟩
  have hrange : Set.range bas = φ '' Set.range b := by
    rw [← Set.range_comp]
    exact (finCongr hdim.symm).surjective.range_comp (φ ∘ b)
  have hC' : C.map U.subtype ≤ Submodule.span (ZMod p) (Set.range bas) := by
    rw [hrange, Submodule.span_image, b.span_eq]
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, Submodule.mem_top, rfl⟩
  apply le_antisymm
  · refine sup_le hLU (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact (b _ : C).1.2
  · intro u hu
    have hmem : (⟨u, hu⟩ : U) ∈ L' ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨l, hl, c, hc, hlc⟩ := Submodule.mem_sup.1 hmem
    have hu' : u = (l : Vec p d) + (c : Vec p d) := by rw [← Submodule.coe_add, hlc]
    rw [hu']
    exact Submodule.add_mem_sup hl (hC' ⟨c, hc, rfl⟩)

/-- A basis of the block `U_s` modulo `L_s`, indexed by `Fin d_s`. -/
theorem exists_basOK_block (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut)
    (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o) :
    ∃ bas : Fin (FlagOut.dim p d o s) → Vec p d,
      LC.BasOK (FlagOut.L p d o s) (FlagOut.U p d o s) bas :=
  exists_basOK (flag_U_le H o hS s hs).1.le

variable (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut) {s : ℕ}
  {bas : Fin (FlagOut.dim p d o s) → Vec p d}
  (hb : LC.BasOK (FlagOut.L p d o s) (FlagOut.U p d o s) bas)
  (hLH : ∀ h ∈ H, (FlagOut.L p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.L p d o s)

/-- The image in the block group `P_s` of a subgroup of the block stabiliser. -/
noncomputable abbrev blockImg (A : Subgroup (GLin (ZMod p) (Vec p d))) :
    Subgroup (GLin (ZMod p) (Vec p (FlagOut.dim p d o s))) :=
  (A.subgroupOf (stabSub H (FlagOut.U p d o s))).map (LC.stabHom hb hLH)

/-- A subgroup between the block kernel and the stabiliser is the preimage of its image. -/
theorem eq_of_blockImg_eq {A B : Subgroup (GLin (ZMod p) (Vec p d))}
    (hKB : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤ B)
    (hAS : A ≤ stabSub H (FlagOut.U p d o s))
    (h : blockImg H o hb hLH A ≤ blockImg H o hb hLH B) : A ≤ B := by
  intro a ha
  have hmem : LC.stabHom hb hLH ⟨a, hAS ha⟩ ∈ blockImg H o hb hLH B :=
    h ⟨⟨a, hAS ha⟩, Subgroup.mem_subgroupOf.2 ha, rfl⟩
  obtain ⟨b, hbB, hba⟩ := hmem
  have hk : b⁻¹ * ⟨a, hAS ha⟩ ∈ (LC.stabHom hb hLH).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hba, inv_mul_cancel]
  rw [LC.stabHom_ker hb hLH, Subgroup.mem_subgroupOf] at hk
  have := B.mul_mem (Subgroup.mem_subgroupOf.1 hbB) (hKB hk)
  simpa using this

/-- The quotient `A / Ker_s` is isomorphic to the image of `A` in the block group. -/
noncomputable def blockImgEquiv {A : Subgroup (GLin (ZMod p) (Vec p d))}
    (hAS : A ≤ stabSub H (FlagOut.U p d o s))
    [hN : ((blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf A).Normal] :
    A ⧸ (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf A ≃*
      blockImg H o hb hLH A := by
  let f : A →* blockImg H o hb hLH A :=
    ((LC.stabHom hb hLH).comp (Subgroup.inclusion hAS)).codRestrict _ fun a =>
      ⟨Subgroup.inclusion hAS a, Subgroup.mem_subgroupOf.2 a.2, rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, Subgroup.mem_subgroupOf.1 hx⟩, rfl⟩
  have hker : f.ker = (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf A := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    have : f a = 1 ↔ LC.stabHom hb hLH (Subgroup.inclusion hAS a) = 1 := by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
    rw [this, ← MonoidHom.mem_ker, LC.stabHom_ker hb hLH, Subgroup.mem_subgroupOf]
    rfl
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

include hb hLH in
/-- The image of a quasisimple-modulo-`Ker_s` normal subgroup of the stabiliser is a
quasisimple normal subgroup of `P_s`, with the same centre. -/
theorem blockImg_props (hS : FlagOut.Spec p d o H) (hs : s < FlagOut.t o)
    {A : Subgroup (GLin (ZMod p) (Vec p d))}
    (hAS : A ≤ stabSub H (FlagOut.U p d o s))
    (hAn : (A.subgroupOf (stabSub H (FlagOut.U p d o s))).Normal)
    (hq : IsQuasisimpleMod A (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    IsLinearlyPrimitiveRel (LC.stabHom hb hLH).range ⊥ ⊤ ∧
    blockImg H o hb hLH A ≤ (LC.stabHom hb hLH).range ∧
    ((blockImg H o hb hLH A).subgroupOf (LC.stabHom hb hLH).range).Normal ∧
    IsQuasisimple (blockImg H o hb hLH A) ∧
    centerCard A (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) =
      Nat.card (Subgroup.center (blockImg H o hb hLH A)) := by
  obtain ⟨-, hN, hqs⟩ := hq
  have e := blockImgEquiv H o hb hLH hAS
  refine ⟨?_, Subgroup.map_le_range _ _, ⟨fun x hx g => ?_⟩, LC.isQuasisimple_of_mulEquiv e hqs,
    ?_⟩
  · obtain ⟨hi, ha⟩ := blockIdx_getD o s hs
    exact LC.blockHom_primitive _ _ _ _ (hS.primitive _ hi _ ha)
  · rw [Subgroup.mem_subgroupOf] at hx ⊢
    obtain ⟨y, hy⟩ := g.2
    obtain ⟨a, ha, hax⟩ := hx
    refine ⟨y * a * y⁻¹, hAn.conj_mem a ha y, ?_⟩
    rw [map_mul, map_mul, map_inv, hax, hy]
    simp
  · unfold centerCard
    rw [dite_eq_left_of_eq_true (eq_true hN)]
    exact Nat.card_congr (Subgroup.centerCongr e).toEquiv

/-- The image of `A` has the index of `A` (`Ker_s ≤ A ≤ Stab_s`). -/
theorem blockImg_relIndex {A : Subgroup (GLin (ZMod p) (Vec p d))}
    (hKA : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤ A)
    (hAS : A ≤ stabSub H (FlagOut.U p d o s)) :
    (blockImg H o hb hLH A).relIndex (LC.stabHom hb hLH).range =
      A.relIndex (stabSub H (FlagOut.U p d o s)) := by
  have he : LC.spre (LC.stabHom hb hLH) (blockImg H o hb hLH A) = A := by
    ext x
    rw [LC.mem_spre]
    constructor
    · rintro ⟨hx, hψ⟩
      have hle := eq_of_blockImg_eq H o hb hLH hKA (A := LC.spre (LC.stabHom hb hLH)
        (blockImg H o hb hLH A)) LC.spre_le (fun y hy => by
          obtain ⟨z, hz, rfl⟩ := hy
          have hz' : (z : GLin (ZMod p) (Vec p d)) ∈
              LC.spre (LC.stabHom hb hLH) (blockImg H o hb hLH A) := hz
          obtain ⟨_, hz2⟩ := LC.mem_spre.1 hz'
          exact hz2)
      exact hle (LC.mem_spre.2 ⟨hx, hψ⟩)
    · intro hx
      exact ⟨hAS hx, ⟨⟨x, hAS hx⟩, Subgroup.mem_subgroupOf.2 hx, rfl⟩⟩
  rw [← LC.spre_relIndex, he]

end BlockGroup

/-! ### Conjugate blocks -/

section Conj

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}

theorem conj_mem_stab {g x : GLin (ZMod p) (Vec p d)} (hg : g ∈ H)
    {U U' : Submodule (ZMod p) (Vec p d)} (hU : U'.map (g : Vec p d →ₗ[ZMod p] Vec p d) = U)
    (hx : x ∈ stabSub H U') : g * x * g⁻¹ ∈ stabSub H U := by
  refine ⟨H.mul_mem (H.mul_mem hg hx.1) (H.inv_mem hg), ?_⟩
  have hU' : U.map ((g⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = U' := by
    rw [← hU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
  rw [map_mul_eq, map_mul_eq, hU', hx.2, hU]

theorem conj_mem_blockKer {g x : GLin (ZMod p) (Vec p d)} (hg : g ∈ H)
    {L U U' : Submodule (ZMod p) (Vec p d)} (hU : U'.map (g : Vec p d →ₗ[ZMod p] Vec p d) = U)
    (hL : L.map (g : Vec p d →ₗ[ZMod p] Vec p d) = L) (hx : x ∈ blockKer H L U') :
    g * x * g⁻¹ ∈ blockKer H L U := by
  have hst := conj_mem_stab hg hU ⟨hx.1, hx.2.1⟩
  refine ⟨hst.1, hst.2, ?_, fun u hu => ?_⟩
  · rw [map_mul_eq, map_mul_eq, map_inv_eq hL, hx.2.2.1, hL]
  · have hU' : U.map ((g⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = U' := by
      rw [← hU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
    have hu' : ((g⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) u ∈ U' :=
      hU' ▸ Submodule.mem_map_of_mem hu
    have h1 := hx.2.2.2 _ hu'
    have h2 : (g : Vec p d →ₗ[ZMod p] Vec p d) ((x : Vec p d →ₗ[ZMod p] Vec p d)
        (((g⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) u) -
          ((g⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) u) ∈ L := by
      rw [← hL]; exact Submodule.mem_map_of_mem h1
    rw [map_sub, glin_apply_inv_apply] at h2
    rw [glin_mul_apply, glin_mul_apply]
    exact h2

/-- Transport of `IsQuasisimpleMod` along an automorphism. -/
theorem isQuasisimpleMod_map {G : Type*} [Group G] (e : G ≃* G) {A K : Subgroup G}
    (h : IsQuasisimpleMod A K) :
    IsQuasisimpleMod (A.map e.toMonoidHom) (K.map e.toMonoidHom) := by
  obtain ⟨hKA, hN, hq⟩ := h
  let eA : A ≃* A.map e.toMonoidHom := Subgroup.equivMapOfInjective A e.toMonoidHom e.injective
  have hmap : (K.subgroupOf A).map (eA : A →* A.map e.toMonoidHom) =
      (K.map e.toMonoidHom).subgroupOf (A.map e.toMonoidHom) := by
    ext ⟨y, hy⟩
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hx' : (x : G) ∈ K := hx
      have : y = e x := (congrArg Subtype.val hxy).symm
      show y ∈ _
      rw [this]; exact ⟨x, hx', rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hKA hx⟩, Subgroup.mem_subgroupOf.2 hx, rfl⟩
  have hN' : ((K.map e.toMonoidHom).subgroupOf (A.map e.toMonoidHom)).Normal := by
    rw [← hmap]; exact hN.map _ eA.surjective
  refine ⟨Subgroup.map_mono hKA, hN', ?_⟩
  exact LC.isQuasisimple_of_mulEquiv (QuotientGroup.congr _ _ eA hmap) hq

theorem relIndex_map_equiv {G : Type*} [Group G] [Finite G] (e : G ≃* G) {X Y : Subgroup G}
    (hXY : X ≤ Y) : (X.map e.toMonoidHom).relIndex (Y.map e.toMonoidHom) = X.relIndex Y := by
  have h1 := Subgroup.relIndex_mul_card X Y
  have h2 := Subgroup.relIndex_mul_card (X.map e.toMonoidHom) (Y.map e.toMonoidHom)
  rw [inf_eq_left.2 hXY] at h1
  rw [inf_eq_left.2 (Subgroup.map_mono hXY), Subgroup.card_map_of_injective e.injective,
    Subgroup.card_map_of_injective e.injective, ← h1] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h2

end Conj

/-! ### Conjugation permutes the local components -/

section ConjLocal

variable {p d : ℕ} [Fact p.Prime] (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut)

/-- An element of `H` maps each block onto a block of the same flag factor. -/
theorem exists_conj_block (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {s : ℕ} (hs : s < FlagOut.t o) :
    ∃ s' < FlagOut.t o, (FlagOut.U p d o s').map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.U p d o s ∧ FlagOut.L p d o s' = FlagOut.L p d o s := by
  obtain ⟨hi, ha⟩ := blockIdx_getD o s hs
  obtain ⟨b, hb⟩ := hS.permuted _ hi h⁻¹ (H.inv_mem hh) ⟨_, ha⟩
  obtain ⟨s', hs', hs'i⟩ := exists_blockIdx o hi b.2
  refine ⟨s', hs', ?_, ?_⟩
  · rw [U_eq_of_idx o hs'i]
    have hb' : (FlagOut.U p d o s).map ((h⁻¹ : GLin (ZMod p) (Vec p d)) :
        Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.block p d o _ b := hb
    rw [← hb', ← map_mul_eq, mul_inv_cancel, map_one_eq]
  · rw [L_eq_of_idx o hs'i]
    rfl

/-- **The local components are permuted by `H`** (`app:matrix-links`, `matrix:local-structural-input-its-construction`): if `h ∈ H`
maps the block `s'` onto the block `s`, then `h Ŝ_{s'} h⁻¹ ≤ Ŝ_s`. The conjugate of `Ŝ_{s'}` is a
normal subgroup of `Stab_H(U_s)`, quasisimple modulo `Ker_s` with index at most `p^{5 d_s}`;
its image in `P_s` has central quotient larger than `p^{5 d_s}` (`|P_s| > p^{c₀ d_s}`,
`|Z| < p^{d_s}` by `app_matrix_homogeneous_center`, `c₀ ≥ 11`), so it is the image of `Ŝ_s` by
uniqueness of the large component (`LC.comp_eq_of_big`). -/
theorem conj_localS_le (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 11 ≤ c₀)
    (loc : List LocalOut) (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H) {s s' : ℕ} (hs : s < FlagOut.t o)
    (hs' : s' < FlagOut.t o)
    (hU : (FlagOut.U p d o s').map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s)
    (hLs : FlagOut.L p d o s' = FlagOut.L p d o s) {x : GLin (ZMod p) (Vec p d)}
    (hx : x ∈ localS H o loc s') : h * x * h⁻¹ ∈ localS H o loc s := by
  classical
  have : Finite (Module.End (ZMod p) (Vec p d)) := Module.finite_of_finite (ZMod p)
  have : Finite (GLin (ZMod p) (Vec p d)) := Finite.of_injective _ Units.val_injective
  have : ∀ n, Finite (GLin (ZMod p) (Vec p n)) := fun n =>
    have : Finite (Module.End (ZMod p) (Vec p n)) := Module.finite_of_finite (ZMod p)
    Finite.of_injective _ Units.val_injective
  have hLH : ∀ g ∈ H, (FlagOut.L p d o s).map (g : Vec p d →ₗ[ZMod p] Vec p d) = (FlagOut.L p d o s) := flag_L_map H o hS s hs
  have hUinv : (FlagOut.U p d o s).map ((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = (FlagOut.U p d o s') := by
    rw [← hU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
  let c := (MulAut.conj h).toMonoidHom
  have hc : ∀ y, c y = h * y * h⁻¹ := fun y => rfl
  have hcinv : ∀ y, c (h⁻¹ * y * h) = y := fun y => by rw [hc]; group
  have hKs' : blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s') = blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s') := by rw [hLs]
  -- conjugation carries the block kernel and the stabiliser of `s'` onto those of `s`
  have hKmap : (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s')).map c = blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact conj_mem_blockKer hh hU (hLH h hh) hy
    · intro k hk
      have := conj_mem_blockKer (H.inv_mem hh) hUinv (hLH _ (H.inv_mem hh)) hk
      rw [inv_inv] at this
      exact ⟨_, this, hcinv k⟩
  have hStmap : (stabSub H (FlagOut.U p d o s')).map c = stabSub H (FlagOut.U p d o s) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact conj_mem_stab hh hU hy
    · intro k hk
      have := conj_mem_stab (H.inv_mem hh) hUinv hk
      rw [inv_inv] at this
      exact ⟨_, this, hcinv k⟩
  have hLK := localS_blockKer H o hS c₀ loc s hs (hloc s hs)
  have hLK' := localS_blockKer H o hS c₀ loc s' hs' (hloc s' hs')
  rw [hKs'] at hLK'
  -- the block group orders and dimensions agree
  have hdim : FlagOut.dim p d o s' = FlagOut.dim p d o s := by
    show Module.finrank (ZMod p) (FlagOut.U p d o s') - Module.finrank (ZMod p) (FlagOut.L p d o s') =
      Module.finrank (ZMod p) (FlagOut.U p d o s) - Module.finrank (ZMod p) (FlagOut.L p d o s)
    rw [hLs, ← hU]
    have hinj : Function.Injective (h : Vec p d →ₗ[ZMod p] Vec p d) := fun a b hab => by
      have := congrArg (((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)) hab
      rwa [glin_inv_apply_apply, glin_inv_apply_apply] at this
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (FlagOut.U p d o s'))]
  have hord : (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex (stabSub H (FlagOut.U p d o s)) =
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s')).relIndex (stabSub H (FlagOut.U p d o s')) := by
    rw [← hKmap, ← hStmap]
    exact relIndex_map_equiv (MulAut.conj h) (fun y hy => ⟨hy.1, hy.2.1⟩)
  have hbdd : IsBoundedBlock H o c₀ s ↔ IsBoundedBlock H o c₀ s' := by
    unfold IsBoundedBlock
    rw [hdim, hLs]
    exact hord ▸ Iff.rfl
  have hl' := hloc s' hs'
  cases hcase' : loc.getD s' none with
  | none =>
    have hx' : x ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s') := by
      have : localS H o loc s' = blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s') := by
        unfold localS; rw [hcase']
      rw [this, hKs'] at hx
      exact hx
    have := conj_mem_blockKer hh hU (hLH h hh) hx'
    exact hLK.1 this
  | some sw' =>
    obtain ⟨sg', w'⟩ := sw'
    rw [hcase'] at hl'
    obtain ⟨hnb', -, -, hSn', hidx', hSq', -⟩ := hl'
    have hL'raw : localS H o loc s' = matGroup p d sg' ⊔
        blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s') := by
      unfold localS; rw [hcase']
    have hSn'' : ((localS H o loc s').subgroupOf (stabSub H (FlagOut.U p d o s'))).Normal := by
      rw [hL'raw]; exact hSn'
    have hSq'' : IsQuasisimpleMod (localS H o loc s')
        (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s')) := by
      rw [hL'raw, ← hKs']; exact hSq'
    have hidx'' : (localS H o loc s').relIndex (stabSub H (FlagOut.U p d o s')) ≤
        p ^ (5 * FlagOut.dim p d o s') := by
      rw [hL'raw]; exact hidx'
    have hL' : localS H o loc s' = matGroup p d sg' ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s') := by
      unfold localS; rw [hcase', hKs']
    have hl := hloc s hs
    cases hcase : loc.getD s none with
    | none =>
      rw [hcase] at hl
      exact absurd (hbdd.1 hl) hnb'
    | some sw =>
      obtain ⟨sg, w⟩ := sw
      rw [hcase] at hl
      obtain ⟨hnb, -, -, hSn, hidx, hSq, -⟩ := hl
      have hLs_eq : localS H o loc s = matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
        unfold localS; rw [hcase]
      -- the conjugate `A` of `Ŝ_{s'}`
      set A := (localS H o loc s').map c with hAdef
      have hKA : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤ A := by rw [← hKmap]; exact Subgroup.map_mono hLK'.1
      have hAS : A ≤ stabSub H (FlagOut.U p d o s) := by rw [← hStmap]; exact Subgroup.map_mono hLK'.2.1
      have hAn : (A.subgroupOf (stabSub H (FlagOut.U p d o s))).Normal := by
        refine ⟨fun a ha y => ?_⟩
        rw [Subgroup.mem_subgroupOf] at ha ⊢
        obtain ⟨z, hz, hza⟩ := ha
        have hy' : h⁻¹ * (y : GLin (ZMod p) (Vec p d)) * h ∈ stabSub H (FlagOut.U p d o s') := by
          have := conj_mem_stab (H.inv_mem hh) hUinv y.2
          rwa [inv_inv] at this
        have hn := (normalizes_of_subgroupOf hLK'.2.1 hSn'') _ hy' z hz
        refine ⟨_, hn, ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [← hza, hc, hc]
        group
      have hAq : IsQuasisimpleMod A (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) := by
        rw [← hKmap]
        exact isQuasisimpleMod_map (MulAut.conj h) hSq''
      have hAidx : A.relIndex (stabSub H (FlagOut.U p d o s)) ≤ p ^ (5 * FlagOut.dim p d o s) := by
        rw [← hStmap, relIndex_map_equiv (MulAut.conj h) hLK'.2.1, ← hdim]
        exact hidx''
      -- the block group of `s`
      obtain ⟨bas, hb⟩ := exists_basOK_block H o hS hs
      obtain ⟨hprim, hle1, hn1, hq1, -⟩ := blockImg_props H o hb hLH hS hs
        (A := localS H o loc s) hLK.2.1 (hLs_eq ▸ hSn) (hLs_eq ▸ hSq)
      obtain ⟨-, hle2, hn2, hq2, -⟩ := blockImg_props H o hb hLH hS hs hAS hAn hAq
      have hidx1 : (blockImg H o hb hLH (localS H o loc s)).relIndex (LC.stabHom hb hLH).range ≤
          p ^ (5 * FlagOut.dim p d o s) := by
        have he := blockImg_relIndex H o hb hLH hLK.1 hLK.2.1
        have hi : (localS H o loc s).relIndex (stabSub H (FlagOut.U p d o s)) ≤
            p ^ (5 * FlagOut.dim p d o s) := by rw [hLs_eq]; exact hidx
        exact he.le.trans hi
      -- the conjugate component is large
      have hbig : p ^ (5 * FlagOut.dim p d o s) < Nat.card (blockImg H o hb hLH A ⧸
          Subgroup.center (blockImg H o hb hLH A)) := by
        have hP : p ^ (c₀ * (FlagOut.dim p d o s)) < Nat.card (LC.stabHom hb hLH).range := by
          rw [LC.card_stabHom_range hb hLH]
          exact lt_of_not_ge hnb
        have hCP := Subgroup.relIndex_mul_card (blockImg H o hb hLH A) (LC.stabHom hb hLH).range
        rw [inf_eq_left.2 hle2] at hCP
        have hCidx : (blockImg H o hb hLH A).relIndex (LC.stabHom hb hLH).range ≤ p ^ (5 * (FlagOut.dim p d o s)) := by
          rw [blockImg_relIndex H o hb hLH hKA hAS]; exact hAidx
        have hZ := app_matrix_homogeneous_center (LC.stabHom hb hLH).range hprim (blockImg H o hb hLH A) hle2 hn2 hq2
        rw [Module.finrank_fin_fun] at hZ
        have hCZ := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (blockImg H o hb hLH A))
        have hpos : 0 < p := (Fact.out : p.Prime).pos
        have h1 : Nat.card (LC.stabHom hb hLH).range < Nat.card ((blockImg H o hb hLH A) ⧸ Subgroup.center (blockImg H o hb hLH A)) * p ^ (FlagOut.dim p d o s) * p ^ (5 * (FlagOut.dim p d o s)) := by
          rw [← hCP, mul_comm, hCZ]
          calc Nat.card ((blockImg H o hb hLH A) ⧸ Subgroup.center (blockImg H o hb hLH A)) * Nat.card (Subgroup.center (blockImg H o hb hLH A)) * (blockImg H o hb hLH A).relIndex (LC.stabHom hb hLH).range
              ≤ Nat.card ((blockImg H o hb hLH A) ⧸ Subgroup.center (blockImg H o hb hLH A)) * Nat.card (Subgroup.center (blockImg H o hb hLH A)) * p ^ (5 * (FlagOut.dim p d o s)) :=
                Nat.mul_le_mul_left _ hCidx
            _ < Nat.card ((blockImg H o hb hLH A) ⧸ Subgroup.center (blockImg H o hb hLH A)) * p ^ (FlagOut.dim p d o s) * p ^ (5 * (FlagOut.dim p d o s)) := by
                apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos hpos)
                exact Nat.mul_lt_mul_of_pos_left hZ Nat.card_pos
        have h2 : p ^ (5 * (FlagOut.dim p d o s)) * (p ^ (FlagOut.dim p d o s) * p ^ (5 * (FlagOut.dim p d o s))) ≤ p ^ (c₀ * (FlagOut.dim p d o s)) := by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right hpos (by nlinarith)
        have h3 : p ^ (5 * (FlagOut.dim p d o s)) * (p ^ (FlagOut.dim p d o s) *
            p ^ (5 * (FlagOut.dim p d o s))) <
            Nat.card ((blockImg H o hb hLH A) ⧸ Subgroup.center (blockImg H o hb hLH A)) *
              (p ^ (FlagOut.dim p d o s) * p ^ (5 * (FlagOut.dim p d o s))) :=
          lt_of_le_of_lt h2 (hP.trans (h1.trans_eq (mul_assoc _ _ _)))
        exact Nat.lt_of_mul_lt_mul_right h3
      have heq := LC.comp_eq_of_big hle1 hle2 hn1 hq1 hq2 hn2.isSubnormal hidx1 hbig
      have hAle : A ≤ localS H o loc s :=
        eq_of_blockImg_eq H o hb hLH hLK.1 hAS heq.le
      exact hAle ⟨x, hx, rfl⟩

end ConjLocal

end LCLinks

section LinksSteps

variable {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut)

/-- The block dimensions add up to `d` (`app:matrix-links`: `Σ_i d_i = d`).

Proof: each flag factor is the direct sum of its blocks, and the flag runs from `0` to
`F_p^d`; the dimensions telescope. -/
theorem flag_dim_sum [Fact p.Prime] (hS : FlagOut.Spec p d o H) :
    ∑ s : Fin (FlagOut.t o), FlagOut.dim p d o s = d := by
  let F : ℕ → ℕ := fun i => Module.finrank (ZMod p) (FlagOut.flag p d o i)
  let g : ℕ × ℕ → ℕ := fun q =>
    Module.finrank (ZMod p) (FlagOut.block p d o q.1 q.2) - F q.1
  have h1 : ∀ s : Fin (FlagOut.t o), FlagOut.dim p d o s =
      g ((FlagOut.blockIdx o)[s.1]'s.2) := by
    intro s
    unfold FlagOut.dim FlagOut.U FlagOut.L
    rw [List.getD_eq_getElem _ _ s.2]
  rw [Finset.sum_congr rfl fun s _ => h1 s]
  have h2 : ∑ s : Fin (FlagOut.t o), g ((FlagOut.blockIdx o)[s.1]'s.2) =
      ((FlagOut.blockIdx o).map g).sum :=
    Fin.sum_univ_fun_getElem (FlagOut.blockIdx o) g
  rw [h2]
  have h3 : ((FlagOut.blockIdx o).map g).sum =
      ((List.range (FlagOut.len o)).map fun i => F (i + 1) - F i).sum := by
    unfold FlagOut.blockIdx
    rw [List.map_flatMap, LCLinks.sum_flatMap]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.map_map, LCLinks.sum_list_range]
    have := LCLinks.decomp_finrank (hS.decomp i (List.mem_range.1 hi))
    rw [Fin.sum_univ_eq_sum_range (fun a => Module.finrank (ZMod p) (FlagOut.block p d o i a) -
      F i)] at this
    exact this
  rw [h3, LCLinks.sum_list_range, LCLinks.sum_range_tsub_of_le F _ fun i hi =>
    Submodule.finrank_mono (hS.isFlag.irreducible i hi).1.le]
  have h0 : F 0 = 0 := by simp only [F, FlagOut.flag]; exact finrank_bot _ _
  have hl : F (FlagOut.len o) = d := by
    simp only [F]
    rw [hS.isFlag.top, finrank_top, Module.finrank_fin_fun]
  omega

/-- The action of `N_blk` on the blocks is faithful modulo `O_p(H)` (`thm:group-1`): an
element of `N_blk` acting trivially on every block acts trivially on the graded space, so lies
in `O_p(H)`.

Proof: each flag factor is the direct sum of its blocks (`FlagOut.Spec.decomp`), so `g` acts
trivially on the graded space and lies in the kernel of the graded action, `O_p(H)`. -/
theorem flag_faithful [Fact p.Prime] (hS : FlagOut.Spec p d o H) (g : GLin (ZMod p) (Vec p d))
    (hg : g ∈ nblk p d H o)
    (hk : ∀ s < FlagOut.t o, g ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) :
    g ∈ opc H := by
  rcases Nat.eq_zero_or_pos (FlagOut.t o) with ht | ht
  · have hd : d = 0 := by
      rw [← flag_dim_sum H o hS]
      have : IsEmpty (Fin (FlagOut.t o)) := by rw [ht]; infer_instance
      simp
    subst hd
    have : g = 1 := Units.ext (LinearMap.ext fun v => Subsingleton.elim _ _)
    rw [this]; exact (opc H).one_mem
  · have hgH : g ∈ H := ((iInf_le (fun s : Fin (FlagOut.t o) => stabSub H (FlagOut.U p d o s))
      ⟨0, ht⟩ : nblk p d H o ≤ _) hg).1
    have hgr : (⟨g, hgH⟩ : H) ∈ gradedKer H (FlagOut.len o) (FlagOut.flag p d o) := by
      intro i hi v hv
      let W : Submodule (ZMod p) (Vec p d) :=
        (FlagOut.flag p d o i).comap ((g : Module.End (ZMod p) (Vec p d)) - 1)
      have hW : ∀ u, u ∈ W ↔ (g : Vec p d →ₗ[ZMod p] Vec p d) u - u ∈ FlagOut.flag p d o i :=
        fun u => by
          simp only [W, Submodule.mem_comap, LinearMap.sub_apply, one_apply_eq_self]
      have hF : FlagOut.flag p d o (i + 1) ≤ W := by
        rw [← (hS.decomp i hi).2.1]
        refine sup_le (fun u hu => (hW u).2 ?_) (iSup_le fun a => fun u hu => (hW u).2 ?_)
        · exact (FlagOut.flag p d o i).sub_mem (hS.isFlag.invariant i hi.le g hgH u hu) hu
        · obtain ⟨s, hs, hsi⟩ := LCLinks.exists_blockIdx o hi a.2
          have hk' := (hk s hs).2.2.2 u (by rw [LCLinks.U_eq_of_idx o hsi]; exact hu)
          rwa [LCLinks.L_eq_of_idx o hsi] at hk'
      exact (hW v).1 (hF hv)
    rw [hS.kernel] at hgr
    exact ⟨⟨g, hgH⟩, hgr, rfl⟩

/-- **`app:matrix-links`**, normality of `M_blk` (`app:matrix-links`): "the conjugation-invariant
choice of the local components makes `M_blk ⊴ G`". An element of `H` maps each block to a block
of the same flag factor; it carries the large local component of one block to a normal
quasisimple subgroup of the other's stabiliser image, of the same index. Its central quotient
has order above `p^{5 d_s}` (`|P_s| > p^{c₀ d_s}`, `[P_s : S_s] ≤ p^{5 d_s}`, and
`|Z(S_s)| < p^{d_s}` from `app_matrix_homogeneous_center`), so it is the large component
(`LC.comp_eq_of_big`, through `large_component_le`, `matrix:local-structural-input-its-construction`) once `c₀ ≥ 11`. -/
theorem links_mblk_normal [Fact p.Prime] (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 11 ≤ c₀)
    (loc : List LocalOut) (hlen : loc.length = FlagOut.t o)
    (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none)) :
    ∀ h ∈ H, ∀ m ∈ mblk H o loc, h * m * h⁻¹ ∈ mblk H o loc := by
  -- the length of `loc` is not needed: blocks beyond it carry the trivial component
  have _ := hlen
  intro h hh m hm
  obtain ⟨hmn, hml⟩ := Subgroup.mem_inf.1 hm
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun s => ?_, Subgroup.mem_iInf.2 fun s => ?_⟩
  · obtain ⟨s', hs', hU, -⟩ := LCLinks.exists_conj_block H o hS hh s.2
    exact LCLinks.conj_mem_stab hh hU (Subgroup.mem_iInf.1 hmn ⟨s', hs'⟩)
  · obtain ⟨s', hs', hU, hLs⟩ := LCLinks.exists_conj_block H o hS hh s.2
    exact LCLinks.conj_localS_le H o hS hc₀ loc hloc hh s.2 hs' hU hLs
      (Subgroup.mem_iInf.1 hml ⟨s', hs'⟩)

/-- **`app:matrix-links`**, the index of `M_blk` (`app:matrix-links`): `[N_blk : M_blk] ≤
∏_s |B_s| ≤ p^{c₀ d}`, where `|B_s| = [P_s : S_s] ≤ p^{5 d_s}` for an unbounded block and
`|B_s| = |P_s| ≤ p^{c₀ d_s}` for a bounded one (`c₀ ≥ 5`).

Proof: a fibre map from `N_blk/M_blk` to `∏_s P_s/S_s`, and `flag_dim_sum`. -/
theorem links_mblk_index [Fact p.Prime] (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 5 ≤ c₀)
    (loc : List LocalOut) (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none)) :
    (mblk H o loc).relIndex (nblk p d H o) ≤ p ^ (c₀ * d) := by
  classical
  have : Finite (Module.End (ZMod p) (Vec p d)) := Module.finite_of_finite (ZMod p)
  have : Finite (GLin (ZMod p) (Vec p d)) := Finite.of_injective _ Units.val_injective
  let St : Fin (FlagOut.t o) → Subgroup (GLin (ZMod p) (Vec p d)) :=
    fun s => stabSub H (FlagOut.U p d o s)
  let S : Fin (FlagOut.t o) → Subgroup (GLin (ZMod p) (Vec p d)) := fun s => localS H o loc s
  let Y := ∀ s, St s ⧸ (S s).subgroupOf (St s)
  let f : GLin (ZMod p) (Vec p d) → Y := fun x s =>
    if h : x ∈ St s then QuotientGroup.mk ⟨x, h⟩ else QuotientGroup.mk 1
  have hnSt : ∀ s, nblk p d H o ≤ St s := fun s => iInf_le (fun s => St s) s
  have hfib := relIndex_le_of_fiber (A := nblk p d H o) (B := mblk H o loc) f
    (fun x hx y hy hxy => by
      refine ⟨(nblk p d H o).mul_mem ((nblk p d H o).inv_mem hx) hy, ?_⟩
      refine Subgroup.mem_iInf.2 fun s => ?_
      have h1 := congrFun hxy s
      simp only [f, dite_eq_left_of_eq_true (eq_true (hnSt s hx)),
        dite_eq_left_of_eq_true (eq_true (hnSt s hy))] at h1
      have h2 := (QuotientGroup.eq).1 h1
      rw [Subgroup.mem_subgroupOf] at h2
      simpa using h2)
  refine hfib.trans ?_
  rw [Nat.card_pi]
  have hb : ∀ s : Fin (FlagOut.t o), Nat.card (St s ⧸ (S s).subgroupOf (St s)) ≤
      p ^ (c₀ * FlagOut.dim p d o s) := by
    intro s
    have hl := hloc s s.2
    show (S s).relIndex (St s) ≤ _
    simp only [S, localS]
    revert hl
    cases loc.getD (↑s) none with
    | none => intro hl; exact hl
    | some sw =>
      intro hl
      refine hl.2.2.2.2.1.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_)
      exact Nat.mul_le_mul_right _ hc₀
  calc ∏ s, Nat.card (St s ⧸ (S s).subgroupOf (St s)) ≤
        ∏ s : Fin (FlagOut.t o), p ^ (c₀ * FlagOut.dim p d o s) := Finset.prod_le_prod fun s _ => hb s
    _ = p ^ (c₀ * d) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, flag_dim_sum H o hS]

/-- **`app:matrix-links`**, the centres of the local components (`app:matrix-links`:
`|Z(S_i)| ≤ p^{d_i}`): `S_s/Ker_s` is a quasisimple normal subgroup of the linearly primitive
block group `P_s`, so its centre has order less than `p^{d_s}` (`app_matrix_homogeneous_center`);
for a bounded block the component is trivial.

Proof: `app_matrix_homogeneous_center`, transported to the block `U_s/L_s` (a basis of `U_s`
modulo `L_s`, and the image of `S_s` in the block group `P_s`). -/
theorem links_center_card [Fact p.Prime] (hS : FlagOut.Spec p d o H) (c₀ : ℕ)
    (loc : List LocalOut) (s : ℕ) (hs : s < FlagOut.t o)
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) :
    centerCard (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) ≤
      p ^ FlagOut.dim p d o s := by
  have hp1 : 1 ≤ p ^ FlagOut.dim p d o s := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hLK := localS_blockKer H o hS c₀ loc s hs hloc
  cases hcase : loc.getD s none with
  | none =>
    have hL : localS H o loc s = blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
      unfold localS; rw [hcase]
    rw [hL]
    unfold centerCard
    split_ifs with hN
    · have hsub : Subsingleton (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ⧸
          (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf
            (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) := ⟨fun a b => by
        induction a using QuotientGroup.induction_on with
        | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          rw [QuotientGroup.eq]
          exact Subgroup.mem_subgroupOf.2 (Subgroup.mul_mem _ (Subgroup.inv_mem _ a.2) b.2)⟩
      exact (Finite.card_le_one_iff_subsingleton.2 inferInstance).trans hp1
    · exact hp1
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    rw [hcase] at hloc
    obtain ⟨-, -, -, hSn, -, hSq, -⟩ := hloc
    have hL : localS H o loc s = matGroup p d sg ⊔
        blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
      unfold localS; rw [hcase]
    obtain ⟨bas, hb⟩ := LCLinks.exists_basOK_block H o hS hs
    have hLH := fun h hh => flag_L_map H o hS s hs h hh
    obtain ⟨hprim, hle, hn, hqs, hcard⟩ := LCLinks.blockImg_props H o hb hLH hS hs
      (A := localS H o loc s) hLK.2.1 (hL ▸ hSn) (hL ▸ hSq)
    rw [hcard]
    have := app_matrix_homogeneous_center _ hprim _ hle hn hqs
    rw [Module.finrank_fin_fun] at this
    exact this.le

end LinksSteps

end GroupIso.MatrixGroup
