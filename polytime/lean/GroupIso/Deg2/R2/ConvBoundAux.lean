import GroupIso.Deg2.R2.ConvLayer
import GroupIso.MatrixGroup.LC.FacBlock

/-!
# The conversion: lemmas on the block images of a layer

Supporting lemmas for `layer_bound` (`Deg2/R2/ConvBound.lean`, `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, `thm:alternating-dominant-actions`).

* `blockIdx_sIdx`: `sIdx o j α` is the index of the block `(j, α)`.
* `relIndex_conj`: conjugate blocks have block images of the same order.
* `relIndex_le_of_deleted`: a block with an equivariant deleted presentation on `a` letters has
  `|P_s| ≤ a! · |im μ|`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.MatrixGroup Matrix

/-! ### The index of a block -/

/-- The blocks `(i, a)` of the layer `i`. -/
def blkRow (o : FlagOut) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range (FlagOut.nblocks o i)).map fun a => (i, a)

theorem blockIdx_eq (o : FlagOut) :
    FlagOut.blockIdx o = (List.range (FlagOut.len o)).flatMap (blkRow o) := rfl

theorem blockIdx_sIdx (o : FlagOut) {j α : ℕ} (hj : j < FlagOut.len o)
    (hα : α < FlagOut.nblocks o j) :
    sIdx o j α < FlagOut.t o ∧ (FlagOut.blockIdx o).getD (sIdx o j α) (0, 0) = (j, α) := by
  obtain ⟨k, hk⟩ : ∃ k, FlagOut.len o = j + 1 + k := ⟨FlagOut.len o - j - 1, by omega⟩
  have hsplit : FlagOut.blockIdx o = (List.range j).flatMap (blkRow o) ++
      (blkRow o j ++ ((List.range k).map (j + 1 + ·)).flatMap (blkRow o)) := by
    rw [blockIdx_eq, hk, List.range_add, List.range_succ, List.flatMap_append,
      List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hrow : ∀ i, (blkRow o i).length = FlagOut.nblocks o i := fun i => by simp [blkRow]
  have hlen : ((List.range j).flatMap (blkRow o)).length =
      ((List.range j).map (FlagOut.nblocks o)).sum := by
    rw [List.length_flatMap]
    simp [hrow]
  have hlt : sIdx o j α < (FlagOut.blockIdx o).length := by
    rw [hsplit, List.length_append, List.length_append, hlen, hrow]
    unfold sIdx
    omega
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [hsplit]
  rw [List.getElem_append_right (by rw [hlen]; unfold sIdx; omega)]
  rw [List.getElem_append_left (by rw [hlen, hrow]; unfold sIdx; omega)]
  simp only [blkRow, List.getElem_map, List.getElem_range, hlen]
  unfold sIdx
  congr 1
  omega

/-! ### Conjugate blocks -/

section Conj

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}

/-- **Conjugate blocks have block images of the same order.** -/
theorem relIndex_conj {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {L U U' : Submodule (ZMod p) (Vec p d)} (hU : U'.map (h : Vec p d →ₗ[ZMod p] Vec p d) = U)
    (hL : L.map (h : Vec p d →ₗ[ZMod p] Vec p d) = L) :
    (blockKer H L U).relIndex (stabSub H U) = (blockKer H L U').relIndex (stabSub H U') := by
  have : Finite (Module.End (ZMod p) (Vec p d)) := Module.finite_of_finite (ZMod p)
  have : Finite (GLin (ZMod p) (Vec p d)) := Finite.of_injective _ Units.val_injective
  set e : GLin (ZMod p) (Vec p d) ≃* GLin (ZMod p) (Vec p d) := MulAut.conj h
  have hU' : U.map ((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = U' := by
    rw [← hU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
  have hL' : L.map ((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = L :=
    map_inv_eq hL
  have hS : (stabSub H U').map e.toMonoidHom = stabSub H U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact LCLinks.conj_mem_stab hh hU hy
    · intro hx
      refine ⟨h⁻¹ * x * h⁻¹⁻¹, ?_, ?_⟩
      · exact LCLinks.conj_mem_stab (H.inv_mem hh) hU' hx
      · show h * (h⁻¹ * x * h⁻¹⁻¹) * h⁻¹ = x
        group
  have hK : (blockKer H L U').map e.toMonoidHom = blockKer H L U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact LCLinks.conj_mem_blockKer hh hU hL hy
    · intro hx
      refine ⟨h⁻¹ * x * h⁻¹⁻¹, ?_, ?_⟩
      · exact LCLinks.conj_mem_blockKer (H.inv_mem hh) hU' hL' hx
      · show h * (h⁻¹ * x * h⁻¹⁻¹) * h⁻¹ = x
        group
  rw [← hS, ← hK]
  exact LCLinks.relIndex_map_equiv e (fun x hx => ⟨hx.1, hx.2.1⟩)

end Conj

/-! ### Blocks with a deleted presentation -/

section Deleted

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}

/-- **A block with an equivariant deleted presentation** on `a` letters has
`|P_s| ≤ a! · |im μ|`: the kernel of `h ↦ (π_h, μ_h)` acts trivially on the block. -/
theorem relIndex_le_of_deleted {L U : Submodule (ZMod p) (Vec p d)}
    (hLH : ∀ h ∈ H, L.map (h : Vec p d →ₗ[ZMod p] Vec p d) = L) {a m : ℕ}
    {ε : Tens p a m →ₗ[ZMod p] Vec p d} {π : stabSub H U →* Equiv.Perm (Fin a)}
    {μ : stabSub H U →* Matrix (Fin m) (Fin m) (ZMod p)}
    (hD : DeletedPresentation L U (stabSub H U) a m ε π μ) :
    (blockKer H L U).relIndex (stabSub H U) ≤ a.factorial * Nat.card (MonoidHom.mrange μ) := by
  classical
  have : Finite (Module.End (ZMod p) (Vec p d)) := Module.finite_of_finite (ZMod p)
  have : Finite (GLin (ZMod p) (Vec p d)) := Finite.of_injective _ Units.val_injective
  set φ := π.prod μ.toHomUnits
  have hker : φ.ker ≤ (blockKer H L U).subgroupOf (stabSub H U) := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one] at hx
    have hπ : π x = 1 := hx.1
    have hμ : μ x = 1 := by
      have := congrArg Units.val hx.2
      simpa using this
    rw [Subgroup.mem_subgroupOf]
    refine ⟨x.2.1, x.2.2, hLH _ x.2.1, fun u hu => ?_⟩
    obtain ⟨Y, hY, hYL⟩ := hD.onto u hu
    have h1 := hD.equiv x Y hY
    have hperm : permTens (π x) (μ x) Y = Y := by
      rw [hπ, hμ]
      funext k
      show (1 : Matrix (Fin m) (Fin m) (ZMod p)) *ᵥ Y ((1 : Equiv.Perm (Fin a)).symm k) = Y k
      rw [Matrix.one_mulVec]
      rfl
    rw [hperm] at h1
    have h2 : ((x : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (u - ε Y) ∈ L := by
      rw [← hLH _ x.2.1]; exact Submodule.mem_map_of_mem hYL
    have e : ((x : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) u - u =
        (((x : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (u - ε Y) - (u - ε Y)) +
          (((x : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (ε Y) - ε Y) := by
      rw [map_sub]; abel
    rw [e]
    exact L.add_mem (L.sub_mem h2 hYL) h1
  have h1 : (blockKer H L U).relIndex (stabSub H U) ≤ φ.ker.index :=
    Subgroup.index_antitone hker
  rw [Subgroup.index_ker] at h1
  refine h1.trans ?_
  have hle : φ.range ≤ π.range.prod μ.toHomUnits.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
  calc Nat.card φ.range ≤ Nat.card (π.range.prod μ.toHomUnits.range) :=
        Subgroup.card_le_of_le hle
    _ = Nat.card π.range * Nat.card μ.toHomUnits.range := by
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
    _ ≤ a.factorial * Nat.card (MonoidHom.mrange μ) := by
        refine Nat.mul_le_mul ?_ ?_
        · calc Nat.card π.range ≤ Nat.card (Equiv.Perm (Fin a)) := Subgroup.card_le_card_group _
            _ = a.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
        · refine Nat.card_le_card_of_injective
            (fun u : μ.toHomUnits.range => (⟨(u : (Matrix (Fin m) (Fin m) (ZMod p))ˣ).val,
              by obtain ⟨x, hx⟩ := u.2; exact ⟨x, by rw [← hx]; rfl⟩⟩ : MonoidHom.mrange μ))
            fun u v huv => ?_
          exact Subtype.ext (Units.ext (congrArg Subtype.val huv))

end Deleted

end GroupIso.Deg2.W3Convert
