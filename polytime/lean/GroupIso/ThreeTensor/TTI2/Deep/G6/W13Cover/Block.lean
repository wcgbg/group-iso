import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Joint

/-!
# A primitive argument is a single block of the joint flag

Supporting lemma for `GroupIso.W11Deep.g6_cover` (`tensor:pairing-map-its-parameters`). Let `U = ι(F_p^n)` be a
complement of `V_j` in `V_{j+1}` for a layer of the flag of `thm:group-1` of a matrix group `G`
(`thm:group-1`), and let `G` act on `F_p^n` compatibly with `ι`. The blocks of the layer
cut out a decomposition of `F_p^n` permuted by `G`; if `F_p^n` has no permuted decomposition into
at least two summands (Step G4 does not split, `PrimArg`, `tensor:G7`), the layer has a
single block, `V_{j+1}` itself (`one_block`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W13Cover

open Module
open GroupIso.MatrixGroup

variable {p d n : ℕ} [Fact p.Prime] {G : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **A primitive complement is a single block** (`thm:group-1` with `tensor:G7`). -/
theorem one_block (hS : FlagOut.Spec p d o G) (ι : Vec p n →ₗ[ZMod p] Vec p d)
    (hι : Function.Injective ι) {j : ℕ} (hj : j < FlagOut.len o)
    (hUL : LinearMap.range ι ⊓ FlagOut.flag p d o j = ⊥)
    (hLU : FlagOut.flag p d o j ⊔ LinearMap.range ι = FlagOut.flag p d o (j + 1))
    (act : G → Vec p n →ₗ[ZMod p] Vec p n)
    (hact : ∀ (g : G) v, ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (ι v) =
      ι (act g v))
    (hprim : ∀ (s : ℕ) (W : Fin s → Submodule (ZMod p) (Vec p n)), 2 ≤ s → (∀ i, W i ≠ ⊥) →
      iSupIndep W → ⨆ i, W i = ⊤ → (∀ (g : G) i, ∃ j, (W i).map (act g) = W j) → False) :
    FlagOut.nblocks o j = 1 ∧ FlagOut.block p d o j 0 = FlagOut.flag p d o (j + 1) := by
  classical
  set nb := FlagOut.nblocks o j
  set F := FlagOut.flag p d o
  set Y : Fin nb → Submodule (ZMod p) (Vec p d) := fun a => FlagOut.block p d o j a
  have hdec : IsDecompRel (F j) (F (j + 1)) Y := hS.decomp j hj
  have hperm : IsPermutedBy G Y := hS.permuted j hj
  set W : Fin nb → Submodule (ZMod p) (Vec p n) := fun a => (Y a).comap ι
  have hY : ∀ a, Y a = F j ⊔ (W a).map ι := by
    intro a
    apply le_antisymm
    · intro y hy
      have hy' : y ∈ F j ⊔ LinearMap.range ι := hLU ▸ (hdec.1 a).2 hy
      obtain ⟨l, hl, u, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy'
      refine Submodule.add_mem_sup hl ⟨v, ?_, rfl⟩
      show ι v ∈ Y a
      have := Submodule.sub_mem _ hy ((hdec.1 a).1.le hl)
      rwa [add_sub_cancel_left] at this
    · exact sup_le (hdec.1 a).1.le (Submodule.map_comap_le _ _)
  have hWne : ∀ a, W a ≠ ⊥ := by
    intro a h0
    have := hY a
    rw [h0, Submodule.map_bot, sup_bot_eq] at this
    exact (hdec.1 a).1.ne this.symm
  have hind : iSupIndep W := by
    rw [iSupIndep_def]
    intro a
    rw [Submodule.disjoint_def]
    intro v hva hvb
    have h1 : ι v ∈ F j ⊔ ⨆ (b : Fin nb) (_ : b ≠ a), Y b := by
      refine Submodule.mem_sup_right ?_
      have hm : ι v ∈ (⨆ (b : Fin nb) (_ : b ≠ a), W b).map ι := ⟨v, hvb, rfl⟩
      simp only [Submodule.map_iSup] at hm
      have hle : (⨆ (b : Fin nb) (_ : b ≠ a), (W b).map ι) ≤ ⨆ (b : Fin nb) (_ : b ≠ a), Y b :=
        iSup_mono fun b => iSup_mono fun _ => Submodule.map_comap_le _ _
      exact hle hm
    have h2 : ι v ∈ F j := by
      rw [← hdec.2.2 a]; exact ⟨hva, h1⟩
    have h3 : ι v ∈ LinearMap.range ι ⊓ F j := ⟨LinearMap.mem_range_self _ _, h2⟩
    rw [hUL, Submodule.mem_bot] at h3
    exact hι (h3.trans (map_zero ι).symm)
  have htop : ⨆ a, W a = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : ι v ∈ F j ⊔ (⨆ a, W a).map ι := by
      have h1 : ι v ∈ F (j + 1) := hLU ▸ Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
      rw [← hdec.2.1] at h1
      have hle : F j ⊔ ⨆ a, Y a ≤ F j ⊔ (⨆ a, W a).map ι := by
        refine sup_le le_sup_left (iSup_le fun a => ?_)
        rw [hY a]
        exact sup_le le_sup_left (le_sup_of_le_right (Submodule.map_mono (le_iSup W a)))
      exact hle h1
    obtain ⟨l, hl, m, ⟨u, hu, rfl⟩, he⟩ := Submodule.mem_sup.1 hv
    have hl' : l ∈ LinearMap.range ι ⊓ F j := by
      refine ⟨?_, hl⟩
      have : l = ι (v - u) := by rw [map_sub, ← he]; abel
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [hUL, Submodule.mem_bot] at hl'
    rw [hl', zero_add] at he
    rw [← hι he]
    exact hu
  have hpermW : ∀ (g : G) a, ∃ b, (W a).map (act g) = W b := by
    intro g a
    obtain ⟨b, hb⟩ := hperm g g.2 a
    refine ⟨b, le_antisymm ?_ ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      show ι (act g v) ∈ Y b
      rw [← hact, ← hb]
      exact Submodule.mem_map_of_mem hv
    · intro w hw
      have hw' : ι w ∈ (Y a).map ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) :=
        hb ▸ hw
      obtain ⟨y, hy, hyw⟩ := hw'
      refine ⟨act g⁻¹ w, ?_, ?_⟩
      · show ι (act g⁻¹ w) ∈ Y a
        rw [← hact]
        have : (((g⁻¹ : G) : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (ι w) = y := by
          rw [← hyw, Subgroup.coe_inv, glin_inv_apply_apply]
        rw [this]; exact hy
      · apply hι
        rw [← hact, ← hact, Subgroup.coe_inv, glin_apply_inv_apply]
  have hnb0 : nb ≠ 0 := by
    intro h0
    have h1 := hdec.2.1
    have : (⨆ a, Y a) = ⊥ := by
      apply le_antisymm _ bot_le
      exact iSup_le fun a => absurd a.2 (by omega)
    rw [this, sup_bot_eq] at h1
    exact (hS.isFlag.irreducible j hj).1.ne h1
  have hnb : nb = 1 := by
    by_contra hne
    exact hprim nb W (by omega) hWne hind htop hpermW
  refine ⟨hnb, ?_⟩
  have h1 := hdec.2.1
  have h0 : ⨆ a, Y a = Y ⟨0, by omega⟩ := by
    apply le_antisymm (iSup_le fun a => ?_) (le_iSup Y _)
    have : a = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [this]
  rw [h0, sup_eq_right.2 (hdec.1 _).1.le] at h1
  exact h1

end GroupIso.W13Cover
