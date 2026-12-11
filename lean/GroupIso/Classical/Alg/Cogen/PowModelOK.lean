import GroupIso.Classical.Alg.Cogen.PowModelPres
import GroupIso.Classical.Alg.Cogen.PowInst

/-!
# The explicit target model of a power

`ReprRedInst.ModelOK` (the target model in explicit coordinates, `family:representation-reduction`)
passes from an answer to its powers `powOut s o` (`modelOK_pow`): the copies of the summands keep
their basic modules, kinds, forms and square models, the relations of the power are the block
copies of the relations, and the block-diagonal matrix `toModel` is an isomorphism of `E^s` onto
the power of the model.
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg

variable (I : ReprRedInst) [Fact I.p.Prime] (s : ℕ)

section Model

variable (M : ModelPres) (ρ₁ : ∀ j, I.grp →* GL (Fin (M.S j).a) (M.S j).L)
  (ρ₂ : ∀ j, I.grp →* GL (Fin (M.S j).b) (M.S j).L)

/-- The first basic modules of the copies. -/
noncomputable def powρ₁ (j : Fin (powModel s M).s) :
    I.grp →* GL (Fin ((powModel s M).S j).a) ((powModel s M).S j).L :=
  repCast₁ (mS s M j).symm (ρ₁ (mσ s M j))

/-- The second basic modules of the copies. -/
noncomputable def powρ₂ (j : Fin (powModel s M).s) :
    I.grp →* GL (Fin ((powModel s M).S j).b) ((powModel s M).S j).L :=
  repCast₂ (mS s M j).symm (ρ₂ (mσ s M j))

theorem modelPow_isRep :
    (modelPow s M).IsRep (M.rep ρ₁ ρ₂) ((powModel s M).rep (powρ₁ I s M ρ₁) (powρ₂ I s M ρ₂)) := by
  intro g k y
  funext j₁
  rw [modelPow_get]
  change ampCast (mS' s M k j₁) (sAct _ (powρ₁ I s M ρ₁ _) (powρ₂ I s M ρ₂ _) g _) =
    sAct (M.S j₁) (ρ₁ j₁) (ρ₂ j₁) g (ampCast (mS' s M k j₁) (y (mJ s M k j₁)))
  have e1 := ampCast_trans (mS s M (mJ s M k j₁)) (congrArg M.S (mσ_J s M k j₁))
  rw [← e1, ← e1]
  simp only [powρ₁, powρ₂]
  rw [ampCast_sAct, ampCast_fam_sAct M.S ρ₁ ρ₂ (mσ_J s M k j₁)]

theorem modelPow_put_unflat (P i : ℕ) (hi : i < s) (r : FVec) :
    (powModel s M).unflat (decVec (decFp P) (s * M.dim) (blockVecL s M.dim i r)) =
      (modelPow s M).put ⟨i, hi⟩ (M.unflat (decVec (decFp P) M.dim r)) := by
  refine (modelPow s M).ext_get fun k => ?_
  rw [get_unflat, decVec_blockVecL s P M.dim i hi r, blkGet_blkPut, (modelPow s M).get_put]
  split_ifs
  · rfl
  · exact unflat_zero M

variable [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)]
  [∀ j, Fact ((powModel s M).S j).field.p.Prime]
  [∀ j, Fact (Irreducible ((powModel s M).S j).field.toPoly)]

theorem modelPow_num : (modelPow s M).sub M.num = (powModel s M).num :=
  modelPow_sub_pi s M _ _ fun k j₁ z => mem_num_cast (mS' s M k j₁) z

theorem modelPow_denPi : (modelPow s M).sub (AddSubgroup.pi Set.univ fun j => (M.S j).den) =
    AddSubgroup.pi Set.univ fun j => ((powModel s M).S j).den :=
  modelPow_sub_pi s M _ _ fun k j₁ z => mem_den_cast (mS' s M k j₁) z

omit [Fact I.p.Prime] in
theorem modelPow_relSub : (modelPow s M).sub (M.relSub I.p) = (powModel s M).relSub I.p := by
  have hgen : ∀ A, (∃ r ∈ (powModel s M).rel,
      (powModel s M).unflat (decVec (decFp I.p) (powModel s M).dim r) = A) ↔
      ∃ (k : Fin s) (r₀ : FVec), r₀ ∈ M.rel ∧
        (modelPow s M).put k (M.unflat (decVec (decFp I.p) M.dim r₀)) = A := by
    intro A
    rw [powModel_dim]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨i, hi, hir⟩ := List.mem_flatMap.1 hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hir
      exact ⟨⟨i, List.mem_range.1 hi⟩, r₀, hr₀, (modelPow_put_unflat s M _ _ _ _).symm⟩
    · rintro ⟨k, r₀, hr₀, rfl⟩
      exact ⟨blockVecL s M.dim k r₀, List.mem_flatMap.2 ⟨k, List.mem_range.2 k.2,
        List.mem_map.2 ⟨r₀, hr₀, rfl⟩⟩, modelPow_put_unflat s M _ _ _ _⟩
  have hR : (powModel s M).relSub I.p = AddSubgroup.closure {A | ∃ (k : Fin s) (r₀ : FVec),
      r₀ ∈ M.rel ∧ (modelPow s M).put k (M.unflat (decVec (decFp I.p) M.dim r₀)) = A} := by
    rw [ModelPres.relSub]
    congr 1
    ext A
    exact hgen A
  rw [hR]
  refine le_antisymm (fun y hy => ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rw [← (modelPow s M).sum_put_get y]
    refine sum_mem fun k _ => ?_
    have hk : (modelPow s M).get k y ∈ M.relSub I.p := PowData.mem_sub.1 hy k
    have hmap : (M.relSub I.p).map ((modelPow s M).put k) ≤ AddSubgroup.closure {A |
        ∃ (k : Fin s) (r₀ : FVec), r₀ ∈ M.rel ∧
          (modelPow s M).put k (M.unflat (decVec (decFp I.p) M.dim r₀)) = A} := by
      rw [ModelPres.relSub, AddMonoidHom.map_closure]
      refine AddSubgroup.closure_mono ?_
      rintro _ ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
      exact ⟨k, r₀, hr₀, rfl⟩
    exact hmap ⟨_, hk, rfl⟩
  · rintro _ ⟨k, r₀, hr₀, rfl⟩
    exact PowData.put_mem_sub k (AddSubgroup.subset_closure ⟨r₀, hr₀, rfl⟩)

omit [Fact I.p.Prime] in
theorem modelPow_den : (modelPow s M).sub (M.den I.p) = (powModel s M).den I.p := by
  rw [ModelPres.den, PowData.sub_sup, modelPow_denPi, modelPow_relSub, ModelPres.den]

theorem modelPow_sigma :
    (modelPow s M).sub (M.sigma (M.rep ρ₁ ρ₂)) ≤
      (powModel s M).sigma ((powModel s M).rep (powρ₁ I s M ρ₁) (powρ₂ I s M ρ₂)) := by
  rw [ModelPres.sigma, PowData.sub_inf, ModelPres.sigma]
  refine inf_le_inf (le_of_eq (modelPow_sub_pi s M _ _ fun k j₁ z =>
    mem_scalar_cast (mS' s M k j₁) z)) (PowData.sub_le_fixedSub (modelPow_isRep I s M ρ₁ ρ₂))

end Model

/-- **The explicit target model of a power** (`family:representation-reduction`, `family:odd-target-models`, `family:binary-target-models`): if `toModel` identifies `E` with a presented target model, then the block-diagonal
`toModel` identifies `E^s` with the power of the model (`powModel`), which is again a presented
target model of the same kind. -/
theorem modelOK_pow (o : ReprRedOut) (ρE : I.grp →* GL (Fin o.modE.dim) (ZMod I.p))
    (h : I.ModelOK o ρE) : I.ModelOK (powOut s o) ((blkGL s o.modE.dim).comp ρE) := by
  obtain ⟨hfld, hM⟩ := h
  unfold ReprRedInst.ModelOK
  dsimp only [powOut]
  refine ⟨fun S hS => hfld S (mem_rep hS), ?_⟩
  intro inst₁ inst₂
  have : ∀ j : Fin (powModel s o.model).s, Fact ((powModel s o.model).S j).field.p.Prime := inst₁
  have : ∀ j : Fin (powModel s o.model).s,
    Fact (Irreducible ((powModel s o.model).S j).field.toPoly) := inst₂
  have hV : ∀ j : Fin o.model.s, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = I.p :=
    fun j => hfld _ (List.getElem_mem _)
  have : ∀ j, Fact (o.model.S j).field.p.Prime := fun j => ⟨(hV j).1.prime⟩
  have : ∀ j, Fact (Irreducible (o.model.S j).field.toPoly) := fun j => ⟨(hV j).1.irreducible⟩
  obtain ⟨ρ₁, ρ₂, hB₁, hB₂, hK, hodd, htwo, hiso, hbas⟩ := hM
  have hR := modelPow_isRep I s o.model ρ₁ ρ₂
  refine ⟨powρ₁ I s o.model ρ₁, powρ₂ I s o.model ρ₂, fun j => ?_, fun j => ?_, fun j => ?_,
    fun hp => ⟨fun j => ?_, ?_⟩, fun hp => ?_, ?_, fun Fs Φ hw j => ?_⟩
  · exact (basicOK₁_cast I (mS s o.model j).symm _).2 (hB₁ _)
  · exact (basicOK₂_cast I (mS s o.model j).symm _).2 (hB₂ _)
  · exact (kindOK_cast (mS s o.model j).symm _ _).2 (hK _)
  · rw [mS]
    exact (hodd hp).1 _
  · change (powModel s o.model).relSub I.p ≤ _
    rw [← modelPow_relSub]
    exact ((modelPow s o.model).sub_mono (hodd hp).2).trans (modelPow_sigma I s o.model ρ₁ ρ₂)
  · change (powModel s o.model).relSub I.p ≤ _
    rw [← modelPow_relSub, ← modelPow_num s o.model]
    refine ((modelPow s o.model).sub_mono (htwo hp)).trans ?_
    rw [PowData.sub_inf]
    exact inf_le_inf le_rfl (PowData.sub_le_fixedSub hR)
  · have hv := PowData.isoVia (blkGL_isRep I s o.modE.dim ρE) hR
      (f' := fun v => (powModel s o.model).unflat
        (I.matMap (s * o.model.dim) (s * o.modE.dim) (blockDiagL s o.model.dim o.modE.dim
          o.toModel) v))
      (fun k v => by rw [get_unflat, blkPow_get, blkGet_matMap]) hiso
    rw [← numOf_powQ, ← denOf_powQ, modelPow_num, modelPow_den] at hv
    change IsoVia _ _ _ _ _ _ (fun v => (powModel s o.model).unflat (I.matMap
      (powModel s o.model).dim (s * o.modE.dim) (blockDiagL s o.model.dim o.modE.dim o.toModel) v))
    rw [powModel_dim]
    exact hv
  · obtain ⟨h1, h2, h3⟩ := hbas Fs Φ hw (mσ s o.model j)
    exact ⟨(isBasicRep₁_cast Fs (mS s o.model j).symm _ Φ).2 h1,
      (isBasicRep₂_cast Fs (mS s o.model j).symm _ Φ).2 h2,
      (sqOK_cast Fs (mS s o.model j).symm).2 h3⟩

end GroupIso.Classical.W3Cogen
