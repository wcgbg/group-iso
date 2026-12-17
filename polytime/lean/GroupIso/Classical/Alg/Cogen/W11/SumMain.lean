import GroupIso.Classical.Alg.Cogen.W11.SumModelOK

/-!
# The direct sum of two characteristic-two target models in explicit coordinates

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace `GroupIso.W11Cogen`.
"These maps assemble to `π_rem : I_rem → E` [...] The target is a direct sum of the listed matrix
and tensor-square quotient modules with vanishing first cohomology" (`family:representation-reduction`). In
characteristic two, if two answers are target models in explicit coordinates with vanishing first
cohomology (`W8Cogen.TwoTargetFacts`), so is their direct sum `sumOut o₁ o₂`
(`twoTargetFacts_sumOut`): block-diagonal actions, the direct sums of the numerators and
denominators, of the target models (`isoAdd_binaryTargetModel_sum`, `modelOK_sum`), and of `H^1`
vanishing (`BiData.h1`).
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W3Cogen

variable (I : ReprRedInst) [Fact I.p.Prime]

section Model

variable (M₁ M₂ : ModelPres)
  [∀ j, Fact (M₁.S j).field.p.Prime] [∀ j, Fact (Irreducible (M₁.S j).field.toPoly)]
  [∀ j, Fact (M₂.S j).field.p.Prime] [∀ j, Fact (Irreducible (M₂.S j).field.toPoly)]
  [∀ j, Fact ((sumModel M₁ M₂).S j).field.p.Prime]
  [∀ j, Fact (Irreducible ((sumModel M₁ M₂).S j).field.toPoly)]

theorem modelBi_num : (modelBi M₁ M₂).sub M₁.num M₂.num = (sumModel M₁ M₂).num :=
  modelBi_sub_pi M₁ M₂ _ _ (fun j => ((sumModel M₁ M₂).S j).num)
    (fun i z => mem_num_cast (sS₁' M₁ M₂ i) z)
    (fun i z => mem_num_cast (sS₂' M₁ M₂ i) z)

theorem modelBi_den (P : ℕ) :
    (modelBi M₁ M₂).sub (M₁.den P) (M₂.den P) = (sumModel M₁ M₂).den P := by
  rw [ModelPres.den, ModelPres.den, BiData.sub_sup, modelBi_relSub,
    modelBi_sub_pi M₁ M₂ _ _ (fun j => ((sumModel M₁ M₂).S j).den)
      (fun i z => mem_den_cast (sS₁' M₁ M₂ i) z)
      (fun i z => mem_den_cast (sS₂' M₁ M₂ i) z)]
  rfl

end Model

section Cases

variable {G : Type*} [Group G] (M₁ M₂ : ModelPres)
  (ρ₁ : ∀ j, G →* GL (Fin (M₁.S j).a) (M₁.S j).L) (ρ₂ : ∀ j, G →* GL (Fin (M₁.S j).b) (M₁.S j).L)
  (ρ₁' : ∀ j, G →* GL (Fin (M₂.S j).a) (M₂.S j).L) (ρ₂' : ∀ j, G →* GL (Fin (M₂.S j).b) (M₂.S j).L)

/-- Every summand of the sum, with its basic modules, is a summand of `M₁` or of `M₂`. -/
theorem sρ_cases (j : Fin (sumModel M₁ M₂).s) :
    (∃ (i : Fin M₁.s) (e : (sumModel M₁ M₂).S j = M₁.S i),
      sρ₁ M₁ M₂ ρ₁ ρ₁' j = repCast₁ e.symm (ρ₁ i) ∧ sρ₂ M₁ M₂ ρ₂ ρ₂' j = repCast₂ e.symm (ρ₂ i)) ∨
    ∃ (i : Fin M₂.s) (e : (sumModel M₁ M₂).S j = M₂.S i),
      sρ₁ M₁ M₂ ρ₁ ρ₁' j = repCast₁ e.symm (ρ₁' i) ∧ sρ₂ M₁ M₂ ρ₂ ρ₂' j = repCast₂ e.symm (ρ₂' i) := by
  by_cases h : (j : ℕ) < M₁.s
  · refine Or.inl ⟨⟨j, h⟩, sS₁ M₁ M₂ j h, ?_, ?_⟩
    · unfold sρ₁; rw [dite_eq_left h]
    · unfold sρ₂; rw [dite_eq_left h]
  · refine Or.inr ⟨⟨j - M₁.s, lt_of_not_lt₁ M₁ M₂ j h⟩, sS₂ M₁ M₂ j h, ?_, ?_⟩
    · unfold sρ₁; rw [dite_eq_right h]
    · unfold sρ₂; rw [dite_eq_right h]

end Cases

/-- **The explicit target model of a direct sum** (`family:representation-reduction`, `family:binary-target-models`), in characteristic two: if `toModel` identifies `E₁` and `E₂` with presented target
models, the block-diagonal `toModel` identifies `E₁ ⊕ E₂` with the sum of the models. -/
theorem modelOK_sum (hp : I.p = 2) (o₁ o₂ : ReprRedOut)
    (ρE₁ : I.grp →* GL (Fin o₁.modE.dim) (ZMod I.p)) (ρE₂ : I.grp →* GL (Fin o₂.modE.dim) (ZMod I.p))
    (h₁ : I.ModelOK o₁ ρE₁) (h₂ : I.ModelOK o₂ ρE₂) :
    I.ModelOK (sumOut o₁ o₂) (diagGL I ρE₁ ρE₂) := by
  obtain ⟨hfld₁, hM₁⟩ := h₁
  obtain ⟨hfld₂, hM₂⟩ := h₂
  unfold ReprRedInst.ModelOK
  refine ⟨fun S hS => (List.mem_append.1 hS).elim (hfld₁ S) (hfld₂ S), ?_⟩
  intro inst₁ inst₂
  have : ∀ j : Fin (sumModel o₁.model o₂.model).s,
    Fact ((sumModel o₁.model o₂.model).S j).field.p.Prime := inst₁
  have : ∀ j : Fin (sumModel o₁.model o₂.model).s,
    Fact (Irreducible ((sumModel o₁.model o₂.model).S j).field.toPoly) := inst₂
  have : ∀ j : Fin (sumOut o₁ o₂).model.s,
    Fact ((sumModel o₁.model o₂.model).S j).field.p.Prime := inst₁
  have : ∀ j : Fin (sumOut o₁ o₂).model.s,
    Fact (Irreducible ((sumModel o₁.model o₂.model).S j).field.toPoly) := inst₂
  have hV₁ : ∀ j : Fin o₁.model.s, (o₁.model.S j).field.Valid ∧ (o₁.model.S j).field.p = I.p :=
    fun j => hfld₁ _ (List.getElem_mem _)
  have hV₂ : ∀ j : Fin o₂.model.s, (o₂.model.S j).field.Valid ∧ (o₂.model.S j).field.p = I.p :=
    fun j => hfld₂ _ (List.getElem_mem _)
  have : ∀ j, Fact (o₁.model.S j).field.p.Prime := fun j => ⟨(hV₁ j).1.prime⟩
  have : ∀ j, Fact (Irreducible (o₁.model.S j).field.toPoly) := fun j => ⟨(hV₁ j).1.irreducible⟩
  have : ∀ j, Fact (o₂.model.S j).field.p.Prime := fun j => ⟨(hV₂ j).1.prime⟩
  have : ∀ j, Fact (Irreducible (o₂.model.S j).field.toPoly) := fun j => ⟨(hV₂ j).1.irreducible⟩
  obtain ⟨ρ₁, ρ₂, hB₁, hB₂, hK, -, htwo, hiso, hbas⟩ := hM₁
  obtain ⟨ρ₁', ρ₂', hB₁', hB₂', hK', -, htwo', hiso', hbas'⟩ := hM₂
  have hR := modelBi_isRep o₁.model o₂.model ρ₁ ρ₂ ρ₁' ρ₂'
  have hC := sρ_cases o₁.model o₂.model ρ₁ ρ₂ ρ₁' ρ₂'
  refine ⟨sρ₁ o₁.model o₂.model ρ₁ ρ₁', sρ₂ o₁.model o₂.model ρ₂ ρ₂', fun j => ?_, fun j => ?_,
    fun j => ?_, fun hp' => (hp' hp).elim, fun _ => ?_, ?_, fun Fs Φ hw j => ?_⟩
  · rcases hC j with ⟨i, e, h1, -⟩ | ⟨i, e, h1, -⟩ <;> rw [h1]
    · exact (basicOK₁_cast I e.symm _).2 (hB₁ i)
    · exact (basicOK₁_cast I e.symm _).2 (hB₁' i)
  · rcases hC j with ⟨i, e, -, h2⟩ | ⟨i, e, -, h2⟩ <;> rw [h2]
    · exact (basicOK₂_cast I e.symm _).2 (hB₂ i)
    · exact (basicOK₂_cast I e.symm _).2 (hB₂' i)
  · rcases hC j with ⟨i, e, h1, h2⟩ | ⟨i, e, h1, h2⟩ <;> rw [h1, h2]
    · exact (kindOK_cast e.symm _ _).2 (hK i)
    · exact (kindOK_cast e.symm _ _).2 (hK' i)
  · change (sumModel o₁.model o₂.model).relSub I.p ≤ (sumModel o₁.model o₂.model).num ⊓
      fixedSub ((sumModel o₁.model o₂.model).rep (sρ₁ o₁.model o₂.model ρ₁ ρ₁')
        (sρ₂ o₁.model o₂.model ρ₂ ρ₂'))
    rw [← modelBi_relSub, ← modelBi_num]
    refine ((modelBi o₁.model o₂.model).sub_mono (htwo hp) (htwo' hp)).trans ?_
    rw [BiData.sub_inf]
    exact inf_le_inf le_rfl (BiData.sub_le_fixedSub hR)
  · have hv := BiData.isoVia (diagGL_isRep I ρE₁ ρE₂) hR
      (f' := fun v => (sumModel o₁.model o₂.model).unflat
        (I.matMap (o₁.model.dim + o₂.model.dim) (o₁.modE.dim + o₂.modE.dim)
          (diagL o₁.model.dim o₁.modE.dim o₂.model.dim o₂.modE.dim o₁.toModel o₂.toModel) v))
      (fun v => by
        rw [(get_unflat o₁.model o₂.model _).1, (get_matMap_diagL I _ _ _ _ _ _ v).1])
      (fun v => by
        rw [(get_unflat o₁.model o₂.model _).2, (get_matMap_diagL I _ _ _ _ _ _ v).2])
      hiso hiso'
    rw [← numOf_sumQ, ← denOf_sumQ, modelBi_num, modelBi_den] at hv
    change IsoVia _ _ _ _ _ _ (fun v => (sumModel o₁.model o₂.model).unflat (I.matMap
      (sumModel o₁.model o₂.model).dim (o₁.modE.dim + o₂.modE.dim)
      (diagL o₁.model.dim o₁.modE.dim o₂.model.dim o₂.modE.dim o₁.toModel o₂.toModel) v))
    rw [sumModel_dim]
    exact hv
  · rcases hC j with ⟨i, e, h1, h2⟩ | ⟨i, e, h1, h2⟩ <;> rw [h1, h2]
    · obtain ⟨b1, b2, b3⟩ := hbas Fs Φ hw i
      exact ⟨(isBasicRep₁_cast Fs e.symm _ Φ).2 b1, (isBasicRep₂_cast Fs e.symm _ Φ).2 b2,
        (sqOK_cast Fs e.symm).2 b3⟩
    · obtain ⟨b1, b2, b3⟩ := hbas' Fs Φ hw i
      exact ⟨(isBasicRep₁_cast Fs e.symm _ Φ).2 b1, (isBasicRep₂_cast Fs e.symm _ Φ).2 b2,
        (sqOK_cast Fs e.symm).2 b3⟩

/-- A square `scalarRect 1` is the identity matrix. -/
theorem scalarRect_one_sq {R : Type*} [CommRing R] (n : ℕ) :
    (scalarRect 1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext x y
  simp only [scalarRect, Matrix.one_apply, Fin.ext_iff]

theorem decMat_pi_eq_one (o : ReprRedOut) (h : W8Cogen.TwoTargetFacts I o) :
    decMat (decFp I.p) o.modE.dim o.modE.dim o.pi = 1 := by
  have h2 := h.2.1
  rw [← h.1] at h2
  rw [h2, scalarRect_one_sq]

/-- **The direct sum of two characteristic-two target models in explicit coordinates**
(`family:representation-reduction`): if `o₁` and `o₂` are target models in explicit coordinates with vanishing
first cohomology (`E = I`, `π = id`, no kernel, the specification apart from `ι`), so is
`sumOut o₁ o₂`. -/
theorem twoTargetFacts_sumOut (hp : I.p = 2) (o₁ o₂ : ReprRedOut)
    (h₁ : W8Cogen.TwoTargetFacts I o₁) (h₂ : W8Cogen.TwoTargetFacts I o₂) :
    W8Cogen.TwoTargetFacts I (sumOut o₁ o₂) := by
  have hpi : decMat (decFp I.p) (o₁.modE.dim + o₂.modE.dim) (o₁.modE.dim + o₂.modE.dim)
      (sumOut o₁ o₂).pi = 1 := by
    change decMat (decFp I.p) (o₁.modE.dim + o₂.modE.dim) (o₁.modE.dim + o₂.modE.dim)
      (diagL o₁.modE.dim o₁.modE.dim o₂.modE.dim o₂.modE.dim o₁.pi o₂.pi) = 1
    rw [decMat_diagL_sq, decMat_pi_eq_one I o₁ h₁, decMat_pi_eq_one I o₂ h₂, blockSum_one]
  have hmap' : ∀ w : Fin (o₁.modE.dim + o₂.modE.dim) → ZMod I.p,
      decMat (decFp I.p) (o₁.modE.dim + o₂.modE.dim) (o₁.modE.dim + o₂.modE.dim)
        (sumOut o₁ o₂).pi *ᵥ w = w := fun w => by
    rw [hpi, Matrix.one_mulVec]
  have hmap : ∀ v, I.matMap (sumOut o₁ o₂).modE.dim (sumOut o₁ o₂).modI.dim (sumOut o₁ o₂).pi v =
      v := fun v => hmap' v
  refine ⟨rfl, ?_, rfl, ?_⟩
  · change decMat (decFp I.p) (o₁.modE.dim + o₂.modE.dim) (o₁.modE.dim + o₂.modE.dim) _ =
      scalarRect 1
    rw [hpi, scalarRect_one_sq]
  obtain ⟨_, ρE₁, _, c2, _, _, c5, c6, _, c8, _, c10, c11, _⟩ := h₁.2.2.2
  obtain ⟨_, ρE₂, _, c2', _, _, c5', c6', _, c8', _, c10', c11', _⟩ := h₂.2.2.2
  have hR := diagGL_isRep I ρE₁ ρE₂
  have hnum : I.numOf (sumOut o₁ o₂).modE =
      (vecBi o₁.modE.dim o₂.modE.dim).sub (I.numOf o₁.modE) (I.numOf o₂.modE) := numOf_sumQ I _ _
  have hden : I.denOf (sumOut o₁ o₂).modE =
      (vecBi o₁.modE.dim o₂.modE.dim).sub (I.denOf o₁.modE) (I.denOf o₂.modE) := denOf_sumQ I _ _
  have hinvN := BiData.isInv hR c5 c5'
  have hinvP := BiData.isInv hR c6 c6'
  rw [← hnum] at hinvN
  rw [← hden] at hinvP
  refine ⟨diagGL I ρE₁ ρE₂, diagGL I ρE₁ ρE₂, presRep_sumQ I _ _ ρE₁ ρE₂ c2 c2',
    presRep_sumQ I _ _ ρE₁ ρE₂ c2 c2', hinvN, hinvP, hinvN, hinvP, ?_, ?_, ?_, ?_, ⟨fun Fs Φ hw =>
      ⟨fun hp' => (hp' hp).elim, fun _ => ?_⟩, modelOK_sum I hp o₁ o₂ ρE₁ ρE₂ c11.2 c11'.2⟩,
    fun e he => by simp [sumOut] at he, fun y _ hy => ⟨fun e => e.elim0, ?_⟩,
    fun _ _ e => e.elim0⟩
  · change I.denOf (sumOut o₁ o₂).modE ≤ I.numOf (sumOut o₁ o₂).modE
    rw [hnum, hden]; exact BiData.sub_mono _ c8 c8'
  · rw [hnum, hden]; exact BiData.sub_mono _ c8 c8'
  · refine ⟨fun x hx => by rw [hmap]; exact hx, fun x hx => by rw [hmap]; exact hx,
      fun g x _ => ?_⟩
    rw [hmap, hmap]
    change (matRepZ (diagGL I ρE₁ ρE₂) g x : Fin (o₁.modE.dim + o₂.modE.dim) → ZMod I.p) -
      matRepZ (diagGL I ρE₁ ρE₂) g x ∈ _
    rw [sub_self]
    exact zero_mem _
  · rw [hnum, hden]
    exact BiData.h1 hR c10 c10'
  · obtain ⟨Mo₁, hV₁, hi₁⟩ := (c11.1 Fs Φ hw).2 hp
    obtain ⟨Mo₂, hV₂, hi₂⟩ := (c11'.1 Fs Φ hw).2 hp
    rw [hnum, hden]
    exact isoAdd_binaryTargetModel_sum Mo₁ Mo₂ hV₁ hV₂ (vecBi o₁.modE.dim o₂.modE.dim)
      (ρ' := (matRepZ (diagGL I ρE₁ ρE₂)).comp Φ) (fun g y => hR (Φ g) y) hi₁ hi₂
  · rw [hmap] at hy
    have h0 : ∀ f : Fin (sumOut o₁ o₂).ker.length → (Fin (sumOut o₁ o₂).modI.dim → ZMod I.p),
        ∑ e, f e = 0 := fun f => Finset.sum_eq_zero fun e _ => e.elim0
    rw [h0, sub_zero]
    exact hy

end GroupIso.W11Cogen
