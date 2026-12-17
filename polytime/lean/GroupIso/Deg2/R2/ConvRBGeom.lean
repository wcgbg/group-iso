import GroupIso.Deg2.R2.ConvRB
import GroupIso.Deg2.R2.ConvJointGens
import GroupIso.Deg2.R2.ConvSubstMod
import GroupIso.Deg2.R2.ConvMoved

/-!
# The conversion: the blocks of a converted factor

`rewrite:step-evaluate` (step R2(b): the blocks of an active factor are permuted by `H`) and `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`
(Appendix `rewrite:conversion`, cases (i)–(ii): the summands of `R = B` are the blocks, and their
stabilizer images are the block images `P_s`).

For an active factor `U_i` with layer data `ld` (`LayerOK`), the block `jBlock f i` of the joint
module maps isomorphically onto the layer `V_{j+1}/V_j`, and the column blocks of `T` span the
blocks of the layer. Hence the matrices `T⁻¹ ρ_B(h) T` permute the coordinate blocks as `H`
permutes the blocks of the layer, and the stabilizer image of the coordinate block `α` is a
quotient of the block image `P_s = Stab_{H_J}(U_s)/Ker_s` of the block `s = (j, α)`.

* `rbHyp_layer`: the hypotheses `RBHyp` of the presentation by blocks, with the stabilizer bound
  given by bounds on the block images `P_s` of the layer.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix

/-! ### Linear algebra of the blocks -/

section Abstract

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If `J ∩ F = 0`, `W ≤ J` and `F + W = B`, then `J ∩ B = W`. -/
theorem inf_block_eq {F J B W : Submodule K V} (hdisj : J ⊓ F = ⊥) (hW : W ≤ J)
    (hB : F ⊔ W = B) : J ⊓ B = W := by
  refine le_antisymm ?_ (le_inf hW (hB ▸ le_sup_right))
  rintro x ⟨hxJ, hxB⟩
  rw [← hB] at hxB
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hxB
  have hyJ : y ∈ J := by
    have := J.sub_mem hxJ (hW hw)
    simpa using this
  have : y ∈ J ⊓ F := ⟨hyJ, hy⟩
  rw [hdisj, Submodule.mem_bot] at this
  rw [this, zero_add]
  exact hw

/-- An injective map preserving `J` and mapping `B` onto `B'` maps `J ∩ B` onto `J ∩ B'`. -/
theorem map_inf_block {J B B' : Submodule K V} (g : V →ₗ[K] V) (hg : Function.Injective g)
    (hJ : J.map g = J) (hB : B.map g = B') : (J ⊓ B).map g = J ⊓ B' := by
  rw [Submodule.map_inf g hg, hJ, hB]

theorem glin_injective (g : GLin K V) : Function.Injective (g : V →ₗ[K] V) :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv g).injective

variable [FiniteDimensional K V]

/-- An invertible map preserving `W` maps it onto `W`. -/
theorem glin_map_eq (g : GLin K V) {W : Submodule K V}
    (h : ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W) : W.map (g : V →ₗ[K] V) = W :=
  GroupIso.Deg2.R2bStruct.map_equiv_eq (LinearMap.GeneralLinearGroup.toLinearEquiv g)
    (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

end Abstract

section Conj

variable {p e : ℕ}

/-- The coordinate block `α` under `T⁻¹ A T`. -/
theorem blockSub_map_conj (bs : List ℕ) (α : ℕ) (T Ti A : Matrix (Fin e) (Fin e) (ZMod p)) :
    (blockSub p e bs α).map (Matrix.toLin' (Ti * A * T)) =
      (((blockSub p e bs α).map (Matrix.toLin' T)).map (Matrix.toLin' A)).map
        (Matrix.toLin' Ti) := by
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Submodule.map_comp, Submodule.map_comp]

theorem blockSub_map_TiT (bs : List ℕ) (β : ℕ) {T Ti : Matrix (Fin e) (Fin e) (ZMod p)}
    (hTT : T * Ti = 1) :
    ((blockSub p e bs β).map (Matrix.toLin' T)).map (Matrix.toLin' Ti) = blockSub p e bs β := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, mul_eq_one_comm.1 hTT, Matrix.toLin'_one,
    Submodule.map_id]

theorem blockPart_eq_of_eqOn {bs : List ℕ} {α : ℕ} {A B : Matrix (Fin e) (Fin e) (ZMod p)}
    (h : ∀ v ∈ blockSub p e bs α, A *ᵥ v = B *ᵥ v) : blockPart bs α A = blockPart bs α B := by
  ext k l
  unfold blockPart
  split_ifs with hkl
  · have hl : (Pi.single l 1 : Fin e → ZMod p) ∈ blockSub p e bs α := single_mem_blockSub hkl.2
    have := congrFun (h _ hl) k
    simpa [Matrix.mulVec_single_one] using this
  · rfl

end Conj

/-- **The blocks of a converted factor are permuted, with stabilizer images bounded by those of
the layer** (elementary: `rewrite:step-evaluate`, `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`). On a call satisfying the
invariants, with a correct output `o` of `thm:group-1` on its joint matrix image, the layer data
`ld` of an active factor `U_i` satisfy the hypotheses of the presentation by blocks with the
stabilizer bound `bnd`, if every block image `P_s` of the layer `j` has order at most `bnd`. -/
theorem rbHyp_layer {R : RootPar} {f : CallSt} (hf : Pre f R) (hB : R.Bounds) {o : FlagOut}
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0) {ld : LayerData} (hld : LayerOK f o i ld)
    {bnd : ℕ}
    (hbnd : ∀ α < FlagOut.nblocks o ld.1,
      (blockKer (jointInst f).H (FlagOut.flag (jointInst f).p (jointInst f).d o ld.1)
          (FlagOut.block (jointInst f).p (jointInst f).d o ld.1 α)).relIndex
        (stabSub (jointInst f).H (FlagOut.block (jointInst f).p (jointInst f).d o ld.1 α)) ≤ bnd) :
    RBHyp R.p f.1.m f.1.gens (f.1.d i) (colOf f i) bnd ld := by
  classical
  have hvd := vOf_le_origDim hf hB
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρf, hρf⟩ : ∃ ρ : (i : ℕ) → genGroup f.1.m f.1.gens →*
      Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p), f.1.RepOK (decFp f.1.field.p) ρ :=
    hf.valid.rep
  show RBHyp f.1.field.p f.1.m f.1.gens (f.1.d i) (colOf f i) bnd ld
  set e := f.1.d i with he
  set T := decMat (decFp f.1.field.p) e e ld.2.1 with hTdef
  set Ti := decMat (decFp f.1.field.p) e e ld.2.2.1 with hTidef
  set emb := GroupIso.Deg2.R2bStruct.emb f i e with hemb
  set F := FlagOut.flag f.1.field.p (origDim f) o ld.1 with hF
  set J := jBlock f i with hJ
  have hinj : Function.Injective emb :=
    GroupIso.Deg2.R2bStruct.emb_injective hvd hi hk rfl
  have hrange : LinearMap.range emb = J := GroupIso.Deg2.R2bStruct.range_emb hvd hi hk
  -- the embedded blocks
  set W : ℕ → Submodule (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)) := fun α =>
    ((blockSub f.1.field.p e ld.2.2.2 α).map (Matrix.toLin' T)).map emb with hWdef
  have hWJ : ∀ α, W α ≤ J := fun α => by
    rw [← hrange]; rintro _ ⟨v, -, rfl⟩; exact LinearMap.mem_range_self _ _
  have hWB : ∀ α < FlagOut.nblocks o ld.1,
      F ⊔ W α = FlagOut.block f.1.field.p (origDim f) o ld.1 α := fun α hα => by
    rw [← hld.blocks α hα, Submodule.map_comp]
  have hJB : ∀ α < FlagOut.nblocks o ld.1,
      J ⊓ FlagOut.block f.1.field.p (origDim f) o ld.1 α = W α := fun α hα =>
    inf_block_eq hld.disj (hWJ α) (hWB α hα)
  -- the joint element of a group element
  have hρB : ∀ ρB : genGroup f.1.m f.1.gens →* Matrix (Fin e) (Fin e) (ZMod f.1.field.p),
      HomOnGens f.1.gens ((colOf f i).map (decMat (decFp f.1.field.p) e e)) ρB → ρB = ρf i := by
    intro ρB hB'
    refine homOnGens_unique hB' ?_
    have := hρf i hi
    simpa [colOf, List.map_map, Function.comp_def] using this
  have hjoint : ∀ h : f.1.H, ∃ g ∈ GroupIso.Deg2.R2bStruct.HJ f, ∀ v,
      emb (ρf i h *ᵥ v) = (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) (emb v) := by
    intro h
    obtain ⟨g, hg, hgv⟩ := GroupIso.Deg2.R2bStruct.call_to_joint (κ := fun i => i) hvd
      (fun i' hi' hk' => ⟨hi', hk', rfl, fun _ _ => rfl⟩) rfl hρf hf.valid.reps_len hρf
      hf.valid.perms hf.valid.reps_len h
    exact ⟨g, hg, hgv i hi hk⟩
  have hgJ : ∀ g ∈ GroupIso.Deg2.R2bStruct.HJ f,
      J.map (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) = J := by
    intro g hg
    refine glin_map_eq g fun w hw => ?_
    rw [← hrange] at hw ⊢
    exact GroupIso.Deg2.R2bStruct.emb_invariant hvd hi hk g hg w hw
  have hgF : ∀ g ∈ GroupIso.Deg2.R2bStruct.HJ f,
      F.map (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) = F := fun g hg =>
    glin_map_eq g fun w hw => ho.isFlag.invariant ld.1 hld.j_lt.le g hg w hw
  -- the image of an embedded block
  have hmapW : ∀ (h : f.1.H) (g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))),
      (∀ v, emb (ρf i h *ᵥ v) = (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) (emb v)) →
      ∀ α, (W α).map (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
        (((blockSub f.1.field.p e ld.2.2.2 α).map (Matrix.toLin' T)).map
          (Matrix.toLin' (ρf i h))).map emb := by
    intro h g hgv α
    rw [hWdef]
    simp only [← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
    exact (hgv _).symm
  refine
    { Bm_len := by simp [colOf, hf.valid.reps_len]
      T_wf := hld.T_wf
      Tinv_wf := hld.Tinv_wf
      TT := hld.TT
      bs_pos := hld.bs_pos
      bs_sum := hld.bs_sum
      perm := fun ρB hB' h α hα => ?_
      card := fun ρB hB' α hα => ?_ }
  · rw [hρB ρB hB']
    rw [hld.bs_len] at hα
    obtain ⟨g, hg, hgv⟩ := hjoint h
    obtain ⟨β, hβ⟩ := ho.permuted ld.1 hld.j_lt g hg ⟨α, hα⟩
    refine ⟨β, by rw [hld.bs_len]; exact β.2, ?_⟩
    have hWW : (W α).map (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) = W β := by
      rw [← hJB α hα, ← hJB β β.2]
      exact map_inf_block _ (glin_injective g) (hgJ g hg) hβ
    rw [hmapW h g hgv α] at hWW
    have hBT := Submodule.map_injective_of_injective hinj hWW
    rw [blockSub_map_conj, hBT, blockSub_map_TiT _ _ hld.TT]
  · rw [hρB ρB hB']
    rw [hld.bs_len] at hα
    set Stab := stabSub (GroupIso.Deg2.R2bStruct.HJ f)
      (FlagOut.block f.1.field.p (origDim f) o ld.1 α)
    set Ker := blockKer (GroupIso.Deg2.R2bStruct.HJ f) F
      (FlagOut.block f.1.field.p (origDim f) o ld.1 α)
    have : Finite (Module.End (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :=
      Module.finite_of_finite (ZMod f.1.field.p)
    have : Finite (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :=
      Finite.of_injective _ Units.val_injective
    -- every stabilizing element has a joint element in the stabilizer
    have hlift : ∀ h : f.1.H,
        (blockSub f.1.field.p e ld.2.2.2 α).map (Matrix.toLin' (Ti * ρf i h * T)) =
          blockSub f.1.field.p e ld.2.2.2 α →
        ∃ g ∈ Stab, ∀ v, emb (ρf i h *ᵥ v) =
          (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) (emb v) := by
      intro h hstab
      obtain ⟨g, hg, hgv⟩ := hjoint h
      refine ⟨g, ⟨hg, ?_⟩, hgv⟩
      have hBT : ((blockSub f.1.field.p e ld.2.2.2 α).map (Matrix.toLin' T)).map
          (Matrix.toLin' (ρf i h)) = (blockSub f.1.field.p e ld.2.2.2 α).map (Matrix.toLin' T) := by
        have := congrArg (Submodule.map (Matrix.toLin' T)) hstab
        rw [blockSub_map_conj] at this
        rw [← Submodule.map_comp, ← Matrix.toLin'_mul, hld.TT, Matrix.toLin'_one,
          Submodule.map_id] at this
        exact this
      have hWα : (W α).map (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) = W α := by
        rw [hmapW h g hgv α, hBT]
      rw [← hWB α hα, Submodule.map_sup, hgF g hg, hWα]
    choose! gOf hgOf using hlift
    let φ : {M | ∃ h : f.1.H, (blockSub f.1.field.p e ld.2.2.2 α).map
        (Matrix.toLin' (Ti * ρf i h * T)) = blockSub f.1.field.p e ld.2.2.2 α ∧
          M = blockPart ld.2.2.2 α (Ti * ρf i h * T)} → (Stab ⧸ Ker.subgroupOf Stab) :=
      fun M => QuotientGroup.mk ⟨gOf M.2.choose, (hgOf _ M.2.choose_spec.1).1⟩
    have hφ : Function.Injective φ := by
      rintro ⟨M, hM⟩ ⟨M', hM'⟩ heq
      apply Subtype.ext
      simp only
      set h := hM.choose
      set h' := hM'.choose
      have hs := hM.choose_spec
      have hs' := hM'.choose_spec
      obtain ⟨hgS, hgv⟩ := hgOf h hs.1
      obtain ⟨hgS', hgv'⟩ := hgOf h' hs'.1
      rw [hs.2, hs'.2]
      have hk' : (⟨gOf h, hgS⟩ : Stab)⁻¹ * ⟨gOf h', hgS'⟩ ∈ Ker.subgroupOf Stab :=
        QuotientGroup.eq.1 heq
      rw [Subgroup.mem_subgroupOf] at hk'
      refine blockPart_eq_of_eqOn fun v hv => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      congr 1
      have hTv : emb (T *ᵥ v) ∈ FlagOut.block f.1.field.p (origDim f) o ld.1 α := by
        rw [← hWB α hα]
        exact Submodule.mem_sup_right ⟨T *ᵥ v, ⟨v, hv, rfl⟩, rfl⟩
      have h1 := hk'.2.2.2 _ hTv
      have h2 : emb (ρf i h *ᵥ (T *ᵥ v)) - emb (ρf i h' *ᵥ (T *ᵥ v)) ∈ J ⊓ F := by
        refine ⟨?_, ?_⟩
        · rw [← hrange, ← map_sub]; exact LinearMap.mem_range_self _ _
        · rw [hgv, hgv']
          have e3 : ((gOf h : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
              Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
              (((((⟨gOf h, hgS⟩ : Stab)⁻¹ * ⟨gOf h', hgS'⟩ : Stab) :
                GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
                Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
                (emb (T *ᵥ v)) -
                emb (T *ᵥ v)) =
              (gOf h' : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) (emb (T *ᵥ v)) -
                (gOf h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) (emb (T *ᵥ v)) := by
            rw [map_sub]
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, glin_mul_apply, glin_apply_inv_apply]
          have hmem : (gOf h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
              (((((⟨gOf h, hgS⟩ : Stab)⁻¹ * ⟨gOf h', hgS'⟩ : Stab) :
                GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
                Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
                (emb (T *ᵥ v)) -
                emb (T *ᵥ v)) ∈ F := by
            rw [← hgF _ hgS.1]
            exact Submodule.mem_map_of_mem h1
          rw [e3] at hmem
          rw [← neg_sub]
          exact F.neg_mem hmem
      rw [hld.disj, Submodule.mem_bot, sub_eq_zero] at h2
      exact hinj h2
    calc Nat.card _ ≤ Nat.card (Stab ⧸ Ker.subgroupOf Stab) := Nat.card_le_card_of_injective φ hφ
      _ = Ker.relIndex Stab := (Subgroup.index_eq_card _).symm
      _ ≤ bnd := hbnd α hα

end GroupIso.Deg2.W3Convert
