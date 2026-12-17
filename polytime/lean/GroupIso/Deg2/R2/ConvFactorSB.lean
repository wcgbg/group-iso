import GroupIso.Deg2.R2.ConvFactorAbs
import GroupIso.Deg2.R2.ConvBound

/-!
# The conversion: simple sections of the image of `H` on an unmoved factor

`transport:hereditary` (proof of `transport:hereditary`), with the extension argument of the proof
of `thm:alternating-dominant-actions`.

* `ker_le_of_deleted`, `blockKer_normal_stab`, `sectionBound_of_deleted`: an alternating block
  image `P_s` is a quotient of the image of `h ↦ (π_h, μ_h)`.
* `block_item1_or_alt`: every block of the layer of an active factor not moved by `D` is an
  item-1 block or an alternating block of `thm:alternating-dominant-actions`.
* `block_sectionBound`: its block image satisfies the section bound `T_cl`.
* `factor_sectionBound'`: the image of `H` on the factor satisfies the section bound `T_cl`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix

/-! ### Alternating blocks -/

section Deleted

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}

/-- The kernel of `h ↦ (π_h, μ_h)` acts trivially on the block. -/
theorem ker_le_of_deleted {L U : Submodule (ZMod p) (Vec p d)}
    (hLH : ∀ h ∈ H, L.map (h : Vec p d →ₗ[ZMod p] Vec p d) = L) {a m : ℕ}
    {ε : Tens p a m →ₗ[ZMod p] Vec p d} {π : stabSub H U →* Equiv.Perm (Fin a)}
    {μ : stabSub H U →* Matrix (Fin m) (Fin m) (ZMod p)}
    (hD : DeletedPresentation L U (stabSub H U) a m ε π μ) :
    (π.prod μ.toHomUnits).ker ≤ (blockKer H L U).subgroupOf (stabSub H U) := by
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

/-- The block kernel is normal in the block stabilizer. -/
theorem blockKer_normal_stab {L U : Submodule (ZMod p) (Vec p d)}
    (hLH : ∀ h ∈ H, L.map (h : Vec p d →ₗ[ZMod p] Vec p d) = L) :
    ((blockKer H L U).subgroupOf (stabSub H U)).Normal := by
  constructor
  intro x hx g
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  exact LCLinks.conj_mem_blockKer g.2.1 g.2.2 (hLH _ g.2.1) hx

/-- **An alternating block image satisfies the section bound of `(π_h, μ_h)`.** -/
theorem sectionBound_of_deleted {L U : Submodule (ZMod p) (Vec p d)}
    (hLH : ∀ h ∈ H, L.map (h : Vec p d →ₗ[ZMod p] Vec p d) = L) {a m : ℕ}
    {ε : Tens p a m →ₗ[ZMod p] Vec p d} {π : stabSub H U →* Equiv.Perm (Fin a)}
    {μ : stabSub H U →* Matrix (Fin m) (Fin m) (ZMod p)}
    (hD : DeletedPresentation L U (stabSub H U) a m ε π μ) {T : ℕ}
    (hS : SectionBound (π.prod μ.toHomUnits).range T) :
    ∃ _ : ((blockKer H L U).subgroupOf (stabSub H U)).Normal,
      SectionBound (stabSub H U ⧸ (blockKer H L U).subgroupOf (stabSub H U)) T := by
  have hN := blockKer_normal_stab (U := U) hLH
  refine ⟨hN, ?_⟩
  have hker := ker_le_of_deleted hLH hD
  have h1 := hS.congr (QuotientGroup.quotientKerEquivRange (π.prod μ.toHomUnits)).symm
  refine h1.of_surjective (QuotientGroup.map _ _ (MonoidHom.id _) hker) fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨QuotientGroup.mk x, rfl⟩

end Deleted

/-! ### The blocks of an unmoved factor -/

/-- **Every block of the layer of an unmoved factor is an item-1 block or an alternating block**
(`transport:hereditary`). A block that is neither is unbounded with a classical local component
(its standard module is not fully deleted), with `|S_s/Z(S_s)| > T_cl`; it is covered by a
selected factor (`DSpec.covers`) acting nontrivially on it (`FactorSpec.supp`), so `D` moves the
factor (`le_blockKer_of_not_moved`). -/
theorem block_item1_or_alt {c₀ Cstar : ℕ} {R : RootPar} (hRC : R.Cstar = Cstar) (hB : R.Bounds)
    {f : CallSt} (hf : Pre f R) {o : FlagOut} {comp : LargeCompOut} {alt : AltDomOut}
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0)
    (hmov : ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i))
    {ld : LayerData} (hld : LayerOK f o i ld) {α : ℕ} (hα : α < FlagOut.nblocks o ld.1) :
    IsItem1Block (jointInst f).H o c₀ Cstar comp.1 (sIdx o ld.1 α) ∨
      ∃ b, alt.2.2.2.2.1.getD (sIdx o ld.1 α) none = some b := by
  classical
  have hvd := vOf_le_origDim hf hB
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have hd : origDim f = d := hf.d_eq
  subst hd
  have hCs : Cs = Cstar := hRC
  subst hCs
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  have : Fact (jointInst f).p.Prime := ⟨hf.prime⟩
  obtain ⟨hs, hidx⟩ := blockIdx_sIdx o hld.j_lt hα
  set s := sIdx o ld.1 α with hsdef
  have hU : FlagOut.U f.1.field.p (origDim f) o s =
      FlagOut.block f.1.field.p (origDim f) o ld.1 α := LCLinks.U_eq_of_idx o hidx
  have hL : FlagOut.L f.1.field.p (origDim f) o s =
      FlagOut.flag f.1.field.p (origDim f) o ld.1 := LCLinks.L_eq_of_idx o hidx
  by_contra hcon
  push Not at hcon
  obtain ⟨hn1, hn2⟩ := hcon
  obtain ⟨-, hblk⟩ := halt.item2_blocks
  obtain ⟨hiff, -⟩ := hblk s hs
  have hget : alt.2.2.2.2.1.getD s none = none := by
    cases h : alt.2.2.2.2.1.getD s none with
    | none => rfl
    | some b => exact absurd h (hn2 b)
  have hnalt : ¬ IsAltLocal (jointInst f).H o comp.1 s := by
    rw [hiff, hget]; simp
  have hloc := hcomp.item1 s hs
  cases hlget : comp.1.getD s none with
  | none =>
    rw [hlget] at hloc
    exact hn1 (Or.inl hloc)
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    have hloc' := hloc
    rw [hlget] at hloc'
    obtain ⟨-, -, -, -, -, -, -, hstd⟩ := hloc'
    have hlS : localS (jointInst f).H o comp.1 s = matGroup f.1.field.p (origDim f) sg ⊔
        blockKer (jointInst f).H (FlagOut.L f.1.field.p (origDim f) o s)
          (FlagOut.U f.1.field.p (origDim f) o s) := by
      unfold localS; rw [hlget]; rfl
    obtain ⟨x, hx, hN, ρ, hρ, hP⟩ := hstd
    rcases hP with hcl | ⟨m', hm'⟩
    · have hcl' : IsClassicalLocal (jointInst f).H o comp.1 s :=
        ⟨sg, w, hlget, by rw [hlS]; exact ⟨x, hx, hN, ρ, hρ, hcl⟩⟩
      by_cases hsmall : centralQuotCard (localS (jointInst f).H o comp.1 s)
          (blockKer (jointInst f).H (FlagOut.L f.1.field.p (origDim f) o s)
            (FlagOut.U f.1.field.p (origDim f) o s)) ≤ f.1.field.p ^ (Cs * origDim f)
      · exact hn1 (Or.inr ⟨hcl', hsmall⟩)
      · push Not at hsmall
        obtain ⟨fa, hfa, hsel, hsfa⟩ := hcomp.item3.covers s hs hcl' hsmall
        have hnot := (hcomp.item2.supp fa hfa s hs).1 hsfa
        apply hnot
        have hQD : factorQ (jointInst f).H fa ≤ liftGroup (jointInst f).H comp.2.2.1 := by
          rw [hcomp.item3.eq]
          exact le_sup_of_le_right (le_iSup₂_of_le fa hfa (le_iSup_of_le hsel le_rfl))
        have hDH : liftGroup (jointInst f).H comp.2.2.1 ≤ GroupIso.Deg2.R2bStruct.HJ f := by
          refine sup_le ?_ ?_
          · refine (Subgroup.closure_le _).2 fun g hg => ?_
            obtain ⟨M, hM, hgM⟩ := hg
            obtain ⟨-, g', hg'H, hg'⟩ := hcomp.item3.lifts M hM
            have : g = g' := Units.ext (hgM.trans hg'.symm)
            rw [this]; exact hg'H
          · rintro _ ⟨y, -, rfl⟩; exact y.2
        have hK := le_blockKer_of_not_moved hf hB ho hi hk hld hα hDH hmov
        show factorQ (jointInst f).H fa ≤ blockKer (GroupIso.Deg2.R2bStruct.HJ f)
          (FlagOut.L f.1.field.p (origDim f) o s) (FlagOut.U f.1.field.p (origDim f) o s)
        rw [hL, hU]
        exact hQD.trans hK
    · exact hnalt ⟨sg, w, hlget, by rw [hlS]; exact ⟨x, hx, hN, ρ, hρ, m', hm'⟩⟩

/-- **The block images of the layer of an unmoved factor satisfy the section bound `T_cl`**
(`transport:hereditary`, `thm:alternating-dominant-actions`): item-1 blocks by `alt.sections`, alternating blocks as
quotients of the image of `h ↦ (π_h, μ_h)` (`sectionBound_of_deleted`). -/
theorem block_sectionBound {c₀ Cstar : ℕ} {R : RootPar} (hRC : R.Cstar = Cstar) (hB : R.Bounds)
    {f : CallSt} (hf : Pre f R) {o : FlagOut} {comp : LargeCompOut} {alt : AltDomOut}
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0)
    (hmov : ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i))
    {ld : LayerData} (hld : LayerOK f o i ld) {α : ℕ} (hα : α < FlagOut.nblocks o ld.1) :
    ∃ _ : ((blockKer (GroupIso.Deg2.R2bStruct.HJ f) (FlagOut.flag f.1.field.p (origDim f) o ld.1)
        (FlagOut.block f.1.field.p (origDim f) o ld.1 α)).subgroupOf
        (stabSub (GroupIso.Deg2.R2bStruct.HJ f) (FlagOut.block f.1.field.p (origDim f) o ld.1 α))).Normal,
      SectionBound (stabSub (GroupIso.Deg2.R2bStruct.HJ f)
          (FlagOut.block f.1.field.p (origDim f) o ld.1 α) ⧸
        (blockKer (GroupIso.Deg2.R2bStruct.HJ f) (FlagOut.flag f.1.field.p (origDim f) o ld.1)
          (FlagOut.block f.1.field.p (origDim f) o ld.1 α)).subgroupOf
          (stabSub (GroupIso.Deg2.R2bStruct.HJ f) (FlagOut.block f.1.field.p (origDim f) o ld.1 α)))
        (R.p ^ (R.Cstar * R.d)) := by
  have hpR : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hdR : origDim f = R.d := hf.d_eq
  have : Fact f.1.field.p.Prime := ⟨hpR ▸ hf.prime⟩
  have : Fact (jointInst f).p.Prime := ⟨show f.1.field.p.Prime from hpR ▸ hf.prime⟩
  obtain ⟨hs, hidx⟩ := blockIdx_sIdx o hld.j_lt hα
  have hU : FlagOut.U f.1.field.p (origDim f) o (sIdx o ld.1 α) =
      FlagOut.block f.1.field.p (origDim f) o ld.1 α := LCLinks.U_eq_of_idx o hidx
  have hL : FlagOut.L f.1.field.p (origDim f) o (sIdx o ld.1 α) =
      FlagOut.flag f.1.field.p (origDim f) o ld.1 := LCLinks.L_eq_of_idx o hidx
  have hT : R.p ^ (R.Cstar * R.d) = f.1.field.p ^ (Cstar * origDim f) := by
    rw [hpR, hdR, hRC]
  rw [hT]
  rcases block_item1_or_alt hRC hB hf ho hcomp halt hi hk hmov hld hα with h1 | ⟨b, hb⟩
  · have h2 : BlockSectionBound (GroupIso.Deg2.R2bStruct.HJ f) o (sIdx o ld.1 α)
        (f.1.field.p ^ (Cstar * origDim f)) := halt.sections.1 _ hs h1
    unfold BlockSectionBound at h2
    rw [hL, hU] at h2
    exact h2
  · obtain ⟨-, hblk⟩ := halt.item2_blocks
    obtain ⟨-, -, π, μ, -, -, -, -, hSB, hD⟩ := (hblk _ hs).2 b hb
    have hLH : ∀ h ∈ GroupIso.Deg2.R2bStruct.HJ f,
        (FlagOut.L f.1.field.p (origDim f) o (sIdx o ld.1 α)).map
          (h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
        FlagOut.L f.1.field.p (origDim f) o (sIdx o ld.1 α) :=
      fun h hh => flag_L_map _ o ho _ hs h hh
    have h2 : ∃ _ : ((blockKer (GroupIso.Deg2.R2bStruct.HJ f)
          (FlagOut.L f.1.field.p (origDim f) o (sIdx o ld.1 α))
          (FlagOut.U f.1.field.p (origDim f) o (sIdx o ld.1 α))).subgroupOf
          (stabSub (GroupIso.Deg2.R2bStruct.HJ f)
            (FlagOut.U f.1.field.p (origDim f) o (sIdx o ld.1 α)))).Normal,
        SectionBound (stabSub (GroupIso.Deg2.R2bStruct.HJ f)
            (FlagOut.U f.1.field.p (origDim f) o (sIdx o ld.1 α)) ⧸
          (blockKer (GroupIso.Deg2.R2bStruct.HJ f)
            (FlagOut.L f.1.field.p (origDim f) o (sIdx o ld.1 α))
            (FlagOut.U f.1.field.p (origDim f) o (sIdx o ld.1 α))).subgroupOf
            (stabSub (GroupIso.Deg2.R2bStruct.HJ f)
              (FlagOut.U f.1.field.p (origDim f) o (sIdx o ld.1 α))))
          (f.1.field.p ^ (Cstar * origDim f)) :=
      sectionBound_of_deleted hLH hD hSB
    rw [hL, hU] at h2
    exact h2

/-! ### The image of `H` on an unmoved factor -/

/-- The image classes of two elements of `Γ` agreeing on `J = range emb` coincide. -/
theorem mk_fixJ_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {Γ : Subgroup (GLin K V)} {emb : W →ₗ[K] V} {J : Submodule K V}
    (hJ : LinearMap.range emb = J) {g g' : Γ}
    (h : ∀ w, ((g : GLin K V) : V →ₗ[K] V) (emb w) = ((g' : GLin K V) : V →ₗ[K] V) (emb w)) :
    (QuotientGroup.mk g : Γ ⧸ fixJ Γ J) = QuotientGroup.mk g' := by
  subst hJ
  rw [QuotientGroup.eq, mem_fixJ]
  rintro _ ⟨w, rfl⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, glin_mul_apply, ← h w, glin_inv_apply_apply]

/-- **The image of `H` on an active factor not moved by `D`** (`transport:hereditary`, with the
extension argument of `thm:alternating-dominant-actions`): the statement of `factor_sectionBound`. The image of
`H` on `U_i` is the image of `H_J` on the block `jBlock f i`, which maps isomorphically onto the
layer of `U_i`; `sectionBound_fixJ` applies to the blocks of the layer, whose images satisfy the
section bound (`block_sectionBound`), with at most `d` blocks (`3^k ≤ p^{2d} ≤ T_cl`). -/
theorem factor_sectionBound' {c₀ Cstar : ℕ} {R : RootPar} (hRC : R.Cstar = Cstar)
    (hC : 2 ≤ Cstar) (hB : R.Bounds) {f : CallSt} (hf : Pre f R) {o : FlagOut}
    {comp : LargeCompOut} {alt : AltDomOut}
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0)
    (hmov : ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i))
    {ld : LayerData} (hld : LayerOK f o i ld)
    {ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρf : f.1.RepOK (decFp R.p) ρf) :
    SimpleSectionBound (f.1.H ⧸ (ρf i).ker) (R.p ^ (R.Cstar * R.d)) := by
  classical
  have hvd := vOf_le_origDim hf hB
  have hP := fun α : Fin (FlagOut.nblocks o ld.1) =>
    block_sectionBound hRC hB hf ho hcomp halt hi hk hmov hld α.2
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have hd : origDim f = d := hf.d_eq
  subst hd
  have hCs : Cs = Cstar := hRC
  subst hCs
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  have : Fact (jointInst f).p.Prime := ⟨hf.prime⟩
  have hρf' : f.1.RepOK (decFp f.1.field.p) ρf := hρf
  set Γ := GroupIso.Deg2.R2bStruct.HJ f with hΓ
  set F := FlagOut.flag f.1.field.p (origDim f) o ld.1 with hF
  set J := jBlock f i with hJdef
  set emb := GroupIso.Deg2.R2bStruct.emb f i (f.1.d i) with hemb
  have hinj : Function.Injective emb := GroupIso.Deg2.R2bStruct.emb_injective hvd hi hk rfl
  have hrange : LinearMap.range emb = J := GroupIso.Deg2.R2bStruct.range_emb hvd hi hk
  have hj := hld.j_lt
  have hdec := ho.decomp ld.1 hj
  set Bk : Fin (FlagOut.nblocks o ld.1) → Submodule (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)) :=
    fun α => FlagOut.block f.1.field.p (origDim f) o ld.1 α with hBk
  -- the block system
  have hBS : BlockSys Γ F Bk :=
    ⟨fun α => (hdec.1 α).1, hdec.2.2, ho.permuted ld.1 hj⟩
  have hJinv : ∀ g ∈ Γ, ∀ v ∈ J, (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
      Vec f.1.field.p (origDim f)) v ∈ J := by
    intro g hg v hv
    rw [← hrange] at hv ⊢
    exact GroupIso.Deg2.R2bStruct.emb_invariant hvd hi hk g hg v hv
  have hFinv : ∀ g ∈ Γ, F.map (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
      Vec f.1.field.p (origDim f)) = F := fun g hg =>
    glin_map_eq g fun w hw => ho.isFlag.invariant ld.1 hj.le g hg w hw
  have hWB : ∀ α : Fin (FlagOut.nblocks o ld.1), F ⊔ ((blockSub f.1.field.p (f.1.d i) ld.2.2.2 α).map
      (Matrix.toLin' (decMat (decFp f.1.field.p) (f.1.d i) (f.1.d i) ld.2.1))).map emb = Bk α := by
    intro α
    show _ = FlagOut.block f.1.field.p (origDim f) o ld.1 α
    rw [← hld.blocks α α.2, Submodule.map_comp]
  have hWJ : ∀ α : Fin (FlagOut.nblocks o ld.1),
      ((blockSub f.1.field.p (f.1.d i) ld.2.2.2 α).map
        (Matrix.toLin' (decMat (decFp f.1.field.p) (f.1.d i) (f.1.d i) ld.2.1))).map emb ≤ J := by
    intro α
    rw [← hrange]; rintro _ ⟨v, -, rfl⟩; exact LinearMap.mem_range_self _ _
  have hJB : ∀ α, J ⊓ Bk α = ((blockSub f.1.field.p (f.1.d i) ld.2.2.2 α).map
      (Matrix.toLin' (decMat (decFp f.1.field.p) (f.1.d i) (f.1.d i) ld.2.1))).map emb :=
    fun α => inf_block_eq hld.disj (hWJ α) (hWB α)
  have hW : ∀ α, F ⊔ (J ⊓ Bk α) = Bk α := fun α => by rw [hJB α, hWB α]
  have hJsum : J ≤ ⨆ α, (J ⊓ Bk α) := by
    intro v hv
    have hdec2 : F ⊔ ⨆ α, Bk α = FlagOut.flag f.1.field.p (origDim f) o (ld.1 + 1) := hdec.2.1
    have hv1 : v ∈ F ⊔ ⨆ α, Bk α := by
      rw [hdec2]; exact hld.le_flag hv
    have hle : F ⊔ ⨆ α, Bk α ≤ F ⊔ ⨆ α, (J ⊓ Bk α) := by
      refine sup_le le_sup_left (iSup_le fun α => ?_)
      rw [← hW α]
      exact sup_le_sup_left (le_iSup (fun α => J ⊓ Bk α) α) _
    obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.1 (hle hv1)
    have hxJ : x ∈ J := (iSup_le fun α => inf_le_left : (⨆ α, (J ⊓ Bk α)) ≤ J) hx
    have hyJ : y ∈ J := by
      have := J.sub_mem hv hxJ
      simpa using this
    have : y ∈ J ⊓ F := ⟨hyJ, hy⟩
    rw [hld.disj, Submodule.mem_bot] at this
    rw [this, zero_add]
    exact hx
  -- the number of blocks
  have hkN : FlagOut.nblocks o ld.1 ≤ origDim f := by
    have h1 : ∑ a : Fin (FlagOut.nblocks o ld.1),
        (Module.finrank (ZMod f.1.field.p) (Bk a) - Module.finrank (ZMod f.1.field.p) F) =
        Module.finrank (ZMod f.1.field.p) (FlagOut.flag f.1.field.p (origDim f) o (ld.1 + 1)) -
          Module.finrank (ZMod f.1.field.p) F := LCLinks.decomp_finrank hdec
    have h2 : ∀ a : Fin (FlagOut.nblocks o ld.1), 1 ≤
        Module.finrank (ZMod f.1.field.p) (Bk a) - Module.finrank (ZMod f.1.field.p) F := by
      intro a
      have := Submodule.finrank_lt_finrank_of_lt (show F < Bk a from (hdec.1 a).1)
      omega
    have h3 : FlagOut.nblocks o ld.1 ≤ ∑ a : Fin (FlagOut.nblocks o ld.1),
        (Module.finrank (ZMod f.1.field.p) (Bk a) - Module.finrank (ZMod f.1.field.p) F) := by
      calc FlagOut.nblocks o ld.1 = ∑ _a : Fin (FlagOut.nblocks o ld.1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => h2 a
    have h4 := Submodule.finrank_le (FlagOut.flag f.1.field.p (origDim f) o (ld.1 + 1))
    rw [Module.finrank_fin_fun] at h4
    omega
  have hperm : 3 ^ FlagOut.nblocks o ld.1 ≤ f.1.field.p ^ (Cs * origDim f) := by
    have hp2 : 2 ≤ f.1.field.p := hf.prime.two_le
    calc 3 ^ FlagOut.nblocks o ld.1 ≤ 3 ^ origDim f := Nat.pow_le_pow_right (by norm_num) hkN
      _ ≤ (f.1.field.p ^ 2) ^ origDim f := Nat.pow_le_pow_left (by nlinarith) _
      _ = f.1.field.p ^ (2 * origDim f) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right hf.prime.pos (Nat.mul_le_mul_right _ hC)
  obtain ⟨hNJ, hSBJ⟩ := sectionBound_fixJ hBS hJinv hFinv hld.disj hW hJsum hP hperm
  -- the transfer from `H_J` to `H`
  have hjoint : ∀ h : f.1.H, ∃ g ∈ Γ, ∀ v,
      emb (ρf i h *ᵥ v) = (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
        Vec f.1.field.p (origDim f)) (emb v) := by
    intro h
    obtain ⟨g, hg, hgv⟩ := GroupIso.Deg2.R2bStruct.call_to_joint (κ := fun i => i) hvd
      (fun i' hi' hk' => ⟨hi', hk', rfl, fun _ _ => rfl⟩) rfl hρf' hf.valid.reps_len hρf'
      hf.valid.perms hf.valid.reps_len h
    exact ⟨g, hg, hgv i hi hk⟩
  choose gOf hgOfH hgOf using hjoint
  let θ : f.1.H →* Γ ⧸ fixJ Γ J :=
    { toFun := fun h => QuotientGroup.mk ⟨gOf h, hgOfH h⟩
      map_one' := by
        rw [← QuotientGroup.mk_one]
        refine mk_fixJ_eq hrange fun w => ?_
        rw [← hgOf, map_one, Matrix.one_mulVec]
        rfl
      map_mul' := fun h h' => by
        rw [← QuotientGroup.mk_mul]
        refine mk_fixJ_eq hrange fun w => ?_
        rw [← hgOf, map_mul, ← Matrix.mulVec_mulVec, hgOf, hgOf]
        rfl }
  have hθs : Function.Surjective θ := by
    intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, hh⟩ := GroupIso.Deg2.R2bStruct.joint_to_call (κ := fun i => i) hvd
      (fun i' hi' hk' => ⟨hi', hk', rfl, fun _ _ => rfl⟩) rfl hρf' hf.valid.perms
      hf.valid.reps_len g hg
    refine ⟨h, ?_⟩
    show QuotientGroup.mk _ = _
    refine mk_fixJ_eq hrange fun w => ?_
    rw [← hgOf]
    exact hh i hi hk w
  have hker : θ.ker = (ρf i).ker := by
    ext h
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    show (QuotientGroup.mk _ : Γ ⧸ fixJ Γ J) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, mem_fixJ]
    constructor
    · intro hfix
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun w => ?_
      rw [Matrix.toLin'_apply, Matrix.toLin'_one, LinearMap.id_apply]
      apply hinj
      rw [hgOf]
      exact hfix _ (hrange ▸ LinearMap.mem_range_self emb w)
    · intro h1 v hv
      rw [← hrange] at hv
      obtain ⟨w, rfl⟩ := hv
      rw [← hgOf, h1, Matrix.one_mulVec]
  have e : f.1.H ⧸ (ρf i).ker ≃* Γ ⧸ fixJ Γ J :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective θ hθs)
  exact (ssb_of_sectionBound hSBJ).of_surjective e.symm.toMonoidHom e.symm.surjective

end GroupIso.Deg2.W3Convert
