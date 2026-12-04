import GroupIso.Deg2.R2.ConvBoundAux
import GroupIso.Deg2.R2.ConvRBGeom

/-!
# The conversion: the block images of a converted factor presented by its blocks

`transport:present-each-alternating-dominant-factor-inside-auxiliary-module` (Appendix `rewrite:conversion`, cases (i)–(ii)) and the bounds of the proof of
`thm:alternating-dominant-actions`.

A converted factor whose layer is not alternating with large degrees (`AltLarge`) is presented by
its own blocks. Its blocks are conjugate, so their images `P_s` have the same order, and one of
them is bounded: a bounded block (`|P_s| ≤ p^{c₀ d_s}`), an unselected classical block
(`|P_s| < p^{6 d_s} T_cl`), or an alternating block on fewer than `5` letters
(`|P_s| ≤ 4! · p^{5 d_s}`). A large classical block cannot occur, as `D` does not move the factor.

* `unselected_card`: `|P_s| ≤ p^{6 d_s} |S_s/Z(S_s)|` for a classical local component.
* `le_blockKer_of_not_moved`: a subgroup of `H_J` fixing a factor acts trivially on the blocks of
  its layer.
* `layer_bound`: every block image of the layer has order at most `p^{(c₀ + C_* + 10) d}`.

All proved.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix

/-- **The order of an unselected classical block image** (`thm:alternating-dominant-actions`). For a
correct output of `thm:group-1` and a block `W_s` whose local component of `thm:large-component`
(item 1) is classical, `|P_s| = [P_s : S_s] |Z(S_s)| |S_s/Z(S_s)| ≤ p^{6 d_s} |S_s/Z(S_s)|`:
`[P_s : S_s] ≤ p^{5 d_s}` by item 1, and `|Z(S_s)| < p^{d_s}`.

The bound `|Z(S_s)| < p^{d_s}` is `app_matrix_homogeneous_center` for the image of `S_s` in the
block group `P_s ≤ GL(d_s, p)`, which is linearly primitive (`LCLinks.blockImg_props`). -/
theorem unselected_card {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}
    {o : FlagOut} (ho : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut} {s : ℕ}
    (hs : s < FlagOut.t o) (hloc : LocalSpec H o c₀ s (loc.getD s none))
    (hcl : IsClassicalLocal H o loc s) :
    (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex (stabSub H (FlagOut.U p d o s)) ≤
      p ^ (6 * FlagOut.dim p d o s) *
        centralQuotCard (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) := by
  classical
  obtain ⟨sg, w, hget, -⟩ := hcl
  have hloc' := hloc
  rw [hget] at hloc'
  obtain ⟨-, -, hSle, hSn, hSidx, hq, -, -⟩ := hloc'
  have hlS : localS H o loc s =
      matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
    unfold localS; rw [hget]
  rw [hlS]
  obtain ⟨bas, hb⟩ := LCLinks.exists_basOK_block H o ho hs
  have hLH : ∀ h ∈ H, (FlagOut.L p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.L p d o s := fun h hh => flag_L_map H o ho s hs h hh
  obtain ⟨hprim, himg, hnorm, hqs, hcc⟩ := LCLinks.blockImg_props H o hb hLH ho hs hSle hSn hq
  have hZ := app_matrix_homogeneous_center _ hprim _ himg hnorm hqs
  rw [Module.finrank_fin_fun] at hZ
  rw [← hcc] at hZ
  have hKS : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤
      matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := le_sup_right
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hKS hSle
  have hcard : (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex
      (matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) =
      centerCard (matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))
        (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) *
      centralQuotCard (matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))
        (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) := by
    obtain ⟨-, hN, -⟩ := hq
    unfold centerCard centralQuotCard
    rw [dite_eq_left hN, dite_eq_left hN, Subgroup.relIndex, Subgroup.index_eq_card,
      Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center _), mul_comm]
  rw [← hmul, hcard]
  calc _ ≤ (p ^ FlagOut.dim p d o s * centralQuotCard
          (matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))
          (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) * p ^ (5 * FlagOut.dim p d o s) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hZ.le) hSidx
    _ = _ := by rw [show 6 * FlagOut.dim p d o s = FlagOut.dim p d o s + 5 * FlagOut.dim p d o s
          by ring, pow_add]; ring

/-- **A product not moving a factor acts trivially on the blocks of its layer.** If `D ≤ H_J`
fixes every vector of the block `U_i` of an active factor, it lies in the kernel of every block
of the layer of `U_i`: the block is `V_j + W` with `W ≤ U_i`. -/
theorem le_blockKer_of_not_moved {R : RootPar} {f : CallSt} (hf : Pre f R) (hB : R.Bounds)
    {o : FlagOut} (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0) {ld : LayerData} (hld : LayerOK f o i ld)
    {α : ℕ} (hα : α < FlagOut.nblocks o ld.1)
    {D : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)))}
    (hDH : D ≤ GroupIso.Deg2.R2bStruct.HJ f) (hmov : ¬ MovedBy D (jBlock f i)) :
    D ≤ blockKer (GroupIso.Deg2.R2bStruct.HJ f) (FlagOut.flag f.1.field.p (origDim f) o ld.1)
      (FlagOut.block f.1.field.p (origDim f) o ld.1 α) := by
  have : Fact f.1.field.p.Prime := ⟨by
    have h := hf.prime
    rwa [show R.p = f.1.field.p by rw [hf.field]; rfl] at h⟩
  have hvd := vOf_le_origDim hf hB
  have hrange := GroupIso.Deg2.R2bStruct.range_emb hvd hi hk
  set W := (blockSub f.1.field.p (f.1.d i) ld.2.2.2 α).map
    (GroupIso.Deg2.R2bStruct.emb f i (f.1.d i) ∘ₗ
      Matrix.toLin' (decMat (decFp f.1.field.p) (f.1.d i) (f.1.d i) ld.2.1)) with hW
  have hWJ : W ≤ jBlock f i := by
    rw [← hrange]; rintro _ ⟨v, -, rfl⟩; exact LinearMap.mem_range_self _ _
  intro x hx
  have hfix : ∀ v ∈ jBlock f i, (x : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
      Vec f.1.field.p (origDim f)) v = v := by
    intro v hv
    by_contra hne
    exact hmov ⟨x, hx, v, hv, hne⟩
  have hxH := hDH hx
  have hF : (FlagOut.flag f.1.field.p (origDim f) o ld.1).map
      (x : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
      FlagOut.flag f.1.field.p (origDim f) o ld.1 := by
    refine glin_map_eq x ?_
    intro w hw
    exact ho.isFlag.invariant ld.1 hld.j_lt.le x hxH w hw
  have hWm : W.map (x : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
      Vec f.1.field.p (origDim f)) = W := by
    refine le_antisymm ?_ fun v hv => ⟨v, hv, hfix v (hWJ hv)⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [hfix v (hWJ hv)]
    exact hv
  refine ⟨hxH, ?_, hF, fun u hu => ?_⟩
  · rw [← hld.blocks α hα, Submodule.map_sup, hF, ← hW, hWm]
  · rw [← hld.blocks α hα] at hu
    obtain ⟨l, hl, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
    have e : (x : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
        (l + w) - (l + w) = ((x : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
          Vec f.1.field.p (origDim f)) l - l) := by
      rw [map_add, hfix w (hWJ hw)]; abel
    rw [e]
    refine Submodule.sub_mem _ ?_ hl
    rw [← hF]
    exact Submodule.mem_map_of_mem hl

/-- **The block images of a converted factor presented by its blocks are bounded** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, `thm:alternating-dominant-actions`). On a call with irreducible active factors and correct outputs of
`thm:group-1`, `thm:large-component` and `thm:alternating-dominant-actions` on its joint matrix
image, let `U_i` be an active factor not moved by the selected classical product `D`, with layer
data `ld`, whose layer is not alternating with large degrees. Then every block image `P_s` of the
layer has order at most `p^{(c₀ + C_* + 10) d}`. -/
theorem layer_bound {c₀ Cstar : ℕ} {R : RootPar} (hRC : R.Cstar = Cstar) (hB : R.Bounds)
    {f : CallSt} (hf : Pre f R) (hirr : IrredActive f R) {o : FlagOut} {comp : LargeCompOut}
    {alt : AltDomOut} (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0)
    (hmov : ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i))
    {ld : LayerData} (hld : LayerOK f o i ld) (hnot : ¬ AltLarge o alt ld.1) :
    ∀ α < FlagOut.nblocks o ld.1,
      (blockKer (jointInst f).H (FlagOut.flag (jointInst f).p (jointInst f).d o ld.1)
          (FlagOut.block (jointInst f).p (jointInst f).d o ld.1 α)).relIndex
        (stabSub (jointInst f).H (FlagOut.block (jointInst f).p (jointInst f).d o ld.1 α)) ≤
      R.p ^ ((c₀ + Cstar + 10) * R.d) := by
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
  have hp0 : 0 < f.1.field.p := hf.prime.pos
  have hp2 : 2 ≤ f.1.field.p := hf.prime.two_le
  show ∀ α < FlagOut.nblocks o ld.1, _ ≤ f.1.field.p ^ ((c₀ + Cs + 10) * origDim f)
  have hj := hld.j_lt
  -- a block that is not alternating with large degree
  have hex : ∃ α₀ < FlagOut.nblocks o ld.1,
      ¬ ∃ b, alt.2.2.2.2.1.getD (sIdx o ld.1 α₀) none = some b ∧ 5 ≤ b.1 := by
    unfold AltLarge at hnot
    push Not at hnot
    obtain ⟨α₀, h1, h2⟩ := hnot
    exact ⟨α₀, h1, fun ⟨b, hb, hb5⟩ => absurd hb5 (by have := h2 b hb; omega)⟩
  obtain ⟨α₀, hα₀, hbad⟩ := hex
  obtain ⟨hs₀, hidx₀⟩ := blockIdx_sIdx o hj hα₀
  set s₀ := sIdx o ld.1 α₀ with hs₀def
  have hU₀ : FlagOut.U f.1.field.p (origDim f) o s₀ =
      FlagOut.block f.1.field.p (origDim f) o ld.1 α₀ := LCLinks.U_eq_of_idx o hidx₀
  have hL₀ : FlagOut.L f.1.field.p (origDim f) o s₀ =
      FlagOut.flag f.1.field.p (origDim f) o ld.1 := LCLinks.L_eq_of_idx o hidx₀
  have hLH : ∀ h ∈ GroupIso.Deg2.R2bStruct.HJ f, (FlagOut.L f.1.field.p (origDim f) o s₀).map
      (h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
      FlagOut.L f.1.field.p (origDim f) o s₀ := fun h hh => flag_L_map _ o ho s₀ hs₀ h hh
  -- dimensions
  have hds : FlagOut.dim f.1.field.p (origDim f) o s₀ ≤ origDim f := by
    unfold FlagOut.dim
    have := Submodule.finrank_le (FlagOut.U f.1.field.p (origDim f) o s₀)
    rw [Module.finrank_fin_fun] at this
    omega
  have hds' : FlagOut.dim (jointInst f).p (jointInst f).d o s₀ ≤ origDim f := hds
  have hN1 : 1 ≤ origDim f := by
    by_contra h0
    have hlt : FlagOut.L f.1.field.p (origDim f) o s₀ < FlagOut.U f.1.field.p (origDim f) o s₀ :=
      (flag_U_le (jointInst f).H o ho s₀ hs₀).1
    obtain ⟨u, -, huL⟩ := IsConcreteLE.exists_of_lt hlt
    have hu0 : u = 0 := funext fun k => absurd k.2 (by omega)
    rw [hu0] at huL
    exact huL (Submodule.zero_mem _)
  have hpow : ∀ a b, a ≤ b → f.1.field.p ^ a ≤ f.1.field.p ^ b := fun a b h =>
    Nat.pow_le_pow_right hp0 h
  -- the bound for the block `s₀`
  have hbound₀ : (blockKer (jointInst f).H (FlagOut.L f.1.field.p (origDim f) o s₀)
      (FlagOut.U f.1.field.p (origDim f) o s₀)).relIndex
      (stabSub (jointInst f).H (FlagOut.U f.1.field.p (origDim f) o s₀)) ≤
      f.1.field.p ^ ((c₀ + Cs + 10) * origDim f) := by
    obtain ⟨-, hblk⟩ := halt.item2_blocks
    obtain ⟨hiff, hdata⟩ := hblk s₀ hs₀
    cases hget : alt.2.2.2.2.1.getD s₀ none with
    | some b =>
      have hb5 : b.1 < 5 := by
        by_contra h
        exact hbad ⟨b, hget, by omega⟩
      obtain ⟨-, -, π, μ, -, -, -, hμ, -, hD⟩ := hdata b hget
      have h1 := relIndex_le_of_deleted hLH hD
      have h2 : b.1.factorial ≤ 24 := by
        have := Nat.factorial_le (show b.1 ≤ 4 by omega)
        simpa [Nat.factorial] using this
      calc _ ≤ b.1.factorial * Nat.card (MonoidHom.mrange μ) := h1
        _ ≤ 2 ^ 5 * f.1.field.p ^ (5 * origDim f) :=
            Nat.mul_le_mul (h2.trans (by norm_num)) (hμ.trans (hpow _ _ (by omega)))
        _ ≤ f.1.field.p ^ 5 * f.1.field.p ^ (5 * origDim f) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp2 5)
        _ = f.1.field.p ^ (5 + 5 * origDim f) := (pow_add _ _ _).symm
        _ ≤ _ := hpow _ _ (by nlinarith)
    | none =>
      have hnalt : ¬ IsAltLocal (jointInst f).H o comp.1 s₀ := by
        rw [hiff, hget]; simp
      have hloc := hcomp.item1 s₀ hs₀
      cases hlget : comp.1.getD s₀ none with
      | none =>
        rw [hlget] at hloc
        calc _ ≤ f.1.field.p ^ (c₀ * FlagOut.dim f.1.field.p (origDim f) o s₀) := hloc
          _ ≤ _ := hpow _ _ (by nlinarith)
      | some sw =>
        obtain ⟨sg, w⟩ := sw
        have hloc' := hloc
        rw [hlget] at hloc'
        obtain ⟨-, -, -, -, -, -, -, hstd⟩ := hloc'
        have hlS : localS (jointInst f).H o comp.1 s₀ = matGroup f.1.field.p (origDim f) sg ⊔
            blockKer (jointInst f).H (FlagOut.L f.1.field.p (origDim f) o s₀)
              (FlagOut.U f.1.field.p (origDim f) o s₀) := by
          unfold localS; rw [hlget]; rfl
        obtain ⟨x, hx, hN, ρ, hρ, hP⟩ := hstd
        rcases hP with hcl | ⟨m', hm'⟩
        · have hcl' : IsClassicalLocal (jointInst f).H o comp.1 s₀ :=
            ⟨sg, w, hlget, by rw [hlS]; exact ⟨x, hx, hN, ρ, hρ, hcl⟩⟩
          have hsmall : centralQuotCard (localS (jointInst f).H o comp.1 s₀)
              (blockKer (jointInst f).H (FlagOut.L f.1.field.p (origDim f) o s₀)
                (FlagOut.U f.1.field.p (origDim f) o s₀)) ≤
              f.1.field.p ^ (Cs * origDim f) := by
            by_contra hbig
            push Not at hbig
            obtain ⟨fa, hfa, hsel, hsfa⟩ := hcomp.item3.covers s₀ hs₀ hcl' hbig
            have hnot := (hcomp.item2.supp fa hfa s₀ hs₀).1 hsfa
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
            have hK := le_blockKer_of_not_moved hf hB ho hi hk hld hα₀ hDH hmov
            show factorQ (jointInst f).H fa ≤ blockKer (GroupIso.Deg2.R2bStruct.HJ f)
              (FlagOut.L f.1.field.p (origDim f) o s₀) (FlagOut.U f.1.field.p (origDim f) o s₀)
            rw [hL₀, hU₀]
            exact hQD.trans hK
          have h1 := unselected_card ho hs₀ hloc hcl'
          calc _ ≤ f.1.field.p ^ (6 * FlagOut.dim f.1.field.p (origDim f) o s₀) *
                f.1.field.p ^ (Cs * origDim f) := h1.trans (Nat.mul_le_mul_left _ hsmall)
            _ ≤ f.1.field.p ^ (6 * origDim f) * f.1.field.p ^ (Cs * origDim f) :=
                Nat.mul_le_mul_right _ (hpow _ _ (by omega))
            _ = f.1.field.p ^ (6 * origDim f + Cs * origDim f) := (pow_add _ _ _).symm
            _ ≤ _ := hpow _ _ (by nlinarith)
        · exfalso
          exact hnalt ⟨sg, w, hlget, by rw [hlS]; exact ⟨x, hx, hN, ρ, hρ, m', hm'⟩⟩
  -- transfer to every block of the layer
  intro α hα
  obtain ⟨h, hh, hmap⟩ : ∃ h ∈ GroupIso.Deg2.R2bStruct.HJ f,
      (FlagOut.block f.1.field.p (origDim f) o ld.1 α₀).map
        (h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
      FlagOut.block f.1.field.p (origDim f) o ld.1 α := ho.transitive ld.1 hj ⟨α₀, hα₀⟩ ⟨α, hα⟩
  have hF : (FlagOut.flag f.1.field.p (origDim f) o ld.1).map
      (h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
      FlagOut.flag f.1.field.p (origDim f) o ld.1 := by
    rw [← hL₀]; exact hLH h hh
  show (blockKer (GroupIso.Deg2.R2bStruct.HJ f) (FlagOut.flag f.1.field.p (origDim f) o ld.1)
      (FlagOut.block f.1.field.p (origDim f) o ld.1 α)).relIndex
      (stabSub (GroupIso.Deg2.R2bStruct.HJ f) (FlagOut.block f.1.field.p (origDim f) o ld.1 α)) ≤ _
  rw [relIndex_conj hh hmap hF, ← hU₀, ← hL₀]
  exact hbound₀

end GroupIso.Deg2.W3Convert
