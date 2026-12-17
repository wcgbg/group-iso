import GroupIso.Deg2.R2.ConvAltGrp
import GroupIso.Deg2.R2.ConvAltJoint
import GroupIso.Deg2.R2.ConvBoundAux

/-!
# The conversion: correctness of the auxiliary presentation of an alternating factor

Case (iii) of Appendix `rewrite:conversion` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`), with
`thm:alternating-dominant-actions` item 2 (`thm:alternating-dominant-actions`). The hypotheses `LinHyp` and those
of `grp_rep` are read off the outputs of `thm:group-1` and `thm:alternating-dominant-actions` on
the joint matrix image of a call (`FlagOut.Spec`, `AltDomSpec`), for a converted factor with layer
data `LayerOK` whose layer is alternating with large degrees (`AltLarge`):

* `altOf`: the presentation computed by `altCore` from the call, the outputs and the layer;
* `altOf_correct`: it satisfies `PresOK` with stabilizer bound `p^{5d}`, and its kernel contains
  the kernel of the assembled auxiliary module.

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix GroupIso.Deg2.Alg2
  GroupIso.Deg2.R2bStruct GroupIso.Deg2.W3Convert

/-- **The presentation of the active factor `i` with layer `j`** (case (iii)). -/
def altOf (f : CallSt) (o : FlagOut) (alt : AltDomOut) (i j : ℕ) : AuxPres :=
  altCore f.1.field.p (origDim f) (JP.off (jpOf f) i) (f.1.d i) (vsOf o j)
    (blksOf o alt.2.2.2.2.1 j) (c0Of alt.2.2.2.2.1 (s0Of o j)) alt.2.2.2.2.2

/-! ### Indices of the blocks of a layer -/

theorem s0Of_add (o : FlagOut) (j α : ℕ) : s0Of o j + α = sIdx o j α := by
  unfold s0Of sIdx
  congr 1
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.map_append,
      List.sum_append]
    simp

theorem blksOf_length (o : FlagOut) (alt5 : List (Option AltBlockOut)) (j : ℕ) :
    (blksOf o alt5 j).length = FlagOut.nblocks o j := by simp [blksOf]

theorem blksOf_getD (o : FlagOut) (alt5 : List (Option AltBlockOut)) {j α : ℕ}
    (hα : α < FlagOut.nblocks o j) {b : AltBlockOut}
    (hb : alt5.getD (sIdx o j α) none = some b) :
    (blksOf o alt5 j).getD α (0, 0, []) = (b.1, b.2.1, b.2.2.1) := by
  rw [List.getD_eq_getElem _ _ (by simpa [blksOf] using hα)]
  simp only [blksOf, List.getElem_map, List.getElem_range, blkOf, s0Of_add, hb]
  rfl

theorem take_succ_sum {β : Type*} (l : List β) (g : β → ℕ) {s : ℕ} (hs : s < l.length) :
    ((l.take (s + 1)).map g).sum = ((l.take s).map g).sum + g l[s] := by
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hs]
  simp

theorem c0Of_eq (alt5 : List (Option AltBlockOut)) (s : ℕ) : c0Of alt5 s = altOffset alt5 s := by
  unfold c0Of altOffset
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  cases b <;> simp [szO]

/-- The offset of the block `s₀ + α` in the assembled module. -/
theorem altOffset_add (alt5 : List (Option AltBlockOut)) (s0 : ℕ) (blks : List Blk)
    (hlen : ∀ α < blks.length, s0 + α < alt5.length)
    (hb : ∀ α < blks.length, ∃ b, alt5.getD (s0 + α) none = some b ∧
      blks.getD α (0, 0, []) = (b.1, b.2.1, b.2.2.1)) :
    ∀ α ≤ blks.length, altOffset alt5 (s0 + α) = altOffset alt5 s0 + oo (aB blks) (mB blks) α
  | 0, _ => by simp [oo]
  | α + 1, hα => by
    obtain ⟨b, hb1, hb2⟩ := hb α (by omega)
    rw [← add_assoc, altOffset, take_succ_sum _ _ (hlen α (by omega)), ← altOffset,
      altOffset_add alt5 s0 blks hlen hb α (by omega), oo_succ, add_assoc]
    congr 2
    rw [List.getD_eq_getElem _ _ (hlen α (by omega))] at hb1
    rw [hb1]
    show b.1 * b.2.1 = aB blks α * mB blks α
    rw [aB, mB, hb2]

theorem altOffset_le (alt5 : List (Option AltBlockOut)) (s : ℕ) :
    altOffset alt5 s ≤ altTotal alt5 := by
  unfold altTotal altOffset
  rw [List.take_length]
  exact ((List.take_sublist s alt5).map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-! ### Coordinates of the assembled module -/

theorem embed_embed {p N c0 n o k : ℕ} (h1 : o + k ≤ n) (v : Fin k → ZMod p) :
    embed (p := p) N c0 n (embed (p := p) n o k v) = embed (p := p) N (c0 + o) k v := by
  funext c
  simp only [embed_apply]
  split_ifs with h3 h4 h5 h5 <;>
    first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega)

theorem altEmbed_eq {p : ℕ} (alt5 : List (Option AltBlockOut)) (s : ℕ) {a m : ℕ} (Y : Tens p a m) :
    altEmbed alt5 s Y = embed (p := p) (altTotal alt5) (altOffset alt5 s) (a * m) (flattenT Y) :=
  rfl

theorem dim_le_d {p d : ℕ} [Fact p.Prime] (o : FlagOut) (s : ℕ) : FlagOut.dim p d o s ≤ d := by
  unfold FlagOut.dim
  have := Submodule.finrank_le (FlagOut.U p d o s)
  rw [Module.finrank_fin_fun] at this
  omega

/-! ### The data of the alternating blocks of the layer -/

section Data

variable {c₀ Cstar : ℕ} {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}
  {o : FlagOut} {comp : LargeCompOut} {gensJ : List FMat} {alt : AltDomOut}

/-- **The deleted presentation of an alternating block of the layer**, in the coordinates of the
block records. -/
theorem blk_deleted (halt : AltDomSpec H o c₀ Cstar comp gensJ alt)
    {j : ℕ} (hj : j < FlagOut.len o) (hAL : AltLarge o alt j) {α : ℕ}
    (hα : α < FlagOut.nblocks o j) :
    ∃ (π : stabSub H (FlagOut.block p d o j α) →* Equiv.Perm (Fin (aB (blksOf o alt.2.2.2.2.1 j) α)))
      (μ : stabSub H (FlagOut.block p d o j α) →* Matrix (Fin (mB (blksOf o alt.2.2.2.2.1 j) α))
        (Fin (mB (blksOf o alt.2.2.2.2.1 j) α)) (ZMod p)),
      Nat.card (MonoidHom.mrange μ) ≤ p ^ (5 * d) ∧
      DeletedPresentation (FlagOut.flag p d o j) (FlagOut.block p d o j α)
        (stabSub H (FlagOut.block p d o j α)) (aB (blksOf o alt.2.2.2.2.1 j) α)
        (mB (blksOf o alt.2.2.2.2.1 j) α) (epsB p d (blksOf o alt.2.2.2.2.1 j) α) π μ := by
  obtain ⟨b, hb, -⟩ := hAL α hα
  obtain ⟨hs, hsI⟩ := blockIdx_sIdx o hj hα
  have hU : FlagOut.U p d o (sIdx o j α) = FlagOut.block p d o j α := by
    simp only [FlagOut.U, hsI]
  have hL : FlagOut.L p d o (sIdx o j α) = FlagOut.flag p d o j := by
    simp only [FlagOut.L, hsI]
  obtain ⟨-, -, π, μ, -, -, -, hcard, -, hdel⟩ := (halt.item2_blocks.2 _ hs).2 b hb
  have hg := blksOf_getD o alt.2.2.2.2.1 hα hb
  have e1 : b.1 = aB (blksOf o alt.2.2.2.2.1 j) α := by simp only [aB, hg]
  have e2 : b.2.1 = mB (blksOf o alt.2.2.2.2.1 j) α := by simp only [mB, hg]
  have e3 : b.2.2.1 = EB (blksOf o alt.2.2.2.2.1 j) α := by simp only [EB, hg]
  revert π μ hcard hdel
  rw [hU, hL]
  intro π μ hcard hdel
  show ∃ π μ, _ ∧ DeletedPresentation _ _ _ (aB (blksOf o alt.2.2.2.2.1 j) α)
    (mB (blksOf o alt.2.2.2.2.1 j) α) (tensLin p d (aB (blksOf o alt.2.2.2.2.1 j) α)
      (mB (blksOf o alt.2.2.2.2.1 j) α) (EB (blksOf o alt.2.2.2.2.1 j) α)) π μ
  rw [← e1, ← e2, ← e3]
  refine ⟨π, μ, hcard.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_), hdel⟩
  have := dim_le_d (p := p) (d := d) o (sIdx o j α)
  omega

end Data

/-! ### Correctness -/

theorem bsB_sum (blks : List Blk) : (bsB blks).sum = nB blks := by
  induction blks with
  | nil => simp [bsB, nB]
  | cons b blks ih =>
    simp only [bsB, nB, List.flatMap_cons, List.sum_append, List.length_append,
      List.sum_replicate, List.length_replicate, smul_eq_mul, szB] at ih ⊢
    omega

theorem bsB_pos (blks : List Blk) (hpos : ∀ α < blks.length, 0 < mB blks α) :
    ∀ s ∈ bsB blks, 0 < s := by
  intro s hs
  simp only [bsB, List.mem_flatMap, List.mem_replicate] at hs
  obtain ⟨b, hb, -, rfl⟩ := hs
  obtain ⟨α, hα, rfl⟩ := List.mem_iff_getElem.1 hb
  have := hpos α hα
  rwa [mB, List.getD_eq_getElem _ _ hα] at this

theorem corner_wf {p : ℕ} [Fact p.Prime] (c0 n : ℕ) (M : FMat) :
    WellFormedMat p 1 n n (corner p c0 n M) := by
  refine ⟨by simp [corner], fun x hx => ?_⟩
  simp only [corner, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  refine ⟨by simp, fun y hy => ?_⟩
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨k, -, rfl⟩ := hy
  exact ⟨rfl, fun z hz => by
    simp only [List.mem_singleton] at hz
    exact hz ▸ FpA.md_lt _⟩

theorem ybB_wf {p : ℕ} [Fact p.Prime] (blks : List Blk) :
    ∀ v ∈ ybB p blks, WellFormedVec p 1 (nB blks) v := by
  intro v hv
  simp only [ybB, ybBlk, List.mem_flatMap, List.mem_map, List.mem_range] at hv
  obtain ⟨α, -, c, -, rfl⟩ := hv
  exact FpA.wellFormed_vecAddP _ _ _

theorem wbB_wf {p : ℕ} [Fact p.Prime] (n : ℕ) (K : FMat) :
    ∀ v ∈ wbB p n K, WellFormedVec p 1 n v := by
  intro v hv
  rcases List.mem_append.1 (List.mem_of_mem_take hv) with hv | hv
  · exact FpLA.kernel_wellFormed _ _ _ v hv
  · rw [List.mem_replicate] at hv
    rw [hv.2]
    exact FpA.wellFormed_normVecP _ _

/-- **Correctness of the presentation of an alternating factor** (case (iii), `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`). -/
theorem altOf_correct {c₀ Cstar : ℕ} {R : RootPar} (hB : R.Bounds) {f : CallSt} (hf : Pre f R)
    {o : FlagOut} {comp : LargeCompOut} {alt : AltDomOut}
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0) {ld : LayerData} (hld : LayerOK f o i ld)
    (hAL : AltLarge o alt ld.1) :
    PresOK R.p f.1.m f.1.gens (f.1.d i) (colOf f i) (R.p ^ (5 * R.d)) (altOf f o alt i ld.1) ∧
      matKer R.p f.1.m f.1.gens (altTotal alt.2.2.2.2.1) alt.2.2.2.2.2 ≤
        presKer R.p f.1.m f.1.gens (altOf f o alt i ld.1) := by
  have hvd := vOf_le_origDim hf hB
  have hJ := jointGens_eq hf hB
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have hd : origDim f = d := hf.d_eq
  subst hd
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρf, hρf⟩ := hf.valid.rep
  obtain ⟨φ, hφ, hφg⟩ := joint_hom hvd hρf hf.valid.perms hf.valid.reps_len
  have hoe := off_add_le hvd hi hk
  set j := ld.1 with hjdef
  have hj : j < FlagOut.len o := hld.j_lt
  have hdec := ho.decomp j hj
  set blks := blksOf o alt.2.2.2.2.1 j with hblks
  have hlen : blks.length = FlagOut.nblocks o j := blksOf_length _ _ _
  set F := FlagOut.flag f.1.field.p (origDim f) o j with hF
  have hFv : F = spanVecs (decFp f.1.field.p) (origDim f) (vsOf o j) := flag_eq_vsOf o j
  set Bk : ℕ → Submodule (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)) :=
    fun α => FlagOut.block f.1.field.p (origDim f) o j α with hBk
  have hU : jBlock f i = LinearMap.range (embed (p := f.1.field.p) (origDim f)
      (JP.off (jpOf f) i) (f.1.d i)) := (range_emb hvd hi hk).symm
  set U := LinearMap.range (embed (p := f.1.field.p) (origDim f) (JP.off (jpOf f) i) (f.1.d i))
  -- the geometry of the layer
  have hFlt : ∀ α < FlagOut.nblocks o j, F < Bk α := fun α hα => (hdec.1 ⟨α, hα⟩).1
  have hBkle : ∀ α < FlagOut.nblocks o j, Bk α ≤ F ⊔ U := by
    intro α hα
    show FlagOut.block f.1.field.p (origDim f) o j α ≤ F ⊔ U
    rw [← hld.blocks α hα]
    refine sup_le le_sup_left (le_sup_of_le_right ?_)
    rintro _ ⟨v, -, rfl⟩
    exact LinearMap.mem_range_self _ _
  have hsup1 : F ⊔ ⨆ a : Fin (FlagOut.nblocks o j), Bk a =
      FlagOut.flag f.1.field.p (origDim f) o (j + 1) := hdec.2.1
  have hUle : U ≤ F ⊔ ⨆ a : Fin blks.length, Bk a := by
    rw [← hU]
    refine hld.le_flag.trans (le_of_eq ?_)
    rw [← hsup1]
    congr 1
    exact ((finCongr hlen).iSup_congr fun _ => rfl).symm
  have hindep : ∀ α < blks.length, Bk α ⊓ (F ⊔ ⨆ (β : Fin blks.length) (_ : (β : ℕ) ≠ α), Bk β) ≤ F := by
    intro α hα
    have h3 := hdec.2.2 ⟨α, hlen ▸ hα⟩
    refine le_trans (inf_le_inf_left _ (sup_le_sup_left ?_ _)) (le_of_eq h3)
    refine iSup₂_le fun β hβ => ?_
    exact le_iSup₂_of_le (⟨β, hlen ▸ β.2⟩ : Fin (FlagOut.nblocks o j))
      (fun h => hβ (congrArg Fin.val h)) le_rfl
  -- the alternating blocks
  have hdel := fun α (hα : α < blks.length) =>
    blk_deleted (p := f.1.field.p) (d := origDim f) halt hj hAL (hlen ▸ hα)
  have hLin : LinHyp f.1.field.p (origDim f) (JP.off (jpOf f) i) (f.1.d i) (vsOf o j) blks Bk := by
    refine
      { hoe := hoe
        apos := fun α hα => ?_
        mpos := fun α hα => ?_
        maps := fun α hα Y hY => ?_
        onto := fun α hα w hw => ?_
        ker := fun α hα Y hY => ?_
        bk_le := fun α hα => ?_
        ub_le := ?_
        indep := fun α hα => ?_
        disj := ?_ }
    · obtain ⟨b, hb, h5⟩ := hAL α (hlen ▸ hα)
      rw [aB, blksOf_getD o _ (hlen ▸ hα) hb]
      exact h5
    · obtain ⟨π, μ, -, hD⟩ := hdel α hα
      by_contra h0
      have hm : mB blks α = 0 := by omega
      apply (hFlt α (hlen ▸ hα)).not_ge
      intro w hw
      obtain ⟨Y, -, hYw⟩ := hD.onto w hw
      have hY0 : Y = 0 := by
        funext l k
        have hk2 : (k : ℕ) < mB blks α := k.2
        omega
      rw [hY0, map_zero, sub_zero] at hYw
      exact hYw
    · exact (hdel α hα).choose_spec.choose_spec.2.maps Y hY
    · obtain ⟨π, μ, -, hD⟩ := hdel α hα
      rw [← hFv]
      exact hD.onto w hw
    · obtain ⟨π, μ, -, hD⟩ := hdel α hα
      rw [← hFv]
      exact hD.ker Y hY
    · rw [← hFv]; exact hBkle α (hlen ▸ hα)
    · rw [← hFv]; exact hUle
    · rw [← hFv]; exact hindep α hα
    · rw [← hFv]
      have := hld.disj
      rw [hU] at this
      exact this
  -- the assembled representation
  obtain ⟨hlen6, Rasm, hRasm, hRprop⟩ := halt.item2_assembled
  let ρA : genGroup f.1.m f.1.gens →* Matrix (Fin (altTotal alt.2.2.2.2.1))
      (Fin (altTotal alt.2.2.2.2.1)) (ZMod f.1.field.p) := Rasm.comp φ
  have hρA : HomOnGens f.1.gens (alt.2.2.2.2.2.map (decMat (decFp f.1.field.p)
      (altTotal alt.2.2.2.2.1) (altTotal alt.2.2.2.2.1))) ρA := by
    intro j' hj' σ hσ
    have hjJ : j' < (jointInst f).gens.length := by rw [hJ]; simpa using hj'
    refine hRasm j' hjJ (φ ⟨σ, _⟩) ?_
    show ((φ ⟨σ, _⟩ : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
      Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) = _
    rw [hφg j' hj' σ hσ]
    congr 1
    simp only [hJ, List.getElem_map, List.getElem_range]
  have hρB0 : HomOnGens f.1.gens ((colOf f i).map (decMat (decFp f.1.field.p) (f.1.d i)
      (f.1.d i))) (ρf i) := by
    have := hρf i hi
    simpa [colOf, List.map_map, Function.comp_def] using this
  let gL : genGroup f.1.m f.1.gens →* GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)) :=
    (HJ f).subtype.comp φ
  have hemb : ∀ h v, embed (p := f.1.field.p) (origDim f) (JP.off (jpOf f) i) (f.1.d i)
      (ρf i h *ᵥ v) = (gL h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
        Vec f.1.field.p (origDim f)) (embed (p := f.1.field.p) (origDim f) (JP.off (jpOf f) i)
          (f.1.d i) v) := fun h v => hφ h i hi hk v
  have hFinv : ∀ h, ∀ w ∈ spanVecs (decFp f.1.field.p) (origDim f) (vsOf o j),
      (gL h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) w ∈
        spanVecs (decFp f.1.field.p) (origDim f) (vsOf o j) := by
    intro h w hw
    rw [← hFv] at hw ⊢
    exact ho.isFlag.invariant j hj.le (φ h).1 (φ h).2 w hw
  -- coordinates
  have hsl : ∀ α < blks.length, s0Of o j + α < alt.2.2.2.2.1.length := by
    intro α hα
    rw [s0Of_add, halt.item2_blocks.1]
    exact (blockIdx_sIdx o hj (hlen ▸ hα)).1
  have hbb : ∀ α < blks.length, ∃ b, alt.2.2.2.2.1.getD (s0Of o j + α) none = some b ∧
      blks.getD α (0, 0, []) = (b.1, b.2.1, b.2.2.1) := by
    intro α hα
    obtain ⟨b, hb, -⟩ := hAL α (hlen ▸ hα)
    exact ⟨b, by rw [s0Of_add]; exact hb, blksOf_getD o _ (hlen ▸ hα) hb⟩
  have hoff : ∀ α ≤ blks.length, altOffset alt.2.2.2.2.1 (s0Of o j + α) =
      c0Of alt.2.2.2.2.1 (s0Of o j) + oo (aB blks) (mB blks) α := by
    intro α hα
    rw [altOffset_add _ _ blks hsl hbb α hα, c0Of_eq]
  have hc0 : c0Of alt.2.2.2.2.1 (s0Of o j) + nB blks ≤ altTotal alt.2.2.2.2.1 := by
    rw [nB_eq, ← hoff _ le_rfl]
    exact altOffset_le _ _
  have hια : ∀ α < blks.length, ∀ Y : Tens f.1.field.p (aB blks α) (mB blks α),
      embed (p := f.1.field.p) (altTotal alt.2.2.2.2.1) (c0Of alt.2.2.2.2.1 (s0Of o j)) (nB blks)
        (locE (aB blks) (mB blks) (nB blks) α Y) = altEmbed alt.2.2.2.2.1 (s0Of o j + α) Y := by
    intro α hα Y
    rw [altEmbed_eq, hoff α hα.le, locE, LinearMap.comp_apply, flattenL_apply, embed_embed]
    rw [nB_eq]
    exact oo_add_le _ _ hα
  -- the blocks of the layer in the list of all blocks
  have hUs : ∀ α < blks.length,
      FlagOut.U f.1.field.p (origDim f) o (s0Of o j + α) = Bk α ∧
        FlagOut.L f.1.field.p (origDim f) o (s0Of o j + α) = F := by
    intro α hα
    have hs := (blockIdx_sIdx o hj (hlen ▸ hα)).2
    rw [s0Of_add]
    exact ⟨by simp only [FlagOut.U, hs]; rfl, by simp only [FlagOut.L, hs]; rfl⟩
  have hasm : ∀ h, ∀ α < blks.length, ∃ β < blks.length,
      (Bk α).map (gL h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
        Vec f.1.field.p (origDim f)) = Bk β ∧
      ∃ σ : Fin (aB blks α) → Fin (aB blks β), ∀ Y : Tens f.1.field.p (aB blks α) (mB blks α),
        ∃ Y' : Tens f.1.field.p (aB blks β) (mB blks β),
          ρA h *ᵥ embed (p := f.1.field.p) (altTotal alt.2.2.2.2.1)
              (c0Of alt.2.2.2.2.1 (s0Of o j)) (nB blks) (locE (aB blks) (mB blks) (nB blks) α Y) =
            embed (p := f.1.field.p) (altTotal alt.2.2.2.2.1) (c0Of alt.2.2.2.2.1 (s0Of o j))
              (nB blks) (locE (aB blks) (mB blks) (nB blks) β Y') ∧
          (∀ l, (∀ l₀, l₀ ≠ l → Y l₀ = 0) → ∀ l₀, l₀ ≠ σ l → Y' l₀ = 0) ∧
          (InAug Y → InAug Y' ∧ (gL h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
            Vec f.1.field.p (origDim f)) (epsB f.1.field.p (origDim f) blks α Y) -
              epsB f.1.field.p (origDim f) blks β Y' ∈
                spanVecs (decFp f.1.field.p) (origDim f) (vsOf o j)) := by
    intro h α hα
    obtain ⟨β, hβ⟩ := ho.permuted j hj (φ h).1 (φ h).2 ⟨α, hlen ▸ hα⟩
    have hβl : (β : ℕ) < blks.length := by have := β.2; omega
    refine ⟨β, hβl, hβ, ?_⟩
    obtain ⟨b, hb, hgb⟩ := hbb α hα
    obtain ⟨b', hb', hgb'⟩ := hbb β hβl
    have hmap : (FlagOut.U f.1.field.p (origDim f) o (s0Of o j + α)).map
        ((φ h : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
          Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
        FlagOut.U f.1.field.p (origDim f) o (s0Of o j + β) := by
      rw [(hUs α hα).1, (hUs β hβl).1]
      exact hβ
    obtain ⟨σ, hσ0⟩ := hRprop (φ h) (s0Of o j + α) (s0Of o j + β) b b' hb hb' hmap
    have hσ : ∀ Y : Tens f.1.field.p b.1 b.2.1, ∃ Y' : Tens f.1.field.p b'.1 b'.2.1,
        Rasm (φ h) *ᵥ altEmbed alt.2.2.2.2.1 (s0Of o j + α) Y =
          altEmbed alt.2.2.2.2.1 (s0Of o j + β) Y' ∧
        (∀ l, (∀ l₀, l₀ ≠ l → Y l₀ = 0) → ∀ l₀, l₀ ≠ σ l → Y' l₀ = 0) ∧
        (InAug Y → InAug Y' ∧ ((φ h).1 : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
          Vec f.1.field.p (origDim f)) (tensLin f.1.field.p (origDim f) b.1 b.2.1 b.2.2.1 Y) -
            tensLin f.1.field.p (origDim f) b'.1 b'.2.1 b'.2.2.1 Y' ∈
              spanVecs (decFp f.1.field.p) (origDim f) (vsOf o j)) := by
      intro Y
      obtain ⟨Y', h1, h2, h3⟩ := hσ0 Y
      refine ⟨Y', h1, h2, fun hY => ⟨(h3 hY).1, ?_⟩⟩
      have := (h3 hY).2
      rw [← hFv, ← (hUs β hβl).2]
      exact this
    clear hσ0
    have e1 : b.1 = aB blks α := by simp only [aB, hgb]
    have e2 : b.2.1 = mB blks α := by simp only [mB, hgb]
    have e3 : b.2.2.1 = EB blks α := by simp only [EB, hgb]
    have e1' : b'.1 = aB blks β := by simp only [aB, hgb']
    have e2' : b'.2.1 = mB blks β := by simp only [mB, hgb']
    have e3' : b'.2.2.1 = EB blks β := by simp only [EB, hgb']
    revert σ hσ
    rw [e1, e2, e3, e1', e2', e3']
    intro σ hσ
    refine ⟨σ, fun Y => ?_⟩
    obtain ⟨Y', h1, h2, h3⟩ := hσ Y
    refine ⟨Y', ?_, h2, h3⟩
    rw [hια α hα, hια β hβl]
    exact h1
  have hstab : ∀ α < blks.length, ∃ M : Set (Matrix (Fin (mB blks α)) (Fin (mB blks α))
      (ZMod f.1.field.p)), Nat.card M ≤ f.1.field.p ^ (5 * origDim f) ∧
      ∀ h, (Bk α).map (gL h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
        Vec f.1.field.p (origDim f)) = Bk α →
        ∃ π : Equiv.Perm (Fin (aB blks α)), ∃ μ ∈ M, ∀ Y : Tens f.1.field.p (aB blks α) (mB blks α),
          InAug Y → (gL h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
            Vec f.1.field.p (origDim f)) (epsB f.1.field.p (origDim f) blks α Y) -
              epsB f.1.field.p (origDim f) blks α (permTens π μ Y) ∈
                spanVecs (decFp f.1.field.p) (origDim f) (vsOf o j) := by
    intro α hα
    obtain ⟨π, μ, hcard, hD⟩ := hdel α hα
    refine ⟨(MonoidHom.mrange μ : Set _), hcard, fun h hh => ?_⟩
    let q : stabSub (jointInst f).H (Bk α) := ⟨(φ h).1, ⟨(φ h).2, hh⟩⟩
    refine ⟨π q, μ q, ⟨q, rfl⟩, fun Y hY => ?_⟩
    rw [← hFv]
    exact hD.equiv q Y hY
  obtain ⟨hrep, hker⟩ := grp_rep (N := altTotal alt.2.2.2.2.1)
    (c0 := c0Of alt.2.2.2.2.1 (s0Of o j)) (bnd := f.1.field.p ^ (5 * origDim f))
    (alt6 := alt.2.2.2.2.2) (Bm := colOf f i) hLin ρA hρA (ρf i) hρB0 gL hemb hFinv hc0 hasm
    hstab
  refine ⟨{ mats_len := ?_
            mats_wf := ?_
            Q_wf := colMatR_wf _ _ _
            S_wf := colMatR_wf _ _ _
            Y_len := LinHyp.ybB_length
            Y_wf := ybB_wf blks
            W_len := wbB_length _ _
            W_wf := wbB_wf _ _
            dim_le := hLin.n_le
            bs_sum := bsB_sum blks
            bs_pos := bsB_pos blks hLin.mpos
            QS := hLin.qs
            S_mem := fun v => LinHyp.s_mem v
            W_le := hLin.w_le
            le_W := hLin.le_w
            rep := hrep }, hker⟩
  · show (alt.2.2.2.2.2.map _).length = _
    rw [List.length_map, hlen6, hJ, List.length_map, List.length_range]
  · intro M hM
    obtain ⟨M', -, rfl⟩ := List.mem_map.1 hM
    exact corner_wf _ _ _

end GroupIso.W4Convert
