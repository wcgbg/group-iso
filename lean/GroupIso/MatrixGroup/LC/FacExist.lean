import GroupIso.MatrixGroup.LC.FacBlock

/-!
# `app:matrix-links`: existence of the central product

`app:matrix-links`, proof of `app:matrix-links`. `app_matrix_links_exists` moved here unchanged from
`GroupIso.MatrixGroup.Components`.

The setting of the proof, shared with the construction (`GroupIso.MatrixGroup.LC.FacMain`), all
proved from the block steps of `GroupIso.MatrixGroup.LC.FacBlock`:

* `LCLinks.facSetting`: `O_p(H)`, `M_blk` and the blocks form a `LinksSetting`;
* `LCLinks.mblk_le`, `LCLinks.opc_conj`: `M_blk ≤ H`, `O_p(H) ⊴ H`;
* `LCLinks.central_normal`, `LCLinks.central_index`: `C = O_p(H)·[M_blk, M_blk]` is normal in
  `H` and `[N_blk : C] ≤ p^{(c₀+1)d}` (`app:matrix-links`).
-/

namespace GroupIso.MatrixGroup

namespace LCLinks

variable {c₀ : ℕ} {J : LargeCompInst} {loc : List LocalOut}

/-- The local component preimages `Ŝ_s`, indexed by the blocks. -/
abbrev LsOf (J : LargeCompInst) (loc : List LocalOut) :
    Fin (FlagOut.t J.flag) → Subgroup (GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) :=
  fun s => localS J.base.H J.flag loc s

/-- The block kernels, indexed by the blocks. -/
abbrev KsOf (J : LargeCompInst) :
    Fin (FlagOut.t J.flag) → Subgroup (GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) :=
  fun s => blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
    (FlagOut.U J.base.p J.base.d J.flag s)

/-- `O_p(H)` is normal in `H`. -/
theorem opc_conj {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) :
    ∀ h ∈ H, ∀ x ∈ opc H, h * x * h⁻¹ ∈ opc H := by
  rintro h hh _ ⟨y, hy, rfl⟩
  exact ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, (pCore_normal _ _).conj_mem y hy ⟨h, hh⟩, rfl⟩

theorem opc_le {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) : opc H ≤ H := by
  rintro _ ⟨y, -, rfl⟩; exact y.2

/-- `M_blk ≤ H`: through any block preimage, or trivially when there are no blocks (then
`d = 0`). -/
theorem mblk_le (hJ : J.Valid)
    (hloc : ∀ s < FlagOut.t J.flag, LocalSpec J.base.H J.flag c₀ s (loc.getD s none)) :
    mblk J.base.H J.flag loc ≤ J.base.H := by
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  rcases Nat.eq_zero_or_pos (FlagOut.t J.flag) with ht | ht
  · have hd : J.base.d = 0 := by
      have := flag_dim_sum J.base.H J.flag hS
      rw [← this]
      have : IsEmpty (Fin (FlagOut.t J.flag)) := by rw [ht]; infer_instance
      simp
    intro g _
    have : Subsingleton (Vec J.base.p J.base.d) := by
      rw [hd]; infer_instance
    have : g = 1 := Units.ext (LinearMap.ext fun v => Subsingleton.elim _ _)
    rw [this]; exact J.base.H.one_mem
  · intro g hg
    have hLK := localS_blockKer J.base.H J.flag hS c₀ loc 0 ht (hloc 0 ht)
    have hle : mblk J.base.H J.flag loc ≤ localS J.base.H J.flag loc 0 :=
      inf_le_right.trans (iInf_le (fun s : Fin (FlagOut.t J.flag) =>
        localS J.base.H J.flag loc s) ⟨0, ht⟩)
    exact (hLK.2.1 (hle hg)).1

/-- **The setting of `app:matrix-links`**: `O_p(H)`, `M_blk` and the blocks
satisfy the hypotheses of `LinksSetting`. -/
theorem facSetting (hc₀ : 11 ≤ c₀) (hJ : J.Valid) (hlen : loc.length = FlagOut.t J.flag)
    (hloc : ∀ s < FlagOut.t J.flag, LocalSpec J.base.H J.flag c₀ s (loc.getD s none)) :
    LinksSetting (opc J.base.H) (mblk J.base.H J.flag loc) (LsOf J loc) (KsOf J) := by
  have hMH := mblk_le hJ hloc
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  set H := J.base.H
  set o := J.flag
  have hLK := fun s : Fin (FlagOut.t o) => localS_blockKer H o hS c₀ loc s s.2 (hloc s s.2)
  have hOK : ∀ s : Fin (FlagOut.t o), opc H ≤ KsOf J s := fun s => flag_opc_le_blockKer H o hS s s.2
  have hMn : mblk H o loc ≤ nblk _ _ H o := inf_le_left
  have hMLs : ∀ s, mblk H o loc ≤ LsOf J loc s := fun s => inf_le_right.trans (iInf_le _ s)
  have hMnormal : ∀ h ∈ H, ∀ m ∈ mblk H o loc, h * m * h⁻¹ ∈ mblk H o loc :=
    links_mblk_normal H o hS hc₀ loc hlen hloc
  refine ⟨le_inf ?_ ?_, hOK, fun s => (hLK s).1, hMLs, fun s => (hLK s).2.2,
    fun m hm x hx => opc_conj H m (hMH hm) x hx,
    fun s l hl m hm => hMnormal l ((hLK s).2.1 hl).1 m hm,
    fun m hm hk => flag_faithful H o hS m (hMn hm) fun s hs => hk ⟨s, hs⟩, fun s => ?_⟩
  · exact le_iInf fun s => (hOK s).trans ((hLK s).1.trans (hLK s).2.1)
  · exact le_iInf fun s => (hOK s).trans (hLK s).1
  · have hl := hloc s s.2
    show blockKer H _ _ = localS H o loc s ∨ IsQuasisimpleMod (localS H o loc s) (blockKer H _ _)
    unfold localS
    revert hl
    cases loc.getD (↑s) none with
    | none => intro _; exact Or.inl rfl
    | some sw =>
      intro hl
      exact Or.inr hl.2.2.2.2.2.1

/-- `C = O_p(H)·[M_blk, M_blk]` is normal in `H` (`app:matrix-links`). -/
theorem central_normal (hc₀ : 11 ≤ c₀) (hJ : J.Valid) (hlen : loc.length = FlagOut.t J.flag)
    (hloc : ∀ s < FlagOut.t J.flag, LocalSpec J.base.H J.flag c₀ s (loc.getD s none)) :
    ∀ h ∈ J.base.H, ∀ c ∈ opc J.base.H ⊔ ⁅mblk J.base.H J.flag loc, mblk J.base.H J.flag loc⁆,
      h * c * h⁻¹ ∈ opc J.base.H ⊔ ⁅mblk J.base.H J.flag loc, mblk J.base.H J.flag loc⁆ := by
  have : Fact J.base.p.Prime := ⟨hJ.1.prime⟩
  have hMnormal := links_mblk_normal J.base.H J.flag hJ.2 hc₀ loc hlen hloc
  intro h hh c hc
  set O := opc J.base.H
  set M := mblk J.base.H J.flag loc
  have hle : (O ⊔ ⁅M, M⁆).map (MulAut.conj h).toMonoidHom ≤ O ⊔ ⁅M, M⁆ := by
    rw [Subgroup.map_sup, Subgroup.map_commutator]
    have hO' : O.map (MulAut.conj h).toMonoidHom ≤ O := by
      rintro _ ⟨x, hx, rfl⟩; exact opc_conj _ h hh x hx
    have hM' : M.map (MulAut.conj h).toMonoidHom ≤ M := by
      rintro _ ⟨x, hx, rfl⟩; exact hMnormal h hh x hx
    exact sup_le_sup hO' (Subgroup.commutator_mono hM' hM')
  exact hle ⟨c, hc, rfl⟩

/-- **`[N_blk : C] ≤ p^{(c₀+1)d}`** (`app:matrix-links`): `[N_blk : M_blk] ≤ p^{c₀ d}` and
`[M_blk : C] ≤ ∏_s |Z(S_s)| ≤ p^d`. -/
theorem central_index (hc₀ : 11 ≤ c₀) (hJ : J.Valid) (hlen : loc.length = FlagOut.t J.flag)
    (hloc : ∀ s < FlagOut.t J.flag, LocalSpec J.base.H J.flag c₀ s (loc.getD s none)) :
    (opc J.base.H ⊔ ⁅mblk J.base.H J.flag loc, mblk J.base.H J.flag loc⁆).relIndex
      (nblk J.base.p J.base.d J.base.H J.flag) ≤ J.base.p ^ ((c₀ + 1) * J.base.d) := by
  have hLS := facSetting hc₀ hJ hlen hloc
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  have : Finite (Module.End (ZMod J.base.p) (Vec J.base.p J.base.d)) :=
    Module.finite_of_finite (ZMod J.base.p)
  have : Finite (GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) :=
    Finite.of_injective _ Units.val_injective
  set O := opc J.base.H
  set M := mblk J.base.H J.flag loc
  have hMn : M ≤ nblk _ _ J.base.H J.flag := inf_le_left
  have hCM : O ⊔ ⁅M, M⁆ ≤ M := sup_le hLS.O_le_M (commutator_self_le M)
  have hidx := links_index hLS
  have hcen : ∏ s, centerCard (LsOf J loc s) (KsOf J s) ≤ J.base.p ^ J.base.d := by
    calc ∏ s, centerCard (LsOf J loc s) (KsOf J s) ≤
          ∏ s : Fin (FlagOut.t J.flag), J.base.p ^ FlagOut.dim _ _ J.flag s :=
          Finset.prod_le_prod fun s _ =>
            links_center_card J.base.H J.flag hS c₀ loc s s.2 (hloc s s.2)
      _ = J.base.p ^ J.base.d := by rw [Finset.prod_pow_eq_pow_sum, flag_dim_sum J.base.H J.flag hS]
  have hMidx := links_mblk_index J.base.H J.flag hS (by omega) loc hloc
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ hCM hMn]
  calc (O ⊔ ⁅M, M⁆).relIndex M * M.relIndex (nblk _ _ J.base.H J.flag) ≤
        J.base.p ^ J.base.d * J.base.p ^ (c₀ * J.base.d) :=
        Nat.mul_le_mul (hidx.trans hcen) hMidx
    _ = J.base.p ^ ((c₀ + 1) * J.base.d) := by rw [← pow_add]; congr 1; ring

end LCLinks

/-- **`app:matrix-links`**, existence (`app:matrix-links`, proof of `app:matrix-links`). For sufficiently
large `c₀` and local components satisfying item 1 of `thm:large-component`, there is a normal
central product `C = ∏ Q_I ≤ N_blk` with the support and diagonal properties of item 2 and
`[N_blk : C] ≤ p^{(c₀+1)d}`.

Proof (`c₁ = 11`): `M_blk` (`mblk`) is normal in `H` (`links_mblk_normal`) with
`[N_blk : M_blk] ≤ p^{c₀ d}` (`links_mblk_index`). The abstract argument of
`GroupIso.MatrixGroup.CentralProduct` applies with `O = O_p(H)`, `M = M_blk` and the blocks:
`C = O_p(H)·[M_blk, M_blk]` has `[M_blk : C] ≤ ∏_s |Z(S_s)| ≤ p^d` (`links_index`,
`links_center_card`, `flag_dim_sum`), and its factors `Q_I` (`links_factors`) have the support,
image and diagonal (`links_diagonal`) properties. -/
theorem app_matrix_links_exists : ∃ c₁ : ℕ, ∀ c₀ ≥ c₁, ∀ J : LargeCompInst, J.Valid →
    ∀ loc : List LocalOut, loc.length = FlagOut.t J.flag →
    (∀ s < FlagOut.t J.flag, LocalSpec J.base.H J.flag c₀ s (loc.getD s none)) →
    ∃ fac : List FactorOut, FactorSpec J.base.H J.flag c₀ loc fac := by
  classical
  refine ⟨11, fun c₀ hc₀ J hJ loc hlen hloc => ?_⟩
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  have : Finite (Module.End (ZMod J.base.p) (Vec J.base.p J.base.d)) :=
    Module.finite_of_finite (ZMod J.base.p)
  have : Finite (GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) :=
    Finite.of_injective _ Units.val_injective
  set H := J.base.H with hHdef
  set o := J.flag with hodef
  set O := opc H with hOdef
  set M := mblk H o loc with hMdef
  let Ls := LCLinks.LsOf J loc
  let Ks := LCLinks.KsOf J
  have hOconj := LCLinks.opc_conj H
  have hOK : ∀ s : Fin (FlagOut.t o), O ≤ Ks s := fun s => flag_opc_le_blockKer H o hS s s.2
  have hMn : M ≤ nblk _ _ H o := inf_le_left
  have hMLs : ∀ s, M ≤ Ls s := fun s => inf_le_right.trans (iInf_le _ s)
  have hMH : M ≤ H := LCLinks.mblk_le ⟨hV, hS⟩ hloc
  have hLS : LinksSetting O M Ls Ks := LCLinks.facSetting hc₀ ⟨hV, hS⟩ hlen hloc
  obtain ⟨F, Q, hFne, hFdisj, hQ, hQsupp, hQimg, hQcomm, hQC⟩ := links_factors hLS
  choose gsOf hgsOf using exists_liftsOK H
  have hQO : ∀ I ∈ F, ∀ q ∈ Q I, ∀ x ∈ O, q * x * q⁻¹ ∈ O := fun I hI q hq x hx =>
    hOconj q (hMH ((hQ I hI).2.1 hq)) x hx
  -- the factors as lists
  let mk : {I // I ∈ F.toList} → FactorOut := fun I =>
    (I.1.toList.map Fin.val, gsOf (Q I.1),
      gsOf (centralModSub (Q I.1) O (hQO I.1 (Finset.mem_toList.1 I.2))))
  refine ⟨F.toList.attach.map mk, ?_⟩
  have hmem : ∀ f ∈ F.toList.attach.map mk, ∃ I, ∃ hI : I ∈ F, f = (I.toList.map Fin.val,
      gsOf (Q I), gsOf (centralModSub (Q I) O (hQO I hI))) := by
    intro f hf
    obtain ⟨⟨I, hI⟩, -, rfl⟩ := List.mem_map.1 hf
    exact ⟨I, Finset.mem_toList.1 hI, rfl⟩
  have hQlift : ∀ I ∈ F, liftGroup H (gsOf (Q I)) = Q I ∧ LiftsOK _ _ H (gsOf (Q I)) := fun I hI =>
    ⟨(hgsOf _ (hQ I hI).1 ((hQ I hI).2.1.trans hMH)).2,
      (hgsOf _ (hQ I hI).1 ((hQ I hI).2.1.trans hMH)).1⟩
  have hZsub : ∀ I (hI : I ∈ F), O ≤ centralModSub (Q I) O (hQO I hI) ∧
      centralModSub (Q I) O (hQO I hI) ≤ H := fun I hI =>
    ⟨fun x hx => ⟨(hQ I hI).1 hx, fun g hg => by
      have := hQO I hI g hg x⁻¹ (O.inv_mem hx)
      have e : x * g * x⁻¹ * g⁻¹ = x * (g * x⁻¹ * g⁻¹) := by group
      rw [e]; exact O.mul_mem hx this⟩,
      fun x hx => hMH ((hQ I hI).2.1 hx.1)⟩
  have hZlift : ∀ I (hI : I ∈ F), liftGroup H (gsOf (centralModSub (Q I) O (hQO I hI))) =
      centralModSub (Q I) O (hQO I hI) ∧
      LiftsOK _ _ H (gsOf (centralModSub (Q I) O (hQO I hI))) := fun I hI =>
    ⟨(hgsOf _ (hZsub I hI).1 (hZsub I hI).2).2, (hgsOf _ (hZsub I hI).1 (hZsub I hI).2).1⟩
  -- membership of block indices
  have hmemI : ∀ (I : Finset (Fin (FlagOut.t o))) (s : ℕ), s ∈ I.toList.map Fin.val ↔
      ∃ hs : s < FlagOut.t o, (⟨s, hs⟩ : Fin (FlagOut.t o)) ∈ I := by
    intro I s
    simp only [List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨hs, h⟩; exact ⟨_, h, rfl⟩
  -- blocks in a support carry a quasisimple component
  have hqs : ∀ I ∈ F, ∀ s ∈ I, IsQuasisimpleMod (Ls s) (Ks s) := by
    intro I hI s hs
    rcases hLS.local_dich s with h | h
    · exfalso
      exact ((hQsupp I hI s).1 hs) (((hQ I hI).2.1.trans (hMLs s)).trans h.ge)
    · exact h
  have hCdef : centralC H (F.toList.attach.map mk) = O ⊔ ⁅M, M⁆ := by
    rw [← hQC]
    unfold centralC
    congr 1
    refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun I hI => ?_)
    · obtain ⟨I, hI, rfl⟩ := hmem f hf
      show liftGroup H (gsOf (Q I)) ≤ _
      rw [(hQlift I hI).1]
      exact le_iSup₂_of_le I hI le_rfl
    · have hf : mk ⟨I, Finset.mem_toList.2 hI⟩ ∈ F.toList.attach.map mk :=
        List.mem_map.2 ⟨⟨I, Finset.mem_toList.2 hI⟩, List.mem_attach _ _, rfl⟩
      refine le_iSup₂_of_le _ hf ?_
      show Q I ≤ liftGroup H (gsOf (Q I))
      rw [(hQlift I hI).1]
  have hCM : O ⊔ ⁅M, M⁆ ≤ M := sup_le hLS.O_le_M (Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact M.mul_mem (M.mul_mem (M.mul_mem ha hb) (M.inv_mem ha)) (M.inv_mem hb))
  refine
    { lifts := ?_, support := ?_, disjoint := ?_, le_nblk := ?_, quasisimple := ?_,
      center := ?_, commute := ?_, supp := ?_, image := ?_, normal := ?_, index := ?_,
      diagonal := ?_ }
  · intro f hf
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    exact ⟨(hQlift I hI).2, (hZlift I hI).2⟩
  · intro f hf
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    refine ⟨?_, (Finset.nodup_toList I).map Fin.val_injective, fun s hs => ?_⟩
    · obtain ⟨a, ha⟩ := hFne I hI
      exact List.ne_nil_of_mem (List.mem_map.2 ⟨a, Finset.mem_toList.2 ha, rfl⟩)
    · obtain ⟨hs', hsI⟩ := (hmemI I s).1 hs
      refine ⟨hs', fun hb => ?_⟩
      have hl := hloc s hs'
      cases hcase : loc.getD s none with
      | none =>
        have hLK' : Ls ⟨s, hs'⟩ = Ks ⟨s, hs'⟩ := by
          show localS H o loc s = _; unfold localS; rw [hcase]
        exact ((hQsupp I hI _).1 hsI) (((hQ I hI).2.1.trans (hMLs _)).trans hLK'.le)
      | some sw => rw [hcase] at hl; exact hl.1 hb
  · rw [List.pairwise_map]
    refine ((Finset.nodup_toList F).attach).imp fun {a b} hab s hs hs' => ?_
    obtain ⟨hs1, hsa⟩ := (hmemI a.1 s).1 hs
    obtain ⟨hs2, hsb⟩ := (hmemI b.1 s).1 hs'
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    exact Finset.disjoint_left.1 (hFdisj a.1 (Finset.mem_toList.1 a.2) b.1
      (Finset.mem_toList.1 b.2) hne) hsa hsb
  · intro f hf
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    show liftGroup H (gsOf (Q I)) ≤ _
    rw [(hQlift I hI).1]
    exact (hQ I hI).2.1.trans hMn
  · intro f hf
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    show IsQuasisimpleMod (liftGroup H (gsOf (Q I))) O
    rw [(hQlift I hI).1]
    exact (hQ I hI).2.2
  · intro f hf
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    show liftGroup H _ ≤ liftGroup H (gsOf (Q I)) ∧ ∀ q ∈ liftGroup H (gsOf (Q I)),
      q ∈ liftGroup H _ ↔ CentralMod (liftGroup H (gsOf (Q I))) O q
    rw [(hQlift I hI).1, (hZlift I hI).1]
    exact ⟨fun q hq => hq.1, fun q hq => ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩⟩
  · rw [List.pairwise_map]
    refine ((Finset.nodup_toList F).attach).imp fun {a b} hab q hq r hr => ?_
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have ha := Finset.mem_toList.1 a.2
    have hb := Finset.mem_toList.1 b.2
    change q ∈ liftGroup H (gsOf (Q a.1)) at hq
    change r ∈ liftGroup H (gsOf (Q b.1)) at hr
    rw [(hQlift _ ha).1] at hq
    rw [(hQlift _ hb).1] at hr
    exact hQcomm _ ha _ hb hne q hq r hr
  · intro f hf s hs
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    show s ∈ I.toList.map Fin.val ↔ ¬ liftGroup H (gsOf (Q I)) ≤ _
    rw [(hQlift I hI).1]
    constructor
    · intro h
      obtain ⟨hs', hsI⟩ := (hmemI I s).1 h
      exact (hQsupp I hI ⟨s, hs'⟩).1 hsI
    · intro h
      exact (hmemI I s).2 ⟨hs, (hQsupp I hI ⟨s, hs⟩).2 h⟩
  · intro f hf s hs
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    show liftGroup H (gsOf (Q I)) ⊔ _ = _
    rw [(hQlift I hI).1]
    obtain ⟨hs', hsI⟩ := (hmemI I s).1 hs
    exact hQimg I hI ⟨s, hs'⟩ hsI
  · intro h hh c hc
    rw [hCdef] at hc ⊢
    exact LCLinks.central_normal hc₀ ⟨hV, hS⟩ hlen hloc h hh c hc
  · rw [hCdef]
    exact LCLinks.central_index hc₀ ⟨hV, hS⟩ hlen hloc
  · intro f hf s hs s' hs' q hq
    obtain ⟨I, hI, rfl⟩ := hmem f hf
    change q ∈ liftGroup H (gsOf (Q I)) at hq
    rw [(hQlift I hI).1] at hq
    obtain ⟨h1, hsI⟩ := (hmemI I s).1 hs
    obtain ⟨h2, hsI'⟩ := (hmemI I s').1 hs'
    rw [links_diagonal (hQ I hI).2.2 (hOK _) (hqs I hI _ hsI) (hQimg I hI _ hsI) hq,
      links_diagonal (hQ I hI).2.2 (hOK _) (hqs I hI _ hsI') (hQimg I hI _ hsI') hq]

end GroupIso.MatrixGroup
