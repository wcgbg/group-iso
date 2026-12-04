import GroupIso.MatrixGroup.LC.SelClassical
import GroupIso.MatrixGroup.LC.SelBlocks

/-!
# `thm:large-component`, item 3: `D ⊴ G` and the large classical components

The two arguments of item 3 of `thm:large-component` (proof `thm:large-component`), for local outputs satisfying item 1 and factors satisfying item 2. They prove
`GroupIso.MatrixGroup.LC.selected_normal` and `GroupIso.MatrixGroup.LC.selected_covers`.

* `factor_block_cqIso`: a factor `Q_I` and the local component `S_s` of a block `s ∈ I` have
  isomorphic simple central quotients (`thm:large-component`).
* `selectedD_conj` (`thm:large-component`: "Conjugation by `G` permutes the factors, preserving the
  classical type and their orders. Thus `D ⊴ G`."): for `h ∈ H`, `h Q_I h⁻¹` is a factor
  `Q_{I'}` (`factor_conj_eq_mod`) with the same central quotient. If `Q_I` is selected, its block
  components are classical of natural dimension `≥ 64`, hence not alternating
  (`cqNonalt_of_classical`); so every block component of `Q_{I'}` has a nonalternating central
  quotient and is classical (`isClassicalLocal_of_cqNonalt`), and `Q_{I'}` is selected.
* `localS_le_nblk_sup` (`thm:large-component`): a classical `S_s` with `|S_s/Z(S_s)| > p^{C_* d}`,
  `C_* ≥ 2`, lies in `N_blk·Ker_s`; otherwise `S_s/Z(S_s)` is a nonalternating simple quotient of
  the image of `Ŝ_s` in `Sym(blocks)`, of order `< 3^t ≤ 3^d ≤ p^{2d}` ([GMP17, Prop 6.1]).
* `centralC_not_le_blockKer` (`thm:large-component`): then `C` acts nontrivially on the block `s`
  when `C_* ≥ c₀ + 1`; otherwise `S_s/Ker_s` is a quotient of `(N_blk ∩ Ŝ_s)/(C ∩ Ŝ_s)`, of order
  at most `[N_blk : C] ≤ p^{(c₀+1)d}`.
* `exists_selected_of_classical` (`thm:large-component`): the factor acting nontrivially on `s` is
  selected.

Everything is proved; the only cited axiom is `Cited.gmp17_simpleSection_bound` (depends on
CFSG), through `card_lt_three_pow_of_perm`, as in the paper (`thm:large-component`).
-/

namespace GroupIso.MatrixGroup.LCSel

open Module GroupIso.MatrixGroup

section Pre

variable {p d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))}

/-- `O_p(H)` lies in `H`. -/
theorem opc_le : opc H ≤ H := by rintro _ ⟨y, -, rfl⟩; exact y.2

/-- The product of the factors, indexed by positions in the list. -/
theorem iSup_factorQ_eq (fac : List FactorOut) :
    (⨆ f ∈ fac, factorQ H f) = ⨆ i : Fin fac.length, factorQ H fac[i] := by
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact le_iSup_of_le (f := fun i : Fin fac.length => factorQ H fac[i]) ⟨i, hi⟩ le_rfl
  · exact iSup_le fun i => le_iSup₂_of_le (f := fun f (_ : f ∈ fac) => factorQ H f) fac[i]
      (List.getElem_mem _) le_rfl

/-- A factor lies in `H`. -/
theorem factorQ_le {f : FactorOut} (hf : LiftsOK p d H f.2.1) : factorQ H f ≤ H :=
  sup_le (Alg.matGroup_le_of_liftsOK hf) opc_le

end Pre

section Main

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- `O_p(H)` is normalised by `H`. -/
theorem opc_conj {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H) {x : GLin (ZMod p) (Vec p d)}
    (hx : x ∈ opc H) : h * x * h⁻¹ ∈ opc H := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, (pCore_normal _ _).conj_mem y hy ⟨h, hh⟩, rfl⟩

instance opc_subgroupOf_normal : ((opc H).subgroupOf H).Normal :=
  ⟨fun _ hn g => Subgroup.mem_subgroupOf.2 (opc_conj g.2 (Subgroup.mem_subgroupOf.1 hn))⟩

theorem opc_map_conj {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H) :
    (opc H).map (MulAut.conj h).toMonoidHom = opc H := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply] using opc_conj hh hy
  · intro y hy
    refine ⟨h⁻¹ * y * h, ?_, ?_⟩
    · have := opc_conj (H.inv_mem hh) hy
      rwa [inv_inv] at this
    · simp [MulAut.conj_apply]; group

/-- The local component of an unbounded block is quasisimple modulo the block kernel. -/
theorem isQuasisimpleMod_localS {c₀ : ℕ} {loc : List LocalOut} {s : ℕ}
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hunb : ¬ IsBoundedBlock H o c₀ s) :
    IsQuasisimpleMod (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) := by
  unfold localS
  revert hloc
  cases loc.getD s none with
  | none => intro hloc; exact absurd hloc hunb
  | some sw => intro hloc; exact hloc.2.2.2.2.2.1

/-- **A factor and the local component of a block of its support have isomorphic simple central
quotients** (`thm:large-component`). -/
theorem factor_block_cqIso (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut}
    {fac : List FactorOut} (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    (hfac : FactorSpec H o c₀ loc fac) {f : FactorOut} (hf : f ∈ fac) {s : ℕ} (hs : s ∈ f.1) :
    CQIso (factorQ H f) (opc H) (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) := by
  obtain ⟨hst, hunb⟩ := (hfac.support f hf).2.2 s hs
  have himg := hfac.image f hf s hs
  exact cqIso_of_sup (himg ▸ le_sup_left) (flag_opc_le_blockKer H o hS s hst)
    (localS_blockKer H o hS c₀ loc s hst (hloc s hst)).1 himg (hfac.quasisimple f hf)
    (isQuasisimpleMod_localS (hloc s hst) hunb)

/-- The central quotient of a factor with a classical block (for `c₀ ≥ 69`) is not
alternating. -/
theorem factor_cqNonalt (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 69 ≤ c₀)
    {loc : List LocalOut} {fac : List FactorOut}
    (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    (hfac : FactorSpec H o c₀ loc fac) {f : FactorOut} (hf : f ∈ fac) {s : ℕ} (hs : s ∈ f.1)
    (hcl : IsClassicalLocal H o loc s) : CQNonalt (factorQ H f) (opc H) := by
  obtain ⟨hst, -⟩ := (hfac.support f hf).2.2 s hs
  exact (factor_block_cqIso hS hloc hfac hf hs).symm.nonalt
    (cqNonalt_of_classical hS hc₀ hst (hloc s hst) hcl)

/-- A factor with a nonalternating central quotient has classical blocks only (`thm:large-component`). -/
theorem factor_classical (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut}
    {fac : List FactorOut} (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    (hfac : FactorSpec H o c₀ loc fac) {f : FactorOut} (hf : f ∈ fac)
    (hna : CQNonalt (factorQ H f) (opc H)) : ∀ s ∈ f.1, IsClassicalLocal H o loc s := by
  intro s hs
  obtain ⟨hst, hunb⟩ := (hfac.support f hf).2.2 s hs
  exact isClassicalLocal_of_cqNonalt (hloc s hst) hunb
    ((factor_block_cqIso hS hloc hfac hf hs).nonalt hna)

/-! ### `D ⊴ G` -/

/-- **Conjugation by `H` permutes the factors** (`thm:large-component`). -/
theorem factor_conj_mem {c₀ : ℕ} {loc : List LocalOut} {fac : List FactorOut}
    (hfac : FactorSpec H o c₀ loc fac) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H) {f : FactorOut}
    (hf : f ∈ fac) : ∃ f' ∈ fac, (factorQ H f).map (MulAut.conj h).toMonoidHom = factorQ H f' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  let Q : Fin fac.length → Subgroup (GLin (ZMod p) (Vec p d)) := fun j => factorQ H fac[j]
  have hQH : ∀ j, Q j ≤ H := fun j => factorQ_le (hfac.lifts _ (List.getElem_mem _)).1
  have hcomm : ∀ j k, j ≠ k → ∀ x ∈ Q j, ∀ y ∈ Q k, x * y * x⁻¹ * y⁻¹ ∈ opc H := by
    intro j k hjk x hx y hy
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hfac.commute j k j.2 k.2 hlt x hx y hy
    · have := List.pairwise_iff_getElem.1 hfac.commute k j k.2 j.2 hlt y hy x hx
      have e : x * y * x⁻¹ * y⁻¹ = (y * x * y⁻¹ * x⁻¹)⁻¹ := by group
      rw [e]; exact (opc H).inv_mem this
  have hnorm : ∀ b ∈ H, ∀ c ∈ opc H ⊔ ⨆ j, Q j, b * c * b⁻¹ ∈ opc H ⊔ ⨆ j, Q j := by
    have hC : opc H ⊔ ⨆ j, Q j = centralC H fac := by
      rw [centralC, iSup_factorQ_eq]
    rw [hC]
    exact hfac.normal
  obtain ⟨k, hk⟩ := factor_conj_eq_mod (opc H) H Q opc_le (fun _ => le_sup_right) hQH
    (fun j => hfac.quasisimple _ (List.getElem_mem _)) hcomm hnorm hh ⟨i, hi⟩
  exact ⟨fac[k], List.getElem_mem _, hk⟩

/-- **The conjugate of a selected factor is selected** (`thm:large-component`). -/
theorem isSelected_conj (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 69 ≤ c₀) {C_star : ℕ}
    {loc : List LocalOut} {fac : List FactorOut}
    (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    (hfac : FactorSpec H o c₀ loc fac) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {f f' : FactorOut} (hf : f ∈ fac) (hf' : f' ∈ fac)
    (hff' : (factorQ H f).map (MulAut.conj h).toMonoidHom = factorQ H f')
    (hsel : IsSelected H o C_star loc f) : IsSelected H o C_star loc f' := by
  obtain ⟨-, hNf, -⟩ := hfac.quasisimple f hf
  have hiso : CQIso (factorQ H f) (opc H) (factorQ H f') (opc H) := by
    have := cqIso_map_conj h (factorQ H f) (opc H)
    rwa [hff', opc_map_conj hh] at this
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (hfac.support f hf).1
  refine ⟨factor_classical hS hloc hfac hf' (hiso.nonalt
    (factor_cqNonalt hS hc₀ hloc hfac hf hs (hsel.1 s hs))), ?_⟩
  rw [← hiso.card_eq]
  exact hsel.2

/-- **`D ⊴ G`** (`thm:large-component`). -/
theorem selectedD_conj (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 69 ≤ c₀) (C_star : ℕ)
    {loc : List LocalOut} {fac : List FactorOut}
    (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    (hfac : FactorSpec H o c₀ loc fac) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {x : GLin (ZMod p) (Vec p d)} (hx : x ∈ selectedD H o C_star loc fac) :
    h * x * h⁻¹ ∈ selectedD H o C_star loc fac := by
  have hle : selectedD H o C_star loc fac ≤
      (selectedD H o C_star loc fac).comap (MulAut.conj h).toMonoidHom := by
    refine sup_le (fun y hy => ?_) (iSup₂_le fun f hf => iSup_le fun hsel => ?_)
    · show (MulAut.conj h).toMonoidHom y ∈ selectedD H o C_star loc fac
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact le_sup_left (a := opc H) (opc_conj hh hy)
    · rw [← Subgroup.map_le_iff_le_comap]
      obtain ⟨f', hf', hff'⟩ := factor_conj_mem hfac hh hf
      rw [hff']
      have hsel' := isSelected_conj hS hc₀ hloc hfac hh hf hf' hff' hsel
      exact le_sup_of_le_right (le_iSup₂_of_le (f := fun g (_ : g ∈ fac) =>
        ⨆ (_ : IsSelected H o C_star loc g), factorQ H g) f' hf' (le_iSup_of_le hsel' le_rfl))
  have := hle hx
  simpa [MulAut.conj_apply] using this

/-! ### The large classical components survive in `D` -/

/-- The group `GL(F_p^d)` is finite. -/
theorem finite_glin : Finite (GLin (ZMod p) (Vec p d)) := by
  have : Finite (Module.End (ZMod p) (Vec p d)) := Module.finite_of_finite (ZMod p)
  exact Finite.of_injective _ Units.val_injective

/-- **`S_s ≤ N_s`** (`thm:large-component`). If the local component `S_s` of block `s` is
quasisimple with nonalternating central quotient of order `> p^{C_* d}`, `C_* ≥ 2`, then
`Ŝ_s ≤ N_blk·Ker_s`. Otherwise the image of `N_blk ∩ Ŝ_s` in `S_s` is a proper normal subgroup,
hence central, so `S_s/Z(S_s)` is a simple quotient of the image of `Ŝ_s` in the permutation
group of the blocks; by [GMP17, Prop 6.1] its order is `< 3^t ≤ 3^d ≤ p^{2d}`. -/
theorem localS_le_nblk_sup (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ} (hC : 2 ≤ C_star)
    {loc : List LocalOut} {s : ℕ} (hs : s < FlagOut.t o)
    (hloc : LocalSpec H o c₀ s (loc.getD s none))
    (hqs : IsQuasisimpleMod (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)))
    (hna : CQNonalt (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)))
    (hbig : p ^ (C_star * d) < centralQuotCard (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    localS H o loc s ≤ nblk p d H o ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
  by_contra hnot
  obtain ⟨hKS, hSstab, -⟩ := localS_blockKer H o hS c₀ loc s hs hloc
  obtain ⟨-, hN, hq⟩ := hqs
  have hSH : localS H o loc s ≤ H := fun x hx => (hSstab hx).1
  have ht : 0 < FlagOut.t o := lt_of_le_of_lt (Nat.zero_le _) hs
  set S := localS H o loc s with hSdef
  set K := blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) with hKdef
  let φ : S →* Equiv.Perm (blockSet p d o) := (blockPerm hS).comp (Subgroup.inclusion hSH)
  let ψ : S →* CQ S K := (QuotientGroup.mk' (Subgroup.center (S ⧸ K.subgroupOf S))).comp
    (QuotientGroup.mk' (K.subgroupOf S))
  have hψ : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  -- the image of `N_blk ∩ Ŝ_s` in `S_s` is central
  let M : Subgroup (S ⧸ K.subgroupOf S) :=
    ((nblk p d H o).subgroupOf S).map (QuotientGroup.mk' (K.subgroupOf S))
  have hMn : M.Normal := by
    have : ((nblk p d H o).subgroupOf S).Normal := ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact nblk_conj hS ht (hSH g.2) hn⟩
    exact this.map _ (QuotientGroup.mk'_surjective _)
  have hMtop : M ≠ ⊤ := by
    intro htop
    apply hnot
    intro y hy
    have hmem : (QuotientGroup.mk' (K.subgroupOf S) ⟨y, hy⟩) ∈ M := htop ▸ Subgroup.mem_top _
    obtain ⟨n, hn, hny⟩ := hmem
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf] at hny
    have e : y = (n : GLin (ZMod p) (Vec p d)) * ((n⁻¹ * ⟨y, hy⟩ : S) : GLin (ZMod p) (Vec p d)) := by
      simp
    rw [e]
    exact Subgroup.mul_mem_sup (Subgroup.mem_subgroupOf.1 hn) hny
  have hMc := hq.le_center_of_normal hMn hMtop
  have hker : φ.ker ≤ ψ.ker := by
    intro x hx
    have hxn : (x : GLin (ZMod p) (Vec p d)) ∈ nblk p d H o := mem_nblk_of_blockPerm hS hx
    have : QuotientGroup.mk' (K.subgroupOf S) x ∈ Subgroup.center (S ⧸ K.subgroupOf S) :=
      hMc ⟨x, Subgroup.mem_subgroupOf.2 hxn, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact this
  obtain ⟨_, hna'⟩ := hna
  have hlt := card_lt_three_pow_of_perm φ ψ hψ hker hq.2 (fun n _ => hna' n)
  rw [← centralQuotCard_eq_card] at hlt
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h3 : 3 ^ Fintype.card (blockSet p d o) ≤ p ^ (C_star * d) := by
    calc 3 ^ Fintype.card (blockSet p d o) ≤ 3 ^ d := by
          rw [Fintype.card_coe]
          exact Nat.pow_le_pow_right (by norm_num) (card_blockSet_le hS)
      _ ≤ (p ^ 2) ^ d := Nat.pow_le_pow_left (by nlinarith) d
      _ = p ^ (2 * d) := by rw [← pow_mul]
      _ ≤ p ^ (C_star * d) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d hC)
  omega

/-- **`C` acts nontrivially on the block** (`thm:large-component`). If moreover
`Ŝ_s ≤ N_blk·Ker_s` and `C_* ≥ c₀ + 1`, then `C ≰ Ker_s`: otherwise `S_s/Ker_s` is a quotient of
`(N_blk ∩ Ŝ_s)/(C ∩ N_blk ∩ Ŝ_s)`, whose order is at most `[N_blk : C] ≤ p^{(c₀+1)d}`. -/
theorem centralC_not_le_blockKer (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ}
    (hC : c₀ + 1 ≤ C_star) {loc : List LocalOut} {fac : List FactorOut}
    (hfac : FactorSpec H o c₀ loc fac) {s : ℕ} (hs : s < FlagOut.t o)
    (hloc : LocalSpec H o c₀ s (loc.getD s none))
    (hSN : localS H o loc s ≤ nblk p d H o ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))
    (hqs : IsQuasisimpleMod (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)))
    (hbig : p ^ (C_star * d) < centralQuotCard (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    ¬ centralC H fac ≤ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
  intro hCK
  have := finite_glin (p := p) (d := d)
  obtain ⟨hKS, hSstab, -⟩ := localS_blockKer H o hS c₀ loc s hs hloc
  obtain ⟨-, hN, -⟩ := hqs
  set S := localS H o loc s with hSdef
  set K := blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) with hKdef
  set St := stabSub H (FlagOut.U p d o s) with hStdef
  set A := nblk p d H o ⊓ S with hAdef
  have hAS : A ≤ S := inf_le_right
  have hAN : A ≤ nblk p d H o := inf_le_left
  have hNSt : nblk p d H o ≤ St := nblk_le_stab hs
  have hKSt : K ≤ St := hKS.trans hSstab
  let ρ : A →* S ⧸ K.subgroupOf S := (QuotientGroup.mk' (K.subgroupOf S)).comp
    (Subgroup.inclusion hAS)
  -- `ρ` is onto: `Ŝ_s ⊆ N_blk·Ker_s`
  have hρ : Function.Surjective ρ := by
    intro z
    induction z using QuotientGroup.induction_on with
    | H y =>
      have hKn : (K.subgroupOf St).Normal := ⟨fun k hk l => by
        rw [Subgroup.mem_subgroupOf] at hk ⊢
        exact blockKer_conj H o hS s hs l.2 hk⟩
      have hy : (⟨y, hSstab y.2⟩ : St) ∈ (nblk p d H o).subgroupOf St ⊔ K.subgroupOf St := by
        rw [← Subgroup.subgroupOf_sup hNSt hKSt]
        exact Subgroup.mem_subgroupOf.2 (hSN y.2)
      obtain ⟨n, hn, k, hk, hnk⟩ := Subgroup.mem_sup_of_normal_right.1 hy
      have hnk' : (n : GLin (ZMod p) (Vec p d)) * k = y := congrArg Subtype.val hnk
      have hnS : (n : GLin (ZMod p) (Vec p d)) ∈ S := by
        have : (n : GLin (ZMod p) (Vec p d)) = y * (k : GLin (ZMod p) (Vec p d))⁻¹ := by
          rw [← hnk']; group
        rw [this]
        exact S.mul_mem y.2 (S.inv_mem (hKS (Subgroup.mem_subgroupOf.1 hk)))
      refine ⟨⟨n, Subgroup.mem_subgroupOf.1 hn, hnS⟩, ?_⟩
      show QuotientGroup.mk (Subgroup.inclusion hAS ⟨n, _⟩) = QuotientGroup.mk y
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have : ((Subgroup.inclusion hAS ⟨(n : GLin (ZMod p) (Vec p d)),
          Subgroup.mem_subgroupOf.1 hn, hnS⟩)⁻¹ * y : S) = (k : GLin (ZMod p) (Vec p d)) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
        rw [← hnk']; group
      rw [this]
      exact Subgroup.mem_subgroupOf.1 hk
  -- its kernel contains `C ∩ A`
  have hker : (centralC H fac).subgroupOf A ≤ ρ.ker := by
    intro a ha
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact hCK (Subgroup.mem_subgroupOf.1 ha)
  have hcard : Nat.card (S ⧸ K.subgroupOf S) ≤ (centralC H fac).relIndex (nblk p d H o) := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).toEquiv,
      ← Subgroup.index_eq_card]
    calc ρ.ker.index ≤ ((centralC H fac).subgroupOf A).index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
            (Subgroup.index_dvd_of_le hker)
      _ = (centralC H fac).relIndex A := rfl
      _ ≤ (centralC H fac).relIndex (nblk p d H o) :=
          Subgroup.relIndex_le_of_le_right hAN Subgroup.index_ne_zero_of_finite
  have hcq : centralQuotCard S K ≤ Nat.card (S ⧸ K.subgroupOf S) := by
    rw [centralQuotCard_eq_card]
    exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
  have hidx := hfac.index
  have hpow : p ^ ((c₀ + 1) * d) ≤ p ^ (C_star * d) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_right d hC)
  omega

/-- **The large classical components survive in `D`** (`thm:large-component`). For `c₀ ≥ 69` and
`C_* ≥ c₀ + 1`: if the local component of block `s` is classical with
`|S_s/Z(S_s)| > p^{C_* d}`, then `S_s ≤ N_s` (`localS_le_nblk_sup`), `C` acts nontrivially on
the block (`centralC_not_le_blockKer`), so `s` lies in the support of a factor `Q_I`; its central
quotient is that of `S_s` (`factor_block_cqIso`), so it is large and not alternating, and all
its block components are classical (`factor_classical`): `Q_I` is selected. -/
theorem exists_selected_of_classical (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ}
    (hc₀ : 69 ≤ c₀) (hC : c₀ + 1 ≤ C_star) {loc : List LocalOut} {fac : List FactorOut}
    (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    (hfac : FactorSpec H o c₀ loc fac) {s : ℕ} (hs : s < FlagOut.t o)
    (hcl : IsClassicalLocal H o loc s)
    (hbig : p ^ (C_star * d) < centralQuotCard (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    ∃ f ∈ fac, IsSelected H o C_star loc f ∧ s ∈ f.1 := by
  have hunb : ¬ IsBoundedBlock H o c₀ s := by
    obtain ⟨sg, w, hsw, -⟩ := hcl
    have := hloc s hs
    rw [hsw] at this
    exact this.1
  have hqs := isQuasisimpleMod_localS (hloc s hs) hunb
  have hna := cqNonalt_of_classical hS hc₀ hs (hloc s hs) hcl
  have hSN := localS_le_nblk_sup hS (by omega) hs (hloc s hs) hqs hna hbig
  have hCK := centralC_not_le_blockKer hS hC hfac hs (hloc s hs) hSN hqs hbig
  have hex : ∃ f ∈ fac, ¬ factorQ H f ≤ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
    by_contra hno
    apply hCK
    refine sup_le (flag_opc_le_blockKer H o hS s hs) (iSup₂_le fun f hf => ?_)
    by_contra h
    exact hno ⟨f, hf, h⟩
  obtain ⟨f, hf, hfK⟩ := hex
  have hsf : s ∈ f.1 := (hfac.supp f hf s hs).2 hfK
  have hiso := factor_block_cqIso hS hloc hfac hf hsf
  refine ⟨f, hf, ⟨factor_classical hS hloc hfac hf (hiso.symm.nonalt hna), ?_⟩, hsf⟩
  rw [hiso.card_eq]
  exact hbig

end Main

end GroupIso.MatrixGroup.LCSel
