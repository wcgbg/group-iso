import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Abstract
import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Perf
import GroupIso.ThreeTensor.TTI2.Deep.W19NatSmall.Core
import GroupIso.MatrixGroup.LC.SelClassical
import GroupIso.MatrixGroup.LC.LinkCoords

/-!
# A large classical block gives a simple constituent of the third derived subgroup

For the proof of `tensor:g7-centralizer-progress` (proof of `tensor:g7-centralizer-progress`): "Since
`H_1` maps onto `Q`, the new natural types occur among these constituents" (`tensor:g7-centralizer-progress`). Here the
new natural module is the constituent `X_s` of a block `W_s = U_s/L_s ≅ X_s^{⊕ m_s}` of the flag of
`thm:group-1` for a matrix group `H`, whose local component `S_s` of `thm:large-component`
(`thm:large-component`) is classical with `|S_s/Z(S_s)| > p^{68 d_s}`. Since `S_s` is perfect modulo
the block kernel, it lies in the third derived subgroup `H^{(3)}` of `H` modulo the block kernel
(`W18Nu.perfect_mod`), so the first copy of `X_s` in `W_s` is a simple subquotient for the elements
of `H^{(3)} ∩ Ŝ_s` (`W7Deep.fp_irreducible`: the natural module of a large classical group is
irreducible over `F_p`).

* `der3`: the third derived subgroup `⁅⁅⁅H, H⁆, ⁅H, H⁆⁆, ⁅⁅H, H⁆, ⁅H, H⁆⁆⁆`;
* `sigD H S`: the elements of `H^{(3)} ∩ S`, as linear maps;
* `natural_dim_big`: the natural dimension of the classical constituent exceeds `68`;
* `block_simple`: the first copy `L_s ⊔ X_s` over `L_s` is a simple `sigD`-invariant subquotient
  of dimension `dim X_s`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19NatSmall

open Matrix Module GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel

section Derived

variable {G : Type*} [Group G]

/-- The third derived subgroup. -/
abbrev der3 (H : Subgroup G) : Subgroup G := ⁅⁅⁅H, H⁆, ⁅H, H⁆⁆, ⁅⁅H, H⁆, ⁅H, H⁆⁆⁆

theorem map_derived_three (S : Subgroup G) :
    (Subgroup.derivedSeries S 3).map S.subtype = der3 S := by
  simp only [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.map_commutator,
    GroupIso.W18Nu.map_subtype_top']

theorem der3_mono {H H' : Subgroup G} (h : H ≤ H') : der3 H ≤ der3 H' :=
  Subgroup.commutator_mono (Subgroup.commutator_mono (Subgroup.commutator_mono h h)
    (Subgroup.commutator_mono h h)) (Subgroup.commutator_mono (Subgroup.commutator_mono h h)
    (Subgroup.commutator_mono h h))

theorem map_der3 {G' : Type*} [Group G'] (φ : G →* G') (H : Subgroup G) :
    (der3 H).map φ = der3 (H.map φ) := by
  simp only [der3, Subgroup.map_commutator]

end Derived

section Block

variable {p d : ℕ} [Fact p.Prime]

/-- The elements of `H^{(3)} ∩ S`, as linear maps. -/
def sigD (H S : Subgroup (GLin (ZMod p) (Vec p d))) : Set (Vec p d →ₗ[ZMod p] Vec p d) :=
  {σ | ∃ x ∈ der3 H ⊓ S, (x : Vec p d →ₗ[ZMod p] Vec p d) = σ}

variable {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut} (hS : FlagOut.Spec p d o H)
  {c₀ : ℕ} {loc : List LocalOut} {s : ℕ} (hs : s < FlagOut.t o) {sg : List FMat}
  {w : List (List FVec)} (hsw : loc.getD s none = some (sg, w))
  (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hcl : IsClassicalLocal H o loc s)
include hS hs hsw hloc hcl

/-- **The natural dimension of a classical constituent above `p^{68 d_s}` exceeds `68`** (the
count of `W18KerC.cqNonalt_of_classical_big`): `p^{68 d_s} < |S_s/Z(S_s)| ≤ |T| < |K|^{a²}` and
`[K : F_p] a = dim X_s ≤ d_s`. Returned with the data of the classical constituent. -/
theorem natural_dim_big
    (hbig : p ^ (68 * FlagOut.dim p d o s) <
      centralQuotCard (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    ∃ x : localS H o loc s →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p),
      CoordRep (FlagOut.L p d o s) (localS H o loc s) w x ∧
      ∃ (Kf : Type) (_ : Field Kf) (_ : Fintype Kf) (_ : Algebra (ZMod p) Kf) (a : ℕ)
        (e : Vec p (coordN w) ≃ₗ[ZMod p] (Fin a → Kf)) (T : Subgroup (GL (Fin a) Kf)),
        IsClassicalMatrixGroup 0 0 T ∧
        (∀ g ∈ T, ∃ q : localS H o loc s, ∀ y, e (x q *ᵥ e.symm y) =
          (g : Matrix (Fin a) (Fin a) Kf) *ᵥ y) ∧ 68 < a := by
  classical
  obtain ⟨sg', w', hsw', x, hx, hN, ρ, hρ, hcn⟩ := hcl
  rw [hsw] at hsw'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsw')
  have hloc' := hloc
  rw [hsw] at hloc'
  obtain ⟨-, -, hSstab, -, -, -, hw, -⟩ := hloc'
  have hA := localS_some (H := H) (o := o) hsw
  rw [← hA] at hSstab
  set ds := FlagOut.dim p d o s with hds
  obtain ⟨Kf, fK, fiK, aK, a, e, T, hT, h1, h2⟩ := hcn
  refine ⟨x, hx, Kf, fK, fiK, aK, a, e, T, hT, fun g hg => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := h2 g hg
    induction z using QuotientGroup.induction_on with
    | H q =>
      refine ⟨q, fun y => ?_⟩
      rw [← hz y, hρ, Matrix.toLin'_apply]
  have hρinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro z hz
    induction z using QuotientGroup.induction_on with
    | H q =>
      rw [hρ] at hz
      have hxq : x q = 1 := Matrix.toLin'.injective (by rw [hz, Matrix.toLin'_one]; rfl)
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2
        (mem_blockKer_of_coordRep hS hs hSstab hw hx hxq))
  obtain ⟨eT⟩ := nonempty_mulEquiv_of_faithful ρ hρinj e T h1 h2
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set f := finrank (ZMod p) Kf with hf
  have hKcard : Nat.card Kf = p ^ f := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hn : coordN w = a * f := by
    have := e.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at this
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hnds : coordN w ≤ ds := by
    have := hw.card
    rcases Nat.eq_zero_or_pos (coordM w) with h0 | hpos
    · rw [h0, zero_mul] at this
      have := Submodule.finrank_lt_finrank_of_lt (flag_U_le H o hS s hs).1
      simp only [hds, FlagOut.dim] at *
      omega
    · calc coordN w ≤ coordM w * coordN w := Nat.le_mul_of_pos_left _ hpos
        _ = ds := this
  have hcard : centralQuotCard (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) ≤ p ^ (f * (a * a)) := by
    rw [centralQuotCard_eq_card]
    calc Nat.card (CQ (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)))
        ≤ Nat.card ((localS H o loc s) ⧸
          (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf (localS H o loc s)) :=
          Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
      _ = Nat.card T := Nat.card_congr eT.toEquiv
      _ ≤ Nat.card (GL (Fin a) Kf) := Subgroup.card_le_card_group T
      _ ≤ Nat.card (Matrix (Fin a) (Fin a) Kf) :=
          Nat.card_le_card_of_injective _ Units.val_injective
      _ = p ^ (f * (a * a)) := by
          rw [Matrix, Nat.card_fun, Nat.card_fun, hKcard, Nat.card_eq_fintype_card,
            Fintype.card_fin, ← pow_mul, ← pow_mul]
  have hlt : p ^ (68 * ds) < p ^ (f * (a * a)) := lt_of_lt_of_le hbig hcard
  have hexp : 68 * ds < f * (a * a) := (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
  have hfa : f * (a * a) ≤ ds * a := by
    calc f * (a * a) = (a * f) * a := by ring
      _ = coordN w * a := by rw [hn]
      _ ≤ ds * a := Nat.mul_le_mul_right _ hnds
  have : ds * 68 < ds * a := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left this

/-- **The first copy of a large classical constituent is a simple constituent of `H^{(3)} ∩ Ŝ_s`**
(`tensor:g7-centralizer-progress`): `U' = L_s ⊔ lift(X_s)` over `L_s` is invariant under `sigD H Ŝ_s`,
every invariant subspace between them is one of them, and its dimension is `dim X_s`. -/
theorem block_simple
    (hbig : p ^ (68 * FlagOut.dim p d o s) <
      centralQuotCard (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    ∃ L' U' : Submodule (ZMod p) (Vec p d),
      Inv (sigD H (localS H o loc s)) L' ∧ Inv (sigD H (localS H o loc s)) U' ∧ L' ≤ U' ∧
      (∀ M, Inv (sigD H (localS H o loc s)) M → L' ≤ M → M ≤ U' → M = L' ∨ M = U') ∧
      finrank (ZMod p) U' = finrank (ZMod p) L' + coordN w := by
  classical
  obtain ⟨x, hx, Kf, fK, fiK, aK, a, e0, T, hT, h2, ha⟩ :=
    natural_dim_big hS hs hsw hloc hcl hbig
  have hloc' := hloc
  rw [hsw] at hloc'
  obtain ⟨-, -, hSstab, -, -, hqs, hw, -⟩ := hloc'
  have hA := localS_some (H := H) (o := o) hsw
  rw [← hA] at hSstab hqs
  have hLU := (flag_U_le H o hS s hs).1
  have hds : FlagOut.dim p d o s =
      finrank (ZMod p) (FlagOut.U p d o s) - finrank (ZMod p) (FlagOut.L p d o s) := rfl
  have hb := LCLink.allCoord_basOK hw hLU.le hds
  -- `0 < m`
  have hM : 0 < coordM w := by
    rcases Nat.eq_zero_or_pos (coordM w) with h0 | h0
    · exfalso
      have h1 := hw.card
      rw [h0, zero_mul] at h1
      have := Submodule.finrank_lt_finrank_of_lt hLU
      rw [hds] at h1
      omega
    · exact h0
  set γ := GroupIso.W13Cover.lift0 (p := p) (n := d) w with hγ
  have hγL : ∀ y, γ y ∈ (FlagOut.L p d o s) → y = 0 := fun y hy =>
    LCLink.copy0_indep hb hM y (by rw [← GroupIso.W13Cover.lift0_apply]; exact hy)
  have hγinj : Function.Injective γ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    rw [Submodule.mem_bot]
    exact hγL y (by rw [hy]; exact (FlagOut.L p d o s).zero_mem)
  have hrL : LinearMap.range γ ⊓ (FlagOut.L p d o s) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    rw [hγL y hy, map_zero]; exact Submodule.zero_mem _
  set U' := (FlagOut.L p d o s) ⊔ LinearMap.range γ with hU'
  -- elements of `Ŝ` stabilize `(FlagOut.L p d o s)` and `U'`
  have hSL : ∀ q ∈ (localS H o loc s), ∀ v ∈ (FlagOut.L p d o s),
      ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) v ∈ (FlagOut.L p d o s) :=
    fun q hq v hv => by
      rw [← flag_L_map H o hS s hs _ (hSstab hq).1]
      exact Submodule.mem_map_of_mem hv
  have hxγ : ∀ (q : (localS H o loc s)) y, γ (x q *ᵥ y) -
      ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (γ y) ∈ (FlagOut.L p d o s) :=
    fun q y => GroupIso.W13Cover.lift0_comm hM hx q y
  have hSU' : ∀ q ∈ (localS H o loc s), ∀ v ∈ U',
      ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) v ∈
      U' := by
    intro q hq v hv
    obtain ⟨l, hl, r, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine U'.add_mem (Submodule.mem_sup_left (hSL q hq l hl)) ?_
    have h1 := hxγ ⟨q, hq⟩ y
    have h2 : γ (x ⟨q, hq⟩ *ᵥ y) ∈ U' := Submodule.mem_sup_right ⟨_, rfl⟩
    have := U'.sub_mem h2 (Submodule.mem_sup_left h1)
    simpa using this
  have hU'U : U' ≤ (FlagOut.U p d o s) := by
    refine sup_le hLU.le ?_
    rintro _ ⟨y, rfl⟩
    rw [GroupIso.W13Cover.lift0_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hw.mem 0 hM k k.2)
  refine ⟨(FlagOut.L p d o s), U', fun σ ⟨q, hq, hσ⟩ v hv => hσ ▸ hSL q hq.2 v hv,
    fun σ ⟨q, hq, hσ⟩ v hv => hσ ▸ hSU' q hq.2 v hv, le_sup_left, ?_, ?_⟩
  · intro Mm hMinv hLM hMU
    -- `Mm` is `Ŝ`-invariant: `Ŝ = Ŝ^{(3)} (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))`
    have hnK : ((blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf
        (localS H o loc s)).Normal := hqs.2.1
    have hperf : commutator ((localS H o loc s) ⧸ (blockKer H (FlagOut.L p d o s)
        (FlagOut.U p d o s)).subgroupOf (localS H o loc s)) = ⊤ := hqs.2.2.1
    have hMS : ∀ q ∈ (localS H o loc s), ∀ v ∈ Mm,
        ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) v ∈ Mm := by
      intro q hq v hv
      obtain ⟨dd, hdd, nn, hnn, rfl⟩ := GroupIso.W18Nu.perfect_mod hperf 3 q hq
      rw [map_derived_three] at hdd
      have hddS : dd ∈ (localS H o loc s) := by
        have : dd = (dd * nn) * nn⁻¹ := by group
        rw [this]; exact (localS H o loc s).mul_mem hq ((localS H o loc s).inv_mem (hqs.1 hnn))
      have hddH : dd ∈ der3 H := der3_mono (fun z hz => (hSstab hz).1) hdd
      have hnv : ((nn : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) v ∈ Mm := by
        have h1 := hnn.2.2.2 v (hU'U (hMU hv))
        have := Mm.add_mem (hLM h1) hv
        simpa using this
      have := hMinv _ ⟨dd, ⟨hddH, hddS⟩, rfl⟩ _ hnv
      simpa [Units.val_mul] using this
    -- pull back to the natural module
    set W'' : Submodule (ZMod p) (Vec p (coordN w)) := Mm.comap γ
    have hW'' : ∀ (q : (localS H o loc s)), ∀ y ∈ W'', x q *ᵥ y ∈ W'' := by
      intro q y hy
      show γ (x q *ᵥ y) ∈ Mm
      have h1 := hxγ q y
      have h2 := hMS q q.2 _ hy
      have := Mm.add_mem (hLM h1) h2
      simpa using this
    set W' : Submodule (ZMod p) (Fin a → Kf) := W''.map e0.toLinearMap
    have hinv : GroupIso.W7Deep.InvT (p := p) T W' := by
      intro g hg v hv
      obtain ⟨z, hz, rfl⟩ := hv
      obtain ⟨q, hq⟩ := h2 g hg
      have e1 := hq (e0 z)
      rw [LinearEquiv.symm_apply_apply] at e1
      exact ⟨x q *ᵥ z, hW'' q z hz, e1⟩
    rcases GroupIso.W7Deep.fp_irreducible (by omega) hT W' hinv with h | h
    · left
      apply le_antisymm _ hLM
      have hmod : Mm = (FlagOut.L p d o s) ⊔ (LinearMap.range γ ⊓ Mm) := by
        rw [← sup_inf_assoc_of_le _ hLM]
        exact (inf_eq_right.2 hMU).symm
      rw [hmod]
      refine sup_le le_rfl ?_
      rintro _ ⟨⟨y, rfl⟩, hy⟩
      have hy' : e0 y ∈ W' := ⟨y, hy, rfl⟩
      rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hy'
      rw [hy', map_zero]; exact (FlagOut.L p d o s).zero_mem
    · right
      apply le_antisymm hMU
      refine sup_le hLM ?_
      rintro _ ⟨y, rfl⟩
      have hy : e0 y ∈ W' := h ▸ Submodule.mem_top
      obtain ⟨z, hz, he⟩ := hy
      rw [e0.injective he] at hz
      exact hz
  · exact GroupIso.W13Cover.finrank_sup_range γ hγinj hrL

end Block

end GroupIso.W19NatSmall
