import GroupIso.MatrixGroup.AltDom.Steps
import GroupIso.MatrixGroup.LC.SelMain
import GroupIso.MatrixGroup.LC.FacBlock

/-!
# `thm:alternating-dominant-actions`: the section bounds

`thm:alternating-dominant-actions` (the section bound and the dimension bound of
`thm:alternating-dominant-actions`), proof `thm:alternating-dominant-actions`. All
proved; the only cited axiom is `Cited.gmp17_simpleSection_bound` (through `sectionBound_perm`,
`thm:alternating-dominant-actions`).

* `sectionBound_mono`, `three_pow_le`: monotonicity in the bound, and `3^n ≤ p^k` for `2n ≤ k`.
* `sectionBound_chain` (`thm:alternating-dominant-actions`): the extension observation for `Z(S) ⊴ S ⊴ P`.
* `sectionBound_permProd` (`thm:alternating-dominant-actions`, for one block): the image of `h ↦ (π_h, μ_h)`
  maps to `Sym(a)` with kernel inside the image of `μ`.
* `blockSectionBound_bounded`, `blockSectionBound_classical`: the item-1 block images.
* `sectionBound_nblk`: the quotient `N_blk/C`.
* `sectionBound_blockPerm`, `sectionBound_factorPerm`, with `factors_length_le` (`thm:alternating-dominant-actions`: at most `d` blocks and at most `d` disjoint nonempty factor supports).
* `sectionBound_altBlock`: the image of an alternating block, and `altTotal_le` (`thm:alternating-dominant-actions`): `Σ dim A_s ≤ 4d/3`.
-/

namespace GroupIso.MatrixGroup.W3AltDom

open GroupIso.MatrixGroup Matrix

/-! ### Group theory -/

section Group

/-- Section bounds are monotone in the bound. -/
theorem sectionBound_mono {G : Type*} [Group G] {T T' : ℕ} (h : SectionBound G T)
    (hT : T ≤ T') : SectionBound G T' :=
  fun J N _ hs hna => (h J N hs hna).trans hT

/-- `3^n ≤ p^k` for `p ≥ 2` and `2n ≤ k`. -/
theorem three_pow_le {p n k : ℕ} (hp : 2 ≤ p) (hk : 2 * n ≤ k) : 3 ^ n ≤ p ^ k :=
  calc 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
    _ = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    _ ≤ p ^ (2 * n) := Nat.pow_le_pow_left hp _
    _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk

/-- **The extension observation for `Z(S) ⊴ S ⊴ P`** (`thm:alternating-dominant-actions`). Let `K ≤ A ≤ B` in a
finite group, with `K` and `A` normal in `B` and `K` normal in `A`. If `[B : A]`, `|Z(A/K)|` and
`|(A/K)/Z(A/K)|` are at most `T`, then `B/K` satisfies the section bound `T`. -/
theorem sectionBound_chain {G : Type*} [Group G] [Finite G] {K A B : Subgroup G} (hKA : K ≤ A)
    (hAB : A ≤ B) [hKB : (K.subgroupOf B).Normal] [hAB' : (A.subgroupOf B).Normal]
    [hKA' : (K.subgroupOf A).Normal] {T : ℕ} (hidx : A.relIndex B ≤ T)
    (hZ : Nat.card (Subgroup.center (A ⧸ K.subgroupOf A)) ≤ T)
    (hC : Nat.card ((A ⧸ K.subgroupOf A) ⧸ Subgroup.center (A ⧸ K.subgroupOf A)) ≤ T) :
    SectionBound (B ⧸ K.subgroupOf B) T := by
  set π : B →* B ⧸ K.subgroupOf B := QuotientGroup.mk' (K.subgroupOf B) with hπ
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective _
  set S' : Subgroup (B ⧸ K.subgroupOf B) := (A.subgroupOf B).map π with hS'
  have hS'n : S'.Normal := hAB'.map π hπs
  -- the quotient by the image of `A`
  have hq : SectionBound ((B ⧸ K.subgroupOf B) ⧸ S') T := by
    refine sectionBound_of_card_le ?_
    have hker : π.ker ≤ A.subgroupOf B := by
      rw [hπ, QuotientGroup.ker_mk']
      intro x hx
      exact Subgroup.mem_subgroupOf.2 (hKA (Subgroup.mem_subgroupOf.1 hx))
    have := Subgroup.index_map_eq (H := A.subgroupOf B) hπs hker
    rw [← Subgroup.index_eq_card, this]
    exact hidx
  -- the image of `A` is a quotient of `A/K`
  have hS : SectionBound S' T := by
    set Q := A ⧸ K.subgroupOf A
    have hQ : SectionBound Q T :=
      SectionBound.extension (Subgroup.center Q) (sectionBound_of_card_le hZ)
        (sectionBound_of_card_le hC)
    let ψ : A →* S' :=
      { toFun := fun a => ⟨π ⟨a, hAB a.2⟩, ⟨⟨a, hAB a.2⟩, Subgroup.mem_subgroupOf.2 a.2, rfl⟩⟩
        map_one' := by ext; exact map_one π
        map_mul' := fun a b => by ext; exact map_mul π ⟨a, hAB a.2⟩ ⟨b, hAB b.2⟩ }
    have hψk : K.subgroupOf A ≤ ψ.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      ext
      show π ⟨x, hAB x.2⟩ = 1
      rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact Subgroup.mem_subgroupOf.1 hx
    refine hQ.of_surjective (QuotientGroup.lift (K.subgroupOf A) ψ hψk) ?_
    rintro ⟨_, ⟨b, hb, rfl⟩⟩
    refine ⟨QuotientGroup.mk ⟨b, Subgroup.mem_subgroupOf.1 hb⟩, ?_⟩
    rfl
  exact SectionBound.extension S' hS hq

/-- **One alternating block** (`thm:alternating-dominant-actions`): the image of `h ↦ (π_h, μ_h)` maps to
`Sym(a)`, and the kernel embeds in the image of `μ`. If `3^a` and `|im μ|` are at most `T`, the
image satisfies the section bound `T`. -/
theorem sectionBound_permProd {G : Type*} [Group G] {a m : ℕ} {R : Type*} [CommRing R]
    [Finite R] (π : G →* Equiv.Perm (Fin a)) (μ : G →* Matrix (Fin m) (Fin m) R) {T : ℕ}
    (h3 : 3 ^ a ≤ T) (hμ : Nat.card (MonoidHom.mrange μ) ≤ T) :
    SectionBound (π.prod μ.toHomUnits).range T := by
  set f := π.prod μ.toHomUnits with hf
  let q : f.range →* Equiv.Perm (Fin a) := (MonoidHom.fst _ _).comp f.range.subtype
  have hR : SectionBound q.range T :=
    sectionBound_mono ((sectionBound_perm a).subgroup q.range) h3
  have hfin : Finite (MonoidHom.mrange μ) := inferInstance
  let e : q.ker → MonoidHom.mrange μ := fun x =>
    ⟨((x.1.1.2 : (Matrix (Fin m) (Fin m) R)ˣ) : Matrix (Fin m) (Fin m) R), by
      obtain ⟨g, hg⟩ := x.1.2
      refine ⟨g, ?_⟩
      rw [← hg]
      rfl⟩
  have he : Function.Injective e := by
    intro x y hxy
    have h2 : x.1.1.2 = y.1.1.2 := Units.ext (congrArg Subtype.val hxy)
    have hx1 : x.1.1.1 = 1 := x.2
    have hy1 : y.1.1.1 = 1 := y.2
    exact Subtype.ext (Subtype.ext (Prod.ext (hx1.trans hy1.symm) h2))
  have : Finite q.ker := Finite.of_injective e he
  have hN : SectionBound q.ker T :=
    sectionBound_of_card_le ((Nat.card_le_card_of_injective e he).trans hμ)
  exact thm_alternating_dominant_actions_sections q hN hR

end Group

/-! ### The blocks -/

section Blocks

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

theorem two_le_p : 2 ≤ p := (Fact.out : p.Prime).two_le

/-- A block dimension is at most `d`. -/
theorem dim_le_d (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o) :
    FlagOut.dim p d o s ≤ d :=
  calc FlagOut.dim p d o s = FlagOut.dim p d o ((⟨s, hs⟩ : Fin (FlagOut.t o)) : ℕ) := rfl
    _ ≤ ∑ s : Fin (FlagOut.t o), FlagOut.dim p d o s :=
        Finset.single_le_sum (f := fun s : Fin (FlagOut.t o) => FlagOut.dim p d o s)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ = d := flag_dim_sum H o hS

/-- `p^{c d_s} ≤ p^{C d}` for `c ≤ C`. -/
theorem pow_dim_le (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o) {c C : ℕ}
    (hc : c ≤ C) : p ^ (c * FlagOut.dim p d o s) ≤ p ^ (C * d) :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul hc (dim_le_d hS hs))

/-- The block kernel is normal in the block stabiliser. -/
theorem blockKer_normal (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o) :
    ((blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf
      (stabSub H (FlagOut.U p d o s))).Normal :=
  ⟨fun _ hk l => Subgroup.mem_subgroupOf.2
    (blockKer_conj H o hS s hs l.2 (Subgroup.mem_subgroupOf.1 hk))⟩

/-- **A bounded block image** satisfies the section bound `p^{C_* d}` once `C_* ≥ c₀` (`thm:alternating-dominant-actions`: its order is at most `p^{c₀ d_s}`). -/
theorem blockSectionBound_bounded (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o)
    {c₀ C_star : ℕ} (hC : c₀ ≤ C_star) (hb : IsBoundedBlock H o c₀ s) :
    BlockSectionBound H o s (p ^ (C_star * d)) := by
  have := LCSel.finite_glin (p := p) (d := d)
  have hN := blockKer_normal hS hs
  refine ⟨hN, ?_⟩
  refine sectionBound_of_card_le ?_
  rw [← Subgroup.index_eq_card]
  exact hb.trans (pow_dim_le hS hs hC)

/-- **An unselected classical block image** satisfies the section bound `p^{C_* d}` once
`C_* ≥ 5` (`thm:alternating-dominant-actions`): `Z(S_s) ⊴ S_s ⊴ P_s` with `|Z(S_s)| ≤ p^{d_s}`
(`links_center_card`), `|S_s/Z(S_s)| ≤ T_cl` and `[P_s : S_s] ≤ p^{5 d_s}`. -/
theorem blockSectionBound_classical (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o)
    {c₀ C_star : ℕ} (hC : 5 ≤ C_star) {loc : List LocalOut}
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hcl : IsClassicalLocal H o loc s)
    (hsmall : centralQuotCard (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) ≤ p ^ (C_star * d)) :
    BlockSectionBound H o s (p ^ (C_star * d)) := by
  classical
  have := LCSel.finite_glin (p := p) (d := d)
  obtain ⟨sg, w, hsw, -⟩ := hcl
  have hcen := links_center_card H o hS c₀ loc s hs hloc
  have hLK := localS_blockKer H o hS c₀ loc s hs hloc
  rw [hsw] at hloc
  obtain ⟨-, -, hSstab, hSn, hidx, ⟨-, hN, -⟩, -⟩ := hloc
  have hA := LCSel.localS_some (H := H) (o := o) hsw
  rw [← hA] at hSstab hSn hidx hN
  have hKN := blockKer_normal hS hs
  refine ⟨hKN, sectionBound_chain hLK.1 hSstab ?_ ?_ ?_⟩
  · exact hidx.trans (pow_dim_le hS hs hC)
  · have : centerCard (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) =
        Nat.card (Subgroup.center (localS H o loc s ⧸ (blockKer H (FlagOut.L p d o s)
          (FlagOut.U p d o s)).subgroupOf (localS H o loc s))) := by
      rw [centerCard, dite_eq_left_of_eq_true (eq_true hN)]
    rw [← this]
    exact hcen.trans (by simpa using pow_dim_le hS hs (c := 1) (by omega))
  · have : centralQuotCard (localS H o loc s)
        (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) =
        Nat.card ((localS H o loc s ⧸ (blockKer H (FlagOut.L p d o s)
          (FlagOut.U p d o s)).subgroupOf (localS H o loc s)) ⧸ Subgroup.center
            (localS H o loc s ⧸ (blockKer H (FlagOut.L p d o s)
              (FlagOut.U p d o s)).subgroupOf (localS H o loc s))) := by
      rw [centralQuotCard, dite_eq_left_of_eq_true (eq_true hN)]
    rw [← this]
    exact hsmall

/-! ### `N_blk/C` -/

/-- With no blocks the space is zero (`flag_dim_sum`). -/
theorem d_eq_zero_of_t (hS : FlagOut.Spec p d o H) (ht : FlagOut.t o = 0) : d = 0 := by
  rw [← flag_dim_sum H o hS]
  have : IsEmpty (Fin (FlagOut.t o)) := by rw [ht]; infer_instance
  simp

/-- `N_blk ≤ H`. -/
theorem mem_H_of_nblk (hS : FlagOut.Spec p d o H) {g : GLin (ZMod p) (Vec p d)}
    (hg : g ∈ nblk p d H o) : g ∈ H := by
  rcases Nat.eq_zero_or_pos (FlagOut.t o) with ht | ht
  · have hd := d_eq_zero_of_t hS ht
    subst hd
    have : g = 1 := Units.ext (LinearMap.ext fun v => Subsingleton.elim _ _)
    rw [this]; exact H.one_mem
  · exact ((iInf_le (fun s : Fin (FlagOut.t o) => stabSub H (FlagOut.U p d o s)) ⟨0, ht⟩ :
      nblk p d H o ≤ _) hg).1

/-- **`N_blk/C`** satisfies the section bound `p^{C_* d}` once `C_* ≥ c₀ + 1` (`thm:alternating-dominant-actions`: its order is at most `p^{(c₀+1)d}`). -/
theorem sectionBound_nblk (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ} (hC : c₀ + 1 ≤ C_star)
    {loc : List LocalOut} {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac) :
    ∃ _ : ((centralC H fac).subgroupOf (nblk p d H o)).Normal,
      SectionBound (nblk p d H o ⧸ (centralC H fac).subgroupOf (nblk p d H o))
        (p ^ (C_star * d)) := by
  have := LCSel.finite_glin (p := p) (d := d)
  have hN : ((centralC H fac).subgroupOf (nblk p d H o)).Normal :=
    ⟨fun n hn g => Subgroup.mem_subgroupOf.2
      (hfac.normal _ (mem_H_of_nblk hS g.2) _ (Subgroup.mem_subgroupOf.1 hn))⟩
  refine ⟨hN, sectionBound_of_card_le ?_⟩
  rw [← Subgroup.index_eq_card]
  exact hfac.index.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_right d hC))

/-! ### The permutation images -/

/-- **The block permutation image** satisfies the section bound `p^{C_* d}` once `C_* ≥ 2`
(`thm:alternating-dominant-actions`: `3^t ≤ p^{2d}`, as `t ≤ d`). -/
theorem sectionBound_blockPerm (hS : FlagOut.Spec p d o H) {C_star : ℕ} (hC : 2 ≤ C_star)
    {X : Type*} [Group X] (π : X →* Equiv.Perm (Fin (FlagOut.t o))) :
    SectionBound π.range (p ^ (C_star * d)) :=
  sectionBound_mono ((sectionBound_perm _).subgroup π.range)
    (three_pow_le two_le_p (by have := LCSel.t_le_d hS; nlinarith))

/-- **At most `t` factors** (`thm:alternating-dominant-actions`): the factors have pairwise disjoint nonempty
supports among the blocks. -/
theorem factors_length_le {c₀ : ℕ} {loc : List LocalOut} {fac : List FactorOut}
    (hfac : FactorSpec H o c₀ loc fac) : fac.length ≤ FlagOut.t o := by
  have hne : ∀ i : Fin fac.length, fac[i].1 ≠ [] := fun i =>
    (hfac.support _ (List.getElem_mem _)).1
  let f : Fin fac.length → Fin (FlagOut.t o) := fun i =>
    ⟨fac[i].1.head (hne i), ((hfac.support _ (List.getElem_mem _)).2.2 _
      (List.head_mem (hne i))).1⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne'
    have hmi : fac[i].1.head (hne i) ∈ fac[i].1 := List.head_mem _
    have hmj : fac[i].1.head (hne i) ∈ fac[j].1 := by
      have := congrArg Fin.val hij
      simp only [f] at this
      rw [this]; exact List.head_mem _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hfac.disjoint i j i.2 j.2 hlt _ hmi hmj
    · exact List.pairwise_iff_getElem.1 hfac.disjoint j i j.2 i.2 hlt _ hmj hmi
  simpa using Fintype.card_le_of_injective f hf

/-- **The factor permutation image** satisfies the section bound `p^{C_* d}` once `C_* ≥ 2`
(`thm:alternating-dominant-actions`). -/
theorem sectionBound_factorPerm (hS : FlagOut.Spec p d o H) {C_star : ℕ} (hC : 2 ≤ C_star)
    {c₀ : ℕ} {loc : List LocalOut} {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac)
    {X : Type*} [Group X] (π : X →* Equiv.Perm (Fin fac.length)) :
    SectionBound π.range (p ^ (C_star * d)) :=
  sectionBound_mono ((sectionBound_perm _).subgroup π.range)
    (three_pow_le two_le_p (by
      have := LCSel.t_le_d hS
      have := factors_length_le hfac
      nlinarith))

/-! ### The alternating blocks -/

/-- A deleted presentation of a nonzero block has `m ≥ 1`. -/
theorem one_le_m_of_presentation (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o)
    {a m : ℕ} {ε : Tens p a m →ₗ[ZMod p] Vec p d}
    {π : stabSub H (FlagOut.U p d o s) →* Equiv.Perm (Fin a)}
    {μ : stabSub H (FlagOut.U p d o s) →* Matrix (Fin m) (Fin m) (ZMod p)}
    (hP : DeletedPresentation (FlagOut.L p d o s) (FlagOut.U p d o s)
      (stabSub H (FlagOut.U p d o s)) a m ε π μ) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨hLU, -⟩ := flag_U_le H o hS s hs
  apply hLU.not_ge
  intro u hu
  obtain ⟨Y, -, hY⟩ := hP.onto u hu
  have : Y = 0 := funext fun j => funext fun k => k.elim0
  rw [this, map_zero, sub_zero] at hY
  exact hY

/-- **The image of an alternating block** satisfies the section bound `p^{C_* d}` once
`C_* ≥ 5` (`thm:alternating-dominant-actions` for one block): `3^a ≤ p^{3d}` as `3 a ≤ 4 d_s`, and
`|im μ| ≤ p^{5 d_s}`. -/
theorem sectionBound_altBlock (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o)
    {C_star : ℕ} (hC : 5 ≤ C_star) {a m : ℕ} {ε : Tens p a m →ₗ[ZMod p] Vec p d}
    {π : stabSub H (FlagOut.U p d o s) →* Equiv.Perm (Fin a)}
    {μ : stabSub H (FlagOut.U p d o s) →* Matrix (Fin m) (Fin m) (ZMod p)}
    (hP : DeletedPresentation (FlagOut.L p d o s) (FlagOut.U p d o s)
      (stabSub H (FlagOut.U p d o s)) a m ε π μ)
    (hμ : Nat.card (MonoidHom.mrange μ) ≤ p ^ (5 * FlagOut.dim p d o s))
    (hdim : 3 * (a * m) ≤ 4 * FlagOut.dim p d o s) :
    SectionBound (π.prod μ.toHomUnits).range (p ^ (C_star * d)) := by
  have hm := one_le_m_of_presentation hS hs hP
  have hds := dim_le_d hS hs
  have ha : 3 * a ≤ 4 * d := by nlinarith
  refine sectionBound_permProd π μ (three_pow_le two_le_p ?_)
    (hμ.trans (pow_dim_le hS hs hC))
  nlinarith

/-- **The auxiliary dimension bound** (`thm:alternating-dominant-actions`): if every listed block has
`3 dim A_s ≤ 4 d_s`, then `3 Σ_s dim A_s ≤ 4 d`. -/
theorem altTotal_le (hS : FlagOut.Spec p d o H) {alt : List (Option AltBlockOut)}
    (hlen : alt.length = FlagOut.t o)
    (hb : ∀ s < FlagOut.t o, ∀ b, alt.getD s none = some b →
      3 * (b.1 * b.2.1) ≤ 4 * FlagOut.dim p d o s) :
    3 * altTotal alt ≤ 4 * d := by
  set g : Option AltBlockOut → ℕ := fun b => match b with | none => 0 | some b => b.1 * b.2.1
  have htot : altTotal alt = (alt.map g).sum := by
    unfold altTotal altOffset
    rw [List.take_length]
    rfl
  have hsum : (alt.map g).sum = ∑ i : Fin alt.length, g alt[i] :=
    (Fin.sum_univ_fun_getElem alt g).symm
  have hle : ∀ i : Fin alt.length, 3 * g alt[i] ≤ 4 * FlagOut.dim p d o i := by
    intro i
    have hi : (i : ℕ) < FlagOut.t o := hlen ▸ i.2
    cases hx : alt[i] with
    | none => simp [g]
    | some b =>
      have := hb i hi b (by rw [List.getD_eq_getElem _ _ i.2]; exact hx)
      simpa [g] using this
  rw [htot, hsum, Finset.mul_sum]
  calc ∑ i : Fin alt.length, 3 * g alt[i] ≤ ∑ i : Fin alt.length, 4 * FlagOut.dim p d o i :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 4 * d := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Fintype.sum_equiv (finCongr hlen) _ _ (fun _ => rfl)).trans (flag_dim_sum H o hS)

end Blocks

end GroupIso.MatrixGroup.W3AltDom
