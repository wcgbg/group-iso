import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.Count
import GroupIso.MatrixGroup.LC.Glue
import GroupIso.MatrixGroup.LC.SelMain

/-!
# A simple constituent for the selected product lies in one copy of a natural module

The radical-filtration step of `tensor:g7-centralizer-progress` ("Every
simple `H_1`-constituent of `W` consequently occurs in the restriction of one of these modules")
in the coordinates of `thm:group-1` and `thm:large-component` (`sec:matrix-group`): for a matrix
group `H` with the flag of `thm:group-1` and the output of `thm:large-component`, a family of
elements of the selected classical product `D` and a simple subquotient `U/L` of `F_p^d` on which
the family acts nontrivially, there is a block `W_s = U_s/L_s` in the support of a selected
factor such that `U/L` is isomorphic to a simple subquotient of one copy of the constituent
`X_s` in `W_s ≅ X_s^{⊕ m}`. In particular `dim U/L ≤ dim X_s`, and an element of the family
acting trivially on `W_s` acts trivially on `U/L`.

* `chain_localize`: a simple subquotient below the top of an invariant chain is isomorphic to one
  between two consecutive terms (Jordan–Hölder);
* `localize_above`: a simple subquotient above `A` of `⨆_a O a` (all `O a ⊇ A`) is isomorphic to
  one above `A` inside some `O a` (the argument of `W18Nu.localize`);
* `triv_of_iso_one`: triviality of one element passes along an isomorphism of subquotients;
* `block_of_ssq`: the statement above.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20Cent

open Module GroupIso.W14G7P GroupIso.W17Nu GroupIso.W18Nu GroupIso.W19Nu

section JH

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] {σ : ι → (W →ₗ[K] W)}

/-- **Jordan–Hölder along a chain**: a simple subquotient below `M n` of an invariant chain with
`M 0 = ⊥` is isomorphic to one between `M i` and `M (i+1)`, `i < n`. -/
theorem chain_localize (M : ℕ → Submodule K W) (hM : ∀ i, Inv σ (M i)) (hmono : Monotone M)
    (h0 : M 0 = ⊥) : ∀ n : ℕ, ∀ {L U : Submodule K W}, SSQ σ L U → U ≤ M n →
      ∃ i < n, ∃ L' U', SSQ σ L' U' ∧ M i ≤ L' ∧ U' ≤ M (i + 1) ∧ IsoSQ σ L U L' U' := by
  intro n
  induction n with
  | zero =>
    intro L U h hU
    rw [h0] at hU
    exact absurd (lt_of_lt_of_le h.lt hU) not_lt_bot
  | succ n ih =>
    intro L U h hU
    by_cases hc : (U ⊓ M n) ⊔ L = U
    · obtain ⟨h1, i1⟩ := h.inf (hM n) hc
      obtain ⟨i, hi, L', U', h2, h3, h4, i2⟩ := ih h1 inf_le_right
      exact ⟨i, by omega, L', U', h2, h3, h4, isoSQ_trans h.invU h1.invU i1 i2⟩
    · have hle : U ⊓ M n ≤ L := by
        rcases h.simple _ (inv_sup (inv_inf h.invU (hM n)) h.invL) le_sup_right
          (sup_le inf_le_left h.lt.le) with e | e
        · exact e ▸ le_sup_left
        · exact absurd e hc
      obtain ⟨h1, i1⟩ := h.sup (hM n) hle
      exact ⟨n, by omega, _, _, h1, le_sup_right, sup_le hU (hmono (by omega)), i1⟩

/-- **A simple subquotient above `A` of `⨆_a O a`** (all `O a ⊇ A`) is isomorphic to one above
`A` inside some `O a` (the argument of `W18Nu.localize`, with `A` added to the partial sums). -/
theorem localize_above {n : ℕ} {O : Fin n → Submodule K W} (hO : ∀ a, Inv σ (O a))
    {A : Submodule K W} (hA : Inv σ A) (hAO : ∀ a, A ≤ O a) :
    ∀ i ≤ n, ∀ {L U : Submodule K W}, SSQ σ L U → A ≤ L → U ≤ A ⊔ partSum O i →
      ∃ a : Fin n, ∃ L' U', SSQ σ L' U' ∧ A ≤ L' ∧ U' ≤ O a ∧ IsoSQ σ L U L' U' := by
  intro i
  induction i with
  | zero =>
    intro _ L U h hAL hU
    rw [partSum_zero, sup_bot_eq] at hU
    exact absurd (lt_of_lt_of_le h.lt (hU.trans hAL)) (lt_irrefl _)
  | succ i ih =>
    intro hi L U h hAL hU
    have hFi : Inv σ (A ⊔ partSum O i) := inv_sup hA (inv_partSum hO i)
    set a : Fin n := ⟨i, by omega⟩ with ha
    have hsucc : A ⊔ partSum O (i + 1) = (A ⊔ partSum O i) ⊔ O a := by
      rw [show i + 1 = a.val + 1 from rfl, partSum_succ O a, sup_assoc]
    by_cases hc : (U ⊓ (A ⊔ partSum O i)) ⊔ L = U
    · obtain ⟨h1, i1⟩ := h.inf hFi hc
      obtain ⟨b, L', U', h2, h3, h4, i2⟩ := ih (by omega) h1 (le_inf hAL le_sup_left)
        inf_le_right
      exact ⟨b, L', U', h2, h3, h4, isoSQ_trans h.invU h1.invU i1 i2⟩
    · have hle : U ⊓ (A ⊔ partSum O i) ≤ L := by
        rcases h.simple _ (inv_sup (inv_inf h.invU hFi) h.invL) le_sup_right
          (sup_le inf_le_left h.lt.le) with e | e
        · exact e ▸ le_sup_left
        · exact absurd e hc
      obtain ⟨h1, i1⟩ := h.sup hFi hle
      have hUle : U ⊔ (A ⊔ partSum O i) ≤ (A ⊔ partSum O i) ⊔ O a :=
        hsucc ▸ sup_le hU (sup_le_sup_left (partSum_mono O (by omega)) _)
      by_cases hc2 : ((U ⊔ (A ⊔ partSum O i)) ⊓ O a) ⊔ (L ⊔ (A ⊔ partSum O i)) =
          U ⊔ (A ⊔ partSum O i)
      · obtain ⟨h2, i2⟩ := h1.inf (hO a) hc2
        exact ⟨a, _, _, h2, le_inf (le_sup_left.trans le_sup_right) (hAO a), inf_le_right,
          isoSQ_trans h.invU h1.invU i1 i2⟩
      · exfalso
        have hle2 : (U ⊔ (A ⊔ partSum O i)) ⊓ O a ≤ L ⊔ (A ⊔ partSum O i) := by
          rcases h1.simple _ (inv_sup (inv_inf h1.invU (hO a)) h1.invL) le_sup_right
            (sup_le inf_le_left h1.lt.le) with e | e
          · exact e ▸ le_sup_left
          · exact absurd e hc2
        apply h1.lt.ne
        apply le_antisymm h1.lt.le
        have e : ((A ⊔ partSum O i) ⊔ O a) ⊓ (U ⊔ (A ⊔ partSum O i)) =
            (A ⊔ partSum O i) ⊔ O a ⊓ (U ⊔ (A ⊔ partSum O i)) :=
          sup_inf_assoc_of_le (O a) le_sup_right
        rw [inf_of_le_right hUle] at e
        rw [e]
        exact sup_le le_sup_right (by rw [inf_comm]; exact hle2)

/-- Triviality of one element passes along an isomorphism of subquotients. -/
theorem triv_of_iso_one {L U L'' U'' : Submodule K W} (hU : Inv σ U)
    (hiso : IsoSQ σ L U L'' U'') {i : ι} (htriv : ∀ u ∈ U'', σ i u - u ∈ L'') :
    ∀ u ∈ U, σ i u - u ∈ L := by
  obtain ⟨φ, m1, k1, -, e1⟩ := hiso
  intro u hu
  refine (k1 _ (U.sub_mem (hU i u hu) hu)).1 ?_
  have e : φ (σ i u - u) = (φ (σ i u) - σ i (φ u)) + (σ i (φ u) - φ u) := by
    rw [map_sub]; abel
  rw [e]
  exact Submodule.add_mem _ (e1 i u hu) (htriv _ (m1 u hu))

end JH

/-! ### Blocks and copies -/

section Mat

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **A simple constituent for the selected product lies in one copy of a natural module**
(`tensor:g7-centralizer-progress`). For the flag of `thm:group-1` and the output of `thm:large-component`, a
family `τ` of elements of the selected product `D` and a simple `τ`-subquotient `U/L` of `F_p^d`
on which `τ` acts nontrivially: there is a block `s` in the support of a selected factor, with
local data `(sg, w)`, such that `D` lies in the local component `Ŝ_s`, `dim U/L ≤ dim X_s`
(`coordN w`), and every element of `τ` acting trivially on the block acts trivially on `U/L`. -/
theorem block_of_ssq (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ} {out : LargeCompOut}
    (hcomp : LargeCompSpec H o c₀ C_star out) {J : Type*}
    (τ : J → GLin (ZMod p) (Vec p d)) (hτ : ∀ j, τ j ∈ selectedD H o C_star out.1 out.2.1)
    {L U : Submodule (ZMod p) (Vec p d)}
    (h : SSQ (fun j => (τ j : Vec p d →ₗ[ZMod p] Vec p d)) L U)
    (hnt : ∃ j, ∃ u ∈ U, (τ j : Vec p d →ₗ[ZMod p] Vec p d) u - u ∉ L) :
    ∃ s < FlagOut.t o, ∃ sg w, out.1.getD s none = some (sg, w) ∧
      (∃ f ∈ out.2.1, IsSelected H o C_star out.1 f ∧ s ∈ f.1) ∧
      selectedD H o C_star out.1 out.2.1 ≤ localS H o out.1 s ∧
      finrank (ZMod p) U - finrank (ZMod p) L ≤ coordN w ∧
      ∀ j, τ j ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) →
        ∀ u ∈ U, (τ j : Vec p d →ₗ[ZMod p] Vec p d) u - u ∈ L := by
  classical
  set σ : J → (Vec p d →ₗ[ZMod p] Vec p d) := fun j => (τ j : Vec p d →ₗ[ZMod p] Vec p d)
    with hσ
  set sD := selectedD H o C_star out.1 out.2.1 with hsD
  have hsDH : sD ≤ H := by
    rw [hsD, ← hcomp.item3.eq]
    exact Alg.matGroup_le_of_liftsOK hcomp.item3.lifts |> fun h1 => sup_le h1
      (Subgroup.map_subtype_le _)
  -- `D` stabilises every block
  have hsDstab : ∀ s < FlagOut.t o, sD ≤ stabSub H (FlagOut.U p d o s) := by
    intro s hs
    refine sup_le ((flag_opc_le_blockKer H o hS s hs).trans fun x hx => ⟨hx.1, hx.2.1⟩) ?_
    refine iSup₂_le fun f hf => iSup_le fun _ => ?_
    exact (hcomp.item2.le_nblk f hf).trans (nblk_le_stab hs)
  have hτH : ∀ j, τ j ∈ H := fun j => hsDH (hτ j)
  -- the flag is invariant
  have hlen := hS.isFlag
  set ℓ := FlagOut.len o with hℓ
  let M : ℕ → Submodule (ZMod p) (Vec p d) := fun i => FlagOut.flag p d o (min i ℓ)
  have hMinv : ∀ i, Inv σ (M i) := fun i j v hv => hlen.invariant _ (min_le_right _ _) _ (hτH j) v hv
  have hMmono : Monotone M := by
    intro i i' hii'
    show FlagOut.flag p d o (min i ℓ) ≤ FlagOut.flag p d o (min i' ℓ)
    have key : ∀ m, m < ℓ → FlagOut.flag p d o m ≤ FlagOut.flag p d o (m + 1) := fun m hm =>
      (hS.decomp m hm).2.1 ▸ le_sup_left
    have : ∀ a b, a ≤ b → b ≤ ℓ → FlagOut.flag p d o a ≤ FlagOut.flag p d o b := by
      intro a b hab hb
      induction b with
      | zero => rw [Nat.le_zero.1 hab]
      | succ b ihb =>
        rcases Nat.lt_or_ge a (b + 1) with h1 | h1
        · exact (ihb (by omega) (by omega)).trans (key b (by omega))
        · rw [show a = b + 1 by omega]
    exact this _ _ (min_le_min_right _ hii') (min_le_right _ _)
  have hM0 : M 0 = ⊥ := by show FlagOut.flag p d o (min 0 ℓ) = ⊥; simp [FlagOut.flag]
  have hUtop : U ≤ M ℓ := by
    show U ≤ FlagOut.flag p d o (min ℓ ℓ)
    rw [min_self, hlen.top]; exact le_top
  obtain ⟨i, hi, L1, U1, h1, hL1, hU1, i1⟩ := chain_localize M hMinv hMmono hM0 ℓ h hUtop
  have hMi : M i = FlagOut.flag p d o i := by show FlagOut.flag p d o (min i ℓ) = _; rw [min_eq_left hi.le]
  have hMi1 : M (i + 1) = FlagOut.flag p d o (i + 1) := by
    show FlagOut.flag p d o (min (i + 1) ℓ) = _; rw [min_eq_left (by omega)]
  rw [hMi] at hL1
  rw [hMi1] at hU1
  -- the blocks of layer `i`
  obtain ⟨hlt, hsup, -⟩ := hS.decomp i hi
  have hblk : ∀ a : Fin (FlagOut.nblocks o i), ∃ s < FlagOut.t o,
      FlagOut.L p d o s = FlagOut.flag p d o i ∧ FlagOut.U p d o s = FlagOut.block p d o i a := by
    intro a
    obtain ⟨s, hs, hsb⟩ := exists_blockIdx (o := o) hi a.2
    exact ⟨s, hs, by unfold FlagOut.L; rw [hsb], by unfold FlagOut.U; rw [hsb]⟩
  have hOinv : ∀ a : Fin (FlagOut.nblocks o i), Inv σ (FlagOut.block p d o i a) := by
    intro a j v hv
    obtain ⟨s, hs, -, hU⟩ := hblk a
    have hst := (hsDstab s hs (hτ j)).2
    rw [hU] at hst
    rw [← hst]
    exact Submodule.mem_map_of_mem hv
  have hFi : Inv σ (FlagOut.flag p d o i) := by
    have := hMinv i; rwa [hMi] at this
  have hU1' : U1 ≤ FlagOut.flag p d o i ⊔ partSum (n := FlagOut.nblocks o i)
      (fun a => FlagOut.block p d o i a) (FlagOut.nblocks o i) := by
    refine hU1.trans (le_of_eq_of_le hsup.symm (sup_le_sup_left ?_ _))
    refine iSup_le fun a => ?_
    exact le_iSup₂_of_le (f := fun (b : Fin (FlagOut.nblocks o i)) (_ : b.val <
      FlagOut.nblocks o i) => FlagOut.block p d o i b) a a.2 le_rfl
  obtain ⟨a, L2, U2, h2, hL2, hU2, i2⟩ := localize_above hOinv hFi (fun a => (hlt a).1.le) _
    le_rfl h1 hL1 hU1'
  obtain ⟨s, hs, hLs, hUs⟩ := hblk a
  rw [← hLs] at hL2
  rw [← hUs] at hU2
  have i12 : IsoSQ σ L U L2 U2 := isoSQ_trans h.invU h1.invU i1 i2
  -- triviality on the block passes to `U/L`
  have htrivBlock : ∀ j, τ j ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) →
      ∀ u ∈ U, σ j u - u ∈ L := by
    intro j hj
    refine triv_of_iso_one h.invU i12 fun u hu => hL2 ?_
    exact hj.2.2.2 u (hU2 hu)
  -- the block is in the support of a selected factor
  have hnotle : ¬ sD ≤ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
    intro hle
    obtain ⟨j, u, hu, hnu⟩ := hnt
    exact hnu (htrivBlock j (hle (hτ j)) u hu)
  have hsel : ∃ f ∈ out.2.1, IsSelected H o C_star out.1 f ∧ s ∈ f.1 := by
    by_contra hno
    push Not at hno
    exact hnotle ((LC.selectedD_le_blockKer_iff H o hS hcomp.item2 hs).2 fun f hf hfs hsf =>
      hno f hf hfs hsf)
  obtain ⟨f, hf, hfsel, hsf⟩ := hsel
  obtain ⟨-, hunb⟩ := (hcomp.item2.support f hf).2.2 s hsf
  have hloc := hcomp.item1 s hs
  cases hsw : out.1.getD s none with
  | none => rw [hsw] at hloc; exact absurd hloc hunb
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    have hloc' := hloc
    rw [hsw] at hloc'
    obtain ⟨-, -, -, -, -, -, hco, hcon⟩ := hloc'
    have hA := localS_some (H := H) (o := o) hsw
    obtain ⟨x, hx, -⟩ := hcon
    -- `D` lies in the local component
    have hsDS : sD ≤ localS H o out.1 s := by
      have hKS := (localS_blockKer H o hS c₀ out.1 s hs hloc).1
      refine sup_le ((flag_opc_le_blockKer H o hS s hs).trans hKS) ?_
      refine iSup₂_le fun f' hf' => iSup_le fun _ => ?_
      by_cases hsf' : s ∈ f'.1
      · rw [← hcomp.item2.image f' hf' s hsf']; exact le_sup_left
      · exact (not_not.1 (mt (hcomp.item2.supp f' hf' s hs).2 hsf')).trans hKS
    have hsDS' : ∀ j, τ j ∈ matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s)
        (FlagOut.U p d o s) := fun j => hA ▸ hsDS (hτ j)
    -- the copies of `X_s`
    let O : Fin (coordM w) → Submodule (ZMod p) (Vec p d) := fun b =>
      FlagOut.L p d o s ⊔ Submodule.span (ZMod p)
        (Set.range fun k : Fin (coordN w) => coordVec (p := p) w b k)
    have hLinv : Inv σ (FlagOut.L p d o s) := by
      intro j v hv
      have := flag_L_map H o hS s hs (τ j) (hτH j)
      rw [← this]; exact Submodule.mem_map_of_mem hv
    have hOinv' : ∀ b, Inv σ (O b) := by
      intro b j v hv
      have hle : O b ≤ (O b).comap (σ j) := by
        refine sup_le (fun v hv => Submodule.mem_sup_left (hLinv j v hv)) ?_
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hxk := hx ⟨τ j, hsDS' j⟩ b b.2 k
        show σ j (coordVec w b k) ∈ O b
        have e : σ j (coordVec (p := p) w b k) =
            (σ j (coordVec (p := p) w b k) - ∑ l : Fin (coordN w),
              x ⟨τ j, hsDS' j⟩ l k • coordVec (p := p) w b l) +
            ∑ l : Fin (coordN w), x ⟨τ j, hsDS' j⟩ l k • coordVec (p := p) w b l := by abel
        rw [e]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hxk) (Submodule.mem_sup_right
          (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
            (Submodule.subset_span ⟨l, rfl⟩)))
      exact hle hv
    have hUcopies : FlagOut.U p d o s ≤ FlagOut.L p d o s ⊔ partSum O (coordM w) := by
      rw [← hco.span]
      refine sup_le le_sup_left ?_
      rw [Submodule.span_le]
      rintro _ ⟨b, hb, k, hk, rfl⟩
      refine Submodule.mem_sup_right ?_
      refine (le_iSup₂_of_le (f := fun (b' : Fin (coordM w)) (_ : b'.val < coordM w) => O b')
        ⟨b, hb⟩ hb le_rfl) ?_
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    obtain ⟨b, L3, U3, h3, hL3, hU3, i3⟩ := localize_above hOinv' hLinv
      (fun b => le_sup_left) _ le_rfl h2 hL2 (hU2.trans hUcopies)
    have i13 : IsoSQ σ L U L3 U3 := isoSQ_trans h.invU h2.invU i12 i3
    refine ⟨s, hs, sg, w, hsw, ⟨f, hf, hfsel, hsf⟩, hsDS, ?_, htrivBlock⟩
    -- the dimension count
    have e1 := finrank_eq_of_isoSQ h.lt.le h3.lt.le i13
    have hOb : finrank (ZMod p) (O b) ≤ finrank (ZMod p) (FlagOut.L p d o s) + coordN w := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
      have := finrank_range_le_card (R := ZMod p)
        (fun k : Fin (coordN w) => coordVec (p := p) (d := d) w b k)
      rw [Fintype.card_fin] at this
      exact this
    have h5 := Submodule.finrank_mono hU3
    have h6 := Submodule.finrank_mono hL3
    have h7 := Submodule.finrank_mono h3.lt.le
    omega

end Mat

end GroupIso.W20Cent
