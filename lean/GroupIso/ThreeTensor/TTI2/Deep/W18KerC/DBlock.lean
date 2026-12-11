import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Cover

/-!
# The block of an argument in the joint flag

Supporting lemma for `W18KerC.d_structure` (`tensor:pairing-map-its-parameters`): on a call reaching Step G6,
each argument `V_k` is a block `s` of the joint flag of `thm:group-1` for `V_0 ⊕ V_1 ⊕ V_2`, its
local component (`thm:large-component`(1)) is classical with the central quotient of the large
classical component of `V_k`, and an element of `H` acting trivially on the block acts trivially
on `V_k`. The construction of the block is that of the proof of `W13Cover.arg_D`.

* `arg_block`.
-/

namespace GroupIso.W18KerC

open Matrix Module
open GroupIso.MatrixGroup
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W13Cover

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {k : ℕ} (hk : k < 3)
  (hirr : IrredArg f k) (hprim : PrimArg f k)

include hf hk hirr hprim in
/-- **The block of an argument in the joint flag** (`tensor:pairing-map-its-parameters`, with
`thm:large-component`(1), `thm:large-component`, and the uniqueness of the large local component,
`matrix:local-structural-input-its-construction`): on an initialized call with an irreducible argument `V_k` without permuted
decomposition, carrying a large classical component of multiplicity one, and for `C ≥ lcC1`,
there is a block `s` of the joint flag (for `thm:large-component` run on `V_0 ⊕ V_1 ⊕ V_2`) of
prime-field dimension `dim V_k`, whose local component is classical with central quotient of
order `> p^{C d₀}`, such that every element of `H` acting trivially on the block acts trivially
on `V_k`. (From the proof of `W13Cover.arg_D`.) -/
theorem arg_block [Fact f.1.field.p.Prime] {C : ℕ} (hC : lcC1 ≤ C) (hini : Initialized f)
    (hlarge : ∃ sg w, locK f.1 k = some (sg, w) ∧
      IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
      pOf f ^ (C * origDim f) <
        centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
          (blockKer (matK f.1 k).H
            (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
            (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)))
    (hmult : ∀ sg w, locK f.1 k = some (sg, w) → w.length < 2)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) :
    ∃ s < FlagOut.t (flagA (jInst f.1)),
      IsClassicalLocal (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)).1 s ∧
      FlagOut.dim f.1.field.p (jDim f.1) (flagA (jInst f.1)) s = f.1.d k ∧
      f.1.field.p ^ (C * origDim f) < centralQuotCard
        (localS (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)).1 s)
        (blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
          (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)) ∧
      ∀ h : f.1.H, rhoJ ρ h ∈ blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1)
          (flagA (jInst f.1)) s) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s) →
        ρ k h = 1 := by
  classical
  have hv := hf.ok.1.2.2
  have hb := bookOK_of_init hf hini
  have hjD : 2 * jDim f.1 ≤ origDim f := by
    have h0 := hb.dim_le 0 (by norm_num)
    have h1 := hb.dim_le 1 (by norm_num)
    have h2 := hb.dim_le 2 (by norm_num)
    have h := hb.ref_le
    unfold jDim; omega
  have hkD : f.1.d k ≤ jDim f.1 := by unfold jDim; interval_cases k <;> omega
  have hd : 0 < f.1.d k := dk_pos_of_large hlarge
  have hC68 : 68 ≤ C := le_trans le_lcC1 hC
  have hC0 : lcC0 ≤ C := le_trans lcC0_le_lcC1 hC
  obtain ⟨hle, hN0, hQ0, hbig0, hirr0, hnt0, w0, hco0, hM0, hcls0⟩ :=
    local_data hf hk hd hirr hprim hC68 hlarge hmult (by omega)
  -- the joint action
  have hex : ∀ g ∈ GJ f.1, ∃ h, rhoJ ρ h = g := fun g hg =>
    (mem_jInst_iff hρ hv.reps_len hv.perms (dims3 hf) g).1 hg
  have hmem : ∀ h, rhoJ ρ h ∈ GJ f.1 := rhoJ_mem hρ hv.reps_len hv.perms (dims3 hf)
  have hS : FlagOut.Spec f.1.field.p (jDim f.1) (flagA (jInst f.1)) (GJ f.1) := (jLC_valid hf).2
  have hcomp : LargeCompSpec (GJ f.1) (flagA (jInst f.1)) lcC0 C (lcAlg C (jLC f.1)) :=
    lcAlg_spec hC (jLC f.1) (jLC_valid hf)
  have hι := ιK_injective (I := f.1) hk
  have hUinv := U_inv ρ hex hk
  have hUirr := U_irr ρ hmem hk (hirr ρ hρ)
  have hU0 : LinearMap.range (ιK f.1 k) ≠ ⊥ := by
    intro h0
    have : ιK f.1 k (Pi.single ⟨0, hd⟩ 1) ∈ LinearMap.range (ιK f.1 k) :=
      LinearMap.mem_range_self _ _
    rw [h0, Submodule.mem_bot, ← map_zero (ιK f.1 k)] at this
    have := congrFun (hι this) ⟨0, hd⟩
    simp at this
  obtain ⟨j, hj, hUL, hLU⟩ := GroupIso.Deg2.R2bStruct.layer_exists hS _ hUinv
    (fun W hW hWi => hUirr W hW hWi) hU0
  -- one block
  let act : GJ f.1 → (Fin (f.1.d k) → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p]
      (Fin (f.1.d k) → ZMod f.1.field.p) :=
    fun g => ((psiJ ρ hex hk g : GLin (ZMod f.1.field.p) (Fin (f.1.d k) → ZMod f.1.field.p)) :
      (Fin (f.1.d k) → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p] (Fin (f.1.d k) → ZMod f.1.field.p))
  have hactH : ∀ h, act ⟨rhoJ ρ h, hmem h⟩ = Matrix.toLin' (ρ k h) := fun h => by
    dsimp only [act]
    rw [psiJ_eq ρ hex hk rfl, GroupIso.W5Deep.rhoU_apply]
  obtain ⟨hnb, hblk⟩ := one_block hS (ιK f.1 k) hι hj hUL hLU act
    (fun g v => psiJ_embed ρ hex hk g v) (fun s W h2 hne hind htop hp => by
      refine hprim ρ hρ s W h2 hne hind htop fun h i => ?_
      obtain ⟨j', hj'⟩ := hp ⟨rhoJ ρ h, hmem h⟩ i
      exact ⟨j', by rw [← hactH]; exact hj'⟩)
  -- the block of `V_k` in the joint flag
  obtain ⟨s, hs, hsj⟩ := GroupIso.Deg2.R2bStruct.exists_blockIdx (o := flagA (jInst f.1)) hj
    (show 0 < FlagOut.nblocks (flagA (jInst f.1)) j by omega)
  have hLs : FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s =
      FlagOut.flag f.1.field.p (jDim f.1) (flagA (jInst f.1)) j :=
    GroupIso.Deg2.R2bStruct.flag_L_of hsj
  have hUs : FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s =
      FlagOut.flag f.1.field.p (jDim f.1) (flagA (jInst f.1)) (j + 1) :=
    (GroupIso.Deg2.R2bStruct.flag_U_of hsj).trans hblk
  have hinvj := hS.isFlag.invariant j hj.le
  have hinvj1 := hS.isFlag.invariant (j + 1) hj
  have hGstab : ∀ g ∈ GJ f.1, g ∈ stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1)
      (flagA (jInst f.1)) s) := fun g hg => ⟨hg, by rw [hUs]; exact glin_map_eq g (hinvj1 g hg)⟩
  have hLinv : ∀ g ∈ stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s),
      ∀ l ∈ FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s,
        ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) :
          Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] _) l ∈
        FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s := fun g hg l hl => by
    rw [hLs] at hl ⊢; exact hinvj g hg.1 l hl
  have hLU' : FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s ⊔
      LinearMap.range (ιK f.1 k) = FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s := by
    rw [hLs, hUs]; exact hLU
  have hUL' : LinearMap.range (ιK f.1 k) ⊓ FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s
      = ⊥ := by rw [hLs]; exact hUL
  have hdims : FlagOut.dim f.1.field.p (jDim f.1) (flagA (jInst f.1)) s = f.1.d k := by
    rw [FlagOut.dim, ← hLU', finrank_sup_range (ιK f.1 k) hι hUL']; omega
  -- the action of the stabiliser on `V_k`
  have hStG : stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s) ≤
      GJ f.1 := fun g hg => hg.1
  have hψmem : ∀ g : stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s),
      ((psiJ ρ hex hk).comp (Subgroup.inclusion hStG)) g ∈ (matK f.1 k).H :=
    fun g => (GroupIso.W5Deep.mem_matK_iff hρ hv.reps_len hv.perms
      (GroupIso.W5Deep.k_lt_dims hf hk) _).2 ⟨_, rfl⟩
  let ψ : stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s) →*
      (matK f.1 k).H :=
    ((psiJ ρ hex hk).comp (Subgroup.inclusion hStG)).codRestrict _ hψmem
  have hψval : ∀ g, ((ψ g : (matK f.1 k).H) : GLin (ZMod (matK f.1 k).p)
      (Vec (matK f.1 k).p (matK f.1 k).d)) = psiJ ρ hex hk ⟨g, g.2.1⟩ := fun _ => rfl
  have hψspec : ∀ (g : stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s))
      v, ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) :
        Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] _) (ιK f.1 k v) =
      ιK f.1 k (((psiJ ρ hex hk ⟨g, g.2.1⟩ : GLin (ZMod f.1.field.p)
        (Fin (f.1.d k) → ZMod f.1.field.p)) : (Fin (f.1.d k) → ZMod f.1.field.p) →ₗ[ZMod
          f.1.field.p] _) v) :=
    fun g v => psiJ_embed ρ hex hk ⟨g, g.2.1⟩ v
  have hψs : Function.Surjective ψ := by
    intro x
    obtain ⟨h, hx⟩ := (GroupIso.W5Deep.mem_matK_iff hρ hv.reps_len hv.perms
      (GroupIso.W5Deep.k_lt_dims hf hk) _).1 x.2
    refine ⟨⟨rhoJ ρ h, hGstab _ (hmem h)⟩, Subtype.ext ?_⟩
    show psiJ ρ hex hk ⟨rhoJ ρ h, hmem h⟩ = _
    rw [psiJ_eq ρ hex hk rfl, hx]
  have hψker : ∀ g, ψ g = 1 ↔ (g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) ∈
      blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
        (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s) := by
    intro g
    constructor
    · intro h1
      have h1' := congrArg Subtype.val h1
      rw [hψval] at h1'
      have hfix : ∀ v, ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) :
          Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] _) (ιK f.1 k v) = ιK f.1 k v := by
        intro v; rw [hψspec, h1']; rfl
      refine ⟨g.2.1, g.2.2, glin_map_eq _ (hLinv g g.2), fun u hu => ?_⟩
      rw [← hLU'] at hu
      obtain ⟨l, hl, m, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add, hfix, add_sub_add_right_eq_sub]
      exact Submodule.sub_mem _ (hLinv g g.2 l hl) hl
    · intro hkk
      apply Subtype.ext
      show psiJ ρ hex hk ⟨g, g.2.1⟩ = 1
      apply Units.ext
      refine LinearMap.ext fun v => hι ?_
      have h1 := hkk.2.2.2 (ιK f.1 k v) (hLU' ▸ Submodule.mem_sup_right
        (LinearMap.mem_range_self _ _))
      have h2 : ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) :
          Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] _) (ιK f.1 k v) - ιK f.1 k v ∈
          LinearMap.range (ιK f.1 k) := by
        rw [hψspec, ← map_sub]; exact LinearMap.mem_range_self _ _
      have h3 : _ ∈ LinearMap.range (ιK f.1 k) ⊓ FlagOut.L f.1.field.p (jDim f.1)
          (flagA (jInst f.1)) s := ⟨h2, h1⟩
      rw [hUL', Submodule.mem_bot, sub_eq_zero, hψspec] at h3
      exact h3
  have hψker' : ψ.ker = (blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
      (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)).subgroupOf
        (stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)) := by
    ext g; rw [MonoidHom.mem_ker, hψker, Subgroup.mem_subgroupOf]
  have hpK : Fact (matK f.1 k).p.Prime := ⟨hf.ok.1.1⟩
  have hnz : NeZero (matK f.1 k).p := ⟨hf.ok.1.1.ne_zero⟩
  have hfinE : Finite (Vec (matK f.1 k).p (matK f.1 k).d →ₗ[ZMod (matK f.1 k).p]
      Vec (matK f.1 k).p (matK f.1 k).d) :=
    Finite.of_injective _ (LinearMap.toMatrix' (R := ZMod (matK f.1 k).p)).injective
  have hfinH : Finite (GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) :=
    Finite.of_injective _ Units.val_injective
  have hcardS : Nat.card ((locIncl f k hle).range ⧸ Subgroup.center (locIncl f k hle).range) ≤
      Nat.card (matK f.1 k).H :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)).trans
      (Nat.card_le_card_of_injective _ Subtype.val_injective)
  have hp1 : 1 ≤ f.1.field.p := (Fact.out : f.1.field.p.Prime).one_lt.le
  have hpow : ∀ a b : ℕ, a ≤ b → f.1.field.p ^ a ≤ f.1.field.p ^ b :=
    fun a b h => Nat.pow_le_pow_right (by omega) h
  have hbigk : f.1.field.p ^ (lcC0 * f.1.d k) ≤ f.1.field.p ^ (C * origDim f) :=
    hpow _ _ (Nat.mul_le_mul hC0 (by omega))
  have hbig5 : pOf f ^ (5 * f.1.d k) ≤ pOf f ^ (C * origDim f) :=
    hpow _ _ (Nat.mul_le_mul (by omega) (by omega))
  have hbigJ : pOf f ^ (C * jDim f.1) ≤ pOf f ^ (C * origDim f) :=
    hpow _ _ (Nat.mul_le_mul le_rfl (by omega))
  -- item 1 at the block of `V_k`
  have hit := hcomp.item1 s hs
  rcases hloc : (lcAlg C (jLC f.1)).1.getD s none with _ | ⟨sg, w⟩
  · exfalso
    rw [hloc] at hit
    have hrel : (blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
        (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)).relIndex
          (stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)) =
        Nat.card (matK f.1 k).H := by
      rw [Subgroup.relIndex, ← hψker', Subgroup.index_ker, MonoidHom.range_eq_top.2 hψs,
        Subgroup.card_top]
    have h1 : IsBoundedBlock (GJ f.1) (flagA (jInst f.1)) lcC0 s := hit
    unfold IsBoundedBlock at h1
    rw [hrel, hdims] at h1
    have := lt_of_le_of_lt hbigk (lt_of_lt_of_le hbig0 hcardS)
    omega
  rw [hloc] at hit
  obtain ⟨-, -, hŜst, hŜn, hidx, hqs, hco, hstd⟩ := hit
  rw [hdims] at hidx hco
  obtain ⟨hrange, hcq⟩ := match_core ψ hψs hψker hŜst hŜn hqs hidx (locIncl f k hle).range hQ0
    (lt_of_le_of_lt hbig5 hbig0)
  obtain ⟨-, hcl⟩ := classical_transfer hd (ιK f.1 k) hι hUL' hLU' hLinv ψ hψspec hψker hŜst hco
    hle hrange hirr0 hco0 hM0 hcls0 hstd
  have hcl' : IsClassicalLocal (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)).1 s :=
    ⟨sg, w, hloc, by rw [LCLink.localS_eq_of_getD hloc]; exact hcl⟩
  refine ⟨s, hs, hcl', hdims, ?_, fun h hh => ?_⟩
  · rw [LCLink.localS_eq_of_getD hloc, hcq]
    exact hbig0
  · have h1 : ψ ⟨rhoJ ρ h, hGstab _ (hmem h)⟩ = 1 := (hψker _).2 hh
    have h2 := congrArg Subtype.val h1
    rw [hψval, psiJ_eq ρ hex hk rfl] at h2
    apply Matrix.toLin'.injective
    rw [← GroupIso.W5Deep.rhoU_apply, h2, Matrix.toLin'_one]
    rfl

end GroupIso.W18KerC
