import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Block

/-!
# The selected classical product acts irreducibly on each argument

Supporting lemmas for `GroupIso.W11Deep.g6_cover` (`tensor:pairing-map-its-parameters`).

* `local_data`: on an argument with a large classical component of multiplicity one (the local
  output of `thm:large-component` on `V_k`, `W6Deep.locK`), the local component `S ≤ H_k` is
  normal and quasisimple, `|S/Z(S)| > p^{C d}`, and `S` acts irreducibly on `V_k`.
* `arg_D`: the preimage `D̂` of the selected classical product `D` of `thm:large-component`(3) for
  the joint action acts on `V_k` through a group containing `S`; hence `D̂` acts irreducibly and
  nontrivially on `V_k`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W13Cover

open Matrix Module
open GroupIso.MatrixGroup
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK)
open GroupIso.W9Deep GroupIso.W10Deep

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {k : ℕ} (hk : k < 3) (hd : 0 < f.1.d k)
  (hirr : IrredArg f k) (hprim : PrimArg f k)

/-- The local component of `V_k` from the local output `locK`. -/
noncomputable abbrev locS (f : CallSt) (k : ℕ) :
    Subgroup (GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) :=
  localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0

/-- The inclusion of the local component into the group of `V_k`. -/
noncomputable abbrev locIncl (f : CallSt) (k : ℕ) (h : locS f k ≤ (matK f.1 k).H) :
    locS f k →* (matK f.1 k).H :=
  Subgroup.inclusion h

include hf hk hd hirr hprim in
/-- **The large classical local component of an argument** (`thm:large-component`, `tensor:the-group-reductions`, `tensor:G5`): normal, quasisimple, of central quotient above `p^{C d}`, acting irreducibly on
`V_k`. -/
theorem local_data {C : ℕ} (hC : 68 ≤ C)
    (hlarge : ∃ sg w, locK f.1 k = some (sg, w) ∧
      IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
      pOf f ^ (C * origDim f) <
        centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
          (blockKer (matK f.1 k).H
            (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
            (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)))
    (hmult : ∀ sg w, locK f.1 k = some (sg, w) → w.length < 2) (hD : f.1.d k ≤ origDim f) :
    ∃ hle : locS f k ≤ (matK f.1 k).H,
      (locIncl f k hle).range.Normal ∧ IsQuasisimple (locIncl f k hle).range ∧
      pOf f ^ (C * origDim f) <
        Nat.card ((locIncl f k hle).range ⧸ Subgroup.center (locIncl f k hle).range) ∧
      (∀ W : Submodule (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d),
        (∀ q ∈ locS f k, ∀ v ∈ W, ((q : GLin _ _) : Vec (matK f.1 k).p (matK f.1 k).d →ₗ[ZMod
          (matK f.1 k).p] _) v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∃ q ∈ locS f k, ∃ v, ((q : GLin _ _) : Vec (matK f.1 k).p (matK f.1 k).d →ₗ[ZMod
        (matK f.1 k).p] _) v ≠ v) ∧
      ∃ w0, CoordsOK (p := (matK f.1 k).p) (d := (matK f.1 k).d) ⊥ ⊤ (matK f.1 k).d w0 ∧
        coordM w0 = 1 ∧ ConstituentIs ⊥ (locS f k) (blockKer (matK f.1 k).H ⊥ ⊤) w0
          (fun ρ => IsClassicalNatural 0 0 ρ) := by
  classical
  have hpF : Fact (matK f.1 k).p.Prime := ⟨hf.ok.1.1⟩
  obtain ⟨sg0, w0, hloc0, hcls0, hbig0⟩ := hlarge
  have hspec := locK_spec' hf hk hd hirr hprim
  rw [hloc0] at hspec
  obtain ⟨-, -, hSstab, hSn, -, hqs, hco, -⟩ := hspec
  have hL : FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊥ :=
    L_zero' hf hk hd hirr hprim
  have hU : FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊤ :=
    U_zero' hf hk hd hirr hprim
  have hdim : FlagOut.dim (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = f.1.d k :=
    dim_zero' hf hk hd hirr hprim
  have hgetD : [locK f.1 k].getD 0 none = some (sg0, w0) := by simp [hloc0]
  have hSeq : locS f k =
      matGroup (matK f.1 k).p (matK f.1 k).d sg0 ⊔ blockKer (matK f.1 k).H ⊥ ⊤ := by
    unfold locS
    rw [LCLink.localS_eq_of_getD hgetD, hL, hU]
  rw [hL, hU] at hSstab hSn hqs hco
  rw [hdim] at hco
  rw [← hSeq] at hSstab hSn hqs
  have hstab : stabSub (matK f.1 k).H ⊤ = (matK f.1 k).H := by
    ext g
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [Submodule.map_top, LinearMap.range_eq_top]
    have := (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ g).surjective
    rwa [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv] at this
  rw [hstab] at hSstab hSn
  have hle : locS f k ≤ (matK f.1 k).H := hSstab
  -- the kernel of the block action is trivial
  have hker : ∀ q : locS f k,
      locIncl f k hle q = 1 ↔ (q : GLin _ _) ∈ blockKer (matK f.1 k).H ⊥ ⊤ := by
    intro q
    constructor
    · intro h1
      have : (q : GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) = 1 :=
        congrArg Subtype.val h1
      rw [this]; exact Subgroup.one_mem _
    · intro hq
      apply Subtype.ext
      apply Units.ext
      exact LinearMap.ext (mem_blockKer_bot_top hq)
  have hcard := GroupIso.Deg2.R2bStruct.centralQuotCard_eq_range (locIncl f k hle) hker
  rw [hL, hU] at hbig0
  -- the classical constituent
  obtain ⟨sg', w', hgd, hcon⟩ := hcls0
  rw [hgetD] at hgd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hgd)
  rw [hL, hU] at hcon
  have hM : coordM w0 = 1 := by
    have h1 := hmult _ _ hloc0
    have h2 := hco.card
    have h3 : coordM w0 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h2; omega
    unfold coordM at h3 ⊢
    omega
  refine ⟨hle, ?_, qs_range _ hker hqs, ?_, ?_, ?_, w0, hco, hM, hcon⟩
  · rw [locIncl, Subgroup.inclusion_range]; exact hSn
  · rwa [← hcard]
  · intro W hW
    exact local_irred hle hco hM hcon hC hD hbig0 W hW
  · have h1 : 1 < centralQuotCard (locS f k) (blockKer (matK f.1 k).H ⊥ ⊤) :=
      lt_of_le_of_lt (Nat.one_le_pow _ _ hpF.out.pos) hbig0
    obtain ⟨q, hq, hqK⟩ := exists_not_mem_of_centralQuotCard h1
    refine ⟨q, hq, ?_⟩
    by_contra hall
    push Not at hall
    exact hqK (blockKer_bot_top (hle hq) hall)

/-- A large component forces a positive dimension. -/
theorem dk_pos_of_large {C : ℕ} [Fact f.1.field.p.Prime]
    (hlarge : ∃ sg w, locK f.1 k = some (sg, w) ∧
      IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
      pOf f ^ (C * origDim f) <
        centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
          (blockKer (matK f.1 k).H
            (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
            (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0))) :
    0 < f.1.d k := by
  obtain ⟨-, -, -, -, hbig⟩ := hlarge
  by_contra h0
  have h0 : (matK f.1 k).d = 0 := by show f.1.d k = 0; omega
  have hsub : Subsingleton (GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) := by
    refine ⟨fun a b => Units.ext (LinearMap.ext fun v => ?_)⟩
    funext i
    exact absurd i.2 (by omega)
  have : Finite (GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) :=
    Finite.of_subsingleton
  have h1 := centralQuotCard_le_card (A := localS (matK f.1 k).H (flagA (matK f.1 k))
    [locK f.1 k] 0) (K := blockKer (matK f.1 k).H
      (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
      (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0))
  have h2 : Nat.card (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0) ≤ 1 := by
    let _ : Unique (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0) :=
      uniqueOfSubsingleton 1
    rw [Nat.card_unique]
  have h3 := Nat.one_le_pow (C * origDim f) (pOf f) (Fact.out : f.1.field.p.Prime).pos
  omega

include hf hk hirr hprim in
/-- **The preimage of the selected classical product acts irreducibly and nontrivially on each
argument** (`tensor:pairing-map-its-parameters`, from `thm:large-component`(2)–(3), `thm:large-component`, and the
uniqueness of the large local component, `matrix:local-structural-input-its-construction`). On an initialized call with an
irreducible argument `V_k` without permuted decomposition, carrying a large classical component
of multiplicity one, and for `C ≥ lcC1`: the elements of `H` whose joint action lies in the
selected product `D̂ = ⟨dG⟩ O_p` act on `V_k` irreducibly, and not all trivially. -/
theorem arg_D [Fact f.1.field.p.Prime] {C : ℕ} (hC : lcC1 ≤ C) (hini : Initialized f)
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
    (∀ W : Submodule (ZMod f.1.field.p) (Fin (f.1.d k) → ZMod f.1.field.p),
      (∀ h, rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1) → ∀ v ∈ W, ρ k h *ᵥ v ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧
    ∃ h, rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1) ∧ ∃ v, ρ k h *ᵥ v ≠ v := by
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
  have hN0' := hN0
  obtain ⟨hrange, hcq⟩ := match_core ψ hψs hψker hŜst hŜn hqs hidx (locIncl f k hle).range hQ0
    (lt_of_le_of_lt hbig5 hbig0)
  obtain ⟨-, hcl⟩ := classical_transfer hd (ιK f.1 k) hι hUL' hLU' hLinv ψ hψspec hψker hŜst hco
    hle hrange hirr0 hco0 hM0 hcls0 hstd
  have hcl' : IsClassicalLocal (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)).1 s :=
    ⟨sg, w, hloc, by rw [LCLink.localS_eq_of_getD hloc]; exact hcl⟩
  have hsize : f.1.field.p ^ (C * jDim f.1) < centralQuotCard
      (localS (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)).1 s)
      (blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
        (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)) := by
    rw [LCLink.localS_eq_of_getD hloc, hcq]
    exact lt_of_le_of_lt hbigJ hbig0
  obtain ⟨fa, hfa, hsel, hsfa⟩ := hcomp.item3.covers s hs hcl' hsize
  have himg := hcomp.item2.image fa hfa s hsfa
  rw [LCLink.localS_eq_of_getD hloc] at himg
  have hfaD : factorQ (GJ f.1) fa ≤ liftGroup (GJ f.1) (dG C f.1) :=
    GroupIso.Deg2.R2bStruct.factorQ_le_selD C hcomp hfa hsel
  have hfaG : factorQ (GJ f.1) fa ≤ GJ f.1 :=
    le_trans hfaD (GroupIso.Deg2.R2bStruct.selD_le C hcomp)
  -- every element of the local component of `V_k` comes from `D̂`
  have hcont : ∀ q ∈ locS f k, ∃ h, rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1) ∧
      (GroupIso.W5Deep.rhoU ρ k h : GLin _ _) = q := by
    intro q hq
    have hq' : locIncl f k hle ⟨q, hq⟩ ∈ (ψ.comp (Subgroup.inclusion hŜst)).range := by
      rw [hrange]; exact ⟨_, rfl⟩
    obtain ⟨g, hg⟩ := hq'
    have hfaSt : factorQ (GJ f.1) fa ≤ stabSub (GJ f.1)
        (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s) :=
      fun x hx => hGstab x (hfaG hx)
    have hKSt : blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
        (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s) ≤
        stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s) :=
      fun x hx => ⟨hx.1, hx.2.1⟩
    have hKn : ((blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
        (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)).subgroupOf
          (stabSub (GJ f.1) (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s))).Normal := by
      rw [← hψker']; exact ψ.normal_ker
    have hgm : Subgroup.inclusion hŜst g ∈ (factorQ (GJ f.1) fa).subgroupOf _ ⊔
        (blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)
          (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) s)).subgroupOf _ := by
      rw [← Subgroup.subgroupOf_sup hfaSt hKSt, himg, Subgroup.mem_subgroupOf]
      exact g.2
    obtain ⟨a, ha, b, hb', hab⟩ := Subgroup.mem_sup_of_normal_right.1 hgm
    have hψb : ψ b = 1 := (hψker b).2 (Subgroup.mem_subgroupOf.1 hb')
    have hψa : ψ a = locIncl f k hle ⟨q, hq⟩ := by
      rw [← hg, MonoidHom.comp_apply, ← hab, map_mul, hψb, mul_one]
    have ha' : (a : GLin _ _) ∈ factorQ (GJ f.1) fa := Subgroup.mem_subgroupOf.1 ha
    obtain ⟨h, hh⟩ := hex _ (hfaG ha')
    refine ⟨h, hh ▸ hfaD ha', ?_⟩
    have e1 := congrArg Subtype.val hψa
    rw [hψval] at e1
    rw [← psiJ_eq ρ hex hk (g := ⟨a, a.2.1⟩) hh]
    exact e1
  refine ⟨fun W hW => hirr0 W fun q hq v hv => ?_, ?_⟩
  · obtain ⟨h, hD, hhq⟩ := hcont q hq
    rw [← hhq, GroupIso.W5Deep.rhoU_apply]
    exact hW h hD v hv
  · obtain ⟨q, hq, v, hv⟩ := hnt0
    obtain ⟨h, hD, hhq⟩ := hcont q hq
    refine ⟨h, hD, v, ?_⟩
    rw [← hhq, GroupIso.W5Deep.rhoU_apply] at hv
    exact hv

end GroupIso.W13Cover
