import GroupIso.ThreeTensor.TTI2.Deep.W17Ker.Kernel
import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.DBlock
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.Orig

/-!
# The components of the selected classical product above the kernel on the arguments

The structural input on the arguments for `W16RunFacts.kerComm_mod_R` (the proof of
`tensor:affine-normalization`, `tensor:pairing-map-its-parameters`, `tensor:restriction-c-r`): the preimage `D̂` of the
selected classical product `D` (`W11Deep.InD`) is generated, modulo the kernel `K` of the action
on the three arguments, by subgroups `A_j ≥ K` with `A_j/K` quasisimple, with nonalternating
central quotient of order `> p^{C d₀}`.

* `comap_cqIso`: pulling back along a homomorphism whose image contains `A` preserves the
  central quotient of `A/N`.
* `rhoJ_eq_one`: an element acting trivially on the three arguments has trivial joint action.
* `cqNonalt_of_classical_big`: a classical local component whose central quotient exceeds
  `p^{68 d_s}` has natural dimension `> 68`, so its central quotient is not alternating (the
  argument of `LCSel.cqNonalt_of_classical`, with the size bound in place of `c₀ ≥ 69`).
* `d_structure`: the `A_j` are the preimages of the selected factors `Q_I` over the blocks of the
  three arguments (`arg_block`); a selected factor over no such block acts trivially on the
  arguments.
-/

namespace GroupIso.W18KerC

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK)
open GroupIso.W9Deep GroupIso.W10Deep

section Pull

variable {Γ G : Type*} [Group Γ] [Group G]

/-- **Pulling back preserves the central quotient**: if `N ≤ A ≤ φ(Γ)` and `N ⊴ A`, then
`φ⁻¹(A)/φ⁻¹(N) ≅ A/N`, so their central quotients are isomorphic. -/
theorem comap_cqIso (φ : Γ →* G) {A N : Subgroup G} (hA : A ≤ φ.range)
    [hn : (N.subgroupOf A).Normal] :
    ∃ _ : ((N.comap φ).subgroupOf (A.comap φ)).Normal,
      Nonempty (CQ (A.comap φ) (N.comap φ) ≃* CQ A N) := by
  let ι : A.comap φ →* A := (φ.comp (A.comap φ).subtype).codRestrict A fun x => x.2
  let θ : A.comap φ →* A ⧸ N.subgroupOf A := (QuotientGroup.mk' (N.subgroupOf A)).comp ι
  have hθ : Function.Surjective θ := by
    intro z
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨x, hx⟩ := hA ha
    refine ⟨⟨x, show φ x ∈ A from hx ▸ ha⟩, ?_⟩
    simp only [θ, MonoidHom.comp_apply]
    congr 1
    exact Subtype.ext hx
  have hker : θ.ker = (N.comap φ).subgroupOf (A.comap φ) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    simp only [θ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    rfl
  have hnorm : ((N.comap φ).subgroupOf (A.comap φ)).Normal := hker ▸ θ.normal_ker
  refine ⟨hnorm, ⟨?_⟩⟩
  have e : (A.comap φ) ⧸ (N.comap φ).subgroupOf (A.comap φ) ≃* A ⧸ N.subgroupOf A :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective θ hθ)
  exact QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)

end Pull

/-- **An element acting trivially on the three arguments has trivial joint action.** -/
theorem rhoJ_eq_one {I : QTMTInst} [Fact I.field.p.Prime]
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)} {z : I.H}
    (hz : ∀ i < 3, ρ i z = 1) : rhoJ ρ z = 1 := by
  have e : jHom ρ z = jHom ρ 1 := by
    simp only [jHom_apply, jMatZ]
    congr 1
    apply GroupIso.GroupIsoSec.CohomAlg.shapeMat_congr
    intro c hc g hg
    have e3 : GroupIso.Deg2.R4b.sumShape 3 =
        [[⟨0, false, 0⟩], [⟨1, false, 0⟩], [⟨2, false, 0⟩]] := rfl
    rw [e3] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp only [List.mem_singleton] at hg <;> subst hg <;>
      simp [hz]
  have : rhoJ ρ z = rhoJ ρ 1 := by
    simp only [rhoJ, MonoidHom.comp_apply]
    congr 1
    exact Units.ext e
  rw [this, map_one]

/-- **A classical local component above `p^{68 d_s}` is not alternating** (`matrix:local-structural-input-its-construction`, `thm:large-component`; the argument of `LCSel.cqNonalt_of_classical` with the size bound in place of
`c₀ ≥ 69`): its natural classical group `T ≤ GL(a, K)` satisfies
`p^{68 d_s} < |S_s/Z(S_s)| ≤ |T| < |K|^{a²}` and `[K : F_p]·a ≤ d_s`, so `a > 68`. -/
theorem cqNonalt_of_classical_big {p d : ℕ} [Fact p.Prime]
    {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut} (hS : FlagOut.Spec p d o H) {c₀ : ℕ}
    {loc : List LocalOut} {s : ℕ} (hs : s < FlagOut.t o)
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hcl : IsClassicalLocal H o loc s)
    (hbig : p ^ (68 * FlagOut.dim p d o s) <
      centralQuotCard (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    CQNonalt (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) := by
  classical
  obtain ⟨sg, w, hsw, x, hx, hN, ρ, hρ, hcn⟩ := hcl
  rw [hsw] at hloc
  obtain ⟨-, -, hSstab, -, -, -, hw, -⟩ := hloc
  have hA := localS_some (H := H) (o := o) hsw
  rw [← hA] at hSstab
  set ds := FlagOut.dim p d o s with hds
  obtain ⟨Kf, fK, fiK, aK, a, e, T, hT, h1, h2⟩ := hcn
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
  have hds1 : 1 ≤ ds := by
    have := Submodule.finrank_lt_finrank_of_lt (flag_U_le H o hS s hs).1
    simp only [hds, FlagOut.dim]
    omega
  have hnds : coordN w ≤ ds := by
    have := hw.card
    rcases Nat.eq_zero_or_pos (coordM w) with h0 | hpos
    · rw [h0, zero_mul] at this; omega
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
  have ha : 68 < a := by
    have : ds * 68 < ds * a := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have ha64 : 64 ≤ a := by omega
  exact cqNonalt_of_mulEquiv eT (classical_nonalt_of_ge (p := p) ha64 T hT)

/-- **The components of the selected classical product above the kernel on the arguments**
(`tensor:pairing-map-its-parameters`, from `thm:large-component`(2)–(3), `thm:large-component`, for the joint
action of `H` on `V_0 ⊕ V_1 ⊕ V_2`, and the exit shape of Step G2, `tensor:degree-two-exit`).

There is `C₁` such that for every `C ≥ C₁`, on every call `f` satisfying the invariant `TInv`,
initialized, with irreducible arguments without permuted decomposition, all three with a large
classical component (`W11Deep.G2Exit`) of multiplicity one (`¬ W7Deep.G5Paper`), for every
representation `ρ` with the listed matrices, there is a list of subgroups `A_j` of `H`, each
quasisimple modulo the kernel `K` of the action on the arguments (`W17Ker.kSub`), with
nonalternating central quotient of order `> p^{C d₀}` (`d₀ = origDim f`), such that every
element of the preimage `D̂` of the selected classical product lies in `K ⨆_j A_j`.

Proof: the `A_j` are the preimages of the selected factors `Q_I` of `thm:large-component` for
the joint action over the blocks `s_k` of the three arguments (`arg_block`); the central quotient
of such a factor is that of the local component of `s_k` (`LC.centralQuotCard_factor`), which is
that of the large classical component of `V_k` (`> p^{C d₀}`), and it is not alternating
(`cqNonalt_of_classical_big`); a selected factor over none of the `s_k` acts trivially on every
block `s_k`, hence on the arguments; and `O_p` of the joint matrix group is the image of `K`. -/
theorem d_structure : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → Initialized f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∃ As : List (Subgroup f.1.H),
        (∀ A ∈ As, IsQuasisimpleMod A (GroupIso.W17Ker.kSub ρ) ∧
          CQNonalt A (GroupIso.W17Ker.kSub ρ) ∧
          pOf f ^ (C * origDim f) < centralQuotCard A (GroupIso.W17Ker.kSub ρ)) ∧
        ∀ d, GroupIso.W11Deep.InD C f ρ d → d ∈ GroupIso.W17Ker.kSub ρ ⊔ ⨆ A ∈ As, A := by
  refine ⟨lcC1, fun C hC R f hf hini hirr hprim hnp hex _ ρ hρ => ?_⟩
  classical
  have hp := Fact.out (p := f.1.field.p.Prime)
  have hv := hf.ok.1.2.2
  have hb := bookOK_of_init hf hini
  have hjD : 2 * jDim f.1 ≤ origDim f := by
    have h0 := hb.dim_le 0 (by norm_num)
    have h1 := hb.dim_le 1 (by norm_num)
    have h2 := hb.dim_le 2 (by norm_num)
    have h := hb.ref_le
    unfold jDim; omega
  have hmult : ∀ k < 3, ∀ sg w, locK f.1 k = some (sg, w) → w.length < 2 := by
    intro k hk sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hex k hk
    exact hnp k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  have hexG : ∀ g ∈ GJ f.1, ∃ h, rhoJ ρ h = g := fun g hg =>
    (mem_jInst_iff hρ hv.reps_len hv.perms (dims3 hf) g).1 hg
  have hrange : GJ f.1 ≤ (rhoJ ρ).range := fun g hg => hexG g hg
  have hS : FlagOut.Spec f.1.field.p (jDim f.1) (flagA (jInst f.1)) (GJ f.1) := (jLC_valid hf).2
  have hcomp : LargeCompSpec (GJ f.1) (flagA (jInst f.1)) lcC0 C (lcAlg C (jLC f.1)) :=
    lcAlg_spec hC (jLC f.1) (jLC_valid hf)
  have hKO : (opc (GJ f.1)).comap (rhoJ ρ) = GroupIso.W17Ker.kSub ρ := by
    apply le_antisymm
    · intro z hz i hi
      exact opc_blocks hρ hv.reps_len hv.perms (dims3 hf) hi (hirr i hi ρ hρ) hz
    · intro z hz
      show rhoJ ρ z ∈ opc (GJ f.1)
      rw [rhoJ_eq_one hz]
      exact Subgroup.one_mem _
  have hblk := fun k : Fin 3 => arg_block hf k.2 (hirr k k.2) (hprim k k.2) hC hini (hex k k.2)
    (hmult k k.2) hρ
  choose s hs hcl hdim hbig hker using hblk
  have hpow : ∀ a b : ℕ, a ≤ b → f.1.field.p ^ a ≤ f.1.field.p ^ b :=
    fun a b h => Nat.pow_le_pow_right hp.pos h
  have hdk : ∀ k : Fin 3, f.1.d k ≤ jDim f.1 := fun k => by
    unfold jDim; fin_cases k <;> simp <;> omega
  have hsize := fun k : Fin 3 => lt_of_le_of_lt
    (hpow (C * jDim f.1) (C * origDim f) (Nat.mul_le_mul_left _ (by omega))) (hbig k)
  have hcov := fun k : Fin 3 => hcomp.item3.covers (s k) (hs k) (hcl k) (hsize k)
  choose fa hfa hsel hsfa using hcov
  have hfaG : ∀ k, factorQ (GJ f.1) (fa k) ≤ GJ f.1 := fun k =>
    LCSel.factorQ_le (hcomp.item2.lifts _ (hfa k)).1
  let A : Fin 3 → Subgroup f.1.H := fun k => (factorQ (GJ f.1) (fa k)).comap (rhoJ ρ)
  refine ⟨[A 0, A 1, A 2], ?_, ?_⟩
  · intro B hB
    have hB' : ∃ k : Fin 3, B = A k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨k, rfl⟩ := hB'
    have hqs := hcomp.item2.quasisimple _ (hfa k)
    obtain ⟨-, hn, -⟩ := hqs
    obtain ⟨hn', ⟨e⟩⟩ := comap_cqIso (rhoJ ρ) ((hfaG k).trans hrange)
      (A := factorQ (GJ f.1) (fa k)) (N := opc (GJ f.1))
    rw [← hKO]
    have big68 : f.1.field.p ^ (68 * FlagOut.dim f.1.field.p (jDim f.1) (flagA (jInst f.1)) (s k))
        < centralQuotCard (localS (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)).1 (s k))
          (blockKer (GJ f.1) (FlagOut.L f.1.field.p (jDim f.1) (flagA (jInst f.1)) (s k))
            (FlagOut.U f.1.field.p (jDim f.1) (flagA (jInst f.1)) (s k))) := by
      rw [hdim k]
      refine lt_of_le_of_lt (hpow _ _ ?_) (hbig k)
      have := hdk k
      have h68 : 68 ≤ C := le_trans le_lcC1 hC
      nlinarith
    refine ⟨comap_isQuasisimpleMod (rhoJ ρ) ((hfaG k).trans hrange)
      (hcomp.item2.quasisimple _ (hfa k)), ?_, ?_⟩
    · have hna : CQNonalt (factorQ (GJ f.1) (fa k)) (opc (GJ f.1)) :=
        (LCSel.factor_block_cqIso hS hcomp.item1 hcomp.item2 (hfa k) (hsfa k)).symm.nonalt
          (cqNonalt_of_classical_big hS (hs k) (hcomp.item1 _ (hs k)) (hcl k) big68)
      obtain ⟨_, hna'⟩ := hna
      exact ⟨hn', fun n => ⟨fun e' => (hna' n).false (e.symm.trans e')⟩⟩
    · have h1 := LC.centralQuotCard_factor hS hcomp.item1 hcomp.item2 (hfa k) (hsfa k)
      rw [@centralQuotCard_eq_card _ _ _ _ hn', Nat.card_congr e.toEquiv,
        ← centralQuotCard_eq_card, h1]
      exact hbig k
  · intro d hd
    have hsel_le : selectedD (GJ f.1) (flagA (jInst f.1)) C (lcAlg C (jLC f.1)).1
        (lcAlg C (jLC f.1)).2.1 ≤ ⨆ k, factorQ (GJ f.1) (fa k) := by
      refine sup_le ?_ (iSup₂_le fun g hg => iSup_le fun _ => ?_)
      · exact le_trans le_sup_right (le_iSup (fun k => factorQ (GJ f.1) (fa k)) 0)
      · by_cases hex' : ∃ k, s k ∈ g.1
        · obtain ⟨k, hk⟩ := hex'
          have hgk : g = fa k := by
            by_contra hne
            exact GroupIso.Deg2.R2bStruct.fac_disjoint C hcomp (hfa k) hg (Ne.symm hne)
              (hsfa k) hk
          rw [hgk]
          exact le_iSup (fun k => factorQ (GJ f.1) (fa k)) k
        · push Not at hex'
          intro x hx
          have hxG : x ∈ GJ f.1 := LCSel.factorQ_le (hcomp.item2.lifts _ hg).1 hx
          obtain ⟨h, rfl⟩ := hexG x hxG
          have hK : h ∈ GroupIso.W17Ker.kSub ρ := fun i hi => by
            have hle := not_not.1 (mt (hcomp.item2.supp g hg _ (hs ⟨i, hi⟩)).2 (hex' ⟨i, hi⟩))
            exact hker ⟨i, hi⟩ h (hle hx)
          rw [← hKO] at hK
          exact le_iSup (fun k => factorQ (GJ f.1) (fa k)) 0 (le_sup_right (a := matGroup _ _ _) hK)
    have hdS : rhoJ ρ d ∈ selectedD (GJ f.1) (flagA (jInst f.1)) C (lcAlg C (jLC f.1)).1
        (lcAlg C (jLC f.1)).2.1 := by
      rw [← hcomp.item3.eq]; exact hd
    have hT := hsel_le hdS
    have hmap : (⨆ k, A k).map (rhoJ ρ) = ⨆ k, factorQ (GJ f.1) (fa k) := by
      rw [Subgroup.map_iSup]
      exact iSup_congr fun k => Subgroup.map_comap_eq_self ((hfaG k).trans hrange)
    rw [← hmap] at hT
    obtain ⟨y, hy, hyd⟩ := hT
    have hker' : y⁻¹ * d ∈ GroupIso.W17Ker.kSub ρ := by
      rw [← hKO]
      show rhoJ ρ (y⁻¹ * d) ∈ opc (GJ f.1)
      rw [map_mul, map_inv, hyd, inv_mul_cancel]
      exact Subgroup.one_mem _
    have e : d = y * (y⁻¹ * d) := by group
    rw [e]
    have hle : (⨆ k, A k) ≤ ⨆ B ∈ [A 0, A 1, A 2], B :=
      iSup_le fun k => le_iSup₂_of_le (A k) (by fin_cases k <;> simp) le_rfl
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (hle hy)) (Subgroup.mem_sup_left hker')

end GroupIso.W18KerC
