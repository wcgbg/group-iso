import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.Call
import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.Block
import GroupIso.ThreeTensor.TTI2.Deep.G5.Faithful
import GroupIso.ThreeTensor.TTI2.Deep.G7P.Charge

/-!
# A large natural occurrence of a restriction is a large natural constituent

`tensor:g7-centralizer-progress` (proof of `tensor:g7-centralizer-progress`: "Every new large natural
module obtained from the old argument spaces after restriction to `H'` has prime-field dimension at
most `max_t d_t`") in the form used for the bad-tuple family of Step G7 in the proof of
`tensor:g7-image-budget`: if a call `g` reaching Step G6 (`W19Nu.Occ7`) is a
restriction (`W19Nu.Restr`) of a call `c`, then the argument `V_k(g)` (the natural module of a
large classical component of `g`) has dimension at most that of the natural module `X_s` of a
block `s` of the flag of `thm:group-1` for the image of the group of `c` on `V_k(c)`, whose local
component is classical with `|S_s/Z(S_s)| > p^{C d₀}`. Hence the bound `W14G7P.NatSmall` at `c`
bounds `dim V_k(g)`.

* `natSmall_restr`: if `W14G7P.NatSmall C q c k` holds, then `64 dim V_k(g) ≤ 63 dim V_k(q)`.

Proof. For the image `H_k` of the group of `c` on `V_k(c)` with the output of
`thm:large-component`, the large quasisimple sections `A_j/K` of the preimage of the selected
product of `g` lie in the preimage of the selected product `D_k` of `H_k` modulo `K`
(`W20Cent.le_comap_sup`, `W20Cent.relSB_selectedD`), so the subgroup `ι⁻¹(D_k)` acts on `V_k(g)`
as the selected product of `g` does; `V_k(g)` is a simple constituent of `V_k(c)` for it, hence it
lies in one copy of the natural module `X_s` of a block in the support of a selected factor
(`W20Cent.block_of_ssq`), so `dim V_k(g) ≤ dim X_s` and `S_s` is classical. Finally the central
quotient of a factor `A_j/K` acting nontrivially on `V_k(g)` is a simple section of `Ŝ_s` above the
block kernel, so `|S_s/Z(S_s)| ≥ |A_j/Z| > p^{C d₀}` (`W20Cent.RelSB.of_factor`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20Cent

open Matrix Module
open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (flagA matK)
open GroupIso.W6Deep (jK)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W12Cubic (Dh)
open GroupIso.W17Nu (Inv)
open GroupIso.W19Nu (Restr Occ7 SubPres)
open GroupIso.W18Nu (SSQ)

/-! ### The abstract argument -/

section Abs

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **The abstract form of `natSmall_restr`.** Let `H ≤ GL(d, p)` with the flag of `thm:group-1`
and the output of `thm:large-component`, `φ : Γ → H`, and `A/K` a quasisimple section of `Γ`
(`K ⊴ Γ`) with nonalternating central quotient lying in `φ⁻¹(D) K`. Let `X` be a simple module
for `Λ = φ⁻¹(D)` on which `K` acts trivially and some element of `A` nontrivially, presented as a
subquotient of `F_p^d` (for the actions through `φ`). Then some block `s` in the support of a
selected factor, with local data `(sg, w)`, is classical with `|S_s/Z(S_s)| ≥ |A/Z|` and
`dim X ≤ dim X_s`. -/
theorem natural_bound (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ} {out : LargeCompOut}
    (hcomp : LargeCompSpec H o c₀ C_star out) {Γ : Type} [Group Γ]
    (φ : Γ →* GLin (ZMod p) (Vec p d)) {K A : Subgroup Γ} [K.Normal]
    (hq : IsQuasisimpleMod A K) (hna : CQNonalt A K)
    (hA : A ≤ (selectedD H o C_star out.1 out.2.1).comap φ ⊔ K)
    {X : Type} [AddCommGroup X] [Module (ZMod p) X] [Nontrivial X] [FiniteDimensional (ZMod p) X]
    (ρX : Γ →* Module.End (ZMod p) X) (hKX : ∀ z ∈ K, ρX z = 1)
    {Uk : Submodule (ZMod p) (Vec p d)} {πk : Vec p d →ₗ[ZMod p] X}
    (hP : SubPres (fun x : Γ => ((φ x : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d))
      (fun x => ρX x) Uk πk)
    (hsimp : ∀ N : Submodule (ZMod p) X,
      Inv (fun x : (selectedD H o C_star out.1 out.2.1).comap φ => ρX x.1) N → N = ⊥ ∨ N = ⊤)
    (ha₀ : ∃ a ∈ A, ρX a ≠ 1) :
    ∃ s < FlagOut.t o, ∃ sg w, out.1.getD s none = some (sg, w) ∧
      IsClassicalLocal H o out.1 s ∧
      centralQuotCard A K ≤ centralQuotCard (localS H o out.1 s)
        (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) ∧
      finrank (ZMod p) X ≤ coordN w := by
  classical
  set sD := selectedD H o C_star out.1 out.2.1 with hsD
  set Λ := sD.comap φ with hΛ
  obtain ⟨a₀, ha₀A, ha₀⟩ := ha₀
  have hPΛ := hP.comp (fun x : Λ => x.1)
  have hssq := hPΛ.ssq hsimp
  have hntτ : ∃ x : Λ, ∃ u ∈ Uk, ((φ x.1 : GLin (ZMod p) (Vec p d)) :
      Vec p d →ₗ[ZMod p] Vec p d) u - u ∉ Uk ⊓ LinearMap.ker πk := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hA ha₀A)
    have hyz : ρX y ≠ 1 := by
      rw [map_mul, hKX z hz, mul_one] at ha₀; exact ha₀
    obtain ⟨v, hv⟩ : ∃ v, ρX y v ≠ v := by
      by_contra hall
      push Not at hall
      exact hyz (LinearMap.ext hall)
    obtain ⟨u, hu, rfl⟩ := hP.surj v
    refine ⟨⟨y, hy⟩, u, hu, fun hmem => hv ?_⟩
    have h0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hmem).2
    rw [map_sub, hP.equiv y u hu, sub_eq_zero] at h0
    exact h0
  obtain ⟨s, hs, sg, w, hsw, ⟨f, hf, hfsel, hsf⟩, hsDS, hdim, htriv⟩ :=
    block_of_ssq hS hcomp (fun x : Λ => φ x.1) (fun x => x.2) hssq hntτ
  have hcl := hfsel.1 s hsf
  have hdimX : finrank (ZMod p) X ≤ coordN w := by
    rw [← hP.finrank_eq]; exact hdim
  have := finite_glin (p := p) (d := d)
  obtain ⟨-, hunb⟩ := (hcomp.item2.support f hf).2.2 s hsf
  have hloc := hcomp.item1 s hs
  obtain ⟨hKS, hnS, hqsS⟩ := isQuasisimpleMod_localS hloc hunb
  have hQM : localS H o out.1 s ≤ Subgroup.normalizer
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) : Set (GLin (ZMod p) (Vec p d))) := by
    rw [Subgroup.le_normalizer_iff]
    exact (localS_blockKer H o hS c₀ out.1 s hs hloc).2.2
  have hSBs := RelSB.of_factor le_rfl hQM
    (sectionBound_of_card_le (le_of_eq (centralQuotCard_eq_card (localS H o out.1 s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))).symm))
  obtain ⟨hKA, hnA, hqA⟩ := hq
  let ψ : A →* CQ A K := (QuotientGroup.mk' (Subgroup.center (A ⧸ K.subgroupOf A))).comp
    (QuotientGroup.mk' (K.subgroupOf A))
  -- elements of `A ∩ Λ` acting trivially on the block are central modulo `K`
  have hψK : ∀ a : A, a.1 ∈ Λ →
      φ a.1 ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) → ψ a = 1 := by
    intro a haΛ haK
    have h1 := htriv ⟨a.1, haΛ⟩ haK
    have hρ1 : ρX a.1 = 1 := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨u, hu, rfl⟩ := hP.surj v
      have h2 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (h1 u hu)).2
      rw [map_sub, hP.equiv a.1 u hu, sub_eq_zero] at h2
      exact h2
    let N1 : Subgroup Γ := ρX.toHomUnits.ker
    have hN1 : ((N1.subgroupOf A).map (QuotientGroup.mk' (K.subgroupOf A))).Normal :=
      (Subgroup.Normal.subgroupOf (MonoidHom.normal_ker _) A).map _
        (QuotientGroup.mk'_surjective _)
    have hne : (N1.subgroupOf A).map (QuotientGroup.mk' (K.subgroupOf A)) ≠ ⊤ := by
      intro htop
      have hmem : QuotientGroup.mk' (K.subgroupOf A) ⟨a₀, ha₀A⟩ ∈
          (N1.subgroupOf A).map (QuotientGroup.mk' (K.subgroupOf A)) := htop ▸ Subgroup.mem_top _
      obtain ⟨n, hn, hna'⟩ := hmem
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf] at hna'
      have hn1 : ρX n.1 = 1 := congrArg Units.val (Subgroup.mem_subgroupOf.1 hn)
      have hk1 := hKX _ hna'
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul] at hk1
      apply ha₀
      have e : ρX a₀ = ρX n.1 * (ρX (n.1)⁻¹ * ρX a₀) := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      rw [e, hn1, hk1, one_mul]
    have hc := hqA.le_center_of_normal hN1 hne
    have : QuotientGroup.mk' (K.subgroupOf A) a ∈ Subgroup.center (A ⧸ K.subgroupOf A) :=
      hc ⟨a, Subgroup.mem_subgroupOf.2 (Units.ext hρ1), rfl⟩
    show QuotientGroup.mk' _ _ = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact this
  -- the central quotient of `A/K` is a simple section of `Ŝ_s` above the block kernel
  have hAL : A ⊓ Λ ≤ A := inf_le_left
  let α : ↥(A ⊓ Λ) →* GLin (ZMod p) (Vec p d) := φ.comp (A ⊓ Λ).subtype
  let ψ' : ↥(A ⊓ Λ) →* CQ A K := ψ.comp (Subgroup.inclusion hAL)
  have hker : α.ker ≤ ψ'.ker := by
    intro x hx
    have h1 : φ x.1 = 1 := hx
    exact hψK _ x.2.2 (show φ x.1 ∈ _ from h1 ▸ Subgroup.one_mem _)
  obtain ⟨θ, hθ⟩ := exists_lift_range α ψ' hker
  have hψ's : Function.Surjective ψ' := by
    intro y
    obtain ⟨b, rfl⟩ := ((QuotientGroup.mk'_surjective _).comp
      (QuotientGroup.mk'_surjective (K.subgroupOf A))) y
    obtain ⟨y', hy', z, hz, hb⟩ := Subgroup.mem_sup_of_normal_right.1 (hA b.2)
    have hy'A : y' ∈ A := by
      have : y' = b.1 * z⁻¹ := by rw [← hb]; group
      rw [this]; exact A.mul_mem b.2 (A.inv_mem (hKA hz))
    refine ⟨⟨y', hy'A, hy'⟩, ?_⟩
    show ψ ⟨y', hy'A⟩ = ψ b
    have heq : QuotientGroup.mk' (K.subgroupOf A) ⟨y', hy'A⟩ =
        QuotientGroup.mk' (K.subgroupOf A) b := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      have : ((⟨y', hy'A⟩ : A)⁻¹ * b : A) = (z : Γ) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [← hb]; group
      rw [this]; exact hz
    simp only [ψ, MonoidHom.comp_apply, heq]
  have hJ : α.range ≤ localS H o out.1 s ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
    rintro _ ⟨x, rfl⟩
    exact Subgroup.mem_sup_left (hsDS x.2.2)
  have hθK : ∀ x : α.range, (x : GLin (ZMod p) (Vec p d)) ∈
      blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) → θ x = 1 := by
    intro x hx
    obtain ⟨a, ha⟩ := α.rangeRestrict_surjective x
    rw [← ha, hθ]
    rw [← ha] at hx
    exact hψK _ a.2.2 hx
  have hcard := hSBs α.range hJ (CQ A K) θ (lift_range_surjective hψ's hθ) hqA.2
    (fun n _ => ⟨fun e => (hna.2 n).false e⟩) (cq_nonabelian hqA) hθK
  rw [← centralQuotCard_eq_card] at hcard
  exact ⟨s, hs, sg, w, hsw, hcl, hcard, hdimX⟩

end Abs

/-- **A large natural occurrence of a restriction bounds the natural constituents of the old
call** (`tensor:g7-centralizer-progress`, proof of `tensor:g7-centralizer-progress`; used for the
bad-tuple family, `tensor:g7-image-budget`). For `C` large, if `g` reaches Step G6 (`Occ7`) and is a
restriction of a call `c` satisfying the invariant, initialized, with the stored original
dimension of `c` and argument dimensions at most those of `c`, then for every argument `k` and
every call `q`, `W14G7P.NatSmall C q c k` (every large natural constituent of `V_k(c)` has
dimension at most `63/64 dim V_k(q)`) implies `64 dim V_k(g) ≤ 63 dim V_k(q)`. -/
theorem natSmall_restr : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (c g q : CallSt) (k : ℕ),
    TInv R c → Initialized c → Occ7 R C g → Restr c g → (∀ i < 3, g.1.d i ≤ c.1.d i) →
    origDim g = origDim c → k < 3 → GroupIso.W14G7P.NatSmall C q c k →
    64 * g.1.d k ≤ 63 * q.1.d k := by
  obtain ⟨Cd, hD⟩ := GroupIso.W18KerC.d_structure
  refine ⟨max Cd (max lcC1 (lcC0 + 5)), fun C hC R c g q k hc hic hg hr hdle horig hk hNS => ?_⟩
  have hCd : Cd ≤ C := le_trans (le_max_left _ _) hC
  have hC1 : lcC1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC0 : lcC0 + 5 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  classical
  obtain ⟨hp, ι, HR⟩ := hr
  -- make the prime of `g` that of `c`
  rcases g with ⟨⟨⟨pg, polyg⟩, mg, gensg, dimsg, repsg, shapeg, Pg, Ng, cg, xg, yg, budgetg⟩, bg⟩
  change pg = c.1.field.p at hp
  subst hp
  let p := c.1.field.p
  have : Fact p.Prime := ⟨hc.ok.1.1⟩
  let g : CallSt :=
    ⟨⟨⟨c.1.field.p, polyg⟩, mg, gensg, dimsg, repsg, shapeg, Pg, Ng, cg, xg, yg, budgetg⟩, bg⟩
  obtain ⟨ρc, hρc⟩ := GroupIso.W19Nu.exists_rep hc p rfl
  obtain ⟨ρg, hρg⟩ := GroupIso.W19Nu.exists_rep hg.tinv p rfl
  obtain ⟨Uk, πk, hUk⟩ := HR p rfl ρc hρc ρg hρg k hk
  -- the local instance of `thm:large-component` for the image of the group of `c` on `V_k(c)`
  have hJ := GroupIso.W6Deep.jK_valid hc hk
  have hS : FlagOut.Spec p (c.1.d k) (flagA (matK c.1 k)) (matK c.1 k).H := hJ.2
  have hcomp : LargeCompSpec (matK c.1 k).H (flagA (matK c.1 k)) lcC0 C (lcAlg C (jK c.1 k)) :=
    lcAlg_spec hC1 (jK c.1 k) hJ
  set sD := selectedD (matK c.1 k).H (flagA (matK c.1 k)) C (lcAlg C (jK c.1 k)).1
    (lcAlg C (jK c.1 k)).2.1 with hsD
  have hpc := Fact.out (p := p.Prime)
  have : Fact (matK c.1 k).p.Prime := ⟨hpc⟩
  have hvc := hc.ok.1.2.2
  -- dimensions
  have hb := bookOK_of_init hc hic
  have hjD : 2 * jDim c.1 ≤ origDim c := by
    have h0 := hb.dim_le 0 (by norm_num)
    have h1 := hb.dim_le 1 (by norm_num)
    have h2 := hb.dim_le 2 (by norm_num)
    have h := hb.ref_le
    unfold jDim; omega
  have hdk : c.1.d k ≤ jDim c.1 := by
    unfold jDim; interval_cases k <;> omega
  have hpos : 0 < g.1.d k := GroupIso.W4Deep.dims_pos' hg.tinv hg.nz k hk
  have hk1 : 1 ≤ c.1.d k := le_trans hpos (hdle k hk)
  obtain ⟨t1, t2, t3⟩ := thresholds hpc.two_le hk1 (by omega : 2 * c.1.d k ≤ origDim c)
    (by omega) (by omega : lcC0 + 1 ≤ C)
  have hSB := relSB_selectedD hS hcomp t1 t2 t3
  -- the action of the group of `g` on `V_k(c)`
  set φ : g.1.H →* GLin (ZMod p) (Vec p (c.1.d k)) :=
    (GroupIso.W5Deep.rhoU ρc k).comp ι with hφdef
  have hφapp : ∀ x, ((φ x : GLin (ZMod p) (Vec p (c.1.d k))) :
      Vec p (c.1.d k) →ₗ[ZMod p] Vec p (c.1.d k)) = toLin' (ρc k (ι x)) := fun x =>
    GroupIso.W5Deep.rhoU_apply ρc k (ι x)
  have hφ : ∀ x, (show GLin (ZMod (matK c.1 k).p) (Vec (matK c.1 k).p (matK c.1 k).d) from φ x) ∈
      (matK c.1 k).H := fun x =>
    (GroupIso.W5Deep.mem_matK_iff hρc hvc.reps_len hvc.perms (lt_of_lt_of_le hk (dims3 hc)) _).2
      ⟨ι x, rfl⟩
  have hM : (matK c.1 k).H ≤ Subgroup.normalizer (sD : Set _) := by
    rw [Subgroup.le_normalizer_iff]
    intro h hh x hx
    rw [hsD, ← hcomp.item3.eq] at hx ⊢
    exact hcomp.item3.normal h hh x hx
  -- the structure of `D̂_g`
  obtain ⟨As, hAs, hDA⟩ := hD C hCd R g hg.tinv hg.init hg.irr hg.prim hg.np hg.exit ρg hρg
  set K := GroupIso.W17Ker.kSub ρg with hK
  have hKn : K.Normal := GroupIso.W17Ker.kSub_normal
  have hbigT : ∀ A ∈ As, p ^ (C * origDim c) < centralQuotCard A K := by
    intro A hA'
    have := (hAs A hA').2.2
    rwa [horig] at this
  have hA : ∀ A ∈ As, A ≤ sD.comap φ ⊔ K := fun A hA' =>
    le_comap_sup φ hφ hM hSB (hAs A hA').1 (hAs A hA').2.1 (hbigT A hA')
  set Λ := sD.comap φ with hΛ
  have hsplit : ∀ x ∈ Dh C g ρg, ∃ y ∈ Λ, ∃ z ∈ K, x = y * z := by
    intro x hx
    have hx' : x ∈ Λ ⊔ K := (sup_le le_sup_right (iSup₂_le fun A hA' => hA A hA')) (hDA x hx)
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx'
    exact ⟨y, hy, z, hz, rfl⟩
  -- a factor acting nontrivially on `V_k(g)`
  obtain ⟨h₀, hh₀, v₀, hv₀⟩ := (GroupIso.W19Nu.arg_D7 hg hC1 hρg hk).2
  have hexA : ∃ A ∈ As, ∃ a ∈ A, ρg k a ≠ 1 := by
    by_contra hno
    push Not at hno
    let Ker1 : Subgroup g.1.H := (ρg k).toHomUnits.ker
    have hle : K ⊔ ⨆ A ∈ As, A ≤ Ker1 := by
      refine sup_le (fun z hz => ?_) (iSup₂_le fun A hA' a ha => ?_)
      · show (ρg k).toHomUnits z = 1
        exact Units.ext (hz k hk)
      · show (ρg k).toHomUnits a = 1
        exact Units.ext (hno A hA' a ha)
    have h1 : ρg k h₀ = 1 := congrArg Units.val (hle (hDA h₀ hh₀))
    exact hv₀ (by rw [h1, one_mulVec])
  obtain ⟨A, hAA, a₀, ha₀A, ha₀⟩ := hexA
  -- the action of the group of `g` on `V_k(g)`
  let ρX : g.1.H →* Module.End (ZMod p) (Fin (g.1.d k) → ZMod p) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin (g.1.d k)) (Fin (g.1.d k)) (ZMod p) ≃ₐ[ZMod p]
      _).toMonoidHom.comp (ρg k)
  have hρX : ∀ x, ρX x = toLin' (ρg k x) := fun x => rfl
  have hnt : Nontrivial (Fin (g.1.d k) → ZMod p) := by
    have : Nonempty (Fin (g.1.d k)) := ⟨⟨0, hpos⟩⟩
    infer_instance
  have hsimp : ∀ N : Submodule (ZMod p) (Fin (g.1.d k) → ZMod p),
      Inv (fun x : Λ => ρX x.1) N → N = ⊥ ∨ N = ⊤ := by
    intro N hN
    refine (GroupIso.W19Nu.arg_D7 hg hC1 hρg hk).1 N fun d hd v hv => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := hsplit d hd
    rw [map_mul, hz k hk, mul_one]
    have := hN ⟨y, hy⟩ v hv
    simpa [hρX, toLin'_apply] using this
  have hP : SubPres (fun x : g.1.H => ((φ x : GLin (ZMod p) (Vec p (c.1.d k))) :
      Vec p (c.1.d k) →ₗ[ZMod p] Vec p (c.1.d k))) (fun x => ρX x) Uk πk :=
    ⟨fun x u hu => by rw [hφapp]; exact hUk.inv x u hu, hUk.surj,
      fun x u hu => by rw [hφapp]; exact hUk.equiv x u hu⟩
  have ha₀' : ∃ a ∈ A, ρX a ≠ 1 := ⟨a₀, ha₀A, fun h => ha₀ (by
    apply Matrix.toLin'.injective
    rw [← hρX, h, Matrix.toLin'_one]; rfl)⟩
  obtain ⟨s, hs, sg, w, hsw, hcl, hcq, hdimX⟩ := natural_bound (p := p) (d := c.1.d k) hS hcomp φ (hAs A hAA).1
    (hAs A hAA).2.1 (hA A hAA) ρX (fun z hz => by rw [hρX, hz k hk, Matrix.toLin'_one]; rfl)
    hP hsimp ha₀'
  rw [Module.finrank_fin_fun] at hdimX
  have hbig : pOf c ^ (C * origDim c) < centralQuotCard
      (localS (matK c.1 k).H (flagA (matK c.1 k)) (lcAlg C (jK c.1 k)).1 s)
      (blockKer (matK c.1 k).H (FlagOut.L (matK c.1 k).p (matK c.1 k).d (flagA (matK c.1 k)) s)
        (FlagOut.U (matK c.1 k).p (matK c.1 k).d (flagA (matK c.1 k)) s)) :=
    lt_of_lt_of_le (hbigT A hAA) hcq
  have hns := hNS s hs sg w hsw hcl hbig
  exact le_trans (Nat.mul_le_mul_left 64 hdimX) hns

end GroupIso.W20Cent
