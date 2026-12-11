import GroupIso.MatrixGroup.AltDom.ActConj

/-!
# `thm:alternating-dominant-actions`, item 2: the data of one alternating block

`thm:alternating-dominant-actions`. For an alternating block `s` with representative `r`, the data
read off the realisation of `r` (`blockOutR`) satisfy `AltBlockOK` (`blockOutR_ok`): the lifts of
`s` come from the block action; `π_s`, `μ_s` are `π_r`, `μ_r` composed with the matrices in the
transported basis of `s` (the representative-stabiliser action of `t_s⁻¹ x t_s`); `μ_s` is trivial
on the local component of `s`, which the transversal conjugates into that of `r`; the multiplicity
image has order at most `[P_r : S_r] ≤ p^{5 d_s}`; and `ε_s = t_s ∘ ε_r` presents the block.
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open GroupIso.MatrixGroup.W3AltDom
open LCLinks (IsLift)
open Matrix

/-- The specification of the realisation parameter (`app:matrix-alternating-realization`). -/
def RZSpec (rz : AltRealInst → AltRealOut) : Prop :=
  ∀ J : AltRealInst, AltRealValid J → AltRealSpec J.base.H J.Sg J.S J.base.gens (rz J)

section Block

variable {ba : LargeCompInst × ℕ → LC.BlockOut} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  {rz : AltRealInst → AltRealOut} {J : AltDomInst}

set_option hygiene false in
local notation "𝔭" => J.base.base.p
set_option hygiene false in
local notation "𝔡" => J.base.base.d
set_option hygiene false in
local notation "𝓗" => J.base.base.H
set_option hygiene false in
local notation "𝔬" => J.base.flag
set_option hygiene false in
local notation "𝔱" => FlagOut.t J.base.flag

/-- The matrices in the transported basis of `s`, as a homomorphism of `Stab_H(U_s)` into the
block group of `r`. -/
noncomputable def psiS (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) {r s : ℕ}
    (hr : r < 𝔱) (hs : s < 𝔱) (hrs : sameOrb tr J r s = true) :
    stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 s) →* BG ba tr J r where
  toFun q := ⟨cEl ba tr J r s s q, (cEl_spec hba htr hJ hr hs hs hrs hrs q.2.1 q.2.2).1⟩
  map_one' := by
    apply Subtype.ext
    obtain ⟨-, hc⟩ := cEl_spec hba htr hJ hr hs hs hrs hrs
      (stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 s)).one_mem.1 (stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 s)).one_mem.2
    refine cEl_eq htr hJ hr hs hrs hc fun y => ?_
    simp
  map_mul' q q' := by
    apply Subtype.ext
    exact (cEl_mul hba htr hJ hr hs hs hs hrs hrs hrs q.2.1 q'.2.1 q.2.2 q'.2.2).symm

theorem psiS_apply (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) {r s : ℕ}
    (hr : r < 𝔱) (hs : s < 𝔱) (hrs : sameOrb tr J r s = true) (q : stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 s)) :
    ((psiS hba htr hJ hr hs hrs q : BG ba tr J r) : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) =
      cEl ba tr J r s s q := rfl

/-- **The data of an alternating block** (`thm:alternating-dominant-actions`), for `c₀ ≥ 69`. -/
theorem blockOutR_ok (hba : BASpec ba) (htr : TrSpec tr) (hrz : RZSpec rz) {c₀ C_star : ℕ}
    (hc₀ : 69 ≤ c₀) (hJ : J.Valid c₀ C_star) {s : ℕ} (hs : s < 𝔱)
    (halt : IsAltLocal 𝓗 𝔬 J.comp.1 s) :
    AltBlockOK 𝓗 𝔬 J.comp s (blockOutR ba tr rz J (repOf tr J s) s) := by
  have hJb := hJ.1
  have : Fact (𝔭).Prime := ⟨hJb.1.prime⟩
  obtain ⟨hr, hrs, hro⟩ := repOf_spec J htr hJb hs
  set r := repOf tr J s with hrdef
  obtain ⟨hsr, hsrH, hsrU⟩ := hro.symm
  have haltr : IsAltLocal 𝓗 𝔬 J.comp.1 r := isAltLocal_of_map hc₀ hJ hsrH hs hr hsrU halt
  have hV := realInst_valid hba htr (by omega) hJ hr haltr
  obtain ⟨⟨lt, -, -, -, hSP, π, μ, hπ, hμ, hSμπ, hDP⟩, hdim⟩ := hrz _ hV
  obtain ⟨φ, hker, hφ⟩ := exists_stR htr hJb hr
  have hBs := hba J.base hJb s hs
  obtain ⟨_, hbs, hLrs, -⟩ := bvJ_spec htr hJb hr hs hrs
  -- block dimensions
  obtain ⟨g0, hg0, hg0U⟩ := hro
  have hdr : dr J r = FlagOut.dim 𝔭 𝔡 𝔬 s := by
    rw [dim_eq_of_map hJb.2 hg0 hr hs hg0U]
    exact basOK_card (basL_basOK hJb.2 hr)
  -- values on the listed lifts
  have hvals : ∀ {α β : Type} [Monoid β] (χ : BG ba tr J r →* β) (L : List α) (f : α → β),
      HomOnMats (realGens ba tr J r) (L.map f) χ →
      HomOnMats (ba (J.base, s)).2.1 (((L.drop (chunkOff ba tr J r s)).take
        (ba (J.base, s)).2.1.length).map f) (χ.comp (psiS hba htr hJb hr hs hrs)) := by
    intro α β _ χ L f hχ j hj g hg
    obtain ⟨hlt, hget⟩ := realGens_getD_lift ba tr J hs hrs hj (r := r)
    have hlin : ((((psiS hba htr hJb hr hs hrs) g : BG ba tr J r) : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) :
        Vec 𝔭 (dr J r) →ₗ[ZMod 𝔭] Vec 𝔭 (dr J r)) =
        matLin 𝔭 (dr J r) (realGens ba tr J r)[chunkOff ba tr J r s + j] := by
      rw [← List.getD_eq_getElem _ [] hlt, hget, psiS_apply,
        matLin_blkMat2 hba htr hJb hr hs hs hrs hrs g.2.1 g.2.2 hg.symm]
    rw [MonoidHom.comp_apply, hχ _ hlt ((psiS hba htr hJb hr hs hrs) g) hlin, getD_take_drop _ _ _ _ _ _ hj]
  -- the image of `μ`
  have hμS : ∀ x : BG ba tr J r, (x : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) ∈
      (realInst ba tr J r).Sg → μ x = 1 := by
    intro x hx
    have := (hSμπ ⟨(x : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))), hx⟩).1
    have hxe : Subgroup.inclusion hSP ⟨(x : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))), hx⟩ = x := rfl
    rwa [hxe] at this
  have hfin : Finite (realInst ba tr J r).base.H := by
    have : Fact (realInst ba tr J r).base.p.Prime := ⟨hJb.1.prime⟩
    have : Finite (GLin (ZMod (realInst ba tr J r).base.p) (Vec (realInst ba tr J r).base.p
      (realInst ba tr J r).base.d)) := LCSel.finite_glin
    exact Subtype.finite
  refine ⟨hBs.lifts, hBs.gen, ⟨π.comp (psiS hba htr hJb hr hs hrs), μ.comp (psiS hba htr hJb hr hs hrs), hvals π _ _ hπ, hvals μ _ _ hμ, ?_, ?_, ?_⟩, ?_⟩
  · -- `μ_s` is trivial on the local component of `s`
    intro q hq
    obtain ⟨u, hu, huU, hcu⟩ := cEl_self_eq hba htr hJb hr hs hrs φ hφ
    obtain ⟨hm, hqe⟩ := hcu q q.2
    have hUinv : (FlagOut.U 𝔭 𝔡 𝔬 s).map ((u⁻¹ : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) :
        Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = FlagOut.U 𝔭 𝔡 𝔬 r := by
      rw [← huU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
    have hloc' : u⁻¹ * q * u ∈ localS 𝓗 𝔬 J.comp.1 r := by
      have := LCLinks.conj_localS_le 𝓗 𝔬 hJb.2 (c₀ := c₀) (by omega) J.comp.1 hJ.2.item1
        (J.base.base.H.inv_mem hu) hr hs hUinv hLrs.symm hq
      rwa [inv_inv] at this
    have hunbr : ¬ IsBoundedBlock 𝓗 𝔬 c₀ r := by
      obtain ⟨sg, w, hsw, -⟩ := haltr
      have := hJ.2.item1 r hr
      rw [hsw] at this
      exact this.1
    have hmem := phi_mem_Sg (ba := ba) htr hJ hr hunbr φ hker hφ ⟨_, hm⟩ hloc'
    show μ ((psiS hba htr hJb hr hs hrs) q) = 1
    apply hμS
    rw [psiS_apply, hqe]
    exact hmem
  · -- the order of the multiplicity image
    have hfinμ : Finite (MonoidHom.mrange μ) :=
      Finite.of_surjective _ (MonoidHom.mrangeRestrict_surjective μ)
    have hsub : MonoidHom.mrange (μ.comp (psiS hba htr hJb hr hs hrs)) ≤ MonoidHom.mrange μ := by
      rintro _ ⟨q, rfl⟩; exact ⟨(psiS hba htr hJb hr hs hrs) q, rfl⟩
    calc Nat.card (MonoidHom.mrange (μ.comp (psiS hba htr hJb hr hs hrs))) ≤ Nat.card (MonoidHom.mrange μ) :=
          Nat.card_le_card_of_injective _ (Submonoid.inclusion_injective hsub)
      _ ≤ ((realInst ba tr J r).Sg.subgroupOf (realInst ba tr J r).base.H).index :=
          card_mrange_le μ _ fun x hx => hμS x (Subgroup.mem_subgroupOf.1 hx)
      _ ≤ 𝔭 ^ (5 * dr J r) := hV.2.2.2.2.2
      _ = 𝔭 ^ (5 * FlagOut.dim 𝔭 𝔡 𝔬 s) := by rw [hdr]
  · -- the presentation of the block
    refine deletedPresentation_transport hbs hDP (psiS hba htr hJb hr hs hrs) (fun q y => ?_) (fun Y => ?_)
    · exact (cEl_spec hba htr hJb hr hs hs hrs hrs q.2.1 q.2.2).2 y
    · exact tensLin_ambMat (length_basOfR tr J r s) _ Y
  · -- the dimension bound
    have := hdim
    rw [show (realInst ba tr J r).base.d = dr J r from rfl, hdr] at this
    exact this

end Block

end GroupIso.W4AltDom
