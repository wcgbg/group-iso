import GroupIso.MatrixGroup.AltDom.ActAux
import GroupIso.MatrixGroup.AltDom.Item1

/-!
# `thm:alternating-dominant-actions`, item 2: conjugate blocks

`matrix:local-structural-input-its-construction`, `app:matrix-links` (the local components are permuted by `H`), `thm:alternating-dominant-actions`.

* `localS_map_conj`, `relIndex_conj`: an element of `H` carrying the block `s` to `s'` conjugates
  the local component and the block group of `s` onto those of `s'`.
* `isAltLocal_of_map`: blocks of one orbit are alternating together (for `c₀ ≥ 69`).
* `phi_mem_Sg`: the local component of `r` maps into the group `S` of the realisation instance.
* `cEl_self_eq`: the matrix of `x ∈ Stab_H(U_s)` in the transported basis is the block matrix of
  `u⁻¹ x u` for a transversal element `u` (`thm:alternating-dominant-actions`).
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open LCLinks (IsLift)
open Matrix

section Conj

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- Conjugation by `h ∈ H` carrying the block `s` onto `s'` maps the stabiliser and the block
kernel of `s` onto those of `s'`. -/
theorem stab_blockKer_map_conj (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)}
    (hh : h ∈ H) {s s' : ℕ} (hs : s < FlagOut.t o) (hs' : s' < FlagOut.t o)
    (hU : (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s') :
    (stabSub H (FlagOut.U p d o s)).map (MulAut.conj h).toMonoidHom =
        stabSub H (FlagOut.U p d o s') ∧
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).map (MulAut.conj h).toMonoidHom =
        blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s') := by
  have hLs := W3AltDom.L_eq_of_map hS hh hs hs' hU
  have hUinv : (FlagOut.U p d o s').map ((h⁻¹ : GLin (ZMod p) (Vec p d)) :
      Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s := by
    rw [← hU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
  have hcinv : ∀ y, (MulAut.conj h).toMonoidHom (h⁻¹ * y * h) = y := fun y => by
    simp [MulAut.conj_apply]; group
  have hLH := flag_L_map H o hS s hs
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact LCLinks.conj_mem_stab hh hU hy
  · intro k hk
    have := LCLinks.conj_mem_stab (H.inv_mem hh) hUinv hk
    rw [inv_inv] at this
    exact ⟨_, this, hcinv k⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hLs]
    exact LCLinks.conj_mem_blockKer hh hU (hLH h hh) hy
  · intro k hk
    rw [← hLs] at hk
    have := LCLinks.conj_mem_blockKer (H.inv_mem hh) hUinv (hLH _ (H.inv_mem hh)) hk
    rw [inv_inv] at this
    exact ⟨_, this, hcinv k⟩

/-- Conjugate blocks have block groups of the same order. -/
theorem relIndex_conj (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)}
    (hh : h ∈ H) {s s' : ℕ} (hs : s < FlagOut.t o) (hs' : s' < FlagOut.t o)
    (hU : (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s') :
    (blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s')).relIndex
        (stabSub H (FlagOut.U p d o s')) =
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex
        (stabSub H (FlagOut.U p d o s)) := by
  have : Finite (GLin (ZMod p) (Vec p d)) := LCSel.finite_glin
  obtain ⟨h1, h2⟩ := stab_blockKer_map_conj hS hh hs hs' hU
  rw [← h1, ← h2]
  exact LCLinks.relIndex_map_equiv _ (fun k hk => ⟨hk.1, hk.2.1⟩)

/-- Conjugate blocks have the same dimension. -/
theorem dim_eq_of_map (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)}
    (hh : h ∈ H) {s s' : ℕ} (hs : s < FlagOut.t o) (hs' : s' < FlagOut.t o)
    (hU : (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s') :
    FlagOut.dim p d o s' = FlagOut.dim p d o s := by
  have hLs := W3AltDom.L_eq_of_map hS hh hs hs' hU
  unfold FlagOut.dim
  rw [← hLs, ← hU]
  have hinj : Function.Injective (h : Vec p d →ₗ[ZMod p] Vec p d) := fun a b hab => by
    have := congrArg (((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)) hab
    rwa [glin_inv_apply_apply, glin_inv_apply_apply] at this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (FlagOut.U p d o s)).symm]

/-- Conjugation by `h ∈ H` carrying the block `s` onto `s'` maps the local component of `s`
onto that of `s'`. -/
theorem localS_map_conj (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 11 ≤ c₀)
    {loc : List LocalOut} (hloc : ∀ s < FlagOut.t o, LocalSpec H o c₀ s (loc.getD s none))
    {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H) {s s' : ℕ} (hs : s < FlagOut.t o)
    (hs' : s' < FlagOut.t o)
    (hU : (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s') :
    (localS H o loc s).map (MulAut.conj h).toMonoidHom = localS H o loc s' := by
  have hLs := W3AltDom.L_eq_of_map hS hh hs hs' hU
  have hUinv : (FlagOut.U p d o s').map ((h⁻¹ : GLin (ZMod p) (Vec p d)) :
      Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s := by
    rw [← hU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact LCLinks.conj_localS_le H o hS hc₀ loc hloc hh hs' hs hU hLs hy
  · intro k hk
    have := LCLinks.conj_localS_le H o hS hc₀ loc hloc (H.inv_mem hh) hs hs' hUinv hLs.symm hk
    rw [inv_inv] at this
    exact ⟨_, this, by simp [MulAut.conj_apply]; group⟩

end Conj

section Alt

variable {J : AltDomInst}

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

/-- **Blocks of one orbit are alternating together** (for `c₀ ≥ 69`): the local components are
conjugate, so their central quotients are isomorphic, and classical and alternating local
components exclude each other. -/
theorem isAltLocal_of_map {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀) (hJ : J.Valid c₀ C_star)
    {h : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)} (hh : h ∈ 𝓗) {s s' : ℕ} (hs : s < 𝔱) (hs' : s' < 𝔱)
    (hU : (FlagOut.U 𝔭 𝔡 𝔬 s).map (h : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = FlagOut.U 𝔭 𝔡 𝔬 s')
    (halt : IsAltLocal 𝓗 𝔬 J.comp.1 s) : IsAltLocal 𝓗 𝔬 J.comp.1 s' := by
  obtain ⟨hJb, hcomp⟩ := hJ
  have : Fact (𝔭).Prime := ⟨hJb.1.prime⟩
  have hloc := hcomp.item1
  -- `s` is unbounded, hence so is `s'`
  have hunb : ¬ IsBoundedBlock 𝓗 𝔬 c₀ s := by
    obtain ⟨sg, w, hsw, -⟩ := halt
    have := hloc s hs
    rw [hsw] at this
    exact this.1
  have hunb' : ¬ IsBoundedBlock 𝓗 𝔬 c₀ s' := by
    unfold IsBoundedBlock
    rw [relIndex_conj hJb.2 hh hs hs' hU, dim_eq_of_map hJb.2 hh hs hs' hU]
    exact hunb
  obtain ⟨sg', w', hsw'⟩ : ∃ sg' w', J.comp.1.getD s' none = some (sg', w') := by
    have := hloc s' hs'
    revert this
    cases J.comp.1.getD s' none with
    | none => intro h'; exact absurd h' hunb'
    | some x => intro _; exact ⟨x.1, x.2, rfl⟩
  by_contra hna
  have hcl := W3AltDom.classical_of_not_alt hsw' (hloc s' hs') hna
  have hnon := LCSel.cqNonalt_of_classical hJb.2 hc₀ hs' (hloc s' hs') hcl
  obtain ⟨-, hN, hq⟩ := LCSel.isQuasisimpleMod_localS (hloc s hs) hunb
  have hiso := LCSel.cqIso_map_conj h (localS 𝓗 𝔬 J.comp.1 s)
    (blockKer 𝓗 (FlagOut.L 𝔭 𝔡 𝔬 s) (FlagOut.U 𝔭 𝔡 𝔬 s))
  rw [localS_map_conj hJb.2 (by omega) hloc hh hs hs' hU,
    (stab_blockKer_map_conj hJb.2 hh hs hs' hU).2] at hiso
  obtain ⟨sg, w, hsw, x, -, hN', ρ, -, m, ι, -⟩ := halt
  exact LCSel.not_cqNonalt_of_alt hq ι (hiso.symm.nonalt hnon)

/-- **The local component of `r` maps into the group `S` of the realisation instance.** -/
theorem phi_mem_Sg {ba : LargeCompInst × ℕ → LC.BlockOut} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
    (htr : TrSpec tr) {c₀ C_star : ℕ} (hJ : J.Valid c₀ C_star) {r : ℕ} (hr : r < 𝔱)
    (hunb : ¬ IsBoundedBlock 𝓗 𝔬 c₀ r)
    (φ : stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r) →* GLin (ZMod 𝔭) (Vec 𝔭 (dr J r)))
    (hker : φ.ker = (blockKer 𝓗 (FlagOut.L 𝔭 𝔡 𝔬 r) (FlagOut.U 𝔭 𝔡 𝔬 r)).subgroupOf
        (stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r)))
    (hφ : ∀ (q : stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r)) y,
        ((q : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡)
        (LC.liftL (bvJ tr J r r) y) - LC.liftL (bvJ tr J r r)
          (((φ q : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) : Vec 𝔭 (dr J r) →ₗ[ZMod 𝔭] Vec 𝔭 (dr J r))
            y) ∈ FlagOut.L 𝔭 𝔡 𝔬 r)
    (q : stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r)) (hq : (q : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) ∈
      localS 𝓗 𝔬 J.comp.1 r) :
    φ q ∈ (realInst ba tr J r).Sg := by
  obtain ⟨hJb, hcomp⟩ := hJ
  have : Fact (𝔭).Prime := ⟨hJb.1.prime⟩
  have hrr : sameOrb tr J r r = true := (sameOrb_iff J htr hJb hr hr).2 (SameOrbit.refl J r)
  obtain ⟨_, hb, -⟩ := bvJ_spec htr hJb hr hr hrr
  obtain ⟨sg, w, hsw⟩ : ∃ sg w, J.comp.1.getD r none = some (sg, w) := by
    have := hcomp.item1 r hr
    revert this
    cases J.comp.1.getD r none with
    | none => intro h'; exact absurd h' hunb
    | some x => intro _; exact ⟨x.1, x.2, rfl⟩
  have hloc := hcomp.item1 r hr
  have hlocS := LCSel.localS_some (H := 𝓗) (o := 𝔬) hsw
  rw [hsw] at hloc
  obtain ⟨-, hsgL, -⟩ := hloc
  have hgen : locGens J r = sg := by unfold locGens; rw [hsw]; rfl
  show φ q ∈ matGroup 𝔭 (dr J r) ((locGens J r).map _)
  rw [hgen]
  let T : Subgroup (GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) :=
    ((matGroup 𝔭 (dr J r) (sg.map (blkMat2 𝔭 𝔡 (basOfR tr J r r) (basOfR tr J r r)
      (lSpanL 𝔬 r)))).comap φ).map (stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r)).subtype
  have hSStab : matGroup 𝔭 𝔡 sg ≤ stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r) := by
    have := (localS_blockKer 𝓗 𝔬 hJb.2 c₀ J.comp.1 r hr (hcomp.item1 r hr)).2.1
    rw [hlocS] at this
    exact le_trans le_sup_left this
  have h1 : matGroup 𝔭 𝔡 sg ≤ T := by
    refine (Subgroup.closure_le _).2 ?_
    rintro y ⟨M, hM, hyM⟩
    have hy : y ∈ stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r) :=
      hSStab (Subgroup.subset_closure ⟨M, hM, hyM⟩)
    refine ⟨⟨y, hy⟩, Subgroup.mem_comap.2 (Subgroup.subset_closure
      ⟨_, List.mem_map_of_mem hM, ?_⟩), rfl⟩
    refine isCMap_unique htr hJb hr hr hrr (fun z => hφ ⟨y, hy⟩ z) fun z => ?_
    have := blkMat2_rel (length_basOfR tr J r r) (length_basOfR tr J r r) hb
      (vecSpan_lSpanL 𝔭 𝔡 𝔬 r) (M := M) (fun k => by
        rw [← hyM]; exact LC.stab_mapsU hy _ (hb.mem k)) z
    rwa [← hyM] at this
  have h2 : blockKer 𝓗 (FlagOut.L 𝔭 𝔡 𝔬 r) (FlagOut.U 𝔭 𝔡 𝔬 r) ≤ T := by
    intro k hk
    refine ⟨⟨k, ⟨hk.1, hk.2.1⟩⟩, Subgroup.mem_comap.2 ?_, rfl⟩
    have : φ ⟨k, ⟨hk.1, hk.2.1⟩⟩ = 1 := by
      rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]; exact hk
    rw [this]; exact Subgroup.one_mem _
  have hqT : (q : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) ∈ T := by
    rw [hlocS] at hq
    exact sup_le h1 h2 hq
  obtain ⟨q', hq', hqq'⟩ := hqT
  have : q' = q := Subtype.ext hqq'
  rw [← this]; exact hq'

/-- **The matrix of an element of the stabiliser of `s`** in the transported basis is the block
matrix of its conjugate `u⁻¹ x u` by a transversal element `u` carrying `U_r` to `U_s`. -/
theorem cEl_self_eq {ba : LargeCompInst × ℕ → LC.BlockOut} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
    (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) {r s : ℕ} (hr : r < 𝔱) (hs : s < 𝔱)
    (hrs : sameOrb tr J r s = true)
    (φ : stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r) →* GLin (ZMod 𝔭) (Vec 𝔭 (dr J r)))
    (hφ : ∀ (q : stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r)) y,
        ((q : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡)
        (LC.liftL (bvJ tr J r r) y) - LC.liftL (bvJ tr J r r)
          (((φ q : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) : Vec 𝔭 (dr J r) →ₗ[ZMod 𝔭] Vec 𝔭 (dr J r))
            y) ∈ FlagOut.L 𝔭 𝔡 𝔬 r) :
    ∃ u ∈ 𝓗, (FlagOut.U 𝔭 𝔡 𝔬 r).map (u : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = FlagOut.U 𝔭 𝔡 𝔬 s ∧
      ∀ x ∈ stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 s), ∃ hm : u⁻¹ * x * u ∈ stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r),
        cEl ba tr J r s s x = φ ⟨_, hm⟩ := by
  obtain ⟨_, -, hL1, u, hu, huU, hb1⟩ := bvJ_spec htr hJ hr hs hrs
  refine ⟨u, hu, huU, fun x hx => ?_⟩
  have hmem : u⁻¹ * x * u ∈ stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r) := by
    refine ⟨J.base.base.H.mul_mem (J.base.base.H.mul_mem (J.base.base.H.inv_mem hu) hx.1) hu, ?_⟩
    rw [map_mul_eq, map_mul_eq, huU, hx.2, ← huU, ← map_mul_eq, inv_mul_cancel, map_one_eq]
  refine ⟨hmem, ?_⟩
  obtain ⟨-, hc⟩ := cEl_spec hba htr hJ hr hs hs hrs hrs hx.1 hx.2
  refine cEl_eq htr hJ hr hs hrs hc fun y => ?_
  have h1 := hφ ⟨_, hmem⟩ y
  have h2 : (u : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) (((u⁻¹ * x * u : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) :
      Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) (LC.liftL (bvJ tr J r r) y) - LC.liftL (bvJ tr J r r)
        (((φ ⟨_, hmem⟩ : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) :
          Vec 𝔭 (dr J r) →ₗ[ZMod 𝔭] Vec 𝔭 (dr J r)) y)) ∈ FlagOut.L 𝔭 𝔡 𝔬 s := by
    rw [← hL1, ← flag_L_map 𝓗 𝔬 hJ.2 r hr u hu]
    exact Submodule.mem_map_of_mem h1
  have e1 : bvJ tr J r s = fun k => (u : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) (bvJ tr J r r k) :=
    funext hb1
  rw [map_sub, glin_mul_apply, glin_mul_apply, glin_apply_inv_apply] at h2
  rw [e1, liftL_comp, liftL_comp]
  exact h2

end Alt

end GroupIso.W4AltDom
