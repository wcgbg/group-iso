import GroupIso.MatrixGroup.AltDom.ActDeleted
import GroupIso.MatrixGroup.LC.SelMain

/-!
# `thm:alternating-dominant-actions`, item 2: the realisation instance is valid

`thm:alternating-dominant-actions` ("Apply Lemma `app:matrix-alternating-realization` to the full stabiliser image
of each representative alternating block"), with the hypotheses of the lemma (`app:matrix-alternating-realization`) supplied by item 1 of `thm:large-component`: the local component
`S_r ⊴ P_r` is quasisimple with `[P_r : S_r] ≤ p^{5 d_r}`, and for an alternating block it acts as
`U_a ⊗ F_p^m` (`isDeletedSum_of_constituent`). An unbounded block has `a ≥ 8` once `c₀ ≥ 18`:
otherwise `|P_r| ≤ |Alt_a| p^{5 d_r} ≤ 7! p^{5 d_r} ≤ p^{c₀ d_r}`.

* `realGens_cases`: the listed generators of the realisation instance are matrices between
  transported bases.
* `realInst_valid`: the instance `realInst r` of an alternating block `r` satisfies `AltRealValid`.
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open LCLinks (IsLift)
open Matrix

section Valid

variable {ba : LargeCompInst × ℕ → LC.BlockOut} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  {J : AltDomInst}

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

/-- **The listed generators of the realisation instance** are matrices of elements of `H`
between transported bases of blocks of the orbit of `r`. -/
theorem realGens_cases (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) {r : ℕ}
    (hr : r < 𝔱) {M : FMat} (hM : M ∈ realGens ba tr J r) :
    ∃ s s' : ℕ, s < 𝔱 ∧ s' < 𝔱 ∧ sameOrb tr J r s = true ∧ sameOrb tr J r s' = true ∧
      ∃ x : GLin (ZMod 𝔭) (Vec 𝔭 𝔡), x ∈ 𝓗 ∧
        (FlagOut.U 𝔭 𝔡 𝔬 s).map (x : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = FlagOut.U 𝔭 𝔡 𝔬 s' ∧
        ∃ N, IsLift 𝔭 𝔡 N x ∧
          M = blkMat2 𝔭 𝔡 (basOfR tr J r s) (basOfR tr J r s') (lSpanL 𝔬 s') N := by
  have : Fact (𝔭).Prime := ⟨hJ.1.prime⟩
  obtain ⟨_, hc, hMc⟩ := List.mem_flatten.1 hM
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
  have hst := List.mem_range.1 hs
  unfold chunk at hMc
  split_ifs at hMc with hrs
  · rcases List.mem_append.1 hMc with hl | hl
    · obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hl
      have hBs := hba J.base hJ s hst
      obtain ⟨-, x, hx, hxN⟩ := hBs.lifts N hN
      have hxS : x ∈ stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 s) :=
        hBs.gen ▸ (le_sup_left : matGroup 𝔭 𝔡 _ ≤ _) (Subgroup.subset_closure ⟨N, hN, hxN⟩)
      exact ⟨s, s, hst, hst, hrs, hrs, x, hx, hxS.2, N, hxN.symm, rfl⟩
    · obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hl
      obtain ⟨x, hx⟩ := exists_isLift_of_isUnit (p := 𝔭) (n := 𝔡)
        ((Matrix.isUnit_iff_isUnit_det _).2 (hJ.1.gens N hN).2)
      have hxH : x ∈ 𝓗 := Subgroup.subset_closure ⟨N, hN, hx.symm⟩
      have hrep := blkPerm_rep hJ.2 (M := N) ⟨x, hxH⟩ hx
      have himg : imgB J N s = blkFun hJ.2 ⟨x, hxH⟩ ⟨s, hst⟩ := by
        have := hrep.2 ⟨s, hst⟩
        rw [blkPerm, List.getD_eq_getElem _ _ (by simpa using hst), List.getElem_map,
          List.getElem_range, blkPermHom_apply] at this
        exact this
      have hU := blkFun_spec hJ.2 ⟨x, hxH⟩ ⟨s, hst⟩
      rw [← himg] at hU
      have hit : imgB J N s < 𝔱 := by rw [himg]; exact (blkFun hJ.2 _ _).2
      have hrs2 : sameOrb tr J r (imgB J N s) = true := by
        rw [sameOrb_iff J htr hJ hr hit]
        exact SameOrbit.trans J ((sameOrb_iff J htr hJ hr hst).1 hrs) ⟨x, hxH, hU⟩
      exact ⟨s, _, hst, hit, hrs, hrs2, x, hxH, hU, N, hx, rfl⟩
  · simp at hMc

/-- The listed generators of the realisation instance are invertible well-formed matrices. -/
theorem realGens_matOK (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) {r : ℕ}
    (hr : r < 𝔱) {M : FMat} (hM : M ∈ realGens ba tr J r) : MatOK 𝔭 (dr J r) M := by
  obtain ⟨s, s', hs, hs', hrs, hrs', x, hx, hxU, N, hN, rfl⟩ := realGens_cases hba htr hJ hr hM
  have : Fact (𝔭).Prime := ⟨hJ.1.prime⟩
  refine ⟨blkMat2_wf (length_basOfR tr J r s) (length_basOfR tr J r s') _ _, ?_⟩
  exact isUnit_det_of_isLift
    (matLin_blkMat2 hba htr hJ hr hs hs' hrs hrs' hx hxU hN)

/-- **The realisation instance of an alternating block is valid** (`app:matrix-alternating-realization`), for
`c₀ ≥ 18`. -/
theorem realInst_valid (hba : BASpec ba) (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 18 ≤ c₀)
    (hJ : J.Valid c₀ C_star) {r : ℕ} (hr : r < 𝔱) (halt : IsAltLocal 𝓗 𝔬 J.comp.1 r) :
    AltRealValid (realInst ba tr J r) := by
  obtain ⟨hJb, hcomp⟩ := hJ
  have : Fact (𝔭).Prime := ⟨hJb.1.prime⟩
  have hrr : sameOrb tr J r r = true := (sameOrb_iff J htr hJb hr hr).2 (SameOrbit.refl J r)
  obtain ⟨_, hb, -⟩ := bvJ_spec htr hJb hr hr hrr
  obtain ⟨φ, hker, hφ⟩ := exists_stR htr hJb hr
  have hrange := range_eq_BG hba htr hJb hr φ hφ
  have hloc := hcomp.item1 r hr
  obtain ⟨sg, w, hsw, x, hx, hN, ρ, hρ, a, ι, π, hπon, hπker, hπeq⟩ := halt
  have hLK := localS_blockKer 𝓗 𝔬 hJb.2 c₀ J.comp.1 r hr hloc
  have hlocS := LCSel.localS_some (H := 𝓗) (o := 𝔬) hsw
  rw [hsw] at hloc
  obtain ⟨hunb, hsgL, hSle, hSn, hidx, -, hw, -⟩ := hloc
  rw [← hlocS] at hSn hidx
  have hKS := hLK.1
  have hSStab := hLK.2.1
  have hgen : locGens J r = sg := by unfold locGens; rw [hsw]; rfl
  -- the block dimension
  have hdr : dr J r = FlagOut.dim 𝔭 𝔡 𝔬 r := basOK_card (basL_basOK hJb.2 hr)
  have hdim1 : 1 ≤ FlagOut.dim 𝔭 𝔡 𝔬 r := by
    have := Submodule.finrank_lt_finrank_of_lt (flag_U_le 𝓗 𝔬 hJb.2 r hr).1
    unfold FlagOut.dim; omega
  -- the action of the local component in block coordinates
  let φS : localS 𝓗 𝔬 J.comp.1 r →* GLin (ZMod 𝔭) (Vec 𝔭 (dr J r)) :=
    φ.comp (Subgroup.inclusion hSStab)
  have hφS : ∀ (q : localS 𝓗 𝔬 J.comp.1 r) y,
      ((q : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡)
        (LC.liftL (bvJ tr J r r) y) - LC.liftL (bvJ tr J r r)
          (((φS q : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) :
            Vec 𝔭 (dr J r) →ₗ[ZMod 𝔭] Vec 𝔭 (dr J r)) y) ∈ FlagOut.L 𝔭 𝔡 𝔬 r :=
    fun q y => hφ (Subgroup.inclusion hSStab q) y
  have hkerS : φS.ker = (blockKer 𝓗 (FlagOut.L 𝔭 𝔡 𝔬 r) (FlagOut.U 𝔭 𝔡 𝔬 r)).subgroupOf
      (localS 𝓗 𝔬 J.comp.1 r) := by
    ext q
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    show φ (Subgroup.inclusion hSStab q) = 1 ↔ _
    rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
    rfl
  -- the matrices of the listed generators of the local component
  have hlift : ∀ M ∈ sg, ∃ (y : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) (hy : y ∈ localS 𝓗 𝔬 J.comp.1 r),
      (y : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = matLin 𝔭 𝔡 M ∧
      ((φS ⟨y, hy⟩ : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) :
        Vec 𝔭 (dr J r) →ₗ[ZMod 𝔭] Vec 𝔭 (dr J r)) =
      matLin 𝔭 (dr J r) (blkMat2 𝔭 𝔡 (basOfR tr J r r) (basOfR tr J r r) (lSpanL 𝔬 r) M) := by
    intro M hM
    obtain ⟨-, y, hyH, hyM⟩ := hsgL M hM
    have hy : y ∈ localS 𝓗 𝔬 J.comp.1 r := by
      rw [hlocS]
      exact (le_sup_left : matGroup 𝔭 𝔡 sg ≤ matGroup 𝔭 𝔡 sg ⊔ _) (Subgroup.subset_closure
        (⟨M, hM, hyM⟩ : y ∈ {g : GLin (ZMod 𝔭) (Vec 𝔭 𝔡) | ∃ M ∈ sg, (g : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = matLin 𝔭 𝔡 M}))
    refine ⟨y, hy, hyM, isCMap_unique htr hJb hr hr hrr (fun z => hφS ⟨y, hy⟩ z) fun z => ?_⟩
    have := blkMat2_rel (length_basOfR tr J r r) (length_basOfR tr J r r) hb
      (vecSpan_lSpanL 𝔭 𝔡 𝔬 r) (M := M) (fun k => by
        rw [← hyM]; exact LC.stab_mapsU (hSStab hy) _ (hb.mem k)) z
    rwa [← hyM] at this
  -- the group of the listed generators of the local component is the image `φS.range`
  have hSg : matGroup 𝔭 (dr J r) ((locGens J r).map (blkMat2 𝔭 𝔡 (basOfR tr J r r)
      (basOfR tr J r r) (lSpanL 𝔬 r))) = φS.range := by
    rw [hgen]
    apply le_antisymm
    · refine (Subgroup.closure_le _).2 ?_
      rintro g ⟨M', hM', hgM⟩
      obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hM'
      obtain ⟨y, hy, -, hyφ⟩ := hlift M hM
      have : g = φS ⟨y, hy⟩ := Units.ext (hgM.trans hyφ.symm)
      rw [this]
      exact ⟨_, rfl⟩
    · rintro _ ⟨q, rfl⟩
      let T : Subgroup (GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) :=
        ((matGroup 𝔭 (dr J r) (sg.map (blkMat2 𝔭 𝔡 (basOfR tr J r r) (basOfR tr J r r)
          (lSpanL 𝔬 r)))).comap φS).map (localS 𝓗 𝔬 J.comp.1 r).subtype
      have h1 : matGroup 𝔭 𝔡 sg ≤ T := by
        refine (Subgroup.closure_le _).2 ?_
        rintro y ⟨M, hM, hyM⟩
        obtain ⟨y', hy', hy'M, hy'φ⟩ := hlift M hM
        have hyy : y = y' := Units.ext (hyM.trans hy'M.symm)
        subst hyy
        exact ⟨⟨y, hy'⟩, Subgroup.mem_comap.2
          (Subgroup.subset_closure ⟨_, List.mem_map_of_mem hM, hy'φ⟩), rfl⟩
      have h2 : blockKer 𝓗 (FlagOut.L 𝔭 𝔡 𝔬 r) (FlagOut.U 𝔭 𝔡 𝔬 r) ≤ T := by
        intro k hk
        refine ⟨⟨k, hKS hk⟩, Subgroup.mem_comap.2 ?_, rfl⟩
        have : φS ⟨k, hKS hk⟩ = 1 := by
          rw [← MonoidHom.mem_ker, hkerS, Subgroup.mem_subgroupOf]; exact hk
        rw [this]; exact Subgroup.one_mem _
      have hq : (q : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) ∈ T := by
        have : (q : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) ∈ matGroup 𝔭 𝔡 sg ⊔
            blockKer 𝓗 (FlagOut.L 𝔭 𝔡 𝔬 r) (FlagOut.U 𝔭 𝔡 𝔬 r) := hlocS ▸ q.2
        exact sup_le h1 h2 this
      obtain ⟨q', hq', hqq'⟩ := hq
      have : q' = q := Subtype.ext hqq'
      rw [← this]; exact hq'
  -- the image of the local component inside the block group
  set N := (localS 𝓗 𝔬 J.comp.1 r).subgroupOf (stabSub 𝓗 (FlagOut.U 𝔭 𝔡 𝔬 r)) with hNdef
  have hsub : φS.range.subgroupOf φ.range = N.map φ.rangeRestrict := by
    ext ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨Subgroup.inclusion hSStab q, ?_, Subtype.ext hq⟩
      rw [SetLike.mem_coe, hNdef, Subgroup.mem_subgroupOf]
      exact q.2
    · rintro ⟨q', hq', hq'g⟩
      refine ⟨⟨q', hq'⟩, ?_⟩
      have := congrArg Subtype.val hq'g
      exact this
  have hkerN : φ.rangeRestrict.ker ≤ N := by
    intro q hq
    rw [MonoidHom.ker_rangeRestrict, hker, Subgroup.mem_subgroupOf] at hq
    exact hKS hq
  have hH : matGroup 𝔭 (dr J r) (realGens ba tr J r) = φ.range := hrange.symm
  unfold AltRealValid HomogInst.Sg MatGrpInst.H realInst
  dsimp only
  rw [hSg, hH]
  refine ⟨⟨hJb.1.prime, fun M hM => realGens_matOK hba htr hJb hr hM, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- the budget
    have hle : dr J r ≤ 𝔡 := basOK_le (basL_basOK hJb.2 hr)
    exact le_trans (Nat.pow_le_pow_right (Fact.out : (𝔭).Prime).pos hle) hJb.1.budget
  · -- the listed generators of `S` are lifts in `P`
    rw [hgen]
    intro M' hM'
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hM'
    obtain ⟨y, hy, -, hyφ⟩ := hlift M hM
    exact ⟨⟨blkMat2_wf (length_basOfR tr J r r) (length_basOfR tr J r r) _ _,
      isUnit_det_of_isLift hyφ.symm⟩, φS ⟨y, hy⟩, ⟨_, rfl⟩, hyφ⟩
  · -- `S ⊴ P`
    rw [hsub]
    exact hSn.map _ φ.rangeRestrict_surjective
  · -- `S` is quasisimple
    obtain ⟨-, hN', hqs⟩ := LCSel.isQuasisimpleMod_localS (hcomp.item1 r hr) hunb
    exact LC.isQuasisimple_of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hkerS.symm).trans
      (QuotientGroup.quotientKerEquivRange φS)) hqs
  · -- a deleted sum with `a ≥ 8`
    refine ⟨a, ?_, ?_⟩
    · by_contra ha
      apply hunb
      have hcard : (blockKer 𝓗 (FlagOut.L 𝔭 𝔡 𝔬 r) (FlagOut.U 𝔭 𝔡 𝔬 r)).relIndex
          (localS 𝓗 𝔬 J.comp.1 r) ≤ 5040 := by
        rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_congr ι.toEquiv]
        calc Nat.card (alternatingGroup (Fin a)) ≤ Nat.card (Equiv.Perm (Fin a)) :=
              Subgroup.card_le_card_group _
          _ = a.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
          _ ≤ (7 : ℕ).factorial := Nat.factorial_le (by omega)
          _ = 5040 := by decide
      have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hKS hSStab
      have hp2 : 2 ≤ 𝔭 := (Fact.out : (𝔭).Prime).two_le
      set ds := FlagOut.dim 𝔭 𝔡 𝔬 r
      have h13 : 5040 ≤ 𝔭 ^ (13 * ds) := by
        calc 5040 ≤ 2 ^ 13 := by norm_num
          _ ≤ 2 ^ (13 * ds) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 𝔭 ^ (13 * ds) := Nat.pow_le_pow_left hp2 _
      show _ ≤ 𝔭 ^ (c₀ * ds)
      rw [← hmul]
      calc _ ≤ 5040 * 𝔭 ^ (5 * ds) := Nat.mul_le_mul hcard hidx
        _ ≤ 𝔭 ^ (13 * ds) * 𝔭 ^ (5 * ds) := Nat.mul_le_mul_right _ h13
        _ = 𝔭 ^ (18 * ds) := by rw [← pow_add]; ring_nf
        _ ≤ 𝔭 ^ (c₀ * ds) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hc₀)
    · have := hN
      exact isDeletedSum_of_constituent hb
        (fun q hq l hl => by
          rw [← flag_L_map 𝓗 𝔬 hJb.2 r hr q (hSStab hq).1]
          exact Submodule.mem_map_of_mem hl)
        φS hφS hkerS hw.mem hw.span (by rw [hw.card, hdr]) x hx ρ hρ ι π hπon hπker hπeq
  · -- the index
    show (φS.range.subgroupOf φ.range).index ≤ _
    rw [hsub, Subgroup.index_map_eq _ φ.rangeRestrict_surjective hkerN,
      show (basL 𝔭 𝔡 𝔬 r).length = FlagOut.dim 𝔭 𝔡 𝔬 r from hdr]
    exact hidx

end Valid

end GroupIso.W4AltDom
