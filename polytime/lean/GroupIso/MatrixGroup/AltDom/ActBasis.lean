import GroupIso.MatrixGroup.AltDom.ActTrans
import GroupIso.MatrixGroup.AltDom.Perms

/-!
# `thm:alternating-dominant-actions`, item 2: transported block coordinates

`thm:alternating-dominant-actions` ("if `g W_i = W_j`, use the constructed representative-stabiliser action of
`t_j⁻¹ g t_i` as the map between the `i`th and `j`th auxiliary copies"; "transporting the original
block coordinates by the same `t_i`"). For a representative block `r` and the blocks `s` of its
orbit, the basis `basOfR r s` of `U_s` modulo `L_s` is the image of the basis of `U_r` under an
element of `H`. An element `x ∈ H` mapping `U_s` onto `U_{s'}` then has a matrix between these
bases, which is the block matrix on `U_r/L_r` of `t_{s'}⁻¹ x t_s` (`cEl`):

* `blkMat2_rel`: the two-basis block matrix `blkMat2` lists the induced map;
* `basOK_map`: a basis modulo `L` moved by an invertible map;
* `bvJ_basOK`, `bvJ_eq`: the transported bases;
* `cEl`, `cEl_spec`, `cEl_mul`, `matLin_blkMat2`: the matrices between transported bases lie in
  the block group of `r` (the image of `Stab_H(U_r)` in the transported basis of `r`), compose,
  and are listed by `blkMat2`;
* `realGens_group`: the listed generators of the realisation instance generate that block group.
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open LCLinks (IsLift)
open Matrix

local notation "V[" n "] " v => decVec (decFp _) n v

/-! ### Two-basis block matrices -/

section Blk2

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- The decoded vectors of a list, indexed by `Fin n`. -/
noncomputable def bv (p d n : ℕ) (bas : List FVec) : Fin n → Vec p d :=
  fun k => decVec (decFp p) d (bas.getD k [])

theorem decMat_blkMat2 {n : ℕ} {bas1 bas2 : List FVec} (h1 : bas1.length = n)
    (h2 : bas2.length = n) (Lsp : List FVec) (M : FMat) (l k : Fin n) :
    decMat (decFp p) n n (blkMat2 p d bas1 bas2 Lsp M) l k =
      (velt (Alg.coefs p d Lsp bas2 (mulVecF p d M (bas1.getD k []))) l : ZMod p) := by
  simp only [decMat, blkMat2]
  rw [FqLA.getD_map_range _ _ _ (h2 ▸ l.2), FqLA.getD_map_range _ _ _ (h1 ▸ k.2)]
  rfl

/-- **The two-basis block matrix**: `M (lift₁ y) - lift₂ (blkMat2 M y) ∈ L` when `M` maps the
first basis into `U`. -/
theorem blkMat2_rel {L U : Submodule (ZMod p) (Vec p d)} {n : ℕ} {bas1 bas2 Lsp : List FVec}
    (h1 : bas1.length = n) (h2 : bas2.length = n) (hb : LC.BasOK L U (bv p d n bas2))
    (hL : vecSpan p d Lsp = L) {M : FMat} (hMU : ∀ k, matLin p d M (bv p d n bas1 k) ∈ U)
    (y : Vec p n) :
    matLin p d M (LC.liftL (bv p d n bas1) y) -
      LC.liftL (bv p d n bas2) (matLin p n (blkMat2 p d bas1 bas2 Lsp M) y) ∈ L := by
  have hspan2 : vecSpan p d bas2 = Submodule.span (ZMod p) (Set.range (bv p d n bas2)) := by
    rw [vecSpan, spanVecs_eq_span_range]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k, by rw [← h2]; exact k.2⟩, ?_⟩
      show decVec (decFp p) d (bas2.getD k []) = _
      rw [List.getD_eq_getElem _ _ k.2]
      rfl
    · rintro ⟨k, rfl⟩
      have hk : (k : ℕ) < bas2.length := by rw [h2]; exact k.2
      refine ⟨⟨k, hk⟩, ?_⟩
      show _ = decVec (decFp p) d (bas2.getD k [])
      rw [List.getD_eq_getElem _ _ hk]
      rfl
  have hcol : ∀ k : Fin n, matLin p d M (bv p d n bas1 k) -
      ∑ l : Fin n, decMat (decFp p) n n (blkMat2 p d bas1 bas2 Lsp M) l k •
        bv p d n bas2 l ∈ L := by
    intro k
    have hx : (V[d] (mulVecF p d M (bas1.getD k []))) ∈ vecSpan p d Lsp ⊔ vecSpan p d bas2 := by
      rw [mulVecF_dec, hL, hspan2, hb.span]
      have := hMU k
      rwa [matLin, Matrix.toLin'_apply] at this
    have := Alg.coefs_spec Lsp bas2 _ hx
    rw [hL, mulVecF_dec] at this
    simp_rw [decMat_blkMat2 h1 h2]
    have hsum : ∑ t : Fin bas2.length, (velt (Alg.coefs p d Lsp bas2
        (mulVecF p d M (bas1.getD k []))) t : ZMod p) • (V[d] bas2[t]) =
        ∑ l : Fin n, (velt (Alg.coefs p d Lsp bas2 (mulVecF p d M (bas1.getD k []))) l : ZMod p) •
          bv p d n bas2 l := by
      subst h2
      refine Finset.sum_congr rfl fun t _ => ?_
      show _ = _ • decVec (decFp p) d (bas2.getD t [])
      rw [List.getD_eq_getElem _ _ t.2]
      rfl
    rw [← hsum]
    have hk : matLin p d M (bv p d n bas1 k) =
        decMat (decFp p) d d M *ᵥ (V[d] (bas1.getD k [])) := by
      rw [matLin, Matrix.toLin'_apply]; rfl
    rw [hk]
    exact this
  have e1 : matLin p d M (LC.liftL (bv p d n bas1) y) =
      ∑ k, y k • matLin p d M (bv p d n bas1 k) := by
    rw [LC.liftL_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
  have e2 : LC.liftL (bv p d n bas2) (matLin p n (blkMat2 p d bas1 bas2 Lsp M) y) =
      ∑ k, y k • ∑ l, decMat (decFp p) n n (blkMat2 p d bas1 bas2 Lsp M) l k •
        bv p d n bas2 l := by
    rw [LC.liftL_apply, matLin, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (hcol k)

/-- **`blkMat2` is well formed.** -/
theorem blkMat2_wf {n : ℕ} {bas1 bas2 : List FVec} (h1 : bas1.length = n) (h2 : bas2.length = n)
    (Lsp : List FVec) (M : FMat) : WellFormedMat p 1 n n (blkMat2 p d bas1 bas2 Lsp M) := by
  refine ⟨by simp [blkMat2, h2], fun r hr => ?_⟩
  simp only [blkMat2, List.mem_map, List.mem_range] at hr
  obtain ⟨l, -, rfl⟩ := hr
  refine ⟨by simp [h1], fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨k, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  exact Alg.velt_coefs_lt _ _ _ _

/-- **A basis modulo `L`, moved by an invertible map**, is a basis of the image of `U` modulo
the image of `L`. -/
theorem basOK_map {L U L' U' : Submodule (ZMod p) (Vec p d)} {n : ℕ} {bas : Fin n → Vec p d}
    (hb : LC.BasOK L U bas) (T : GLin (ZMod p) (Vec p d))
    (hU : U.map (T : Vec p d →ₗ[ZMod p] Vec p d) = U')
    (hL : L.map (T : Vec p d →ₗ[ZMod p] Vec p d) = L') :
    LC.BasOK L' U' (fun k => (T : Vec p d →ₗ[ZMod p] Vec p d) (bas k)) := by
  have hlift : ∀ y, LC.liftL (fun k => (T : Vec p d →ₗ[ZMod p] Vec p d) (bas k)) y =
      (T : Vec p d →ₗ[ZMod p] Vec p d) (LC.liftL bas y) := by
    intro y
    rw [LC.liftL_apply, LC.liftL_apply, map_sum]
    simp
  refine ⟨?_, ?_, fun y hy => hb.indep y ?_⟩
  · rw [← hU, ← hL]; exact Submodule.map_mono hb.le
  · rw [← hU, ← hL, ← hb.span, Submodule.map_sup, Submodule.map_span, ← Set.range_comp]
    rfl
  · rw [hlift, ← hL] at hy
    obtain ⟨l, hl, hlT⟩ := hy
    have : l = LC.liftL bas y := by
      have := congrArg (((T⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)) hlT
      rwa [glin_inv_apply_apply, glin_inv_apply_apply] at this
    rw [← this]; exact hl

end Blk2

/-! ### Transported bases -/

section Transported

variable (tr : PermGrp × ℕ × ℕ → TransOut × SLP) (J : AltDomInst)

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

/-- The block dimension of `r`, as the length of its basis. -/
abbrev dr (r : ℕ) : ℕ := (basL 𝔭 𝔡 𝔬 r).length

/-- The transported basis of block `s` for the representative `r`. -/
noncomputable def bvJ (r s : ℕ) : Fin (dr J r) → Vec 𝔭 𝔡 := bv 𝔭 𝔡 (dr J r) (basOfR tr J r s)

theorem length_basOfR (r s : ℕ) : (basOfR tr J r s).length = dr J r := List.length_map _

variable {tr} {J}

/-- **The transported basis** is the image of the basis of `r` under the transversal element. -/
theorem bvJ_eq [Fact (𝔭).Prime] {r s : ℕ} {T : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)}
    (hT : IsLift 𝔭 𝔡 (trMat tr J r s) T) (k : Fin (dr J r)) :
    bvJ tr J r s k = (T : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) (basV 𝔭 𝔡 (basL 𝔭 𝔡 𝔬 r) k) := by
  simp only [bvJ, bv, basOfR]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, mulVecF_dec, ← hT]
  simp only [matLin, Matrix.toLin'_apply, basV]
  rfl

/-- **The transported basis is a basis** of `U_s` modulo `L_s`, and it is the image of the
transported basis of `r` under an element of `H` mapping `U_r` onto `U_s`. -/
theorem bvJ_spec (htr : TrSpec tr) (hJ : J.base.Valid) {r s : ℕ} (hr : r < 𝔱) (hs : s < 𝔱)
    (hrs : sameOrb tr J r s = true) :
    ∃ (_ : Fact (𝔭).Prime), LC.BasOK (FlagOut.L 𝔭 𝔡 𝔬 s) (FlagOut.U 𝔭 𝔡 𝔬 s) (bvJ tr J r s) ∧
      FlagOut.L 𝔭 𝔡 𝔬 r = FlagOut.L 𝔭 𝔡 𝔬 s ∧
      ∃ u ∈ 𝓗, (FlagOut.U 𝔭 𝔡 𝔬 r).map (u : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) =
          FlagOut.U 𝔭 𝔡 𝔬 s ∧
        ∀ k, bvJ tr J r s k = (u : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) (bvJ tr J r r k) := by
  obtain ⟨hF, -⟩ := trAns_spec J htr hJ hr hs
  have hrr : sameOrb tr J r r = true := (sameOrb_iff J htr hJ hr hr).2 (SameOrbit.refl J r)
  obtain ⟨T, hTH, hTl, hTU⟩ := trMat_spec J htr hJ hr hs hrs
  obtain ⟨T0, hT0H, hT0l, hT0U⟩ := trMat_spec J htr hJ hr hr hrr
  have hLrs := W3AltDom.L_eq_of_map hJ.2 hTH hr hs hTU
  have hb := basL_basOK hJ.2 hr
  refine ⟨hF, ?_, hLrs, T * T0⁻¹, J.base.base.H.mul_mem hTH (J.base.base.H.inv_mem hT0H), ?_, fun k => ?_⟩
  · have := basOK_map hb T hTU (by rw [flag_L_map 𝓗 𝔬 hJ.2 r hr T hTH, hLrs])
    convert this using 1
    funext k
    exact bvJ_eq hTl k
  · rw [map_mul_eq, map_inv_eq hT0U, hTU]
  · rw [bvJ_eq hTl, bvJ_eq hT0l, glin_mul_apply, glin_inv_apply_apply]

end Transported

end GroupIso.W4AltDom
