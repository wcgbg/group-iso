import GroupIso.MatrixGroup.LC.LocalConst
import GroupIso.Cited.Structural.JZP11

/-!
# `thm:large-component`, item 1: the local components

`thm:large-component` (item 1), construction `app:matrix-components`, `thm:large-component`.

* `locStep_spec` (proved): the local step `locStep` (`GroupIso.MatrixGroup.LC.LocalAlg`) meets
  `LocalSpec`, given the specifications of its sub-algorithms and the structural input
  `Cited.jzp11_largePrimitive`. For an unbounded block, the cited theorem gives a quasisimple
  normal subgroup `S` of the block group `P_s` of index at most `p^{5 d_s}` with standard
  constituents; `|Z(S)| < p^{d_s}` (`app_matrix_homogeneous_center`) puts `|S/Z(S)|` above
  `p^{5 d_s}`; the component of `P_s` above that bound found from `app:matrix-layer` is `S`
  (`large_component_le` and `eq_top_of_subnormal_quasisimple`); its lifts generate the preimage
  `Ŝ_s` (`spre_eq_of_lifts`), and `app:matrix-homogeneous` gives the coordinates and the
  standard constituent (`coordsOK_of_homog`, `stdConstituent_of_homog`).
* `local_component` (proved): item 1 for one block, from `block_action`, `lift_gens`,
  `app_matrix_layer` and `app_matrix_homogeneous` (all proved) and the cited
  `Cited.jzp11_largePrimitive`, `Cited.sims71_order` (and, through `app_matrix_layer`, the
  Kantor–Luks operations `kl90_compositionSeries`, `kl90_centralizer`).
-/

namespace GroupIso.MatrixGroup.LC

open Turing.MultiTapeTM Matrix

/-- The statement of `Cited.jzp11_largePrimitive` for the constant `c`. -/
def JZPStatement (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W] [Module (ZMod p) W]
    [Module.Finite (ZMod p) W] (P : Subgroup (GLin (ZMod p) W)),
    IsLinearlyPrimitiveRel P ⊥ ⊤ →
    p ^ (c * Module.finrank (ZMod p) W) < Nat.card P →
    ∃ S : Subgroup (GLin (ZMod p) W), S ≤ P ∧ (S.subgroupOf P).Normal ∧ IsQuasisimple S ∧
      S.relIndex P ≤ p ^ (5 * Module.finrank (ZMod p) W) ∧
      ∀ X : Submodule (ZMod p) W, IsInvariant S X → IsIrreducibleRel S ⊥ X →
        ∃ ρ : S →* (X →ₗ[ZMod p] X),
          (∀ (s : S) (x : X), ((ρ s x : X) : W) = ((s : GLin (ZMod p) W) : W →ₗ[ZMod p] W) x) ∧
          IsStandardModule ρ

/-- The large component is the one promised by the structural input: a quasisimple subgroup
`C ≤ P` subnormal in `P` with `|C/Z(C)| > p^{5 d_s} ≥ [P : S]` equals `S` (`matrix:local-structural-input-its-construction`). -/
theorem comp_eq_of_big {G : Type*} [Group G] [Finite G] {P S C : Subgroup G} (hSP : S ≤ P)
    (hCP : C ≤ P) (hSn : (S.subgroupOf P).Normal) (hSq : IsQuasisimple S) (hCq : IsQuasisimple C)
    (hCsub : (C.subgroupOf P).IsSubnormal) {B : ℕ} (hidx : S.relIndex P ≤ B)
    (hbig : B < Nat.card (C ⧸ Subgroup.center C)) : C = S := by
  have hq₂ : IsQuasisimple (C.subgroupOf P) :=
    isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hCP).symm hCq
  have hle := large_component_le (S.subgroupOf P) (C.subgroupOf P) hq₂ hidx
    (by rwa [card_center_quot_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hCP)])
  have hCS : C ≤ S := fun x hx => by
    have := hle (Subgroup.mem_subgroupOf.2 (show ((⟨x, hCP hx⟩ : P) : G) ∈ C from hx))
    exact Subgroup.mem_subgroupOf.1 this
  -- `C` is subnormal in the quasisimple `S`
  have hGq : IsQuasisimple (S.subgroupOf P) :=
    isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hSP).symm hSq
  have hle' : C.subgroupOf P ≤ S.subgroupOf P := fun x hx => hCS hx
  have hTq : IsQuasisimple ((C.subgroupOf P).subgroupOf (S.subgroupOf P)) :=
    isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle').symm hq₂
  have htop := eq_top_of_subnormal_quasisimple hGq hTq hCsub.subgroupOf
  refine le_antisymm hCS fun x hx => ?_
  have h1 : (⟨⟨x, hSP hx⟩, hx⟩ : S.subgroupOf P) ∈
      (C.subgroupOf P).subgroupOf (S.subgroupOf P) := htop ▸ Subgroup.mem_top _
  exact h1

section Spec

variable {cJ c₀ : ℕ} {blkA : LargeCompInst × ℕ → BlockOut} {layA : MatGrpInst → LayerOut}
  {ordA : PermGrp → ℕ} {homA : HomogInst → HomogOut}
  {liftA : ((LargeCompInst × ℕ) × BlockOut) × List FMat → List FMat}

/-- **Correctness of the local step** (`app:matrix-components`, `thm:large-component`). -/
theorem locStep_spec (hJZP : JZPStatement cJ) (hc₀ : cJ ≤ c₀) (hc₀' : 11 ≤ c₀)
    (hblk : ∀ J : LargeCompInst, J.Valid → ∀ s < FlagOut.t J.flag,
      BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
        (FlagOut.U J.base.p J.base.d J.flag s) (blkA (J, s)))
    (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G)
    (hhom : ∀ I : HomogInst, I.Valid → HomogSpec I.Sg (homA I))
    (hlift : ∀ (J : LargeCompInst) (s : ℕ) (b : BlockOut) (ys : List FMat), J.Valid →
        s < FlagOut.t J.flag →
        BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
          (FlagOut.U J.base.p J.base.d J.flag s) b →
        LiftsOK J.base.p b.1.length (matGroup J.base.p b.1.length b.2.2.1) ys →
        (liftA (((J, s), b), ys)).length = ys.length ∧
        LiftsOK J.base.p J.base.d J.base.H (liftA (((J, s), b), ys)) ∧
        ∀ j (hj : j < ys.length), ∃ g ∈ stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s),
          (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d) =
            matLin J.base.p J.base.d ((liftA (((J, s), b), ys)).getD j []) ∧
          ∀ y, (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d)
              (liftL (basOf J.base.p J.base.d b) y) -
            liftL (basOf J.base.p J.base.d b) (matLin J.base.p b.1.length ys[j] y) ∈
              FlagOut.L J.base.p J.base.d J.flag s)
    (J : LargeCompInst) (hJ : J.Valid) (s : ℕ) (hs : s < FlagOut.t J.flag) :
    LocalSpec J.base.H J.flag c₀ s (locStep blkA layA ordA homA liftA c₀ (J, s)) := by
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  have hb := hblk J ⟨hV, hS⟩ s hs
  have hLU := flag_LU hS hs
  have hBas := basOK_of_blockSpec hb hLU.le
  have hLH := flag_L_map' hS hs
  have hPeq := blockGroup_eq hS hs hb
  have hPcard := blockGroup_card hS hs hb
  have hPprim := blockGroup_primitive hS hs hb
  have hdim : FlagOut.dim J.base.p J.base.d J.flag s = (blkA (J, s)).1.length := hb.dim.symm
  have hord_b := hb.ord
  unfold locStep
  by_cases hbig : J.base.p ^ (c₀ * (blkA (J, s)).1.length) < (blkA (J, s)).2.2.2
  swap
  · simp only [decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte]
    show IsBoundedBlock _ _ _ _
    unfold IsBoundedBlock
    rw [hdim, ← hPcard, ← hord_b]
    omega
  simp only [decide_eq_true hbig, ↓reduceIte]
  -- abbreviations
  set b := blkA (J, s) with hbdef
  set ds := b.1.length with hdsdef
  set P := matGroup J.base.p ds b.2.2.1 with hPdef
  have hfin : Module.finrank (ZMod J.base.p) (Vec J.base.p ds) = ds := Module.finrank_fin_fun _
  have hds : 0 < ds := by
    have := Submodule.finrank_lt_finrank_of_lt hLU
    rw [← hdim]; unfold FlagOut.dim; omega
  -- the structural input
  have hPbig : J.base.p ^ (cJ * Module.finrank (ZMod J.base.p) (Vec J.base.p ds)) < Nat.card P := by
    rw [hfin, ← hord_b]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : J.base.p.Prime).pos
      (Nat.mul_le_mul_right _ hc₀)) hbig
  obtain ⟨S, hSP, hSn, hSq, hSidx, hstd⟩ := hJZP J.base.p (Vec J.base.p ds) P hPprim hPbig
  rw [hfin] at hSidx
  -- `|S/Z(S)| > p^{5 d_s}`
  have hZ := app_matrix_homogeneous_center P hPprim S hSP hSn hSq
  rw [hfin] at hZ
  have hSbig : J.base.p ^ (5 * ds) < Nat.card (S ⧸ Subgroup.center S) := by
    by_contra hle
    push Not at hle
    have h1 : S.relIndex P * Nat.card (S ⊓ P : Subgroup _) = Nat.card P :=
      Subgroup.relIndex_mul_card S P
    rw [inf_of_le_left hSP] at h1
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)
    have h3 : Nat.card P ≤ J.base.p ^ (5 * ds) * (J.base.p ^ (5 * ds) * J.base.p ^ ds) := by
      rw [← h1, h2]
      exact Nat.mul_le_mul hSidx (Nat.mul_le_mul hle hZ.le)
    have h4 : J.base.p ^ (5 * ds) * (J.base.p ^ (5 * ds) * J.base.p ^ ds) ≤
        J.base.p ^ (c₀ * ds) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (Fact.out : J.base.p.Prime).pos (by nlinarith)
    have h5 := hord_b ▸ hbig
    omega
  -- the components of `P_s`
  have hds_le : ds ≤ J.base.d := by
    rw [← hdim]; unfold FlagOut.dim
    have := Submodule.finrank_le (FlagOut.U J.base.p J.base.d J.flag s)
    rw [Module.finrank_fin_fun] at this
    omega
  have hI : (blockInst J b).Valid := ⟨hV.prime, hb.mats,
    le_trans (Nat.pow_le_pow_right (Fact.out : J.base.p.Prime).pos hds_le) hV.budget⟩
  have hL : LayerSpec P (layA (blockInst J b)) := hlay _ hI
  have hordc : ∀ c ∈ layA (blockInst J b), ordA (quotGrp c) =
      Nat.card (↥(matGroup J.base.p ds c.1) ⧸ Subgroup.center ↥(matGroup J.base.p ds c.1)) := by
    intro c hc
    obtain ⟨hv, hcard⟩ := quotGrp_spec hL hc
    rw [hord _ hv, hcard]
  obtain ⟨c, hc, hcS⟩ := hL.complete S hSP hSn.isSubnormal hSq
  have hfind : ∃ c', (layA (blockInst J b)).find? (bigTest ordA (J, b)) = some c' := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    refine ⟨c, hc, ?_⟩
    simp only [bigTest, decide_eq_true_eq]
    rw [hordc c hc, hcS]
    exact hSbig
  obtain ⟨c', hc'⟩ := hfind
  have : Finite (Module.End (ZMod J.base.p) (Vec J.base.p ds)) :=
    Module.finite_of_finite (ZMod J.base.p)
  have : Finite (GLin (ZMod J.base.p) (Vec J.base.p ds)) :=
    Finite.of_injective _ Units.val_injective
  have hc'mem := List.mem_of_find?_eq_some hc'
  have hc'big := List.find?_some hc'
  simp only [bigTest, decide_eq_true_eq] at hc'big
  rw [hordc c' hc'mem] at hc'big
  have hcomp : compOf layA ordA (J, b) = c'.1 := by simp [compOf, compEntry, hc']
  have hC := hL.component c' hc'mem
  have hCP : matGroup J.base.p ds c'.1 ≤ P := Alg.matGroup_le_of_liftsOK (hL.lifts c' hc'mem).1
  have hCS : matGroup J.base.p ds c'.1 = S :=
    comp_eq_of_big hSP hCP hSn hSq hC.2 hC.1 hSidx hc'big
  rw [hcomp]
  -- homogeneous coordinates
  have hHI : (⟨blockInst J b, c'.1⟩ : HomogInst).Valid :=
    ⟨hI, hPprim, (hL.lifts c' hc'mem).1, by
      show ((matGroup J.base.p ds c'.1).subgroupOf P).Normal
      rw [hCS]; exact hSn, by show IsQuasisimple (matGroup J.base.p ds c'.1); rw [hCS]; exact hSq⟩
  have hm := hhom _ hHI
  change HomogSpec (matGroup J.base.p ds c'.1) _ at hm
  rw [hCS] at hm
  set hmo := homA ⟨blockInst J b, c'.1⟩ with hmodef
  -- the lifts and the preimage
  obtain ⟨hlen, hliftsOK, hlrel⟩ := hlift J s b c'.1 ⟨hV, hS⟩ hs hb (hL.lifts c' hc'mem).1
  set ψ := stabHom hBas hLH with hψ
  have hKer : ψ.ker = (blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s)).subgroupOf
        (stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s)) := stabHom_ker hBas hLH
  have hKSt : blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s) ≤
        stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s) := hb.gen ▸ le_sup_right
  have hSψ : S ≤ ψ.range := hPeq ▸ hSP
  have hpre := spre_eq_of_lifts hKer hKSt (liftA (((J, s), b), c'.1)) c'.1 hlen
    (fun j hj => by
      obtain ⟨g, hg, hg1, hg2⟩ := hlrel j hj
      exact ⟨g, hg, hg1, stabHom_eq_of hBas hLH hg2⟩)
  rw [hCS] at hpre
  -- assemble `LocalSpec`
  refine ⟨?_, hliftsOK, ?_⟩
  · unfold IsBoundedBlock
    rw [hdim, ← hPcard, ← hord_b]
    omega
  show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hpre, hdim]
  have hNP : (S.subgroupOf ψ.range).Normal := by rw [← hPeq]; exact hSn
  have hcoords := coordsOK_of_homog (bas := b.1) hBas hmo hm.iso hds
  refine ⟨spre_le, spre_normal hNP, ?_, spre_quasisimpleMod hSq hSψ hKer hKSt, hcoords, ?_⟩
  · rw [spre_relIndex, ← hPeq]; exact hSidx
  -- the standard constituent
  have hm0 : hmo.2.2 ≠ [] := by
    intro h0
    have := hcoords.card
    rw [coordM_coordsOfHom, h0] at this
    simp at this; omega
  rw [constituentIs_iff, coordN_coordsOfHom hmo hm0]
  -- the representation of `S` on `X` given by the structural input
  have hX : vecSpan J.base.p ds hmo.1 = Submodule.span (ZMod J.base.p)
      (Set.range fun k : Fin hmo.1.length => decVec (decFp J.base.p) ds hmo.1[k]) :=
    vecSpan_eq_span_range ds hmo.1
  have hsimple := hm.simple
  rw [hX] at hsimple
  obtain ⟨ρJ, hρJ, hρstd⟩ := hstd _ hsimple.1 hsimple.2
  have hNK := spre_kernel_normal (S := S) hKer
  exact stdConstituent_of_homog (bas := basOf J.base.p J.base.d b)
    (ψ.comp (Subgroup.inclusion spre_le))
    (fun q y => stabHom_spec hBas hLH (Subgroup.inclusion spre_le q) y)
    (fun q => (mem_spre.1 q.2).2) hNK
    (spreEquiv hSψ hKer) (fun q => rfl) hmo.1 hm.indep ρJ hρJ hρstd hmo.2.2 hm.homs _
    (coordM_coordsOfHom hmo) (fun a ha k => by
      rw [coordVec_coordsOfHom (p := J.base.p) (d := J.base.d) (bas := b.1) hmo ha k.2]; rfl)


/-- **The order of the local central quotient** (`thm:large-component`): for an unbounded block,
`locOrd` computes `|S_s/Z(S_s)|`, the order of the central quotient of the local component listed
by the local step. -/
theorem locOrd_spec (hJZP : JZPStatement cJ) (hc₀ : cJ ≤ c₀) (hc₀' : 11 ≤ c₀)
    (hblk : ∀ J : LargeCompInst, J.Valid → ∀ s < FlagOut.t J.flag,
      BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
        (FlagOut.U J.base.p J.base.d J.flag s) (blkA (J, s)))
    (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G)
    (hlift : ∀ (J : LargeCompInst) (s : ℕ) (b : BlockOut) (ys : List FMat), J.Valid →
        s < FlagOut.t J.flag →
        BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
          (FlagOut.U J.base.p J.base.d J.flag s) b →
        LiftsOK J.base.p b.1.length (matGroup J.base.p b.1.length b.2.2.1) ys →
        (liftA (((J, s), b), ys)).length = ys.length ∧
        LiftsOK J.base.p J.base.d J.base.H (liftA (((J, s), b), ys)) ∧
        ∀ j (hj : j < ys.length), ∃ g ∈ stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s),
          (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d) =
            matLin J.base.p J.base.d ((liftA (((J, s), b), ys)).getD j []) ∧
          ∀ y, (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d)
              (liftL (basOf J.base.p J.base.d b) y) -
            liftL (basOf J.base.p J.base.d b) (matLin J.base.p b.1.length ys[j] y) ∈
              FlagOut.L J.base.p J.base.d J.flag s)
    (J : LargeCompInst) (hJ : J.Valid) (s : ℕ) (hs : s < FlagOut.t J.flag)
    (loc : List LocalOut) (hloc : loc.getD s none = locStep blkA layA ordA homA liftA c₀ (J, s))
    (hsome : loc.getD s none ≠ none) :
    locOrd blkA layA ordA (J, s) = centralQuotCard (localS J.base.H J.flag loc s)
      (blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
        (FlagOut.U J.base.p J.base.d J.flag s)) := by
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  have hb := hblk J ⟨hV, hS⟩ s hs
  have hLU := flag_LU hS hs
  have hBas := basOK_of_blockSpec hb hLU.le
  have hLH := flag_L_map' hS hs
  have hPeq := blockGroup_eq hS hs hb
  have hPcard := blockGroup_card hS hs hb
  have hPprim := blockGroup_primitive hS hs hb
  have hdim : FlagOut.dim J.base.p J.base.d J.flag s = (blkA (J, s)).1.length := hb.dim.symm
  have hord_b := hb.ord
  have hbig : J.base.p ^ (c₀ * (blkA (J, s)).1.length) < (blkA (J, s)).2.2.2 := by
    by_contra hn
    apply hsome
    rw [hloc]
    unfold locStep
    simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
  -- abbreviations
  set b := blkA (J, s) with hbdef
  set ds := b.1.length with hdsdef
  set P := matGroup J.base.p ds b.2.2.1 with hPdef
  have hfin : Module.finrank (ZMod J.base.p) (Vec J.base.p ds) = ds := Module.finrank_fin_fun _
  have hds : 0 < ds := by
    have := Submodule.finrank_lt_finrank_of_lt hLU
    rw [← hdim]; unfold FlagOut.dim; omega
  -- the structural input
  have hPbig : J.base.p ^ (cJ * Module.finrank (ZMod J.base.p) (Vec J.base.p ds)) < Nat.card P := by
    rw [hfin, ← hord_b]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : J.base.p.Prime).pos
      (Nat.mul_le_mul_right _ hc₀)) hbig
  obtain ⟨S, hSP, hSn, hSq, hSidx, hstd⟩ := hJZP J.base.p (Vec J.base.p ds) P hPprim hPbig
  rw [hfin] at hSidx
  -- `|S/Z(S)| > p^{5 d_s}`
  have hZ := app_matrix_homogeneous_center P hPprim S hSP hSn hSq
  rw [hfin] at hZ
  have hSbig : J.base.p ^ (5 * ds) < Nat.card (S ⧸ Subgroup.center S) := by
    by_contra hle
    push Not at hle
    have h1 : S.relIndex P * Nat.card (S ⊓ P : Subgroup _) = Nat.card P :=
      Subgroup.relIndex_mul_card S P
    rw [inf_of_le_left hSP] at h1
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)
    have h3 : Nat.card P ≤ J.base.p ^ (5 * ds) * (J.base.p ^ (5 * ds) * J.base.p ^ ds) := by
      rw [← h1, h2]
      exact Nat.mul_le_mul hSidx (Nat.mul_le_mul hle hZ.le)
    have h4 : J.base.p ^ (5 * ds) * (J.base.p ^ (5 * ds) * J.base.p ^ ds) ≤
        J.base.p ^ (c₀ * ds) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (Fact.out : J.base.p.Prime).pos (by nlinarith)
    have h5 := hord_b ▸ hbig
    omega
  -- the components of `P_s`
  have hds_le : ds ≤ J.base.d := by
    rw [← hdim]; unfold FlagOut.dim
    have := Submodule.finrank_le (FlagOut.U J.base.p J.base.d J.flag s)
    rw [Module.finrank_fin_fun] at this
    omega
  have hI : (blockInst J b).Valid := ⟨hV.prime, hb.mats,
    le_trans (Nat.pow_le_pow_right (Fact.out : J.base.p.Prime).pos hds_le) hV.budget⟩
  have hL : LayerSpec P (layA (blockInst J b)) := hlay _ hI
  have hordc : ∀ c ∈ layA (blockInst J b), ordA (quotGrp c) =
      Nat.card (↥(matGroup J.base.p ds c.1) ⧸ Subgroup.center ↥(matGroup J.base.p ds c.1)) := by
    intro c hc
    obtain ⟨hv, hcard⟩ := quotGrp_spec hL hc
    rw [hord _ hv, hcard]
  obtain ⟨c, hc, hcS⟩ := hL.complete S hSP hSn.isSubnormal hSq
  have hfind : ∃ c', (layA (blockInst J b)).find? (bigTest ordA (J, b)) = some c' := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    refine ⟨c, hc, ?_⟩
    simp only [bigTest, decide_eq_true_eq]
    rw [hordc c hc, hcS]
    exact hSbig
  obtain ⟨c', hc'⟩ := hfind
  have : Finite (Module.End (ZMod J.base.p) (Vec J.base.p ds)) :=
    Module.finite_of_finite (ZMod J.base.p)
  have : Finite (GLin (ZMod J.base.p) (Vec J.base.p ds)) :=
    Finite.of_injective _ Units.val_injective
  have hc'mem := List.mem_of_find?_eq_some hc'
  have hc'big := List.find?_some hc'
  simp only [bigTest, decide_eq_true_eq] at hc'big
  rw [hordc c' hc'mem] at hc'big
  have hcomp : compOf layA ordA (J, b) = c'.1 := by simp [compOf, compEntry, hc']
  have hC := hL.component c' hc'mem
  have hCP : matGroup J.base.p ds c'.1 ≤ P := Alg.matGroup_le_of_liftsOK (hL.lifts c' hc'mem).1
  have hCS : matGroup J.base.p ds c'.1 = S :=
    comp_eq_of_big hSP hCP hSn hSq hC.2 hC.1 hSidx hc'big
  -- the lifts and the preimage
  obtain ⟨hlen, hliftsOK, hlrel⟩ := hlift J s b c'.1 ⟨hV, hS⟩ hs hb (hL.lifts c' hc'mem).1
  set ψ := stabHom hBas hLH with hψ
  have hKer : ψ.ker = (blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s)).subgroupOf
        (stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s)) := stabHom_ker hBas hLH
  have hKSt : blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s) ≤
        stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s) := hb.gen ▸ le_sup_right
  have hSψ : S ≤ ψ.range := hPeq ▸ hSP
  have hpre := spre_eq_of_lifts hKer hKSt (liftA (((J, s), b), c'.1)) c'.1 hlen
    (fun j hj => by
      obtain ⟨g, hg, hg1, hg2⟩ := hlrel j hj
      exact ⟨g, hg, hg1, stabHom_eq_of hBas hLH hg2⟩)
  rw [hCS] at hpre
  -- the local component listed is the preimage of `S`
  have hlocS : localS J.base.H J.flag loc s = spre ψ S := by
    have hdec : decide (J.base.p ^ (c₀ * (blkA (J, s)).1.length) < (blkA (J, s)).2.2.2) =
        true := decide_eq_true hbig
    unfold localS
    rw [hloc]
    unfold locStep
    simp only [hdec, ↓reduceIte]
    rw [hcomp]
    exact hpre
  rw [hlocS]
  have hNK := spre_kernel_normal (S := S) hKer
  unfold centralQuotCard
  rw [dite_eq_left_of_eq_true (eq_true hNK),
    card_center_quot_of_mulEquiv (spreEquiv hSψ hKer)]
  show ordA (quotGrp (compEntry layA ordA (J, b))) = _
  rw [show compEntry layA ordA (J, b) = c' by simp [compEntry, hc'], hordc c' hc'mem, hCS]

end Spec

/-- **Item 1 of `thm:large-component` for one block** (`thm:large-component`; construction
`app:matrix-components`, `thm:large-component`). For a sufficiently large constant `c₀`, given `H ≤ GL(d, p)`,
the decompositions of `thm:group-1` and a block index `s`, the local output of block `s` is
computable in time `p^{O(d)}·poly(insize)`: `none` when `P_s` is bounded (`|P_s| ≤ p^{c₀ d_s}`),
and otherwise lifts generating (modulo the block kernel) a quasisimple normal subgroup
`S_s ⊴ P_s` with `[P_s : S_s] ≤ p^{5 d_s}`, together with coordinates `W_s ≅ X_s^{⊕ m_s}` in
which every copy carries the same matrices and `X_s` is a standard module.

Proved from `block_action`, `lift_gens`, `app_matrix_layer` and `app_matrix_homogeneous` (all
proved), with the cited `Cited.jzp11_largePrimitive` (depends on CFSG) and
`Cited.sims71_order`: the algorithm is `locStep` (`locStep_polyTime`, `locStep_spec`), with
`c₁ = max(c, 11)` for the constant `c` of the cited theorem. -/
theorem local_component : ∃ c₁ : ℕ, ∀ c₀ ≥ c₁, ∃ alg : LargeCompInst × ℕ → LocalOut,
    ComputableInPolyTime alg (encPair LargeCompInst.enc encUnary) encLocalOut ∧
      ∀ J : LargeCompInst, J.Valid → ∀ s < FlagOut.t J.flag,
        LocalSpec J.base.H J.flag c₀ s (alg (J, s)) := by
  obtain ⟨cJ, hJZP⟩ := Cited.jzp11_largePrimitive
  obtain ⟨blkA, hblkP, hblkS⟩ := block_action
  obtain ⟨liftA, hliftP, hliftS⟩ := lift_gens
  obtain ⟨layA, hlayP, hlayS⟩ := app_matrix_layer
  obtain ⟨ordA, hordP, hordS⟩ := Cited.sims71_order
  obtain ⟨homA, hhomP, hhomS⟩ := app_matrix_homogeneous
  refine ⟨max cJ 11, fun c₀ hc₀ => ⟨locStep blkA layA ordA homA liftA c₀,
    locStep_polyTime c₀ hblkP hlayP hordP hhomP hliftP, fun J hJ s hs => ?_⟩⟩
  exact locStep_spec (cJ := cJ) hJZP (le_trans (le_max_left _ _) hc₀)
    (le_trans (le_max_right _ _) hc₀) hblkS hlayS hordS hhomS
    (fun J s b ys hJ hs hb hys => hliftS J s b ys hJ hs hb hys) J hJ s hs

end GroupIso.MatrixGroup.LC
