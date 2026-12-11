import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Act
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Valid
import GroupIso.ThreeTensor.TTI2.Deep.G7.Main

/-!
# The high-rank marked family: correctness of the cosets

`cosU_ok` (`tensor:g7-unbalanced-pairing`): at a comparison produced by Step G6 with the unbalanced
one-pair pattern, for a source pair `(v, w)` with `Q(v, w) ≠ 0`, the cosets `cosU` are a correct
outcome (`W11DeepT.CoreOK`): every affine solution `h` carries the source pair to a listed target
pair `(h v, h w)` and the compressed contraction of the source to that of the target
(`obs_cov`), so it lies in the coset of that target; all the nonempty answers are cosets of the
stabilizer `K` of `(v, D_{v,w}(T))`, and `K ≤ H_v < H` since `v ≠ 0` and `X` has no nonzero fixed
vector (`tensor:g7-unbalanced-pairing`: "Since `v ≠ 0` and the current `X`-action is a nontrivial
irreducible natural action, `K ≤ H_0 < H`").

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM compress compress_spec
  permsOK_of_forall₂ closure_eq_genGroup)
open GroupIso.Deg2.Alg2.FpA (dotP)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W11DeepT (CoreOK)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (bB IrrOn)
open GroupIso.W16Pair (unbalB)
open GroupIso.W17Unbal (uIdx etaF qmat qM othJ_lt othL_lt)
open GroupIso.W5Deep (sgT sgT_ok)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-- The listed vectors `(v, D_{v,w}(T))` are well formed. -/
theorem wf_pairV {p : ℕ} (hp : 0 < p) {C k : ℕ} {I : QTMTInst} (hpI : I.field.p = p)
    (v w T : FVec) :
    WellFormedVec p 1 (I.d (othJ k) + I.d k * I.d (othL k)) (pairV C k I v w T) := by
  subst hpI
  refine ⟨by simp [pairV, GroupIso.W11DeepT.vec2, FpLA.toFVec, FpLA.vecN, obsK, oVec], fun e he => ?_⟩
  simp only [pairV, GroupIso.W11DeepT.vec2, FpLA.toFVec, FpLA.vecN, obsK, oVec, List.mem_append,
    List.mem_map, List.mem_range] at he
  rcases he with ⟨a, ⟨i, -, rfl⟩, rfl⟩ | ⟨j, -, rfl⟩
  · exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact Nat.mod_lt _ hp⟩
  · exact ⟨rfl, fun x hx => by
      rw [List.mem_singleton.1 hx]; exact GroupIso.Deg2.Alg2.dotP_lt hp _ _ _⟩

/-- **A passing source pair has `Q(v, w) ≠ 0`.** -/
theorem exists_dot_of_row {p : ℕ} [Fact p.Prime] {C k : ℕ} {I : QTMTInst} (hpI : I.field.p = p)
    {v w : FVec}
    (h : ∃ row ∈ qM I k (bB C I k) v, 0 < dotP I.field.p (I.d (othL k)) row w) :
    ∃ m, decVec (decFp p) (I.d (othJ k)) v ⬝ᵥ
      (vmat (etaF (p := p) I k (bB C I k) m) *ᵥ decVec (decFp p) (I.d (othL k)) w) ≠ 0 := by
  subst hpI
  obtain ⟨row, hrow, hpos⟩ := h
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hrow
  have hm' : m < (bB C I k).length := by simpa [qM] using hm
  refine ⟨⟨m, hm'⟩, ?_⟩
  have hdec := GroupIso.W17Unbal.decMat_qM (I := I) (i := k) rfl (bB C I k) v
  have e1 : ((dotP I.field.p (I.d (othL k)) (qM I k (bB C I k) v)[m] w : ℕ) : ZMod I.field.p) =
      (qmat (etaF (p := I.field.p) I k (bB C I k)) (decVec (decFp I.field.p) (I.d (othJ k)) v) *ᵥ
        decVec (decFp I.field.p) (I.d (othL k)) w) ⟨m, hm'⟩ := by
    rw [← hdec, GroupIso.Deg2.Alg2.FpA.cast_dotP]
    simp only [mulVec, dotProduct, decMat, decVec]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.getD_eq_getElem _ _ hm]
    rfl
  have e2 : (qmat (etaF (p := I.field.p) I k (bB C I k)) (decVec (decFp I.field.p) (I.d (othJ k)) v) *ᵥ
      decVec (decFp I.field.p) (I.d (othL k)) w) ⟨m, hm'⟩ =
      decVec (decFp I.field.p) (I.d (othJ k)) v ⬝ᵥ
        (vmat (etaF (p := I.field.p) I k (bB C I k) ⟨m, hm'⟩) *ᵥ
          decVec (decFp I.field.p) (I.d (othL k)) w) := by
    rw [qmat_eq, dotProduct_mulVec]
    rfl
  rw [← e2, ← e1]
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hlt := GroupIso.Deg2.Alg2.dotP_lt (Fact.out : I.field.p.Prime).pos (I.d (othL k))
    (qM I k (bB C I k) v)[m] w
  exact absurd (Nat.le_of_dvd hpos h0) (by omega)

/-- The arguments are irreducible under the selected classical product on the calls of Step
G7 (`W13Cover.arg_D`, `tensor:pairing-map-its-parameters`). -/
theorem irrOn_all {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) : ∀ k < 3, IrrOn (Dh C f ρ) (ρ k) := by
  have hg := hf.inv
  have hmult : ∀ k < 3, ∀ sg w, GroupIso.W6Deep.locK f.1 k = some (sg, w) → w.length < 2 := by
    intro k hk sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hf.exit2 k hk
    exact hf.paper k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  intro k hk
  obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hg hk (hf.irr k hk) (hf.prim k hk) hC hf.init
    (hf.exit2 k hk) (hmult k hk) hρ
  exact GroupIso.W16Jz.irrOn_of hD

/-- **The cosets of the high-rank marked family are a correct outcome** (`tensor:g7-unbalanced-pairing`). -/
theorem cosU_ok (C₀ : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    (hun : unbalB C (tCall C f).1 = true)
    (h2 : 2 ≤ (tCall C f).1.d (othJ (uIdx C (tCall C f).1))) {vw : FVec × FVec}
    (hok : okPair C (uIdx C (tCall C f).1) (tCall C f).1 (tCall C f).1.x vw = true) :
    CoreOK R (tCall C f) (cosU alg2 C (uIdx C (tCall C f).1) (tCall C f).1 vw) := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have : Fact f.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hm : g.1.m = R.m := hg.ok.2
  have hs3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨hk, hu⟩ := GroupIso.W17Unbal.uIdx_spec hun
  set k := uIdx C g.1 with hkdef
  have hbj : pOf g ^ g.1.d (othJ k) ≤ g.1.budget := GroupIso.W4Deep.pd_le_budget hg (othJ_lt k)
  have hbl : pOf g ^ g.1.d (othL k) ≤ g.1.budget := GroupIso.W4Deep.pd_le_budget hg (othL_lt k)
  have hmL : R.m ≤ R.L := hg.m_le
  have hn : 0 < (bB C g.1 k).length := by
    have := GroupIso.W17Unbal.pairB_of_unbalAt hu
    unfold GroupIso.W16Pair.pairB at this
    simpa [bB] using this
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch0, hch0⟩ := hv.cocycle ρ hρ
  have hB : GroupIso.W16Jz.BInv ρ C := GroupIso.W16Jz.bInv_of hf.inv hC hρ hf.irr
  have hD := irrOn_all hC hf hρ
  obtain ⟨v, w⟩ := vw
  -- `Q(v, w) ≠ 0`
  have hQ : ∃ m, decVec (decFp (pOf g)) (g.1.d (othJ k)) v ⬝ᵥ
      (vmat (etaF (p := pOf g) g.1 k (bB C g.1 k) m) *ᵥ decVec (decFp (pOf g)) (g.1.d (othL k)) w)
        ≠ 0 := by
    refine exists_dot_of_row rfl ?_
    unfold okPair at hok
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hok
    exact hok.2
  set vd := decVec (decFp (pOf g)) (g.1.d (othJ k)) v with hvd
  set src := pairV C k g.1 v w g.1.x with hsrc
  set Om := partM (p := pOf g) k g.1 src with hOm
  have hA : partA (p := pOf g) k g.1 src = vd := partA_pairV rfl v w g.1.x
  -- the stabilizer of the source
  set S : Set (Equiv.Perm (Fin g.1.m)) :=
    {σ | ∃ h : g.1.H, h.1 = σ ∧ actX ρ (othJ k) h (partA (p := pOf g) k g.1 src) =
      partA (p := pOf g) k g.1 src ∧ actY ρ k (othL k) h Om = Om} with hS
  -- the transporters of the degree-2 comparisons
  set Tw : FVec × FVec → Set (Equiv.Perm (Fin g.1.m)) := fun vw' =>
    {σ | ∃ h : g.1.H, h.1 = σ ∧ actX ρ (othJ k) h (partA (p := pOf g) k g.1 src) =
        partA (p := pOf g) k g.1 (pairV C k g.1 vw'.1 vw'.2 g.1.y) ∧
      actY ρ k (othL k) h Om = partM (p := pOf g) k g.1 (pairV C k g.1 vw'.1 vw'.2 g.1.y)} with hTw
  have hspec : ∀ vw', TransOutSpec g.1.H (Tw vw')
      (alg2 (evalU k g.1 src (pairV C k g.1 vw'.1 vw'.2 g.1.y))) := by
    intro vw'
    have hval := validU hg.ok.1 hs3 hk
      (wf_pairV (C := C) (Fact.out : (pOf g).Prime).pos rfl v w g.1.x)
      (wf_pairV (C := C) (Fact.out : (pOf g).Prime).pos rfl vw'.1 vw'.2 g.1.y) 0 0 C₀
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2' : Tw vw' = (evalU k g.1 src (pairV C k g.1 vw'.1 vw'.2 g.1.y)).base.Trans
        (decFp (evalU k g.1 src (pairV C k g.1 vw'.1 vw'.2 g.1.y)).base.field.p) ρ ch := by
      ext σ; exact (transU_iff rfl k _ _ hch σ).symm
    rw [h2']; exact h1
  -- the group of a nonempty answer is the stabilizer of the source
  have hgrp : ∀ (vw' : FVec × FVec) u gs, alg2 (evalU k g.1 src (pairV C k g.1 vw'.1 vw'.2 g.1.y)) = some (u, gs) →
      (∃ u', PermRep g.1.m u u' ∧ u' ∈ g.1.H) ∧
      ∃ gs' : List (Equiv.Perm (Fin g.1.m)), List.Forall₂ (PermRep g.1.m) gs gs' ∧
        (∀ x ∈ gs', x ∈ g.1.H) ∧ ∀ h, h ∈ Subgroup.closure {x | x ∈ gs'} ↔ h ∈ g.1.H ∧ h ∈ S := by
    intro vw' u gs he
    have hsp := hspec vw'
    rw [he] at hsp
    obtain ⟨u', hu', huH, ⟨h0, rfl, ha0, hc0⟩, gs', hgs', hgsH, hcl⟩ := hsp
    refine ⟨⟨_, hu', huH⟩, gs', hgs', hgsH, fun h => ?_⟩
    rw [hcl h]
    constructor
    · rintro ⟨hH, h1, rfl', h2'', h3⟩
      refine ⟨hH, ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = h0 * ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (cosetU_iff ρ (othJ k) k (othL k) ha0 hc0 _).1 ⟨h2'', h3⟩
    · rintro ⟨hH, h1, rfl', h2'', h3⟩
      refine ⟨hH, h0 * ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (cosetU_iff ρ (othJ k) k (othL k) ha0 hc0 _).2 ⟨h2'', h3⟩
  have hmemA : ∀ x ∈ ansU alg2 C k g.1 (v, w),
      ∃ vw' : FVec × FVec, alg2 (evalU k g.1 src (pairV C k g.1 vw'.1 vw'.2 g.1.y)) = some x := fun x hx => by
    obtain ⟨vw', -, hw⟩ := List.mem_filterMap.1 hx
    exact ⟨vw', hw⟩
  have hgs0 : PermsOK g.1.m ((ansU alg2 C k g.1 (v, w)).headD ([], [])).2 ∧
      (∀ l ∈ ((ansU alg2 C k g.1 (v, w)).headD ([], [])).2, ∀ σ, PermRep g.1.m l σ → σ ∈ g.1.H) ∧
      ∀ σ ∈ genGroup g.1.m ((ansU alg2 C k g.1 (v, w)).headD ([], [])).2, σ ∈ S := by
    rcases hAe : ansU alg2 C k g.1 (v, w) with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup g.1.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, actX_one ρ _ _, actY_one ρ _ _ _⟩
    · simp only [List.headD_cons]
      obtain ⟨vw', hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', hgsH, hcl⟩ := hgrp vw' u gs hw
      refine ⟨permsOK_of_forall₂ hgs', fun l hl σ hσ => ?_, fun σ hσ => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have := List.Forall₂.get hgs' hi (hgs'.length_eq ▸ hi)
        exact hgsH _ (List.getElem_mem _) |> fun h => (hσ.unique this) ▸ h
      · rw [← closure_eq_genGroup hgs'] at hσ
        exact ((hcl σ).1 hσ).2
  obtain ⟨hcm, hcg, hcl⟩ := compress_spec sgT_ok hgs0.1
  have hhead : (ansU alg2 C k g.1 (v, w)) ≠ [] → ∀ σ, σ ∈ g.1.H → σ ∈ S →
      σ ∈ genGroup g.1.m ((ansU alg2 C k g.1 (v, w)).headD ([], [])).2 := by
    intro hne σ hσH hσS
    rcases hAe : ansU alg2 C k g.1 (v, w) with _ | ⟨⟨u, gs⟩, A'⟩
    · exact absurd hAe hne
    · simp only [List.headD_cons]
      obtain ⟨vw', hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', -, hcl'⟩ := hgrp vw' u gs hw
      rw [← closure_eq_genGroup hgs']
      exact (hcl' σ).2 ⟨hσH, hσS⟩
  refine ⟨fun a ha => by simp [cosU] at ha, fun _ => ?_, fun _ => ?_⟩
  · refine ⟨fun u hu => ?_, fun l hl => hgs0.1 l (hcm l hl),
      fun l hl σ hσ => hgs0.2.1 l (hcm l hl) σ hσ, le_trans hcl (Nat.mul_le_mul hmL hmL),
      fun σ hσ => ?_⟩
    · simp only [cosU, List.mem_map] at hu
      obtain ⟨⟨u', gs⟩, hx, rfl⟩ := hu
      obtain ⟨vw', hw⟩ := hmemA _ hx
      exact (hgrp vw' _ _ hw).1
    · obtain ⟨h0, rfl, hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch0 σ).1 hσ
      have hwJ : ch0 h0 ∈ spanVecs (decFp g.1.field.p) g.1.D (GroupIso.W9Deep.jBasis C g.1) :=
        hf.input.2 ρ hρ ch0 hch0 h0
      obtain ⟨U, hU⟩ := con_cov_call hg.shape hun h0 hwJ hT
      obtain ⟨v', hv'm, hv'd⟩ := allVecs_complete hbj (actX ρ (othJ k) h0 vd)
      obtain ⟨w', hw'm, hw'd⟩ := allVecs_complete hbl
        ((ρ (othL k) h0)⁻¹ᵀ *ᵥ decVec (decFp (pOf g)) (g.1.d (othL k)) w)
      have hpm : (v', w') ∈ pairsK k g.1 :=
        List.mem_flatMap.2 ⟨v', hv'm, List.mem_map.2 ⟨w', hw'm, rfl⟩⟩
      have ex : (GroupIso.W16Jz.reD g.1 hg.shape).symm (decVec (decFp g.1.field.p) g.1.D g.1.x) =
          decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.x := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      have ey : (GroupIso.W16Jz.reD g.1 hg.shape).symm (decVec (decFp g.1.field.p) g.1.D g.1.y) =
          decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.y := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      have hcon := hU vd
      rw [ex, ey] at hcon
      have hA0 : actX ρ (othJ k) h0 (partA (p := pOf g) k g.1 src) =
          partA (p := pOf g) k g.1 (pairV C k g.1 v' w' g.1.y) := by
        rw [hA, partA_pairV rfl, hv'd]
      have hcon' : GroupIso.W17Unbal.con g.1.d hk (decVec (decFp (pOf g)) (g.1.d (othJ k)) v')
          (decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.y) =
          ρ k h0 * GroupIso.W17Unbal.con g.1.d hk vd
            (decVec (decFp g.1.field.p) (shapeDim g.1.d rootShape) g.1.x) * (ρ (othL k) h0)ᵀ +
          U * qmat (etaF (p := pOf g) g.1 k (bB C g.1 k))
            (decVec (decFp (pOf g)) (g.1.d (othJ k)) v') := by
        rw [hv'd]; exact hcon
      have hM0 : actY ρ k (othL k) h0 Om = partM (p := pOf g) k g.1 (pairV C k g.1 v' w' g.1.y) :=
        obs_cov hf.inv hC hρ hf.irr (hD _ (othJ_lt k)) (hD _ (othL_lt k)) hn hB hk h0
          hv'd hw'd hQ U hcon'
      have hgT : h0.1 ∈ Tw (v', w') := ⟨h0, rfl, hA0, hM0⟩
      have hsp := hspec (v', w')
      rcases he : alg2 (evalU k g.1 src (pairV C k g.1 v' w' g.1.y)) with _ | ⟨u, gs⟩
      · rw [he] at hsp
        exact absurd hgT (hsp _ h0.2)
      · have hmem : (u, gs) ∈ ansU alg2 C k g.1 (v, w) := List.mem_filterMap.2 ⟨(v', w'), hpm, he⟩
        rw [he] at hsp
        obtain ⟨u', hu', -, ⟨h1, rfl, ha1, hc1⟩, -⟩ := hsp
        refine ⟨u, List.mem_map.2 ⟨(u, gs), hmem, rfl⟩, h1.1, hu', ?_⟩
        rw [show cosU alg2 C k g.1 (v, w) = (none, (ansU alg2 C k g.1 (v, w)).map Prod.fst,
          compress sgT g.1.m ((ansU alg2 C k g.1 (v, w)).headD ([], [])).2) from rfl]
        dsimp only
        rw [hcg]
        refine hhead (List.ne_nil_of_mem hmem) _ (g.1.H.mul_mem (g.1.H.inv_mem h1.2) h0.2) ?_
        refine ⟨h1⁻¹ * h0, rfl, ?_⟩
        have hh : h1 * (h1⁻¹ * h0) = h0 := by group
        exact (cosetU_iff ρ (othJ k) k (othL k) ha1 hc1 (h1⁻¹ * h0)).1 (by rw [hh]; exact ⟨hA0, hM0⟩)
  · -- the half order
    have hvd0 : vd ≠ 0 := by
      intro h0
      obtain ⟨m, hm⟩ := hQ
      rw [h0, zero_dotProduct] at hm
      exact hm rfl
    obtain ⟨σ, hσ⟩ : ∃ σ : g.1.H, actX ρ (othJ k) σ vd ≠ vd :=
      not_forall.1 fun hc => hvd0 (noFixedAt (hf.irr _ (othJ_lt k)) h2 hρ vd hc)
    refine GroupIso.W11DeepT.two_mul_imgCard_le hg.ok _ ⟨σ, fun τ hτ he => ?_⟩
    have hτS : τ.1 ∈ S := hgs0.2.2 _ (by rw [← hcg]; exact hτ)
    obtain ⟨τ', hτ', hτa, -⟩ := hτS
    have e1 : τ' = τ := Subtype.ext hτ'
    subst e1
    have e2 := hf.args ρ hρ τ' σ he (othJ k) (othJ_lt k)
    apply hσ
    rw [hA] at hτa
    calc actX ρ (othJ k) σ vd = actX ρ (othJ k) τ' vd :=
          congrArg (fun M => M⁻¹ᵀ *ᵥ vd) e2.symm
      _ = vd := hτa

end GroupIso.W18Unbal
