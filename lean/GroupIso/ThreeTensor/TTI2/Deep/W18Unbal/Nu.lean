import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.HrSpec
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.NuBound
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Rank
import GroupIso.ThreeTensor.TTI2.Deep.G7P.Charge

/-!
# The high-rank marked family: the loss in `ν`

The last part of `W17Unbal.high_rank_family`: the charge of the candidate cosets of the
high-rank marked family in the measure `ν` (`W14G7P.NuCharge`), from
`tensor:g7-offdiagonal-progress` (statement of `tensor:g7-offdiagonal-progress`, proof of `tensor:g7-offdiagonal-progress`) for
the compressed observation in `tensor:g7-unbalanced-pairing`, with its
charge (`tensor:g7-image-budget`):

* `cosU_stab`: every element of the group `K` of the cosets fixes the compressed contraction
  `D_{v,w}(T)` of the source (the group of a complete degree-2 answer is the stabilizer of the
  source), so `D_{v,w}(T)` is a `K`-equivariant map from the dual of `V_l` to `V_k`;
* `hr_child`: every child of the plan is a restricted comparison in one of the cosets;
* `pairSp_zero`, `no_pair_iso`: `V_l^*` and `V_k` have different types for `D̂`, since an
  intertwining isomorphism would be a nonzero invariant pairing between `V_k` and `V_l`, contrary
  to the one-pair pattern (`tensor:g7-unbalanced-pairing`);
* `hr_bound`: the bound `2b + 256 ν' ≤ 256 ν` from an equivariant map of rank at least `b/64`
  between occurrences of different types (`nuSel_qT_le_g`, `TTI2/Deep/W18Unbal/NuBound.lean`);
* `hr_nu_charge`: the statement, with the rank of `D_{v,w}(T)` at least the compressed rank
  (`rank_proj_ge`, `TTI2/Deep/W18Unbal/Rank.lean`), itself at least `b/64` by the test `okPair`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt)
open GroupIso.ThreeTensor.TTI (TRoot plQ rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (tCall zeroC)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC minDim)
open GroupIso.W14G7P (nuSel)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (unbalB)
open GroupIso.W17Unbal (hiB)

open Matrix Module
open GroupIso.Deg2.Alg (pOf genGroup_le compress compress_spec closure_eq_genGroup
  permsOK_of_forall₂)
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W11DeepT (qT CoverOK CoreOK)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W14Run (occIdx occMat SameType nu)
open GroupIso.W16Jz (bB pairSp)
open GroupIso.W17Unbal (uIdx etaF qmat qM con othJ_lt othL_lt)
open GroupIso.W5Deep (sgT sgT_ok)

/-- **The group of the cosets of the high-rank marked family fixes the compressed contraction of
the source** (`tensor:g7-unbalanced-pairing`): every element of `⟨gs⟩` for the generators `gs` of
`cosU alg2 C k I (v, w)` is an element `h ∈ H` with `ρ_k(h) D_{v,w}(T) ρ_l(h)^T = D_{v,w}(T)`
(the group of a complete degree-2 answer is the stabilizer of the source). -/
theorem cosU_stab (C₀ : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {I : QTMTInst} (hI : I.ValidFp 3) (hs3 : 3 ≤ I.dims.length) {C k : ℕ} (hk : k < 3)
    [Fact I.field.p.Prime]
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) (vw : FVec × FVec) :
    ∀ σ ∈ genGroup I.m (cosU alg2 C k I vw).2.2, ∃ h : I.H, h.1 = σ ∧
      actY ρ k (othL k) h (partM (p := I.field.p) k I (pairV C k I vw.1 vw.2 I.x)) =
        partM (p := I.field.p) k I (pairV C k I vw.1 vw.2 I.x) := by
  set src := pairV C k I vw.1 vw.2 I.x with hsrc
  set Om := partM (p := I.field.p) k I src with hOm
  set S : Set (Equiv.Perm (Fin I.m)) :=
    {σ | ∃ h : I.H, h.1 = σ ∧ actX ρ (othJ k) h (partA (p := I.field.p) k I src) =
      partA (p := I.field.p) k I src ∧ actY ρ k (othL k) h Om = Om} with hS
  set Tw : FVec × FVec → Set (Equiv.Perm (Fin I.m)) := fun vw' =>
    {σ | ∃ h : I.H, h.1 = σ ∧ actX ρ (othJ k) h (partA (p := I.field.p) k I src) =
        partA (p := I.field.p) k I (pairV C k I vw'.1 vw'.2 I.y) ∧
      actY ρ k (othL k) h Om = partM (p := I.field.p) k I (pairV C k I vw'.1 vw'.2 I.y)} with hTw
  have hspec : ∀ vw', TransOutSpec I.H (Tw vw')
      (alg2 (evalU k I src (pairV C k I vw'.1 vw'.2 I.y))) := by
    intro vw'
    have hval := validU hI hs3 hk
      (wf_pairV (C := C) (Fact.out : I.field.p.Prime).pos rfl vw.1 vw.2 I.x)
      (wf_pairV (C := C) (Fact.out : I.field.p.Prime).pos rfl vw'.1 vw'.2 I.y) 0 0 C₀
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2' : Tw vw' = (evalU k I src (pairV C k I vw'.1 vw'.2 I.y)).base.Trans
        (decFp (evalU k I src (pairV C k I vw'.1 vw'.2 I.y)).base.field.p) ρ ch := by
      ext σ; exact (transU_iff rfl k _ _ hch σ).symm
    rw [h2']; exact h1
  have hgrp : ∀ (vw' : FVec × FVec) u gs,
      alg2 (evalU k I src (pairV C k I vw'.1 vw'.2 I.y)) = some (u, gs) →
      ∃ gs' : List (Equiv.Perm (Fin I.m)), List.Forall₂ (PermRep I.m) gs gs' ∧
        ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} → h ∈ S := by
    intro vw' u gs he
    have hsp := hspec vw'
    rw [he] at hsp
    obtain ⟨u', hu', huH, ⟨h0, rfl, ha0, hc0⟩, gs', hgs', hgsH, hcl⟩ := hsp
    refine ⟨gs', hgs', fun h hh => ?_⟩
    obtain ⟨hH, h1, rfl', h2, h3⟩ := (hcl h).1 hh
    refine ⟨⟨h, hH⟩, rfl, ?_⟩
    have e : h1 = h0 * ⟨h, hH⟩ := Subtype.ext rfl'
    subst e
    exact (cosetU_iff ρ (othJ k) k (othL k) ha0 hc0 _).1 ⟨h2, h3⟩
  have hgs0 : PermsOK I.m ((ansU alg2 C k I vw).headD ([], [])).2 ∧
      ∀ σ ∈ genGroup I.m ((ansU alg2 C k I vw).headD ([], [])).2, σ ∈ S := by
    rcases hAe : ansU alg2 C k I vw with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup I.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, actX_one ρ _ _, actY_one ρ _ _ _⟩
    · simp only [List.headD_cons]
      have hmem : (u, gs) ∈ ansU alg2 C k I vw := by rw [hAe]; exact List.mem_cons_self
      obtain ⟨vw', -, hw⟩ := List.mem_filterMap.1 hmem
      obtain ⟨gs', hgs', hcl⟩ := hgrp vw' u gs hw
      refine ⟨permsOK_of_forall₂ hgs', fun σ hσ => ?_⟩
      rw [← closure_eq_genGroup hgs'] at hσ
      exact hcl σ hσ
  obtain ⟨-, hcg, -⟩ := compress_spec sgT_ok hgs0.1
  intro σ hσ
  have hσ' : σ ∈ genGroup I.m ((ansU alg2 C k I vw).headD ([], [])).2 := by
    rw [← hcg]; exact hσ
  obtain ⟨h, hh, -, hM⟩ := hgs0.2 σ hσ'
  exact ⟨h, hh, hM⟩

/-- **The children of the high-rank marked family**: every child of its plan is a restricted
comparison `qT g gs u` of `g` in one of the cosets `u` of the family of a source pair. -/
theorem hr_child {alg2 : EvalQTMTInst → TransOut} {C : ℕ} {g : CallSt}
    {pl : GroupIso.ThreeTensor.TTI.TPlan} (hpl : (locOf g (hrWith alg2 C g).2).1 = some pl)
    {j : ℕ} (hj : j < pl.1.length) :
    ∃ vw, firstPair C (uIdx C g.1) g.1 g.1.x = some vw ∧
      ∃ u ∈ (cosU alg2 C (uIdx C g.1) g.1 vw).2.1,
        plQ g pl j = qT g (cosU alg2 C (uIdx C g.1) g.1 vw).2.2 u := by
  obtain ⟨h1, h0, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  unfold hrWith hrK at h0 h1 hj ⊢
  rcases e : firstPair C (uIdx C g.1) g.1 g.1.x with _ | vw
  · rw [e] at h0; simp [GroupIso.W15Alt.emptyOut] at h0
  · refine ⟨vw, rfl, ?_⟩
    simp only [e, Option.elim] at hj ⊢
    have hj' : j < (cosU alg2 C (uIdx C g.1) g.1 vw).2.1.length := by
      simpa [GroupIso.W11DeepT.planT] using hj
    exact ⟨_, GroupIso.Deg2.Alg.getD_mem_of_lt hj' [],
      (GroupIso.W11DeepT.planT_getD hj').1⟩

/-- A matrix fixed under `M ↦ A M Bᵀ` intertwines `B'ᵀ` and `A` when `B' B = 1` (as
`W18Nu.stab_conv`). -/
theorem stab_conv' {K : Type*} [CommRing K] {m n : ℕ} {A : Matrix (Fin m) (Fin m) K}
    {B B' : Matrix (Fin n) (Fin n) K} {Cm : Matrix (Fin m) (Fin n) K} (h : A * Cm * Bᵀ = Cm)
    (hB : B' * B = 1) : A * Cm = Cm * B'ᵀ := by
  have h1 : Bᵀ * B'ᵀ = 1 := by rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  calc A * Cm = A * Cm * (Bᵀ * B'ᵀ) := by rw [h1, Matrix.mul_one]
    _ = Cm * B'ᵀ := by rw [← Matrix.mul_assoc, h]

/-- **The invariant pairings of an unpaired pair vanish** (`W16Jz.span_bB`): if the computed
basis of `B_i` is empty, every `D̂`-invariant pairing between `V_{othJ i}` and `V_{othL i}` is
zero. -/
theorem pairSp_zero {R : TRoot} {C : ℕ} {g : CallSt} (hT : GIn R C g) (hC : lcC1 ≤ C)
    [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : GroupIso.W16Pair.pairB C g.1 i = false)
    {N : Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p)}
    (hN : N ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))) : N = 0 := by
  have hsp := (GroupIso.W16Jz.span_bB hT.tinv hC hρ hT.irr i (vmat.symm N)).2
    (by rw [LinearEquiv.apply_symm_apply]; exact hN)
  have hnil : bB C g.1 i = [] := GroupIso.W17Unbal.bSp_nil_of_pairB' hi
  rw [hnil] at hsp
  have h0 : vmat.symm N = 0 := by simpa [spanVecs] using hsp
  have := congrArg vmat h0
  rwa [LinearEquiv.apply_symm_apply, map_zero] at this

/-- **No isomorphism from the dual of `V_l` to `V_k` intertwines `D̂`** when there is no nonzero
invariant pairing between `V_k` and `V_l` (`tensor:g7-unbalanced-pairing`: "a nonzero intertwiner `Y → C`
would give an additional invariant pairing between `Y` and `A_k`"). -/
theorem no_pair_iso {C : ℕ} {g : CallSt} [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    {k l : ℕ} (hdk : 0 < g.1.d k)
    (hpair : ∀ N : Matrix (Fin (g.1.d k)) (Fin (g.1.d l)) (ZMod g.1.field.p),
      N ∈ pairSp (Dh C g ρ) (ρ k) (ρ l) → N = 0) :
    ¬ ∃ e : (Fin (g.1.d l) → ZMod g.1.field.p) ≃ₗ[ZMod g.1.field.p]
        (Fin (g.1.d k) → ZMod g.1.field.p),
      ∀ x ∈ (Dh C g ρ : Set g.1.H), ∀ v, e ((ρ l x⁻¹)ᵀ *ᵥ v) = ρ k x *ᵥ e v := by
  rintro ⟨e, he⟩
  set N := LinearMap.toMatrix' (e : (Fin (g.1.d l) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
    (Fin (g.1.d k) → ZMod g.1.field.p)) with hN
  have hNe : ∀ v, N *ᵥ v = e v := fun v => by
    rw [hN, LinearMap.toMatrix'_mulVec]; rfl
  have hmem : N ∈ pairSp (Dh C g ρ) (ρ k) (ρ l) := by
    intro x hx
    have h1 : N * (ρ l x⁻¹)ᵀ = ρ k x * N := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply,
        Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
        hNe, hNe]
      exact he x hx v
    have h2 : (ρ l x⁻¹)ᵀ * (ρ l x)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
    rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h0 := hpair N hmem
  have hv := hNe (e.symm (Pi.single ⟨0, hdk⟩ 1))
  rw [h0, Matrix.zero_mulVec, LinearEquiv.apply_symm_apply] at hv
  have := congrFun hv ⟨0, hdk⟩
  simp at this

/-- **The bound from an equivariant map of large rank** between two occurrences of different
types (`nuSel_qT_le_g`, `nu_eq_nuSel_g`; `tensor:g7-offdiagonal-progress`, `tensor:g7-unbalanced-pairing`, `tensor:g7-image-budget`:
`2b ≤ 128 ρ ≤ 256 (ν - ν')`; as `W18Nu.t1_bound`). -/
theorem hr_bound {R : TRoot} {C : ℕ} {g : CallSt} (hT : GIn R C g) (hC : lcC1 ≤ C)
    {us gs : List (List ℕ)} (hc : CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us)
    [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {a b : Fin 6} (hab : ¬ SameType C g a b)
    (Cm : Matrix (Fin (g.1.d (occIdx b))) (Fin (g.1.d (occIdx a))) (ZMod (pOf g)))
    (hCm : ∀ h : g.1.H, h.1 ∈ genGroup g.1.m gs → occMat g ρ b h * Cm = Cm * occMat g ρ a h)
    (hrk : minDim g ≤ 64 * Cm.rank) :
    2 * minDim g + 256 * nuSel C (qT g gs u) ≤ 256 * nuSel C g := by
  have h1 := nuSel_qT_le_g hT hC hc hu hρ hab (Matrix.toLin' Cm) fun h hh v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hCm h hh]
  have h2 : finrank (ZMod (pOf g)) (LinearMap.range (Matrix.toLin' Cm)) = Cm.rank := rfl
  have h3 : nu C g = nuSel C g := nu_eq_nuSel_g hT hC
  omega

/-- **The loss in `ν` of the high-rank marked family** (proved;
`tensor:g7-offdiagonal-progress`, statement of `tensor:g7-offdiagonal-progress`, proof of `tensor:g7-offdiagonal-progress`, for
the compressed observation of `tensor:g7-unbalanced-pairing`(iii), proof of `tensor:g7-unbalanced-pairing`; its charge in `tensor:g7-image-budget`).

For `C` large and every algorithm `alg2` of `transport:degree-two-evaluation` (`r = 2`,
`κ = β = 0`, threshold `C₀`), let `f` be a call on which Step G7 runs whose comparison
`g = W9Deep.tCall C f` has nonzero translations, fails both direct tests of
`tensor:affine-direct-exits`, has the unbalanced one-pair pattern (`W16Pair.unbalB`, unpaired
position `k = W17Unbal.uIdx`, paired arguments `X = A_j`, `Y = A_l` of dimension `b`), and both of
whose tensors pass the rank test of the pattern (`W17Unbal.hiB`). Then every restricted
comparison `c` of the plan of the cosets of the high-rank marked family `hrWith alg2 C g` has
`2 b + 256 ν(c) ≤ 256 ν(g)` for the measure `W14G7P.nuSel` (`b = W12G7.minDim g`).

Proof (`tensor:g7-unbalanced-pairing`, `tensor:g7-offdiagonal-progress`). The group of the cosets is the stabilizer `K` of the
source mark `v ∈ X` and of the compressed contraction `D_{v,w}(T) = T(v, -) ∘ P_{v,w} : Y → C = V_k`
(`obsK`, `cosU_stab`), whose rank is at least the compressed rank of `v` (`rank_proj_ge`), at least
`b/64` (the test `okPair`); it is a `K`-equivariant map between the old natural types `Y` and `C`,
which are different: a nonzero `D`-equivariant map `Y → C` would give an invariant pairing between
`V_l` and `V_k`, contrary to the one-pair pattern (`tensor:g7-unbalanced-pairing`). By
`tensor:g7-offdiagonal-progress` (with the subgroup `L` of the complete stabilizer of
`tensor:g7-centralizer-progress`, every new distinct natural type is a composition factor of the
restriction to `L` of the sum `W` of one copy of each old type and required dual, and the image of
the observation is counted in `Σ_S (m_S(W) - 1) dim S`), the sum of the distinct new selected
natural types satisfies `ν' ≤ ν - ρ` (`nuSel_qT_le_g`, the form of `W18Nu.nuSel_qT_le` at the
comparison of Step G7), so `2b ≤ 128 ρ ≤ 256 (ν - ν')`. -/
theorem hr_nu_charge : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (C₀ : ℕ) (alg2 : EvalQTMTInst → TransOut),
    (∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → unbalB C (tCall C f).1 = true →
      hiB C (tCall C f).1 (tCall C f).1.x = true → hiB C (tCall C f).1 (tCall C f).1.y = true →
      ∀ pl, (locOf (tCall C f) (hrWith alg2 C (tCall C f)).2).1 = some pl →
        ∀ j < pl.1.length,
          2 * minDim (tCall C f) + 256 * nuSel C (plQ (tCall C f) pl j) ≤
            256 * nuSel C (tCall C f) := by
  refine ⟨lcC1, fun C hC C₀ alg2 halg R f hf hz hx hexit hun hbx hby pl hpl j hj => ?_⟩
  obtain ⟨vw, hvw, u, hu, hpj⟩ := hr_child hpl hj
  rw [hpj]
  set g := tCall C f with hgdef
  have hT : GIn R C g := gIn_tCall hf
  have hg : TInv R g := hT.tinv
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have : Fact g.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have : Fact f.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hs3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨hk, hun'⟩ := GroupIso.W17Unbal.uIdx_spec hun
  have hok : okPair C (uIdx C g.1) g.1 g.1.x vw = true := List.find?_some hvw
  have hn : 0 < (bB C g.1 (uIdx C g.1)).length := by
    have := GroupIso.W17Unbal.pairB_of_unbalAt hun'
    unfold GroupIso.W16Pair.pairB at this
    simpa [bB] using this
  have hpairF : ∀ i < 3, i ≠ uIdx C g.1 → GroupIso.W16Pair.pairB C g.1 i = false :=
    fun i hi hne => GroupIso.W17Unbal.pairB_false hun hi hne
  have hdk : g.1.d (othJ (uIdx C g.1)) < g.1.d (uIdx C g.1) ∧
      g.1.d (othL (uIdx C g.1)) < g.1.d (uIdx C g.1) := by
    unfold GroupIso.W16Pair.unbalAt at hun'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hun'
    exact ⟨hun'.1.2, hun'.2⟩
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hD := irrOn_all hC hf hρ
  obtain ⟨v, w⟩ := vw
  unfold okPair at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hok
  have hQ : ∃ m, decVec (decFp (pOf g)) (g.1.d (othJ (uIdx C g.1))) v ⬝ᵥ
      (vmat (etaF (p := pOf g) g.1 (uIdx C g.1) (bB C g.1 (uIdx C g.1)) m) *ᵥ
        decVec (decFp (pOf g)) (g.1.d (othL (uIdx C g.1))) w) ≠ 0 :=
    exists_dot_of_row rfl hok.2
  have hcrk := hok.1
  -- `dim X ≥ 2`
  have hpos : 0 < g.1.d (othJ (uIdx C g.1)) := by
    obtain ⟨m, hm⟩ := hQ
    refine Nat.pos_of_ne_zero fun h0 => hm ?_
    have : IsEmpty (Fin (g.1.d (othJ (uIdx C g.1)))) := by rw [h0]; infer_instance
    simp [dotProduct]
  have h2 : 2 ≤ g.1.d (othJ (uIdx C g.1)) :=
    GroupIso.W12Glue.two_le_of_largeCl hg hpos (hT.exit _ (othJ_lt _))
  -- the cosets cover the transporter, and their group fixes the compressed contraction
  have hcore := cosU_ok C₀ halg hC hf hun h2 (vw := (v, w))
    (by unfold okPair; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        exact hok)
  have hc := hcore.cover rfl
  have hstab := cosU_stab C₀ halg hg.ok.1 hs3 hk hρ (C := C) (v, w)
  -- the rank of the compressed contraction
  have hU := qw_unit_call hf.inv hC hρ hf.irr (hD _ (othJ_lt _)) (hD _ (othL_lt _)) hn v w hQ
  have hOm : partM (p := pOf g) (uIdx C g.1) g.1 (pairV C (uIdx C g.1) g.1 v w g.1.x) =
      con g.1.d hk (decVec (decFp (pOf g)) (g.1.d (othJ (uIdx C g.1))) v)
          (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x) *
        (1 - wDec (p := pOf g) (g.1.d (othL (uIdx C g.1))) (bB C g.1 (uIdx C g.1)).length
            (xVs (pOf g) (g.1.d (othJ (uIdx C g.1))) (g.1.d (othL (uIdx C g.1)))
              (bB C g.1 (uIdx C g.1)) w) *
          (qmat (etaF (p := pOf g) g.1 (uIdx C g.1) (bB C g.1 (uIdx C g.1)))
              (decVec (decFp (pOf g)) (g.1.d (othJ (uIdx C g.1))) v) *
            wDec (p := pOf g) (g.1.d (othL (uIdx C g.1))) (bB C g.1 (uIdx C g.1)).length
              (xVs (pOf g) (g.1.d (othJ (uIdx C g.1))) (g.1.d (othL (uIdx C g.1)))
                (bB C g.1 (uIdx C g.1)) w))⁻¹ *
          qmat (etaF (p := pOf g) g.1 (uIdx C g.1) (bB C g.1 (uIdx C g.1)))
            (decVec (decFp (pOf g)) (g.1.d (othJ (uIdx C g.1))) v)) := by
    rw [partM_pairV rfl, GroupIso.W17Unbal.decMat_conM rfl hk,
      decMat_projL _ _ _ _ (by rw [GroupIso.W17Unbal.decMat_qM rfl]; exact hU),
      GroupIso.W17Unbal.decMat_qM rfl]
  have hrank : GroupIso.W17Unbal.crkK C (uIdx C g.1) g.1 g.1.x v ≤
      (partM (p := pOf g) (uIdx C g.1) g.1 (pairV C (uIdx C g.1) g.1 v w g.1.x)).rank := by
    unfold GroupIso.W17Unbal.crkK
    rw [FpLA.rank_eq, FpLA.rank_eq, GroupIso.W17Unbal.decMat_penM rfl hk,
      GroupIso.W17Unbal.decMat_qM rfl, hOm]
    exact rank_proj_ge _ _ _ (fun r c => by simp) (fun r c => by simp) _
  have hrk : minDim g ≤ 64 *
      (partM (p := pOf g) (uIdx C g.1) g.1 (pairV C (uIdx C g.1) g.1 v w g.1.x)).rank := by
    have hmin : minDim g ≤ g.1.d (othJ (uIdx C g.1)) := by
      unfold minDim
      generalize uIdx C g.1 = k at hk
      interval_cases k <;> simp [othJ]
    omega
  -- the three positions of the unpaired argument
  clear hOm hrank hcore hpj hvw hok hcrk hQ hU hpl hj hD hbx hby hexit hx hz hpos h2 hn
  generalize hkdef : uIdx C g.1 = k at *
  interval_cases k
  · -- `k = 0`: `Y = A_2`, the occurrence `5` (the dual of `V_2`), and `C = V_0`
    have hab : ¬ SameType C g 5 0 :=
      notSame_of_g hT hC hρ (Dh C g ρ : Set g.1.H) (Dh_triv_g hT hC hρ) fun ⟨e, he⟩ =>
        no_pair_iso (k := 0) (l := 2) (by omega)
          (fun N hN => pairSp_zero hT hC hρ (i := 1) (hpairF 1 (by norm_num) (by omega)) hN)
          ⟨e, fun x hx v => he x hx v⟩
    refine hr_bound hT hC hc hu hρ (a := 5) (b := 0) hab _ (fun h hh => ?_) hrk
    obtain ⟨h', he, hM⟩ := hstab h.1 hh
    rw [show h' = h from Subtype.ext he] at hM
    exact stab_conv' hM (by
      show (ρ 2) h⁻¹ * (ρ 2) h = 1
      rw [← map_mul, inv_mul_cancel, map_one])
  · -- `k = 1`: `Y = A_2`, the occurrence `5`, and `C = V_1`
    have hab : ¬ SameType C g 5 1 :=
      notSame_of_g hT hC hρ (Dh C g ρ : Set g.1.H) (Dh_triv_g hT hC hρ) fun ⟨e, he⟩ =>
        no_pair_iso (k := 1) (l := 2) (by omega)
          (fun N hN => pairSp_zero hT hC hρ (i := 0) (hpairF 0 (by norm_num) (by omega)) hN)
          ⟨e, fun x hx v => he x hx v⟩
    refine hr_bound hT hC hc hu hρ (a := 5) (b := 1) hab _ (fun h hh => ?_) hrk
    obtain ⟨h', he, hM⟩ := hstab h.1 hh
    rw [show h' = h from Subtype.ext he] at hM
    exact stab_conv' hM (by
      show (ρ 2) h⁻¹ * (ρ 2) h = 1
      rw [← map_mul, inv_mul_cancel, map_one])
  · -- `k = 2`: `Y = A_1`, the occurrence `4` (the dual of `V_1`), and `C = V_2`
    have hab : ¬ SameType C g 4 2 :=
      notSame_of_g hT hC hρ (Dh C g ρ : Set g.1.H) (Dh_triv_g hT hC hρ) fun ⟨e, he⟩ =>
        no_pair_iso (k := 2) (l := 1) (by omega)
          (fun N hN => by
            have := pairSp_zero hT hC hρ (i := 0) (hpairF 0 (by norm_num) (by omega))
              (GroupIso.W16Jz.transpose_mem hN)
            exact Matrix.transpose_eq_zero.1 this)
          ⟨e, fun x hx v => he x hx v⟩
    refine hr_bound hT hC hc hu hρ (a := 4) (b := 2) hab _ (fun h hh => ?_) hrk
    obtain ⟨h', he, hM⟩ := hstab h.1 hh
    rw [show h' = h from Subtype.ext he] at hM
    exact stab_conv' hM (by
      show (ρ 1) h⁻¹ * (ρ 1) h = 1
      rw [← map_mul, inv_mul_cancel, map_one])

end GroupIso.W18Unbal
