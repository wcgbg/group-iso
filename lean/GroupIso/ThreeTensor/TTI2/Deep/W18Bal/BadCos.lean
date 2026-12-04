import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadTrans

/-!
# The bad-tuple family: the candidate cosets

The candidate cosets of the bad-tuple family of `tensor:affine-reduction`:
for a source triple `S` of marks of the unpaired argument `i`, one degree-2 comparison of the
observations (`W18Bal.evalB`, by `transport:degree-two-evaluation`) for each of the at most
`p^{3 d_i}` candidate images `S'`; the nonempty answers `u K` are cosets of the common group
`K = Stab_H(S, ε_S(x))`, the stabilizer of the marks and of their contractions modulo the invariant
pairings (`tensor:affine-reduction`), and they cover the transporter ("Every original solution has one
of these images, and after the observation comparison the original affine equation is still
solved in the resulting coset", `tensor:affine-reduction`). In each coset the whole tensor equation is retained
by `(tensor:restricted-call)`.

* `ansB`, `cosB alg2 C I i S`: the nonempty answers and the outcome (the witnesses, with a
  succinct generating set of `K`);
* `cosB_len`: at most `p^{3 d_i}` cosets (`tensor:affine-reduction`);
* `cosB_spec`: on the comparison of Step G7 in the balanced one-pair pattern, the outcome meets
  `W11DeepT.CoreOK` (`|K| ≤ |H|/2` on the original spaces since `K` fixes a mark moved by `H`),
  and its group is exactly `K`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix
open GroupIso.W17Bal
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr pOf compress compress_spec permsOK_of_forall₂
  closure_eq_genGroup)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (sgT sgT_ok)
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (TCore CoreOK two_mul_imgCard_le)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12T (ArgFactorAt)
open GroupIso.W16Jz (pairSp)
open GroupIso.W16Pair (pairB)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-! ### The algorithm -/

/-- The nonempty answers of the comparisons of the observations of the triple `S`, one per
candidate image. -/
noncomputable def ansB (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (I : QTMTInst) (i : ℕ)
    (S : FVec × FVec × FVec) : List (List ℕ × List (List ℕ)) :=
  (triplesI I i).filterMap fun S' => alg2 (evalB C I i S S')

/-- **The candidate cosets of the bad-tuple family** for the source triple `S` (`tensor:affine-reduction`): the witnesses of the nonempty answers, with a succinct generating set of the common
group `K`. -/
noncomputable def cosB (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (I : QTMTInst) (i : ℕ)
    (S : FVec × FVec × FVec) : TCore :=
  (none, (ansB alg2 C I i S).map Prod.fst, compress sgT I.m ((ansB alg2 C I i S).headD ([], [])).2)

/-! ### Counting -/

theorem length_triplesI (I : QTMTInst) (i : ℕ) : (triplesI I i).length ≤ I.field.p ^ (3 * I.d i) := by
  have hm : (allVecs I.field.p (I.d i) I.budget).length ≤ I.field.p ^ I.d i :=
    GroupIso.W14T23.length_allVecs_le _ _ _
  set P := I.field.p ^ I.d i
  unfold triplesI
  rw [List.length_flatMap]
  have : ∀ a ∈ allVecs I.field.p (I.d i) I.budget,
      ((allVecs I.field.p (I.d i) I.budget).flatMap fun b =>
        (allVecs I.field.p (I.d i) I.budget).map fun c => (a, b, c)).length ≤ P * P := by
    intro a _
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ P ?_).trans ?_
    · intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map]; exact hm
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hm
  refine (List.sum_le_length_nsmul _ (P * P) ?_).trans ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact this a ha
  · rw [List.length_map, smul_eq_mul, show 3 * I.d i = I.d i + I.d i + I.d i by ring, pow_add,
      pow_add]
    exact Nat.mul_le_mul_right _ hm |>.trans (le_of_eq (by ring))

/-- **At most `p^{3 d_i}` candidate cosets** (`tensor:affine-reduction`). -/
theorem cosB_len (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (I : QTMTInst) (i : ℕ)
    (S : FVec × FVec × FVec) : (cosB alg2 C I i S).2.1.length ≤ I.field.p ^ (3 * I.d i) := by
  show ((ansB alg2 C I i S).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (List.length_filterMap_le _ _).trans (length_triplesI I i)

theorem triplesI_complete {I : QTMTInst} {i : ℕ} [Fact I.field.p.Prime]
    (hb : I.field.p ^ I.d i ≤ I.budget) (v : Fin 3 → Fin (I.d i) → ZMod I.field.p) :
    ∃ S ∈ triplesI I i, GroupIso.W14T23.decTr I.field.p (I.d i) S = v := by
  obtain ⟨a, ha, e0⟩ := allVecs_complete hb (v 0)
  obtain ⟨b, hb', e1⟩ := allVecs_complete hb (v 1)
  obtain ⟨c, hc, e2⟩ := allVecs_complete hb (v 2)
  refine ⟨(a, b, c), List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb', List.mem_map.2
    ⟨c, hc, rfl⟩⟩⟩, funext fun k => ?_⟩
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-! ### Correctness -/

/-- `ρ_i(h⁻¹) = ρ_i(h)⁻¹`. -/
theorem rho_inv {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (A : G →* Matrix (Fin n) (Fin n) K) (h : G) : A h⁻¹ = (A h)⁻¹ :=
  (Matrix.inv_eq_left_inv (GroupIso.W16Jz.inv_mul_hom A h)).symm

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hi hirr hpo hS

omit hS in
/-- **Every solution maps the observations of a triple to those of its image** (`tensor:affine-reduction`: "Pairing translations map into those relations"). -/
theorem mapB_sol {ch : g.1.H → Fin g.1.D → ZMod g.1.field.p} (h : g.1.H)
    (hc : ch h ∈ jSpan C g)
    (hT : g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + ch h =
      decVec (decFp g.1.field.p) g.1.D g.1.y) (v : Fin 3 → Fin (g.1.d i) → ZMod g.1.field.p) :
    MapB (Dh C g ρ) ρ i h v (fun k => (ρ i h)⁻¹ᵀ *ᵥ v k)
      (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) (v k))
      (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y))
        ((ρ i h)⁻¹ᵀ *ᵥ v k)) := by
  have hJ := (mem_jSpan_iff hg hC hρ hirr hi hpo (ch h)).1 hc
  intro k
  refine ⟨rfl, ?_⟩
  beta_reduce
  rw [← hT, slcN_add, slcN_L hg.shape hi ρ h, con_add, ← rho_inv, con_act]
  rw [show ρ (othJ i) h * con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) (v k) *
      (ρ (othL i) h)ᵀ - (ρ (othJ i) h * con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x))
        (v k) * (ρ (othL i) h)ᵀ + con (slcN g.1.d i (ch h)) ((ρ i h⁻¹)ᵀ *ᵥ v k)) =
      -con (slcN g.1.d i (ch h)) ((ρ i h⁻¹)ᵀ *ᵥ v k) by abel]
  exact Submodule.neg_mem _ (con_mem_pair hJ _)

/-- **The candidate cosets of the bad-tuple family are a correct outcome, and their group is the
stabilizer of the observations** (`tensor:affine-reduction`), for an algorithm `alg2` of
`transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`, threshold `C₀`). -/
theorem cosB_spec {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    (hcJ : ∀ ρ', g.1.RepOK (decFp g.1.field.p) ρ' → ∀ ch, g.1.CocycleOK (decFp g.1.field.p) ρ' ch →
      ∀ h, ch h ∈ jSpan C g)
    (hfac : ArgFactorAt R g i) {S : FVec × FVec × FVec}
    (hmove : ∃ k, ∃ σ : g.1.H, (ρ i σ)⁻¹ᵀ *ᵥ GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S k ≠
      GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S k) :
    CoreOK R g (cosB alg2 C g.1 i S) ∧
      ((cosB alg2 C g.1 i S).2.1 ≠ [] → ∀ σ, σ ∈ genGroup g.1.m (cosB alg2 C g.1 i S).2.2 ↔
        σ ∈ g.1.H ∧ ∃ h : g.1.H, h.1 = σ ∧ FixB (Dh C g ρ) ρ i h
          (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S)
          (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x))
            (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S k))) := by
  have hm : g.1.m = R.m := hg.ok.2
  have hb : g.1.field.p ^ g.1.d i ≤ g.1.budget := GroupIso.W4Deep.pd_le_budget hg hi
  have hmL : R.m ≤ R.L := hg.m_le
  set dS := GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S with hdS
  set Tx := slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x) with hTx
  set Ty := slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y) with hTy
  set Cs : Fin 3 → Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p) :=
    fun k => con Tx (dS k) with hCs
  -- the stabilizer of the source
  set St : Set (Equiv.Perm (Fin g.1.m)) :=
    {σ | ∃ h : g.1.H, h.1 = σ ∧ FixB (Dh C g ρ) ρ i h dS Cs} with hSt
  -- the transporters of the comparisons
  set Tw : FVec × FVec × FVec → Set (Equiv.Perm (Fin g.1.m)) := fun S' =>
    {σ | ∃ h : g.1.H, h.1 = σ ∧ MapB (Dh C g ρ) ρ i h dS
      (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S') Cs
      (fun k => con Ty (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S' k))} with hTw
  have hspec : ∀ S', TransOutSpec g.1.H (Tw S') (alg2 (evalB C g.1 i S S')) := by
    intro S'
    have hval := validB hg hC hρ hi hirr hS S S' 0 0 C₀
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2 : Tw S' = (evalB C g.1 i S S').base.Trans
        (decFp (evalB C g.1 i S S').base.field.p) ρ ch := by
      ext σ
      exact (transB_iff hg hC hρ hi hirr hS S S' hch σ).symm
    rw [h2]; exact h1
  -- the group of a nonempty answer is the stabilizer of the source
  have hgrp : ∀ S' u gs, alg2 (evalB C g.1 i S S') = some (u, gs) →
      (∃ u', PermRep g.1.m u u' ∧ u' ∈ g.1.H) ∧
      ∃ gs' : List (Equiv.Perm (Fin g.1.m)), List.Forall₂ (PermRep g.1.m) gs gs' ∧
        (∀ x ∈ gs', x ∈ g.1.H) ∧ ∀ h, h ∈ Subgroup.closure {x | x ∈ gs'} ↔ h ∈ g.1.H ∧ h ∈ St := by
    intro S' u gs he
    have hsp := hspec S'
    rw [he] at hsp
    obtain ⟨u', hu', huH, ⟨h0, rfl, hmap⟩, gs', hgs', hgsH, hcl⟩ := hsp
    refine ⟨⟨_, hu', huH⟩, gs', hgs', hgsH, fun h => ?_⟩
    rw [hcl h]
    constructor
    · rintro ⟨hH, h1, rfl', h2⟩
      refine ⟨hH, ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = h0 * ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset_iffB hS hmap _).1 h2
    · rintro ⟨hH, h1, rfl', h2⟩
      refine ⟨hH, h0 * ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset_iffB hS hmap _).2 h2
  -- the generators of `K`
  have hmemA : ∀ x ∈ ansB alg2 C g.1 i S, ∃ S', alg2 (evalB C g.1 i S S') = some x :=
    fun x hx => by
      obtain ⟨S', -, hw⟩ := List.mem_filterMap.1 hx
      exact ⟨S', hw⟩
  have hgs0 : PermsOK g.1.m ((ansB alg2 C g.1 i S).headD ([], [])).2 ∧
      (∀ l ∈ ((ansB alg2 C g.1 i S).headD ([], [])).2, ∀ σ, PermRep g.1.m l σ → σ ∈ g.1.H) ∧
      ∀ σ ∈ genGroup g.1.m ((ansB alg2 C g.1 i S).headD ([], [])).2, σ ∈ St := by
    rcases hAe : ansB alg2 C g.1 i S with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup g.1.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, fixB_one _ _⟩
    · simp only [List.headD_cons]
      obtain ⟨S', hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', hgsH, hcl⟩ := hgrp S' u gs hw
      refine ⟨permsOK_of_forall₂ hgs', fun l hl σ hσ => ?_, fun σ hσ => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
        have := List.Forall₂.get hgs' hj (hgs'.length_eq ▸ hj)
        exact hgsH _ (List.getElem_mem _) |> fun h => (hσ.unique this) ▸ h
      · rw [← closure_eq_genGroup hgs'] at hσ
        exact ((hcl σ).1 hσ).2
  obtain ⟨hcm, hcg, hcl⟩ := compress_spec sgT_ok hgs0.1
  have hhead : (ansB alg2 C g.1 i S) ≠ [] → ∀ σ, σ ∈ g.1.H → σ ∈ St →
      σ ∈ genGroup g.1.m ((ansB alg2 C g.1 i S).headD ([], [])).2 := by
    intro hne σ hσH hσS
    rcases hAe : ansB alg2 C g.1 i S with _ | ⟨⟨u, gs⟩, A'⟩
    · exact absurd hAe hne
    · simp only [List.headD_cons]
      obtain ⟨S', hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', -, hcl'⟩ := hgrp S' u gs hw
      rw [← closure_eq_genGroup hgs']
      exact (hcl' σ).2 ⟨hσH, hσS⟩
  have hK : ∀ σ ∈ genGroup g.1.m (cosB alg2 C g.1 i S).2.2, σ ∈ St := by
    intro σ hσ
    exact hgs0.2.2 σ (by rw [← hcg]; exact hσ)
  have hKH : ∀ σ ∈ genGroup g.1.m (cosB alg2 C g.1 i S).2.2, σ ∈ g.1.H := by
    intro σ hσ
    obtain ⟨h, rfl, -⟩ := hK σ hσ
    exact h.2
  refine ⟨?_, fun hne σ => ⟨fun hσ => ⟨hKH σ hσ, hK σ hσ⟩, fun ⟨hσH, hσS⟩ => ?_⟩⟩
  rotate_left
  · have hne' : ansB alg2 C g.1 i S ≠ [] := by
      intro h0
      apply hne
      show (ansB alg2 C g.1 i S).map Prod.fst = []
      rw [h0]; rfl
    show σ ∈ genGroup g.1.m (compress sgT g.1.m ((ansB alg2 C g.1 i S).headD ([], [])).2)
    rw [hcg]
    exact hhead hne' σ hσH hσS
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  refine ⟨fun a ha => by simp [cosB] at ha, fun _ => ?_, fun _ => ?_⟩
  · refine ⟨fun u hu => ?_, fun l hl => hgs0.1 l (hcm l hl),
      fun l hl σ hσ => hgs0.2.1 l (hcm l hl) σ hσ, le_trans hcl (Nat.mul_le_mul hmL hmL),
      fun x hx => ?_⟩
    · simp only [cosB, List.mem_map] at hu
      obtain ⟨⟨u', gs⟩, hx, rfl⟩ := hu
      obtain ⟨S', hw⟩ := hmemA _ hx
      exact (hgrp S' _ _ hw).1
    · obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
      obtain ⟨h0, rfl, hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch x).1 hx
      obtain ⟨S', hS'm, hdec⟩ := triplesI_complete hb (fun k => (ρ i h0)⁻¹ᵀ *ᵥ dS k)
      have hmap := mapB_sol hg hC hρ hi hirr hpo h0 (hcJ ρ hρ ch hch h0) hT dS
      have hgT : h0.1 ∈ Tw S' := ⟨h0, rfl, by rw [hdec]; exact hmap⟩
      have hsp := hspec S'
      rcases he : alg2 (evalB C g.1 i S S') with _ | ⟨u, gs⟩
      · rw [he] at hsp
        exact absurd hgT (hsp _ h0.2)
      · have hmem : (u, gs) ∈ ansB alg2 C g.1 i S := List.mem_filterMap.2 ⟨S', hS'm, he⟩
        rw [he] at hsp
        obtain ⟨u', hu', -, ⟨h1', rfl, hmap1⟩, -⟩ := hsp
        refine ⟨u, List.mem_map.2 ⟨(u, gs), hmem, rfl⟩, h1'.1, hu', ?_⟩
        show h1'.1⁻¹ * h0.1 ∈
          genGroup _ (compress sgT _ ((ansB alg2 C g.1 i S).headD ([], [])).2)
        rw [hcg]
        refine hhead (List.ne_nil_of_mem hmem) _ (g.1.H.mul_mem (g.1.H.inv_mem h1'.2) h0.2) ?_
        refine ⟨h1'⁻¹ * h0, rfl, ?_⟩
        have hh : h1' * (h1'⁻¹ * h0) = h0 := by group
        refine (coset_iffB hS hmap1 (h1'⁻¹ * h0)).1 ?_
        rw [hh, hdec]
        exact hmap
  · -- the half order
    obtain ⟨k, σ, hσ⟩ := hmove
    refine two_mul_imgCard_le hg.ok _ ⟨σ, fun τ hτ he => ?_⟩
    obtain ⟨τ', hτ', hτa⟩ := hK τ.1 hτ
    have e1 : τ' = τ := Subtype.ext hτ'
    subst e1
    have e2 := hfac ρ hρ τ' σ he
    apply hσ
    calc (ρ i σ)⁻¹ᵀ *ᵥ dS k = (ρ i τ')⁻¹ᵀ *ᵥ dS k := congrArg (fun M => M⁻¹ᵀ *ᵥ dS k) e2.symm
      _ = dS k := (hτa k).1

end Spec

end GroupIso.W18Bal
