import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Cos

/-!
# The bad-tuple family with at least two pairs: correctness of the candidate cosets

`cosP_spec`: on the comparison of Step G7, for a triple `S` of admissible marks of the argument
`i` one of which is moved by `H`, the candidate cosets `W19Paired.cosP` (`tensor:affine-reduction`)
meet `W11DeepT.CoreOK` (they cover the transporter, and their group fixes a mark moved by `H`, so
it has at most half the order on the original spaces), and their group is exactly the stabilizer
`K` of the marks and of the projected observations modulo the relations (`W19Paired.FixP`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W19Paired

open Matrix
open GroupIso.W17Bal (Ten con slcN kAll n0L eta0 Setting)
open GroupIso.W18Paired (MP pv Adm AdmV dmP dTri Tri pairsI triplesP jSl actV)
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

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hi hirr hS

set_option maxHeartbeats 400000 in
/-- **The candidate cosets of the bad-tuple family are a correct outcome, and their group is the
stabilizer of the marks and of the projected observations** (`tensor:affine-reduction`), for an
algorithm `alg2` of `transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`, threshold `C₀`). -/
theorem cosP_spec {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    (hcJ : ∀ ρ', g.1.RepOK (decFp g.1.field.p) ρ' → ∀ ch, g.1.CocycleOK (decFp g.1.field.p) ρ' ch →
      ∀ h, ch h ∈ jSpan C g)
    (hfac : ArgFactorAt R g i) {S : Tri}
    (hV : AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTri g.1.field.p (g.1.d i) S))
    (hmove : ∃ k, ∃ σ : g.1.H,
      actV (ρ i) σ (dTri g.1.field.p (g.1.d i) S k) ≠ dTri g.1.field.p (g.1.d i) S k) :
    CoreOK R g (cosP alg2 C g.1 i S) ∧
      ((cosP alg2 C g.1 i S).2.1 ≠ [] → ∀ σ, σ ∈ genGroup g.1.m (cosP alg2 C g.1 i S).2.2 ↔
        σ ∈ g.1.H ∧ ∃ h : g.1.H, h.1 = σ ∧
          FixP (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
            (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h
            (dTri g.1.field.p (g.1.d i) S) (obsS C g i g.1.x S)) := by
  have hm : g.1.m = R.m := hg.ok.2
  have hb : g.1.field.p ^ g.1.d i ≤ g.1.budget := GroupIso.W4Deep.pd_le_budget hg hi
  have hmL : R.m ≤ R.L := hg.m_le
  have hJl := jl_inv hg hC hρ hi hirr
  have hJj := jj_inv hg hC hρ hi hirr
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
    with hN₀
  set Jl := jSl C g i (othL i)
  set Jj := jSl C g i (othJ i)
  set dS := dTri g.1.field.p (g.1.d i) S with hdS
  set Os := obsS C g i g.1.x S
  -- the stabilizer of the source
  set St : Set (Equiv.Perm (Fin g.1.m)) :=
    {σ | ∃ h : g.1.H, h.1 = σ ∧ FixP (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) Jl Jj N₀ h dS Os}
    with hSt
  -- the transporters modulo the relations
  set Tw : Tri → Set (Equiv.Perm (Fin g.1.m)) := fun S' =>
    {σ | ∃ h : g.1.H, h.1 = σ ∧ MapP (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) Jl Jj N₀ h dS
      (dTri g.1.field.p (g.1.d i) S') Os (obsS C g i g.1.y S')} with hTw
  -- the exact transporters
  set Tex : Tri → (FMat × FMat × FMat) → Set (Equiv.Perm (Fin g.1.m)) := fun S' cs =>
    {σ | ∃ h : g.1.H, h.1 = σ ∧
      ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).1 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).1 ∧
        (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).2 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).2 ∧
        ρ (othJ i) h * obsD C g i g.1.x (triK S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsD C g i g.1.y (triK S' k) []} with hTex
  have hspecE : ∀ S' cs, TransOutSpec g.1.H (Tex S' cs) (alg2 (evalP C g.1 i S S' cs)) := by
    intro S' cs
    have hval := validP hg hi (C := C) S S' cs 0 0 C₀
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2 : Tex S' cs = (evalP C g.1 i S S' cs).base.Trans
        (decFp (evalP C g.1 i S S' cs).base.field.p) ρ ch := by
      ext σ
      exact (transP_iff S S' cs hch σ).symm
    rw [h2]; exact h1
  have hspec : ∀ S', TransOutSpec g.1.H (Tw S') (uniP alg2 C g.1 i S S') := by
    intro S'
    have hT : ∀ a ∈ Tw S', ∀ b ∈ Tw S', ∀ c ∈ Tw S', a * b⁻¹ * c ∈ Tw S' := by
      rintro _ ⟨x, rfl, hx⟩ _ ⟨y, rfl, hy⟩ _ ⟨z, rfl, hz⟩
      exact ⟨x * y⁻¹ * z, rfl, mapP_closed hS hJl hJj hV hx hy hz⟩
    have hsub : ∀ cs ∈ kTri C g.1 i, Tex S' cs ⊆ Tw S' ∧
        TransOutSpec g.1.H (Tex S' cs) (alg2 (evalP C g.1 i S S' cs)) := by
      intro cs hcs
      refine ⟨?_, hspecE S' cs⟩
      rintro _ ⟨h, rfl, he⟩
      exact ⟨h, rfl, exact_mapP hg hC hρ hi hirr hS hcs hV h he⟩
    have hcov : ∀ σ ∈ g.1.H, σ ∈ Tw S' → ∃ cs ∈ kTri C g.1 i, σ ∈ Tex S' cs := by
      rintro _ _ ⟨h, rfl, hmap⟩
      obtain ⟨cs, hcs, he⟩ := mapP_exact hg hC hρ hi hirr hS hV h hmap
      exact ⟨cs, hcs, h, rfl, he⟩
    have hu := GroupIso.W16T3b.unionOut_spec (G := g.1.H) (T := Tw S') hT (kTri C g.1 i)
      (fun cs => alg2 (evalP C g.1 i S S' cs)) (Tex S') hsub hcov
    exact hu.1
  -- the group of a nonempty answer is the stabilizer of the source
  have hgrp : ∀ S' u gs, uniP alg2 C g.1 i S S' = some (u, gs) →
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
      exact (mapP_coset hS hJl hJj hV hmap _).1 h2
    · rintro ⟨hH, h1, rfl', h2⟩
      refine ⟨hH, h0 * ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (mapP_coset hS hJl hJj hV hmap _).2 h2
  -- the generators of `K`
  have hmemA : ∀ x ∈ ansP alg2 C g.1 i S, ∃ S', uniP alg2 C g.1 i S S' = some x :=
    fun x hx => by
      obtain ⟨S', -, hw⟩ := List.mem_filterMap.1 hx
      exact ⟨S', hw⟩
  have hfix1 : FixP (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) Jl Jj N₀ 1 dS Os := by
    intro k
    refine ⟨by simp [actV], ?_⟩
    rw [map_one, map_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self]
    exact relP_zero _
  have hgs0 : PermsOK g.1.m ((ansP alg2 C g.1 i S).headD ([], [])).2 ∧
      (∀ l ∈ ((ansP alg2 C g.1 i S).headD ([], [])).2, ∀ σ, PermRep g.1.m l σ → σ ∈ g.1.H) ∧
      ∀ σ ∈ genGroup g.1.m ((ansP alg2 C g.1 i S).headD ([], [])).2, σ ∈ St := by
    rcases hAe : ansP alg2 C g.1 i S with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup g.1.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, hfix1⟩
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
  have hhead : (ansP alg2 C g.1 i S) ≠ [] → ∀ σ, σ ∈ g.1.H → σ ∈ St →
      σ ∈ genGroup g.1.m ((ansP alg2 C g.1 i S).headD ([], [])).2 := by
    intro hne σ hσH hσS
    rcases hAe : ansP alg2 C g.1 i S with _ | ⟨⟨u, gs⟩, A'⟩
    · exact absurd hAe hne
    · simp only [List.headD_cons]
      obtain ⟨S', hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', -, hcl'⟩ := hgrp S' u gs hw
      rw [← closure_eq_genGroup hgs']
      exact (hcl' σ).2 ⟨hσH, hσS⟩
  have hK : ∀ σ ∈ genGroup g.1.m (cosP alg2 C g.1 i S).2.2, σ ∈ St := by
    intro σ hσ
    exact hgs0.2.2 σ (by rw [← hcg]; exact hσ)
  have hKH : ∀ σ ∈ genGroup g.1.m (cosP alg2 C g.1 i S).2.2, σ ∈ g.1.H := by
    intro σ hσ
    obtain ⟨h, rfl, -⟩ := hK σ hσ
    exact h.2
  refine ⟨?_, fun hne σ => ⟨fun hσ => ⟨hKH σ hσ, hK σ hσ⟩, fun ⟨hσH, hσS⟩ => ?_⟩⟩
  rotate_left
  · have hne' : ansP alg2 C g.1 i S ≠ [] := by
      intro h0
      apply hne
      show (ansP alg2 C g.1 i S).map Prod.fst = []
      rw [h0]; rfl
    show σ ∈ genGroup g.1.m (compress sgT g.1.m ((ansP alg2 C g.1 i S).headD ([], [])).2)
    rw [hcg]
    exact hhead hne' σ hσH hσS
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  refine ⟨fun a ha => by simp [cosP] at ha, fun _ => ?_, fun _ => ?_⟩
  · refine ⟨fun u hu => ?_, fun l hl => hgs0.1 l (hcm l hl),
      fun l hl σ hσ => hgs0.2.1 l (hcm l hl) σ hσ, le_trans hcl (Nat.mul_le_mul hmL hmL),
      fun x hx => ?_⟩
    · simp only [cosP, List.mem_map] at hu
      obtain ⟨⟨u', gs⟩, hx, rfl⟩ := hu
      obtain ⟨S', hw⟩ := hmemA _ hx
      exact (hgrp S' _ _ hw).1
    · obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
      obtain ⟨h0, rfl, hT⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch x).1 hx
      obtain ⟨S', hS'm, hdec⟩ := triplesP_complete hb (fun k => actV (ρ i) h0 (dS k))
      have hmap := sol_mapP hg hC hρ hi hirr hS h0 (hcJ ρ hρ ch hch h0) hT hV hdec
      have hgT : h0.1 ∈ Tw S' := ⟨h0, rfl, hmap⟩
      have hsp := hspec S'
      rcases he : uniP alg2 C g.1 i S S' with _ | ⟨u, gs⟩
      · rw [he] at hsp
        exact absurd hgT (hsp _ h0.2)
      · have hmem : (u, gs) ∈ ansP alg2 C g.1 i S := List.mem_filterMap.2 ⟨S', hS'm, he⟩
        rw [he] at hsp
        obtain ⟨u', hu', -, ⟨h1', rfl, hmap1⟩, -⟩ := hsp
        refine ⟨u, List.mem_map.2 ⟨(u, gs), hmem, rfl⟩, h1'.1, hu', ?_⟩
        show h1'.1⁻¹ * h0.1 ∈
          genGroup _ (compress sgT _ ((ansP alg2 C g.1 i S).headD ([], [])).2)
        rw [hcg]
        refine hhead (List.ne_nil_of_mem hmem) _ (g.1.H.mul_mem (g.1.H.inv_mem h1'.2) h0.2) ?_
        refine ⟨h1'⁻¹ * h0, rfl, ?_⟩
        have hh : h1' * (h1'⁻¹ * h0) = h0 := by group
        refine (mapP_coset hS hJl hJj hV hmap1 (h1'⁻¹ * h0)).1 ?_
        rw [hh]
        exact hmap
  · -- the half order
    obtain ⟨k, σ, hσ⟩ := hmove
    refine two_mul_imgCard_le hg.ok _ ⟨σ, fun τ hτ he => ?_⟩
    obtain ⟨τ', hτ', hτa⟩ := hK τ.1 hτ
    have e1 : τ' = τ := Subtype.ext hτ'
    subst e1
    have e2 := hfac ρ hρ τ' σ he
    apply hσ
    have e3 : actV (ρ i) σ (dS k) = actV (ρ i) τ' (dS k) := by
      simp only [actV, rho_invT]
      exact congrArg (fun M => (M⁻¹ᵀ *ᵥ (dS k).1, M⁻¹ᵀ *ᵥ (dS k).2)) e2.symm
    rw [e3]
    exact (hτa k).1

end Spec

end GroupIso.W19Paired
