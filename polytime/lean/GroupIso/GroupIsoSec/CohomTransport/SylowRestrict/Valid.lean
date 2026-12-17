import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.Transfer

/-!
# The instance restricted to a Sylow subgroup: validity and answers

`group:restriction-sylow-subgroup`. For a valid instance `J` of `group:cohomology-problem`, a list
`S` of the elements of a Sylow `p`-subgroup of its table group that every `β_g` maps onto itself,
and listed matrices `rho` of the elements of `S`:

* `sylowResI_valid`: the restricted instance `J' = sylowResI J S rho` is valid;
* `sylowResI_isPGroup`: its table group is a `p`-group;
* `sylowResI_spec`: every complete answer of `J'` is a complete answer of `J`;
* `rhoL_ok`: the matrices computed along straight-line programs (`rhoL`) are correct.
-/

namespace GroupIso.GroupIsoSec.CohomAlg5

open GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.GroupIsoSec.CohomAlg3 Matrix

/-! ### The action of `Γ` on the trivial cochains -/

section Act

variable {I : CohomTransInst} {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

variable (hQ α β) in
/-- The action of `g ∈ Γ` on cochains, as a linear map. -/
noncomputable def actLin (g : I.base.Γ) : I.Cochain hQ →ₗ[ZMod I.base.p] I.Cochain hQ where
  toFun := I.act hQ α β g
  map_add' := act_add hQ g
  map_smul' c f := by
    funext q
    simp [CohomTransInst.act, Matrix.mulVec_smul]

/-- **The action preserves the trivial cochains**, for any instance whose coefficient subspaces
are invariant under `Γ` (`group:problem-and-main-results`). -/
theorem act_trivial_of (hp : I.base.p.Prime) (hA : I.ActionsOK hQ ρ α β)
    (hN : ∀ g v, v ∈ I.NBsp → I.LΓ α g *ᵥ v ∈ I.NBsp)
    (hP : ∀ g v, v ∈ I.PBsp → I.LΓ α g *ᵥ v ∈ I.PBsp) (g : I.base.Γ) {f : I.Cochain hQ}
    (hf : f ∈ I.Trivial hQ ρ) : I.act hQ α β g f ∈ I.Trivial hQ ρ := by
  let _ := hQ.group
  have key : I.Trivial hQ ρ ≤ (I.Trivial hQ ρ).comap (actLin hQ α β g) := by
    rw [CohomTransInst.Trivial, Submodule.span_le]
    rintro f (⟨i, e, u, hu, hf⟩ | hf)
    · refine Submodule.subset_span (Or.inl ⟨i, e,
        fun q => I.LΓ α g *ᵥ u fun t => (β g)⁻¹ (q t), fun q => hN g _ (hu _), fun q => ?_⟩)
      have h := cobdry_equivariant (fun q => (Matrix.toLin' (I.LQ hQ ρ q)).toAddMonoidHom)
        (Matrix.toLin' (I.LΓ α g)).toAddMonoidHom ((β g)⁻¹ : TableAut hQ).toMonoidHom
        (fun q v => by
          simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, MulEquiv.coe_toMonoidHom,
            Matrix.mulVec_mulVec]
          rw [LΓ_mul_LQ hQ hp hA g q]) u
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply,
        MulEquiv.coe_toMonoidHom] at h
      show I.LΓ α g *ᵥ f (fun t => (β g)⁻¹ (q t)) = _
      rw [hf]
      simp only [CohomTransInst.δ]
      rw [h]
    · exact Submodule.subset_span (Or.inr fun q => hP g _ (hf _))
  exact key hf

end Act

/-! ### Validity -/

section Valid

variable {J : CohomTransInst} {S : List ℕ} {rho : List (List FMat)}

/-- The listed cochains of the restricted instance are restrictions. -/
theorem mem_lists_res {f : List FVec}
    (hf : f ∈ (sylowResI J S rho).N ++ (sylowResI J S rho).P ++ (sylowResI J S rho).c ++
      [(sylowResI J S rho).x, (sylowResI J S rho).y]) :
    ∃ f₀ ∈ J.N ++ J.P ++ J.c ++ [J.x, J.y],
      f = resC J.base.Q.length (subL J.base.Q.length S) J.j f₀ := by
  have e : (sylowResI J S rho).N ++ (sylowResI J S rho).P ++ (sylowResI J S rho).c ++
      [(sylowResI J S rho).x, (sylowResI J S rho).y] =
      (J.N ++ J.P ++ J.c ++ [J.x, J.y]).map
        (resC J.base.Q.length (subL J.base.Q.length S) J.j) := by
    simp [List.map_append]
  rw [e, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact ⟨f₀, hf₀, rfl⟩

variable (hJ : J.Valid) (hSyl : ∀ hQ : IsGroupTable J.base.Q, IsSylowList J hQ S)
include hJ hSyl

/-- **The restricted instance is valid.** -/
theorem sylowResI_valid
    (hstab : ∀ (hQ : IsGroupTable J.base.Q) ρ α β, J.ActionsOK hQ ρ α β →
      ∀ g, StabList J hQ S (β g))
    (hrho : ∀ (hQ : IsGroupTable J.base.Q) ρ α β, J.ActionsOK hQ ρ α β → RhoOK J S rho hQ ρ) :
    (sylowResI J S rho).Valid := by
  have hQ := hJ.base.table
  let _ := hQ.group
  have hj := hJ.degree_mem
  obtain ⟨P₀, hP₀⟩ := hSyl hQ
  have hPS : ∀ q : TableGroup J.base.Q, q ∈ (P₀ : Subgroup (TableGroup J.base.Q)) ↔ q.1 ∈ S :=
    hP₀
  have hT' : IsGroupTable (sylowResI J S rho).base.Q :=
    subTable_isGroupTable (T := J.base.Q) (fun _ _ => rfl) hPS
  obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hJ.actions
  have hβ := hstab hQ ρ₀ α₀ β₀ hA₀
  have hA' := actionsOK_res hQ hPS hT' hβ hJ hA₀ (hrho hQ ρ₀ α₀ β₀ hA₀)
  have hgens' : (sylowResI J S rho).base.QGensOK hT' := by
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [List.mem_range] at hq
      exact lt_of_lt_of_eq hq (length_subTable _ _).symm
    · let _ := hT'.group
      rw [eq_top_iff]
      intro x _
      refine Subgroup.subset_closure ?_
      show x.1 ∈ List.range _
      rw [List.mem_range]
      exact lt_of_lt_of_eq x.2 (length_subTable _ _)
  have hsub := hJ.subquotient ρ₀ α₀ β₀ hA₀
  have hcoeff := hJ.coeff.2 ρ₀ α₀ β₀ hA₀
  have hNB : ∀ (g : J.base.Γ) v, v ∈ J.NBsp → J.LΓ α₀ g *ᵥ v ∈ J.NBsp := fun g v hv =>
    (mulVec_mem_of_coeff hJ hA₀ g).1 hv
  have hPB : ∀ (g : J.base.Γ) v, v ∈ J.PBsp → J.LΓ α₀ g *ᵥ v ∈ J.PBsp := fun g v hv =>
    (mulVec_mem_of_coeff hJ hA₀ g).2 hv
  have hspanN := span_res (rho := rho) hQ hPS hT' hj J.N
  have hspanP := span_res (rho := rho) hQ hPS hT' hj J.P
  have hN' : (sylowResI J S rho).Nsp hT' (rhoS hQ hPS hT' ρ₀) =
      (Submodule.span (ZMod J.base.p) {f | ∃ g ∈ J.N, J.decCochain hQ g = f}).map
        (resL hQ hPS hT') ⊔ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ₀) := by
    rw [← hspanN]
    rfl
  have hP' : (sylowResI J S rho).Psp hT' (rhoS hQ hPS hT' ρ₀) =
      (Submodule.span (ZMod J.base.p) {f | ∃ g ∈ J.P, J.decCochain hQ g = f}).map
        (resL hQ hPS hT') ⊔ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ₀) := by
    rw [← hspanP]
    rfl
  have hTriv : ∀ (g : J.base.Γ) {f}, f ∈ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ₀) →
      (sylowResI J S rho).act hT' α₀ (betaS hQ hPS hT' hβ) g f ∈
        (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ₀) := fun g f hf =>
    act_trivial_of (I := sylowResI J S rho) hJ.base.prime hA' hNB hPB g hf
  refine
    { base :=
        { prime := hJ.base.prime
          table := hT'
          gens := hgens'
          perms := hJ.base.perms
          beta_len := by simp [hJ.base.beta_len]
          beta := ⟨_, hA'.2.2.1⟩ }
      degree_mem := hJ.degree_mem
      factors := hJ.factors
      degree := hJ.degree
      single := hJ.single
      actions := ⟨_, _, _, hA'⟩
      wf := hJ.wf
      cochains_wf := fun f hf => ?_
      coeff := ⟨hJ.coeff.1, fun ρ' α' β' hA'' => ?_⟩
      subquotient := fun ρ' α' β' hA'' => ?_
      budget := hJ.budget }
  · obtain ⟨f₀, hf₀, rfl⟩ := mem_lists_res hf
    have hw := hJ.cochains_wf f₀ hf₀
    have hL : ∀ x ∈ subL J.base.Q.length S, x < J.base.Q.length := fun x hx => (mem_subL.1 hx).1
    refine ⟨?_, fun v hv => hw.2 v (mem_resC hL hj hw.1 hv)⟩
    rw [length_resC, resLen_eq hj]
    show _ = (subTable _ _).length ^ J.j
    rw [length_subTable]
  · obtain ⟨h1, h2, h3⟩ := actionsOK_unique hgens' hA'' hA'
    subst h1 h2 h3
    exact ⟨fun q => hcoeff.1 _, fun g => hcoeff.2 g⟩
  · obtain ⟨h1, h2, h3⟩ := actionsOK_unique hgens' hA'' hA'
    subst h1 h2 h3
    obtain ⟨ch₀, hch₀⟩ := hsub.2.2.2.2.1
    refine ⟨fun f hf => ?_, ?_, fun g f hf => ?_, fun g f hf => ?_,
      ⟨_, cocycleOK_res hQ hPS hT' hβ hJ hch₀⟩, ?_, ?_⟩
    · obtain ⟨f₀, hf₀, rfl⟩ := mem_lists_res hf
      rw [decCochain_resC hQ hPS hT' hj]
      exact isCocycle_res hQ hPS hT' ρ₀ (hsub.1 f₀ hf₀)
    · rw [hP']
      refine sup_le ?_ ?_
      · rw [Submodule.map_le_iff_le_comap]
        intro f hf
        exact Nsp_res hQ hPS hT' ρ₀ hj (hsub.2.1 (Submodule.mem_sup_left hf))
      · exact le_sup_right
    · have key : (Submodule.span (ZMod J.base.p) {f | ∃ g ∈ J.N, J.decCochain hQ g = f}).map
            (resL hQ hPS hT') ⊔ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ₀) ≤
          ((sylowResI J S rho).Nsp hT' (rhoS hQ hPS hT' ρ₀)).comap
            (actLin hT' α' (betaS hQ hPS hT' hβ) g) := by
        refine sup_le ?_ fun t ht => Submodule.mem_sup_right (hTriv g ht)
        rw [Submodule.map_le_iff_le_comap]
        intro a ha
        show (sylowResI J S rho).act hT' α' (betaS hQ hPS hT' hβ) g (resL hQ hPS hT' a) ∈
          (sylowResI J S rho).Nsp hT' (rhoS hQ hPS hT' ρ₀)
        rw [act_res (α := α') hQ hPS hT' hβ g a]
        exact Nsp_res hQ hPS hT' ρ₀ hj (hsub.2.2.1 g a (Submodule.mem_sup_left ha))
      rw [hN'] at hf
      exact key hf
    · have key : (Submodule.span (ZMod J.base.p) {f | ∃ g ∈ J.P, J.decCochain hQ g = f}).map
            (resL hQ hPS hT') ⊔ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ₀) ≤
          ((sylowResI J S rho).Psp hT' (rhoS hQ hPS hT' ρ₀)).comap
            (actLin hT' α' (betaS hQ hPS hT' hβ) g) := by
        refine sup_le ?_ fun t ht => Submodule.mem_sup_right (hTriv g ht)
        rw [Submodule.map_le_iff_le_comap]
        intro a ha
        show (sylowResI J S rho).act hT' α' (betaS hQ hPS hT' hβ) g (resL hQ hPS hT' a) ∈
          (sylowResI J S rho).Psp hT' (rhoS hQ hPS hT' ρ₀)
        rw [act_res (α := α') hQ hPS hT' hβ g a]
        exact Psp_res hQ hPS hT' ρ₀ hj (hsub.2.2.2.1 g a (Submodule.mem_sup_left ha))
      rw [hP'] at hf
      exact key hf
    · show (sylowResI J S rho).decCochain hT'
        (resC J.base.Q.length (subL J.base.Q.length S) J.j J.x) ∈ _
      rw [decCochain_resC hQ hPS hT' hj]
      exact Nsp_res hQ hPS hT' ρ₀ hj hsub.2.2.2.2.2.1
    · show (sylowResI J S rho).decCochain hT'
        (resC J.base.Q.length (subL J.base.Q.length S) J.j J.y) ∈ _
      rw [decCochain_resC hQ hPS hT' hj]
      exact Nsp_res hQ hPS hT' ρ₀ hj hsub.2.2.2.2.2.2

omit hJ in
/-- **The table group of the restricted instance is a `p`-group.** -/
theorem sylowResI_isPGroup (hp : J.base.p.Prime) (hQ : IsGroupTable J.base.Q) :
    (sylowResI J S rho).IsPGroup := by
  let _ := hQ.group
  have : Fact J.base.p.Prime := ⟨hp⟩
  obtain ⟨P₀, hP₀⟩ := hSyl hQ
  have hPS : ∀ q : TableGroup J.base.Q, q ∈ (P₀ : Subgroup (TableGroup J.base.Q)) ↔ q.1 ∈ S :=
    hP₀
  refine ⟨(Nat.card (TableGroup J.base.Q)).factorization J.base.p, ?_⟩
  show (subTable J.base.Q (subL J.base.Q.length S)).length = _
  rw [length_subTable_eq (T := J.base.Q) hPS, Sylow.card_eq_multiplicity]

/-- **Every complete answer of the restricted instance is a complete answer of `J`**
(`group:restriction-sylow-subgroup`). -/
theorem sylowResI_spec
    (hstab : ∀ (hQ : IsGroupTable J.base.Q) ρ α β, J.ActionsOK hQ ρ α β →
      ∀ g, StabList J hQ S (β g))
    (hrho : ∀ (hQ : IsGroupTable J.base.Q) ρ α β, J.ActionsOK hQ ρ α β → RhoOK J S rho hQ ρ)
    (out : TransOut) (hout : (sylowResI J S rho).Spec out) : J.Spec out := by
  intro hQ ρ α β hA ch hch
  let _ := hQ.group
  have : Fact J.base.p.Prime := ⟨hJ.base.prime⟩
  obtain ⟨P₀, hP₀⟩ := hSyl hQ
  have hPS : ∀ q : TableGroup J.base.Q, q ∈ (P₀ : Subgroup (TableGroup J.base.Q)) ↔ q.1 ∈ S :=
    hP₀
  have hT' : IsGroupTable (sylowResI J S rho).base.Q :=
    subTable_isGroupTable (T := J.base.Q) (fun _ _ => rfl) hPS
  have hidx : (P₀ : Subgroup (TableGroup J.base.Q)).index.Coprime J.base.p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hJ.base.prime).2 P₀.not_dvd_index)
  have hβ := hstab hQ ρ α β hA
  have hA' := actionsOK_res hQ hPS hT' hβ hJ hA (hrho hQ ρ α β hA)
  have hch' := cocycleOK_res hQ hPS hT' hβ hJ hch
  have h := hout hT' _ _ _ hA' _ hch'
  rw [trans_res hJ hA hidx hch] at h
  exact h

end Valid

/-! ### The matrices along straight-line programs -/

/-- **The matrices `rhoL` are those of the elements of `S`**, for a correct membership
algorithm. -/
theorem rhoL_ok {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    {J : CohomTransInst} (hJ : J.Valid) (S : List ℕ) {hQ : IsGroupTable J.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup J.base.Q →*
      Matrix (Fin (J.d k)) (Fin (J.d k)) (ZMod J.base.p))}
    {α : (k : ℕ) → J.base.Γ →* Matrix (Fin (J.d k)) (Fin (J.d k)) (ZMod J.base.p)}
    {β : J.base.Γ →* TableAut hQ} (hA : J.ActionsOK hQ ρ α β) :
    RhoOK J S (rhoL memb J S) hQ ρ := by
  refine ⟨List.length_map _, fun r hr k hk => ?_⟩
  have e : (rhoL memb J S).getD r [] = (rhoOf memb J (subL J.base.Q.length S)[r]).1 := by
    rw [rhoL, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
  rw [e]
  exact (rhoOf_rel hmemb hJ hA.1 ⟨(subL J.base.Q.length S)[r], subL_lt _ hr⟩ k).1

end GroupIso.GroupIsoSec.CohomAlg5
