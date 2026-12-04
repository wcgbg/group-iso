import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.Inst

/-!
# The instance restricted to a Sylow subgroup: the semantics

`group:restriction-sylow-subgroup`. For an instance `J` of `group:cohomology-problem` with table
group `Q`, a subgroup `P` of `Q` listed by `S`, and listed matrices `rho` of its elements, the
semantic objects of the restricted instance `J' = sylowResI J S rho` are the restrictions of those
of `J` along the inclusion `ι : P → Q` (`ιS`):

* `rhoS`: the representations `ρ_k ∘ ι`; `betaS`: the restricted automorphisms `β_g|_P`, when
  every `β_g` maps `P` onto itself; `resL`: the restriction of cochains `f ↦ f ∘ ι^j`.
* `delta_res`, `act_res`: restriction commutes with the coboundary and with the action of `Γ`.
* `decCochain_resC`: the restricted lists decode to the restricted cochains.
* `trivial_res`, `Nsp_res`, `Psp_res`: restriction maps the trivial cochains, the numerator and
  the denominator of `J` into those of `J'`; `span_res`: the listed cochains of `J'` span the
  restrictions of the span of those of `J`.
* `actionsOK_res`, `cocycleOK_res`: the restricted action data and translations are valid for `J'`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg5

open GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.GroupIsoSec.CohomAlg3 Matrix

/-! ### Coboundaries along a homomorphism -/

section Comp

variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V]

theorem contractNth_comp {n : ℕ} (ψ : H →* G) (k : Fin (n + 1)) (q : Fin (n + 1) → H) :
    (fun t => ψ (Fin.contractNth k (· * ·) q t)) =
      Fin.contractNth k (· * ·) (fun t => ψ (q t)) := by
  funext t
  simp only [Fin.contractNth]
  split_ifs <;> simp [map_mul]

/-- **The coboundary commutes with restriction** along a homomorphism `ψ : H → G`. -/
theorem cobdry_comp (L : G → V →+ V) (ψ : H →* G) {j : ℕ} (f : (Fin j → G) → V) :
    cobdry (fun h => L (ψ h)) (fun q => f fun t => ψ (q t)) =
      fun q => cobdry L f fun t => ψ (q t) := by
  funext q
  simp only [cobdry]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contractNth_comp]

end Comp

/-! ### The restricted action data -/

section Res

variable {J : CohomTransInst} {S : List ℕ} {rho : List (List FMat)}
  (hQ : IsGroupTable J.base.Q) {P : letI := hQ.group; Subgroup (TableGroup J.base.Q)}
  (hPS : letI := hQ.group; ∀ q : TableGroup J.base.Q, q ∈ P ↔ q.1 ∈ S)
  (hT' : IsGroupTable (sylowResI J S rho).base.Q)

set_option quotPrecheck false in
local notation "J'" => sylowResI J S rho

/-- The inclusion of the table group of `J'` into that of `J`. -/
noncomputable def ιS : (letI := hT'.group; letI := hQ.group;
    TableGroup (sylowResI J S rho).base.Q →* TableGroup J.base.Q) :=
  letI := hQ.group
  incl (T := J.base.Q) (fun _ _ => rfl) hPS hT'

theorem ιS_val (x : TableGroup (sylowResI J S rho).base.Q) :
    (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' x).1 =
      (subL J.base.Q.length S)[x.1]'(lt_of_lt_of_eq x.2 (length_subTable _ _)) := rfl

theorem ιS_mem (x : TableGroup (sylowResI J S rho).base.Q) :
    (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' x ∈ P) := by
  let _ := hQ.group
  exact incl_mem (T := J.base.Q) (fun _ _ => rfl) hPS hT' x

theorem ιS_injective : (letI := hT'.group; letI := hQ.group;
    Function.Injective (ιS hQ hPS hT')) := by
  let _ := hQ.group
  exact incl_injective (T := J.base.Q) (fun _ _ => rfl) hPS hT'

theorem exists_ιS {q : TableGroup J.base.Q} (hq : letI := hQ.group; q ∈ P) :
    ∃ x, (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' x) = q := by
  let _ := hQ.group
  exact exists_incl (T := J.base.Q) (fun _ _ => rfl) hPS hT' hq

/-- The restriction of a cochain of any degree. -/
noncomputable def resF {i : ℕ} (F : (Fin i → TableGroup J.base.Q) → J.Vec) :
    (Fin i → TableGroup (sylowResI J S rho).base.Q) → J.Vec :=
  letI := hT'.group; letI := hQ.group
  fun q => F fun t => ιS hQ hPS hT' (q t)

/-- **The restriction of cochains**, as a linear map. -/
noncomputable def resL : J.Cochain hQ →ₗ[ZMod J.base.p] (sylowResI J S rho).Cochain hT' :=
  letI := hT'.group; letI := hQ.group
  LinearMap.funLeft (ZMod J.base.p) J.Vec
    fun (q : Fin J.j → TableGroup (sylowResI J S rho).base.Q) t => ιS hQ hPS hT' (q t)

theorem resL_apply (F : J.Cochain hQ) : resL hQ hPS hT' F = resF hQ hPS hT' F := rfl

variable (ρ : (k : ℕ) → (letI := hQ.group; TableGroup J.base.Q →*
    Matrix (Fin (J.d k)) (Fin (J.d k)) (ZMod J.base.p)))

/-- The restricted representations `ρ_k ∘ ι`. -/
noncomputable def rhoS : (k : ℕ) → (letI := hT'.group; TableGroup (sylowResI J S rho).base.Q →*
    Matrix (Fin ((sylowResI J S rho).d k)) (Fin ((sylowResI J S rho).d k))
      (ZMod (sylowResI J S rho).base.p)) :=
  letI := hT'.group; letI := hQ.group
  fun k => (ρ k).comp (ιS hQ hPS hT')

theorem LQ_res (x : TableGroup (sylowResI J S rho).base.Q) :
    (sylowResI J S rho).LQ hT' (rhoS hQ hPS hT' ρ) x =
      J.LQ hQ ρ (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' x) := rfl

/-- **The coboundary commutes with restriction.** -/
theorem delta_res {i : ℕ} (F : (Fin i → TableGroup J.base.Q) → J.Vec) :
    (sylowResI J S rho).δ hT' (rhoS hQ hPS hT' ρ) (resF hQ hPS hT' F) =
      resF hQ hPS hT' (J.δ hQ ρ F) := by
  let _ := hT'.group
  let _ := hQ.group
  exact cobdry_comp (fun q => (Matrix.toLin' (J.LQ hQ ρ q)).toAddMonoidHom) (ιS hQ hPS hT') F

theorem isCocycle_res {F : J.Cochain hQ} (hF : J.IsCocycle hQ ρ F) :
    (sylowResI J S rho).IsCocycle hT' (rhoS hQ hPS hT' ρ) (resL hQ hPS hT' F) := by
  refine ⟨fun q => hF.1 _, fun q => ?_⟩
  rw [resL_apply, delta_res]
  exact hF.2 _

/-- **Restriction maps trivial cochains to trivial cochains.** -/
theorem trivial_res : J.Trivial hQ ρ ≤
    ((sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ)).comap (resL hQ hPS hT') := by
  let _ := hT'.group
  let _ := hQ.group
  rw [CohomTransInst.Trivial, Submodule.span_le]
  rintro f (⟨i, e, u, hu, hf⟩ | hf)
  · refine Submodule.subset_span (Or.inl ⟨i, e, resF hQ hPS hT' u, fun q => hu _, fun q => ?_⟩)
    rw [delta_res]
    show f _ = _
    rw [hf]
    rfl
  · exact Submodule.subset_span (Or.inr fun q => hf _)

/-- **The restricted lists decode to the restricted cochains.** -/
theorem decCochain_resC (hj : J.j = 1 ∨ J.j = 2) (f : List FVec) :
    (sylowResI J S rho).decCochain hT' (resC J.base.Q.length (subL J.base.Q.length S) J.j f) =
      resL hQ hPS hT' (J.decCochain hQ f) := by
  let _ := hT'.group
  let _ := hQ.group
  funext q
  show decVec (decFp J.base.p) J.D ((resC J.base.Q.length (subL J.base.Q.length S) J.j f).getD
      (cochainIndex (sylowResI J S rho).base.Q.length q) []) =
    decVec (decFp J.base.p) J.D
      (f.getD (cochainIndex J.base.Q.length (fun t => ιS hQ hPS hT' (q t))) [])
  rw [getD_resC (fun x hx => (mem_subL.1 hx).1) hj (length_subTable _ _) f q]
  rfl

/-- The listed cochains of `J'` span the restrictions of the span of those of `J`. -/
theorem span_res (hj : J.j = 1 ∨ J.j = 2) (l : List (List FVec)) :
    Submodule.span (ZMod J.base.p)
        {f | ∃ g ∈ l.map (resC J.base.Q.length (subL J.base.Q.length S) J.j),
          (sylowResI J S rho).decCochain hT' g = f} =
      (Submodule.span (ZMod J.base.p) {f | ∃ g ∈ l, J.decCochain hQ g = f}).map
        (resL hQ hPS hT') := by
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, (decCochain_resC hQ hPS hT' hj g).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, decCochain_resC hQ hPS hT' hj g⟩

/-- **Restriction maps the numerator of `J` into that of `J'`.** -/
theorem Nsp_res (hj : J.j = 1 ∨ J.j = 2) : J.Nsp hQ ρ ≤
    ((sylowResI J S rho).Nsp hT' (rhoS hQ hPS hT' ρ)).comap (resL hQ hPS hT') := by
  refine sup_le ?_ ((trivial_res hQ hPS hT' ρ).trans (Submodule.comap_mono le_sup_right))
  rw [← Submodule.map_le_iff_le_comap, ← span_res hQ hPS hT' hj]
  exact le_sup_left

/-- **Restriction maps the denominator of `J` into that of `J'`.** -/
theorem Psp_res (hj : J.j = 1 ∨ J.j = 2) : J.Psp hQ ρ ≤
    ((sylowResI J S rho).Psp hT' (rhoS hQ hPS hT' ρ)).comap (resL hQ hPS hT') := by
  refine sup_le ?_ ((trivial_res hQ hPS hT' ρ).trans (Submodule.comap_mono le_sup_right))
  rw [← Submodule.map_le_iff_le_comap, ← span_res hQ hPS hT' hj]
  exact le_sup_left

theorem decCochain_getD_map (hj : J.j = 1 ∨ J.j = 2) (l : List (List FVec)) (r : ℕ) :
    (sylowResI J S rho).decCochain hT'
        ((l.map (resC J.base.Q.length (subL J.base.Q.length S) J.j)).getD r []) =
      resL hQ hPS hT' (J.decCochain hQ (l.getD r [])) := by
  by_cases hr : r < l.length
  · rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
      List.getD_eq_getElem _ _ hr]
    exact decCochain_resC hQ hPS hT' hj _
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega),
      List.getD_eq_default _ _ (by omega)]
    rfl

variable {ρ}

/-- The listed matrices `rho` are those of the elements of `S`. -/
def RhoOK (J : CohomTransInst) (S : List ℕ) (rho : List (List FMat))
    (hQ : IsGroupTable J.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup J.base.Q →*
      Matrix (Fin (J.d k)) (Fin (J.d k)) (ZMod J.base.p))) : Prop :=
  rho.length = (subL J.base.Q.length S).length ∧
    ∀ (r : ℕ) (hr : r < (subL J.base.Q.length S).length), ∀ k < J.dims.length,
      decMat (decFp J.base.p) (J.d k) (J.d k) ((rho.getD r []).getD k []) =
        (letI := hQ.group; ρ k ⟨(subL J.base.Q.length S)[r], subL_lt _ hr⟩)

variable {α : (k : ℕ) → J.base.Γ →* Matrix (Fin (J.d k)) (Fin (J.d k)) (ZMod J.base.p)}
  {β : J.base.Γ →* TableAut hQ} (hβ : ∀ g, StabList J hQ S (β g))

/-- The restricted automorphisms `β_g|_S`. -/
noncomputable def betaS : (sylowResI J S rho).base.Γ →* TableAut hT' :=
  letI := hQ.group
  resHom (T := J.base.Q) (fun _ _ => rfl) hPS hT' β (fun g q => by rw [hPS, hPS]; exact hβ g q)

theorem ιS_betaS (g : J.base.Γ) (x : TableGroup (sylowResI J S rho).base.Q) :
    (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' (betaS hQ hPS hT' hβ g x)) =
      β g (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' x) := by
  let _ := hQ.group
  exact incl_resAut (T := J.base.Q) (fun _ _ => rfl) hPS hT' (β g)
    (fun q => by rw [hPS, hPS]; exact hβ g q) x

theorem ιS_betaS_inv (g : J.base.Γ) (x : TableGroup (sylowResI J S rho).base.Q) :
    (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' ((betaS hQ hPS hT' hβ g)⁻¹ x)) =
      (β g)⁻¹ (letI := hT'.group; letI := hQ.group; ιS hQ hPS hT' x) := by
  let _ := hQ.group
  exact incl_resAut_inv (T := J.base.Q) (fun _ _ => rfl) hPS hT' (β g)
    (fun q => by rw [hPS, hPS]; exact hβ g q) x

/-- **Restriction commutes with the action of `Γ`.** -/
theorem act_res (g : J.base.Γ) (F : J.Cochain hQ) :
    (sylowResI J S rho).act hT' α (betaS hQ hPS hT' hβ) g (resL hQ hPS hT' F) =
      resL hQ hPS hT' (J.act hQ α β g F) := by
  funext q
  simp only [CohomTransInst.act, resL_apply, resF]
  congr 2
  funext t
  exact ιS_betaS_inv hQ hPS hT' hβ g (q t)

variable (hJ : J.Valid)
include hJ

/-- **The restricted action data are valid for `J'`.** -/
theorem actionsOK_res (hA : J.ActionsOK hQ ρ α β) (hrho : RhoOK J S rho hQ ρ) :
    (sylowResI J S rho).ActionsOK hT' (rhoS hQ hPS hT' ρ) α (betaS hQ hPS hT' hβ) := by
  let _ := hT'.group
  let _ := hQ.group
  refine ⟨fun k hk r hr h => ?_, hA.2.1, fun r hr σ hσ => ?_, fun k g x => ?_⟩
  · have hr' : r < (subL J.base.Q.length S).length := by simpa using hr
    have hq : (sylowResI J S rho).base.qgens[r] = r := List.getElem_range _
    have hx : (⟨(sylowResI J S rho).base.qgens[r], h⟩ :
        TableGroup (sylowResI J S rho).base.Q) = ⟨r, lt_of_lt_of_eq hr'
          (length_subTable _ _).symm⟩ := Fin.ext hq
    rw [hx]
    have hval := hrho.2 r hr' k hk
    show ρ k (ιS hQ hPS hT' _) = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hrho.1]; exact hr'), List.getElem_map,
      ← List.getD_eq_getElem _ _ (by rw [hrho.1]; exact hr')]
    refine Eq.trans ?_ hval.symm
    congr 1
  · have hlen : r < J.base.βgens.length := by rw [hJ.base.beta_len]; exact hr
    have hb := hA.2.2.1 r hr σ hσ
    show CayleyTable.Represents ((sylowResI J S rho).base.βgens.getD r []) _
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hlen] at hb
    exact represents_resPerm (T := J.base.Q) (fun _ _ => rfl) hPS hT' _
      (fun q => by rw [hPS, hPS]; exact hβ _ q) hb
  · show α k g * ρ k (ιS hQ hPS hT' x) = ρ k (ιS hQ hPS hT' (betaS hQ hPS hT' hβ g x)) * α k g
    refine (hA.2.2.2 k g (ιS hQ hPS hT' x)).trans ?_
    congr 2
    exact (ιS_betaS hQ hPS hT' hβ g x).symm

/-- **The restricted translations are valid for `J'`.** -/
theorem cocycleOK_res {ch : J.base.Γ → J.Cochain hQ} (hch : J.CocycleOK hQ ρ α β ch) :
    (sylowResI J S rho).CocycleOK hT' (rhoS hQ hPS hT' ρ) α (betaS hQ hPS hT' hβ)
      (fun g => resL hQ hPS hT' (ch g)) := by
  have hj := hJ.degree_mem
  refine ⟨fun g => Nsp_res hQ hPS hT' ρ hj (hch.1 g), fun (g h : J.base.Γ) => ?_,
    fun r hr σ hσ => ?_⟩
  · have := Psp_res hQ hPS hT' ρ hj (hch.2.1 g h)
    rw [Submodule.mem_comap, map_sub, map_add, ← act_res hQ hPS hT' hβ] at this
    exact this
  · show resL hQ hPS hT' (ch _) - (sylowResI J S rho).decCochain hT'
      ((J.c.map (resC J.base.Q.length (subL J.base.Q.length S) J.j)).getD r []) ∈ _
    rw [decCochain_getD_map hQ hPS hT' hj, ← map_sub]
    exact Psp_res hQ hPS hT' ρ hj (hch.2.2 r hr σ hσ)

end Res

end GroupIso.GroupIsoSec.CohomAlg5
