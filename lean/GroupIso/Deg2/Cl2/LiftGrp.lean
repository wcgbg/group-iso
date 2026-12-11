import GroupIso.Deg2.Cl2.LiftVecs

/-!
# The lift from `D` to `H`: the vector group

For the lift of the answer of Steps C3–C4 from `D` to `H` (`family:derived-filter-construction`): the group `H`
acts on the `p^a` vectors of `V_0 ⊕ ⋯ ⊕ V_{t-1}` through `κ : H → D` (`psiV`), and its listed
generators act by `gensV` (`gensV_rep`); this gives the permutation group `grpV J`, on which
`Cited.sims71_membership` gives straight-line programs in the generators of `H`.

* `gensHJ`: the listed generators of `H` as elements of `H`;
* `psiV = vA ∘ κ`; `gensV_rep`, `gensHJ_map_psiV`, `grpV_valid`;
* `kap_surj`: every element of `D` is `κ(h)`; `vA_mem_grpV`: `D` acts through `grpV J`.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.ModAlg Matrix

noncomputable section

/-- The listed generators of `D` acting on the vectors. -/
def gensV (J : QTMTInst) : List (List ℕ) :=
  (List.range J.gens.length).map fun j => vecPermK J.field.p (dimSum J.dims) J.budget (bdGen J j)

/-- `D` acting on the vectors, as a permutation group. -/
abbrev grpV (J : QTMTInst) : PermGrp := ⟨nVec J, gensV J⟩

variable {J : QTMTInst}

theorem permRep_decPerm'' {m : ℕ} {l : List ℕ} (h : ∃ σ, PermRep m l σ) :
    PermRep m l (decPerm m l) := by
  obtain ⟨σ, hσ⟩ := h
  rw [decPerm_eq hσ]; exact hσ

/-- The listed generators of `H`, as elements of `H`. -/
def gensHJ (hP : PermsOK J.m J.gens) : List J.H :=
  J.gens.attach.map fun l =>
    ⟨decPerm J.m l.1, mem_genGroup_of_permRep l.2 (permRep_decPerm'' (hP l.1 l.2))⟩

theorem gensHJ_map (hP : PermsOK J.m J.gens) :
    (gensHJ hP).map J.H.subtype = J.gens.map (decPerm J.m) := by
  conv_rhs => rw [← List.attach_map_subtype_val J.gens, List.map_map]
  rw [gensHJ, List.map_map]
  rfl

theorem eval_gensHJ (hP : PermsOK J.m J.gens) (P : SLP) :
    (P.eval (gensHJ hP)).map J.H.subtype = P.eval (J.gens.map (decPerm J.m)) := by
  rw [← SLP.eval_map, gensHJ_map]

variable [Fact J.field.p.Prime] (hb : J.field.p ^ dimSum J.dims ≤ J.budget)
  {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ)

/-- `H` acting on the vectors through `κ`. -/
def psiV : J.H →* Equiv.Perm (Fin (nVec J)) :=
  (vA hb).comp ((toRR J).grp.subtype.comp (kap J hρ))

variable {k : ℕ} (hv : J.ValidOver (decFp J.field.p) k)
include hb hρ hv

/-- The listed generators of the vector group represent the images of the generators of `H`. -/
theorem gensV_rep {j : ℕ} (hj : j < J.gens.length) {σ : Equiv.Perm (Fin J.m)}
    (hσ : PermRep J.m (J.gens.getD j []) σ) (hσH : σ ∈ J.H) :
    PermRep (nVec J) ((gensV J).getD j []) (psiV hb hρ ⟨σ, hσH⟩) := by
  rw [gensV, getD_map_range _ _ hj]
  refine vecPermK_rep hb ?_
  rw [decMat_bdGen hv hρ hj hσ hσH, bdHom_eq_bdA J hρ]
  rfl

theorem grpV_valid : (grpV J).Valid := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have hj' := List.mem_range.1 hj
  obtain ⟨σ, hσ, hσH⟩ := exists_gen hv hj'
  have := gensV_rep hb hρ hv hj' hσ hσH
  rw [gensV, getD_map_range _ _ hj'] at this
  exact ⟨_, this⟩

theorem gensHJ_map_psiV :
    (gensHJ hv.perms).map (psiV hb hρ) = (gensV J).map (decPerm (nVec J)) := by
  refine List.ext_getElem (by simp [gensHJ, gensV]) fun j h1 h2 => ?_
  have hj : j < J.gens.length := by simpa [gensHJ] using h1
  rw [List.getElem_map, List.getElem_map]
  have hσ : PermRep J.m (J.gens.getD j []) (decPerm J.m J.gens[j]) := by
    rw [List.getD_eq_getElem _ _ hj]
    exact permRep_decPerm'' (hv.perms _ (List.getElem_mem hj))
  have hrep := gensV_rep hb hρ hv hj hσ
    (mem_genGroup_of_permRep (List.getElem_mem hj) (by rwa [List.getD_eq_getElem _ _ hj] at hσ))
  rw [List.getD_eq_getElem _ _ (by simpa [gensV] using hj)] at hrep
  rw [decPerm_eq hrep]
  congr 1
  apply Subtype.ext
  simp [gensHJ]

omit hb in
/-- **Every element of `D` is `κ(h)`.** -/
theorem kap_surj {g : (toRR J).Amb} (hg : g ∈ (toRR J).grp) :
    ∃ h : J.H, ((kap J hρ h : (toRR J).grp) : (toRR J).Amb) = g := by
  have hle : (toRR J).grp ≤ ((toRR J).grp.subtype.comp (kap J hρ)).range := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x ⟨j, hj, hx⟩
    have hj' : j < J.gens.length := by
      have : j < J.reps.length := hj
      rwa [hv.reps_len] at this
    obtain ⟨σ, hσ, hσH⟩ := exists_gen hv hj'
    refine ⟨⟨σ, hσH⟩, ?_⟩
    funext i
    apply Units.ext
    change ρ i ⟨σ, hσH⟩ = _
    rw [hx i]
    rw [List.getD_eq_getElem _ _ hj'] at hσ
    refine (hρ i i.2 j hj' σ hσ).trans ?_
    rw [getD_map_lt _ _ _ [] (by rw [hv.reps_len]; exact hj')]
    rfl
  obtain ⟨h, hh⟩ := hle hg
  exact ⟨h, hh⟩

/-- **`H` acts through the vector group.** -/
theorem psiV_range_le : (psiV hb hρ).range ≤ (grpV J).G := by
  set S : Set (Equiv.Perm (Fin J.m)) := {σ | ∃ l ∈ J.gens, PermRep J.m l σ}
  have htop : Subgroup.closure (((↑) : J.H → Equiv.Perm (Fin J.m)) ⁻¹' S) = ⊤ :=
    Subgroup.closure_closure_coe_preimage (k := S)
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨h, ⟨l, hl, hlh⟩, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have hσ : PermRep J.m (J.gens.getD j []) h.1 := by rwa [List.getD_eq_getElem _ _ hj]
  have hrep := gensV_rep hb hρ hv hj hσ h.2
  have hj' : j < (gensV J).length := by simpa [gensV] using hj
  rw [List.getD_eq_getElem _ _ hj'] at hrep
  exact mem_genGroup_of_permRep (List.getElem_mem hj') hrep

/-- **`D` acts through the vector group.** -/
theorem vA_mem_grpV {g : (toRR J).Amb} (hg : g ∈ (toRR J).grp) : vA hb g ∈ (grpV J).G := by
  obtain ⟨h, rfl⟩ := kap_surj hρ hv hg
  exact psiV_range_le hb hρ hv ⟨h, rfl⟩

end

end GroupIso.Deg2.W3Cl
