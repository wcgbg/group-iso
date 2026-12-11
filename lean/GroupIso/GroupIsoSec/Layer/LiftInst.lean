import GroupIso.GroupIsoSec.Layer.LiftSem

/-!
# The lifting step: helpers for the instances

`group:main`: the group `Γ = Aut(Q)` acting on `Q`, given by the generators of the quotient
coset, and the well-formedness of the listed matrices.

* `autPerms hD`: the automorphisms of a table group, as permutations of its elements;
  `autOfPerm` turns a group of such permutations back into automorphisms.
* `genGroup_le_autPerms`, `genGroup_eq_autPerms`: the generators of an isomorphism coset generate
  the automorphisms.
* `thetaL_wf`: the matrices `thetaL` are well formed.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec

/-! ### Related lists -/

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => exact absurd ha List.not_mem_nil
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => exact absurd hb List.not_mem_nil
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-! ### Automorphisms as permutations -/

section AutPerms

variable {D : CayleyTable} (hD : IsGroupTable D)

/-- The automorphisms of the table group, as permutations of its elements. -/
noncomputable def autPerms : Subgroup (Equiv.Perm (Fin D.length)) :=
  letI := hD.group; (MulAut.toPerm (M := TableGroup D)).range

theorem toPerm_injective :
    letI := hD.group; Function.Injective (MulAut.toPerm (M := TableGroup D)) := by
  let _ := hD.group
  intro σ τ h
  exact MulEquiv.ext fun x => congrArg (fun e : Equiv.Perm (TableGroup D) => e x) h

/-- A group of automorphism permutations, as automorphisms. -/
noncomputable def autOfPerm {Γ : Subgroup (Equiv.Perm (Fin D.length))} (h : Γ ≤ autPerms hD) :
    Γ →* TableAut hD :=
  letI := hD.group
  (MonoidHom.ofInjective (toPerm_injective hD)).symm.toMonoidHom.comp
    (Subgroup.inclusion h)

theorem autOfPerm_apply {Γ : Subgroup (Equiv.Perm (Fin D.length))} (h : Γ ≤ autPerms hD) (σ : Γ)
    (x : TableGroup D) : (letI := hD.group; autOfPerm hD h σ x) = σ.1 x := by
  let _ := hD.group
  set τ := autOfPerm hD h σ
  have e : MonoidHom.ofInjective (toPerm_injective hD) τ = Subgroup.inclusion h σ :=
    MulEquiv.apply_symm_apply _ _
  have e2 := congrArg (fun y => (y.1 : Equiv.Perm (TableGroup D)) x) e
  simp only [MonoidHom.ofInjective_apply] at e2
  exact e2

variable {hD}

theorem permRep_of_represents {l : List ℕ} {σ : TableAut hD}
    (h : Represents (n := D.length) (m := D.length) l σ) :
    PermRep D.length l (letI := hD.group; MulAut.toPerm (M := TableGroup D) σ) := h

variable {gens : List (List ℕ)} {auts : List (TableAut hD)}

theorem permsOK_of_forall₂
    (h : List.Forall₂ (fun (l : List ℕ) (σ : TableAut hD) =>
      Represents (n := D.length) (m := D.length) l σ) gens auts) : PermsOK D.length gens := by
  intro l hl
  obtain ⟨σ, -, hσ⟩ := forall₂_exists_left h hl
  exact ⟨_, permRep_of_represents hσ⟩

theorem mem_genGroup_set_iff
    (h : List.Forall₂ (fun (l : List ℕ) (σ : TableAut hD) =>
      Represents (n := D.length) (m := D.length) l σ) gens auts) (τ : Equiv.Perm (Fin D.length)) :
    (∃ l ∈ gens, PermRep D.length l τ) ↔
      ∃ σ ∈ auts, (letI := hD.group; MulAut.toPerm (M := TableGroup D) σ) = τ := by
  constructor
  · rintro ⟨l, hl, hτ⟩
    obtain ⟨σ, hσm, hσ⟩ := forall₂_exists_left h hl
    exact ⟨σ, hσm, (permRep_of_represents hσ).unique hτ⟩
  · rintro ⟨σ, hσm, rfl⟩
    obtain ⟨l, hl, hσ⟩ := forall₂_exists_right h hσm
    exact ⟨l, hl, permRep_of_represents hσ⟩

theorem genGroup_eq_map
    (h : List.Forall₂ (fun (l : List ℕ) (σ : TableAut hD) =>
      Represents (n := D.length) (m := D.length) l σ) gens auts) :
    genGroup D.length gens =
      (letI := hD.group; (Subgroup.closure {σ | σ ∈ auts}).map (MulAut.toPerm (M := TableGroup D))) := by
  let _ := hD.group
  rw [MonoidHom.map_closure, genGroup]
  congr 1
  ext τ
  rw [Set.mem_ofPred_eq, mem_genGroup_set_iff h]
  exact Iff.rfl

theorem genGroup_le_autPerms
    (h : List.Forall₂ (fun (l : List ℕ) (σ : TableAut hD) =>
      Represents (n := D.length) (m := D.length) l σ) gens auts) :
    genGroup D.length gens ≤ autPerms hD := by
  let _ := hD.group
  rw [genGroup_eq_map h]
  exact Subgroup.map_le_range _ _

theorem genGroup_eq_autPerms
    (h : List.Forall₂ (fun (l : List ℕ) (σ : TableAut hD) =>
      Represents (n := D.length) (m := D.length) l σ) gens auts)
    (hgen : letI := hD.group; Subgroup.closure {σ | σ ∈ auts} = ⊤) :
    genGroup D.length gens = autPerms hD := by
  let _ := hD.group
  rw [genGroup_eq_map h, hgen, ← MonoidHom.range_eq_map]
  rfl

end AutPerms

/-! ### Well-formed matrices -/

theorem velt_natV_lt {p a : ℕ} (hp : 0 < p) (l : List ℕ) (i : ℕ) :
    GroupIsoSec.ModAlg.velt (natV p a l) i < p := by
  unfold GroupIsoSec.ModAlg.velt natV FpLA.toFVec
  rw [List.map_map]
  by_cases hi : i < a
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [Nat.mod_lt _ hp]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    simpa using hp

theorem thE_lt (T : CayleyTable) (hp : 0 < primeL T) (q i j : ℕ) : thE T q i j < primeL T := by
  unfold thE crdV
  exact velt_natV_lt hp _ _

theorem thetaL_wf (T : CayleyTable) (hp : 0 < primeL T) (q : ℕ) :
    WellFormedMat (primeL T) 1 (basisL T).length (basisL T).length (thetaL T q) := by
  refine ⟨by simp [thetaL], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact thE_lt T hp q i j⟩

theorem toFVec_mod_wf {p a : ℕ} (hp : 0 < p) (g : ℕ → ℕ) :
    WellFormedVec p 1 a (FpLA.toFVec ((List.range a).map fun i => g i % p)) := by
  refine ⟨by simp [FpLA.toFVec], fun e he => ?_⟩
  simp only [FpLA.toFVec, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at he
  obtain ⟨i, -, rfl⟩ := he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact Nat.mod_lt _ hp⟩

theorem natV_wf {p a : ℕ} (hp : 0 < p) (l : List ℕ) : WellFormedVec p 1 a (natV p a l) :=
  toFVec_mod_wf hp _

theorem fixV_wf {p a : ℕ} (hp : 0 < p) (v : FVec) : WellFormedVec p 1 a (fixV p a v) :=
  toFVec_mod_wf hp _

theorem chunkV_wf {p a : ℕ} (hp : 0 < p) (v : FVec) (t : ℕ) :
    WellFormedVec p 1 a (chunkV p a v t) :=
  toFVec_mod_wf hp _

theorem fV_wf (T : CayleyTable) (hp : 0 < primeL T) (q r : ℕ) :
    WellFormedVec (primeL T) 1 (basisL T).length (fV T q r) :=
  natV_wf hp _

end GroupIso.Layer
