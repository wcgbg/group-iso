import GroupIso.Deg2.Cl2.LiftPolyTime
import GroupIso.Deg2.W4Cl.Bfs

/-!
# Tuples of matrices in `∏_i GL(V_i)`, and membership in `D`

The operations on listed tuples used by the derived-group filter of the classical solver
(`family:derived-filter-construction`):

* `tmulL p dims u v`: the componentwise product of two listed tuples (`tupRep_tmulL`);
* `invsOfL p dims u` (`Cl2/LiftVecs.lean`): the componentwise inverse (`tupRep_invsOfL`);
* `inDB memb J u`: membership in `D`, decided by constructive membership
  (`Cited.sims71_membership`) in the faithful action of `∏_i GL(V_i)` on the `p^{O(d)}` vectors of
  `V_0 ⊕ ⋯ ⊕ V_{t-1}` (`family:derived-filter-construction`; `inDB_iff`);
* `tupRepOK`: these operations are compatible with `TupRep` (`W4Cl.RepOK`).
-/

namespace GroupIso.W4Cl

open Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.R4b GroupIso.Deg2.W3Cl
  GroupIso.GroupIsoSec.CohomAlg2

/-- The componentwise product of two listed tuples of matrices. -/
def tmulL (p : ℕ) (dims : List ℕ) (u v : List FMat) : List FMat :=
  (List.range dims.length).map fun i => matMulP p (dims.getD i 0) (u.getD i []) (v.getD i [])

/-- **Membership in `D`** of the element listed by a tuple, by constructive membership in the
action on the vectors. -/
noncomputable def inDB (memb : PermGrp × List ℕ → Option SLP) (J : QTMTInst) (u : List FMat) :
    Bool :=
  (memb (grpV J, vecPermK J.field.p (dimSum J.dims) J.budget (bdT J u))).isSome

section Rep

variable {J : QTMTInst} [Fact J.field.p.Prime]

theorem tupRep_tmulL {u v : List FMat} {g h : (toRR J).Amb} (hu : TupRep (toRR J) u g)
    (hv : TupRep (toRR J) v h) : TupRep (toRR J) (tmulL J.field.p J.dims u v) (g * h) := by
  intro i
  rw [tmulL, getD_map_range _ _ i.2, decMat_matMulP, ← hu i, ← hv i]
  rfl

theorem tupRep_invsOfL {u : List FMat} {g : (toRR J).Amb} (hu : TupRep (toRR J) u g) :
    TupRep (toRR J) (invsOfL J.field.p J.dims u) g⁻¹ := by
  intro i
  rw [invsOfL, getD_map_range _ _ i.2]
  have hB : decMat (decFp J.field.p) (J.dims.getD i 0) (J.dims.getD i 0) (u.getD i []) *
      ((g i)⁻¹ : GL _ _).val = 1 := by
    rw [show decMat (decFp J.field.p) (J.dims.getD i 0) (J.dims.getD i 0) (u.getD i []) =
      (g i).val from (hu i).symm]
    exact (g i).mul_inv
  rw [decMat_matInvP _ _ hB, ← show (g i).val =
      decMat (decFp J.field.p) (J.dims.getD i 0) (J.dims.getD i 0) (u.getD i []) from hu i]
  rw [Pi.inv_apply, Matrix.coe_units_inv]

variable (hb : J.field.p ^ dimSum J.dims ≤ J.budget) {ρ : Reps J}
  (hρ : J.RepOK (decFp J.field.p) ρ) {k : ℕ} (hv : J.ValidOver (decFp J.field.p) k)
include hb hρ hv

/-- **The vector group is the image of `D`.** -/
theorem grpV_le_map : (grpV J).G ≤ (toRR J).grp.map (vA hb) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro σ ⟨l, hl, hlσ⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have hj' := List.mem_range.1 hj
  obtain ⟨τ, hτ, hτH⟩ := exists_gen hv hj'
  have hrep := gensV_rep hb hρ hv hj' hτ hτH
  rw [gensV, getD_map_range _ _ hj'] at hrep
  rw [hlσ.unique hrep]
  exact ⟨_, (kap J hρ ⟨τ, hτH⟩).2, rfl⟩

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : Deg2.W3Cl.MembOK memb)
include hmemb

/-- **`inDB` decides membership in `D`.** -/
theorem inDB_iff {u : List FMat} {g : (toRR J).Amb} (hu : TupRep (toRR J) u g) :
    inDB memb J u = true ↔ g ∈ (toRR J).grp := by
  set π := vecPermK J.field.p (dimSum J.dims) J.budget (bdT J u) with hπdef
  have hπ : PermRep (nVec J) π (vA hb g) := vecPermK_bdT hb hu
  have hspec := hmemb (grpV J) π (grpV_valid hb hρ hv) ⟨_, hπ⟩
  unfold inDB
  rw [← hπdef]
  cases hm : memb (grpV J, π) with
  | none =>
    rw [hm] at hspec
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hg
    exact hspec (by rw [decPerm_eq hπ]; exact vA_mem_grpV hb hρ hv hg)
  | some P =>
    rw [hm] at hspec
    simp only [Option.isSome_some, true_iff]
    obtain ⟨-, hs, hrep, heval⟩ := hspec
    cases hrep with
    | cons h1 h2 =>
      cases h2
      have hmem := SLP.eval_mem_closure _ P _ (heval ▸ List.mem_singleton_self _)
      rw [← genGroup_eq_closure_decPerm (grpV_valid hb hρ hv)] at hmem
      rw [h1.unique hπ] at hmem
      obtain ⟨g', hg', he⟩ := grpV_le_map hb hρ hv hmem
      rwa [← vA_injective hb he]

/-- **The listed tuples, their products, inverses and the membership test are compatible.** -/
theorem tupRepOK :
    RepOK (tmulL J.field.p J.dims) (invsOfL J.field.p J.dims) (inDB memb J) (TupRep (toRR J))
      (toRR J).grp where
  mul _ _ _ _ ha hb' := tupRep_tmulL ha hb'
  inv _ _ ha := tupRep_invsOfL ha
  memD _ _ ha := inDB_iff hb hρ hv hmemb ha

end Rep

end GroupIso.W4Cl
