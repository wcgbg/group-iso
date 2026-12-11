import GroupIso.Deg2.Cl2.LiftGrp
import GroupIso.Deg2.Cl2.LiftSLP
import GroupIso.GroupIsoSec.ModuleTransport.Twist

/-!
# The lift from `D` to `H`: the algorithm

`family:derived-filter-construction` ("Constructive membership in `D` expresses these elements as words in its
input generators before the cocycle is evaluated") and `family:derived-filter-construction` ("Store the quotient map and
generators of the full central kernel"). From an answer in `D` (`MatOut`), compute the answer in
`H` with a straight-line program in the generators of `H`:

* `liftE memb J u`: for a tuple `u` of matrices in `D`, constructive membership
  (`Cited.sims71_membership`) of its action on the vectors in the vector group `grpV J` gives a
  straight-line program in the generators of `H` (`grpV J` has one generator for each generator of
  `H`), evaluated on the generators of `H` (`permOps.evalL`): an element `h` with `κ(h) = u`
  (`liftE_spec`);
* `kerGens pws J` (`Deg2/R4b/KerGens.lean`): generators of the kernel of `κ`
  (`Cited.sims71_pointwiseStabilizer`);
* `slpH memb J l`: a straight-line program for an element `l` of `H` (constructive membership in
  `H`), concatenated over the answer (`catN`);
* `liftAlg memb pws`: the lifted witness, the lifted generators and the kernel generators.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.ModAlg Matrix

/-! ### The algorithm -/

/-- The lift of a tuple of `D` to `H`, by constructive membership in the vector group. -/
def liftE (memb : PermGrp × List ℕ → Option SLP) (J : QTMTInst) (u : List FMat) : List ℕ :=
  (permOps.evalL J.m J.gens ((memb (grpV J,
    vecPermK J.field.p (dimSum J.dims) J.budget (bdT J u))).getD ⟨[], []⟩)).headD []

/-- A straight-line program for an element of `H`, by constructive membership in `H`. -/
def slpH (memb : PermGrp × List ℕ → Option SLP) (J : QTMTInst) (l : List ℕ) : SLP :=
  (memb (⟨J.m, J.gens⟩, l)).getD ⟨[], []⟩

/-- The lifted answer: the lifted witness, and the lifted generators with the kernel generators. -/
def liftOut (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (J : QTMTInst) (wg : List FMat × List (List FMat)) : List ℕ × List (List ℕ) :=
  (liftE memb J wg.1, wg.2.map (liftE memb J) ++ kerGens pws J)

/-- **The lift of an answer in `D` to `H`**, with one straight-line program in the generators of
`H` computing the witness and the generators. -/
def liftAlg (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (z : QTMTInst × MatOut) : TransOut × SLP :=
  (z.2.map (liftOut memb pws z.1),
    catN ((((z.2.map (liftOut memb pws z.1)).map fun o => o.1 :: o.2).getD []).map
      (slpH memb z.1)))

/-! ### Correctness -/

/-- The membership algorithm is correct (`Cited.sims71_membership`). -/
def MembOK (memb : PermGrp × List ℕ → Option SLP) : Prop :=
  ∀ (I : PermGrp) (σ : List ℕ), I.Valid → (∃ τ, PermRep I.m σ τ) → I.MembSpec σ (memb (I, σ))

noncomputable section

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
  {J : QTMTInst} [Fact J.field.p.Prime] (hb : J.field.p ^ dimSum J.dims ≤ J.budget)
  {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) {k : ℕ} (hv : J.ValidOver (decFp J.field.p) k)
include hmemb hb hv

/-- **The lift of a tuple**: for a listed tuple `u` of an element `g` of `D`, `liftE` lists an
element `h ∈ H` with `κ(h) = g`. -/
theorem liftE_spec {u : List FMat} {g : (toRR J).Amb} (hu : TupRep (toRR J) u g)
    (hg : g ∈ (toRR J).grp) :
    ∃ h : J.H, PermRep J.m (liftE memb J u) h.1 ∧
      ((kap J hρ h : (toRR J).grp) : (toRR J).Amb) = g := by
  set π := vecPermK J.field.p (dimSum J.dims) J.budget (bdT J u) with hπdef
  have hπ : PermRep (nVec J) π (vA hb g) := vecPermK_bdT hb hu
  have hmemG : decPerm (nVec J) π ∈ (grpV J).G := by
    rw [decPerm_eq hπ]
    exact vA_mem_grpV hb hρ hv hg
  have hspec := hmemb (grpV J) π (grpV_valid hb hρ hv) ⟨_, hπ⟩
  cases hm : memb (grpV J, π) with
  | none =>
    rw [hm] at hspec
    exact absurd hmemG hspec
  | some P =>
    rw [hm] at hspec
    obtain ⟨-, hs, hrel, heval⟩ := hspec
    obtain ⟨τ, hτ, rfl⟩ : ∃ τ, PermRep (nVec J) π τ ∧ hs = [τ] := by
      cases hrel with
      | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
    have hτg : τ = vA hb g := hτ.unique hπ
    -- the program evaluated in `H`
    have hmap : (P.eval (gensHJ hv.perms)).map (psiV hb hρ) = [vA hb g] := by
      rw [← SLP.eval_map, gensHJ_map_psiV hb hρ hv]
      exact heval.trans (by rw [hτg])
    obtain ⟨h, hh⟩ : ∃ h, P.eval (gensHJ hv.perms) = [h] := by
      have hlen := congrArg List.length hmap
      rw [List.length_map, List.length_singleton] at hlen
      obtain ⟨h, hh⟩ := List.length_eq_one_iff.1 hlen
      exact ⟨h, hh⟩
    rw [hh, List.map_singleton, List.singleton_inj] at hmap
    refine ⟨h, ?_, vA_injective hb hmap⟩
    have hE := permOps_evalL_spec (m := J.m)
      (List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by
        simp only [List.get_eq_getElem, List.getElem_map]
        exact permRep_decPerm'' (hv.perms _ (List.getElem_mem h1))⟩ :
        List.Forall₂ (PermRep J.m) J.gens (J.gens.map (decPerm J.m))) P
    rw [← eval_gensHJ hv.perms, hh, List.map_singleton] at hE
    have hres : liftE memb J u = (permOps.evalL J.m J.gens P).headD [] := by
      rw [liftE, ← hπdef, hm]
      rfl
    rw [hres]
    obtain ⟨a, u', h1, h2, he⟩ := List.forall₂_cons_right_iff.1 hE
    rw [List.forall₂_nil_right_iff] at h2
    rw [he, h2]
    exact h1

end

end GroupIso.Deg2.W3Cl
