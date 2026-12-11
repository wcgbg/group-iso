import GroupIso.Deg2.Cl.ResSem2

/-!
# Step C5: validity of the residual instance, the list-level part

The parts of `MTC.ATInst.ValidFq` for `resAT` that depend only on the listed data: the field,
well-formedness, and the flag (strict, ending at the whole space, with quotients of dimension at
most `Σ d_i + 1`), and the budget.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.MTC GroupIso.Classical

variable {J : QTMTInst} {o : ReprRedOut} [Fact J.field.p.Prime]

/-- The prefix subspaces are strictly increasing. -/
theorem Zsub_lt {K : Type*} [Field K] {D a b : ℕ} (hab : a < b) (hb : b ≤ D) :
    Zsub K D a < Zsub K D b := by
  refine lt_of_le_of_ne (Zsub_mono hab.le) fun h => ?_
  have hmem : (Pi.single (⟨a, by omega⟩ : Fin D) (1 : K)) ∈ Zsub K D b := by
    intro k hk
    rw [Pi.single_eq_of_ne (fun h' => by rw [h'] at hk; simp at hk; omega)]
  rw [← h] at hmem
  have := hmem ⟨a, by omega⟩ le_rfl
  simp at this

theorem finrank_Zsub_le {K : Type*} [Field K] {D a b d : ℕ} (h : b ≤ a + d) :
    Module.finrank K (Zsub K D b) ≤ Module.finrank K (Zsub K D a) + d := by
  have h1 := finrank_inf_Zsub_le (⊤ : Submodule K (Fin D → K)) a d
  rw [top_inf_eq, top_inf_eq] at h1
  exact (Submodule.finrank_mono (Zsub_mono h)).trans h1

section List

variable (J o)

theorem resL_wf (Ms : List FMat) :
    WellFormedMat J.field.p 1 (D1 J o) (D1 J o) (resL J.field.p J.dims o.ker Ms) := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [resL, length_flatMap_range (resBlock J.field.p J.dims o.ker Ms)
      (fun e => kN J.dims (o.ker.getD e ks0)) (fun e => by simp [resBlock])]
    have h := kOff_eq J.dims o.ker o.ker.length
    rw [kOff, List.take_length] at h
    rw [D1, kDim, h, boff]
    exact Finset.sum_congr rfl fun i _ => (nn_nK J.dims o.ker i).symm
  · simp only [resL, List.mem_flatMap, List.mem_range, resBlock, List.mem_map] at hr
    obtain ⟨e, -, j, -, rfl⟩ := hr
    refine ⟨by simp [resRow], fun x hx => ?_⟩
    simp only [resRow, List.mem_map, List.mem_range] at hx
    obtain ⟨c, -, rfl⟩ := hx
    exact ⟨rfl, fun a ha => by simp at ha; rw [ha]; exact md_lt _⟩

theorem crdL_wf (dI D1 : ℕ) (Zc B : List FVec) (y : FVec) :
    WellFormedVec J.field.p 1 D1 (crdL J.field.p dI D1 Zc B y) := by
  refine ⟨by simp [crdL], fun x hx => ?_⟩
  simp only [crdL, List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  exact ⟨rfl, fun a ha => by simp at ha; rw [ha]; exact md_lt _⟩

theorem zeros_wf (n : ℕ) :
    WellFormedVec J.field.p 1 n ((List.range n).map fun _ => ([0] : FElt)) := by
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  exact ⟨rfl, fun a ha => by simp at ha; rw [ha]; exact (Fact.out : J.field.p.Prime).pos⟩

theorem unitV_wf (n r : ℕ) : WellFormedVec J.field.p 1 n (unitV n r) := by
  refine ⟨by simp [unitV], fun x hx => ?_⟩
  simp only [unitV, List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  refine ⟨rfl, fun a ha => ?_⟩
  simp at ha
  have := (Fact.out : J.field.p.Prime).one_lt
  split_ifs at ha <;> omega

theorem primeDec0 : (FieldPres.prime J.field.p).dec [0] = 0 := by
  rw [primeDec]; simp [decFp]

theorem primeDec1 : (FieldPres.prime J.field.p).dec [1] = 1 := by
  rw [primeDec]; simp [decFp]

/-- The flag terms of the residual instance. -/
theorem Qj_resAT (gs : List (List ℕ)) (P : SLP) (j : ℕ) (hj : j < (boundsL J.dims o.ker).length) :
    (resAT J o gs P).Qj (resAT J o gs P).field.dec (j + 1) =
      Zsub (FieldPres.prime J.field.p).K (D1 J o) (boundsL J.dims o.ker)[j] := by
  rw [ATInst.Qj]
  simp only [resAT, flagL]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  exact spanVecs_units _ (primeDec0 J) (primeDec1 J) _ _
    ((tiles_boundsL J.dims o.ker).getElem j hj).2.2

end List

end GroupIso.Deg2.Cl
