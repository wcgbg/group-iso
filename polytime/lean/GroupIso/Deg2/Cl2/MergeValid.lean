import GroupIso.Deg2.Cl2.MergeSpec

/-!
# The merge of the classical solver: validity of the merged instance

The proof that `W3Cl.mgAlg` (`Cl2/MergeAlg.lean`) is correct, the content of `Cl2.merge_rewrite`
(`sec:deg2-classical`, `app:classical-transporter`): for a valid classical instance and correct merge data,

* `validOver_new`, `mgAlg_valid`: the merged instance is valid. The representations, spans,
  invariance and cocycle are transported by the change of coordinates `Ψ` (`Cl2/MergeSpec.lean`);
  the labels, twists and coordinate matrices of the kept spaces are those of the input, with the
  same representations (`newRep`), so the supplied coordinates stay correct; the central product,
  the cover and the budget are unchanged, and the dimensions only drop;
* `mgAlg_nodup`: distinct argument spaces of the merged instance belong to distinct factors;
* `mgAlg_spec`: every complete answer for the merged instance is one for the input
  (`trans_new`).
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2 Matrix

section Valid

variable {I : ClassicalQTMTInst} {md : MergeData}

local notation "pp" => I.qtmt.field.p
local notation "nn" => I.qtmt.dims.length
local notation "dd" => I.qtmt.d

theorem mem_keepL {α : Type} {n : ℕ} {l : List α} {dflt : α} {x : α} :
    x ∈ keepL md n l dflt ↔ ∃ a ∈ keepOf md n, l.getD a dflt = x := by
  simp [keepL]

theorem dims_sum_le : (keepL md nn I.qtmt.dims 0).sum ≤ I.qtmt.dims.sum := by
  have h1 : (List.range nn).map (fun a => I.qtmt.dims.getD a 0) = I.qtmt.dims := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2
  calc (keepL md nn I.qtmt.dims 0).sum
      ≤ ((List.range nn).map (fun a => I.qtmt.dims.getD a 0)).sum :=
        ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ = I.qtmt.dims.sum := by rw [h1]

theorem relabF_lt (hmd : MergeOK I md) {f : Factor} (hf : f.idx < nn) :
    (relabF md f).idx < (keepOf md nn).length := by
  cases hr : remB md f.idx with
  | false =>
    rw [relabF_kept hr]
    exact posOf_lt md hf hr
  | true =>
    rw [relabF_rem hr]
    obtain ⟨he, -⟩ := entOf_spec hr
    exact posOf_lt md (partner_lt hmd he) (remB_partner hmd he)

variable [hpf : Fact (I.qtmt.field.p).Prime]

omit hpf in
/-- The representations of the merged instance are those of `newRep`. -/
theorem rep_new (hv : I.qtmt.ValidOver (decFp pp) 2) {ρ : Cl.Reps I.qtmt}
    (hρ : I.qtmt.RepOK (decFp pp) ρ) {ρ' : Cl.Reps (mgAlg (I, md)).qtmt}
    (hρ' : (mgAlg (I, md)).qtmt.RepOK (decFp pp) ρ') : ρ' = newRep I md ρ :=
  repOK_unique hρ' (newRep_repOK I md hv hρ)

theorem wf_tv (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    (hfield : I.qtmt.field = FieldPres.prime pp) (w : FVec) :
    WellFormedVec pp I.qtmt.field.deg (mgAlg (I, md)).qtmt.D (tv I md w) := by
  have hx : I.qtmt.x.length = I.qtmt.D := (hv.vecs_wf I.qtmt.x (by simp)).1
  have hdeg : I.qtmt.field.deg = 1 := by rw [hfield]; rfl
  refine ⟨?_, fun e he => ?_⟩
  · rw [D_new hv hmd]
    simp [matVecP, hx]
  · simp only [tv, matVecP, List.mem_map, List.mem_range] at he
    obtain ⟨i, -, rfl⟩ := he
    refine ⟨by simp [hdeg], fun a ha => ?_⟩
    simp only [List.mem_singleton] at ha
    subst ha
    exact dotP_lt' hpf.out.pos _ _ _

/-- **The merged degree-2 instance is valid.** -/
theorem validOver_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    (hfield : I.qtmt.field = FieldPres.prime pp) :
    (mgAlg (I, md)).qtmt.ValidOver (decFp (mgAlg (I, md)).qtmt.field.p) 2 := by
  obtain ⟨ρ, hρ⟩ := hv.rep
  refine
    { perms := hv.perms
      reps_len := by simp [hv.reps_len]
      reps_wf := ?_
      rep := ⟨_, newRep_repOK I md hv hρ⟩
      factors := ?_
      degree := ?_
      vecs_wf := ?_
      P_le_N := ?_
      invariant := ?_
      cocycle := ?_
      x_mem := ?_
      y_mem := ?_
      budget := ?_ }
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, fun i hi => ?_⟩
    · change _ = (keepL md nn I.qtmt.dims 0).length
      rw [length_keepL, length_keepL]
    · change i < (keepL md nn I.qtmt.dims 0).length at hi
      rw [length_keepL] at hi
      rw [keepL_getD md _ _ _ hi, dimNew I md hi]
      exact (hv.reps_wf r0 hr0).2 _ (keepOf_getElem_mem md hi).1
  · intro c hc f hf
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
    change _ < (keepL md nn I.qtmt.dims 0).length
    rw [length_keepL]
    exact relabF_lt hmd (hv.factors c0 hc0 f0 hf0)
  · change ((I.qtmt.shape.map (List.map (relabF md))).map List.length).foldr max 0 ≤ 2
    simpa [TensorShape.degree, List.map_map, Function.comp_def] using hv.degree
  · intro v hv'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
    have key : ∃ w, v = tv I md w := by
      rcases hv' with ((h | h) | h) | h | h
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 h; exact ⟨w, rfl⟩
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 h; exact ⟨w, rfl⟩
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 h; exact ⟨w, rfl⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨w, rfl⟩ := key
    exact wf_tv hv hmd hfield w
  · change (mgAlg (I, md)).qtmt.Psp (decFp pp) ≤ (mgAlg (I, md)).qtmt.Nsp (decFp pp)
    rw [Psp_new hv hmd, Nsp_new hv hmd]
    exact Submodule.map_mono hv.P_le_N
  · intro ρ' hρ' h
    rw [rep_new hv hρ hρ']
    have hinv := hv.invariant ρ hρ h
    change Submodule.map _ ((mgAlg (I, md)).qtmt.Nsp (decFp pp)) ≤
        (mgAlg (I, md)).qtmt.Nsp (decFp pp) ∧
      Submodule.map _ ((mgAlg (I, md)).qtmt.Psp (decFp pp)) ≤ (mgAlg (I, md)).qtmt.Psp (decFp pp)
    rw [Nsp_new hv hmd, Psp_new hv hmd]
    constructor
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨_, hinv.1 ⟨w, hw, rfl⟩, ?_⟩
      exact (act_new hv hmd hρ h w).symm
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨_, hinv.2 ⟨w, hw, rfl⟩, ?_⟩
      exact (act_new hv hmd hρ h w).symm
  · intro ρ' hρ'
    rw [rep_new hv hρ hρ']
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact ⟨chNew hv hmd ch, cocycle_new hv hmd hρ hch⟩
  · change decVec (decFp pp) _ (mgAlg (I, md)).qtmt.x ∈ (mgAlg (I, md)).qtmt.Nsp (decFp pp)
    rw [mg_x, decVec_tv hv hmd, Nsp_new hv hmd]
    exact ⟨_, hv.x_mem, rfl⟩
  · change decVec (decFp pp) _ (mgAlg (I, md)).qtmt.y ∈ (mgAlg (I, md)).qtmt.Nsp (decFp pp)
    rw [mg_y, decVec_tv hv hmd, Nsp_new hv hmd]
    exact ⟨_, hv.y_mem, rfl⟩
  · refine le_trans ?_ hv.budget
    exact Nat.pow_le_pow_right hpf.out.pos (Nat.mul_le_mul_left _ dims_sum_le)

end Valid

end GroupIso.Deg2.W3Cl
