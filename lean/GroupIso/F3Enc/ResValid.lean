import GroupIso.F3Enc.ResGlue

/-!
# Restriction of scalars of a degree-one instance: validity and specification

Supporting lemmas for `thm:deg1` (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`) over `F_q`, in the original group encoding
with an additive kernel (`prelim:group-encoding`):

* `resI_valid`: for a valid degree-one instance `I` over `F_q`, `resI I` is a valid degree-one
  instance over `F_p`, with the same group encoding and budget;
* `resI_spec`: an answer for `resI I` is an answer for `I`.
-/

namespace GroupIso.F3Enc

open GroupIso.FqLA GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.W3Eval Matrix

variable {S : GrpEncScheme} {I : QTMTSymInst S}

theorem mem_resShape {f : ℕ} {Z : TensorShape} {c : Component} (hc : c ∈ resShape f Z) :
    c = [] ∨ ∃ t : Factor, ∃ c0 : Component, t :: c0 ∈ Z ∧ c = [⟨t.idx, t.dual, 0⟩] := by
  simp only [resShape, List.mem_flatMap] at hc
  obtain ⟨c0, hc0, hcc⟩ := hc
  cases c0 with
  | nil => left; simp only [rc, List.mem_replicate] at hcc; exact hcc.2
  | cons t c0 => right; simp only [rc, List.mem_singleton] at hcc; exact ⟨t, c0, hc0, hcc⟩

/-- **The restricted instance is valid.** -/
theorem resI_valid (hI : I.ValidFq 1) : (resI I).ValidFp 1 := by
  obtain ⟨hF, hv⟩ := hI
  obtain ⟨ρ0, hρ0⟩ := hv.rep
  have hND := hND hv
  have hdeg1 : (⟨I.B.field.p, [0, 1]⟩ : FieldPres).deg = 1 := rfl
  have hlenD : ∀ v ∈ I.B.P ++ I.B.N ++ I.B.c ++ [I.B.x, I.B.y], v.length = I.B.D :=
    fun v hv' => (hv.vecs_wf v hv').1
  refine ⟨hF.prime, rfl, ?_⟩
  exact {
    ef := hv.ef
    perms := hv.perms
    gensE_len := hv.gensE_len
    mats_len := hv.mats_len
    mats_wf := hv.mats_wf
    reps_len := by
      show (resReps _ _ _).length = _
      simp only [resReps, List.length_map]; exact hv.reps_len
    reps_wf := by
      intro r hr
      obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hr
      refine ⟨by simp, fun i hi => ?_⟩
      have hi' : i < I.B.dims.length := by simpa [resI, resB] using hi
      show WellFormedMat I.B.field.p (⟨I.B.field.p, [0, 1]⟩ : FieldPres).deg ((resB I.B).d i)
        ((resB I.B).d i) _
      rw [getD_map_range _ _ _ hi', resB_d]
      exact wf_expandMat hF _ _
    pi := hv.pi
    eta := hv.eta
    rep := ⟨rhoR hF ρ0, rhoR_repOK hF hv hρ0⟩
    factors := by
      intro c hc f hf
      have hc' : c ∈ resShape I.B.field.deg I.B.shape := by rw [← resB_shape]; exact hc
      rcases mem_resShape hc' with rfl | ⟨t, c0, hc0, rfl⟩
      · simp at hf
      · rw [List.mem_singleton] at hf
        subst hf
        show t.idx < (I.B.dims.map _).length
        rw [List.length_map]
        exact hv.factors _ hc0 t (List.mem_cons_self ..)
    degree := by
      refine (degree_le_iff _ 1).2 fun c hc => ?_
      have hc' : c ∈ resShape I.B.field.deg I.B.shape := by rw [← resB_shape]; exact hc
      rcases mem_resShape hc' with rfl | ⟨t, c0, -, rfl⟩ <;> simp
    vecs_wf := by
      intro v hv'
      show WellFormedVec I.B.field.p (⟨I.B.field.p, [0, 1]⟩ : FieldPres).deg (resB I.B).D v
      rw [hND]
      simp only [resSpan, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with ((⟨w, hw, k, -, rfl⟩ | ⟨w, hw, k, -, rfl⟩) | ⟨w, hw, rfl⟩) | rfl | rfl
      · exact wf_resVec hF _ (by simp [shiftVec, hlenD w (by simp [hw])])
      · exact wf_resVec hF _ (by simp [shiftVec, hlenD w (by simp [hw])])
      · exact wf_resVec hF _ (hlenD w (by simp [hw]))
      · exact wf_resVec hF _ (hlenD _ (by simp))
      · exact wf_resVec hF _ (hlenD _ (by simp))
    P_le_N := by
      show (resB I.B).Psp (decFp I.B.field.p) ≤ (resB I.B).Nsp (decFp I.B.field.p)
      rw [Psp_res hF hv, Nsp_res hF hv]
      exact Submodule.map_mono fun x hx => hv.P_le_N hx
    invariant := by
      intro ρ' hρ' h
      rw [rep_unique hF hv hρ0 hρ']
      rw [Psp_res hF hv, Nsp_res hF hv]
      have hinv := hv.invariant ρ0 hρ0 h
      constructor
      · rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        rw [Matrix.toLin'_apply]
        convert (mem_res_iff hF hv _ _).2 (hinv.1 ⟨n, hn, rfl⟩) using 1
        exact L_res hF hv h n
      · rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        rw [Matrix.toLin'_apply]
        convert (mem_res_iff hF hv _ _).2 (hinv.2 ⟨n, hn, rfl⟩) using 1
        exact L_res hF hv h n
    cocycle := by
      intro ρ' hρ'
      rw [rep_unique hF hv hρ0 hρ']
      obtain ⟨ch, hch⟩ := hv.cocycle ρ0 hρ0
      exact ⟨_, cocycle_res hF hv hch⟩
    x_mem := by
      show decVec (decFp I.B.field.p) (resB I.B).D (resVec I.B.field (ksI I) I.B.x) ∈
        (resB I.B).Nsp (decFp I.B.field.p)
      rw [decVec_res hF hv, Nsp_res hF hv, mem_res_iff hF hv]; exact hv.x_mem
    y_mem := by
      show decVec (decFp I.B.field.p) (resB I.B).D (resVec I.B.field (ksI I) I.B.y) ∈
        (resB I.B).Nsp (decFp I.B.field.p)
      rw [decVec_res hF hv, Nsp_res hF hv, mem_res_iff hF hv]; exact hv.y_mem
    budget := by
      show I.B.field.p ^ ((⟨I.B.field.p, [0, 1]⟩ : FieldPres).deg * (I.B.dims.map (· * I.B.field.deg)).sum)
        ≤ I.B.budget
      rw [hdeg1, one_mul, List.sum_map_mul_right, List.map_id', mul_comm]
      exact hv.budget
    encBudget := hv.encBudget }

/-- **An answer for the restricted instance is an answer for the instance.** -/
theorem resI_spec (hI : I.ValidFq 1) {out : QTMTSymInst.Out S} (h : (resI I).SpecFp out) :
    I.SpecFq out := by
  obtain ⟨hF, hv⟩ := hI
  intro ρ hρ ch hch
  have := h (rhoR hF ρ) (rhoR_repOK hF hv hρ) _ (cocycle_res hF hv hch)
  rw [trans_eq hF hv] at this
  exact this

end GroupIso.F3Enc
