import GroupIso.W4DMisc.FrSpec

/-!
# `transport:frames`: validity of the instance

`transport:frames`: the instance `frInst` satisfies the hypotheses of
`transport:degree-two-evaluation`, apart from the catalogue conditions (`GroupIso/W4DMisc/FrCat.lean`):
`frBase` is a valid quotient tensor module transporter instance over `F_p` of degree at most `r`
(`frBase_valid`), with the two active positions `E^*` and `V` in each summand (`frShape_active`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.ThreeTensor.TTI GroupIso.GroupIsoSec.ModAlg Matrix
  GroupIso.Deg2.Alg2.FpA

section Hyp

variable {r κ β c C : ℕ} {I : FramesInst}

theorem sum_take_le (l : List ℕ) (s : ℕ) : (l.take s).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop s l]
  rw [List.sum_append]; omega

theorem getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact List.le_sum_of_mem (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

/-- **The consequences of validity.** -/
theorem frHyp_of_valid (hv : I.Valid r κ β c C) : FrHyp r c I := by
  obtain ⟨ρ₀, hρ₀⟩ := hv.rep
  have hp := hv.prime
  have hlay := (hv.catalogue ρ₀ hρ₀).1
  have hdb : I.dims.sum < I.budget + 1 := by
    have h1 : I.dims.sum < 2 ^ I.dims.sum := Nat.lt_two_pow_self
    have h2 : 2 ^ I.dims.sum ≤ I.p ^ I.dims.sum := Nat.pow_le_pow_left hp.two_le _
    have := hv.budget; omega
  refine
    { prime := hp
      perms := hv.perms
      reps_len := hv.reps_len
      reps_row := fun row h => (hv.reps_wf row h).1
      s_le := by omega
      v_lt := hv.vIdx
      fac := fun cc hc f hf => (hv.factors cc hc).1 f hf
      nb := ?_
      cap := ?_
      K_le_U := (Classical.choose_spec (hv.presentation ρ₀ hρ₀)).2.1
      inv := fun ρ hρ h => (Classical.choose_spec (hv.presentation ρ hρ)).2.2.1 h }
  · have h1 : I.e ≤ I.dims.sum * c := by
      have := hv.dimE
      have h2 : I.dOrig ≤ I.dims.sum := sum_take_le _ _
      calc I.e ≤ c * I.dOrig := this
        _ ≤ c * I.dims.sum := Nat.mul_le_mul_left _ h2
        _ = I.dims.sum * c := Nat.mul_comm _ _
    calc I.p ^ I.e ≤ I.p ^ (I.dims.sum * c) := Nat.pow_le_pow_right hp.pos h1
      _ = (I.p ^ I.dims.sum) ^ c := pow_mul _ _ _
      _ ≤ I.budget ^ c := Nat.pow_le_pow_left hv.budget _
  · intro cc hc
    have hlen : cc.length ≤ r := by have := (hv.factors cc hc).2; omega
    have h1 : compDim I.d cc ≤ (I.budget + 1) ^ cc.length := by
      unfold compDim
      calc (cc.map fun f => I.d f.idx).prod ≤ (I.budget + 1) ^ (cc.map fun f => I.d f.idx).length :=
            List.prod_le_pow_length _ _ fun x hx => by
              obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx
              exact le_trans (getD_le_sum _ _) hdb.le
        _ = (I.budget + 1) ^ cc.length := by rw [List.length_map]
    calc compDim I.d cc ≤ (I.budget + 1) ^ cc.length := h1
      _ ≤ (I.budget + 1) ^ r := Nat.pow_le_pow_right (by omega) hlen
      _ ≤ (I.C₀.length + 1) * (I.budget + 1) ^ r := Nat.le_mul_of_pos_left _ (by omega)

end Hyp

section Fields

variable (r c : ℕ) (I : FramesInst) [Fact I.p.Prime] (hH : FrHyp r c I)

include hH in
theorem frGens_permsOK : PermsOK (frBase r c I).m (frGens c I) := by
  intro l hl
  simp only [frGens, List.mem_append, List.mem_map] at hl
  rcases hl with ⟨g, hg, rfl⟩ | ⟨A, hA, rfl⟩
  · obtain ⟨τ, hτ⟩ := hH.perms g hg
    exact ⟨_, pairPermK_rep hH.nb (x := (1, τ)) (by rw [decMatFp_idM]; rfl) hτ⟩
  · exact ⟨_, pairPermK_rep hH.nb (x := (nonsingInvUnit _ (isUnit_of_mem_glGens hA), 1)) rfl
      (permRep_range _)⟩

omit [Fact I.p.Prime] in
theorem frShape_mem {cc : Component} (hcc : cc ∈ frShape I) :
    ∃ cc' ∈ I.C₀, cc = ⟨I.s, true, 0⟩ :: ⟨I.vIdx, false, 0⟩ :: cc'.map (shiftF I.s) := by
  simp only [frShape, List.mem_map] at hcc
  obtain ⟨cc', h, rfl⟩ := hcc
  exact ⟨cc', h, rfl⟩

omit [Fact I.p.Prime] in
include hH in
theorem frShape_factors : ∀ cc ∈ frShape I, ∀ f ∈ cc, f.idx < I.dims.length + 1 := by
  intro cc hcc f hf
  obtain ⟨cc', hcc', rfl⟩ := frShape_mem I hcc
  simp only [List.mem_cons, List.mem_map] at hf
  have := hH.s_le; have := hH.v_lt
  rcases hf with rfl | rfl | ⟨g, hg, rfl⟩
  · show I.s < _; omega
  · show I.vIdx < _; omega
  · exact shiftIdx_lt (hH.fac cc' hcc' g hg).2

theorem degree_le_of {Z : TensorShape} {k : ℕ} (h : ∀ cc ∈ Z, cc.length ≤ k) : Z.degree ≤ k := by
  induction Z with
  | nil => simp [TensorShape.degree]
  | cons a Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a (List.mem_cons_self ..)) (ih fun cc hc => h cc (List.mem_cons_of_mem _ hc))

omit [Fact I.p.Prime] in
theorem frShape_length {κ β C : ℕ} (hv : I.Valid r κ β c C) : ∀ cc ∈ frShape I, cc.length ≤ r := by
  intro cc hcc
  obtain ⟨cc', hcc', rfl⟩ := frShape_mem I hcc
  have := (hv.factors cc' hcc').2
  simp; omega

omit [Fact I.p.Prime] in
include hH in
/-- **Two active positions**, `E^*` and `V`, in each summand (`transport:frames`). -/
theorem frShape_active : ∀ cc ∈ frShape I, (cc.filter fun f => f.idx < I.s + 1).length ≤ 2 := by
  intro cc hcc
  obtain ⟨cc', hcc', rfl⟩ := frShape_mem I hcc
  have hnil : (cc'.map (shiftF I.s)).filter (fun f => f.idx < I.s + 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    have := (hH.fac cc' hcc' g hg).1
    have h2 : ¬ g.idx < I.s := by omega
    simp [shiftF, shiftIdx, h2]
  simp only [List.filter_cons, hnil]
  split_ifs <;> simp

omit [Fact I.p.Prime] in
include hH in
theorem frReps_wf {κ β C : ℕ} (hv : I.Valid r κ β c C) :
    ∀ row ∈ frReps c I, row.length = (frBase r c I).dims.length ∧
      ∀ i < (frBase r c I).dims.length,
        WellFormedMat I.p 1 ((frBase r c I).d i) ((frBase r c I).d i) (row.getD i []) := by
  have hp := hH.prime.one_lt
  have hs := hH.s_le
  have hlen := frDims_length r c I hH.s_le
  intro row hrow
  simp only [frReps, List.mem_append, List.mem_map] at hrow
  rcases hrow with ⟨r0, hr0, rfl⟩ | ⟨A, hA, rfl⟩
  · have hr0len := (hv.reps_wf r0 hr0).1
    refine ⟨by rw [insAt_length (by omega), hr0len, hlen], fun i hi => ?_⟩
    by_cases his : i = I.s
    · subst his
      rw [frD_s r c I hH.s_le, insAt_getD_s (by have := hH.s_le; omega)]
      exact wf_idM hp le_rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = shiftIdx I.s j := ⟨unshift I.s i, (shiftIdx_unshift his).symm⟩
      have hj : j < I.dims.length := by
        rw [hlen] at hi; unfold shiftIdx at hi his; split_ifs at hi his <;> omega
      rw [frD_shift r c I hH.s_le, insAt_getD_shift (by have := hH.s_le; omega)]
      exact (hv.reps_wf r0 hr0).2 j hj
  · refine ⟨by rw [insAt_length (by rw [idRow_length]; exact hH.s_le), idRow_length, hlen],
      fun i hi => ?_⟩
    by_cases his : i = I.s
    · subst his
      rw [frD_s r c I hH.s_le, insAt_getD_s (by rw [idRow_length]; exact hH.s_le)]
      exact wf_of_mem_glGens hp le_rfl hA
    · obtain ⟨j, rfl⟩ : ∃ j, i = shiftIdx I.s j := ⟨unshift I.s i, (shiftIdx_unshift his).symm⟩
      have hj : j < I.dims.length := by
        rw [hlen] at hi; unfold shiftIdx at hi his; split_ifs at hi his <;> omega
      rw [frD_shift r c I hH.s_le, insAt_getD_shift (by rw [idRow_length]; exact hH.s_le),
        idRow_getD I hj]
      exact wf_idM hp le_rfl

omit [Fact I.p.Prime] in
include hH in
theorem frVec_length (F : FMat) : (frVec r I F).length = (frBase r c I).D := by
  have h1 : (List.range I.C₀.length).map (fun k => (frBlock r I F k).length) =
      I.C₀.map (fun cc => I.e * (I.d I.vIdx * compDim I.d cc)) := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have hk : k < I.C₀.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, frBlock, List.length_map, List.length_range]
    rw [frCDk_eq_compDim r I hH.cap hk, List.getD_eq_getElem _ _ hk]
    rfl
  have h2 : (frBase r c I).D = (I.C₀.map (fun cc => I.e * (I.d I.vIdx * compDim I.d cc))).sum := by
    show ((I.C₀.map (ext (shiftIdx I.s) ⟨I.s, true, 0⟩ ⟨I.vIdx, false, 0⟩)).map
      (compDim (frBase r c I).d)).sum = _
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun cc _ => ?_
    exact compDim_ext (shiftIdx I.s) (frD_shift r c I hH.s_le) _ _ (frD_s r c I hH.s_le)
      (frD_v r c I hH.s_le hH.v_lt) cc
  rw [frVec, List.length_flatMap, h1, h2]

omit [Fact I.p.Prime] in
include hH in
theorem frOff_add_le {k : ℕ} (hk : k < I.C₀.length) :
    frOff r I k + compDim I.d I.C₀[k] ≤ I.D₀ := by
  rw [frOff_eq_sum r I hH.cap]
  have h := sum_take_le (I.C₀.map (compDim I.d)) (k + 1)
  rw [← List.map_take, List.take_add_one, List.getElem?_eq_getElem hk, List.map_append,
    List.sum_append] at h
  simp only [List.map_take, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at h ⊢
  exact h

omit [Fact I.p.Prime] in
include hH in
/-- Every coordinate of `frVec F` is an entry of `F`. -/
theorem mem_frVec {F : FMat} {x : FElt} (hx : x ∈ frVec r I F) :
    ∃ row < I.d I.vIdx * I.D₀, ∃ col < I.e, x = ent F row col := by
  simp only [frVec, List.mem_flatMap, List.mem_range, frBlock, List.mem_map] at hx
  obtain ⟨k, hk, t, ht, rfl⟩ := hx
  simp only [List.getD_eq_getElem _ _ hk, frCD_eq_compDim r I hH.cap (List.getElem_mem hk),
    frD0_eq_D₀ r I hH.cap] at ht ⊢
  set cd := compDim I.d I.C₀[k]
  set a := frA I
  have hacd : 0 < a * cd := by
    rcases Nat.eq_zero_or_pos (a * cd) with h | h
    · rw [h, Nat.mul_zero] at ht; omega
    · exact h
  have hcd : 0 < cd := Nat.pos_of_mul_pos_left hacd
  have hq : (t % (a * cd)) / cd < a := by
    rw [Nat.div_lt_iff_lt_mul hcd]; exact Nat.mod_lt _ hacd
  have hoff := frOff_add_le r c I hH hk
  refine ⟨_, ?_, _, (Nat.div_lt_iff_lt_mul hacd).2 ht, rfl⟩
  have hm : t % cd < cd := Nat.mod_lt _ hcd
  calc (t % (a * cd)) / cd * I.D₀ + frOff r I k + t % cd
      < (t % (a * cd)) / cd * I.D₀ + I.D₀ := by omega
    _ = ((t % (a * cd)) / cd + 1) * I.D₀ := by ring
    _ ≤ a * I.D₀ := Nat.mul_le_mul_right _ hq

omit [Fact I.p.Prime] in
include hH in
theorem frVec_wf {F : FMat} (hF : WellFormedMat I.p 1 (I.d I.vIdx * I.D₀) I.e F) :
    WellFormedVec I.p 1 (frBase r c I).D (frVec r I F) := by
  refine ⟨frVec_length r c I hH F, fun x hx => ?_⟩
  obtain ⟨row, hrow, col, hcol, rfl⟩ := mem_frVec r c I hH hx
  have hrow' : row < F.length := by rw [hF.1]; exact hrow
  have hR := hF.2 _ (List.getElem_mem hrow')
  have hcol' : col < F[row].length := by rw [hR.1]; exact hcol
  simp only [ent, List.getD_eq_getElem _ _ hrow', List.getD_eq_getElem _ _ hcol']
  exact hR.2 _ (List.getElem_mem hcol')

omit [Fact I.p.Prime] in
include hH in
theorem colMat_wf {i j : ℕ} {u : FVec} (hu : WellFormedVec I.p 1 I.D₀ u) :
    WellFormedMat I.p 1 (I.d I.vIdx * I.D₀) I.e (colMat r I i u j) := by
  have hp := hH.prime.pos
  refine ⟨by simp only [colMat, List.length_map, List.length_range, frD0_eq_D₀ r I hH.cap]; rfl,
    fun row hrow => ?_⟩
  simp only [colMat, List.mem_map, List.mem_range] at hrow
  obtain ⟨rr, hrr, rfl⟩ := hrow
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨jj, -, rfl⟩ := hx
  split_ifs
  · rw [frD0_eq_D₀ r I hH.cap] at hrr ⊢
    have hD : 0 < I.D₀ := by
      rcases Nat.eq_zero_or_pos I.D₀ with h | h
      · rw [h, Nat.mul_zero] at hrr; omega
      · exact h
    have hk : rr % I.D₀ < u.length := by rw [hu.1]; exact Nat.mod_lt _ hD
    rw [List.getD_eq_getElem _ _ hk]
    exact hu.2 _ (List.getElem_mem hk)
  · exact ⟨rfl, fun a ha => by simp at ha; omega⟩

omit [Fact I.p.Prime] in
include hH in
theorem frHom_wf {us : List FVec} (hus : ∀ u ∈ us, WellFormedVec I.p 1 I.D₀ u) :
    ∀ v ∈ frHom r I us, WellFormedVec I.p 1 (frBase r c I).D v := by
  intro v hv
  simp only [frHom, List.mem_flatMap, List.mem_map, List.mem_range] at hv
  obtain ⟨i, -, u, hu, j, -, rfl⟩ := hv
  exact frVec_wf r c I hH (colMat_wf r c I hH (hus u hu))

include hH in
theorem frHom_inv {us : List FVec}
    (hus : ∀ ρ, I.RepOK ρ → ∀ h, (spanVecs (decFp I.p) I.D₀ us).map
      (Matrix.toLin' (shapeMat I.p I.d (fun i => ρ i h) I.C₀)) ≤ spanVecs (decFp I.p) I.D₀ us)
    (ρ' : (i : ℕ) → (frBase r c I).H →*
      Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ') (h : (frBase r c I).H) :
    (spanVecs (decFp I.p) (frBase r c I).D (frHom r I us)).map
      (Matrix.toLin' ((frBase r c I).L ρ' h)) ≤ spanVecs (decFp I.p) (frBase r c I).D (frHom r I us) := by
  have hfac : ∀ cc ∈ I.C₀, ∀ f ∈ cc, f.idx < I.dims.length := fun cc hc f hf => (hH.fac cc hc f hf).2
  have hρ := restrictRho_repOK r c I hH.nb hH.perms hH.s_le hH.reps_len hH.reps_row ρ' hρ'
  rw [spanVecs_frHom r c I hH.s_le hH.v_lt hH.cap]
  rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  refine ⟨_, mul_mem_homSub (mul_mem_homSub_left hX
    (I.act (restrictRho r c I hH.nb hH.perms hH.s_le ρ') (hsnd r c I hH.nb hH.perms h))
    (tensorLeft_map_le _ _ (hus _ hρ (hsnd r c I hH.nb hH.perms h))))
    ((hfst r c I hH.nb hH.perms h).val)⁻¹, ?_⟩
  rw [Matrix.toLin'_apply, frL_psi r c I hH.nb hH.perms hH.s_le hH.v_lt hH.reps_len hH.reps_row
    hfac ρ' hρ' h]

end Fields

end GroupIso.W4DMisc

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b Matrix

section Assemble

variable (r c : ℕ) {κ β C : ℕ} (I : FramesInst)

theorem decVec_zeros (D : ℕ) (l : FVec) (j : ℕ) (L : List FVec)
    (hL : ∀ v ∈ L, v = l.map fun _ => [0]) :
    decVec (decFp I.p) D (L.getD j []) = 0 := by
  funext k
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ hj, hL _ (List.getElem_mem hj)]
    simp only [decVec, Pi.zero_apply]
    by_cases hk : (k : ℕ) < l.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp [decFp]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [decFp]
  · rw [List.getD_eq_default _ _ (by omega)]; simp [decVec, decFp]

/-- Zero translations form a cocycle. -/
theorem frBase_zero_cocycle (ρ' : (i : ℕ) → (frBase r c I).H →*
      Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod (frBase r c I).field.p)) :
    (frBase r c I).CocycleOK (decFp (frBase r c I).field.p) ρ' (fun _ => 0) := by
  refine ⟨fun _ => Submodule.zero_mem _, fun _ _ => by simp, fun j _ _ _ => ?_⟩
  show (0 : Fin (frBase r c I).D → ZMod I.p) -
    decVec (decFp I.p) (frBase r c I).D ((frBase r c I).c.getD j []) ∈ _
  rw [decVec_zeros I _ (frVec r I I.f) j _ (fun v hv => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv; rfl), sub_zero]
  exact Submodule.zero_mem _

/-- **`frBase` is a valid instance of degree at most `r`.** -/
theorem frBase_valid (hv : I.Valid r κ β c C) : (frBase r c I).ValidFp r := by
  have hH := frHyp_of_valid hv
  have := Fact.mk hH.prime
  obtain ⟨ρ₀, hρ₀⟩ := hv.rep
  have hfac : ∀ cc ∈ I.C₀, ∀ f ∈ cc, f.idx < I.dims.length := fun cc hc f hf => (hH.fac cc hc f hf).2
  have hN : (frBase r c I).Nsp (decFp (frBase r c I).field.p) =
      (homSub (tensorLeft (I.d I.vIdx) I.U₀sp) I.e).map (frPsi r c I hH.s_le hH.v_lt) :=
    spanVecs_frHom r c I hH.s_le hH.v_lt hH.cap I.U₀
  have hP : (frBase r c I).Psp (decFp (frBase r c I).field.p) =
      (homSub I.VK₀ I.e).map (frPsi r c I hH.s_le hH.v_lt) :=
    spanVecs_frHom r c I hH.s_le hH.v_lt hH.cap I.K₀
  have hmemF : ∀ {F : Matrix (Fin (I.d I.vIdx * I.D₀)) (Fin I.e) (ZMod I.p)},
      LinearMap.range (Matrix.toLin' F) ≤ tensorLeft _ I.U₀sp →
        F ∈ homSub (tensorLeft (I.d I.vIdx) I.U₀sp) I.e := fun {F} hF j => by
    have := hF ⟨Pi.single j 1, rfl⟩
    convert this using 1
    funext r
    simp [Matrix.toLin'_apply, Matrix.mulVec_single]
  refine ⟨hH.prime, rfl, ?_⟩
  refine
    { perms := frGens_permsOK r c I hH
      reps_len := by simp [frBase, frReps, frGens, hH.reps_len]
      reps_wf := frReps_wf r c I hH hv
      rep := ⟨rhoN r c I hH.nb hH.perms hH.s_le ρ₀,
        rhoN_repOK r c I hH.nb hH.perms hH.s_le ρ₀ hH.reps_len hH.reps_row hρ₀⟩
      factors := fun cc hcc f hf => by
        have := frShape_factors r c I hH cc hcc f hf
        rwa [← frDims_length r c I hH.s_le] at this
      degree := degree_le_of (frShape_length r c I hv)
      vecs_wf := ?_
      P_le_N := by
        rw [hN, hP]
        refine Submodule.map_mono fun X hX j => tensorLeft_mono hH.K_le_U (hX j)
      invariant := fun ρ' hρ' h =>
        ⟨frHom_inv r c I hH (fun ρ hρ h => (hH.inv ρ hρ h).1) ρ' hρ' h,
          frHom_inv r c I hH (fun ρ hρ h => (hH.inv ρ hρ h).2) ρ' hρ' h⟩
      cocycle := fun ρ' _ => ⟨fun _ => 0, frBase_zero_cocycle r c I ρ'⟩
      x_mem := by
        rw [hN]
        exact ⟨_, hmemF hv.range_f, (decVec_frVec r c I hH.s_le hH.v_lt hH.cap I.f).symm⟩
      y_mem := by
        rw [hN]
        exact ⟨_, hmemF hv.range_g, (decVec_frVec r c I hH.s_le hH.v_lt hH.cap I.g).symm⟩
      budget := ?_ }
  · intro v hv'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
    have hU : ∀ u ∈ I.U₀, WellFormedVec I.p 1 I.D₀ u := fun u hu => hv.vecs_wf u (by simp [hu])
    have hK : ∀ u ∈ I.K₀, WellFormedVec I.p 1 I.D₀ u := fun u hu => hv.vecs_wf u (by simp [hu])
    rcases hv' with ((hv' | hv') | hv') | rfl | rfl
    · exact frHom_wf r c I hH hK v hv'
    · exact frHom_wf r c I hH hU v hv'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv'
      refine ⟨by rw [List.length_map]; exact frVec_length r c I hH I.f, fun x hx => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨rfl, fun a ha => by simp at ha; subst ha; exact hH.prime.pos⟩
    · exact frVec_wf r c I hH hv.maps_wf.1
    · exact frVec_wf r c I hH hv.maps_wf.2
  · show I.p ^ (1 * (insAt I.s I.e I.dims).sum) ≤ I.budget * frNB c I
    have hsum : (insAt I.s I.e I.dims).sum = I.dims.sum + I.e := by
      have h2 : I.dims.sum = (I.dims.take I.s).sum + (I.dims.drop I.s).sum := by
        rw [← List.sum_append, List.take_append_drop]
      simp only [insAt, List.sum_append, List.sum_cons]
      omega
    rw [one_mul, hsum, pow_add]
    exact Nat.mul_le_mul hv.budget hH.nb

end Assemble

end GroupIso.W4DMisc
