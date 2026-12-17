import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Rep

/-!
# The pulled-back comparison is a valid instance, with the transporter of the comparison

For a call `I` (`P = 0`, `Z = V_0 ⊗ V_1 ⊗ V_2`) whose translations lie in `J(Z)`:

* `JzFacts`: the facts about the invariant pairings used (invariance under `H`, `dim B_i ≤ dim V_j`,
  and the bound `|K|^{2 dim B_i}` on the image of `H` on `B_i`, `W16Jz.card_range_le`);
* `jzCoc`: a translation lift of the pulled-back comparison: preimages under `𝒥` of the
  translations of `I`;
* `jz_validOver`: `jzInst C I` is a valid instance of degree `2`;
* `mem_trans_jz`: its transporter is that of `I` (`tensor:affine-direct-exits`: "the comparison inside
  `J(Z)` ... is a subquotient of the controlled degree-`2` presentation of `𝒮`").

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix
open GroupIso.W9Deep (bSp othJ othL jBasis zDim)
open GroupIso.ThreeTensor.TTI (rootShape)

variable {C : ℕ} {I : QTMTInst} [Fact I.field.p.Prime]
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}

/-- **The facts about the invariant pairings** used by the presentation: `B_i` is invariant under
`H`, `dim B_i ≤ dim V_j`, and the image of `H` on `B_i` has at most `p^{2 dim B_i}` elements. -/
structure JzFacts (C : ℕ) (I : QTMTInst) [Fact I.field.p.Prime]
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) : Prop where
  binv : BInv ρ C
  dim : ∀ t < 3, eB C I t ≤ I.d (othJ t)
  card : ∀ t < 3, Nat.card (Set.range (rhoB binv t)) ≤ I.field.p ^ (2 * eB C I t)

omit [Fact I.field.p.Prime] in
theorem jM_surj (hs : I.shape = rootShape) {w : Fin I.D → ZMod I.field.p} (hw : w ∈ jSp C I) :
    ∃ s, jM C I *ᵥ s = w := by
  rw [← range_jM hs] at hw
  obtain ⟨s, hs'⟩ := hw
  exact ⟨s, hs'⟩

theorem jM_L (hB : BInv ρ C) (hs : I.shape = rootShape) (h : (jzInst C I).H)
    (s : Fin (jzInst C I).D → ZMod I.field.p) :
    jM C I *ᵥ ((jzInst C I).L (rhoJz hB) h *ᵥ s) = I.L ρ h *ᵥ (jM C I *ᵥ s) := by
  rw [Matrix.mulVec_mulVec, L_rhoJz hB hs, ← Matrix.mulVec_mulVec]

theorem decVec_nil' (n : ℕ) : decVec (decFp I.field.p) n ([] : FVec) = 0 := by
  funext i; simp [decVec, decFp]

/-- The listed translations of the pulled-back comparison are preimages of those of `I`. -/
theorem jM_c (hs : I.shape = rootShape) (j : ℕ)
    (hj : decVec (decFp I.field.p) I.D (I.c.getD j []) ∈ jSp C I) :
    jM C I *ᵥ decVec (decFp I.field.p) (jzInst C I).D ((jzInst C I).c.getD j []) =
      decVec (decFp I.field.p) I.D (I.c.getD j []) := by
  by_cases hjc : j < I.c.length
  · show jM C I *ᵥ decVec _ _ ((I.c.map (liftJ C I)).getD j []) = _
    rw [getD_map_lt' _ _ _ [] hjc]
    exact jM_liftJ hs hj
  · show jM C I *ᵥ decVec _ _ ((I.c.map (liftJ C I)).getD j []) = _
    rw [List.getD_eq_default _ _ (by simpa using hjc), List.getD_eq_default _ _ (by omega),
      decVec_nil', decVec_nil', Matrix.mulVec_zero]

variable (hv : I.ValidOver (decFp I.field.p) 3) (hs : I.shape = rootShape) (hP : I.P = [])
  (hB : BInv ρ C) (hρ : I.RepOK (decFp I.field.p) ρ)
  {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch)
  (hc : ∀ h, ch h ∈ jSp C I)

/-- **A translation lift of the pulled-back comparison**: preimages under `𝒥`. -/
noncomputable def jzCoc (hs : I.shape = rootShape) {ch : I.H → Fin I.D → ZMod I.field.p}
    (hc : ∀ h, ch h ∈ jSp C I) (h : (jzInst C I).H) : Fin (jzInst C I).D → ZMod I.field.p :=
  Classical.choose (jM_surj hs (hc h))

omit [Fact I.field.p.Prime] in
theorem jM_jzCoc (h : (jzInst C I).H) : jM C I *ᵥ jzCoc hs hc h = ch h :=
  Classical.choose_spec (jM_surj hs (hc h))

include hP hch in
theorem cocycleOK_jzCoc :
    (jzInst C I).CocycleOK (decFp I.field.p) (rhoJz hB) (jzCoc (C := C) (I := I) hs hc) := by
  have hPb : I.Psp (decFp I.field.p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP _
  have hmul : ∀ g h : (jzInst C I).H, ch (g * h) = ch g + I.L ρ g *ᵥ ch h := fun g h => by
    have := hch.2.1 g h
    rw [hPb, Submodule.mem_bot, sub_eq_zero] at this
    exact this
  refine ⟨fun h => by rw [Nsp_jz]; trivial, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [Psp_jz hs, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      Matrix.mulVec_add, jM_L hB hs, jM_jzCoc, jM_jzCoc, jM_jzCoc, hmul, sub_self]
  · have hgen := hch.2.2 j hj σ hσ
    rw [hPb, Submodule.mem_bot, sub_eq_zero] at hgen
    have hjmem : decVec (decFp I.field.p) I.D (I.c.getD j []) ∈ jSp C I := by
      rw [← hgen]; exact hc _
    rw [Psp_jz hs, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]
    show jM C I *ᵥ jzCoc hs hc _ - jM C I *ᵥ decVec _ _ ((jzInst C I).c.getD j []) = 0
    rw [jM_jzCoc, jM_c hs j hjmem]
    exact sub_eq_zero.2 hgen

/-- **The transporter of the pulled-back comparison is that of `I`.** -/
theorem mem_trans_jz (hx : decVec (decFp I.field.p) I.D I.x ∈ jSp C I)
    (hy : decVec (decFp I.field.p) I.D I.y ∈ jSp C I) (σ : Equiv.Perm (Fin (jzInst C I).m)) :
    σ ∈ (jzInst C I).Trans (decFp I.field.p) (rhoJz hB) (jzCoc (C := C) (I := I) hs hc) ↔
      ∃ h : (jzInst C I).H, h.1 = σ ∧
        I.L ρ h *ᵥ decVec (decFp I.field.p) I.D I.x + ch h = decVec (decFp I.field.p) I.D I.y := by
  unfold QTMTInst.Trans
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [Psp_jz hs, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
    Matrix.mulVec_add, jM_L hB hs, jM_jzCoc]
  show I.L ρ h *ᵥ (jM C I *ᵥ decVec _ _ (liftJ C I I.x)) + ch h -
      jM C I *ᵥ decVec _ _ (liftJ C I I.y) = 0 ↔ _
  rw [jM_liftJ hs hx, jM_liftJ hs hy, sub_eq_zero]

/-! ### Validity -/

theorem unitRows_wf {p : ℕ} (hp : 1 < p) {n : ℕ} :
    ∀ v ∈ GroupIso.W10DeepG2.unitRows n, WellFormedVec p 1 n v := by
  intro v hv
  simp only [GroupIso.W10DeepG2.unitRows, List.mem_map, List.mem_range] at hv
  obtain ⟨i, -, rfl⟩ := hv
  refine ⟨by simp [GroupIso.Deg2.Alg2.FpA.unitV], fun e he => ?_⟩
  simp only [GroupIso.Deg2.Alg2.FpA.unitV, List.mem_map, List.mem_range] at he
  obtain ⟨k, -, rfl⟩ := he
  refine ⟨rfl, fun x hx => ?_⟩
  rw [List.mem_singleton.1 hx]
  split_ifs <;> omega

theorem jz_d_sum (C : ℕ) (I : QTMTInst) : (jzInst C I).dims.sum =
    I.d 0 + I.d 1 + I.d 2 + (eB C I 0 + eB C I 1 + eB C I 2) := by
  simp [jzInst]; ring

/-- **The pulled-back comparison is a valid instance of degree `2`.** -/
theorem jz_validOver (hI : I.ValidFp 3) (hs : I.shape = rootShape) (hP : I.P = [])
    (h3 : 3 ≤ I.dims.length) (hρ : I.RepOK (decFp I.field.p) ρ) (hF : JzFacts C I ρ)
    (hc : ∀ ch, I.CocycleOK (decFp I.field.p) ρ ch → ∀ h, ch h ∈ jSp C I) :
    (jzInst C I).ValidOver (decFp I.field.p) 2 := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  have hD := jz_D_eq C I
  have hρJ := repOK_rhoJz (C := C) hF.binv hρ hv.reps_len h3
  have huniq : ∀ ρ', (jzInst C I).RepOK (decFp I.field.p) ρ' → ρ' = rhoJz hF.binv :=
    fun ρ' h => GroupIso.Deg2.Alg.rep_unique h hρJ
  refine
    { perms := hv.perms
      reps_len := by simp [jzInst, hv.reps_len]
      reps_wf := ?_
      rep := ⟨_, hρJ⟩
      factors := ?_
      degree := show sShape.degree ≤ 2 by decide
      vecs_wf := ?_
      P_le_N := by rw [Nsp_jz]; exact le_top
      invariant := ?_
      cocycle := ?_
      x_mem := by rw [Nsp_jz]; trivial
      y_mem := by rw [Nsp_jz]; trivial
      budget := ?_ }
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hl, hwf⟩ := hv.reps_wf r0 hr0
    refine ⟨rfl, fun i hi => ?_⟩
    have hi6 : i < 6 := hi
    show WellFormedMat I.field.p I.field.deg _ _ _
    rw [hdeg]
    interval_cases i
    · have := hwf 0 (by omega); rwa [hdeg] at this
    · have := hwf 1 (by omega); rwa [hdeg] at this
    · have := hwf 2 (by omega); rwa [hdeg] at this
    · exact bRep_wf 0 r0
    · exact bRep_wf 1 r0
    · exact bRep_wf 2 r0
  · have : ∀ c ∈ sShape, ∀ f ∈ c, f.idx < 6 := by decide
    exact this
  · intro v hvm
    show WellFormedVec I.field.p I.field.deg (jzInst C I).D v
    rw [hdeg, hD]
    simp only [jzInst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvm
    rcases hvm with ((hK | hN) | hcm) | rfl | rfl
    · exact FpLA.kernel_wellFormed _ _ _ v hK
    · exact unitRows_wf hpr.one_lt v hN
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hcm
      exact solN_wf _ _ _ _
    · exact solN_wf _ _ _ _
    · exact solN_wf _ _ _ _
  · intro ρ' hρ' h
    rw [huniq ρ' hρ', Nsp_jz, Psp_jz hs]
    refine ⟨le_top, ?_⟩
    rintro _ ⟨s, hs', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hs'
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.toLin'_apply, jM_L hF.binv hs, hs',
      Matrix.mulVec_zero]
  · intro ρ' hρ'
    rw [huniq ρ' hρ']
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact ⟨_, cocycleOK_jzCoc (hs := hs) (hP := hP) (hB := hF.binv) (hch := hch)
      (hc := hc ch hch)⟩
  · show I.field.p ^ (I.field.deg * (jzInst C I).dims.sum) ≤
      I.budget * I.budget * I.budget * I.budget
    rw [hdeg, one_mul, jz_d_sum]
    have h0 := hF.dim 0 (by norm_num)
    have h1 := hF.dim 1 (by norm_num)
    have h2 := hF.dim 2 (by norm_num)
    simp only [othJ] at h0 h1 h2
    have hS : I.d 0 + I.d 1 + I.d 2 ≤ I.dims.sum := GroupIso.ThreeTensor.TTI2.sum3_le_sum _
    have hb := hv.budget
    rw [hdeg, one_mul] at hb
    calc I.field.p ^ (I.d 0 + I.d 1 + I.d 2 + (eB C I 0 + eB C I 1 + eB C I 2))
        ≤ I.field.p ^ (4 * I.dims.sum) :=
          Nat.pow_le_pow_right hpr.pos (by simp at h0 h1 h2; omega)
      _ = (I.field.p ^ I.dims.sum) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ I.budget ^ 4 := Nat.pow_le_pow_left hb 4
      _ = I.budget * I.budget * I.budget * I.budget := by ring

end GroupIso.W16Jz
