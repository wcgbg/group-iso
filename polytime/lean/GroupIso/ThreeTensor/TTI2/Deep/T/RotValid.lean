import GroupIso.ThreeTensor.TTI2.Deep.T.Rot

/-!
# Step T0: the rotated comparison is a comparison with the same transporter

The permutation of the argument positions in Step T0 of Algorithm `tensor:algorithm` (`tensor:T0`) keeps the comparison: the rotated call `rotC f` (`TTI2/Deep/T/Rot.lean`) of an
initialized ordinary comparison `f` satisfying the invariant is again a valid ordinary comparison
satisfying the invariant (`tinv_rotC`, `ordinary_rotC`), with the same group and the same
transporter (`tr_rotC`): `h` maps `T` to `T'` exactly when it maps the rotated tensors to each
other (`mulVec_rotS`).
-/

namespace GroupIso.W13T

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (Ordinary)
open GroupIso.W4Deep (Tri eG eG_val mulVec_root shapeDim_root)

/-! ### Lists of length at least three -/

theorem exists_cons3 {α : Type*} {l : List α} (h : 3 ≤ l.length) :
    ∃ a b c rest, l = a :: b :: c :: rest := by
  match l, h with
  | a :: b :: c :: rest, _ => exact ⟨a, b, c, rest, rfl⟩

theorem rotL_cons3 {α : Type*} (e a b c : α) (rest : List α) :
    rotL e (a :: b :: c :: rest) = b :: c :: a :: rest := rfl

theorem sum_rotL {l : List ℕ} (h : 3 ≤ l.length) : (rotL 0 l).sum = l.sum := by
  obtain ⟨a, b, c, rest, rfl⟩ := exists_cons3 h
  rw [rotL_cons3]
  simp only [List.sum_cons]
  ring

/-! ### Coordinates -/

theorem rotIdx_lt {d0 d1 d2 t : ℕ} (ht : t < d0 * d1 * d2) : rotIdx d0 d1 d2 t < d0 * d1 * d2 := by
  have hd0 : 0 < d0 := by
    rcases Nat.eq_zero_or_pos d0 with h | h
    · subst h; simp at ht
    · exact h
  have h1 : t / d0 < d1 * d2 := by
    rw [Nat.div_lt_iff_lt_mul hd0]
    calc t < d0 * d1 * d2 := ht
      _ = d1 * d2 * d0 := by ring
  have h2 : t % d0 < d0 := Nat.mod_lt _ hd0
  unfold rotIdx
  have h3 : d1 * d2 * (t % d0) ≤ d1 * d2 * (d0 - 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : d1 * d2 * (d0 - 1) + d1 * d2 = d0 * d1 * d2 := by
    obtain ⟨k, rfl⟩ : ∃ k, d0 = k + 1 := ⟨d0 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem wf_rotV {p d0 d1 d2 : ℕ} {x : FVec} (hx : WellFormedVec p 1 (d0 * d1 * d2) x) :
    WellFormedVec p 1 (d0 * d1 * d2) (rotV d0 d1 d2 x) := by
  refine ⟨by simp [rotV], fun e he => ?_⟩
  simp only [rotV, List.mem_map, List.mem_range] at he
  obtain ⟨t, ht, rfl⟩ := he
  have hlt : rotIdx d0 d1 d2 t < x.length := by rw [hx.1]; exact rotIdx_lt ht
  rw [List.getD_eq_getElem _ _ hlt]
  exact hx.2 _ (List.getElem_mem hlt)

theorem wf_unitV' {p : ℕ} (hp : 1 < p) (D k : ℕ) :
    WellFormedVec p 1 D (GroupIso.Deg2.Alg2.FpA.unitV D k) := by
  refine ⟨by simp [GroupIso.Deg2.Alg2.FpA.unitV], fun e he => ?_⟩
  simp only [GroupIso.Deg2.Alg2.FpA.unitV, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  simp only [List.mem_singleton] at ha
  subst ha
  split_ifs <;> omega

/-! ### Validity -/

section Valid

variable {J : QTMTInst}

theorem rotI_P_bot (p : ℕ) : (rotI J).Psp (decFp p) = ⊥ :=
  GroupIso.W4Deep.Psp_eq_bot rfl p

theorem rotI_N_top (p : ℕ) [Fact p.Prime] : (rotI J).Nsp (decFp p) = ⊤ :=
  GroupIso.W10DeepG2.spanVecs_unitRows (rotI_D J)

/-- **The rotated instance is valid**, for a valid instance with `Z = V₀ ⊗ V₁ ⊗ V₂`. -/
theorem rotI_validFp (hJ : J.ValidFp 3) (hs : J.shape = rootShape) (h3 : 3 ≤ J.dims.length) :
    (rotI J).ValidFp 3 := by
  obtain ⟨hp, hfield, hv⟩ := hJ
  have : Fact J.field.p.Prime := ⟨hp⟩
  have : Fact (rotI J).field.p.Prime := ⟨hp⟩
  have hdeg : J.field.deg = 1 := by rw [hfield]; rfl
  have hdeg' : (rotI J).field.deg = 1 := hdeg
  refine ⟨hp, hfield, ?_⟩
  have hD : (rotI J).D = J.d 0 * J.d 1 * J.d 2 := rotI_D J
  have hDJ : J.D = J.d 0 * J.d 1 * J.d 2 := by
    show shapeDim J.d J.shape = _
    rw [hs, shapeDim_root]
  refine
    { perms := hv.perms
      reps_len := by simp [rotI, hv.reps_len]
      reps_wf := ?_
      rep := ?_
      factors := ?_
      degree := by rw [rotI_shape, ← hs]; exact hv.degree
      vecs_wf := ?_
      P_le_N := by rw [rotI_P_bot]; exact bot_le
      invariant := fun ρ _ h => ⟨by rw [rotI_N_top]; exact le_top,
        by rw [rotI_P_bot, Submodule.map_bot]⟩
      cocycle := fun ρ _ => ⟨0, fun _ => zero_mem _, fun g h => by
          simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero, sub_self]
          exact zero_mem _,
        fun j hj σ hσ => by
          rw [rotI_c, List.getD_nil, GroupIso.Deg2.Alg2.FpA.decVec_nil, sub_zero]
          exact zero_mem _⟩
      x_mem := by rw [rotI_N_top]; trivial
      y_mem := by rw [rotI_N_top]; trivial
      budget := ?_ }
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hl, hwf⟩ := hv.reps_wf r0 hr0
    have h3' : 3 ≤ r0.length := by omega
    refine ⟨by rw [length_rotL _ h3', rotI_dims_length J h3, hl], fun i hi => ?_⟩
    rw [rotI_dims_length J h3] at hi
    match i, hi with
    | 0, _ => exact hwf 1 (by omega)
    | 1, _ => exact hwf 2 (by omega)
    | 2, _ => exact hwf 0 (by omega)
    | i + 3, hi =>
      rw [getD_rotL_add, rotI_d_add]
      exact hwf (i + 3) hi
  · obtain ⟨ρ, hρ⟩ := hv.rep
    exact ⟨rotRep J ρ, repOK_rotRep J _ h3 hρ⟩
  · intro c hc f hf
    rw [rotI_dims_length J h3]
    simp only [rotI_shape, rootShape, List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp <;> omega
  · intro v hv'
    simp only [rotI, List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hv'
    rw [hdeg', hD]
    rcases hv' with hv' | rfl | rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv'
      exact wf_unitV' hp.one_lt _ _
    · have := hv.vecs_wf J.x (by simp)
      rw [hdeg, hDJ] at this
      exact wf_rotV this
    · have := hv.vecs_wf J.y (by simp)
      rw [hdeg, hDJ] at this
      exact wf_rotV this
  · have hb := hv.budget
    show J.field.p ^ (J.field.deg * (rotL 0 J.dims).sum) ≤ J.budget
    rwa [sum_rotL h3]

end Valid

/-! ### The invariant -/

section Inv

variable {R : TRoot} {f : CallSt}

theorem dims3_of_tinv (hf : TInv R f) : 3 ≤ f.1.dims.length := by
  rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem callOK_rotC (hf : TInv R f) : CallOK R (rotC f) :=
  ⟨rotI_validFp hf.ok.1 hf.shape (dims3_of_tinv hf), hf.ok.2⟩

theorem rotC_init (hi : Initialized f) : Initialized (rotC f) := by
  show (rotL 0 f.2.1).length = 3
  rw [length_rotL _ (by rw [hi]), hi]

theorem refDim_rotC0 : refDim (rotC f) 0 = refDim f 1 := rfl
theorem refDim_rotC1 : refDim (rotC f) 1 = refDim f 2 := rfl
theorem refDim_rotC2 : refDim (rotC f) 2 = refDim f 0 := rfl

theorem origDim_rotC : origDim (rotC f) = origDim f := rfl
theorem pOf_rotC : pOf (rotC f) = pOf f := rfl
theorem grp_rotC (m : ℕ) : grp (rotC f) m = grp f m := rfl

/-- **The rotated call satisfies the invariant.** -/
theorem tinv_rotC (hf : TInv R f) (hi : Initialized f) : TInv R (rotC f) := by
  have h3 := dims3_of_tinv hf
  have hb := bookOK_of_init hf hi
  refine ⟨callOK_rotC hf, ?_, rfl, rfl, hf.m_le, hf.p_le, hf.gens_le, by simp [rotC],
    ?_, Or.inr ⟨rotC_init hi, hb.rest, ?_, ?_, hb.pd_le⟩⟩
  · rw [show (rotC f).1.dims.length = f.1.dims.length from rotI_dims_length _ h3]
    exact hf.mods
  · show (GroupIso.W10DeepG2.unitRows (f.1.d 0 * f.1.d 1 * f.1.d 2)).length ≤ (rotI f.1).D + R.L
    rw [rotI_D]
    simp [GroupIso.W10DeepG2.unitRows]
  · intro i hi3
    have h0 := hb.dim_le 0 (by norm_num)
    have h1 := hb.dim_le 1 (by norm_num)
    have h2 := hb.dim_le 2 (by norm_num)
    match i, hi3 with
    | 0, _ => exact h1
    | 1, _ => exact h2
    | 2, _ => exact h0
  · have := hb.ref_le
    rw [refDim_rotC0, refDim_rotC1, refDim_rotC2, origDim_rotC]
    omega

/-- **The rotated call is ordinary**: it lists no translations. -/
theorem ordinary_rotC : Ordinary (rotC f) := by
  intro j _
  show decVec _ _ (([] : List FVec).getD j []) = 0
  funext i
  simp [decVec, decFp]

/-! ### The transporter -/

/-- The rotated listed tensors decode to the rotated tensors. -/
theorem decVec_rotC_x :
    decVec (decFp (pOf (rotC f))) (shapeDim (rotC f).1.d rootShape) (rotC f).1.x =
      rotS f.1 (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x) :=
  decVec_rotV f.1 f.1.x

theorem decVec_rotC_y :
    decVec (decFp (pOf (rotC f))) (shapeDim (rotC f).1.d rootShape) (rotC f).1.y =
      rotS f.1 (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y) :=
  decVec_rotV f.1 f.1.y

/-- **The rotated call has the same transporter** (an ordinary comparison: `h` maps `T` to `T'`
exactly when it maps the rotated tensors to each other). -/
theorem tr_rotC (hf : TInv R f) (hi : Initialized f) (hord : Ordinary f) :
    tr (rotC f) R.m = tr f R.m := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have : Fact (pOf (rotC f)).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hv' := (tinv_rotC hf hi).ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hρ' := repOK_rotRep f.1 (decFp (pOf f)) (dims3_of_tinv hf) hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm ⊢
  subst hm
  ext σ
  have e1 := GroupIso.W11DeepT.trans_root hv hf.shape hf.P_nil hord hρ σ
  have e2 := GroupIso.W11DeepT.trans_root (f := rotC f) hv' rfl rfl ordinary_rotC hρ' σ
  refine e2.trans (Iff.trans ?_ e1.symm)
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have key := mulVec_rotS (p := pOf f) f.1 (fun i => ρ i h) (fun i => rotRep f.1 ρ i h) rfl rfl
    rfl (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)
  rw [decVec_rotC_x, decVec_rotC_y]
  erw [key]
  exact (rotS_injective f.1).eq_iff

end Inv

end GroupIso.W13T
