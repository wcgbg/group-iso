import GroupIso.Deg2.Ctrl.ExpandInst
import GroupIso.Deg2.Ctrl.Defs
import GroupIso.Deg2.R4.Core
import GroupIso.Deg2.Alg.Root
import GroupIso.MTC.Alg.Deg1Defs

/-!
# Evaluation on the bases of the argument factors: the call with two positions

`transport:degree-two-evaluation` (proof of `transport:degree-two-evaluation`). On a classical core call `f`
(`R4.CoreGrp`: the group acts trivially on the auxiliary modules) with at most two active factors
per summand (`ActiveLe2`), `evCall f` is the call with the instance `evInst` (each summand replaced
by fixed copies of its active part) and the bookkeeping for two positions: every auxiliary module
is its own parent and occurs in its own summand `[V_i]` in position `0`, and an empty summand
carries the fixed symbols.

* `rootE R f`: root parameters for two positions under which `evCall f` satisfies the invariants;
* `evCall_spec`: `evCall f` satisfies the invariants (`Pre`), is a classical core call, and has
  the same group and transporter as `f`.
-/

namespace GroupIso.Deg2.W3Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 Turing.MultiTapeTM

/-- **The bookkeeping of the call with two positions**: the same kinds and blocks; every module is
its own parent; positions `0, 1, …` in each summand; `b` counts the summands of the auxiliary
modules (each used in position `0` only) and the two fixed symbols (the empty summand); the
original dimension is increased by `Σ dim V_i`. -/
def evBook (f : CallSt) : Book :=
  (f.2.1, f.2.2.1, List.range f.1.dims.length,
    (shapeQ f.1 f.2.1).map (fun c => List.range c.length),
    MTC.Alg.sumL ((auxIdx f.2.1 f.1.dims.length).map fun i => (f.2.2.1.getD i []).length) + 2,
    f.2.2.2.2.2.2 + MTC.Alg.sumL f.1.dims)

/-- **The call with the argument factors evaluated on their bases** (`transport:degree-two-evaluation`). -/
def evCall (f : CallSt) : CallSt := (evInst f.1 f.2.1, evBook f)

/-- The root parameters of the call with two positions: the same prime, degree, `c_stab` and
threshold exponent and kind of run, `κ = 1`, the stored original dimension of `evCall f`, the budget of
`evCall f`, and a length bound covering both calls. -/
noncomputable def rootE (R : RootPar) (f : CallSt) : RootPar :=
  ⟨2, R.p, R.m, origDim (evCall f),
    R.L + f.1.budget ^ 4 + (shapeQ f.1 f.2.1).length + f.1.dims.length,
    f.1.budget ^ 4, 1, R.cstab, R.Cstar, R.weak⟩

variable {R : RootPar} {f : CallSt}

/-! ### Consequences of the hypotheses -/

/-- The kind of a module is `1` exactly when `axL` holds. -/
theorem axL_iff (i : ℕ) : axL f.2.1 i = true ↔ kindOf f i = 1 := by
  simp [axL, kindOf]

/-- In a classical core call the auxiliary modules are acted on trivially. -/
theorem aux_trivial (hf : Pre f R) (hcore : CoreGrp R f) (ρ) (hρ : f.1.RepOK (decFp R.p) ρ)
    (h : f.1.H) (i : ℕ) (hi : axL f.2.1 i = true) : ρ i h = 1 := by
  have hk : kindOf f i = 1 := (axL_iff i).1 hi
  have hlt : i < nmod f := by
    by_contra hge
    have : kindOf f i = 0 := by
      simp only [kindOf]
      rw [List.getD_eq_default _ _ (by rw [hf.book.kind_len]; omega)]
    omega
  have := congrFun ((hcore ρ hρ).1 h) ⟨i, hlt⟩
  simp only [auxImage, MonoidHom.pi_apply, hk, ↓reduceIte] at this
  have := congrArg Units.val this
  simpa using this

/-- In a call satisfying `ActiveLe2`, the summands have at most two non-auxiliary factors. -/
theorem active_le (hf : Pre f R) (hact : ActiveLe2 f) :
    ∀ c ∈ f.1.shape, (c.filter fun x => !axL f.2.1 x.idx).length ≤ 2 := by
  intro c hc
  have e : (c.filter fun x => !axL f.2.1 x.idx) = c.filter fun x => kindOf f x.idx == 0 := by
    refine List.filter_congr fun x hx => ?_
    have hlt : x.idx < nmod f := hf.valid.factors c hc x hx
    have hle := hf.book.kind_le x.idx hlt
    have : kindOf f x.idx = f.2.1.getD x.idx 0 := rfl
    simp only [axL, ← this]
    rcases Nat.lt_or_ge (kindOf f x.idx) 1 with h | h
    · have : kindOf f x.idx = 0 := by omega
      simp [this]
    · have : kindOf f x.idx = 1 := by omega
      simp [this]
  rw [e]
  exact hact c hc

theorem x_len (hf : Pre f R) : f.1.x.length = f.1.D := by
  have h := hf.valid.vecs_wf f.1.x (List.mem_append_right _ (List.mem_cons_self ..))
  exact h.1

/-! ### The bookkeeping -/

theorem getD_map_range (S : TensorShape) (c : ℕ) :
    (S.map fun c => List.range c.length).getD c [] = List.range (S.getD c []).length := by
  by_cases hc : c < S.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getD_eq_getElem _ _ hc]
  · rw [List.getD_eq_default _ _ (by simpa using hc), List.getD_eq_default _ _ (by omega)]
    rfl

theorem posOf_evCall {c t : ℕ} (ht : t < compLen (evCall f) c) : posOf (evCall f) c t = t := by
  have e : ((shapeQ f.1 f.2.1).map (fun c => List.range c.length)).getD c [] =
      List.range (compLen (evCall f) c) := getD_map_range _ c
  show (((shapeQ f.1 f.2.1).map (fun c => List.range c.length)).getD c []).getD t 0 = t
  rw [e, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_range]

theorem facOf_mem {c t : ℕ} (hc : c < (shapeQ f.1 f.2.1).length) (ht : t < compLen (evCall f) c) :
    facOf (evCall f) c t ∈ (shapeQ f.1 f.2.1)[c] := by
  have hc' : (evCall f).1.shape.getD c [] = (shapeQ f.1 f.2.1)[c] := List.getD_eq_getElem _ _ hc
  have ht' : t < ((shapeQ f.1 f.2.1)[c]).length := by
    have : compLen (evCall f) c = ((evCall f).1.shape.getD c []).length := rfl
    rw [this, hc'] at ht; exact ht
  show ((evCall f).1.shape.getD c []).getD t _ ∈ _
  rw [hc', List.getD_eq_getElem _ _ ht']
  exact List.getElem_mem ht'

theorem compLen_evCall {c : ℕ} (hc : c < (shapeQ f.1 f.2.1).length) :
    compLen (evCall f) c = ((shapeQ f.1 f.2.1)[c]).length := by
  show ((evCall f).1.shape.getD c []).length = _
  rw [show (evCall f).1.shape = shapeQ f.1 f.2.1 from rfl, List.getD_eq_getElem _ _ hc]

theorem parentOf_evCall {i : ℕ} (hi : i < nmod f) : parentOf (evCall f) i = i := by
  show (List.range f.1.dims.length).getD i 0 = i
  have hi' : i < f.1.dims.length := hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_range]

/-- Every summand of the expanded module has at most two factors. -/
theorem length_le_two (hf : Pre f R) (hact : ActiveLe2 f) {c : Component}
    (hc : c ∈ shapeQ f.1 f.2.1) : c.length ≤ 2 := by
  rcases mem_shapeQ hc with ⟨c0, hc0, rfl⟩ | ⟨i, -, rfl⟩ | rfl
  · exact active_le hf hact c0 hc0
  · simp
  · simp

/-- An auxiliary module is used in position `0`, in its own summand. -/
theorem usedAt_zero {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 1) :
    usedAt (evCall f) i 0 := by
  have hmem : [(⟨i, false, 0⟩ : Factor)] ∈ shapeQ f.1 f.2.1 := by
    unfold shapeQ shapeL extrasL
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, ?_, rfl⟩))
    have hi' : i < f.1.dims.length := by unfold nmod at hi; exact hi
    exact List.mem_filter.2 ⟨List.mem_range.2 hi', (axL_iff i).2 hk⟩
  obtain ⟨c, hc, hci⟩ := List.mem_iff_getElem.1 hmem
  have hlen : compLen (evCall f) c = 1 := by rw [compLen_evCall hc, hci]; rfl
  refine ⟨c, hc, 0, by omega, ?_, posOf_evCall (by omega)⟩
  have := facOf_mem hc (by omega : 0 < compLen (evCall f) c)
  rw [hci, List.mem_singleton] at this
  rw [this]

/-- An auxiliary module is not used in position `1`. -/
theorem not_usedAt_one {i : ℕ} (hk : kindOf f i = 1) : ¬ usedAt (evCall f) i 1 := by
  rintro ⟨c, hc, t, ht, hidx, hpos⟩
  have hc : c < (shapeQ f.1 f.2.1).length := hc
  rw [posOf_evCall ht] at hpos
  subst hpos
  have hmem := facOf_mem hc ht
  rw [compLen_evCall hc] at ht
  rcases mem_shapeQ (List.getElem_mem hc) with ⟨c0, -, hc0⟩ | ⟨j, -, hj⟩ | h0
  · rw [hc0] at hmem
    have := (List.mem_filter.1 hmem).2
    rw [hidx, Bool.not_eq_true', ← Bool.not_eq_true, axL_iff] at this
    exact this hk
  · rw [hj] at ht; simp at ht
  · rw [h0] at ht; simp at ht

/-- The fixed symbols are present in both positions (the empty summand). -/
theorem botAt_evCall (j : ℕ) : botAt (evCall f) j := by
  have hmem : ([] : Component) ∈ shapeQ f.1 f.2.1 := by
    unfold shapeQ shapeL extrasL
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨c, hc, hci⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨c, hc, Or.inl fun t ht => ?_⟩
  rw [compLen_evCall hc, hci] at ht
  simp at ht

/-- **The bookkeeping is consistent.** -/
theorem book_evCall (hf : Pre f R) (hact : ActiveLe2 f) : BookOK (evCall f) (rootE R f) where
  kind_len := hf.book.kind_len
  kind_le := hf.book.kind_le
  blocks_len := hf.book.blocks_len
  active_blocks := hf.book.active_blocks
  parent_len := by simp [evCall, evBook, nmod, evInst]
  pos_len := by simp [evCall, evBook, evInst]
  pos_comp := fun c hc => by
    have e : ((evCall f).2.2.2.2.1.getD c []) = List.range (compLen (evCall f) c) := by
      exact getD_map_range _ c
    rw [e]
    refine ⟨List.length_range, List.nodup_range, fun t ht => ?_⟩
    rw [posOf_evCall ht]
    have hc' : c < (shapeQ f.1 f.2.1).length := hc
    have h2 := length_le_two hf hact (List.getElem_mem hc')
    rw [compLen_evCall hc'] at ht
    show t < 2
    omega
  used := fun i hi hk => ⟨0, show 0 < 2 by norm_num, usedAt_zero (f := f) hi hk⟩
  uniq := fun i hi i' hi' _ _ hp _ _ _ => by
    rw [parentOf_evCall (f := f) hi, parentOf_evCall (f := f) hi'] at hp; exact hp

/-- The sum of a function over a filtered range, as a fold. -/
theorem sumL_filter_range (P : ℕ → Bool) (g : ℕ → ℕ) (n : ℕ) :
    MTC.Alg.sumL (((List.range n).filter P).map g) =
      ∑ i ∈ (Finset.range n).filter (fun i => P i = true), g i := by
  rw [MTC.Alg.sumL_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    by_cases h : P n = true
    · simp [h, Finset.sum_insert (by simp : n ∉ Finset.filter (fun i => P i = true) (Finset.range n)),
        add_comm]
    · simp [h]

/-- **The stored `b`** is the number of selected summand indices and fixed symbols for two
positions. -/
theorem bnum_evCall : bnum (evCall f) = bDef (evCall f) 2 := by
  classical
  have h0 : ((Finset.range (nmod (evCall f))).filter fun i =>
      kindOf (evCall f) i = 1 ∧ usedAt (evCall f) i 0) =
      (Finset.range (nmod f)).filter fun i => axL f.2.1 i = true := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hk, -⟩; exact ⟨hi, (axL_iff i).2 hk⟩
    · rintro ⟨hi, hk⟩
      exact ⟨hi, (axL_iff i).1 hk, usedAt_zero hi ((axL_iff i).1 hk)⟩
  have h1 : ((Finset.range (nmod (evCall f))).filter fun i =>
      kindOf (evCall f) i = 1 ∧ usedAt (evCall f) i 1) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    exact fun _ hk => not_usedAt_one hk
  unfold bDef
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1,
    ite_eq_left (botAt_evCall 0), ite_eq_left (botAt_evCall 1), Finset.sum_empty]
  show MTC.Alg.sumL ((auxIdx f.2.1 f.1.dims.length).map fun i => (f.2.2.1.getD i []).length) + 2 = _
  rw [auxIdx, sumL_filter_range]
  simp only [zero_add]
  rfl

/-! ### The invariants -/

theorem d_rootE (hf : Pre f R) : (rootE R f).d = R.d + f.1.dims.sum := by
  show origDim f + MTC.Alg.sumL f.1.dims = _
  rw [hf.d_eq, MTC.Alg.sumL_eq]

theorem L_le_rootE : R.L ≤ (rootE R f).L := by
  show R.L ≤ R.L + f.1.budget ^ 4 + (shapeQ f.1 f.2.1).length + f.1.dims.length
  omega

/-- `p^d ≤ budget`, from the bounds of the root. -/
theorem pd_le_budget (hB : R.Bounds) (hr : 1 ≤ R.r) (hf : Pre f R) : R.p ^ R.d ≤ f.1.budget := by
  have h1 : 1 ≤ R.r * R.kap := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
    (by have := hB.one_le_kap; omega))
  rw [hf.budget]
  refine le_trans (Nat.pow_le_pow_right (by have := hB.two_le_p; omega) ?_) hB.pd_fb
  calc R.d = 1 * R.d := (one_mul _).symm
    _ ≤ R.r * R.kap * R.d := Nat.mul_le_mul_right _ h1

/-- `p^{Σ d_i} ≤ budget`, from the validity of the call. -/
theorem pS_le_budget (hf : Pre f R) : R.p ^ f.1.dims.sum ≤ f.1.budget := by
  have h := hf.valid.budget
  have hdeg : f.1.field.deg = 1 := by rw [hf.field]; rfl
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  rw [hdeg, hp, one_mul] at h
  exact h

/-- **The root parameters of the call with two positions satisfy the bounds.** -/
theorem bounds_rootE (hB : R.Bounds) (hr : 1 ≤ R.r) (hf : Pre f R) : (rootE R f).Bounds := by
  have h1 := pd_le_budget hB hr hf
  have h2 := pS_le_budget hf
  have hd := d_rootE hf
  have hL : f.1.budget ^ 4 ≤ (rootE R f).L := by
    show f.1.budget ^ 4 ≤ R.L + f.1.budget ^ 4 + (shapeQ f.1 f.2.1).length + f.1.dims.length
    omega
  have hpd : R.p ^ (rootE R f).d ≤ f.1.budget ^ 2 := by
    rw [hd, pow_add, sq]; exact Nat.mul_le_mul h1 h2
  have hb1 : 1 ≤ f.1.budget := le_trans (Nat.one_le_pow _ _ (by have := hB.two_le_p; omega)) h2
  refine ⟨hB.two_le_p, hB.p_le.trans L_le_rootE, hB.m_le.trans L_le_rootE, ?_, ?_, ?_, le_rfl⟩
  · exact hpd.trans ((Nat.pow_le_pow_right hb1 (by norm_num)).trans hL)
  · show f.1.budget ^ 4 ≤ ((rootE R f).L + 1) ^ (2 * 1)
    calc f.1.budget ^ 4 ≤ (rootE R f).L := hL
      _ ≤ ((rootE R f).L + 1) ^ (2 * 1) := by
        rw [mul_one, sq]; nlinarith
  · show R.p ^ (2 * 1 * (rootE R f).d) ≤ f.1.budget ^ 4
    rw [mul_one, mul_comm, pow_mul, show f.1.budget ^ 4 = (f.1.budget ^ 2) ^ 2 by ring]
    exact Nat.pow_le_pow_left hpd 2

/-- The auxiliary factors keep their summands and stabilizer bounds. -/
theorem aux_evCall (hf : Pre f R) : AuxOK (evCall f) (rootE R f) := by
  intro i hi hk
  obtain ⟨h1, h2, h3⟩ := hf.aux i hi hk
  refine ⟨h1, h2, fun ρ hρ => ?_⟩
  obtain ⟨h4, h5⟩ := h3 ρ hρ
  refine ⟨h4, fun α hα => (h5 α hα).trans (Nat.pow_le_pow_right hf.prime.pos ?_)⟩
  show R.cstab * R.d ≤ R.cstab * (rootE R f).d
  rw [d_rootE hf]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- The dimension budget with `κ = 1`. -/
theorem dimBudget_evCall (hB : R.Bounds) (hf : Pre f R) :
    auxDim (evCall f) + (rootE R f).kap * vOf (evCall f) ≤ (rootE R f).kap * (rootE R f).d := by
  classical
  have hv : vOf (evCall f) ≤ R.d := by
    have h := hf.dimBudget
    have hk := hB.one_le_kap
    have : vOf (evCall f) = vOf f := rfl
    rw [this]
    nlinarith
  have hpar : ∀ i ∈ Finset.range (nmod (evCall f)), parentOf (evCall f) i = i :=
    fun i hi => parentOf_evCall (f := f) (Finset.mem_range.1 hi)
  have himg : (Finset.range (nmod (evCall f))).image (parentOf (evCall f)) =
      Finset.range (nmod (evCall f)) := by
    rw [Finset.image_congr (fun i hi => hpar i hi)]; simp
  have haux : auxDim (evCall f) ≤ f.1.dims.sum := by
    unfold auxDim
    rw [himg]
    calc _ ≤ ∑ ν ∈ Finset.range (nmod (evCall f)), (evCall f).1.d ν := by
          refine Finset.sum_le_sum fun ν _ => Finset.sup_le fun i hi => ?_
          have hi' := Finset.mem_filter.1 hi
          have hi2 : parentOf (evCall f) i = ν := hi'.2.2
          rw [hpar i hi'.1] at hi2
          rw [hi2]
      _ = f.1.dims.sum := sum_range_getD f.1.dims
  show auxDim (evCall f) + 1 * vOf (evCall f) ≤ 1 * (rootE R f).d
  rw [d_rootE hf]
  omega

/-- `transport:hereditary` holds trivially: the group acts trivially on the auxiliary modules. -/
theorem hered_evCall (hcore : CoreGrp R f) : ∀ ρ, (evCall f).1.RepOK (decFp (rootE R f).p) ρ →
    GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood (rootE R f).weak (rootE R f).p
      ((rootE R f).p ^ ((rootE R f).Cstar * (rootE R f).d)))
      (auxImage (evCall f) (rootE R f) ρ).range := by
  intro ρ hρ
  have h1 : ∀ h, auxImage (evCall f) (rootE R f) ρ h = 1 := (hcore ρ hρ).1
  have : Subsingleton (auxImage (evCall f) (rootE R f) ρ).range :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      obtain ⟨h, rfl⟩ := hx
      obtain ⟨h', rfl⟩ := hy
      congr 1
      rw [h1, h1]⟩
  exact GroupIso.Deg2.SecGood.of_subsingleton

/-- The size bounds, with the length bound of `rootE`. -/
theorem size_evCall (hf : Pre f R) : SizeOK (evCall f) (rootE R f) := by
  have hL := L_le_rootE (R := R) (f := f)
  have hLL : R.L * R.L ≤ (rootE R f).L * (rootE R f).L := Nat.mul_le_mul hL hL
  have hx := x_len hf
  have hD := D_evInst (I := f.1) (kinds := f.2.1) hx
  refine ⟨hf.size.gens.trans hLL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (f.1.c.map (vmQ f.1 f.2.1)).length ≤ _
    rw [List.length_map]; exact hf.size.c_len.trans hLL
  · show (shapeQ f.1 f.2.1).length ≤ R.L + f.1.budget ^ 4 + (shapeQ f.1 f.2.1).length +
      f.1.dims.length
    omega
  · show f.1.dims.length ≤ (R.L + f.1.budget ^ 4 + (shapeQ f.1 f.2.1).length + f.1.dims.length) + _
    omega
  · intro c hc x hx'
    rcases mem_shapeQ hc with ⟨c0, hc0, rfl⟩ | ⟨i, -, rfl⟩ | rfl
    · exact (hf.size.twist c0 hc0 x (List.mem_filter.1 hx').1).trans hL
    · rw [List.mem_singleton] at hx'; subst hx'; exact Nat.zero_le _
    · simp at hx'
  · show (f.1.N.map (vmQ f.1 f.2.1)).length ≤ (evInst f.1 f.2.1).D + (rootE R f).L
    rw [List.length_map, hD]
    have := hf.size.N
    have : f.1.N.length ≤ f.1.D + R.L := this
    omega
  · show (f.1.P.map (vmQ f.1 f.2.1)).length ≤ (evInst f.1 f.2.1).D + (rootE R f).L
    rw [List.length_map, hD]
    have := hf.size.P
    have : f.1.P.length ≤ f.1.D + R.L := this
    omega
  · intro i hi
    have : i < f.1.dims.length := List.mem_range.1 hi
    show i ≤ (R.L + f.1.budget ^ 4 + (shapeQ f.1 f.2.1).length + f.1.dims.length) + _
    omega

/-! ### The call with two positions -/

/-- **The call with two positions satisfies the invariants.** -/
theorem pre_evCall (hB : R.Bounds) (hf : Pre f R) (hcore : CoreGrp R f) (hact : ActiveLe2 f) :
    Pre (evCall f) (rootE R f) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  exact
    { prime := hf.prime
      field := hf.field
      m_eq := hf.m_eq
      budget := rfl
      valid := valid_evInst (p := R.p) hf.field hf.valid (active_le hf hact)
        (fun ρ hρ h i hi => aux_trivial hf hcore ρ hρ h i hi)
      book := book_evCall hf hact
      aux := aux_evCall hf
      dimBudget := dimBudget_evCall hB hf
      hered := hered_evCall hcore
      size := size_evCall hf
      bnum_eq := bnum_evCall
      d_eq := rfl }

/-- **The call with two positions is a classical core call**: its group, modules, kinds and
representations are those of `f`. -/
theorem coreGrp_evCall (hcore : CoreGrp R f) : CoreGrp (rootE R f) (evCall f) :=
  fun ρ hρ => hcore ρ hρ

/-- **The call with two positions has the same transporter** (`transport:degree-two-evaluation`). -/
theorem tr_evCall (hf : Pre f R) (hpre : Pre (evCall f) (rootE R f)) (hcore : CoreGrp R f) :
    tr (evCall f) R.m = tr f R.m := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  obtain ⟨ch, hch⟩ := hf.valid.cocycle ρ hρ
  have hx := x_len hf
  obtain ⟨hch', htr⟩ := cocycle_trans_evInst (p := R.p) rfl hx
    (fun h i hi => aux_trivial hf hcore ρ hρ h i hi) hch
  have e1 := tr_eq_trans hf hρ hch
  have e2 := tr_eq_trans hpre hρ hch'
  exact e2.trans (htr.trans e1.symm)

/-- **Evaluation on the bases of the argument factors** (`transport:degree-two-evaluation`): a classical core
call with at most two active factors per summand becomes a classical core call with two positions,
with the same group and transporter, for root parameters satisfying the bounds. -/
theorem evCall_spec (hB : R.Bounds) (hr : 1 ≤ R.r) (hf : Pre f R) (hcore : CoreGrp R f)
    (hact : ActiveLe2 f) :
    (rootE R f).r = 2 ∧ (rootE R f).Bounds ∧ Pre (evCall f) (rootE R f) ∧
      CoreGrp (rootE R f) (evCall f) ∧ grp (evCall f) (rootE R f).m = grp f R.m ∧
      tr (evCall f) (rootE R f).m = tr f R.m := by
  have hpre := pre_evCall hB hf hcore hact
  exact ⟨rfl, bounds_rootE hB hr hf, hpre, coreGrp_evCall hcore, rfl, tr_evCall (R := R) hf hpre hcore⟩

end GroupIso.Deg2.W3Eval
