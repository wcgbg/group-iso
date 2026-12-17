import GroupIso.ThreeTensor.TTI2.Deep.T.RotValid
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.G7

/-!
# Step T0: the rotated comparison is an input of the tensor reductions

The permutation of the argument positions in Step T0 of Algorithm `tensor:algorithm` (`tensor:T0`) keeps the input of the tensor reductions (`W12Glue.TIn`, `tensor:tensor-reductions`): the rotated
call `rotC f` of an input `f` is an input (`tIn_rotC`), with the arguments `V₁, V₂, V₀` of `f`
(irreducible, primitive, natural modules of large classical components of multiplicity one) and
the same action on the original spaces (`origRep_rotC_iff`). An outcome of Steps T0–T4 that is
correct for the rotated call is correct for `f` (`coreOK_of_rotC`): the group and the transporter
are those of `f`, and a subgroup of at most half the order on the original spaces of `rotC f` is
proper on those of `f`.

* `reord core`: Step T0's permutation of the positions, so that `dim A₁` is least, followed by an
  algorithm `core` of the remaining steps; `reord_ok`: if `core` is correct on the inputs with
  `dim A₁ = min_i dim A_i`, then `reord core` is correct on every input.
-/

namespace GroupIso.W13T

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape callOK_valid)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (OrigT origRep imgCard origCard origRep_apply finite_origT
  origCard_pos)
open GroupIso.W11DeepT (Ordinary TCore CoreOK CoverOK NoFixed ArgFactor)
open GroupIso.W12Glue (TIn ArgFactorAll)

variable {R : TRoot} {f : CallSt}

/-! ### Representations of the rotated call -/

/-- **Every representation of the rotated call is the rotated representation** of the one of
`f`. -/
theorem rep_rotC (hf : TInv R f) {ρ₀ : (i : ℕ) → (instM f R.m).H →* Matrix (Fin (f.1.d i))
      (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ₀ : (instM f R.m).RepOK (decFp (pOf f)) ρ₀)
    {ρ : (i : ℕ) → (instM (rotC f) R.m).H →* Matrix (Fin ((rotC f).1.d i)) (Fin ((rotC f).1.d i))
      (ZMod (pOf f))}
    (hρ : (instM (rotC f) R.m).RepOK (decFp (pOf f)) ρ) :
    ρ = rotRep (instM f R.m) ρ₀ :=
  GroupIso.Deg2.Alg.rep_unique hρ (repOK_rotRep (instM f R.m) _ (dims3_of_tinv hf) hρ₀)

theorem rep_rotC' (hf : TInv R f) {ρ₀ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i))
      (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ₀ : f.1.RepOK (decFp (pOf f)) ρ₀)
    {ρ : (i : ℕ) → (rotC f).1.H →* Matrix (Fin ((rotC f).1.d i)) (Fin ((rotC f).1.d i))
      (ZMod (pOf f))}
    (hρ : (rotC f).1.RepOK (decFp (pOf f)) ρ) :
    ρ = rotRep f.1 ρ₀ :=
  GroupIso.Deg2.Alg.rep_unique hρ (repOK_rotRep f.1 _ (dims3_of_tinv hf) hρ₀)

/-! ### Structural predicates -/

/-- **The rotated arguments are irreducible.** -/
theorem irredArg_rotC (hf : TInv R f) (h : ∀ k < 3, IrredArg f k) :
    ∀ k < 3, IrredArg (rotC f) k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  obtain ⟨ρ₀, hρ₀⟩ := hf.ok.1.2.2.rep
  intro k hk ρ hρ W hW
  have e := rep_rotC' hf hρ₀ hρ
  subst e
  match k, hk with
  | 0, _ => exact h 1 (by norm_num) ρ₀ hρ₀ W hW
  | 1, _ => exact h 2 (by norm_num) ρ₀ hρ₀ W hW
  | 2, _ => exact h 0 (by norm_num) ρ₀ hρ₀ W hW

/-- **The rotated arguments have no permuted decomposition.** -/
theorem primArg_rotC (hf : TInv R f) (h : ∀ k < 3, PrimArg f k) :
    ∀ k < 3, PrimArg (rotC f) k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  obtain ⟨ρ₀, hρ₀⟩ := hf.ok.1.2.2.rep
  intro k hk ρ hρ s W hs hne hind hsup hperm
  have e := rep_rotC' hf hρ₀ hρ
  subst e
  match k, hk with
  | 0, _ => exact h 1 (by norm_num) ρ₀ hρ₀ s W hs hne hind hsup hperm
  | 1, _ => exact h 2 (by norm_num) ρ₀ hρ₀ s W hs hne hind hsup hperm
  | 2, _ => exact h 0 (by norm_num) ρ₀ hρ₀ s W hs hne hind hsup hperm

/-! ### The original spaces -/

theorem origIdx_rotC (hf : TInv R f) (i : ℕ) : origIdx (rotC f) i = origIdx f i := by
  simp only [origIdx, show (rotC f).1.dims.length = f.1.dims.length from
    rotI_dims_length _ (dims3_of_tinv hf)]

theorem rotRep_add_iff (J : QTMTInst) {K : Type*} [CommRing K]
    (ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K) {j : ℕ} (hj : 3 ≤ j)
    (σ τ : J.H) : rotRep J ρ j σ = rotRep J ρ j τ ↔ ρ j σ = ρ j τ := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  exact (castM J k).injective.eq_iff

/-- On the three arguments, the rotated representation agrees exactly when the representation
does. -/
theorem rotRep_three_iff (J : QTMTInst) {K : Type*} [CommRing K]
    (ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K) (σ τ : J.H) :
    (∀ x : Fin 3, rotRep J ρ x σ = rotRep J ρ x τ) ↔ ∀ x : Fin 3, ρ x σ = ρ x τ := by
  constructor
  · intro h i
    fin_cases i
    · exact h ⟨2, by norm_num⟩
    · exact h ⟨0, by norm_num⟩
    · exact h ⟨1, by norm_num⟩
  · intro h i
    fin_cases i
    · exact h ⟨1, by norm_num⟩
    · exact h ⟨2, by norm_num⟩
    · exact h ⟨0, by norm_num⟩

/-- **The rotated call acts on the original spaces as `f` does.** -/
theorem origRep_rotC_iff (hf : TInv R f) (σ τ : grp f R.m) :
    origRep R (rotC f) σ = origRep R (rotC f) τ ↔ origRep R f σ = origRep R f τ := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hρf : ∃ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ := (callOK_valid hf.ok).rep
  have hρg : ∃ ρ, (instM (rotC f) R.m).RepOK (decFp (pOf (rotC f))) ρ :=
    (callOK_valid (callOK_rotC hf)).rep
  have e : Classical.choose hρg = rotRep (instM f R.m) (Classical.choose hρf) :=
    rep_rotC hf (Classical.choose_spec hρf) (Classical.choose_spec hρg)
  have hL : ∀ (s : grp f R.m) (i : Fin 3), origRep R (rotC f) s i =
      rotRep (instM f R.m) (Classical.choose hρf) (origIdx (rotC f) i) s := fun s i => by
    have := origRep_apply hρg s i
    rw [e] at this
    exact this
  rw [funext_iff, funext_iff]
  simp only [hL, origRep_apply hρf]
  rw [show origIdx (rotC f) = origIdx f from funext (origIdx_rotC hf)]
  rcases hf.mods with ⟨h3, -⟩ | ⟨h6, -⟩
  · rw [show origIdx f = fun i => i from funext fun i => by simp [origIdx, h3]]
    exact rotRep_three_iff (instM f R.m) (Classical.choose hρf) σ τ
  · have hi : ∀ i : ℕ, 3 ≤ origIdx f i := fun i => by simp [origIdx, h6]
    exact forall_congr' fun i => rotRep_add_iff (instM f R.m) (Classical.choose hρf) (hi i) σ τ

/-- **The rotated arguments factor through the original spaces.** -/
theorem argFactorAll_rotC (hf : TInv R f) (h : ArgFactorAll R f) : ArgFactorAll R (rotC f) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  obtain ⟨ρ₀, hρ₀⟩ := (callOK_valid hf.ok).rep
  intro k hk ρ hρ σ τ he
  have e := rep_rotC hf hρ₀ hρ
  subst e
  have he' := (origRep_rotC_iff hf σ τ).1 he
  match k, hk with
  | 0, _ => exact h 1 (by norm_num) ρ₀ hρ₀ σ τ he'
  | 1, _ => exact h 2 (by norm_num) ρ₀ hρ₀ σ τ he'
  | 2, _ => exact h 0 (by norm_num) ρ₀ hρ₀ σ τ he'

/-! ### The large classical components -/

theorem gensK_rotI (J : QTMTInst) : GroupIso.W4Deep.gensK (rotI J) 0 = GroupIso.W4Deep.gensK J 1 ∧
    GroupIso.W4Deep.gensK (rotI J) 1 = GroupIso.W4Deep.gensK J 2 ∧
    GroupIso.W4Deep.gensK (rotI J) 2 = GroupIso.W4Deep.gensK J 0 := by
  simp only [GroupIso.W4Deep.gensK, rotI, List.map_map]
  exact ⟨rfl, rfl, rfl⟩

theorem matK_rotI (J : QTMTInst) : GroupIso.W5Deep.matK (rotI J) 0 = GroupIso.W5Deep.matK J 1 ∧
    GroupIso.W5Deep.matK (rotI J) 1 = GroupIso.W5Deep.matK J 2 ∧
    GroupIso.W5Deep.matK (rotI J) 2 = GroupIso.W5Deep.matK J 0 := by
  obtain ⟨h0, h1, h2⟩ := gensK_rotI J
  simp only [GroupIso.W5Deep.matK, h0, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

theorem locK_rotI (J : QTMTInst) {k k' : ℕ}
    (h : GroupIso.W5Deep.matK (rotI J) k = GroupIso.W5Deep.matK J k') :
    GroupIso.W6Deep.locK (rotI J) k = GroupIso.W6Deep.locK J k' := by
  simp only [GroupIso.W6Deep.locK, GroupIso.W6Deep.jK, h]

theorem largeCl_rotC {C k k' : ℕ}
    (h : GroupIso.W5Deep.matK (rotI f.1) k = GroupIso.W5Deep.matK f.1 k') :
    GroupIso.W11Deep.LargeCl C (rotC f) k ↔ GroupIso.W11Deep.LargeCl C f k' := by
  unfold GroupIso.W11Deep.LargeCl
  rw [show (rotC f).1 = rotI f.1 from rfl, locK_rotI f.1 h, h]
  rfl

theorem g5Paper_rotC {C k k' : ℕ}
    (h : GroupIso.W5Deep.matK (rotI f.1) k = GroupIso.W5Deep.matK f.1 k') :
    GroupIso.W7Deep.G5Paper C (rotC f) k ↔ GroupIso.W7Deep.G5Paper C f k' := by
  unfold GroupIso.W7Deep.G5Paper
  rw [show (rotC f).1 = rotI f.1 from rfl, locK_rotI f.1 h, h]
  rfl

/-! ### The input of the tensor reductions -/

/-- **The rotated call is an input of the tensor reductions.** -/
theorem tIn_rotC {C : ℕ} (hT : TIn R C f) : TIn R C (rotC f) := by
  obtain ⟨m0, m1, m2⟩ := matK_rotI f.1
  refine ⟨tinv_rotC hT.tinv hT.init, rotC_init hT.init, ordinary_rotC, ?_,
    irredArg_rotC hT.tinv hT.irr, primArg_rotC hT.tinv hT.prim, ?_, ?_,
    argFactorAll_rotC hT.tinv hT.fac⟩
  · intro k hk
    match k, hk with
    | 0, _ => exact hT.pos 1 (by norm_num)
    | 1, _ => exact hT.pos 2 (by norm_num)
    | 2, _ => exact hT.pos 0 (by norm_num)
  · intro k hk
    match k, hk with
    | 0, _ => exact (largeCl_rotC m0).2 (hT.exit 1 (by norm_num))
    | 1, _ => exact (largeCl_rotC m1).2 (hT.exit 2 (by norm_num))
    | 2, _ => exact (largeCl_rotC m2).2 (hT.exit 0 (by norm_num))
  · intro k hk
    match k, hk with
    | 0, _ => exact fun h => hT.np 1 (by norm_num) ((g5Paper_rotC m0).1 h)
    | 1, _ => exact fun h => hT.np 2 (by norm_num) ((g5Paper_rotC m1).1 h)
    | 2, _ => exact fun h => hT.np 0 (by norm_num) ((g5Paper_rotC m2).1 h)

/-- The rotated tensors are nonzero when the tensors are. -/
theorem rotC_ne_zero (hf : TInv R f) {v : FVec}
    (hv : decVec (decFp (pOf f)) f.1.D v ≠ 0) :
    decVec (decFp (pOf (rotC f))) (rotC f).1.D (rotV (f.1.d 0) (f.1.d 1) (f.1.d 2) v) ≠ 0 := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  intro h0
  apply hv
  apply GroupIso.W4Deep.castL_injective (GroupIso.W4Deep.D_root hf.shape)
  rw [map_zero, GroupIso.W11DeepT.castL_decVec hf.shape]
  apply rotS_injective f.1
  rw [rotS_zero, ← decVec_rotV]
  exact h0

theorem rotC_x_ne_zero (hf : TInv R f) (hx : decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0) :
    decVec (decFp (pOf (rotC f))) (rotC f).1.D (rotC f).1.x ≠ 0 := rotC_ne_zero hf hx

theorem rotC_y_ne_zero (hf : TInv R f) (hy : decVec (decFp (pOf f)) f.1.D f.1.y ≠ 0) :
    decVec (decFp (pOf (rotC f))) (rotC f).1.D (rotC f).1.y ≠ 0 := rotC_ne_zero hf hy

/-! ### Correct outcomes -/

/-- If a subgroup has at most half the order on the original spaces, some element of `H` acts on
them differently from every element of the subgroup. -/
theorem exists_moved_of_half (hf : CallOK R f) {K : Subgroup (Equiv.Perm (Fin R.m))}
    (h : 2 * imgCard R f K ≤ origCard R f) :
    ∃ σ : grp f R.m, ∀ τ : grp f R.m, τ.1 ∈ K → origRep R f τ ≠ origRep R f σ := by
  by_contra hne
  push Not at hne
  have := finite_origT (f := f) hf.1.1
  have hle : origCard R f ≤ imgCard R f K := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro M ⟨σ, -, rfl⟩
    obtain ⟨τ, hτ, e⟩ := hne σ
    exact ⟨τ, hτ, e⟩
  have := origCard_pos hf
  omega

/-- **A correct outcome for the rotated call is correct for the call** (`tensor:T0`: the
permutation of the positions does not change the group, the transporter or the action on the
original spaces). -/
theorem coreOK_of_rotC (hf : TInv R f) (hi : Initialized f) (hord : Ordinary f) {o : TCore}
    (h : CoreOK R (rotC f) o) : CoreOK R f o := by
  have htr := tr_rotC hf hi hord
  refine ⟨fun a ha => ?_, fun e => ?_, fun e => ?_⟩
  · have := h.ans a ha
    unfold PostT at this ⊢
    rw [htr] at this
    exact this
  · have hc := h.cover e
    exact ⟨hc.reps, hc.perms, hc.gsH, hc.len, by rw [← htr]; exact hc.cover⟩
  · obtain ⟨σ, hσ⟩ := exists_moved_of_half (callOK_rotC hf) (h.half e)
    refine GroupIso.W11DeepT.two_mul_imgCard_le hf.ok _ ⟨σ, fun τ hτ he => hσ τ hτ ?_⟩
    exact (origRep_rotC_iff hf τ σ).2 he

/-! ### Step T0: the permutation of the positions -/

/-- **Step T0's permutation of the positions** (`tensor:T0`), followed by an algorithm
`core` of the remaining steps: `core` runs on the call itself if `dim A₁` is least, otherwise on
the call rotated once (if `dim A₂` is least) or twice. -/
noncomputable def reord (core : CallSt → TCore) (f : CallSt) : TCore :=
  if f.1.d 0 ≤ f.1.d 1 ∧ f.1.d 0 ≤ f.1.d 2 then core f
  else if f.1.d 1 ≤ f.1.d 2 then core (rotC f) else core (rotC (rotC f))

/-- **The permutation of the positions of Step T0 is correct** (`tensor:T0`): if `core`
gives a correct outcome on every input of the tensor reductions with nonzero tensors whose first
argument has the least dimension, then `reord core` gives a correct outcome on every input with
nonzero tensors. -/
theorem reord_ok {C : ℕ} {core : CallSt → TCore}
    (hcore : ∀ g : CallSt, TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
      decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
      CoreOK R g (core g))
    (hT : TIn R C f) (hx : decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0)
    (hy : decVec (decFp (pOf f)) f.1.D f.1.y ≠ 0) : CoreOK R f (reord core f) := by
  have hT1 := tIn_rotC hT
  have hT2 := tIn_rotC hT1
  have hx1 := rotC_x_ne_zero hT.tinv hx
  have hy1 := rotC_y_ne_zero hT.tinv hy
  have hx2 := rotC_x_ne_zero hT1.tinv hx1
  have hy2 := rotC_y_ne_zero hT1.tinv hy1
  unfold reord
  split_ifs with h0 h1
  · exact hcore f hT h0.1 h0.2 hx hy
  · refine coreOK_of_rotC hT.tinv hT.init hT.ord (hcore _ hT1 h1 ?_ hx1 hy1)
    show f.1.d 1 ≤ f.1.d 0
    omega
  · refine coreOK_of_rotC hT.tinv hT.init hT.ord
      (coreOK_of_rotC hT1.tinv hT1.init hT1.ord (hcore _ hT2 ?_ ?_ hx2 hy2))
    · show f.1.d 2 ≤ f.1.d 0
      omega
    · show f.1.d 2 ≤ f.1.d 1
      omega

end GroupIso.W13T
