import GroupIso.ThreeTensor.TTI2.Steps
import GroupIso.Deg2.Alg.Root

/-!
# The local steps without structure theory

`tensor:the-initial-comparison`, `tensor:the-tensor-reductions` (the initial call and the case `N = 0`), `tensor:G6` (Step G3),
`tensor:cost-recursion` (one updated comparison). Proofs that

* initial calls satisfy the invariant (`tinv_root`);
* the tests of the dispatcher decide the structural predicates (`initB_iff`, `zeroB_iff`,
  `smallerB_iff`);
* a call with `N = 0` has the whole group as transporter (`tr_eq_grp`), so `zeroLoc` answers it;
* the trivial fibre satisfies the invariant and has the whole group as transporter;
* a plan with one updated comparison of the same instance and the trivial fibre is correct
  (`locCorrect_one`), which gives the first step of an initial call (`locCorrect_init`) and
  Step G3 (`locCorrect_reset`).
-/

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf idL instM permRep_idL
  closure_eq_genGroup forall₂_decPerm decPerm_mem_genGroup permsOK_of_forall₂ le_encLen)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn plQ plR SplitOK IsRoot
  rootShape rootBook instM_eq callOK_valid tr_subsetT)

variable {R : TRoot} {f : CallSt}

/-! ### Initial calls -/

/-- **Initial calls satisfy the invariant** (`tensor:the-initial-comparison`). -/
theorem tinv_root (hr : IsRoot R f) : TInv R f := by
  have hl := le_encLen f.1
  have hlen : (QTMTInst.enc f.1).length ≤ R.L := by
    have : (encCallSt f).length = 2 * (QTMTInst.enc f.1).length + 1 +
        (GroupIso.Deg2.Alg.encBook f.2).length := length_encPair _
    have := hr.len
    omega
  have hm : f.1.m = R.m := hr.m_eq
  have hLL : R.L ≤ R.L * R.L := Nat.le_mul_self _
  refine ⟨⟨hr.valid, hr.m_eq⟩, Or.inl ⟨hr.dims, by omega⟩, hr.shape, hr.P_nil, by omega,
    by unfold pOf; omega, by omega, by omega, by omega, Or.inl hr.book⟩

/-! ### Tests -/

theorem initB_iff : initB f = true ↔ Initialized f := by
  simp [initB, Initialized]

theorem smallerB_iff : smallerB f = true ↔ SmallerNow f := by
  simp only [smallerB, SmallerNow, SmallerCall, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Fin.forall_fin_succ, Fin.exists_fin_succ, IsEmpty.forall_iff,
    IsEmpty.exists_iff, Fin.isValue]
  simp [and_assoc, or_assoc]

/-- An entry of a listed vector decodes to zero exactly when its first coefficient is divisible
by `p`. -/
theorem decFp_eq_zero_iff (p : ℕ) (e : FElt) : decFp p e = 0 ↔ e.headD 0 % p = 0 := by
  rw [decFp, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem zeroB_iff (hf : TInv R f) : zeroB f = true ↔ ZeroN f := by
  have hwf : ∀ v ∈ f.1.N, v.length = f.1.D := fun v hv =>
    (hf.ok.1.2.2.vecs_wf v (by simp [hv])).1
  simp only [zeroB, List.all_eq_true, beq_iff_eq, ZeroN, QTMTInst.Nsp, spanVecs,
    Submodule.span_eq_bot, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · rintro h w v hv rfl
    funext i
    simp only [decVec, Pi.zero_apply]
    rw [decFp_eq_zero_iff]
    by_cases hi : (i : ℕ) < v.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h v hv _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  · intro h v hv e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := congrFun (h _ v hv rfl) ⟨i, (hwf v hv) ▸ hi⟩
    simp only [decVec, Pi.zero_apply, List.getD_eq_getElem _ _ hi] at this
    exact (decFp_eq_zero_iff _ _).1 this

/-! ### Calls with `N = 0` -/

/-- **A valid call with `N = 0` has the whole group as transporter** (`tensor:the-tensor-reductions`): the source,
the target and the translations lie in `N = 0`. -/
theorem tr_eq_grp (hf : CallOK R f) (hz : ZeroN f) : tr f R.m = grp f R.m := by
  refine Set.Subset.antisymm (tr_subsetT hf) fun σ hσ => ?_
  have hv := callOK_valid hf
  intro ρ ch hρ hch
  have hz' : (instM f R.m).Nsp (decFp (pOf f)) = ⊥ := hz
  have hx := hv.x_mem
  have hy := hv.y_mem
  have hc := hch.1 ⟨σ, hσ⟩
  rw [hz', Submodule.mem_bot] at hx hy hc
  refine ⟨⟨σ, hσ⟩, rfl, ?_⟩
  rw [hx, hy, hc, Matrix.mulVec_zero]
  simp

/-- **The answer for `N = 0`** is correct (`tensor:the-tensor-reductions`). -/
theorem locCorrect_zero (hf : TInv R f) (hz : ZeroN f) (Inv : CallSt → Prop)
    (fib : FibIn → CallSt) : LocCorrect R Inv fib f (zeroLoc f) := by
  refine ⟨fun _ => ⟨?_, fun w gs h => ?_⟩, fun pl h => by simp [zeroLoc] at h⟩
  · have hm : f.1.m = R.m := hf.ok.2
    have hpg : PermsOK R.m f.1.gens := hm ▸ hf.ok.1.2.2.perms
    have htr := tr_eq_grp hf.ok hz
    refine ⟨1, hm ▸ permRep_idL, one_mem _, htr ▸ one_mem _, f.1.gens.map (decPerm R.m),
      forall₂_decPerm hpg, fun g hg => ?_, fun h => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact decPerm_mem_genGroup hl (hpg l hl)
    · rw [closure_eq_genGroup (forall₂_decPerm hpg), one_mul, htr]
      exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
  · simp only [zeroLoc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hf.gens_le

/-! ### The trivial fibre -/

theorem trivInst_d (I : QTMTInst) (gs : List (List ℕ)) (i : ℕ) : (trivInst I gs).d i = 0 := by
  simp only [QTMTInst.d, trivInst]
  rcases i with _ | _ | _ | i <;> simp

theorem trivInst_D (I : QTMTInst) (gs : List (List ℕ)) : (trivInst I gs).D = 0 := by
  simp [QTMTInst.D, trivInst, rootShape, shapeDim, compDim, QTMTInst.d]

theorem trivInst_vec {K : Type*} [Zero K] (I : QTMTInst) (gs : List (List ℕ))
    (v : Fin (trivInst I gs).D → K) : v = 0 :=
  funext fun i => absurd i.2 (by have := trivInst_D I gs; omega)

theorem trivInst_mat {K : Type*} [Zero K] (I : QTMTInst) (gs : List (List ℕ)) (i : ℕ)
    (A B : Matrix (Fin ((trivInst I gs).d i)) (Fin ((trivInst I gs).d i)) K) : A = B :=
  funext fun a => absurd a.2 (by have := trivInst_d I gs i; omega)

theorem rootShape_degree : rootShape.degree = 3 := rfl

/-- The trivial comparison is valid. -/
theorem trivInst_valid {I : QTMTInst} (hI : I.ValidFp 3) {gs : List (List ℕ)}
    (hgs : PermsOK I.m gs) : (trivInst I gs).ValidFp 3 := by
  obtain ⟨hp, hfield, hv⟩ := hI
  refine ⟨hp, hfield, ?_⟩
  set T := trivInst I gs
  have hsub : ∀ (S S' : Submodule (ZMod I.field.p) (Fin T.D → ZMod I.field.p)), S ≤ S' :=
    fun S S' v _ => by rw [trivInst_vec I gs v]; exact S'.zero_mem
  refine
    { perms := hgs
      reps_len := by simp [T, trivInst]
      reps_wf := fun r hr => ?_
      rep := ⟨fun _ => 1, fun i _ j hj σ hσ => trivInst_mat I gs i _ _⟩
      factors := fun c hc x hx => ?_
      degree := by simp [T, trivInst, rootShape_degree]
      vecs_wf := fun v hv => ?_
      P_le_N := hsub _ _
      invariant := fun ρ _ h => ⟨hsub _ _, hsub _ _⟩
      cocycle := fun ρ _ => ⟨fun _ => 0, fun h => by simp, fun g h => by
          rw [trivInst_vec I gs (_ - _)]; exact Submodule.zero_mem _,
        fun j hj σ hσ => by rw [trivInst_vec I gs (_ - _)]; exact Submodule.zero_mem _⟩
      x_mem := by rw [trivInst_vec I gs (decVec _ _ _)]; exact Submodule.zero_mem _
      y_mem := by rw [trivInst_vec I gs (decVec _ _ _)]; exact Submodule.zero_mem _
      budget := ?_ }
  · simp only [T, trivInst, List.mem_map] at hr
    obtain ⟨_, -, rfl⟩ := hr
    refine ⟨rfl, fun i hi => ?_⟩
    rw [trivInst_d]
    rcases i with _ | _ | _ | i <;> simp [WellFormedMat]
  · simp only [T, trivInst, rootShape, List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [T, trivInst, List.length_cons, List.length_nil]
    rcases hx with rfl | rfl | rfl <;> simp
  · rw [trivInst_D]
    simp only [T, trivInst, List.append_nil, List.nil_append, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨_, -, rfl⟩ | rfl | rfl <;> simp [WellFormedVec]
  · simp [T, trivInst]

theorem trivFib_ok {x : FibIn} (hf : TInv R x.1) (hgs : PermsOK R.m x.2.2.2) :
    CallOK R (trivFib x) :=
  ⟨trivInst_valid hf.ok.1 (hf.ok.2 ▸ hgs), hf.ok.2⟩

/-- **The trivial fibre satisfies the invariant.** -/
theorem tinv_trivFib {x : FibIn} (hf : TInv R x.1) (hgs : PermsOK R.m x.2.2.2)
    (hlen : x.2.2.2.length ≤ R.L * R.L) : TInv R (trivFib x) := by
  have hL : 1 ≤ R.L := le_trans (hf.ok.1.1.one_lt.le) hf.p_le
  refine ⟨trivFib_ok hf hgs, Or.inl ⟨rfl, hL⟩, rfl, rfl, hf.m_le, hf.p_le, hlen,
    by simpa [trivFib, trivInst] using hlen, by simp [trivFib, trivInst], ?_⟩
  refine Or.inr ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun i _ => by simp [trivFib, trivInst_d], by
    simp [refDim, trivFib, trivBook, origDim], ?_⟩
  simp only [origDim, trivFib, trivBook, pow_zero]
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- **The trivial fibre has the whole group as transporter.** -/
theorem tr_trivFib {x : FibIn} (hf : TInv R x.1) (hgs : PermsOK R.m x.2.2.2) :
    tr (trivFib x) R.m = genGroup R.m x.2.2.2 := by
  have hz : ZeroN (trivFib x) :=
    (Submodule.eq_bot_iff _).2 fun v _ => trivInst_vec x.1.1 x.2.2.2 v
  exact tr_eq_grp (trivFib_ok hf hgs) hz

/-! ### One updated comparison -/

theorem tr_congr {g : CallSt} (h : g.1 = f.1) (m : ℕ) : tr g m = tr f m := by
  obtain ⟨g1, g2⟩ := g
  obtain ⟨f1, f2⟩ := f
  dsimp only at h
  subst h
  rfl

theorem grp_congr {g : CallSt} (h : g.1 = f.1) (m : ℕ) : grp g m = grp f m := by
  simp [grp, h]

/-- **A plan with one updated comparison** (`tensor:cost-recursion`): the coset `r = 1`, the quotient
call `g` on the same instance (a different bookkeeping), and the trivial fibre. -/
theorem locCorrect_one {g : CallSt} (hf : TInv R f) (hg : TInv R g) (hgf : g.1 = f.1) :
    LocCorrect R (TInv R) trivFib f (oneLoc f g) := by
  have hm : f.1.m = R.m := hf.ok.2
  have hid : PermRep R.m (idL f.1.m) 1 := hm ▸ permRep_idL
  refine ⟨fun h => by simp [oneLoc] at h, fun pl hpl => ?_⟩
  simp only [oneLoc, Option.some.injEq] at hpl
  subst hpl
  have hq : plQ f ([idL f.1.m], [g]) 0 = g := rfl
  have hr : plR ([idL f.1.m], [g]) 0 = idL f.1.m := rfl
  refine ⟨by simp, by simp, by rw [hq, grp_congr hgf], fun j hj => ?_, fun g' hg' => ?_,
    fun j hj => ?_, fun j hj a gs hpost => ?_⟩
  · simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    exact ⟨1, hid, one_mem _⟩
  · refine ⟨0, by simp, 1, hid, ?_⟩
    rw [inv_one, one_mul, hq, grp_congr hgf]
    exact tr_subsetT hf.ok hg'
  · simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    refine ⟨hg, rfl, fun r hr' h _ hrh => ?_⟩
    have hr1 : r = 1 := (show PermRep R.m (idL f.1.m) r from hr').unique hid
    subst hr1
    rw [one_mul] at hrh
    rw [hq, tr_congr hgf]
    exact hrh
  · simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    rw [hq] at hpost
    obtain ⟨⟨w', hw', hwH, hwT, gs', hgs', -, hcl⟩, hlen⟩ := hpost
    have hpgs : PermsOK R.m gs := permsOK_of_forall₂ hgs'
    refine ⟨tinv_trivFib hf hpgs (hlen a gs rfl), rfl, fun r a' hr' ha' => ?_⟩
    have hr1 : r = 1 := (show PermRep R.m (idL f.1.m) r from hr').unique hid
    subst hr1
    rw [ha'.unique hw', one_mul, tr_trivFib hf hpgs]
    ext k
    refine ⟨fun hk => ⟨hk, ?_⟩, fun hk => hk.1⟩
    rw [← closure_eq_genGroup hgs'] at hk
    have := ((hcl k).1 hk).2
    rwa [tr_congr hgf] at this

/-- The first three entries of a list of numbers sum to at most its sum. -/
theorem sum3_le_sum (l : List ℕ) : l.getD 0 0 + l.getD 1 0 + l.getD 2 0 ≤ l.sum := by
  match l with
  | [] => simp
  | [a] => simp
  | [a, b] => simp
  | a :: b :: c :: t => simp; omega

/-- **The first local step of an initial call** is correct (`tensor:the-tensor-reductions`): the recorded
reference dimensions are the current dimensions, and `d = 2 Σ_i dim A_i` satisfies
`p^d ≤ budget² ≤ L⁴`. -/
theorem locCorrect_init (hf : TInv R f) :
    LocCorrect R (TInv R) trivFib f (initLoc f) := by
  refine locCorrect_one hf ?_ rfl
  obtain ⟨hp, hfield, hv⟩ := hf.ok.1
  have hdeg : f.1.field.deg = 1 := by rw [hfield]; rfl
  have hb := hv.budget
  rw [hdeg, one_mul] at hb
  have hs : f.1.d 0 + f.1.d 1 + f.1.d 2 ≤ f.1.dims.sum := sum3_le_sum _
  have hb3 : f.1.field.p ^ (f.1.d 0 + f.1.d 1 + f.1.d 2) ≤ f.1.budget :=
    (Nat.pow_le_pow_right hp.pos hs).trans hb
  have hbL : f.1.budget ≤ R.L * R.L := by
    rcases hf.mods with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.trans (Nat.le_mul_self _)
    · exact h
  refine ⟨hf.ok, hf.mods, hf.shape, hf.P_nil, hf.m_le, hf.p_le, hf.gens_le,
    hf.c_le, hf.N_le, Or.inr ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun i hi => ?_, ?_, ?_⟩⟩
  · interval_cases i <;> simp [refDim, bookWith, dimsL]
  · simp [refDim, bookWith, dimsL, origDim]
  · simp only [origDim, bookWith, pOf]
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (hb3.trans hbL) (hb3.trans hbL)

theorem bookOK_of_init (hf : TInv R f) (hi : Initialized f) : BookOK R f := by
  rcases hf.book with h | h
  · rw [Initialized, h] at hi; simp [rootBook] at hi
  · exact h

/-- **Step G3** is correct (`tensor:G6`): the reset call has reference dimensions the
current dimensions, which satisfy `2 Σ dim A_i ≤ 2 Σ a_i ≤ d`. -/
theorem locCorrect_reset (hf : TInv R f) (hi : Initialized f) :
    LocCorrect R (TInv R) trivFib f (resetLoc f) := by
  refine locCorrect_one hf ?_ rfl
  have hb := bookOK_of_init hf hi
  have h0 := hb.dim_le 0 (by norm_num)
  have h1 := hb.dim_le 1 (by norm_num)
  have h2 := hb.dim_le 2 (by norm_num)
  have hr := hb.ref_le
  refine ⟨hf.ok, hf.mods, hf.shape, hf.P_nil, hf.m_le, hf.p_le, hf.gens_le,
    hf.c_le, hf.N_le, Or.inr ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun i hi => ?_, ?_, hb.pd_le⟩⟩
  · interval_cases i <;> simp [refDim, bookWith, dimsL]
  · simp only [origDim] at hr
    simp only [refDim, bookWith, dimsL, origDim]
    simp
    omega

end GroupIso.ThreeTensor.TTI2
