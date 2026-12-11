import GroupIso.ThreeTensor.TTI2.Deep.T.T23

/-!
# Step T0 with Steps T2 and T3: the outcome function of the tensor reductions

Step T0 of Algorithm `tensor:algorithm` (`tensor:T0`) with Steps T1–T4 (`tensor:tensor-reductions`),
assembled from

* the permutation of the positions (`W13T.reord`, `tensor:T0`), so that `dim A₁` is least;
* the type comparison of Step T0 (`W13T.sameType`, `tensor:T0`);
* Steps T1 and T4 for different types (`W13T.core14 (W11DeepT.t1With alg2) W13Glue.t4A`, `tensor:T1`, `tensor:tensor-reductions`);
* Steps T2 and T3, then Step T4 after Step T3(c), for the same type (`core23 t23`, `tensor:tensor-reductions`), for an algorithm `t23` meeting `T23OK` (`t23_exists`, `TTI2/Deep/T/T23.lean`).

`t0With C alg2 t23 f`, in the shape of `W13Glue.T0Spec`: `none` when `dim A₁` is least and Step T0
finds different types (the dispatcher continues with Step T1, `W11DeepT.t1With alg2`, and Step T4,
`W13Glue.t4A`, as `W3Deep.g7Full` does); otherwise the outcome of the remaining steps on the
permuted call.

* `t0With_spec`: `t0With` meets `W13Glue.T0Spec` on every input of the tensor reductions.
* `t0With_charge`: the charges of its outcomes (`T0Charge`, from `tensor:g7-image-budget`, `tensor:paying-repeated-choices-marked-images`).
* `irredD_of_tIn`: on an input of the tensor reductions, `A₂` is irreducible under the selected
  classical product (`W13T.IrredD`, `tensor:T2-proof`), so different types (`sameType = none`)
  mean that there is no equivariant bijection `A₂ → A₃^*` (`no_iota_of_tIn`).
* `t0_exists`: the polynomial-time `t0` with these properties.

Not a numbered environment; proved from `t23_exists`.
-/

namespace GroupIso.W14T23

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (Ordinary TCore encTCore CoreOK contr t1With)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType core14 reord rotC T4OK)
open GroupIso.W13Glue (t4A T0Spec)

/-! ### The algorithm -/

/-- **Steps T2 and T3, then Step T4 after Step T3(c)** (`tensor:tensor-reductions`). -/
noncomputable def core23 (t23 : CallSt → Option TCore) (g : CallSt) : TCore :=
  (t23 g).elim (t4A g) id

/-- **The steps after the permutation of Step T0** (`tensor:tensor-reductions`): Steps T1 and T4 for
different types, Steps T2–T4 for the same type. -/
noncomputable def coreT0 (C : ℕ) (alg2 : EvalQTMTInst → TransOut) (t23 : CallSt → Option TCore)
    (g : CallSt) : TCore :=
  (sameType C g.1).elim (core14 (t1With alg2) t4A g) fun _ => core23 t23 g

/-- **Step T0 with Steps T2 and T3** in the shape of `W13Glue.T0Spec` (`tensor:tensor-reductions`):
`none` when `dim A₁` is least and the types differ (continue at Step T1), the outcome of Steps
T2–T4 when `dim A₁` is least and the types agree, and otherwise the outcome of the remaining steps
on the permuted call. -/
noncomputable def t0With (C : ℕ) (alg2 : EvalQTMTInst → TransOut) (t23 : CallSt → Option TCore)
    (f : CallSt) : Option TCore :=
  if f.1.d 0 ≤ f.1.d 1 ∧ f.1.d 0 ≤ f.1.d 2 then
    (sameType C f.1).elim none fun _ => some (core23 t23 f)
  else some (reord (coreT0 C alg2 t23) f)

/-! ### The permuted call -/

variable {R : TRoot} {C : ℕ}

theorem reord_eq (core : CallSt → TCore) (f : CallSt) : reord core f = core (permC f) := by
  unfold reord permC
  split_ifs <;> rfl

theorem permC_of_le {f : CallSt} (h : f.1.d 0 ≤ f.1.d 1 ∧ f.1.d 0 ≤ f.1.d 2) : permC f = f := by
  unfold permC; simp only [h, and_self, ↓reduceIte]

theorem tIn_permC {f : CallSt} (hT : TIn R C f) : TIn R C (permC f) := by
  unfold permC
  split_ifs
  · exact hT
  · exact GroupIso.W13T.tIn_rotC hT
  · exact GroupIso.W13T.tIn_rotC (GroupIso.W13T.tIn_rotC hT)

theorem le_permC (f : CallSt) :
    (permC f).1.d 0 ≤ (permC f).1.d 1 ∧ (permC f).1.d 0 ≤ (permC f).1.d 2 := by
  unfold permC
  split_ifs with h0 h1
  · exact h0
  · show f.1.d 1 ≤ f.1.d 2 ∧ f.1.d 1 ≤ f.1.d 0
    omega
  · show f.1.d 2 ≤ f.1.d 0 ∧ f.1.d 2 ≤ f.1.d 1
    omega

theorem permC_eq (f : CallSt) :
    permC f = f ∨ permC f = rotC f ∨ permC f = rotC (rotC f) := by
  unfold permC
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem permC_x_ne_zero {f : CallSt} (hT : TIn R C f)
    (hx : decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0) :
    decVec (decFp (pOf (permC f))) (permC f).1.D (permC f).1.x ≠ 0 := by
  rcases permC_eq f with e | e | e <;> rw [e]
  · exact hx
  · exact GroupIso.W13T.rotC_x_ne_zero hT.tinv hx
  · exact GroupIso.W13T.rotC_x_ne_zero (GroupIso.W13T.tIn_rotC hT).tinv
      (GroupIso.W13T.rotC_x_ne_zero hT.tinv hx)

theorem permC_y_ne_zero {f : CallSt} (hT : TIn R C f)
    (hy : decVec (decFp (pOf f)) f.1.D f.1.y ≠ 0) :
    decVec (decFp (pOf (permC f))) (permC f).1.D (permC f).1.y ≠ 0 := by
  rcases permC_eq f with e | e | e <;> rw [e]
  · exact hy
  · exact GroupIso.W13T.rotC_y_ne_zero hT.tinv hy
  · exact GroupIso.W13T.rotC_y_ne_zero (GroupIso.W13T.tIn_rotC hT).tinv
      (GroupIso.W13T.rotC_y_ne_zero hT.tinv hy)

/-! ### Step T4 -/

/-- **Step T4 `W13Glue.t4A` meets its specification** (`W12T.t4_spec`). -/
theorem t4OK_t4A : T4OK t4A := by
  intro R f hf hord hirr1 hirr2 hfac1 hfac2 hx hrk
  exact GroupIso.W12T.t4_spec (can := GroupIso.W13Glue.canA)
    (fun q n b Ms _ hb => GroupIso.W13Glue.canA_spec q n b Ms hb) (C := GroupIso.W13Glue.frC)
    GroupIso.W13Glue.frA_spec hf hord hirr1 hirr2 hfac1 hfac2 hx hrk

/-- **Step T4 returns at most one coset** (`tensor:T5`). -/
theorem t4A_len (g : CallSt) : (t4A g).2.1.length ≤ 1 := by
  have h : ∀ (m : ℕ) (a : TransOut), (GroupIso.W12T.coreOf m a).2.1.length ≤ 1 := by
    intro m a
    rcases a with _ | ⟨u, gs⟩ <;> simp [GroupIso.W12T.coreOf]
  unfold t4A GroupIso.W12T.t4With
  split_ifs <;> exact h _ _

/-! ### Step T1 lists at most `p^{dim A₁}` cosets -/

/-- **Step T1 lists at most `p^{dim A₁}` cosets** (`tensor:T1`: "there are at most `p^{a_1}`"). -/
theorem t1With_len {alg2 : EvalQTMTInst → TransOut} {g : CallSt} {o : TCore}
    (h : t1With alg2 g = some o) : o.2.1.length ≤ pOf g ^ g.1.d 0 := by
  unfold t1With at h
  rcases e1 : GroupIso.W11DeepT.firstMark g.1 g.1.x with _ | v <;>
    rcases e2 : GroupIso.W11DeepT.firstMark g.1 g.1.y with _ | w <;>
    simp only [e1, e2, Option.elim, Option.some.injEq, reduceCtorEq] at h
  · subst h; simp
  · subst h; simp
  · subst h
    show ((GroupIso.W11DeepT.ansT1 alg2 g.1 v).map Prod.fst).length ≤ _
    rw [List.length_map]
    exact (List.length_filterMap_le _ _).trans (length_allVecs_le _ _ _)

/-! ### Irreducibility of `A₂` under the selected classical product -/

/-- **On an input of the tensor reductions, `A₂` is irreducible under `D`** (`tensor:T2-proof`:
"The current argument is one natural module for the selected classical product `D`"; for
`C ≥ lcC1`, from `W13Cover.arg_D` with the exit of Step G2 and the multiplicity one of Step G5). -/
theorem irredD_of_tIn {g : CallSt} (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) : GroupIso.W13T.IrredD C g ρ := by
  have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 1 = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hT.exit 1 (by norm_num)
    exact hT.np 1 (by norm_num) ⟨sg, w, hloc, hcls, hbig, by omega⟩
  obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hT.tinv (by norm_num : (1 : ℕ) < 3)
    (hT.irr 1 (by norm_num)) (hT.prim 1 (by norm_num)) hC hT.init (hT.exit 1 (by norm_num))
    hmult hρ
  intro W hW
  refine hD W fun h hh v hv => ?_
  exact hW h hh ⟨v, hv, rfl⟩

/-- **Different types mean no equivariant bijection** (`tensor:T0`): on an input of the
tensor reductions, if the type comparison of Step T0 has no output, there is no `D`-equivariant
bijection `ι : A₂ → A₃^*` (`W13T.sameType_none` with `irredD_of_tIn`). -/
theorem no_iota_of_tIn {g : CallSt} (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (h : sameType C g.1 = none) :
    ¬ ∃ N : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 2)) (ZMod g.1.field.p),
      g.1.d 1 = g.1.d 2 ∧ N.rank = g.1.d 1 ∧
        ∀ x ∈ GroupIso.W12Cubic.Dh C g ρ, ρ 1 x * N * (ρ 2 x)ᵀ = N :=
  GroupIso.W13T.sameType_none hT.tinv hC hρ hT.irr h (irredD_of_tIn hT hC hρ)
    (hT.pos 1 (by norm_num))

/-! ### Correctness -/

/-- On an input of the tensor reductions with the same type, `dim A₂ = dim A₃`
(`W13T.sameType_some`). -/
theorem d12_of_same {g : CallSt} (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hs : sameType C g.1 ≠ none) : g.1.d 1 = g.1.d 2 := by
  have : Fact g.1.field.p.Prime := ⟨hT.tinv.ok.1.1⟩
  obtain ⟨ρ, hρ⟩ := hT.tinv.ok.1.2.2.rep
  obtain ⟨η, hη⟩ := Option.ne_none_iff_exists'.1 hs
  exact (GroupIso.W13T.sameType_some hT.tinv hC hρ hT.irr hη).1

/-- **Steps T2–T4 give a correct outcome with its charge** on an input of the tensor reductions
with nonzero tensors, `dim A₁` least and the same type. -/
theorem core23_ok {t23 : CallSt → Option TCore} (h23 : T23OK R C t23) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    {g : CallSt} (hT : TIn R C g) (h01 : g.1.d 0 ≤ g.1.d 1) (h02 : g.1.d 0 ≤ g.1.d 2)
    (hx : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0) (hy : decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0)
    (hs : sameType C g.1 ≠ none) :
    CoreOK R g (core23 t23 g) ∧ Charge23 R C g (core23 t23 g) := by
  obtain ⟨hsome, hnone⟩ := h23 g hT h01 h02 hx hy hs
  unfold core23
  rcases e : t23 g with _ | o
  · have hrk := hnone e
    have hd := d12_of_same hT hC hs
    have hp1 := hT.pos 1 (by norm_num)
    refine ⟨t4OK_t4A R g hT.tinv hT.ord (hT.irr 1 (by norm_num)) (hT.irr 2 (by norm_num))
      (hT.fac 1 (by norm_num)) (hT.fac 2 (by norm_num)) hx fun a => ?_,
      Or.inr (Or.inl (t4A_len g))⟩
    have h1 : 32 * (contr g.1.d a (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape)
      g.1.x)).rank ≤ g.1.d 1 := (hrk a).1
    constructor <;> omega
  · exact hsome o e

/-- **The steps after the permutation give a correct outcome** on an input of the tensor
reductions with nonzero tensors and `dim A₁` least. -/
theorem coreT0_ok {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {t23 : CallSt → Option TCore} (h23 : T23OK R C t23) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    {g : CallSt} (hT : TIn R C g) (h01 : g.1.d 0 ≤ g.1.d 1) (h02 : g.1.d 0 ≤ g.1.d 2)
    (hx : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0) (hy : decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0) :
    CoreOK R g (coreT0 C alg2 t23 g) := by
  unfold coreT0
  rcases e : sameType C g.1 with _ | η
  · exact GroupIso.W13T.core14_ok halg t4OK_t4A hT h01 h02 hx
  · exact (core23_ok h23 hC hT h01 h02 hx hy (by rw [e]; simp)).1

/-- **Step T0 with Steps T2 and T3 meets `W13Glue.T0Spec`** on every input of the tensor
reductions (`tensor:tensor-reductions`). -/
theorem t0With_spec {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {t23 : CallSt → Option TCore} (h23 : T23OK R C t23) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    {g : CallSt} (hT : TIn R C g) : T0Spec R (t0With C alg2 t23) g := by
  intro hx hy
  unfold t0With
  split_ifs with hmin
  · rcases e : sameType C g.1 with _ | η
    · simp only [Option.elim]
      exact ⟨fun o ho => by simp at ho, fun _ => hmin⟩
    · simp only [Option.elim]
      refine ⟨fun o ho => ?_, fun ho => by simp at ho⟩
      simp only [Option.some.injEq] at ho
      subst ho
      exact (core23_ok h23 hC hT hmin.1 hmin.2 hx hy (by rw [e]; simp)).1
  · refine ⟨fun o ho => ?_, fun ho => by simp at ho⟩
    simp only [Option.some.injEq] at ho
    subst ho
    exact GroupIso.W13T.reord_ok (fun g' hT' h01 h02 hx' hy' =>
      coreT0_ok halg h23 hC hT' h01 h02 hx' hy') hT hx hy

/-! ### The charges -/

/-- **The charge of the steps after the permutation** at a call with `dim A₁` least. -/
theorem coreT0_charge {alg2 : EvalQTMTInst → TransOut}
    {t23 : CallSt → Option TCore} (h23 : T23OK R C t23) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    {g : CallSt} (hT : TIn R C g) (h01 : g.1.d 0 ≤ g.1.d 1) (h02 : g.1.d 0 ≤ g.1.d 2)
    (hx : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0) (hy : decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0) :
    ChargeOut R C alg2 g (coreT0 C alg2 t23 g) := by
  refine ⟨hT, h01, h02, ?_⟩
  unfold coreT0
  rcases e : sameType C g.1 with _ | η
  · simp only [Option.elim]
    rcases e1 : t1With alg2 g with _ | o
    · have hc : core14 (t1With alg2) t4A g = t4A g := by unfold core14; rw [e1]; rfl
      rw [hc]
      exact Or.inr (Or.inr (t4A_len g))
    · have hc : core14 (t1With alg2) t4A g = o := by unfold core14; rw [e1]; rfl
      rw [hc]
      exact Or.inl ⟨trivial, rfl, t1With_len e1⟩
  · simp only [Option.elim]
    exact Or.inr (Or.inl ⟨by simp, (core23_ok h23 hC hT h01 h02 hx hy (by rw [e]; simp)).2⟩)

/-- **The charges of Step T0 with Steps T1–T4** (`T0Charge`, from `tensor:g7-image-budget`,
`tensor:paying-repeated-choices-marked-images`) on every input of the tensor reductions. -/
theorem t0With_charge {alg2 : EvalQTMTInst → TransOut}
    {t23 : CallSt → Option TCore} (h23 : T23OK R C t23) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    {g : CallSt} (hT : TIn R C g) : T0Charge R C alg2 (t0With C alg2 t23) g := by
  intro hx hy
  have hT' := tIn_permC hT
  have hle := le_permC g
  have hx' := permC_x_ne_zero hT hx
  have hy' := permC_y_ne_zero hT hy
  unfold t0With
  split_ifs with hmin
  · rw [permC_of_le hmin]
    rcases e : sameType C g.1 with _ | η
    · simp only [Option.elim]
      exact ⟨fun _ => ⟨hmin.1, hmin.2, trivial⟩, fun o ho => by simp at ho⟩
    · simp only [Option.elim]
      refine ⟨fun ho => by simp at ho, fun o ho => ?_⟩
      simp only [Option.some.injEq] at ho
      subst ho
      exact ⟨hT, hmin.1, hmin.2, Or.inr (Or.inl ⟨by rw [e]; simp,
        (core23_ok h23 hC hT hmin.1 hmin.2 hx hy (by rw [e]; simp)).2⟩)⟩
  · refine ⟨fun ho => by simp at ho, fun o ho => ?_⟩
    simp only [Option.some.injEq] at ho
    subst ho
    rw [reord_eq]
    exact coreT0_charge h23 hC hT' hle.1 hle.2 hx' hy'

/-! ### Polynomial time -/

theorem core23_polyTime {t23 : CallSt → Option TCore}
    (h : ComputableInPolyTime t23 encCallSt (encOption encTCore)) :
    ComputableInPolyTime (core23 t23) encCallSt encTCore :=
  optionElimWithInput (encB := encTCore) (body := fun _ o => o) h GroupIso.W13Glue.t4A_polyTime
    (snd _ _)

theorem coreT0_polyTime (hC : GroupIso.W9Deep.lcC1 ≤ C) {alg2 : EvalQTMTInst → TransOut}
    (h2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {t23 : CallSt → Option TCore} (h : ComputableInPolyTime t23 encCallSt (encOption encTCore)) :
    ComputableInPolyTime (coreT0 C alg2 t23) encCallSt encTCore := by
  have hs : ComputableInPolyTime (fun g : CallSt => sameType C g.1) encCallSt
      (encOption QTMTInst.encFVec) := (GroupIso.W13T.sameType_polyTime hC).comp (fst _ _)
  have h1 := GroupIso.W11DeepT.t1With_polyTime h2
  have h14 : ComputableInPolyTime (core14 (t1With alg2) t4A) encCallSt encTCore :=
    optionElimWithInput (encB := encTCore) (body := fun _ o => o) h1 GroupIso.W13Glue.t4A_polyTime
      (snd _ _)
  have h23 := core23_polyTime h
  exact optionElimWithInput (value := fun g : CallSt => sameType C g.1)
    (body := fun g _ => core23 t23 g) hs h14 (h23.comp (fst _ _))

theorem t0With_polyTime (hC : GroupIso.W9Deep.lcC1 ≤ C) {alg2 : EvalQTMTInst → TransOut}
    (h2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {t23 : CallSt → Option TCore} (h : ComputableInPolyTime t23 encCallSt (encOption encTCore)) :
    ComputableInPolyTime (t0With C alg2 t23) encCallSt (encOption encTCore) := by
  have hs : ComputableInPolyTime (fun g : CallSt => sameType C g.1) encCallSt
      (encOption QTMTInst.encFVec) := (GroupIso.W13T.sameType_polyTime hC).comp (fst _ _)
  have h23 := core23_polyTime h
  have hl : ComputableInPolyTime
      (fun f : CallSt => (sameType C f.1).elim none fun _ => some (core23 t23 f)) encCallSt
      (encOption encTCore) :=
    optionElimWithInput (value := fun g : CallSt => sameType C g.1)
      (body := fun g _ => some (core23 t23 g)) hs (const _) ((optionSome _).comp (h23.comp (fst _ _)))
  have hr := (optionSome _).comp (GroupIso.W13T.reord_polyTime (coreT0_polyTime hC h2 h))
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1 := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2' := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  unfold t0With
  clear hs h23 h2 h
  polytime

/-! ### The theorem -/

/-- **Step T0 with Steps T2 and T3, with the charges of its outcomes** (`tensor:tensor-reductions`;
`tensor:tensor-reduction`, proof of `tensor:tensor-details`; the charges of `tensor:g7-image-budget`,
`tensor:paying-repeated-choices-marked-images`). For every threshold constant `C ≥ lcC1` and every polynomial-time algorithm `alg2`
of `transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`, threshold `C₀`; Step T1 is
`W11DeepT.t1With alg2`), there is a polynomial-time outcome function `t0` such that, on every
input of the tensor reductions (`W12Glue.TIn`),

* `t0` meets the specification `W13Glue.T0Spec` of Step T0 with Steps T2 and T3 (the `t0` of
  `W3Deep.g7_core_run`), and
* its outcomes carry the charges `T0Charge` used by the cost argument: `t0 g = none` only for
  different types with `dim A₁` least (so the dispatcher's Step T1 matches a contraction between
  different types; `no_iota_of_tIn`), and every outcome, at the permuted call, is an outcome of
  Step T1 between different types (at most `p^{dim A₁}` cosets), a same-type tuple choice (at most
  `p^{3 dim A₁}` cosets of the stabilizer of a triple failing the test of Step T2), a complete
  answer, or at most one coset.

Proved from `t23_exists` (Steps T2 and T3). -/
theorem t0_exists : ∀ C ≥ GroupIso.W9Deep.lcC1, ∀ (C₀ : ℕ) (alg2 : EvalQTMTInst → TransOut),
    ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut →
    (∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∃ t0 : CallSt → Option TCore,
      ComputableInPolyTime t0 encCallSt (encOption encTCore) ∧
      (∀ R g, TIn R C g → T0Spec R t0 g) ∧
      (∀ R g, TIn R C g → T0Charge R C alg2 t0 g) := by
  intro C hC C₀ alg2 hpt halg
  obtain ⟨t23, h23P, h23⟩ := t23_exists C hC C₀ alg2 hpt halg
  exact ⟨t0With C alg2 t23, t0With_polyTime hC hpt h23P,
    fun R g hT => t0With_spec halg (h23 R) hC hT, fun R g hT => t0With_charge (h23 R) hC hT⟩

end GroupIso.W14T23
