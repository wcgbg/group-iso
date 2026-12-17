import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadPoly
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadSub
import GroupIso.ThreeTensor.TTI2.Deep.G7.Main

/-!
# The bad-tuple family: the algorithm and its correctness

The bad-tuple family of `tensor:affine-reduction` for one pair with a
smaller or equal unpaired argument `i`: when the source has a failing triple of marks (`tupB`), fix
the first listed failing triple `S` (`failS`) and return the candidate cosets of
`TTI2/Deep/W18Bal/BadCos.lean` (`W18Bal.cosB`).

* `tPass_zero`: the zero triple passes (its tuple algebra is the field `𝕂`; "For the empty tuple
  these are `𝔽` and `A`", `tensor:T2-proof`), so a failing triple has a nonzero mark;
* `exists_move_dual`: a nonzero mark of an irreducible argument of dimension at least `2` is moved
  by `H` ("The marks include a nonzero vector of a nontrivial irreducible argument. Therefore
  `K ≤ H_0 < H`", `tensor:affine-reduction`);
* `failS`, `badI`, `badWith`: the algorithm, `badWith_polyTime`;
* `badI_ok`: its outcome is correct with the charge of the paper (`W14G7P.TupleCharge`: at most
  `p^{3 d_i} ≤ p^{6 c}` cosets, `c = d_i` the least current dimension, and the children have small
  natural constituents on `V_j` by the sub-step `W18Bal.bad_natSmall`).

Not a numbered environment.
-/

namespace GroupIso.W18Bal

open Matrix Module Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall zeroC qx_polyTime)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (TCore encTCore CoreOK locOf)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp exitC minDim)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Jz (pairSp commSub)
open GroupIso.W16Pair (pairB balB unbalB unbalAt onePairB)

/-! ### The zero triple passes -/

section Zero

variable {K : Type} [Field K] [Finite K] {G : Type*} [Group G] {m a b : ℕ} {D : Subgroup G}
  {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {N₀ : Matrix (Fin a) (Fin b) K}

/-- **The zero triple passes the test**: its tuple algebra is `𝕂`, a field, with the identity
quotient and the whole space as annihilator. -/
theorem tPass_zero (hS : Setting D A B N₀) {need : ℕ} (hneed : need ≤ a) (T : Ten K m a b) :
    TPass D A N₀ need T (fun _ => 0) := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exfalso; subst h0; exact hS.ne (Matrix.ext fun r _ => r.elim0)
    · exact h0
  have hle : tAlg D A N₀ T (fun _ => 0) ≤ commSub D A := by
    refine Algebra.adjoin_le ?_
    rintro M (hM | ⟨k, hk⟩)
    · exact hM
    · have h0 : con T (0 : Fin m → K) = 0 := by simp [con]
      rw [h0] at hk
      have : M = 0 := op_unique hS (by rw [hk, Matrix.zero_mul])
      rw [this]; exact (commSub D A).zero_mem
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nontrivial (commSub D A) := ⟨⟨0, 1, fun h => by
    have h1 := congrArg Subtype.val h
    exact (one_ne_zero (α := Matrix (Fin a) (Fin a) K)) (by simpa using h1.symm)⟩⟩
  let _ : DivisionRing (commSub D A) := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl (GroupIso.W16Jz.isUnit_of_mem_comm hS.irrA x h)
  have : Finite (Matrix (Fin a) (Fin a) K) := inferInstanceAs (Finite (Fin a → Fin a → K))
  let _ : Field (commSub D A) := littleWedderburn _
  refine ⟨commSub D A, inferInstance, (Subalgebra.inclusion hle).toRingHom, ?_⟩
  have htop : GroupIso.W14T23.annKer (tAlg D A N₀ T (fun _ => 0))
      (Subalgebra.inclusion hle).toRingHom = ⊤ := by
    refine eq_top_iff.2 fun u _ x hx => ?_
    have : x = 0 := Subalgebra.inclusion_injective hle (by rw [map_zero]; exact hx)
    rw [this]
    simp
  rw [htop, finrank_top, finrank_fin_fun]
  exact hneed

end Zero

/-! ### A nonzero mark is moved -/

/-- **A nonzero mark of an irreducible argument of dimension at least `2` is moved**: otherwise its
orthogonal complement in `V_i` would be a proper nonzero invariant subspace. -/
theorem exists_move_dual {g : CallSt} [Fact (pOf g).Prime] {i : ℕ} (hirr : IrredArg g i)
    (hd : 2 ≤ g.1.d i)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {ξ : Fin (g.1.d i) → ZMod (pOf g)} (hξ : ξ ≠ 0) :
    ∃ σ : g.1.H, (ρ i σ)⁻¹ᵀ *ᵥ ξ ≠ ξ := by
  by_contra hc
  push Not at hc
  set W : Submodule (ZMod (pOf g)) (Fin (g.1.d i) → ZMod (pOf g)) :=
    GroupIso.W12T.perp (Submodule.span (ZMod (pOf g)) {ξ})
  have hfix : ∀ σ : g.1.H, (ρ i σ)ᵀ *ᵥ ξ = ξ := by
    intro σ
    have hu : IsUnit (ρ i σ).det := GroupIso.W11DeepT.isUnit_det_rho ρ i σ
    have e : (ρ i σ)ᵀ * (ρ i σ)⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
    calc (ρ i σ)ᵀ *ᵥ ξ = (ρ i σ)ᵀ *ᵥ ((ρ i σ)⁻¹ᵀ *ᵥ ξ) := by rw [hc σ]
      _ = ξ := by rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  have hinv : ∀ σ : g.1.H, W.map (Matrix.toLin' (ρ i σ)) ≤ W := by
    rintro σ _ ⟨v, hv, rfl⟩ x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hv' := hv ξ (Submodule.mem_span_singleton_self ξ)
    rw [Matrix.toLin'_apply, smul_dotProduct, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hfix σ, hv', smul_zero]
  obtain ⟨j, hj⟩ : ∃ j, ξ j ≠ 0 := by
    by_contra h; push Not at h; exact hξ (funext h)
  obtain ⟨k, hk⟩ : ∃ k : Fin (g.1.d i), k ≠ j := by
    by_cases h0 : (j : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  rcases hirr ρ hρ W hinv with h | h
  · -- `ξ_k e_j - ξ_j e_k` is a nonzero vector of `W`
    set v : Fin (g.1.d i) → ZMod (pOf g) := ξ k • Pi.single j 1 - ξ j • Pi.single k 1
    have hvW : v ∈ W := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
        Pi.smul_apply]
      ring
    rw [h, Submodule.mem_bot] at hvW
    have := congrFun hvW k
    simp [v, hk, hj] at this
  · have hm : (Pi.single j (1 : ZMod (pOf g)) : Fin (g.1.d i) → ZMod (pOf g)) ∈ W := by
      rw [h]; trivial
    have := hm ξ (Submodule.mem_span_singleton_self ξ)
    simp [dotProduct_single] at this
    exact hj this

/-! ### The algorithm -/

/-- **The first listed failing triple** of marks of the argument `i` for the tensor `t`. -/
noncomputable def failS (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : FVec × FVec × FVec :=
  ((triplesI I i).find? fun S => !passT C I i t S).getD ([], [], [])

/-- **The bad-tuple family for the unpaired argument `i`.** -/
noncomputable def badI (alg2 : EvalQTMTInst → TransOut) (C i : ℕ) (g : CallSt) : AltOut :=
  (none, cosB alg2 C g.1 i (failS C g.1 i g.1.x))

/-- **The bad-tuple family** for the unpaired argument (the unique `i` with `B_i ≠ 0`). -/
noncomputable def badWith (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (g : CallSt) : AltOut :=
  if pairB C g.1 0 then badI alg2 C 0 g else if pairB C g.1 1 then badI alg2 C 1 g
  else badI alg2 C 2 g

theorem badWith_eq {alg2 : EvalQTMTInst → TransOut} {C : ℕ} {g : CallSt} {i : ℕ} (hi : i < 3)
    (hpi : pairB C g.1 i = true) (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false) :
    badWith alg2 C g = badI alg2 C i g := by
  interval_cases i
  · simp [badWith, hpi]
  · simp [badWith, hpi, hpo 0 (by norm_num) (by norm_num)]
  · simp [badWith, hpo 0 (by norm_num) (by norm_num), hpo 1 (by norm_num) (by norm_num)]

theorem failS_polyTime {C : ℕ} (hC : lcC1 ≤ C) (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => failS C z.1 i z.2) encIT
      (encPair encFVec (encPair encFVec encFVec)) := by
  have hl := (triplesI_polyTime i).comp (fst QTMTInst.enc encFVec)
  have ht := (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
    (passT_polyTime hC i)
  simp only [Function.comp_def] at hl ht
  have hf : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (triplesI z.1 i).find? fun S => !passT C z.1 i z.2 S) encIT
      (encOption (encPair encFVec (encPair encFVec encFVec))) :=
    findWithInput (test := fun (z : QTMTInst × FVec) S => !passT C z.1 i z.2 S)
      (list := fun z => triplesI z.1 i) hl ht
  have hd : ComputableInPolyTime (fun o : Option (FVec × FVec × FVec) => o.getD ([], [], []))
      (encOption (encPair encFVec (encPair encFVec encFVec)))
      (encPair encFVec (encPair encFVec encFVec)) := by polytime
  unfold failS
  exact hd.comp hf

/-- **The bad-tuple family is computed in polynomial time** when the degree-2 algorithm is. -/
theorem badWith_polyTime {C : ℕ} (hC : lcC1 ≤ C) {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (badWith alg2 C) encCallSt encAlt := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (pairBal_polyTime hC i).comp hq
  have hB : ∀ i, ComputableInPolyTime (badI alg2 C i) encCallSt encAlt := by
    intro i
    have hS := (failS_polyTime hC i).comp (g := fun g : CallSt => (g.1, g.1.x))
      (hq.prod (qx_polyTime.comp hq))
    have hc := (cosB_polyTime hC halg2 i).comp
      (g := fun g : CallSt => (g.1, failS C g.1 i g.1.x)) (hq.prod hS)
    have h0 : ComputableInPolyTime (fun _ : CallSt => (none : Option CallSt)) encCallSt
        (encOption encCallSt) := const _
    exact h0.prod hc
  unfold badWith
  exact ComputableInPolyTime.ite (hp 0) (hB 0) (ComputableInPolyTime.ite (hp 1) (hB 1) (hB 2))

/-! ### Correctness -/

variable {R : TRoot} {C : ℕ} {f : CallSt}

theorem needT_le (I : QTMTInst) (i : ℕ) : needT C I i ≤ I.d (othJ i) := by
  unfold needT
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_div_le _ _)

/-- **The bad-tuple family is correct with its charge** (`tensor:affine-reduction`, `tensor:g7-image-budget`), given
the progress of the children (`W18Bal.bad_natSmall`, as the hypothesis `hns`). -/
theorem badI_ok {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    (hC : lcC1 ≤ C) (hf : G7Hyp R C f) (hb : balB C (tCall C f).1 = true) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C (tCall C f).1 i' = false)
    (htx : tupB C (tCall C f).1 i (tCall C f).1.x = true)
    (hns : ∀ (_ : Fact (tCall C f).1.field.p.Prime)
      (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
        (Fin ((tCall C f).1.d i)) (ZMod (tCall C f).1.field.p)),
      (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ →
      ∀ S : Fin 3 → Fin ((tCall C f).1.d i) → ZMod (tCall C f).1.field.p,
        ¬ TPass (Dh C (tCall C f) ρ) (ρ (othJ i))
          (vmat (decVec (decFp (tCall C f).1.field.p)
            ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
          (needT C (tCall C f).1 i)
          (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D
            (tCall C f).1.x)) S →
      ∀ gs : List (List ℕ), PermsOK (tCall C f).1.m gs →
        (∀ σ, σ ∈ genGroup (tCall C f).1.m gs ↔ σ ∈ (tCall C f).1.H ∧
          ∃ h : (tCall C f).1.H, h.1 = σ ∧ FixB (Dh C (tCall C f) ρ) ρ i h S
            (fun k => con (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p)
              (tCall C f).1.D (tCall C f).1.x)) (S k))) →
      ∀ (u : List ℕ) (σ : Equiv.Perm (Fin (tCall C f).1.m)), PermRep (tCall C f).1.m u σ →
        σ ∈ (tCall C f).1.H →
        GroupIso.W14G7P.NatSmall C (tCall C f) (GroupIso.W11DeepT.qT (tCall C f) gs u)
          (othJ i)) :
    AltOK R (tCall C f) (badI alg2 C i (tCall C f)) ∧
      ((badI alg2 C i (tCall C f)).1 = none →
        G7Charge C (tCall C f) (locOf (tCall C f) (badI alg2 C i (tCall C f)).2)) := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup hC hf hpi
  have hirr : ∀ k < 3, IrredArg g k := fun k hk => hf.irr k hk
  set S := failS C g.1 i g.1.x with hSdef
  set dS := GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S
  -- the failing triple
  have hfail : ¬ TPass (Dh C g ρ) (ρ (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) dS := by
    have hsome : ((triplesI g.1 i).find? fun S => !passT C g.1 i g.1.x S).isSome := by
      rw [List.find?_isSome]
      obtain ⟨S', hS', h'⟩ := List.any_eq_true.1 htx
      exact ⟨S', hS', h'⟩
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.1 hsome
    have hf' := List.find?_some hS'
    have e : S = S' := by rw [hSdef, failS, hS', Option.getD_some]
    intro hp
    have hpT : passT C g.1 i g.1.x S = true := (passT_iff hg hC hρ hi hirr hS g.1.x S).2 hp
    rw [e] at hpT
    rw [hpT] at hf'
    simp at hf'
  -- a mark of the triple is moved
  have hmove : ∃ k, ∃ σ : g.1.H, (ρ i σ)⁻¹ᵀ *ᵥ dS k ≠ dS k := by
    obtain ⟨k, hk⟩ : ∃ k, dS k ≠ 0 := by
      by_contra h
      push Not at h
      apply hfail
      have e : dS = fun _ => 0 := funext h
      rw [e]
      exact tPass_zero hS (needT_le g.1 i) _
    have hd : 2 ≤ g.1.d i := GroupIso.W13G7.two_le_of_largeCl hf.inv
      (GroupIso.W13G7.pos_of_not_zeroN hf.inv hf.nz hi) (hf.exit2 i hi)
    obtain ⟨σ, hσ⟩ := exists_move_dual (g := g) (hirr i hi) hd hρ hk
    exact ⟨k, σ, hσ⟩
  have hfac : GroupIso.W12T.ArgFactorAt R g i := fun ρ' hρ' σ τ he => hf.args ρ' hρ' σ τ he i hi
  obtain ⟨hcore, hgrp⟩ := cosB_spec hg hC hρ hi hirr hpo hS halg
    (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h) hfac hmove
  refine ⟨⟨fun g' h => by simp [badI] at h, fun _ => hcore⟩, fun _ pl hpl => Or.inr (Or.inl ?_)⟩
  obtain ⟨-, hne, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  have hne' : (cosB alg2 C g.1 i S).2.1 ≠ [] := fun h => hne (by
    show (cosB alg2 C g.1 i S).2.1.length = 0
    rw [h]; rfl)
  -- the dimensions
  have hdim : g.1.d (othJ i) = g.1.d (othL i) := dim_eq_of_setting hS
  have hun : unbalAt C g.1 i = false := by
    have h1 : unbalB C g.1 = false := by
      unfold balB at hb; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb; exact hb.2
    unfold unbalB at h1
    have h2 : onePairB C g.1 = true := by
      unfold balB at hb; simp only [Bool.and_eq_true] at hb; exact hb.1
    rw [h2, Bool.true_and] at h1
    simp only [Bool.or_eq_false_iff] at h1
    interval_cases i
    · exact h1.1.1
    · exact h1.1.2
    · exact h1.2
  have hle : g.1.d i ≤ g.1.d (othJ i) := by
    unfold unbalAt at hun
    rw [hpi, Bool.true_and] at hun
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hun
    omega
  have hmin : minDim g = g.1.d i := by
    unfold minDim
    have hJ := hle
    have hL : g.1.d i ≤ g.1.d (othL i) := hdim ▸ hle
    interval_cases i <;> simp [othJ, othL] at hJ hL ⊢ <;> omega
  refine ⟨?_, othJ i, GroupIso.W16Jz.othJ_lt' i, fun j hj => ?_⟩
  · show ((cosB alg2 C g.1 i S).2.1).length ≤ _
    refine (cosB_len alg2 C g.1 i S).trans (Nat.pow_le_pow_right hg.ok.1.1.pos ?_)
    rw [hmin]; omega
  · have hj' : j < (cosB alg2 C g.1 i S).2.1.length := by
      have := hj
      simp only [GroupIso.W11DeepT.planT] at this
      exact this
    show GroupIso.W14G7P.NatSmall C g (GroupIso.ThreeTensor.TTI.plQ g
      (GroupIso.W11DeepT.planT g (cosB alg2 C g.1 i S).2.1 (cosB alg2 C g.1 i S).2.2) j) (othJ i)
    rw [(GroupIso.W11DeepT.planT_getD hj').1]
    have hcov := hcore.cover rfl
    obtain ⟨σ, hσ, hσH⟩ := hcov.reps _ (GroupIso.W11DeepT.getD_mem hj')
    exact hns _ ρ hρ dS hfail _ hcov.perms (hgrp hne') _ σ hσ hσH

end GroupIso.W18Bal
