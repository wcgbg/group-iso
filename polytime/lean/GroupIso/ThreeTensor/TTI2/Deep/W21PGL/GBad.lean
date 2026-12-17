import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GCosSpec
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GNat
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GSys
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.BadOk

/-!
# The mixed general-linear pattern: the bad-tuple family

The bad-tuple family of `tensor:affine-reduction` in the mixed
general-linear pattern, when the source has a failing triple of admissible marks `(x, φ)` (`tensor:mixed-general-linear-pattern`, in the form `(ξ, u, ψ)` of `TTI2/Deep/W21PGL/GMath.lean`) of the shape of some
orientation `i` with `B_i ≠ 0` (`W21PGL.tupMG`). This is `TTI2/Deep/W19Paired/Bad.lean` and
`BadOk.lean` for these marks.

* `failG`, `badIG`, `badMG`: the first listed failing triple of the source, the candidate cosets
  `W21PGL.cosG` for it, and the first orientation with a failing triple;
* `tPassG_zero`: the triple of zero marks passes the test, so a failing triple has a nonzero
  vector or functional;
* `exists_move_nat`: a nonzero vector of an irreducible argument of dimension at least `2` is
  moved (for the dual vectors, `W19Paired.exists_move_dual`);
* `badIG_ok`: the bad-tuple family is a correct outcome with the charge of the paper
  (`W14G7P.TupleCharge`: at most `p^{6s}` cosets, `tensor:affine-reduction`), with the progress of the
  children from `W21PGL.natSmall_ofG`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module
open GroupIso.W17Bal (Ten con slcN eta0 Setting needT dim_eq_of_setting)
open GroupIso.W18Paired (jSl prj_eq op_cancel)
open GroupIso.W19Paired (exists_move_dual needT_le' exists_other_pair dims_eq min3_eq rho_invT)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp minDim)
open GroupIso.W14G7P (AltOut AltOK G7Charge)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (pairB manyB)

/-! ### The zero triple passes -/

section Zero

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b : ℕ} {D : Subgroup G}
  {A : G →* Matrix (Fin a) (Fin a) (ZMod p)} {B : G →* Matrix (Fin b) (Fin b) (ZMod p)}
  {N₀ : Matrix (Fin a) (Fin b) (ZMod p)} {Jl Jj : Set (Ten (ZMod p) m a b)} {o : Bool}

/-- **The triple of zero marks passes the test**: its projections are the identity and its
projected operators vanish, so its algebra is `𝕂`, a field, with the identity quotient and the
whole space as annihilator. -/
theorem tPassG_zero (hS : Setting D A B N₀) {need : ℕ} (hneed : need ≤ a)
    (T : Ten (ZMod p) m a b) : TPassG o D A Jl Jj N₀ need T (fun _ => 0) := by
  intro hV
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exfalso; subst h0; exact hS.ne (Matrix.ext fun r _ => r.elim0)
    · exact h0
  have hP : pvG D A Jl Jj N₀ (0 : MG (ZMod p) m a) = 1 := by
    have hv : AdmG o D A Jl Jj N₀ (0 : MG (ZMod p) m a) := hV 0
    have hU : UvG D A Jl (0 : MG (ZMod p) m a) = ⊥ := by
      rw [UvG, Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, uof_zero, kSpan_zero, bot_sup_eq]
    have hX : XvG D A Jj N₀ (0 : MG (ZMod p) m a) = ⊤ := by
      rw [eq_top_iff, ← hv.sup, hU, bot_sup_eq]
    refine prj_eq hv.disj hv.sup fun w => ⟨?_, ?_⟩
    · rw [Matrix.one_mulVec, hX]; trivial
    · rw [Matrix.one_mulVec, sub_self]; exact Submodule.zero_mem _
  have hle : tAlgG D A Jl Jj N₀ T (fun _ => 0) ≤ commSub D A := by
    refine Algebra.adjoin_le ?_
    rintro M (hM | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩)
    · exact hM
    · show pvG D A Jl Jj N₀ (0 : MG (ZMod p) m a) ∈ commSub D A
      rw [hP]; exact (commSub D A).one_mem
    · show pvG D A Jl Jj N₀ (0 : MG (ZMod p) m a) * X * pvG D A Jl Jj N₀ (0 : MG (ZMod p) m a) ∈
        commSub D A
      have : X = 0 := op_cancel hS (by
        rw [hX, Matrix.zero_mul]; exact con_zero_mark T)
      rw [this, Matrix.mul_zero, Matrix.zero_mul]; exact (commSub D A).zero_mem
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nontrivial (commSub D A) := ⟨⟨0, 1, fun h => by
    have h1 := congrArg Subtype.val h
    exact (one_ne_zero (α := Matrix (Fin a) (Fin a) (ZMod p))) (by simpa using h1.symm)⟩⟩
  let _ : DivisionRing (commSub D A) := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl (GroupIso.W16Jz.isUnit_of_mem_comm hS.irrA x h)
  have : Finite (Matrix (Fin a) (Fin a) (ZMod p)) :=
    inferInstanceAs (Finite (Fin a → Fin a → ZMod p))
  let _ : Field (commSub D A) := littleWedderburn _
  refine ⟨commSub D A, inferInstance, (Subalgebra.inclusion hle).toRingHom, ?_⟩
  have htop : GroupIso.W14T23.annKer (tAlgG D A Jl Jj N₀ T (fun _ => 0))
      (Subalgebra.inclusion hle).toRingHom = ⊤ := by
    refine eq_top_iff.2 fun u _ x hx => ?_
    have : x = 0 := Subalgebra.inclusion_injective hle (by rw [map_zero]; exact hx)
    rw [this]
    simp
  rw [htop, finrank_top, finrank_fin_fun]
  exact hneed

end Zero

/-! ### A nonzero vector is moved -/

/-- **A nonzero vector of an irreducible argument of dimension at least `2` is moved**: otherwise
its span would be a proper nonzero invariant subspace. -/
theorem exists_move_nat {g : CallSt} [Fact (pOf g).Prime] {i : ℕ} (hirr : IrredArg g i)
    (hd : 2 ≤ g.1.d i)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {u : Fin (g.1.d i) → ZMod (pOf g)} (hu : u ≠ 0) :
    ∃ σ : g.1.H, ρ i σ *ᵥ u ≠ u := by
  by_contra hc
  push Not at hc
  set W : Submodule (ZMod (pOf g)) (Fin (g.1.d i) → ZMod (pOf g)) :=
    Submodule.span (ZMod (pOf g)) {u}
  have hinv : ∀ σ : g.1.H, W.map (Matrix.toLin' (ρ i σ)) ≤ W := by
    rintro σ _ ⟨v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, Matrix.toLin'_apply, hc σ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  rcases hirr ρ hρ W hinv with h | h
  · exact hu ((Submodule.span_singleton_eq_bot).1 h)
  · have h2 : finrank (ZMod (pOf g)) W = g.1.d i := by
      rw [h, finrank_top, finrank_fin_fun]
    have : finrank (ZMod (pOf g)) W ≤ 1 := by
      have := finrank_span_le_card (R := ZMod (pOf g)) ({u} : Set (Fin (g.1.d i) → ZMod (pOf g)))
      simp only [Set.toFinset_singleton, Finset.card_singleton] at this
      exact this
    omega

/-! ### The algorithm -/

section Alg

variable (alg2 : EvalQTMTInst → TransOut) (C : ℕ)

/-- **The first listed failing triple** of marks of the shape of the orientation `i` for the
tensor `t`. -/
noncomputable def failG (I : QTMTInst) (i : ℕ) (t : FVec) : TriG :=
  ((triplesG I i (oG C I i)).find? fun S => !tupOKG C I i t S).getD
    (([], [], []), ([], [], []), ([], [], []))

/-- **The bad-tuple family for the orientation `i`.** -/
noncomputable def badIG (i : ℕ) (g : CallSt) : AltOut :=
  (none, cosG alg2 C g.1 i (failG C g.1 i g.1.x))

/-- **The bad-tuple family**: the first orientation with `B_i ≠ 0` with a failing source triple
of its shape. -/
noncomputable def badMG (g : CallSt) : AltOut :=
  if pairB C g.1 0 && tupPG C g.1 0 (oG C g.1 0) g.1.x then badIG alg2 C 0 g
  else if pairB C g.1 1 && tupPG C g.1 1 (oG C g.1 1) g.1.x then badIG alg2 C 1 g
  else badIG alg2 C 2 g

end Alg

/-- In the orientation chosen by `badMG`, the source has a failing triple. -/
theorem badMG_eq {alg2 : EvalQTMTInst → TransOut} {C : ℕ} {g : CallSt}
    (ht : tupMG C g.1 g.1.x = true) : ∃ i < 3, pairB C g.1 i = true ∧
      tupPG C g.1 i (oG C g.1 i) g.1.x = true ∧ badMG alg2 C g = badIG alg2 C i g := by
  unfold tupMG at ht
  unfold badMG
  by_cases h0 : (pairB C g.1 0 && tupPG C g.1 0 (oG C g.1 0) g.1.x) = true
  · rw [ite_eq_left h0]
    rw [Bool.and_eq_true] at h0
    exact ⟨0, by norm_num, h0.1, h0.2, rfl⟩
  · rw [ite_eq_right h0]
    by_cases h1 : (pairB C g.1 1 && tupPG C g.1 1 (oG C g.1 1) g.1.x) = true
    · rw [ite_eq_left h1]
      rw [Bool.and_eq_true] at h1
      exact ⟨1, by norm_num, h1.1, h1.2, rfl⟩
    · rw [ite_eq_right h1]
      simp only [Bool.not_eq_true] at h0 h1
      rw [h0, h1, Bool.false_or, Bool.false_or, Bool.and_eq_true] at ht
      exact ⟨2, by norm_num, ht.1, ht.2, rfl⟩

/-! ### Correctness and charge -/

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- **The bad-tuple family of the mixed general-linear pattern is correct with its charge**
(`tensor:affine-reduction`, `tensor:g7-image-budget`): at a call on which Step G7 runs, with at least two paired
pairs, if the source has a failing triple of admissible marks `(x, φ)` of the shape of the
orientation `i` (`B_i ≠ 0`), the candidate cosets `W21PGL.badIG` are a correct outcome
(`W14G7P.AltOK`) with at most `p^{6s}` cosets, and every child has small new natural constituents
on the operator argument (`W21PGL.natSmall_ofG`). -/
theorem badIG_ok {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    (hC : lcC1 ≤ C) (hf : G7Hyp R C f) (hm : manyB C (tCall C f).1 = true) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (htx : tupPG C (tCall C f).1 i (oG C (tCall C f).1 i) (tCall C f).1.x = true) :
    AltOK R (tCall C f) (badIG alg2 C i (tCall C f)) ∧
      ((badIG alg2 C i (tCall C f)).1 = none →
        G7Charge C (tCall C f) (locOf (tCall C f) (badIG alg2 C i (tCall C f)).2)) := by
  set g := tCall C f with hgdef
  have hg : TInv R g := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hSall⟩ := GroupIso.W18Paired.setup_all hC hf
  have hS := hSall i hi hpi
  have hirr : ∀ k < 3, IrredArg g k := fun k hk => hf.irr k hk
  have hj : othJ i < 3 := GroupIso.W16Jz.othJ_lt' i
  set o := oG C g.1 i with ho
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  set S := failG C g.1 i g.1.x with hSdef
  set dS := dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S with hdS
  -- the failing triple
  obtain ⟨S', hS'⟩ : ∃ S', (triplesG g.1 i o).find? (fun S => !tupOKG C g.1 i g.1.x S) =
      some S' := by
    have hsome : ((triplesG g.1 i o).find? fun S => !tupOKG C g.1 i g.1.x S).isSome := by
      rw [List.find?_isSome]
      obtain ⟨S', hS', h'⟩ := List.any_eq_true.1 htx
      exact ⟨S', hS', h'⟩
    exact Option.isSome_iff_exists.1 hsome
  have eS : S = S' := by rw [hSdef, failG, ← ho, hS', Option.getD_some]
  have hmemS : S ∈ triplesG g.1 i o := by rw [eS]; exact List.mem_of_find?_eq_some hS'
  have hfail : ¬ TPassG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
      (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) dS := by
    have hf' := List.find?_some hS'
    intro hp
    have hpT : tupOKG C g.1 i g.1.x S = true :=
      (tupOKG_iff hg hi hC hρ hirr hS g.1.x S (shO_triplesG hmemS)).2 hp
    rw [eS] at hpT
    rw [hpT] at hf'
    simp at hf'
  have hV : AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ dS := by
    by_contra hn
    exact hfail fun h => absurd h hn
  -- a mark of the triple is moved
  have hmove : ∃ k, ∃ σ : g.1.H, actG (ρ i) (ρ (othJ i)) σ (dS k) ≠ dS k := by
    obtain ⟨k, hk⟩ : ∃ k, dS k ≠ 0 := by
      by_contra h
      push Not at h
      apply hfail
      have e : dS = fun _ => 0 := funext h
      rw [e]
      exact tPassG_zero hS (needT_le' C g.1 i) _
    have hd : 2 ≤ g.1.d i := GroupIso.W13G7.two_le_of_largeCl hf.inv
      (GroupIso.W13G7.pos_of_not_zeroN hf.inv hf.nz hi) (hf.exit2 i hi)
    have hdj : 2 ≤ g.1.d (othJ i) := GroupIso.W13G7.two_le_of_largeCl hf.inv
      (GroupIso.W13G7.pos_of_not_zeroN hf.inv hf.nz hj) (hf.exit2 (othJ i) hj)
    by_cases h1 : (dS k).1 = 0
    · by_cases h2 : (dS k).2.1 = 0
      · have h3 : (dS k).2.2 ≠ 0 := fun h3 => hk (Prod.ext h1 (Prod.ext h2 h3))
        obtain ⟨σ, hσ⟩ := exists_move_dual (g := g) (hirr _ hj) hdj hρ h3
        refine ⟨k, σ, fun he => hσ ?_⟩
        have := congrArg (fun v => v.2.2) he
        rw [actG_eq] at this
        exact this
      · obtain ⟨σ, hσ⟩ := exists_move_nat (g := g) (hirr _ hj) hdj hρ h2
        refine ⟨k, σ, fun he => hσ ?_⟩
        have := congrArg (fun v => v.2.1) he
        rw [actG_eq] at this
        exact this
    · obtain ⟨σ, hσ⟩ := exists_move_dual (g := g) (hirr i hi) hd hρ h1
      refine ⟨k, σ, fun he => hσ ?_⟩
      have := congrArg Prod.fst he
      rw [actG_eq] at this
      exact this
  have hfac : GroupIso.W12T.ArgFactorAt R g i := fun ρ' hρ' σ τ he => hf.args ρ' hρ' σ τ he i hi
  have hfacJ : GroupIso.W12T.ArgFactorAt R g (othJ i) :=
    fun ρ' hρ' σ τ he => hf.args ρ' hρ' σ τ he (othJ i) hj
  obtain ⟨hcore, hgrp⟩ := cosG_spec hg hC hρ hi hirr hS halg
    (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h) hfac hfacJ hV hmove
  -- the operators and the observations
  set X : Fin 3 → Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p) :=
    fun k => decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
      (GroupIso.W19Paired.opBLc C g.1 i g.1.x (triKG S k).1 []) with hXdef
  have hX : ∀ k, X k * N₀ = con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x))
      (dS k).1 :=
    fun k => by rw [hdS, dTriG_triKG]; exact opBLc_nilG hg hi hS g.1.x _
  have hobs : obsSG C g i g.1.x S = fun k =>
      pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dS k) *
      X k * pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dS k) *
      N₀ := by
    funext k
    have hv : AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
        (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)) := by
      rw [← dTriG_triKG]; exact hV k
    rw [obsSG, obsDG_eq hg hC hρ hi hirr hS _ _ _ hv, hdS, dTriG_triKG]
  refine ⟨⟨fun g' h => by simp [badIG] at h, fun _ => hcore⟩,
    fun _ pl hpl => Or.inr (Or.inl ?_)⟩
  obtain ⟨-, hne, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
  have hne' : (cosG alg2 C g.1 i S).2.1 ≠ [] := fun h => hne (by
    show (cosG alg2 C g.1 i S).2.1.length = 0
    rw [h]; rfl)
  -- the dimensions
  obtain ⟨i', hi', hne'', hpi'⟩ := exists_other_pair hm hi hpi
  obtain ⟨hdj, hdl⟩ := dims_eq hi hi' hne'' (dim_eq_of_setting hS)
    (dim_eq_of_setting (hSall i' hi' hpi'))
  have hmin : minDim g = g.1.d i := min3_eq hi hdj hdl
  refine ⟨?_, othJ i, hj, fun j hjl => ?_⟩
  · show ((cosG alg2 C g.1 i S).2.1).length ≤ _
    rw [hmin]
    refine (cosG_len alg2 C g.1 i S).trans (le_of_eq ?_)
    rw [← hdj]
    congr 1
    ring
  · have hj' : j < (cosG alg2 C g.1 i S).2.1.length := by
      have := hjl
      simp only [GroupIso.W11DeepT.planT] at this
      exact this
    show GroupIso.W14G7P.NatSmall C g (GroupIso.ThreeTensor.TTI.plQ g
      (GroupIso.W11DeepT.planT g (cosG alg2 C g.1 i S).2.1 (cosG alg2 C g.1 i S).2.2) j) (othJ i)
    rw [(GroupIso.W11DeepT.planT_getD hj').1]
    have hcov := hcore.cover rfl
    obtain ⟨σ, hσ, hσH⟩ := hcov.reps _ (GroupIso.W11DeepT.getD_mem hj')
    obtain ⟨a, hda, ha68, hdD⟩ := GroupIso.W19NatSmall.dj_big hC hf hρ hj
    exact natSmall_ofG hC hg hf.init hirr hρ hS
      (GroupIso.W18Paired.jSl_inv hg hC hρ hi hirr _ (GroupIso.W16Jz.othL_lt' i))
      (GroupIso.W18Paired.jSl_inv hg hC hρ hi hirr _ hj)
      hda ha68 hdD hfail hX hcov.perms (fun σ' => by rw [hgrp hne' σ', hobs]) hσ hσH

end GroupIso.W21PGL
