import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Bound
import GroupIso.ThreeTensor.TTI2.Deep.T.T0Full

/-!
# The loss in `ν` of Step T1

`tensor:g7-offdiagonal-progress` (`tensor:what-matching-contraction-operators-forces`) for the observation of Step T1 (`tensor:T1`), with its charge in `tensor:g7-image-budget`:

* `cosT1_stab`: the group of the cosets of Step T1 fixes the mark `v` and the contraction
  `C_v(T)` (from the specification of the degree-2 comparisons, as in `W11DeepT.cosT1_ok`);
* `notSame_of`: an isomorphism of two occurrences of the same type for the selected product of
  `g` intertwines the selected product of the rotated call (perfect modulo `O_p`), so the type
  comparison of Step T0 at the rotated call detects the types of `g`;
* `t1_bound`: the bound `2 c(g) + 256 ν(child) ≤ 256 ν(g)` from an equivariant map of rank at least
  `c(g)/64` between two occurrences of different types (`nuSel_qT_le`, `W17Nu.nu_eq_nuSel_of`);
* `t1_progress_of`: the statement of `W17Nu.t1_progress`.

Not a numbered environment.
-/

namespace GroupIso.W18Nu

open Matrix Module
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf genGroup_le compress compress_spec closure_eq_genGroup
  permsOK_of_forall₂)
open GroupIso.ThreeTensor.TTI (TRoot plQ rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.MatrixGroup (GLin Vec liftGroup opc)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W14Run (occIdx occMat SameType reps nu occDim)
open GroupIso.W14G7P (nuSel)
open GroupIso.W12Cubic (Dh)
open GroupIso.W11DeepT (qT CoverOK cosT1 ansT1 actA actC t1With firstMark rkB evalInst2
  coset_iff contr)
open GroupIso.W5Deep (sgT sgT_ok)

variable {R : TRoot}

/-- **The group of the cosets of Step T1 fixes the mark and the contraction** (`tensor:T1`): every element of `⟨gs⟩` for the generators `gs` of `cosT1 alg2 f.1 v` lies in the
stabilizer of `v` and of `C_v(T)` in `H`. -/
theorem cosT1_stab (C₀ : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {f : CallSt} (hf : TInv R f) (v : FVec) [Fact (pOf f).Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) :
    ∀ σ ∈ genGroup f.1.m (cosT1 alg2 f.1 v).2.2, ∃ h : f.1.H, h.1 = σ ∧
      actA ρ h (decVec (decFp (pOf f)) (f.1.d 0) v) = decVec (decFp (pOf f)) (f.1.d 0) v ∧
      actC ρ h (contr f.1.d (decVec (decFp (pOf f)) (f.1.d 0) v)
          (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)) =
        contr f.1.d (decVec (decFp (pOf f)) (f.1.d 0) v)
          (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x) := by
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hs3 : 3 ≤ f.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  set dv := decVec (decFp (pOf f)) (f.1.d 0) v with hdv
  set dT := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x with hdT
  set dT' := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y with hdT'
  set Cv := contr f.1.d dv dT with hCv
  set S : Set (Equiv.Perm (Fin f.1.m)) :=
    {σ | ∃ h : f.1.H, h.1 = σ ∧ actA ρ h dv = dv ∧ actC ρ h Cv = Cv} with hS
  set Tw : FVec → Set (Equiv.Perm (Fin f.1.m)) := fun w =>
    {σ | ∃ h : f.1.H, h.1 = σ ∧ actA ρ h dv = decVec (decFp (pOf f)) (f.1.d 0) w ∧
      actC ρ h Cv = contr f.1.d (decVec (decFp (pOf f)) (f.1.d 0) w) dT'} with hTw
  have hspec : ∀ w, TransOutSpec f.1.H (Tw w) (alg2 (evalInst2 f.1 v w)) := by
    intro w
    have hval := GroupIso.W11DeepT.valid2 hf.ok.1 hs3 v w 0 0 C₀
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2 : Tw w = (evalInst2 f.1 v w).base.Trans
        (decFp (evalInst2 f.1 v w).base.field.p) ρ ch := by
      ext σ; exact (GroupIso.W11DeepT.trans2_iff rfl v w hch σ).symm
    rw [h2]; exact h1
  have hgrp : ∀ w u gs, alg2 (evalInst2 f.1 v w) = some (u, gs) →
      ∃ gs' : List (Equiv.Perm (Fin f.1.m)), List.Forall₂ (PermRep f.1.m) gs gs' ∧
        ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} → h ∈ S := by
    intro w u gs he
    have hsp := hspec w
    rw [he] at hsp
    obtain ⟨u', hu', huH, ⟨h0, rfl, ha0, hc0⟩, gs', hgs', hgsH, hcl⟩ := hsp
    refine ⟨gs', hgs', fun h hh => ?_⟩
    obtain ⟨hH, h1, rfl', h2, h3⟩ := (hcl h).1 hh
    refine ⟨⟨h, hH⟩, rfl, ?_⟩
    have e : h1 = h0 * ⟨h, hH⟩ := Subtype.ext rfl'
    subst e
    exact (coset_iff ρ ha0 hc0 _).1 ⟨h2, h3⟩
  have hgs0 : PermsOK f.1.m ((ansT1 alg2 f.1 v).headD ([], [])).2 ∧
      ∀ σ ∈ genGroup f.1.m ((ansT1 alg2 f.1 v).headD ([], [])).2, σ ∈ S := by
    rcases hAe : ansT1 alg2 f.1 v with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup f.1.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, GroupIso.W11DeepT.actA_one ρ _, GroupIso.W11DeepT.actC_one ρ _⟩
    · simp only [List.headD_cons]
      have hmem : (u, gs) ∈ ansT1 alg2 f.1 v := by rw [hAe]; exact List.mem_cons_self
      obtain ⟨w, -, hw⟩ := List.mem_filterMap.1 hmem
      obtain ⟨gs', hgs', hcl⟩ := hgrp w u gs hw
      refine ⟨permsOK_of_forall₂ hgs', fun σ hσ => ?_⟩
      rw [← closure_eq_genGroup hgs'] at hσ
      exact hcl σ hσ
  obtain ⟨-, hcg, -⟩ := compress_spec sgT_ok hgs0.1
  intro σ hσ
  have hσ' : σ ∈ genGroup f.1.m ((ansT1 alg2 f.1 v).headD ([], [])).2 := by
    rw [← hcg]; exact hσ
  exact hgs0.2 σ hσ'

/-- **The bound of Step T1 from an equivariant map of large rank** between two occurrences of
different types (`nuSel_qT_le`; `tensor:g7-offdiagonal-progress`, `tensor:g7-image-budget`: `2c ≤ 128 ρ ≤ 256 (ν - ν')`). -/
theorem t1_bound {C : ℕ} {g : CallSt} (hT : GroupIso.W12Glue.TIn R C g) (hC : lcC1 ≤ C)
    {us gs : List (List ℕ)} (hc : CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us)
    [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {a b : Fin 6} (hab : ¬ SameType C g a b)
    (Cm : Matrix (Fin (g.1.d (occIdx b))) (Fin (g.1.d (occIdx a))) (ZMod (pOf g)))
    (hCm : ∀ h : g.1.H, h.1 ∈ genGroup g.1.m gs → occMat g ρ b h * Cm = Cm * occMat g ρ a h)
    (hrk : GroupIso.W12G7.minDim g ≤ 64 * Cm.rank) :
    2 * GroupIso.W12G7.minDim g + 256 * nuSel C (qT g gs u) ≤ 256 * nuSel C g := by
  have h1 := nuSel_qT_le hT hC hc hu hρ hab (Matrix.toLin' Cm) fun h hh v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hCm h hh]
  have h2 : finrank (ZMod (pOf g)) (LinearMap.range (Matrix.toLin' Cm)) = Cm.rank := rfl
  have h3 : nu C g = nuSel C g :=
    GroupIso.W17Nu.nu_eq_nuSel_of hT.tinv hC hT.init hT.irr hT.prim hT.exit hT.np
  omega

/-- **A type comparison at a call with the same group detects the types of `g`**: if every element
of `D'` is an element of the second derived subgroup of `H` times an element acting trivially on
the arguments, and no isomorphism of the occurrences `a`, `b` intertwines `D'`, then `a` and `b`
have different types for the selected product of `g` (`sameType_derived`). -/
theorem notSame_of {C : ℕ} {g : CallSt} (hT : GroupIso.W12Glue.TIn R C g) (hC : lcC1 ≤ C)
    [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {a b : Fin 6} (D' : Set g.1.H)
    (hD' : ∀ x ∈ D', ∃ d ∈ ⁅⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆,
        ⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆⁆,
      ∃ n : g.1.H, (∀ k < 3, ρ k n = 1) ∧ x = d * n)
    (hno : ¬ ∃ e : (Fin (g.1.d (occIdx a)) → ZMod (pOf g)) ≃ₗ[ZMod (pOf g)]
        (Fin (g.1.d (occIdx b)) → ZMod (pOf g)),
      ∀ x ∈ D', ∀ v, e (occMat g ρ a x *ᵥ v) = occMat g ρ b x *ᵥ e v) :
    ¬ SameType C g a b := by
  intro hs
  obtain ⟨e, he⟩ := sameType_derived hT hC hρ hs
  refine hno ⟨e, fun x hx v => ?_⟩
  obtain ⟨d, hd, n, hn, rfl⟩ := hD' x hx
  have hn1 : ∀ k < 3, ρ k n⁻¹ = 1 := fun k hk => by
    have := congrArg (ρ k) (inv_mul_cancel n)
    rwa [map_mul, hn k hk, mul_one, map_one] at this
  have hn' : ∀ c : Fin 6, occMat g ρ c n = 1 := fun c => by
    unfold occMat
    split_ifs
    · exact hn _ (GroupIso.W17Nu.occIdx_lt c)
    · rw [hn1 _ (GroupIso.W17Nu.occIdx_lt c), Matrix.transpose_one]
  have hmul : ∀ c : Fin 6, occMat g ρ c (d * n) = occMat g ρ c d := fun c => by
    have := (occHom g ρ c).map_mul d n
    simp only [occHom, MonoidHom.coe_mk, OneHom.coe_mk, hn' c, Matrix.toLin'_one] at this
    exact Matrix.toLin'.injective this
  rw [hmul, hmul]
  exact he d hd v

/-- **The preimage of the selected product is the second derived subgroup up to elements acting
trivially on the arguments** (`Dh_perf`, `occ_opc`). -/
theorem Dh_triv {C : ℕ} {f : CallSt} (hT : GroupIso.W12Glue.TIn R C f) (hC : lcC1 ≤ C)
    [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) :
    ∀ x ∈ Dh C f ρ, ∃ d ∈ ⁅⁅(⊤ : Subgroup f.1.H), (⊤ : Subgroup f.1.H)⁆,
        ⁅(⊤ : Subgroup f.1.H), (⊤ : Subgroup f.1.H)⁆⁆,
      ∃ n : f.1.H, (∀ k < 3, ρ k n = 1) ∧ x = d * n := by
  intro x hx
  obtain ⟨d, hd, n, hn, he⟩ := Dh_perf hT.tinv hC hρ x hx
  refine ⟨d, Subgroup.commutator_mono (Subgroup.commutator_mono le_top le_top)
    (Subgroup.commutator_mono le_top le_top) hd, n, fun k hk => ?_, he⟩
  have := occ_opc hT hρ hn ⟨k, by omega⟩
  have hk' : (⟨k, by omega⟩ : Fin 6).val < 3 := hk
  have hidx : occIdx ⟨k, by omega⟩ = k := Nat.mod_eq_of_lt hk
  unfold occMat at this
  rw [ite_eq_left hk'] at this
  rw [hidx] at this
  exact this

/-- **Step T0 found different types**: no isomorphism `A₂ → A₃^* = V_3`, i.e. from the dual of
`V_2` (the module `2`) to `V_1` (the module `1`), intertwines `D̂` (`W13T.sameType_none`). -/
theorem no_iso_of {C : ℕ} {f : CallSt} (hT : GroupIso.W12Glue.TIn R C f) (hC : lcC1 ≤ C)
    [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hnone : GroupIso.W13T.sameType C f.1 = none) :
    ¬ ∃ e : (Fin (f.1.d 2) → ZMod f.1.field.p) ≃ₗ[ZMod f.1.field.p]
        (Fin (f.1.d 1) → ZMod f.1.field.p),
      ∀ x ∈ (Dh C f ρ : Set f.1.H), ∀ v, e ((ρ 2 x⁻¹)ᵀ *ᵥ v) = ρ 1 x *ᵥ e v := by
  rintro ⟨e, he⟩
  set N := LinearMap.toMatrix' (e : (Fin (f.1.d 2) → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p]
    (Fin (f.1.d 1) → ZMod f.1.field.p)) with hN
  have hNe : Matrix.toLin' N = (e : (Fin (f.1.d 2) → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p]
      (Fin (f.1.d 1) → ZMod f.1.field.p)) := Matrix.toLin'_toMatrix' _
  refine GroupIso.W13T.sameType_none hT.tinv hC hρ hT.irr hnone
    (GroupIso.W14T23.irredD_of_tIn hT hC hρ) (hT.pos 1 (by norm_num)) ⟨N, ?_, ?_, ?_⟩
  · have := e.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    exact this.symm
  · show finrank _ (LinearMap.range N.mulVecLin) = f.1.d 1
    rw [← Matrix.toLin'_apply', hNe, LinearEquiv.range, finrank_top, Module.finrank_fin_fun]
  · intro x hx
    have h1 : N * (ρ 2 x⁻¹)ᵀ = ρ 1 x * N := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply, hNe,
        Matrix.toLin'_apply, Matrix.toLin'_apply]
      exact he x hx v
    have h2 : (ρ 2 x⁻¹)ᵀ * (ρ 2 x)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
    rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- **The children of an outcome of Step T1** at a call `g` (the cosets computed at a call `g''`
with the frame of `g` up to the positions): the outcome is the family of cosets of a mark `v`
passing the rank test, and every child is a restricted comparison of `g` in one of its cosets. -/
theorem t1_child {alg2 : EvalQTMTInst → TransOut} {g g'' : CallSt}
    {o : GroupIso.W11DeepT.TCore} (ht1 : t1With alg2 g'' = some o)
    {pl : GroupIso.ThreeTensor.TTI.TPlan} (hpl : (GroupIso.W11DeepT.locOf g o).1 = some pl)
    {j : ℕ} (hj : j < pl.1.length) :
    ∃ v, rkB g''.1 g''.1.x v = true ∧ o = cosT1 alg2 g''.1 v ∧
      ∃ u ∈ o.2.1, plQ g pl j = qT g o.2.2 u := by
  unfold t1With at ht1
  rcases ex : firstMark g''.1 g''.1.x with _ | v <;>
    rcases ey : firstMark g''.1 g''.1.y with _ | v' <;>
    simp only [ex, ey, Option.elim, Option.some.injEq, reduceCtorEq] at ht1
  · subst ht1; simp [GroupIso.W11DeepT.locOf] at hpl
  · subst ht1; simp [GroupIso.W11DeepT.locOf] at hpl
  · subst ht1
    refine ⟨v, List.find?_some ex, rfl, ?_⟩
    have hl : GroupIso.W11DeepT.locOf g (cosT1 alg2 g''.1 v) =
        GroupIso.W11DeepT.locT g (cosT1 alg2 g''.1 v).2.1 (cosT1 alg2 g''.1 v).2.2 := rfl
    rw [hl] at hpl
    by_cases h0 : (cosT1 alg2 g''.1 v).2.1.length = 0
    · rw [GroupIso.W11DeepT.locT_nil h0] at hpl; simp at hpl
    rw [GroupIso.W11DeepT.locT_cons h0] at hpl
    simp only [Option.some.injEq] at hpl
    subst hpl
    have hj' : j < (cosT1 alg2 g''.1 v).2.1.length := by
      simpa [GroupIso.W11DeepT.planT] using hj
    refine ⟨_, GroupIso.Deg2.Alg.getD_mem_of_lt hj' [], (GroupIso.W11DeepT.planT_getD hj').1⟩

/-- A matrix fixed under `C ↦ A C Bᵀ` intertwines `B'ᵀ` and `A` when `B' B = 1`. -/
theorem stab_conv {K : Type*} [CommRing K] {m n : ℕ} {A : Matrix (Fin m) (Fin m) K}
    {B B' : Matrix (Fin n) (Fin n) K} {Cm : Matrix (Fin m) (Fin n) K} (h : A * Cm * Bᵀ = Cm)
    (hB : B' * B = 1) : A * Cm = Cm * B'ᵀ := by
  have h1 : Bᵀ * B'ᵀ = 1 := by rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  calc A * Cm = A * Cm * (Bᵀ * B'ᵀ) := by rw [h1, Matrix.mul_one]
    _ = Cm * B'ᵀ := by rw [← Matrix.mul_assoc, h]

/-- **Step T1 at the permuted call**: the outcome is correct, the group of its cosets fixes the
contraction `C_v(T)`, and the rank test gives `dim A₁ ≤ 64 rank C_v(T)`. -/
theorem t1_rot_facts {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) {C : ℕ}
    {g'' : CallSt} (hT'' : GroupIso.W12Glue.TIn R C g'') [Fact (pOf g'').Prime]
    {ρ'' : (i : ℕ) → g''.1.H →* Matrix (Fin (g''.1.d i)) (Fin (g''.1.d i)) (ZMod (pOf g''))}
    (hρ'' : g''.1.RepOK (decFp (pOf g'')) ρ'') {v : FVec}
    (ht1 : t1With alg2 g'' = some (cosT1 alg2 g''.1 v)) (hv : rkB g''.1 g''.1.x v = true) :
    GroupIso.W11DeepT.CoreOK R g'' (cosT1 alg2 g''.1 v) ∧
    (∀ h : g''.1.H, h.1 ∈ genGroup g''.1.m (cosT1 alg2 g''.1 v).2.2 →
      ρ'' 1 h * contr g''.1.d (decVec (decFp (pOf g'')) (g''.1.d 0) v)
          (decVec (decFp (pOf g'')) (shapeDim g''.1.d rootShape) g''.1.x) * (ρ'' 2 h)ᵀ =
        contr g''.1.d (decVec (decFp (pOf g'')) (g''.1.d 0) v)
          (decVec (decFp (pOf g'')) (shapeDim g''.1.d rootShape) g''.1.x)) ∧
    g''.1.d 0 ≤ 64 * (contr g''.1.d (decVec (decFp (pOf g'')) (g''.1.d 0) v)
          (decVec (decFp (pOf g'')) (shapeDim g''.1.d rootShape) g''.1.x)).rank := by
  have hnf : GroupIso.W11DeepT.NoFixed g'' := GroupIso.W11DeepT.noFixed_of_irred
    (hT''.irr 0 (by norm_num)) (GroupIso.W12Glue.two_le_of_largeCl hT''.tinv
      (hT''.pos 0 (by norm_num)) (hT''.exit 0 (by norm_num)))
  have h1 := GroupIso.W11DeepT.t1_spec C₀ halg hT''.tinv hT''.ord (hT''.pos 0 (by norm_num)) hnf
    (GroupIso.W12Glue.argFactor_of_all hT''.fac)
  refine ⟨h1.1 _ ht1, fun h hh => ?_, (GroupIso.W11DeepT.rkB_iff rfl _ v).1 hv⟩
  obtain ⟨h', he, -, hc⟩ := cosT1_stab C₀ halg hT''.tinv v hρ'' h.1 hh
  rw [show h' = h from Subtype.ext he] at hc
  exact hc

open GroupIso.W13T (rotC rotI rotRep repOK_rotRep) in
/-- **The loss in `ν` of a high-rank contraction of Step T1** (the statement of
`W17Nu.t1_progress`; `tensor:g7-offdiagonal-progress`, `tensor:what-matching-contraction-operators-forces`, for the observation
of Step T1, `tensor:T1`; its charge, `tensor:g7-image-budget`). -/
theorem t1_progress_of : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (C₀ : ℕ)
    (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut),
    (∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∀ (R : TRoot) (g : CallSt) (o : GroupIso.W11DeepT.TCore),
      GroupIso.W12Glue.TIn R C g → GroupIso.W12Glue.TIn R C (GroupIso.W14T23.permC g) →
      (GroupIso.W14T23.permC g).1.d 0 ≤ (GroupIso.W14T23.permC g).1.d 1 →
      (GroupIso.W14T23.permC g).1.d 0 ≤ (GroupIso.W14T23.permC g).1.d 2 →
      GroupIso.W13T.sameType C (GroupIso.W14T23.permC g).1 = none →
      GroupIso.W11DeepT.t1With alg2 (GroupIso.W14T23.permC g) = some o →
      ∀ pl, (GroupIso.W11DeepT.locOf g o).1 = some pl → ∀ j < pl.1.length,
        2 * GroupIso.W12G7.minDim g + 256 * GroupIso.W14G7P.nuSel C (plQ g pl j) ≤
          256 * GroupIso.W14G7P.nuSel C g := by
  refine ⟨lcC1, fun C hC C₀ alg2 halg R g o hT hT'' hd1 hd2 hnone ht1 pl hpl j hj => ?_⟩
  obtain ⟨v, hv, rfl, u, hu, hpj⟩ := t1_child ht1 hpl hj
  rw [hpj]
  have : Fact (pOf g).Prime := ⟨hT.tinv.ok.1.1⟩
  obtain ⟨ρ, hρ⟩ := hT.tinv.ok.1.2.2.rep
  have h3 : 3 ≤ g.1.dims.length := GroupIso.W13T.dims3_of_tinv hT.tinv
  by_cases h0 : g.1.d 0 ≤ g.1.d 1 ∧ g.1.d 0 ≤ g.1.d 2
  · -- the call itself: `A₂ = V_1^*`, `A₃^* = V_2`
    have e : GroupIso.W14T23.permC g = g := ite_eq_left h0
    rw [e] at hT'' ht1 hnone hv hu ⊢
    obtain ⟨hcore, hstab, hrk⟩ := t1_rot_facts halg hT'' hρ ht1 hv
    have hc := hcore.cover rfl
    have hab : ¬ SameType C g (5 : Fin 6) (1 : Fin 6) := by
      refine notSame_of hT hC hρ (Dh C g ρ : Set g.1.H) (Dh_triv hT hC hρ) ?_
      exact no_iso_of hT hC hρ hnone
    have hrk' : GroupIso.W12G7.minDim g ≤ 64 * (contr g.1.d (decVec (decFp (pOf g)) (g.1.d 0) v)
        (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x)).rank := by
      unfold GroupIso.W12G7.minDim
      have : min (g.1.d 0) (min (g.1.d 1) (g.1.d 2)) = g.1.d 0 := by omega
      rw [this]; exact hrk
    set Cv := contr g.1.d (decVec (decFp (pOf g)) (g.1.d 0) v)
        (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x) with hCv
    have hCm : ∀ h : g.1.H, h.1 ∈ genGroup g.1.m (cosT1 alg2 g.1 v).2.2 →
        ρ 1 h * Cv = Cv * (ρ 2 h⁻¹)ᵀ := fun h hh =>
      stab_conv (hstab h hh) (by rw [← map_mul, inv_mul_cancel, map_one])
    exact t1_bound (a := (5 : Fin 6)) (b := (1 : Fin 6)) hT hC hc hu hρ hab Cv
      (fun h hh => hCm h hh) hrk'
  by_cases h1 : g.1.d 1 ≤ g.1.d 2
  · -- the call rotated once: `A₂ = V_2^*`, `A₃^* = V_0`
    have e : GroupIso.W14T23.permC g = rotC g := (ite_eq_right h0).trans (ite_eq_left h1)
    rw [e] at hT'' ht1 hnone hv hu hd1 hd2 ⊢
    have : Fact (rotC g).1.field.p.Prime := ‹Fact (pOf g).Prime›
    have hρ'' : (rotC g).1.RepOK (decFp (pOf g)) (rotRep g.1 ρ) :=
      repOK_rotRep g.1 (decFp (pOf g)) h3 hρ
    obtain ⟨hcore, hstab, hrk⟩ := t1_rot_facts halg hT'' hρ'' ht1 hv
    have hc := (GroupIso.W13T.coreOK_of_rotC hT.tinv hT.init hT.ord hcore).cover rfl
    have hab : ¬ SameType C g (3 : Fin 6) (2 : Fin 6) := by
      refine notSame_of hT hC hρ (Dh C (rotC g) (rotRep g.1 ρ) : Set (rotC g).1.H)
        (fun x hx => ?_) ?_
      · obtain ⟨d, hd, n, hn, he⟩ := Dh_triv hT'' hC hρ'' x hx
        refine ⟨d, hd, n, fun k hk => ?_, he⟩
        interval_cases k
        · exact hn 2 (by norm_num)
        · exact hn 0 (by norm_num)
        · exact hn 1 (by norm_num)
      · exact no_iso_of hT'' hC hρ'' hnone
    set Cv : Matrix (Fin (g.1.d 2)) (Fin (g.1.d 0)) (ZMod (pOf g)) :=
      contr (rotC g).1.d (decVec (decFp (pOf g)) ((rotC g).1.d 0) v)
        (decVec (decFp (pOf g)) (shapeDim (rotC g).1.d rootShape) (rotC g).1.x) with hCv
    have hCm : ∀ h : g.1.H, h.1 ∈ genGroup g.1.m (cosT1 alg2 (rotC g).1 v).2.2 →
        ρ 2 h * Cv = Cv * (ρ 0 h⁻¹)ᵀ := fun h hh =>
      stab_conv (hstab h hh) (by
        show (ρ 0) h⁻¹ * (ρ 0) h = 1
        rw [← map_mul, inv_mul_cancel, map_one])
    have hd0 : (rotC g).1.d 0 = g.1.d 1 := rfl
    have hd1' : (rotC g).1.d 1 = g.1.d 2 := rfl
    have hd2' : (rotC g).1.d 2 = g.1.d 0 := rfl
    have hrk' : GroupIso.W12G7.minDim g ≤ 64 * Cv.rank := by
      unfold GroupIso.W12G7.minDim
      have : min (g.1.d 0) (min (g.1.d 1) (g.1.d 2)) = g.1.d 1 := by omega
      rw [this, ← hd0]; exact hrk
    exact t1_bound (a := (3 : Fin 6)) (b := (2 : Fin 6)) hT hC hc hu hρ hab Cv
      (fun h hh => hCm h hh) hrk'
  · -- the call rotated twice: `A₂ = V_0^*`, `A₃^* = V_1`
    have e : GroupIso.W14T23.permC g = rotC (rotC g) := (ite_eq_right h0).trans (ite_eq_right h1)
    rw [e] at hT'' ht1 hnone hv hu hd1 hd2 ⊢
    have hT1 := GroupIso.W13T.tIn_rotC hT
    have : Fact (rotC (rotC g)).1.field.p.Prime := ‹Fact (pOf g).Prime›
    have h3' : 3 ≤ (rotI g.1).dims.length := by
      rw [GroupIso.W13T.rotI_dims_length g.1 h3]; exact h3
    have hρ'' : (rotC (rotC g)).1.RepOK (decFp (pOf g)) (rotRep (rotI g.1) (rotRep g.1 ρ)) :=
      repOK_rotRep (rotI g.1) (decFp (pOf g)) h3' (repOK_rotRep g.1 (decFp (pOf g)) h3 hρ)
    obtain ⟨hcore, hstab, hrk⟩ := t1_rot_facts halg hT'' hρ'' ht1 hv
    have hc := (GroupIso.W13T.coreOK_of_rotC hT.tinv hT.init hT.ord
      (GroupIso.W13T.coreOK_of_rotC hT1.tinv hT1.init hT1.ord hcore)).cover rfl
    have hab : ¬ SameType C g (4 : Fin 6) (0 : Fin 6) := by
      refine notSame_of hT hC hρ
        (Dh C (rotC (rotC g)) (rotRep (rotI g.1) (rotRep g.1 ρ)) : Set (rotC (rotC g)).1.H)
        (fun x hx => ?_) ?_
      · obtain ⟨d, hd, n, hn, he⟩ := Dh_triv hT'' hC hρ'' x hx
        refine ⟨d, hd, n, fun k hk => ?_, he⟩
        interval_cases k
        · exact hn 1 (by norm_num)
        · exact hn 2 (by norm_num)
        · exact hn 0 (by norm_num)
      · exact no_iso_of hT'' hC hρ'' hnone
    set Cv : Matrix (Fin (g.1.d 0)) (Fin (g.1.d 1)) (ZMod (pOf g)) :=
      contr (rotC (rotC g)).1.d (decVec (decFp (pOf g)) ((rotC (rotC g)).1.d 0) v)
        (decVec (decFp (pOf g)) (shapeDim (rotC (rotC g)).1.d rootShape) (rotC (rotC g)).1.x)
      with hCv
    have hCm : ∀ h : g.1.H, h.1 ∈ genGroup g.1.m (cosT1 alg2 (rotC (rotC g)).1 v).2.2 →
        ρ 0 h * Cv = Cv * (ρ 1 h⁻¹)ᵀ := fun h hh =>
      stab_conv (hstab h hh) (by
        show (ρ 1) h⁻¹ * (ρ 1) h = 1
        rw [← map_mul, inv_mul_cancel, map_one])
    have hd0 : (rotC (rotC g)).1.d 0 = g.1.d 2 := rfl
    have hd1' : (rotC (rotC g)).1.d 1 = g.1.d 0 := rfl
    have hd2' : (rotC (rotC g)).1.d 2 = g.1.d 1 := rfl
    have hrk' : GroupIso.W12G7.minDim g ≤ 64 * Cv.rank := by
      unfold GroupIso.W12G7.minDim
      have : min (g.1.d 0) (min (g.1.d 1) (g.1.d 2)) = g.1.d 2 := by omega
      rw [this, ← hd0]; exact hrk
    exact t1_bound (a := (4 : Fin 6)) (b := (0 : Fin 6)) hT hC hc hu hρ hab Cv
      (fun h hh => hCm h hh) hrk'

end GroupIso.W18Nu
