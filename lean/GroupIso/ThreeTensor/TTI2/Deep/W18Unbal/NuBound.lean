import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Bound
import GroupIso.ThreeTensor.TTI2.Deep.G7.Main

/-!
# The bound on `ν` at the comparison of Step G7

`W18Nu.nuSel_qT_le` (`tensor:g7-offdiagonal-progress`, proof of `tensor:g7-offdiagonal-progress`) is
stated on an input of the tensor reductions (`W12Glue.TIn`), which is an ordinary comparison. The
comparison `g = W9Deep.tCall C f` of Step G7 on which the high-rank marked family of
`tensor:g7-unbalanced-pairing` works has translations in `J(Z)`, so it is not ordinary; but the
proof of `W18Nu.nuSel_qT_le` uses only the invariant, the initialization, and the facts on the
arguments (irreducible, primitive, large classical components of multiplicity one). This file
restates it under exactly these hypotheses (`GIn`), which hold at `tCall C f` for every call `f`
on which Step G7 runs (`gIn_tCall`):

* `GIn`, `gIn_tCall`: the hypotheses, and that they hold at the comparison of Step G7;
* `occ_irr_g`, `sameType_derived_g`, `occ_opc_g`, `Dh_triv_g`: as `W18Nu.occ_irr`,
  `W18Nu.sameType_derived`, `W18Nu.occ_opc`, `W18Nu.Dh_triv`;
* `nuSel_qT_le_g`: as `W18Nu.nuSel_qT_le`;
* `notSame_of_g`: as `W18Nu.notSame_of`;
* `nu_eq_nuSel_g`: `W14Run.nu = W14G7P.nuSel` there (`W17Nu.nu_eq_nuSel_of`).

The proofs are those of `TTI2/Deep/W18Nu/Occ.lean`, `Bound.lean` and `T1.lean`, with `GIn` in
place of `W12Glue.TIn`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf genGroup_le)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.MatrixGroup (GLin Vec liftGroup opc)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W14Run (occIdx occMat SameType reps nu occDim)
open GroupIso.W14G7P (nuSel selD withDual typeSum IsoSQ)
open GroupIso.W12Cubic (Dh)
open GroupIso.W11DeepT (qT CoverOK)
open GroupIso.W17Nu (occEmb occPrj occDecomp occ_equivariant occIdx_lt)
open GroupIso.W18Nu

/-- **The hypotheses of the bound on `ν`**: the invariant, the initialization, and irreducible,
primitive arguments that are natural modules of large classical components (`W11Deep.G2Exit`) of
multiplicity one (`¬ W7Deep.G5Paper`); the part of `W12Glue.TIn` that the proof of
`W18Nu.nuSel_qT_le` uses. -/
structure GIn (R : TRoot) (C : ℕ) (g : CallSt) : Prop where
  tinv : TInv R g
  init : Initialized g
  irr : ∀ k < 3, IrredArg g k
  prim : ∀ k < 3, PrimArg g k
  exit : GroupIso.W11Deep.G2Exit C g
  np : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C g k

/-- **The hypotheses hold at the comparison of Step G7.** -/
theorem gIn_tCall {R : TRoot} {C : ℕ} {f : CallSt} (hf : GroupIso.W12G7.G7Hyp R C f) :
    GIn R C (tCall C f) where
  tinv := tinv_tCall hf.inv C
  init := hf.init
  irr := fun k hk => (GroupIso.W12G7.irred_tCall k).2 (hf.irr k hk)
  prim := hf.prim
  exit := hf.exit2
  np := hf.paper

section GIn

variable {R : TRoot} {C : ℕ} {g : CallSt} (hT : GIn R C g) (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
include hT hC hρ

/-- The arguments are irreducible and nontrivial under `D̂` (`W13Cover.arg_D`; as
`W18Nu.arg_D_tIn`). -/
theorem arg_D_g {k : ℕ} (hk : k < 3) :
    (∀ W : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p),
      (∀ h, h ∈ Dh C g ρ → ∀ v ∈ W, ρ k h *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∃ h, h ∈ Dh C g ρ ∧ ∃ v, ρ k h *ᵥ v ≠ v := by
  have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hT.exit k hk
    exact hT.np k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  exact GroupIso.W13Cover.arg_D hT.tinv hk (hT.irr k hk) (hT.prim k hk) hC hT.init
    (hT.exit k hk) hmult hρ

/-- **Every occurrence is irreducible under `D̂`** (as `W18Nu.occ_irr`). -/
theorem occ_irr_g (a : Fin 6) :
    ∀ N : Submodule (ZMod (pOf g)) (Fin (g.1.d (occIdx a)) → ZMod (pOf g)),
      (∀ d ∈ Dh C g ρ, ∀ v ∈ N, occHom g ρ a d v ∈ N) → N = ⊥ ∨ N = ⊤ := by
  intro N hN
  have hA := (arg_D_g hT hC hρ (GroupIso.W17Nu.occIdx_lt a)).1
  by_cases ha : a.val < 3
  · refine hA N fun h hh v hv => ?_
    have := hN h hh v hv
    rwa [occHom_apply, GroupIso.W14Run.occMat, ite_eq_left_of_eq_true _ _ (eq_true ha)] at this
  · refine GroupIso.W17Nu.dual_irr (fun j : Dh C g ρ => ρ (occIdx a) j.1)
      (fun j : Dh C g ρ => (ρ (occIdx a) j.1⁻¹)ᵀ)
      (fun j => ⟨⟨j.1⁻¹, (Dh C g ρ).inv_mem j.2⟩, by simp⟩)
      (fun W hW => hA W fun h hh v hv => hW ⟨h, hh⟩ v hv) N fun j v hv => ?_
    have := hN j.1 j.2 v hv
    rwa [occHom_apply, GroupIso.W14Run.occMat, ite_eq_right_of_eq_false _ _ (eq_false ha)] at this

/-- **An isomorphism of two occurrences of the same type intertwines the second derived subgroup
of `H`** (`W18Nu.kappa`; as `W18Nu.sameType_derived`). -/
theorem sameType_derived_g {a b : Fin 6} (hab : SameType C g a b) :
    ∃ e : (Fin (g.1.d (occIdx a)) → ZMod (pOf g)) ≃ₗ[ZMod (pOf g)]
        (Fin (g.1.d (occIdx b)) → ZMod (pOf g)),
      ∀ h : g.1.H, h ∈ ⁅⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆,
          ⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆⁆ →
        ∀ v, e (occMat g ρ a h *ᵥ v) = occMat g ρ b h *ᵥ e v := by
  obtain ⟨e, he⟩ := hab inferInstance ρ hρ
  refine ⟨e, fun h hh v => ?_⟩
  have := kappa (occHom g ρ a) (occHom g ρ b) (Dh C g ρ) (Dh_normal hT.tinv hC hρ)
    (occ_irr_g hT hC hρ b) e (fun d hd v => by
      rw [occHom_apply, occHom_apply]; exact he d hd v) h hh v
  rwa [occHom_apply, occHom_apply] at this

omit hC in
/-- **The elements acting jointly in `O_p` act trivially on the occurrences** (as
`W18Nu.occ_opc`). -/
theorem occ_opc_g {n : g.1.H} (hn : rhoJ ρ n ∈ opc (GJ g.1)) (a : Fin 6) :
    occMat g ρ a n = 1 := by
  have hv := hT.tinv.ok.1.2.2
  have hirr : ∀ k < 3, ∀ W : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p),
      (∀ h : g.1.H, W.map (Matrix.toLin' (ρ k h)) ≤ W) → W = ⊥ ∨ W = ⊤ :=
    fun k hk => hT.irr k hk ρ hρ
  have hn' : rhoJ ρ n⁻¹ ∈ opc (GJ g.1) := by rw [map_inv]; exact (opc (GJ g.1)).inv_mem hn
  have h1 : ∀ {z : g.1.H}, rhoJ ρ z ∈ opc (GJ g.1) → ρ (occIdx a) z = 1 := fun hz =>
    opc_blocks hρ hv.reps_len hv.perms (dims3 hT.tinv) (GroupIso.W17Nu.occIdx_lt a)
      (hirr _ (GroupIso.W17Nu.occIdx_lt a)) hz
  by_cases ha : a.val < 3
  · rw [GroupIso.W14Run.occMat, ite_eq_left_of_eq_true _ _ (eq_true ha)]; exact h1 hn
  · rw [GroupIso.W14Run.occMat, ite_eq_right_of_eq_false _ _ (eq_false ha), h1 hn',
      Matrix.transpose_one]

/-- **The preimage of the selected product is the second derived subgroup up to elements acting
trivially on the arguments** (as `W18Nu.Dh_triv`). -/
theorem Dh_triv_g :
    ∀ x ∈ Dh C g ρ, ∃ d ∈ ⁅⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆,
        ⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆⁆,
      ∃ n : g.1.H, (∀ k < 3, ρ k n = 1) ∧ x = d * n := by
  intro x hx
  obtain ⟨d, hd, n, hn, he⟩ := Dh_perf hT.tinv hC hρ x hx
  refine ⟨d, Subgroup.commutator_mono (Subgroup.commutator_mono le_top le_top)
    (Subgroup.commutator_mono le_top le_top) hd, n, fun k hk => ?_, he⟩
  have := occ_opc_g hT hρ hn ⟨k, by omega⟩
  have hk' : (⟨k, by omega⟩ : Fin 6).val < 3 := hk
  have hidx : occIdx ⟨k, by omega⟩ = k := Nat.mod_eq_of_lt hk
  unfold occMat at this
  rw [ite_eq_left hk'] at this
  rw [hidx] at this
  exact this

/-- **Different types from the absence of an intertwining isomorphism** (as `W18Nu.notSame_of`):
if every element of `D'` is an element of the second derived subgroup of `H` times an element
acting trivially on the arguments, and no isomorphism of the occurrences `a`, `b` intertwines
`D'`, then `a` and `b` have different types. -/
theorem notSame_of_g {a b : Fin 6} (D' : Set g.1.H)
    (hD' : ∀ x ∈ D', ∃ d ∈ ⁅⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆,
        ⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆⁆,
      ∃ n : g.1.H, (∀ k < 3, ρ k n = 1) ∧ x = d * n)
    (hno : ¬ ∃ e : (Fin (g.1.d (occIdx a)) → ZMod (pOf g)) ≃ₗ[ZMod (pOf g)]
        (Fin (g.1.d (occIdx b)) → ZMod (pOf g)),
      ∀ x ∈ D', ∀ v, e (occMat g ρ a x *ᵥ v) = occMat g ρ b x *ᵥ e v) :
    ¬ SameType C g a b := by
  intro hs
  obtain ⟨e, he⟩ := sameType_derived_g hT hC hρ hs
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

end GIn

/-- **On the comparison of Step G7 the two forms of `ν` agree** (`W17Nu.nu_eq_nuSel_of`). -/
theorem nu_eq_nuSel_g {R : TRoot} {C : ℕ} {g : CallSt} (hT : GIn R C g) (hC : lcC1 ≤ C) :
    nu C g = nuSel C g :=
  GroupIso.W17Nu.nu_eq_nuSel_of hT.tinv hC hT.init hT.irr hT.prim hT.exit hT.np

/-- **The bound on `ν` at a restricted comparison keeping an equivariant map between two
occurrences of different types** (`tensor:g7-offdiagonal-progress`, proof of `tensor:g7-offdiagonal-progress`; as `W18Nu.nuSel_qT_le`, under `GIn`). -/
theorem nuSel_qT_le_g {R : TRoot} {C : ℕ} {g : CallSt} (hT : GIn R C g) (hC : lcC1 ≤ C)
    {us gs : List (List ℕ)} (hc : CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us)
    [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {a b : Fin 6} (hab : ¬ SameType C g a b)
    (ψ : (Fin (g.1.d (occIdx a)) → ZMod (pOf g)) →ₗ[ZMod (pOf g)]
      (Fin (g.1.d (occIdx b)) → ZMod (pOf g)))
    (hψ : ∀ h : g.1.H, h.1 ∈ genGroup g.1.m gs →
      ∀ v, ψ (occMat g ρ a h *ᵥ v) = occMat g ρ b h *ᵥ ψ v) :
    nuSel C (qT g gs u) + finrank (ZMod (pOf g)) (LinearMap.range ψ) ≤ nu C g := by
  classical
  set c := qT g gs u with hcd
  have hcT : TInv R c := GroupIso.W11DeepT.tinv_qT hT.tinv hT.init hc hu
  have hpc : Fact c.1.field.p.Prime := ‹Fact (pOf g).Prime›
  have hvc := hcT.ok.1.2.2
  obtain ⟨ρc, hρc⟩ := hvc.rep
  set S := liftGroup (GJ c.1) (dG C c.1) with hSd
  -- the action of the selected classical product of `c`
  let σ : S →* Module.End (ZMod c.1.field.p) (GroupIso.W17Nu.WW c.1) := wdHom.comp S.subtype
  have hnu : nuSel C c = typeSum (fun γ : S => σ γ) := rfl
  let E : Subgroup S := (⁅⁅S, S⁆, ⁅S, S⁆⁆).subgroupOf S
  let O : Subgroup S := (opc (GJ c.1)).subgroupOf S
  have hcS : ∀ A B : Subgroup (GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))),
      A ≤ S → B ≤ S → ⁅A, B⁆ ≤ S := fun A B hA hB => Subgroup.commutator_le.2
    fun a ha b hb => by
      rw [commutatorElement_def]
      exact S.mul_mem (S.mul_mem (S.mul_mem (hA ha) (hB hb)) (S.inv_mem (hA ha)))
        (S.inv_mem (hB hb))
  have hD2S : ⁅⁅S, S⁆, ⁅S, S⁆⁆ ≤ S :=
    hcS _ _ (hcS _ _ le_rfl le_rfl) (hcS _ _ le_rfl le_rfl)
  have hEO : ∀ γ : S, ∃ e ∈ E, ∃ o ∈ O, γ = e * o := by
    intro γ
    obtain ⟨d, hd, n, hn, he⟩ := selD_perf hcT hC γ.1 γ.2
    have hnS : n ∈ S := by
      have : n = d⁻¹ * γ.1 := by rw [he]; group
      rw [this]; exact S.mul_mem (S.inv_mem (hD2S hd)) γ.2
    exact ⟨⟨d, hD2S hd⟩, hd, ⟨n, hnS⟩, hn, Subtype.ext he⟩
  have hOn : O.Normal := ⟨fun n hn γ => opc_conj (GroupIso.W17Nu.liftGroup_le_GJ hcT hC γ.2) hn⟩
  have hOp : IsPGroup c.1.field.p O := isPGroup_opc.comap_of_injective S.subtype S.subtype_injective
  -- the preimage of the second derived subgroup
  have hmap : (Dh C c ρc).map (rhoJ ρc) = S := by
    refine Subgroup.map_comap_eq_self fun s hs => ?_
    obtain ⟨h, rfl⟩ := (mem_jInst_iff hρc hvc.reps_len hvc.perms (dims3 hcT) s).1
      (GroupIso.W17Nu.liftGroup_le_GJ hcT hC hs)
    exact ⟨h, rfl⟩
  have hpick : ∀ e : E, ∃ h : c.1.H, h ∈ ⁅⁅Dh C c ρc, Dh C c ρc⁆, ⁅Dh C c ρc, Dh C c ρc⁆⁆ ∧
      rhoJ ρc h = ((e : S) : GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))) := by
    intro e
    have he : ((e : S) : GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))) ∈
        ⁅⁅S, S⁆, ⁅S, S⁆⁆ := e.2
    have he2 : ((e : S) : GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))) ∈
        (⁅⁅Dh C c ρc, Dh C c ρc⁆, ⁅Dh C c ρc, Dh C c ρc⁆⁆).map (rhoJ ρc) := by
      rw [Subgroup.map_commutator, Subgroup.map_commutator, hmap]; exact he
    obtain ⟨h, hh, he'⟩ := he2
    exact ⟨h, hh, he'⟩
  choose pick hpickD hpickE using hpick
  -- the actions of `E` on the occurrences of `c`
  let τ : ∀ a : Fin 6, E → ((Fin (c.1.d (occIdx a)) → ZMod c.1.field.p) →ₗ[ZMod c.1.field.p]
      (Fin (c.1.d (occIdx a)) → ZMod c.1.field.p)) :=
    fun a e => Matrix.toLin' (occMat c ρc a (pick e))
  have heq : ∀ a (e : E) v, (fun e : E => σ e) e (occEmb c.1 a v) = occEmb c.1 a (τ a e v) := by
    intro a e v
    show withDual ((e : S) : GLin _ _) (occEmb c.1 a v) = _
    rw [← hpickE e]
    exact occ_equivariant ρc a (pick e) v
  have hgen : ∀ e : E, (pick e).1 ∈ genGroup g.1.m gs := fun e => (pick e).2
  -- the isomorphisms between occurrences of the same type for the old product
  have hTe : ∀ a' b', SameType C g a' b' →
      ∃ e' : (Fin (c.1.d (occIdx a')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (c.1.d (occIdx b')) → ZMod c.1.field.p), ∀ i v, e' (τ a' i v) = τ b' i (e' v) := by
    intro a' b' hs
    obtain ⟨eg, heg⟩ := sameType_derived_g hT hC hρ hs
    let eg' : (Fin (g.1.d (occIdx a')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (g.1.d (occIdx b')) → ZMod c.1.field.p) := eg
    let ca : (Fin (c.1.d (occIdx a')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (g.1.d (occIdx a')) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) a'
    let cb : (Fin (c.1.d (occIdx b')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (g.1.d (occIdx b')) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) b'
    refine ⟨ca.trans (eg'.trans cb.symm), fun i v => ?_⟩
    have hD := derived_incl (K := genGroup g.1.m gs) (genGroup_le hc.gsH) (hpickD i)
    have k1 : ∀ w, ca (occMat c ρc a' (pick i) *ᵥ w) =
        occMat g ρ a' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ ca w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc a' (pick i) w
    have k2 : ∀ w, cb (occMat c ρc b' (pick i) *ᵥ w) =
        occMat g ρ b' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ cb w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc b' (pick i) w
    have k3 : ∀ w, eg' (occMat g ρ a' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ w) =
        occMat g ρ b' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ eg' w :=
      fun w => heg _ hD w
    apply cb.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, τ, Matrix.toLin'_apply]
    rw [k1]
    refine (k3 (ca v)).trans ?_
    refine Eq.trans ?_ (k2 _).symm
    rw [LinearEquiv.apply_symm_apply]
  -- the map `ψ` in the coordinates of `c`
  let ca : (Fin (c.1.d (occIdx a)) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
      (Fin (g.1.d (occIdx a)) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) a
  let cb : (Fin (c.1.d (occIdx b)) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
      (Fin (g.1.d (occIdx b)) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) b
  let ψ' : (Fin (g.1.d (occIdx a)) → ZMod c.1.field.p) →ₗ[ZMod c.1.field.p]
      (Fin (g.1.d (occIdx b)) → ZMod c.1.field.p) := ψ
  let ψc := cb.symm.toLinearMap ∘ₗ ψ' ∘ₗ ca.toLinearMap
  have hψc : ∀ i v, ψc (τ a i v) = τ b i (ψc v) := by
    intro i v
    have k1 : ∀ w, ca (occMat c ρc a (pick i) *ᵥ w) =
        occMat g ρ a ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ ca w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc a (pick i) w
    have k2 : ∀ w, cb (occMat c ρc b (pick i) *ᵥ w) =
        occMat g ρ b ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ cb w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc b (pick i) w
    have k3 : ∀ w, ψ' (occMat g ρ a ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ w) =
        occMat g ρ b ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ ψ' w :=
      fun w => hψ _ (hgen i) w
    apply cb.injective
    simp only [ψc, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, τ,
      Matrix.toLin'_apply]
    rw [k1]
    refine (k3 (ca v)).trans ?_
    refine Eq.trans ?_ (k2 _).symm
    rw [LinearEquiv.apply_symm_apply]
  have hrank : finrank (ZMod c.1.field.p) (LinearMap.range ψc) =
      finrank (ZMod (pOf g)) (LinearMap.range ψ) := by
    have e1 : LinearMap.range ψc = (LinearMap.range ψ').map cb.symm.toLinearMap := by
      simp only [ψc, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [e1, LinearEquiv.finrank_map_eq]
    rfl
  have hbound : ∀ (k : ℕ) (L U : Fin k → Submodule (ZMod c.1.field.p) (GroupIso.W17Nu.WW c.1)),
      (∀ j, SSQ (fun e : E => σ e) (L j) (U j)) →
      (∀ j j', IsoSQ (fun e : E => σ e) (L j) (U j) (L j') (U j') → j = j') →
      ∑ j, (finrank (ZMod c.1.field.p) (U j) - finrank (ZMod c.1.field.p) (L j)) +
        finrank (ZMod (pOf g)) (LinearMap.range ψ) ≤ nu C g := by
    intro k L U hs hd
    have := sum_le_of_decomp (occDecomp c.1) heq (sameType_equiv C g) hTe hab ψc hψc L U hs hd
    rw [repsT_sameType, hrank] at this
    refine le_trans this (le_of_eq (Finset.sum_congr rfl fun a' _ => ?_))
    rw [Module.finrank_fin_fun]
    exact GroupIso.W11DeepT.qT_d u (occIdx_lt a')
  have h0 := hbound 0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h0
  have hle := typeSum_le_of_sub σ E O hEO (fun L U h => pgroup_triv σ hOn hOp h)
    (nu C g - finrank (ZMod (pOf g)) (LinearMap.range ψ)) fun k L U hs hd => by
      have := hbound k L U hs hd
      omega
  rw [hnu]
  omega

end GroupIso.W18Unbal
