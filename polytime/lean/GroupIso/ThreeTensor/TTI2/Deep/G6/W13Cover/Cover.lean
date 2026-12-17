import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Arg
import GroupIso.Deg2.R2.Selected
import GroupIso.Deg2.Alg.State

/-!
# The selected classical product as the image of an explicit central-product cover

Supporting lemmas for `GroupIso.W11Deep.g6_cover` (`tensor:pairing-map-its-parameters`: "Let `D ⊴ G` be the
subgroup constructed in Theorem `thm:large-component`(3) ... On each `A_i`, its action is the
specified natural, dual, or Frobenius-twisted natural action").

* `arg_nat`: on an argument `V_k` with a large classical component of multiplicity one, `D`
  acts through one natural or dual module of one selected classical group `T_t`, through an
  additive isomorphism `V_k ≅ K_t^{n_t}` (`R2bStruct.block_equiv`, with one copy because `D̂`
  acts irreducibly on `V_k`, `arg_D`).
* `cover_main`: the groups `T_t` are the groups of a valid explicit central product of classical
  groups in the stable range (`R2.classicalFactor_exists`); every element of `D̂` acts on the
  three arguments as an element of the cover, and every element of the cover arises this way
  (`R2bStruct.Ξ_surjective`). This is the statement of `W11Deep.g6_cover` with `LargeCl` and
  `¬ W7Deep.G5Paper` unfolded.

Not a numbered environment; all proved.
-/

namespace GroupIso.W13Cover

open Matrix Module
open GroupIso.MatrixGroup
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.Deg2.R2bStruct (selK selN selFd selT selD Ξ natM)

variable {R : TRoot} {f : CallSt} (hf : TInv R f)

include hf in
/-- **One natural or dual module per argument** (`tensor:pairing-map-its-parameters`). -/
theorem arg_nat [Fact f.1.field.p.Prime] {C : ℕ} (hC : lcC1 ≤ C) (hini : Initialized f) {k : ℕ}
    (hk : k < 3) (hirr : IrredArg f k) (hprim : PrimArg f k)
    (hlarge : ∃ sg w, locK f.1 k = some (sg, w) ∧
      IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
      pOf f ^ (C * origDim f) <
        centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
          (blockKer (matK f.1 k).H
            (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
            (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)))
    (hmult : ∀ sg w, locK f.1 k = some (sg, w) → w.length < 2)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) :
    ∃ (t : Fin (selK (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C)) (δ : Bool)
      (e : (Fin (f.1.d k) → ZMod f.1.field.p) ≃+
        (Fin (selN (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C t) →
          (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C t).K)),
      ∀ (h : f.1.H) (hD : rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1)) v,
        e (ρ k h *ᵥ v) = natM δ ((Ξ (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C
          ⟨rhoJ ρ h, hD⟩ t : selT (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C t) :
            GL _ _) *ᵥ e v := by
  classical
  have hv := hf.ok.1.2.2
  obtain ⟨hirrD, h0, hD0, v0, hv0⟩ := arg_D hf hk hirr hprim hC hini hlarge hmult hρ
  have hd : 0 < f.1.d k := dk_pos_of_large hlarge
  have hex : ∀ g ∈ GJ f.1, ∃ h, rhoJ ρ h = g := fun g hg =>
    (mem_jInst_iff hρ hv.reps_len hv.perms (dims3 hf) g).1 hg
  have hmem : ∀ h, rhoJ ρ h ∈ GJ f.1 := rhoJ_mem hρ hv.reps_len hv.perms (dims3 hf)
  have hS : FlagOut.Spec f.1.field.p (jDim f.1) (flagA (jInst f.1)) (GJ f.1) := (jLC_valid hf).2
  have hcomp : LargeCompSpec (GJ f.1) (flagA (jInst f.1)) lcC0 C (lcAlg C (jLC f.1)) :=
    lcAlg_spec hC (jLC f.1) (jLC_valid hf)
  have hι := ιK_injective (I := f.1) hk
  have hmov : ∃ g ∈ selD (GJ f.1) (lcAlg C (jLC f.1)), ∃ v ∈ LinearMap.range (ιK f.1 k),
      ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) :
        Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] _) v ≠ v := by
    refine ⟨rhoJ ρ h0, hD0, ιK f.1 k v0, LinearMap.mem_range_self _ _, ?_⟩
    rw [rhoJ_embed ρ h0 hk]
    exact fun he => hv0 (hι he)
  obtain ⟨m, fac, dual, e, he⟩ := GroupIso.Deg2.R2bStruct.block_equiv C hS hcomp _
    (U_inv ρ hex hk) (fun W hW hWi => U_irr ρ hmem hk (hirr ρ hρ) W hW hWi) hmov (ιK f.1 k) hι rfl
  -- the action of `D̂` in the coordinates `e`
  have hact : ∀ (h : f.1.H) (hD : rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1)) v,
      e (ρ k h *ᵥ v) = fun s => natM (dual s) ((Ξ (GJ f.1) (flagA (jInst f.1))
        (lcAlg C (jLC f.1)) C ⟨rhoJ ρ h, hD⟩ (fac s) : selT _ _ _ _ _) : GL _ _) *ᵥ e v s :=
    fun h hD v => he ⟨rhoJ ρ h, hD⟩ (ρ k h) (fun v => (rhoJ_embed ρ h hk v).symm) v
  -- the natural dimensions are positive
  have hnpos : ∀ t, 0 < selN (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C t := fun t => by
    have := (GroupIso.Deg2.R2bStruct.selT_spec C hS hcomp t).2.2.1.1
    omega
  -- one copy
  have hm : m = 1 := by
    rcases Nat.lt_or_ge m 1 with h1 | h1
    · exfalso
      have hm0 : m = 0 := by omega
      subst hm0
      have : (Pi.single (⟨0, hd⟩ : Fin (f.1.d k)) (1 : ZMod f.1.field.p)) = 0 :=
        e.injective (Subsingleton.elim _ _)
      have := congrFun this ⟨0, hd⟩
      simp at this
    by_contra hne
    have h2 : 2 ≤ m := by omega
    let s0 : Fin m := ⟨0, by omega⟩
    let s1 : Fin m := ⟨1, by omega⟩
    have h01 : s1 ≠ s0 := fun h => by simp [s0, s1, Fin.ext_iff] at h
    let W : Submodule (ZMod f.1.field.p) (Fin (f.1.d k) → ZMod f.1.field.p) :=
      AddSubgroup.toZModSubmodule f.1.field.p
        { carrier := {v | ∀ s, s ≠ s0 → e v s = 0}
          add_mem' := fun {a b} ha hb s hs => by
            rw [map_add, Pi.add_apply, ha s hs, hb s hs, add_zero]
          zero_mem' := fun s _ => by rw [map_zero]; rfl
          neg_mem' := fun {a} ha s hs => by
            rw [map_neg, Pi.neg_apply, ha s hs, neg_zero] }
    have hWmem : ∀ v, v ∈ W ↔ ∀ s, s ≠ s0 → e v s = 0 := fun v => Iff.rfl
    rcases hirrD W (fun h hD v hv => by
        rw [hWmem] at hv ⊢
        intro s hs
        rw [hact h hD v]
        simp only
        rw [hv s hs, mulVec_zero]) with hW | hW
    · let y : (s : Fin m) → Fin (selN (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C
          (fac s)) → (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C (fac s)).K :=
        Pi.single s0 (Pi.single ⟨0, hnpos _⟩ 1)
      have hy : e.symm y ∈ W := by
        rw [hWmem]
        intro s hs
        rw [AddEquiv.apply_symm_apply]
        exact Pi.single_eq_of_ne hs _
      rw [hW, Submodule.mem_bot, AddEquiv.symm_apply_eq, map_zero] at hy
      have h10 := congrFun (congrFun hy s0) ⟨0, hnpos _⟩
      simp [y] at h10
      have hval := (GroupIso.Deg2.R2bStruct.selT_spec C hS hcomp (fac s0)).1
      have : Fact (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C (fac s0)).p.Prime :=
        ⟨hval.prime⟩
      have : Fact (Irreducible (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C
        (fac s0)).toPoly) := ⟨hval.irreducible⟩
      exact one_ne_zero h10
    · let y : (s : Fin m) → Fin (selN (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C
          (fac s)) → (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C (fac s)).K :=
        Pi.single s1 (Pi.single ⟨0, hnpos _⟩ 1)
      have hy : e.symm y ∈ W := hW ▸ Submodule.mem_top
      rw [hWmem] at hy
      have h10 := congrFun (hy s1 h01) ⟨0, hnpos _⟩
      rw [AddEquiv.apply_symm_apply] at h10
      simp [y] at h10
      have hval := (GroupIso.Deg2.R2bStruct.selT_spec C hS hcomp (fac s1)).1
      have : Fact (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C (fac s1)).p.Prime :=
        ⟨hval.prime⟩
      have : Fact (Irreducible (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C
        (fac s1)).toPoly) := ⟨hval.irreducible⟩
      exact one_ne_zero h10
  subst hm
  refine ⟨fac 0, dual 0, e.trans (AddEquiv.piUnique _), fun h hD v => ?_⟩
  simp only [AddEquiv.trans_apply, AddEquiv.piUnique_apply]
  rw [hact h hD v]
  rfl

include hf in
/-- **The selected classical product is the image of the cover of a valid explicit central
product of classical groups in the stable range, acting on each argument as a natural or dual
module** (`tensor:pairing-map-its-parameters`, from `thm:large-component`(2)–(4), `thm:large-component`, and
`def:explicit-classical-central-product`). The statement of
`W11Deep.g6_cover` with `LargeCl` and `¬ W7Deep.G5Paper` unfolded. -/
theorem cover_main [Fact f.1.field.p.Prime] {C : ℕ} (hC : lcC1 ≤ C) (hini : Initialized f)
    (hirr : ∀ k < 3, IrredArg f k) (hprim : ∀ k < 3, PrimArg f k)
    (hlarge : ∀ k < 3, ∃ sg w, locK f.1 k = some (sg, w) ∧
      IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
      pOf f ^ (C * origDim f) <
        centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
          (blockKer (matK f.1 k).H
            (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
            (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)))
    (hmult : ∀ k < 3, ∀ sg w, locK f.1 k = some (sg, w) → w.length < 2)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p))
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) :
    ∃ (cp : GroupIso.Deg2.CentralProductPres) (_ : cp.Valid f.1.field.p)
      (_ : ∀ F ∈ cp.factors, F.Stable) (j : Fin 3 → cp.ι) (b : Fin 3 → Bool)
      (e : ∀ k : Fin 3, (Fin (f.1.d k) → ZMod f.1.field.p) ≃+
        (Fin (cp.factors[j k]).n → (cp.factors[j k]).K)),
      (∀ h, rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1) → ∃ x : cp.Cover, ∀ (k : Fin 3) v,
        e k (ρ k h *ᵥ v) = GroupIso.Deg2.Alg.natActD cp (j k) (b k) x *ᵥ e k v) ∧
      ∀ x : cp.Cover, ∃ h, rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1) ∧ ∀ (k : Fin 3) v,
        e k (ρ k h *ᵥ v) = GroupIso.Deg2.Alg.natActD cp (j k) (b k) x *ᵥ e k v := by
  classical
  have hv := hf.ok.1.2.2
  have hex : ∀ g ∈ GJ f.1, ∃ h, rhoJ ρ h = g := fun g hg =>
    (mem_jInst_iff hρ hv.reps_len hv.perms (dims3 hf) g).1 hg
  have hS : FlagOut.Spec f.1.field.p (jDim f.1) (flagA (jInst f.1)) (GJ f.1) := (jLC_valid hf).2
  have hcomp : LargeCompSpec (GJ f.1) (flagA (jInst f.1)) lcC0 C (lcAlg C (jLC f.1)) :=
    lcAlg_spec hC (jLC f.1) (jLC_valid hf)
  have hk := fun k : Fin 3 => arg_nat hf hC hini k.2 (hirr k k.2) (hprim k k.2) (hlarge k k.2)
    (hmult k k.2) hρ
  choose t δ e he using hk
  -- the classical factors
  have hT := fun t => GroupIso.Deg2.R2bStruct.selT_spec C hS hcomp t
  have hfac := fun t => GroupIso.Deg2.R2.classicalFactor_exists (hT t).1
    (selT (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C t) (hT t).2.2.1
  choose ty form gens hfac using hfac
  let Gf := GroupIso.Deg2.R2.mkG (selFd (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C)
    (selN (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C) ty form gens
  have hgrp : ∀ t, (Gf t).group = selT (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C t :=
    fun t => (hfac t).2.2
  let cp := GroupIso.Deg2.R2.cpOf Gf
  let Φ := GroupIso.Deg2.R2.coverHom hgrp
  have hcpv : cp.Valid f.1.field.p := by
    refine ⟨fun F hF => ?_, fun l hl => by simp [cp, GroupIso.Deg2.R2.cpOf] at hl,
      fun l hl => by simp [cp, GroupIso.Deg2.R2.cpOf] at hl⟩
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hF
    exact ⟨(hfac t).1, (hT t).2.1⟩
  have hst : ∀ F ∈ cp.factors, F.Stable := by
    intro F hF
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hF
    exact (hfac t).2.1
  let j : Fin 3 → cp.ι := fun k => GroupIso.Deg2.R2.cpIdx Gf (t k)
  let e' : ∀ k : Fin 3, (Fin (f.1.d k) → ZMod f.1.field.p) ≃+
      (Fin (cp.factors[j k]).n → (cp.factors[j k]).K) := fun k =>
    (e k).trans (GroupIso.Deg2.R2.vecEquiv (GroupIso.Deg2.R2.cpOf_get Gf (t k)).symm)
  -- the action through the cover
  have key : ∀ (h : f.1.H) (hD : rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1)) (x : cp.Cover),
      Φ x = Ξ (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C ⟨rhoJ ρ h, hD⟩ →
      ∀ (k : Fin 3) v, e' k (ρ k h *ᵥ v) =
        GroupIso.Deg2.Alg.natActD cp (j k) (δ k) x *ᵥ e' k v := by
    intro h hD x hx k v
    simp only [e', AddEquiv.trans_apply]
    rw [he k h hD v]
    have h1 : natM (δ k) ((Ξ (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C ⟨rhoJ ρ h, hD⟩
        (t k) : selT (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C (t k)) : GL _ _) =
          GroupIso.Deg2.R2.natAct (Gf (t k)) (δ k)
          (GroupIso.Deg2.R2.facEquiv (GroupIso.Deg2.R2.cpOf_get Gf (t k))
            (x (GroupIso.Deg2.R2.cpIdx Gf (t k)))) := by
      rw [← hx, ← GroupIso.Deg2.R2.natMat_coverHom hgrp]
      rfl
    rw [h1, GroupIso.Deg2.R2.vecEquiv_natAct, GroupIso.Deg2.R2.facEquiv_symm_apply]
    rfl
  refine ⟨cp, hcpv, hst, j, δ, e', fun h hD => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := GroupIso.Deg2.R2.coverHom_surjective hgrp
      (Ξ (GJ f.1) (flagA (jInst f.1)) (lcAlg C (jLC f.1)) C ⟨rhoJ ρ h, hD⟩)
    exact ⟨x, key h hD x hx⟩
  · obtain ⟨g, hg⟩ := GroupIso.Deg2.R2bStruct.Ξ_surjective C hS hcomp (Φ x)
    obtain ⟨h, hh⟩ := hex g (GroupIso.Deg2.R2bStruct.selD_le C hcomp g.2)
    have hD : rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1) := hh ▸ g.2
    refine ⟨h, hD, key h hD x ?_⟩
    rw [← hg]
    congr 1
    exact Subtype.ext hh.symm

end GroupIso.W13Cover
