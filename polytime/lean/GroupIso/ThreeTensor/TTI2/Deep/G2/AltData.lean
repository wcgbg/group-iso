import GroupIso.ThreeTensor.TTI2.Deep.G2.Center
import GroupIso.MatrixGroup.AltReal.Main
import GroupIso.MatrixGroup.AltDom.ActDeleted

/-!
# Step G2 for an alternating component: the realisation

`tensor:degree-two-exit`: "If `S_i` is alternating,
Theorem `thm:alternating-dominant-actions`(2) supplies integers `s_i ≥ 8` and `m_i ≥ 1`, and an
equivariant subquotient presentation of `A_i` in `R_i = F_p^{s_i} ⊗ F_p^{m_i}`." For a single
block (an irreducible argument without permuted decomposition), item 2 of
`thm:alternating-dominant-actions` is `app:matrix-alternating-realization`
applied to the image `P` of `H` on `V_k` and its local component `S` (`thm:alternating-dominant-actions`).

* `realK I k`: the instance of `app:matrix-alternating-realization` for the image of `H` on `V_k`
  and the lifts of the local component of `thm:large-component` (`W6Deep.locK`);
* `realK_valid`: on an irreducible argument without permuted decomposition whose local component
  is not classical and whose image has order greater than `p^{18 dim V_k}`, the instance is valid
  (`app:matrix-alternating-realization`): `S ⊴ P` quasisimple with `[P : S] ≤ p^{5 dim V_k}` (item 1 of
  `thm:large-component`), acting as `U_a ⊗ F_p^m` (`W4AltDom.isDeletedSum_of_constituent`) with
  `a ≥ 8` (otherwise `|P| ≤ 7! p^{5 dim V_k} ≤ p^{18 dim V_k}`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.MatrixGroup (GLin Vec FlagOut LocalOut LocalSpec CoordsOK CoordRep ConstituentIs
  IsClassicalLocal IsBoundedBlock localS blockKer stabSub matGroup matLin AltRealInst AltRealOut
  AltRealValid AltRealSpec HomogInst MatGrpInst IsDeletedSum IsStandardModule LiftsOK
  encAltRealOut IsQuasisimple)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2 (TInv ZeroN IrredArg PrimArg)
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK c0)

/-- The algorithm of `app:matrix-alternating-realization`. -/
noncomputable def rzA : AltRealInst → AltRealOut :=
  Classical.choose GroupIso.MatrixGroup.app_matrix_alternating_realization

theorem rzA_polyTime :
    Turing.MultiTapeTM.ComputableInPolyTime rzA HomogInst.enc encAltRealOut :=
  (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_alternating_realization).1

theorem rzA_spec (J : AltRealInst) (hJ : AltRealValid J) :
    AltRealSpec J.base.H J.Sg J.S J.base.gens (rzA J) :=
  (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_alternating_realization).2 J hJ

/-- The lifts of the local component of `V_k` (empty for a bounded block). -/
noncomputable def sgK (I : QTMTInst) (k : ℕ) : List FMat := (locK I k).elim [] Prod.fst

/-- **The instance of `app:matrix-alternating-realization`** for the image of `H` on `V_k`. -/
noncomputable def realK (I : QTMTInst) (k : ℕ) : AltRealInst := ⟨matK I k, sgK I k⟩

section Valid

variable {R : TRoot} {f : CallSt}

/-- **The realisation instance of an alternating argument is valid** (`app:matrix-alternating-realization`). -/
theorem realK_valid (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ} (hk : k < 3) (hirr : IrredArg f k)
    (hprim : PrimArg f k) {sg : List FMat} {w : List (List FVec)}
    (hl : locK f.1 k = some (sg, w))
    (hcl : ¬ IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
    (hbig : pOf f ^ (18 * f.1.d k) < Nat.card (matK f.1 k).H) :
    AltRealValid (realK f.1 k) := by
  have hp : (pOf f).Prime := hf.ok.1.1
  have : Fact (pOf f).Prime := ⟨hp⟩
  have : Fact (matK f.1 k).p.Prime := ⟨hp⟩
  have hloc := GroupIso.W6Deep.locK_spec hf hz hk hirr hprim
  have hL : FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊥ :=
    GroupIso.W6Deep.L_zero hf hz hk hirr hprim
  have hU : FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊤ :=
    GroupIso.W6Deep.U_zero hf hz hk hirr hprim
  have hD : FlagOut.dim (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = (matK f.1 k).d :=
    GroupIso.W6Deep.dim_zero hf hz hk hirr hprim
  have hsw : [locK f.1 k].getD 0 none = some (sg, w) := by simp [hl]
  have hlocS := GroupIso.MatrixGroup.LCSel.localS_some (H := (matK f.1 k).H)
    (o := flagA (matK f.1 k)) hsw
  rw [hl] at hloc
  obtain ⟨-, hsgL, hSle, hSn, hidx, hqs, hco, hcon⟩ := hloc
  have hsgK : sgK f.1 k = sg := by simp [sgK, hl]
  have hKer : blockKer (matK f.1 k).H (FlagOut.L (matK f.1 k).p (matK f.1 k).d
      (flagA (matK f.1 k)) 0) (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
      = ⊥ := by
    rw [hL, hU]; exact blockKer_bot_top _
  have hSeq : matGroup (matK f.1 k).p (matK f.1 k).d sg ⊔ blockKer (matK f.1 k).H
      (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
      (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0) =
      matGroup (matK f.1 k).p (matK f.1 k).d sg := by
    rw [hKer, sup_bot_eq]
  have hStab : stabSub (matK f.1 k).H (FlagOut.U (matK f.1 k).p (matK f.1 k).d
      (flagA (matK f.1 k)) 0) = (matK f.1 k).H := by
    rw [hU]; exact stabSub_top _

  rw [hSeq, hStab] at hSle hSn hidx
  rw [hSeq] at hqs hcon
  rw [hD] at hidx
  rw [hKer] at hqs hcon
  -- the constituent is fully deleted
  obtain ⟨x, hx, hN, ρ, hρ, hstd⟩ := hcon
  have hdel : ∃ a, GroupIso.MatrixGroup.IsFullyDeletedModule ρ a := by
    rcases hstd with hnat | hdel
    · exfalso
      apply hcl
      refine ⟨sg, w, hsw, ?_⟩
      rw [hlocS, hSeq, hKer]
      exact ⟨x, hx, hN, ρ, hρ, hnat⟩
    · exact hdel
  obtain ⟨a, ι, πl, hπon, hπker, hπeq⟩ := hdel
  -- the deleted sum
  let e0 : Fin (matK f.1 k).d → Vec (matK f.1 k).p (matK f.1 k).d := fun i => Pi.single i 1
  have he0 : ∀ y, GroupIso.MatrixGroup.LC.liftL e0 y = y := by
    intro y
    rw [GroupIso.MatrixGroup.LC.liftL_apply]
    funext j
    simp [e0, Finset.sum_apply, Pi.single_apply]
  have hb : GroupIso.MatrixGroup.LC.BasOK
      (⊥ : Submodule (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) ⊤ e0 := by
    refine ⟨bot_le, ?_, fun y hy => ?_⟩
    · rw [bot_sup_eq, eq_top_iff]
      intro v _
      rw [← he0 v, GroupIso.MatrixGroup.LC.liftL_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [he0, Submodule.mem_bot] at hy; exact hy
  rw [hL, hU, hD] at hco
  rw [hL] at hx
  have hφ : ((matGroup (matK f.1 k).p (matK f.1 k).d sg).subtype).ker =
      (⊥ : Subgroup (GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d))).subgroupOf
      (matGroup (matK f.1 k).p (matK f.1 k).d sg) := by
    rw [Subgroup.ker_subtype]
    ext q
    simp
  have hdelsum : IsDeletedSum (matGroup (matK f.1 k).p (matK f.1 k).d sg).subtype.range a :=
    GroupIso.W4AltDom.isDeletedSum_of_constituent hb (fun q _ l hl => by
      rw [Submodule.mem_bot] at hl ⊢; rw [hl, map_zero]) (matGroup (matK f.1 k).p (matK f.1 k).d sg).subtype
      (fun q y => by rw [he0, he0]; simp) hφ hco.mem
      hco.span hco.card x hx ρ hρ ι πl hπon hπker hπeq
  rw [Subgroup.range_subtype] at hdelsum
  have hrealS : (realK f.1 k).Sg = (matGroup (matK f.1 k).p (matK f.1 k).d sg) := by
    show matGroup (matK f.1 k).p (matK f.1 k).d (sgK f.1 k) = _
    rw [hsgK]
  -- `a ≥ 8`
  have ha8 : 8 ≤ a := by
    by_contra ha
    obtain ⟨_, ι', _, _⟩ := hdelsum
    have hcardS : Nat.card (matGroup (matK f.1 k).p (matK f.1 k).d sg) ≤ 5040 := by
      rw [Nat.card_congr ι'.toEquiv]
      calc Nat.card (alternatingGroup (Fin a)) ≤ Nat.card (Equiv.Perm (Fin a)) :=
            Subgroup.card_le_card_group _
        _ = a.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
        _ ≤ (7 : ℕ).factorial := Nat.factorial_le (by omega)
        _ = 5040 := by decide
    have hH : Nat.card (matK f.1 k).H = (matGroup (matK f.1 k).p (matK f.1 k).d sg).relIndex (matK f.1 k).H * Nat.card (matGroup (matK f.1 k).p (matK f.1 k).d sg) := by
      have := Subgroup.relIndex_mul_card (H := (matGroup (matK f.1 k).p (matK f.1 k).d sg)) (K := (matK f.1 k).H)
      rw [inf_eq_left.2 hSle] at this
      exact this.symm
    have hp2 : 2 ≤ pOf f := hp.two_le
    have h13 : 5040 ≤ pOf f ^ (13 * (matK f.1 k).d) := by
      have hd := GroupIso.W4Deep.dims_pos' hf hz k hk
      calc 5040 ≤ 2 ^ 13 := by norm_num
        _ ≤ 2 ^ (13 * (matK f.1 k).d) := Nat.pow_le_pow_right (by norm_num) (by
              show 13 ≤ 13 * f.1.d k; omega)
        _ ≤ pOf f ^ (13 * (matK f.1 k).d) := Nat.pow_le_pow_left hp2 _
    have : Nat.card (matK f.1 k).H ≤ pOf f ^ (18 * (matK f.1 k).d) := by
      rw [hH]
      calc (matGroup (matK f.1 k).p (matK f.1 k).d sg).relIndex (matK f.1 k).H * Nat.card (matGroup (matK f.1 k).p (matK f.1 k).d sg) ≤ pOf f ^ (5 * (matK f.1 k).d) * 5040 :=
            Nat.mul_le_mul hidx hcardS
        _ ≤ pOf f ^ (5 * (matK f.1 k).d) * pOf f ^ (13 * (matK f.1 k).d) :=
            Nat.mul_le_mul_left _ h13
        _ = pOf f ^ (18 * (matK f.1 k).d) := by rw [← pow_add]; ring_nf
    have hbig' : pOf f ^ (18 * (matK f.1 k).d) < Nat.card (matK f.1 k).H := hbig
    omega
  have hQS : IsQuasisimple (matGroup (matK f.1 k).p (matK f.1 k).d sg) := by
    obtain ⟨-, hN', hq⟩ := hqs
    have e : (matGroup (matK f.1 k).p (matK f.1 k).d sg ⧸
        (⊥ : Subgroup (GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d))).subgroupOf
          (matGroup (matK f.1 k).p (matK f.1 k).d sg)) ≃*
        matGroup (matK f.1 k).p (matK f.1 k).d sg :=
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans
        QuotientGroup.quotientBot
    exact GroupIso.MatrixGroup.LC.isQuasisimple_of_mulEquiv e hq
  -- assemble
  unfold AltRealValid
  rw [hrealS]
  refine ⟨GroupIso.W5Deep.matK_valid hf hk, ?_, hSn, ?_, ⟨a, ha8, hdelsum⟩, hidx⟩
  · show LiftsOK (matK f.1 k).p (matK f.1 k).d (matK f.1 k).H (sgK f.1 k)
    rw [hsgK]; exact hsgL
  · exact hQS

end Valid

end GroupIso.W11DeepG2
