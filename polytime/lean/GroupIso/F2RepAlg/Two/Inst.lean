import GroupIso.F2RepAlg.Two.Base
import GroupIso.MTC.Alg.W7.Inst

/-!
# One radical layer of the lifting: the point affine transporter instance, for an arbitrary `*`-stable subalgebra

The statements and proofs of `MTC/Alg/W7/Inst.lean`, for an instance `x : GInst` whose basis
spans an arbitrary unital subalgebra `F` stable under the exchange-transpose involution
(`linear:represented-algebra-outputs`, "The represented-algebra outputs"), instead of the algebra `FAlg B` of
eq. (4.2): `x.FF = F`, `x.JJ = rad F` (`radS F`). Declarations that depend on `F` carry the
suffix `G` (the context `LCtx` becomes `LCtxG`); the algorithms are those of `W7MTC`.

`thm:matrix-tuple-now`. For a valid instance `x`, a layer `i ≥ 1`, an output `fo` of `layer_flag`
and units `S` of `H_i`, `atInst x fo w S` is a valid instance of `prop:affine-transporter-flag`
(`atInst_validFq`): the group `⟨S⟩` acts on the `q^{2n}` numbered vectors of `F_q^{2n}` through
`diag(U, V)` (`πE`, injective), the affine action is `α_g(z) = (g⁻¹)^* z g⁻¹ + c(g)` on
`Q_i = KerSG/ImSG` in the coordinates of `Coords.lean` (`linH`, `chH`), and the flag is the image
of the flag of `layer_flag` (`Qj_atInst`).

* `layG x i`: the radical layer `(estar, F, J^i, J^{i+1})` of `x`;
* `coordOKG`: the coordinate families `b1L`, `b2L` satisfy the hypotheses of `Coords.lean`;
* `decVec_lamQLG`: `lamQL` computes the coordinates `ℓ`.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  GroupIso.W7MTC
  Matrix

variable {x : GInst}

theorem charP_two_ofG (hx : x.Valid) : CharP x.field.K 2 := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  rw [← hx.2.1]
  exact charP_of_injective_algebraMap (algebraMap (ZMod x.field.p) x.field.K).injective x.field.p


/-- The radical layer `(estar, F, J^i, J^{i+1})` of `x`. -/
noncomputable def layG (hx : x.Valid) (i : ℕ) (hi : 1 ≤ i) : Layer x.field.K (E x.n x.field.K) :=
  @radLayerS _ _ (charP_two_ofG hx) _ x.F hx.2.2.1.star i hi

section Lay

variable (hx : x.Valid) {i : ℕ} (hi : 1 ≤ i)


include hx in
theorem inv_mem_FFG {u : (E x.n x.field.K)ˣ} (hu : (u : E x.n x.field.K) ∈ x.FF) :
    ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.FF :=
  haveI := Fact.mk hx.1.prime
  haveI := Fact.mk hx.1.irreducible
  inv_mem_S hu

theorem mem_lay_HG {u : (E x.n x.field.K)ˣ} : u ∈ (layG hx i hi).H ↔
    (u : E x.n x.field.K) ∈ x.FF ∧ estar x.n x.field.K u * u - 1 ∈ x.JJ ^ i := by
  rw [Layer.mem_H]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inv_mem_FFG hx h.1, h.2⟩⟩

theorem lay_H_leG : (layG hx (i + 1) (by omega)).H ≤ (layG hx i hi).H := by
  intro u hu
  rw [mem_lay_HG] at hu ⊢
  exact ⟨hu.1, radS_pow_succ_le i hi hu.2⟩

end Lay

/-! ### Coordinates -/






section Flag

variable {i : ℕ} {fo : FlagOut} (hfo : FlagSpecG x i fo)
include hfo

theorem flagU_monoG {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ fo.2.2.2.length) :
    flagUG x fo.2.2.1 fo.2.2.2 j ≤ flagUG x fo.2.2.1 fo.2.2.2 k := by
  induction k with
  | zero => rw [Nat.le_zero.1 hjk]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hfo.chain k (by omega)).le
    · rw [le_antisymm hjk h]

theorem Im_le_flagUG {j : ℕ} (hj : j ≤ fo.2.2.2.length) : ImSG x i ≤ flagUG x fo.2.2.1 fo.2.2.2 j := by
  rw [← hfo.bot]
  exact flagU_monoG hfo (Nat.zero_le j) hj

theorem flagU_le_KerG {j : ℕ} (hj : j ≤ fo.2.2.2.length) :
    flagUG x fo.2.2.1 fo.2.2.2 j ≤ KerSG x i := by
  rw [← hfo.top]
  exact flagU_monoG hfo hj le_rfl

theorem spanP_kerLG : spanP x (kerL fo) = KerSG x i := by
  rw [← hfo.top, kerL]
  rcases h : fo.2.2.2.length with _ | k
  · rw [List.length_eq_zero_iff.1 h]; rfl
  · rw [Nat.add_sub_cancel, flagUG, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]

omit hfo in
theorem ImS_le_KerSG (hx : x.Valid) (hi : 1 ≤ i) : ImSG x i ≤ KerSG x i :=
  (layG hx i hi).Im_le_Ker

theorem coordOKG (hx : x.Valid) (hi : 1 ≤ i) :
    CoordOK (layG hx i hi) (ιE x) (bb1 x fo) (bb2 x fo) where
  indep := indep_cplL _ _ _ hx.1
  ulay := by
    unfold bb1 bb2 b1L b2L
    rw [Ulay_cplL _ _ _ hx.1, spanVecs_map_pairToVec, spanVecs_map_pairToVec, ← Submodule.map_sup,
      spanP_kerLG hfo, hfo.bot, sup_eq_left.2 (ImS_le_KerSG hx hi)]
    rfl
  wlay := by
    unfold bb2 b2L
    rw [Wlay_cplL _ _ hx.1, spanVecs_map_pairToVec, hfo.bot]
    rfl

/-- `lamQL` computes the coordinates `ℓ` of an element of `KerSG`. -/
theorem decVec_lamQLG (hx : x.Valid) (hi : 1 ≤ i) {P : FPair}
    (hP : decPair x.field.dec x.n P ∈ KerSG x i) :
    decVec x.field.dec (DQ x.field x.n fo) (lamQL x.field x.n fo (pairToVec x.n P)) =
      ℓ (ιE x) (bb1 x fo) (bb2 x fo) (decPair x.field.dec x.n P) ∧
    Reduced x.field (DQ x.field x.n fo) (lamQL x.field x.n fo (pairToVec x.n P)) := by
  have hy : decVec x.field.dec (NN x.n) (pairToVec x.n P) ∈ Ulay (bb1 x fo) (bb2 x fo) := by
    rw [decVec_pairToVec, ← ιE_apply, mem_Ulay_iff' (coordOKG hfo hx hi)]
    exact hP
  have h := decVec_lamL _ hx.1 (b1L x.field x.n fo) (b2L x.field x.n fo)
    (coordOKG hfo hx hi).indep hy
  refine ⟨?_, h.2⟩
  rw [lamQL, h.1, decVec_pairToVec]
  rfl

end Flag

end GroupIso.F2RepAlg
