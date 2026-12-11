import GroupIso.MTC.Alg.W7.Decode
import GroupIso.MTC.Alg.W7.Coords
import GroupIso.MTC.Alg.W5.QuadSpec
import GroupIso.Repr.PermSLP

/-!
# One radical layer of the lifting: the point affine transporter instance

`thm:matrix-tuple-now`. For a valid instance `x`, a layer `i ≥ 1`, an output `fo` of `layer_flag`
and units `S` of `H_i`, `atInst x fo w S` is a valid instance of `prop:affine-transporter-flag`
(`atInst_validFq`): the group `⟨S⟩` acts on the `q^{2n}` numbered vectors of `F_q^{2n}` through
`diag(U, V)` (`πE`, injective), the affine action is `α_g(z) = (g⁻¹)^* z g⁻¹ + c(g)` on
`Q_i = KerS/ImS` in the coordinates of `Coords.lean` (`linH`, `chH`), and the flag is the image
of the flag of `layer_flag` (`Qj_atInst`).

* `lay x i`: the radical layer `(estar, F, J^i, J^{i+1})` of `x`;
* `coordOK`: the coordinate families `b1L`, `b2L` satisfy the hypotheses of `Coords.lean`;
* `decVec_lamQL`: `lamQL` computes the coordinates `ℓ`.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix

variable {x : NormInst}

theorem charP_two_of (hx : x.Valid) : CharP x.field.K 2 := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  rw [← hx.2.1]
  exact charP_of_injective_algebraMap (algebraMap (ZMod x.field.p) x.field.K).injective x.field.p

variable (x) in
/-- The tuple `B` defining `F`, decoded. -/
noncomputable abbrev BB : Fin x.B.length → Matrix (Fin x.n) (Fin x.n) x.field.K :=
  decTuple x.field.dec x.n x.B x.B.length

/-- The radical layer `(estar, F, J^i, J^{i+1})` of `x`. -/
noncomputable def lay (hx : x.Valid) (i : ℕ) (hi : 1 ≤ i) : Layer x.field.K (E x.n x.field.K) :=
  @radLayer _ _ (charP_two_of hx) _ _ (BB x) i hi

section Lay

variable (hx : x.Valid) {i : ℕ} (hi : 1 ≤ i)


include hx in
theorem inv_mem_FF {u : (E x.n x.field.K)ˣ} (hu : (u : E x.n x.field.K) ∈ x.FF) :
    ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.FF :=
  inv_mem_F (x := x.toSSQ) hx.1 hu

theorem mem_lay_H {u : (E x.n x.field.K)ˣ} : u ∈ (lay hx i hi).H ↔
    (u : E x.n x.field.K) ∈ x.FF ∧ estar x.n x.field.K u * u - 1 ∈ x.JJ ^ i := by
  rw [Layer.mem_H]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inv_mem_FF hx h.1, h.2⟩⟩

theorem lay_H_le : (lay hx (i + 1) (by omega)).H ≤ (lay hx i hi).H := by
  intro u hu
  rw [mem_lay_H] at hu ⊢
  exact ⟨hu.1, radF_pow_succ_le i hi hu.2⟩

end Lay

/-! ### Coordinates -/

variable (x) in
/-- The coordinates `ofE` of `E`. -/
noncomputable abbrev ιE : E x.n x.field.K ≃ₗ[x.field.K] (Fin (NN x.n) → x.field.K) :=
  (toELin (n := x.n) (K := x.field.K)).symm

theorem ιE_apply (z : E x.n x.field.K) : ιE x z = ofE z := rfl

/-- The basis of `KerS` modulo `ImS`, decoded. -/
noncomputable abbrev bb1 (x : NormInst) (fo : FlagOut) :=
  lbOf x.field (NN x.n) (b1L x.field x.n fo)

/-- The basis of `ImS`, decoded. -/
noncomputable abbrev bb2 (x : NormInst) (fo : FlagOut) :=
  lbOf x.field (NN x.n) (b2L x.field x.n fo)

theorem spanVecs_map_pairToVec (L : List FPair) :
    spanVecs x.field.dec (NN x.n) (L.map (pairToVec x.n)) = (spanP x L).map (ιE x).toLinearMap := by
  rw [spanVecs, spanP, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hP
    exact ⟨_, ⟨⟨j, hj⟩, rfl⟩, by rw [LinearEquiv.coe_coe, ιE_apply, decVec_pairToVec]; rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, ⟨L[j], List.getElem_mem _, rfl⟩, by
      rw [LinearEquiv.coe_coe, ιE_apply, decVec_pairToVec]⟩

section Flag

variable {i : ℕ} {fo : FlagOut} (hfo : FlagSpec x i fo)
include hfo

theorem flagU_mono {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ fo.2.2.2.length) :
    flagU x fo.2.2.1 fo.2.2.2 j ≤ flagU x fo.2.2.1 fo.2.2.2 k := by
  induction k with
  | zero => rw [Nat.le_zero.1 hjk]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hfo.chain k (by omega)).le
    · rw [le_antisymm hjk h]

theorem Im_le_flagU {j : ℕ} (hj : j ≤ fo.2.2.2.length) : ImS x i ≤ flagU x fo.2.2.1 fo.2.2.2 j := by
  rw [← hfo.bot]
  exact flagU_mono hfo (Nat.zero_le j) hj

theorem flagU_le_Ker {j : ℕ} (hj : j ≤ fo.2.2.2.length) :
    flagU x fo.2.2.1 fo.2.2.2 j ≤ KerS x i := by
  rw [← hfo.top]
  exact flagU_mono hfo hj le_rfl

theorem spanP_kerL : spanP x (kerL fo) = KerS x i := by
  rw [← hfo.top, kerL]
  rcases h : fo.2.2.2.length with _ | k
  · rw [List.length_eq_zero_iff.1 h]; rfl
  · rw [Nat.add_sub_cancel, flagU, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]

omit hfo in
theorem ImS_le_KerS (hx : x.Valid) (hi : 1 ≤ i) : ImS x i ≤ KerS x i :=
  (lay hx i hi).Im_le_Ker

theorem coordOK (hx : x.Valid) (hi : 1 ≤ i) :
    CoordOK (lay hx i hi) (ιE x) (bb1 x fo) (bb2 x fo) where
  indep := indep_cplL _ _ _ hx.1
  ulay := by
    unfold bb1 bb2 b1L b2L
    rw [Ulay_cplL _ _ _ hx.1, spanVecs_map_pairToVec, spanVecs_map_pairToVec, ← Submodule.map_sup,
      spanP_kerL hfo, hfo.bot, sup_eq_left.2 (ImS_le_KerS hx hi)]
    rfl
  wlay := by
    unfold bb2 b2L
    rw [Wlay_cplL _ _ hx.1, spanVecs_map_pairToVec, hfo.bot]
    rfl

/-- `lamQL` computes the coordinates `ℓ` of an element of `KerS`. -/
theorem decVec_lamQL (hx : x.Valid) (hi : 1 ≤ i) {P : FPair}
    (hP : decPair x.field.dec x.n P ∈ KerS x i) :
    decVec x.field.dec (DQ x.field x.n fo) (lamQL x.field x.n fo (pairToVec x.n P)) =
      ℓ (ιE x) (bb1 x fo) (bb2 x fo) (decPair x.field.dec x.n P) ∧
    Reduced x.field (DQ x.field x.n fo) (lamQL x.field x.n fo (pairToVec x.n P)) := by
  have hy : decVec x.field.dec (NN x.n) (pairToVec x.n P) ∈ Ulay (bb1 x fo) (bb2 x fo) := by
    rw [decVec_pairToVec, ← ιE_apply, mem_Ulay_iff' (coordOK hfo hx hi)]
    exact hP
  have h := decVec_lamL _ hx.1 (b1L x.field x.n fo) (b2L x.field x.n fo)
    (coordOK hfo hx hi).indep hy
  refine ⟨?_, h.2⟩
  rw [lamQL, h.1, decVec_pairToVec]
  rfl

end Flag

end GroupIso.W7MTC
