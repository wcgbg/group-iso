import GroupIso.MatrixGroup.LC.Standard

/-!
# `thm:large-component`, item 1: the block group and the multiplicity coordinates

`matrix:step-2-large-local-components-diagonal-links`, `thm:group-1`, `app:matrix-homogeneous`. For a block `s` with its block action
(`BlockSpec`):

* `basOK_of_blockSpec`, `blockGroup_eq`, `blockGroup_card`, `blockGroup_primitive`: the listed
  vectors are a basis of `U_s` modulo `L_s`, the listed matrices generate the image `P_s` of the
  stabiliser, `|P_s| = [Stab : Ker]`, and `P_s` is irreducible and linearly primitive
  (from `FlagOut.Spec.primitive`).
* `decVec_liftVecF`, `liftVecF_wf`: the list-level lift computes `liftL`.
* `coordsOK_of_homog`: the multiplicity coordinates computed from the output of
  `app:matrix-homogeneous` are explicit coordinates `U_s/L_s ≅ X^{⊕ m}` (`CoordsOK`).

All proved.
-/

namespace GroupIso.MatrixGroup.LC

open Matrix GroupIso.GroupIsoSec.ModAlg

section Block

variable {p d : ℕ} [Fact p.Prime] (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut)

theorem vecSpan_eq_span_range (n : ℕ) (l : List FVec) :
    vecSpan p n l = Submodule.span (ZMod p)
      (Set.range fun k : Fin l.length => decVec (decFp p) n l[k]) := by
  unfold vecSpan spanVecs
  congr 1
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, List.getElem_mem k.2, rfl⟩

variable {H o}

theorem basOK_of_blockSpec {L U : Submodule (ZMod p) (Vec p d)} {b : BlockOut}
    (hb : BlockSpec H L U b) (hLU : L ≤ U) : BasOK L U (basOf p d b) :=
  basOK_of_card hLU (by rw [← hb.span, vecSpan_eq_span_range]; rfl) hb.dim

variable (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o) {b : BlockOut}
  (hb : BlockSpec H (FlagOut.L p d o s) (FlagOut.U p d o s) b)

include hS hs in
theorem flag_L_map' : ∀ h ∈ H, (FlagOut.L p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
    FlagOut.L p d o s := fun h hh => flag_L_map H o hS s hs h hh

include hS hs in
theorem flag_LU : FlagOut.L p d o s < FlagOut.U p d o s := (flag_U_le H o hS s hs).1

/-- The block group `P_s = ⟨mats⟩` is the image of the stabiliser. -/
theorem blockGroup_eq :
    matGroup p b.1.length b.2.2.1 =
      (stabHom (basOK_of_blockSpec hb (flag_LU hS hs).le) (flag_L_map' hS hs)).range :=
  (stabHom_range_eq _ _ b.2.1 b.2.2.1 hb.len hb.lifts hb.gen hb.rel).symm

include hS hs hb in
/-- `|P_s| = [Stab : Ker]`. -/
theorem blockGroup_card :
    Nat.card (matGroup p b.1.length b.2.2.1) =
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex
        (stabSub H (FlagOut.U p d o s)) := by
  rw [blockGroup_eq hS hs hb]
  exact card_stabHom_range _ _

include hS hs hb in
/-- `P_s` is irreducible and linearly primitive (`thm:group-1`, item 2). -/
theorem blockGroup_primitive :
    IsLinearlyPrimitiveRel (matGroup p b.1.length b.2.2.1) ⊥ ⊤ := by
  rw [blockGroup_eq hS hs hb]
  obtain ⟨hi, ha⟩ := blockIdx_getD o s hs
  exact blockHom_primitive _ _ _ _ (hS.primitive _ hi _ ha)

end Block

/-! ### The lift of vectors -/

section Lift

variable {p d : ℕ} [Fact p.Prime]

theorem velt_cast (v : FVec) (i : ℕ) : ((velt v i : ℕ) : ZMod p) = decFp p (v.getD i []) := rfl

/-- `liftVecF` computes `liftL`. -/
theorem decVec_liftVecF (bas : List FVec) (y : FVec) :
    decVec (decFp p) d (liftVecF p d bas y) =
      liftL (fun k : Fin bas.length => decVec (decFp p) d bas[k])
        (decVec (decFp p) bas.length y) := by
  funext r
  rw [liftL_apply, Finset.sum_apply]
  simp only [decVec, liftVecF]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [decFp, List.headD_cons]
  rw [dotRow_cast]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ((basMat d bas).getD r []).getD j [] = [velt bas[j] r] := by
    simp [basMat, List.getD_eq_getElem?_getD, r.2, j.2]
  rw [h1, List.headD_cons, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem liftVecF_wf (bas : List FVec) (y : FVec) : WellFormedVec p 1 d (liftVecF p d bas y) := by
  refine ⟨by simp [liftVecF], fun e he => ?_⟩
  simp only [liftVecF, List.mem_map, List.mem_range] at he
  obtain ⟨r, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by
    rw [List.mem_singleton] at ha
    rw [ha]; exact Alg.dotRow_lt _ _ _ _⟩

end Lift

/-! ### The multiplicity coordinates -/

section Coords

variable {p d : ℕ} [Fact p.Prime] {L U : Submodule (ZMod p) (Vec p d)} {bas : List FVec}

omit [Fact p.Prime] in
theorem coordM_coordsOfHom (hm : HomogOut) : coordM (coordsOfHom p d bas hm) = hm.2.2.length := by
  simp [coordM, coordsOfHom]

omit [Fact p.Prime] in
theorem coordN_coordsOfHom (hm : HomogOut) (h : hm.2.2 ≠ []) :
    coordN (coordsOfHom p d bas hm) = hm.1.length := by
  obtain ⟨F, Fs, hF⟩ := List.exists_cons_of_ne_nil h
  simp [coordN, coordsOfHom, hF]

theorem coordVec_coordsOfHom (hm : HomogOut) {a k : ℕ} (ha : a < hm.2.2.length)
    (hk : k < hm.1.length) :
    coordVec (p := p) (coordsOfHom p d bas hm) a k =
      liftL (fun i : Fin bas.length => decVec (decFp p) d bas[i])
        (decMat (decFp p) bas.length hm.1.length hm.2.2[a] *ᵥ Pi.single ⟨k, hk⟩ 1) := by
  have hw : (coordsOfHom p d bas hm).getD a [] = (List.range hm.1.length).map fun k =>
      liftVecF p d bas (Alg.colOfR bas.length hm.2.2[a] k) := by
    simp [coordsOfHom, List.getD_eq_getElem?_getD, ha]
  unfold coordVec
  rw [hw]
  have hv : ((List.range hm.1.length).map fun k =>
      liftVecF p d bas (Alg.colOfR bas.length hm.2.2[a] k)).getD k [] =
      liftVecF p d bas (Alg.colOfR bas.length hm.2.2[a] k) := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hv, decVec_liftVecF]
  congr 1
  exact Alg.colOfR_dec (p := p) bas.length hm.2.2[a] ⟨k, hk⟩

/-- **The multiplicity coordinates** (`app:matrix-homogeneous`): if the listed maps `f_a : X → W`
(`d_s × n` matrices) give an isomorphism `X^{⊕ m} ≅ F_p^{d_s}`, the lifted vectors
`w a k = lift (f_a e_k)` are explicit coordinates `U/L ≅ X^{⊕ m}`. -/
theorem coordsOK_of_homog (hb : BasOK L U (fun i : Fin bas.length => decVec (decFp p) d bas[i]))
    (hm : HomogOut) (hiso : Function.Bijective fun Y : Fin hm.2.2.length → Fin hm.1.length →
      ZMod p => ∑ j : Fin hm.2.2.length,
        decMat (decFp p) bas.length hm.1.length hm.2.2[j] *ᵥ Y j)
    (hds : 0 < bas.length) :
    CoordsOK L U bas.length (coordsOfHom p d bas hm) := by
  set m := hm.2.2.length
  set n := hm.1.length
  set f := fun Y : Fin m → Fin n → ZMod p =>
    ∑ j : Fin m, decMat (decFp p) bas.length n hm.2.2[j] *ᵥ Y j with hf
  -- there is at least one copy
  have hm0 : hm.2.2 ≠ [] := by
    intro h0
    have hm0' : m = 0 := by simp [m, h0]
    have hcard := Fintype.card_congr (Equiv.ofBijective f hiso)
    rw [Fintype.card_fun, Fintype.card_fin, hm0', pow_zero, Fintype.card_fun, ZMod.card,
      Fintype.card_fin] at hcard
    have : 1 < p ^ bas.length := Nat.one_lt_pow hds.ne' (Fact.out : p.Prime).one_lt
    omega
  have hM := coordM_coordsOfHom (p := p) (d := d) (bas := bas) hm
  have hN := coordN_coordsOfHom (p := p) (d := d) (bas := bas) hm hm0
  refine ⟨fun l hl => ?_, fun a ha k hk => ?_, ?_, ?_⟩
  · rw [hN]
    simp only [coordsOfHom, List.mem_map] at hl
    obtain ⟨F, -, rfl⟩ := hl
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨k, -, rfl⟩ := hv
    exact liftVecF_wf _ _
  · rw [hM] at ha; rw [hN] at hk
    rw [coordVec_coordsOfHom hm ha hk]
    exact hb.liftL_mem _
  · rw [hM, hN]
    have hcard := Fintype.card_congr (Equiv.ofBijective f hiso)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm] at hcard
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard
  · -- the vectors `f_a e_k` span `F_p^{d_s}`
    set g : Fin m × Fin n → Vec p bas.length := fun q =>
      decMat (decFp p) bas.length n hm.2.2[q.1] *ᵥ Pi.single q.2 1 with hg
    have hspan : Submodule.span (ZMod p) (Set.range g) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨Y, rfl⟩ := hiso.2 v
      refine Submodule.sum_mem _ fun j _ => ?_
      have : decMat (decFp p) bas.length n hm.2.2[j] *ᵥ Y j = ∑ k : Fin n, Y j k • g (j, k) := by
        conv_lhs => rw [show Y j = ∑ k : Fin n, Y j k • Pi.single k 1 by
          ext i; simp [Finset.sum_apply, Pi.single_apply]]
        rw [Matrix.mulVec_sum]
        simp [hg, Matrix.mulVec_smul]
      rw [this]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, k), rfl⟩)
    have hcv : ∀ q : Fin m × Fin n, coordVec (p := p) (coordsOfHom p d bas hm) q.1 q.2 =
        liftL (fun i : Fin bas.length => decVec (decFp p) d bas[i]) (g q) := fun q =>
      coordVec_coordsOfHom hm q.1.2 q.2.2
    apply le_antisymm
    · refine sup_le hb.le (Submodule.span_le.2 ?_)
      rintro _ ⟨a, ha, k, hk, rfl⟩
      rw [hM] at ha; rw [hN] at hk
      rw [coordVec_coordsOfHom hm ha hk]
      exact hb.liftL_mem _
    · rw [← hb.span, ← range_liftL]
      refine sup_le_sup_left ?_ _
      rw [LinearMap.range_eq_map, ← hspan, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q.1.1, by rw [hM]; exact q.1.2, q.2.1, by rw [hN]; exact q.2.2, hcv q⟩

end Coords

end GroupIso.MatrixGroup.LC
