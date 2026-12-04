import GroupIso.Deg2.R2.ConvLayer

/-!
# The conversion: presenting a factor by its own blocks

`transport:present-each-alternating-dominant-factor-inside-auxiliary-module` (Appendix `rewrite:conversion`, cases (i) and (ii) of "Present each
alternating-dominant factor inside an auxiliary module": `R = Y = B`, `K = 0`, with the blocks of
`B` as summands).

Given a change of basis `T` of `B = F_p^e` whose consecutive column blocks (of dimensions `bs`)
are permuted by `H`, the presentation `rbPres` has `R = F_p^e` with the matrices `T⁻¹ ρ_B(h) T`,
the coordinate blocks `bs` as summands, `q = T`, the section `T⁻¹`, `Y = R` and `K = 0`.

* `rbPres`, `rbPres_polyTime`: the presentation and its polynomial time.
* `RBHyp`: the hypotheses (the blocks are permuted, and their stabilizer images are bounded).
* `rbPres_ok`: `rbPres` satisfies `PresOK` under `RBHyp`.
* `rbHyp_zero`: the hypotheses hold for `e = 0` with no blocks.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup GroupIso.Deg2.Alg2 Turing.MultiTapeTM
  Matrix ComputableInPolyTime

/-! ### The presentation -/

/-- The unit vectors of `F_p^e`. -/
def unitsL (e : ℕ) : List FVec := (List.range e).map (FpA.unitV e)

/-- **The presentation of `B = F_p^e` by its own blocks** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`): `n = e`, the
summands `bs`, the matrices `T⁻¹ M T`, `q = T`, the section `T⁻¹`, `Y = R`, `K = 0`. -/
def rbPres (p e : ℕ) (Bm : List FMat) (ld : LayerData) : AuxPres :=
  (e, ld.2.2.2, Bm.map (fun M => FpA.matMulP p e (FpA.matMulP p e ld.2.2.1 M) ld.2.1), ld.2.1,
    ld.2.2.1, unitsL e, unitsL e)

theorem rbPres_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × LayerData => rbPres x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFMat))) encLayerData)
    encAuxPres := by
  have hm := FpA.matMulP_polyTime
  have hu := FpA.unitV_polyTime
  unfold rbPres unitsL
  polytime

/-- `PresOK` is monotone in the stabilizer bound. -/
theorem PresOK.mono {p m : ℕ} {gens : List (List ℕ)} {e : ℕ} {Bm : List FMat} {bnd bnd' : ℕ}
    {pr : AuxPres} (h : PresOK p m gens e Bm bnd pr) (hle : bnd ≤ bnd') :
    PresOK p m gens e Bm bnd' pr :=
  { h with
    rep := fun ρB hρB => by
      obtain ⟨ρR, h1, h2, h3, h4, h5⟩ := h.rep ρB hρB
      exact ⟨ρR, h1, h2, h3, h4, fun α hα => (h5 α hα).trans hle⟩ }

/-! ### The hypotheses -/

variable (p m : ℕ) (gens : List (List ℕ))

/-- **The hypotheses of the presentation by blocks**: `T` is invertible with inverse `T⁻¹`, the
blocks are nonzero with total dimension `e`, and for every representation `ρ_B` with the listed
generator matrices the matrices `T⁻¹ ρ_B(h) T` permute the coordinate blocks, whose stabilizer
images have order at most `bnd`. -/
structure RBHyp (e : ℕ) (Bm : List FMat) (bnd : ℕ) (ld : LayerData) : Prop where
  Bm_len : Bm.length = gens.length
  T_wf : WellFormedMat p 1 e e ld.2.1
  Tinv_wf : WellFormedMat p 1 e e ld.2.2.1
  TT : decMat (decFp p) e e ld.2.1 * decMat (decFp p) e e ld.2.2.1 = 1
  bs_pos : ∀ b ∈ ld.2.2.2, 0 < b
  bs_sum : ld.2.2.2.sum = e
  perm : ∀ ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p),
    HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB →
    ∀ h, ∀ α < ld.2.2.2.length, ∃ β < ld.2.2.2.length,
      (blockSub p e ld.2.2.2 α).map (Matrix.toLin' (decMat (decFp p) e e ld.2.2.1 * ρB h *
          decMat (decFp p) e e ld.2.1)) = blockSub p e ld.2.2.2 β
  card : ∀ ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p),
    HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB →
    ∀ α < ld.2.2.2.length,
      Nat.card {M | ∃ h, (blockSub p e ld.2.2.2 α).map (Matrix.toLin' (decMat (decFp p) e e ld.2.2.1 *
          ρB h * decMat (decFp p) e e ld.2.1)) = blockSub p e ld.2.2.2 α ∧
        M = blockPart ld.2.2.2 α (decMat (decFp p) e e ld.2.2.1 * ρB h *
          decMat (decFp p) e e ld.2.1)} ≤ bnd

/-! ### Correctness -/

section Correct

variable {p m gens} [hp : Fact p.Prime]

theorem rb_dotP_lt (n : ℕ) (r v : FVec) : FpA.dotP p n r v < p := by
  unfold FpA.dotP
  have : ∀ (l : List ℕ) (a : ℕ), a < p → l.foldl (FpA.dotStep p r v) a < p := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a _; exact ih _ (FpA.md_lt _)
  exact this _ 0 hp.out.pos

theorem wellFormed_matMulP' (d : ℕ) (A B : FMat) :
    WellFormedMat p 1 d d (FpA.matMulP p d A B) := by
  refine ⟨by simp [FpA.matMulP], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact rb_dotP_lt _ _ _⟩

theorem unitV_wf' (n r : ℕ) : WellFormedVec p 1 n (FpA.unitV n r) := by
  refine ⟨by simp [FpA.unitV], fun x hx => ?_⟩
  simp only [FpA.unitV, List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  refine ⟨rfl, fun a ha => ?_⟩
  simp at ha
  have := hp.out.one_lt
  split_ifs at ha <;> omega

theorem spanVecs_unitsL (e : ℕ) : spanVecs (decFp p) e (unitsL e) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ k : Fin e, v k • (Pi.single k 1 : Fin e → ZMod p) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hv]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨FpA.unitV e k, List.mem_map.2 ⟨k, List.mem_range.2 k.2, rfl⟩, FpA.decVec_unitV e k k.2⟩

/-- The representation `h ↦ T⁻¹ ρ(h) T`. -/
noncomputable def conjRep {e : ℕ} {G : Type*} [Group G] (T Ti : Matrix (Fin e) (Fin e) (ZMod p))
    (hT : T * Ti = 1) (ρ : G →* Matrix (Fin e) (Fin e) (ZMod p)) :
    G →* Matrix (Fin e) (Fin e) (ZMod p) where
  toFun g := Ti * ρ g * T
  map_one' := by rw [map_one, mul_one]; exact mul_eq_one_comm.1 hT
  map_mul' g h := by
    rw [map_mul]
    calc Ti * (ρ g * ρ h) * T = Ti * ρ g * (T * Ti) * ρ h * T := by rw [hT]; simp [Matrix.mul_assoc]
      _ = Ti * ρ g * T * (Ti * ρ h * T) := by simp [Matrix.mul_assoc]

theorem conjRep_apply {e : ℕ} {G : Type*} [Group G] (T Ti : Matrix (Fin e) (Fin e) (ZMod p))
    (hT : T * Ti = 1) (ρ : G →* Matrix (Fin e) (Fin e) (ZMod p)) (g : G) :
    conjRep T Ti hT ρ g = Ti * ρ g * T := rfl

/-- **The presentation by blocks is an auxiliary presentation** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`). -/
theorem rbPres_ok {e : ℕ} {Bm : List FMat} {bnd : ℕ} {ld : LayerData}
    (h : RBHyp p m gens e Bm bnd ld) : PresOK p m gens e Bm bnd (rbPres p e Bm ld) := by
  set T := decMat (decFp p) e e ld.2.1
  set Ti := decMat (decFp p) e e ld.2.2.1
  have hYsp : Ysp p (rbPres p e Bm ld) = ⊤ := spanVecs_unitsL e
  have hWsp : Wsp p (rbPres p e Bm ld) = ⊤ := spanVecs_unitsL e
  have hQ : Qm p e (rbPres p e Bm ld) = T := rfl
  have hS : Sm p e (rbPres p e Bm ld) = Ti := rfl
  refine
    { mats_len := by
        show (Bm.map _).length = gens.length
        rw [List.length_map, h.Bm_len]
      mats_wf := fun M hM => by
        obtain ⟨M', -, rfl⟩ := List.mem_map.1 hM
        exact wellFormed_matMulP' _ _ _
      Q_wf := h.T_wf
      S_wf := h.Tinv_wf
      Y_len := by show (unitsL e).length = e; simp [unitsL]
      Y_wf := fun v hv => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
        exact unitV_wf' _ _
      W_len := by show (unitsL e).length = e; simp [unitsL]
      W_wf := fun v hv => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
        exact unitV_wf' _ _
      dim_le := by show e ≤ 3 * e; omega
      bs_sum := h.bs_sum
      bs_pos := h.bs_pos
      QS := by rw [hQ, hS]; exact h.TT
      S_mem := fun v => by rw [hYsp]; trivial
      W_le := by
        show ∀ w : Fin e → ZMod p, w ∈ Wsp p (rbPres p e Bm ld) → ∀ y : Fin e → ZMod p,
          y ∈ Ysp p (rbPres p e Bm ld) → T *ᵥ y = 0 → w ⬝ᵥ y = 0
        intro w _ y _ hy
        have e1 : Ti *ᵥ (T *ᵥ y) = y := by
          rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 h.TT, Matrix.one_mulVec]
        rw [← e1, hy, Matrix.mulVec_zero, dotProduct_zero]
      le_W := fun w _ => by rw [hWsp]; trivial
      rep := fun ρB hρB => ?_ }
  refine ⟨conjRep T Ti h.TT ρB, ?_, fun _ => by rw [hYsp]; exact le_top, ?_, ?_, ?_⟩
  · show HomOnGens gens ((Bm.map fun M => FpA.matMulP p e (FpA.matMulP p e ld.2.2.1 M) ld.2.1).map
      (decMat (decFp p) e e)) (conjRep T Ti h.TT ρB)
    intro j hj σ hσ
    rw [conjRep_apply, hρB j hj σ hσ]
    by_cases hjB : j < Bm.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hjB), List.getElem_map,
        List.getD_eq_getElem _ _ (by simpa using hjB), List.getElem_map, List.getElem_map,
        FpA.decMat_matMulP, FpA.decMat_matMulP]
    · rw [List.getD_eq_default _ _ (by simpa using hjB),
        List.getD_eq_default _ _ (by simpa using hjB), Matrix.mul_one,
        mul_eq_one_comm.1 h.TT]
  · intro g y _
    show T *ᵥ (conjRep T Ti h.TT ρB g *ᵥ (show Fin e → ZMod p from y)) =
      ρB g *ᵥ (T *ᵥ (show Fin e → ZMod p from y))
    rw [conjRep_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.TT, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  · exact h.perm ρB hρB
  · exact h.card ρB hρB

omit hp in
/-- For `e = 0`, the hypotheses hold with no blocks. -/
theorem rbHyp_zero {Bm : List FMat} (hBm : Bm.length = gens.length) (bnd : ℕ) :
    RBHyp p m gens 0 Bm bnd (0, [], [], []) where
  Bm_len := hBm
  T_wf := ⟨rfl, by simp⟩
  Tinv_wf := ⟨rfl, by simp⟩
  TT := Subsingleton.elim _ _
  bs_pos := by simp
  bs_sum := rfl
  perm := fun _ _ _ α hα => absurd hα (by simp)
  card := fun _ _ α hα => absurd hα (by simp)

end Correct

end GroupIso.Deg2.W3Convert
