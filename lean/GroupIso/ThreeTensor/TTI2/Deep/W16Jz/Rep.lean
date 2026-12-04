import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Equiv
import GroupIso.ThreeTensor.TTI2.Deep.G2.Cat

/-!
# The representation of `H` on `𝒮` and the map `𝒥`

* `rhoJz`: the representation of `H` on `V_0, V_1, V_2, B_0, B_1, B_2`; `repOK_rhoJz`: it has the
  listed matrices of `jzInst C I`;
* `L_rhoJz`: `𝒥 L'_h = L_h 𝒥` (`jM_mul`);
* `range_jM`, `jM_liftJ`, `Psp_jz`: `im 𝒥 = J(Z)`, the listed lifts are preimages, and
  `P = ker 𝒥`;
* well-formedness of the listed data of `jzInst C I`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix
open GroupIso.W9Deep (bSp othJ othL jBasis zDim)
open GroupIso.Deg2.Alg2.FpA (vel)
open GroupIso.ThreeTensor.TTI (rootShape)

variable {C : ℕ} {I : QTMTInst}

/-- The span `J(Z)` of the listed spanning vectors. -/
noncomputable def jSp (C : ℕ) (I : QTMTInst) : Submodule (ZMod I.field.p) (Fin I.D → ZMod I.field.p) :=
  spanVecs (decFp I.field.p) I.D (jBasis C I)

theorem jD (hs : I.shape = rootShape) : I.D = zDim I := by
  rw [QTMTInst.D, hs, GroupIso.W4Deep.shapeDim_root]; rfl

/-- **`im 𝒥 = J(Z)`.** -/
theorem range_jM (hs : I.shape = rootShape) :
    LinearMap.range (jM C I).mulVecLin = jSp C I := by
  rw [Matrix.range_mulVecLin, jSp, spanVecs]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  have hlen := jz_D_eq C I
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(jBasis C I)[(t : ℕ)]'(by rw [← nJ, ← hlen]; exact t.2), List.getElem_mem _, ?_⟩
    show _ = (jM C I).col t
    rw [jM_col (jD hs), List.getD_eq_getElem]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hv
    refine ⟨⟨t, by rw [hlen]; exact ht⟩, ?_⟩
    show (jM C I).col _ = _
    rw [jM_col (jD hs), List.getD_eq_getElem _ _ ht]

variable [Fact I.field.p.Prime]
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}

/-- **The representation of `H` on `V_0, V_1, V_2, B_0, B_1, B_2`.** -/
noncomputable def rhoJz (hB : BInv ρ C) : (i : ℕ) → (jzInst C I).H →*
    Matrix (Fin ((jzInst C I).d i)) (Fin ((jzInst C I).d i)) (ZMod I.field.p)
  | 0 => ρ 0
  | 1 => ρ 1
  | 2 => ρ 2
  | 3 => rhoB hB 0
  | 4 => rhoB hB 1
  | 5 => rhoB hB 2
  | _ + 6 => 1

theorem getD_map_lt' {α β : Type*} (f : α → β) (l : List α) (d : β) (d' : α) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j d = f (l.getD j d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- **`rhoJz` has the listed matrices of `jzInst C I`.** -/
theorem repOK_rhoJz (hB : BInv ρ C) (hρ : I.RepOK (decFp I.field.p) ρ)
    (hlen : I.reps.length = I.gens.length) (h3 : 3 ≤ I.dims.length) :
    (jzInst C I).RepOK (decFp I.field.p) (rhoJz hB) := by
  intro i hi j hj σ hσ
  have hi6 : i < 6 := by simpa [jzInst] using hi
  have hjr : j < I.reps.length := hlen ▸ hj
  have e : ((jzInst C I).reps.map fun r => decMat (decFp I.field.p) ((jzInst C I).d i)
      ((jzInst C I).d i) (r.getD i [])).getD j 1 = decMat (decFp I.field.p) ((jzInst C I).d i)
      ((jzInst C I).d i) ((repJ C I (I.reps.getD j [])).getD i []) := by
    show ((I.reps.map (repJ C I)).map _).getD j 1 = _
    rw [getD_map_lt' _ _ _ [] (by simpa using hjr), getD_map_lt' _ _ _ [] hjr]
  rw [e]
  have hI : ∀ k < 3, ρ k ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      decMat (decFp I.field.p) (I.d k) (I.d k) ((I.reps.getD j []).getD k []) := by
    intro k hk
    have := hρ k (by omega) j hj σ hσ
    rwa [getD_map_lt' _ _ _ [] hjr] at this
  interval_cases i
  · exact hI 0 (by norm_num)
  · exact hI 1 (by norm_num)
  · exact hI 2 (by norm_num)
  · exact (decMat_bRep hB hρ hlen h3 0 hj hσ).symm
  · exact (decMat_bRep hB hρ hlen h3 1 hj hσ).symm
  · exact (decMat_bRep hB hρ hlen h3 2 hj hσ).symm

/-- **`𝒥` is equivariant for `rhoJz`.** -/
theorem L_rhoJz (hB : BInv ρ C) (hs : I.shape = rootShape) (h : (jzInst C I).H) :
    jM C I * (jzInst C I).L (rhoJz hB) h = I.L ρ h * jM C I :=
  jM_mul hs (fun i => ρ i h) (fun i => rhoJz hB i h) rfl rfl rfl _ rfl
    (bMat_mul_rhoB hB 0 h) _ rfl (bMat_mul_rhoB hB 1 h) _ rfl (bMat_mul_rhoB hB 2 h)

/-! ### The image and the kernel of `𝒥` -/

theorem solN_spec' {p : ℕ} [Fact p.Prime] {n n' m m' : ℕ} (hn : n' = n) (hm : m' = m)
    {A : FMat} {v : FVec}
    (h : ∃ x, (decMat (decFp p) n' m' A) *ᵥ x = decVec (decFp p) n' v) :
    (decMat (decFp p) n' m' A) *ᵥ (decVec (decFp p) m' (solN p n m A v)) =
      decVec (decFp p) n' v := by
  subst hn; subst hm; exact solN_spec h

theorem kernel_span' {p : ℕ} [Fact p.Prime] {n n' m m' : ℕ} (hn : n' = n) (hm : m' = m)
    (A : FMat) :
    spanVecs (decFp p) m' (FpLA.kernel p n m A) =
      LinearMap.ker (decMat (decFp p) n' m' A).mulVecLin := by
  subst hn; subst hm; exact FpLA.kernel_span _ _ _

/-- **The listed lifts are preimages under `𝒥`.** -/
theorem jM_liftJ (hs : I.shape = rootShape) {v : FVec}
    (hv : decVec (decFp I.field.p) I.D v ∈ jSp C I) :
    jM C I *ᵥ decVec (decFp I.field.p) (jzInst C I).D (liftJ C I v) =
      decVec (decFp I.field.p) I.D v := by
  refine solN_spec' (jD hs) (jz_D_eq C I) ?_
  rw [← range_jM hs] at hv
  obtain ⟨x, hx⟩ := hv
  exact ⟨x, hx⟩

/-- **`P = ker 𝒥`.** -/
theorem Psp_jz (hs : I.shape = rootShape) :
    (jzInst C I).Psp (decFp I.field.p) = LinearMap.ker (jM C I).mulVecLin :=
  kernel_span' (jD hs) (jz_D_eq C I) _

/-- **`N = 𝒮`.** -/
theorem Nsp_jz : (jzInst C I).Nsp (decFp I.field.p) = ⊤ :=
  GroupIso.W10DeepG2.spanVecs_unitRows (jz_D_eq C I)

/-! ### Well-formedness -/

theorem vel_lt_of_wf {p n : ℕ} (hp : 0 < p) {v : FVec} (hv : WellFormedVec p 1 n v) (r : ℕ) :
    vel v r < p := by
  unfold vel
  by_cases hr : r < v.length
  · rw [List.getD_eq_getElem _ _ hr]
    obtain ⟨hl, hb⟩ := hv.2 _ (List.getElem_mem hr)
    match h : v[r] with
    | [] => rw [h] at hl; simp at hl
    | a :: _ => exact hb a (by rw [h]; exact List.mem_cons_self)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hp

theorem bRep_wf (i : ℕ) (r : List FMat) :
    WellFormedMat I.field.p 1 (eB C I i) (eB C I i) (bRep C I i r) := by
  have hp := (Fact.out : I.field.p.Prime).pos
  refine ⟨by simp [bRep], fun row hrow => ?_⟩
  simp only [bRep, List.mem_map, List.mem_range] at hrow
  obtain ⟨k, -, rfl⟩ := hrow
  refine ⟨by simp [bColsR, eB], fun e he => ?_⟩
  obtain ⟨col, hcol, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  obtain ⟨η, -, rfl⟩ := List.mem_map.1 hcol
  exact vel_lt_of_wf hp (solN_wf _ _ _ _) k

end GroupIso.W16Jz
