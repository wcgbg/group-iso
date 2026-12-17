import GroupIso.Deg2.Cl.ResSem

/-!
# Step C5: the coordinates of `ker π`

`family:embedding-projection-construction`, `family:representation-reduction` (clause (iv) of `family:representation-reduction`): the
degree-one presentation `ker π ≅ ⊕_λ U_λ ⊗ F_p^{m_λ}` in the copy-major coordinates of the
residual instance. For an answer `o` satisfying `ReprRedInst.Spec`:

* `embZ`: the embedding of the coordinates into `I`, `z ↦ Σ_λ emb_λ(z_λ)`, where `z_λ` are the
  coordinates of the block of `λ` in the factor-major order of the listed embeddings (`zz`);
* `embZ_sum`: it is the combination of the listed columns `kerCols`;
* `embZ_equivariant`: it intertwines the block-diagonal action `1 ⊗ ρ_{U_λ}` with the action on
  `I`, modulo the denominator of `I`;
* `embZ_surj`, `embZ_inj`: it is an isomorphism onto `ker π` modulo the denominator of `I`.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.Classical

noncomputable section Core

variable (J : QTMTInst) (o : ReprRedOut)

/-- The kernel summand `e`, read with `getD`. -/
abbrev ksE (e : Fin o.ker.length) : Option (ℕ × Bool) × ℕ × FMat := o.ker.getD e ks0

/-- The dimension of the coordinates of `ker π`. -/
abbrev D1 : ℕ := kDim J.dims o.ker

/-- The concatenated coordinates of the blocks. -/
abbrev τK : ((e : Fin o.ker.length) × Fin (nK J.dims o.ker e)) ≃ Fin (D1 J o) :=
  bτ (nK J.dims o.ker) (kDim_eq J.dims o.ker)

/-- The coordinates of the block of `e`, in the factor-major order of the listed embedding. -/
def zz (z : Fin (D1 J o) → ZMod J.field.p) (e : Fin o.ker.length) :
    Fin ((toRR J).kerDim (ksE o e)) → ZMod J.field.p :=
  fun i => z (τK J o ⟨e, (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e).symm i⟩)

/-- **The embedding of the coordinates of `ker π` into `I`.** -/
def embZ (z : Fin (D1 J o) → ZMod J.field.p) : Fin o.modI.dim → ZMod J.field.p :=
  ∑ e, (toRR J).kerEmb o.modI.dim (ksE o e) (zz J o z e)

theorem zz_add (z z' : Fin (D1 J o) → ZMod J.field.p) (e : Fin o.ker.length) :
    zz J o (z + z') e = zz J o z e + zz J o z' e := rfl

theorem zz_sub (z z' : Fin (D1 J o) → ZMod J.field.p) (e : Fin o.ker.length) :
    zz J o (z - z') e = zz J o z e - zz J o z' e := rfl

theorem embZ_add (z z' : Fin (D1 J o) → ZMod J.field.p) :
    embZ J o (z + z') = embZ J o z + embZ J o z' := by
  simp only [embZ, zz_add, map_add, Finset.sum_add_distrib]

theorem embZ_sub (z z' : Fin (D1 J o) → ZMod J.field.p) :
    embZ J o (z - z') = embZ J o z - embZ J o z' := by
  simp only [embZ, zz_sub, map_sub, Finset.sum_sub_distrib]

/-- The block-diagonal action on the coordinates of `ker π`, block by block: `1 ⊗ C_λ` in the
copy-major coordinates is `C_λ ⊗ 1` in the factor-major coordinates. -/
theorem zz_bdiag (C : ∀ e, Matrix (Fin (udK J.dims o.ker e)) (Fin (udK J.dims o.ker e))
      (ZMod J.field.p)) (z : Fin (D1 J o) → ZMod J.field.p) (e : Fin o.ker.length) :
    zz J o (bdiag (nK J.dims o.ker) (kDim_eq J.dims o.ker)
        (copyBlk (nK J.dims o.ker) (nK_eq J.dims o.ker) C) *ᵥ z) e =
      kron (C e) (1 : Matrix (Fin (muK o.ker e)) (Fin (muK o.ker e)) (ZMod J.field.p)) *ᵥ
        zz J o z e := by
  funext i
  have h := congrFun (bdiag_mulVec (nK J.dims o.ker) (kDim_eq J.dims o.ker)
    (copyBlk (nK J.dims o.ker) (nK_eq J.dims o.ker) C) z e)
    ((swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e).symm i)
  simp only [blk] at h
  simp only [zz]
  rw [h]
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e).symm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [copyBlk_swap]
  have hi : (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e)
      ((swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e).symm i) = i :=
    Equiv.apply_symm_apply _ _
  have hi' : (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e)
      ((swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e).symm i') = i' :=
    Equiv.apply_symm_apply _ _
  rw [hi, hi']
  rfl

/-! ### The columns of the embedding -/

theorem decVec_kerCols (a : (e : Fin o.ker.length) × Fin (nK J.dims o.ker e)) :
    decVec (decFp J.field.p) o.modI.dim ((kerCols J.dims o.ker o.modI.dim).getD (τK J o a) []) =
      fun r => decMat (decFp J.field.p) o.modI.dim ((toRR J).kerDim (ksE o a.1)) (kEmb o.ker a.1) r
        (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) a.1 a.2) := by
  funext r
  rw [kerCols, getD_bτ J.dims o.ker (kcBlock J.dims o.ker o.modI.dim)
    (fun e => by simp [kcBlock])]
  simp only [kcBlock, decVec, decMat]
  rw [getD_map_range _ _ (show (a.2 : ℕ) < kN J.dims (o.ker.getD a.1 ks0) from a.2.2), kcCol,
    getD_map_range _ _ r.2, swapIdx_val]
  rfl

/-- `embZ` is the combination of the listed columns. -/
theorem embZ_sum (z : Fin (D1 J o) → ZMod J.field.p) :
    ∑ c, z c • decVec (decFp J.field.p) o.modI.dim ((kerCols J.dims o.ker o.modI.dim).getD c []) =
      embZ J o z := by
  rw [sum_bτ (nK J.dims o.ker) (kDim_eq J.dims o.ker), embZ]
  refine Finset.sum_congr rfl fun e _ => ?_
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ReprRedInst.kerEmb, ReprRedInst.matMap,
    LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, mulVec, dotProduct]
  refine Fintype.sum_equiv (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e) _ _ fun j => ?_
  have h := congrFun (decVec_kerCols J o ⟨e, j⟩) r
  simp only at h
  rw [h, mul_comm]
  simp only [zz, Equiv.symm_apply_apply]
  rfl

/-! ### Clause (iv) of `family:representation-reduction` in the coordinates -/

variable [Fact J.field.p.Prime]

/-- **Equivariance of the coordinates.** -/
theorem embZ_equivariant (ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p))
    (hker : ∀ e ∈ o.ker, MapsAdd ((toRR J).kerRep e) ⊤ ⊥ (matRepZ ρI)
      ((toRR J).numOf o.modI) ((toRR J).denOf o.modI) ((toRR J).kerEmb o.modI.dim e))
    (g : (toRR J).grp) (z : Fin (D1 J o) → ZMod J.field.p) :
    embZ J o (bdiag (nK J.dims o.ker) (kDim_eq J.dims o.ker)
        (copyBlk (nK J.dims o.ker) (nK_eq J.dims o.ker)
          (fun e => show Matrix (Fin (udK J.dims o.ker e)) (Fin (udK J.dims o.ker e))
            (ZMod J.field.p) from ((toRR J).kerTypeRep (kTy o.ker e) g).val)) *ᵥ z) -
      ((ρI g : GL _ _) : Matrix _ _ (ZMod J.field.p)) *ᵥ embZ J o z ∈ (toRR J).denOf o.modI := by
  rw [embZ, embZ, Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun e _ => ?_
  rw [zz_bdiag]
  have hm : ksE o e ∈ o.ker := by
    rw [ksE, List.getD_eq_getElem _ _ e.2]; exact List.getElem_mem _
  exact (hker _ hm).2.2 g (zz J o z e) trivial

/-- The two clauses of (iv) on sums, read with `getD`. -/
theorem ker_clauses_getD
    (hsurj : ∀ y ∈ (toRR J).numOf o.modI,
      (toRR J).matMap o.modE.dim o.modI.dim o.pi y ∈ (toRR J).denOf o.modE →
      ∃ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim o.ker[e]) → ZMod (toRR J).p,
        y - ∑ e, (toRR J).kerEmb o.modI.dim o.ker[e] (xs e) ∈ (toRR J).denOf o.modI)
    (hinj : ∀ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim o.ker[e]) → ZMod (toRR J).p,
      ∑ e, (toRR J).kerEmb o.modI.dim o.ker[e] (xs e) ∈ (toRR J).denOf o.modI → ∀ e, xs e = 0) :
    (∀ y ∈ (toRR J).numOf o.modI,
      (toRR J).matMap o.modE.dim o.modI.dim o.pi y ∈ (toRR J).denOf o.modE →
      ∃ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (ksE o e)) → ZMod (toRR J).p,
        y - ∑ e, (toRR J).kerEmb o.modI.dim (ksE o e) (xs e) ∈ (toRR J).denOf o.modI) ∧
    (∀ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (ksE o e)) → ZMod (toRR J).p,
      ∑ e, (toRR J).kerEmb o.modI.dim (ksE o e) (xs e) ∈ (toRR J).denOf o.modI →
        ∀ e, xs e = 0) := by
  have hG : (fun e : Fin o.ker.length => ksE o e) = fun e => o.ker[e] :=
    funext fun e => List.getD_eq_getElem _ _ e.2
  suffices H : ∀ G : Fin o.ker.length → Option (ℕ × Bool) × ℕ × FMat, G = (fun e => o.ker[e]) →
      (∀ y ∈ (toRR J).numOf o.modI,
        (toRR J).matMap o.modE.dim o.modI.dim o.pi y ∈ (toRR J).denOf o.modE →
        ∃ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (G e)) → ZMod (toRR J).p,
          y - ∑ e, (toRR J).kerEmb o.modI.dim (G e) (xs e) ∈ (toRR J).denOf o.modI) ∧
      (∀ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (G e)) → ZMod (toRR J).p,
        ∑ e, (toRR J).kerEmb o.modI.dim (G e) (xs e) ∈ (toRR J).denOf o.modI →
          ∀ e, xs e = 0) from H _ hG
  rintro G rfl
  exact ⟨hsurj, hinj⟩

/-- **Surjectivity of the coordinates onto `ker π`.** -/
theorem embZ_surj
    (hsurj : ∀ y ∈ (toRR J).numOf o.modI,
      (toRR J).matMap o.modE.dim o.modI.dim o.pi y ∈ (toRR J).denOf o.modE →
      ∃ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (ksE o e)) → ZMod (toRR J).p,
        y - ∑ e, (toRR J).kerEmb o.modI.dim (ksE o e) (xs e) ∈ (toRR J).denOf o.modI)
    {y : Fin o.modI.dim → ZMod J.field.p} (hy : y ∈ (toRR J).numOf o.modI)
    (hπ : (toRR J).matMap o.modE.dim o.modI.dim o.pi y ∈ (toRR J).denOf o.modE) :
    ∃ z, y - embZ J o z ∈ (toRR J).denOf o.modI := by
  obtain ⟨xs, hxs⟩ := hsurj y hy hπ
  let F : ((e : Fin o.ker.length) × Fin (nK J.dims o.ker e)) → ZMod J.field.p :=
    fun a => xs a.1 (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) a.1 a.2)
  refine ⟨fun r => F ((τK J o).symm r), ?_⟩
  convert hxs using 3
  rw [embZ]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  funext i
  simp only [zz]
  rw [Equiv.symm_apply_apply]
  have hi : (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e)
      ((swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e).symm i) = i :=
    Equiv.apply_symm_apply _ _
  simp only [F]
  rw [hi]

/-- **Injectivity of the coordinates modulo the denominator of `I`.** -/
theorem embZ_inj
    (hinj : ∀ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (ksE o e)) → ZMod (toRR J).p,
      ∑ e, (toRR J).kerEmb o.modI.dim (ksE o e) (xs e) ∈ (toRR J).denOf o.modI →
        ∀ e, xs e = 0)
    {z : Fin (D1 J o) → ZMod J.field.p} (hz : embZ J o z ∈ (toRR J).denOf o.modI) : z = 0 := by
  have h := hinj (zz J o z) hz
  funext r
  obtain ⟨⟨e, j⟩, rfl⟩ := (τK J o).surjective r
  have := congrFun (h e) (swapIdx (nK J.dims o.ker) (nK_eq J.dims o.ker) e j)
  simp only [zz, Equiv.symm_apply_apply] at this
  exact this

end Core

end GroupIso.Deg2.Cl
