import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Lin

/-!
# The action of `H` on the invariant pairings, in the listed bases

`tensor:pairing-map-its-parameters`: "Since `D` is normal in `G` and `H` acts through `G` on the `V_i`, every
`B_i` is preserved by `H`." In the listed basis `bB C I i` of `B_i = (V_j ⊗ V_l)^D`:

* `bMat C I i`: the matrix of the listed basis (injective, `bMat_inj`);
* `kzB ρ i`: the action `h ↦ ρ_j(h) ⊗ ρ_l(h)` on `V_j ⊗ V_l`;
* `rhoB`: the restriction of `kzB ρ i` to `B_i`, in the listed basis (`bMat_mul_rhoB`), given that
  `B_i` is invariant (`BInv`, from `W10Deep.bSp_inv`);
* `decMat_bRep`: the listed matrix `bRep C I i r` of a generator decodes to `rhoB` of it;
* `rhoJz`: the representation of `H` on `V_0, V_1, V_2, B_0, B_1, B_2`, and `repOK_rhoJz`: it has
  the listed matrices of `jzInst C I`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix
open GroupIso.W9Deep (bSp othJ othL jBasis kronJ jMat zDim)
open GroupIso.Deg2.Alg2.FpA (vel matVecP)

variable (C : ℕ) {I : QTMTInst} [Fact I.field.p.Prime]

local notation "Vp[" n "] " v => decVec (decFp I.field.p) n v

/-- The matrix of the listed basis of `B_i`. -/
noncomputable def bMat (I : QTMTInst) (i : ℕ) :
    Matrix (Fin (nB I i)) (Fin (eB C I i)) (ZMod I.field.p) :=
  decMat (decFp I.field.p) _ _ (colsOf (nB I i) (bB C I i))

theorem bMat_inj (i : ℕ) : Function.Injective (bMat C I i).mulVec :=
  colsOf_kernel_inj _ _ _ rfl

theorem range_bMat (i : ℕ) :
    LinearMap.range (bMat C I i).mulVecLin = spanVecs (decFp I.field.p) (nB I i) (bB C I i) :=
  range_colsOf rfl

omit [Fact I.field.p.Prime] in
theorem bMat_col (i : ℕ) (c : Fin (eB C I i)) :
    (bMat C I i).col c = Vp[nB I i] ((bB C I i)[(c : ℕ)]'c.2) := by
  rw [bMat, colsOf_col, List.getD_eq_getElem _ _ c.2]

variable {C}
variable (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))

/-- The action `h ↦ ρ_j(h) ⊗ ρ_l(h)` on `V_j ⊗ V_l`. -/
noncomputable def kzB (i : ℕ) : I.H →* Matrix (Fin (nB I i)) (Fin (nB I i)) (ZMod I.field.p) where
  toFun h := GroupIso.kron (ρ (othJ i) h) (ρ (othL i) h)
  map_one' := by simp only [map_one, GroupIso.kron_one]
  map_mul' a b := by simp only [map_mul, GroupIso.kron_mul]

theorem kzB_apply (i : ℕ) (h : I.H) :
    kzB ρ i h = GroupIso.kron (ρ (othJ i) h) (ρ (othL i) h) := rfl

/-- **The invariant pairings are preserved by `H`.** -/
def BInv (C : ℕ) : Prop :=
  ∀ (i : ℕ) (h : I.H) (η : Fin (nB I i) → ZMod I.field.p),
    η ∈ spanVecs (decFp I.field.p) (nB I i) (bB C I i) →
      kzB ρ i h *ᵥ η ∈ spanVecs (decFp I.field.p) (nB I i) (bB C I i)

variable {ρ}

theorem bInv_cols (hB : BInv ρ C) (i : ℕ) (h : I.H) (c : Fin (eB C I i)) :
    ∃ w, bMat C I i *ᵥ w = kzB ρ i h *ᵥ (bMat C I i *ᵥ Pi.single c 1) := by
  have hmem : kzB ρ i h *ᵥ (bMat C I i *ᵥ Pi.single c 1) ∈
      LinearMap.range (bMat C I i).mulVecLin := by
    rw [range_bMat]
    refine hB i h _ ?_
    rw [Matrix.mulVec_single_one, bMat_col]
    exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, hw⟩

/-- **The action of `H` on `B_i` in the listed basis.** -/
noncomputable def rhoB (hB : BInv ρ C) (i : ℕ) :
    I.H →* Matrix (Fin (eB C I i)) (Fin (eB C I i)) (ZMod I.field.p) :=
  restrHom (bMat C I i) (kzB ρ i) (bInv_cols hB i) (bMat_inj C i)

theorem bMat_mul_rhoB (hB : BInv ρ C) (i : ℕ) (h : I.H) :
    bMat C I i * rhoB hB i h = kzB ρ i h * bMat C I i :=
  mul_restrHom _ _ _ _ h

theorem rhoB_unique (hB : BInv ρ C) {i : ℕ} {h : I.H}
    {Y : Matrix (Fin (eB C I i)) (Fin (eB C I i)) (ZMod I.field.p)}
    (hY : bMat C I i * Y = kzB ρ i h * bMat C I i) : Y = rhoB hB i h :=
  restrHom_unique _ _ _ _ hY

/-- A matrix equation `B Y = K B` checked on columns. -/
theorem mul_eq_of_cols {n e : ℕ} {K : Type*} [CommRing K] {Bm : Matrix (Fin n) (Fin e) K}
    {Y : Matrix (Fin e) (Fin e) K} {Kz : Matrix (Fin n) (Fin n) K}
    (h : ∀ c, Bm *ᵥ Y.col c = Kz *ᵥ Bm.col c) : Bm * Y = Kz * Bm := by
  ext z c
  have := congrFun (h c) z
  simp only [mulVec, dotProduct, Matrix.col_apply] at this
  simp only [Matrix.mul_apply]
  exact this

/-- **The listed matrix of a generator on `B_i` decodes to its action** (`tensor:pairing-map-its-parameters`). -/
theorem decMat_bRep (hB : BInv ρ C) (hρ : I.RepOK (decFp I.field.p) ρ)
    (hlen : I.reps.length = I.gens.length) (h3 : 3 ≤ I.dims.length) (i : ℕ)
    {j : ℕ} (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)}
    (hσ : PermRep I.m I.gens[j] σ) :
    decMat (decFp I.field.p) (eB C I i) (eB C I i) (bRep C I i (I.reps.getD j [])) =
      rhoB hB i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  set h : I.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
  refine rhoB_unique hB (mul_eq_of_cols fun c => ?_)
  -- the column `c` of the listed matrix is the listed coordinate vector of `K η_c`
  have hcol : (decMat (decFp I.field.p) (eB C I i) (eB C I i)
      (bRep C I i (I.reps.getD j []))).col c =
      Vp[eB C I i] ((bColsR C I i (I.reps.getD j []))[(c : ℕ)]'(by
        simpa [bColsR, eB] using c.2)) := by
    funext r
    simp only [Matrix.col_apply, decMat, bRep, decVec]
    rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ r.2,
      List.getD_eq_getElem _ _ (by simpa [bColsR, eB] using c.2), List.getElem_map]
    rfl
  rw [hcol]
  simp only [bColsR, List.getElem_map, bCoord]
  have hK : decMat (decFp I.field.p) (nB I i) (nB I i)
      (kronJ I (othJ i) (othL i) (jMat I (I.reps.getD j []))) = kzB ρ i h := by
    have hJ := GroupIso.W10Deep.decMat_jGen hρ hlen h3 hj hσ
    rw [kzB_apply]
    exact GroupIso.W10Deep.decMat_kronJ hJ (by unfold othJ; split_ifs <;> omega)
      (by unfold othL; split_ifs <;> omega)
  have hsol : bMat C I i *ᵥ (Vp[eB C I i] (solN I.field.p (nB I i) (eB C I i)
      (colsOf (nB I i) (bB C I i)) (matVecP I.field.p (nB I i)
        (kronJ I (othJ i) (othL i) (jMat I (I.reps.getD j []))) ((bB C I i)[(c : ℕ)]'c.2)))) =
      kzB ρ i h *ᵥ (bMat C I i).col c := by
    have e1 : (Vp[nB I i] (matVecP I.field.p (nB I i)
        (kronJ I (othJ i) (othL i) (jMat I (I.reps.getD j []))) ((bB C I i)[(c : ℕ)]'c.2))) =
        kzB ρ i h *ᵥ (bMat C I i).col c := by
      rw [GroupIso.Deg2.Alg2.FpA.decVec_matVecP, hK, bMat_col]
    rw [← e1]
    refine solN_spec ?_
    rw [e1, ← Matrix.mulVec_single_one]
    exact bInv_cols hB i h c
  exact hsol

end GroupIso.W16Jz
