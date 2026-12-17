import GroupIso.ThreeTensor.TTI2.Deep.G2.AltDefs

/-!
# Step G2 for an alternating component: the matrices `perm(σ) ⊗ μ`

`tensor:degree-two-exit`: the catalogue module
`R = F_p^a ⊗ F_p^m = ⊕_ν (F_p e_ν ⊗ F_p^m)`, on which `h` acts by `perm(π_h) ⊗ μ_h`. In the
flattened coordinates `i = κ + m ν` (`finProdFinEquiv`), `blk i = ν` and `crd i = κ`:

* `permMat σ μ`: the matrix of `perm(σ) ⊗ μ`; `permMat_mul`, `permMat_one`: a homomorphism;
* `decMat_rMat`: the listed matrices (`rMat`) decode to `permMat`;
* `permMat_mulVec`: `permMat` is `AltDom.permTens` in flattened coordinates;
* `sumMat`: the letter sums; `sumMat_mul_permMat`: `Σ ∘ (perm(σ) ⊗ μ) = μ ∘ Σ`;
* `blockSub ν`: the summand `F_p e_ν ⊗ F_p^m` (the vectors supported on the block `ν`), its
  internal direct sum decomposition (`blockSub_isInternal`) and its image
  (`map_permMat_blockSub`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.MatrixGroup (Tens permTens flattenT InAug)

variable {F : Type*} [CommRing F] {a m : ℕ}

/-- The block (the letter `ν`) of a flattened index. -/
def blk (i : Fin (a * m)) : Fin a := (finProdFinEquiv.symm i).1

/-- The coordinate (in `F_p^m`) of a flattened index. -/
def crd (i : Fin (a * m)) : Fin m := (finProdFinEquiv.symm i).2

theorem crd_val (i : Fin (a * m)) : (crd i : ℕ) = i % m := rfl

@[simp] theorem blk_fpe (ν : Fin a) (κ : Fin m) : blk (finProdFinEquiv (ν, κ)) = ν := by
  simp [blk]

@[simp] theorem crd_fpe (ν : Fin a) (κ : Fin m) : crd (finProdFinEquiv (ν, κ)) = κ := by
  simp [crd]

theorem fpe_blk_crd (i : Fin (a * m)) : finProdFinEquiv (blk i, crd i) = i :=
  finProdFinEquiv.apply_symm_apply i

/-- **The matrix of `perm(σ) ⊗ μ`** on `F_p^a ⊗ F_p^m`. -/
def permMat (σ : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (a * m)) (Fin (a * m)) F :=
  Matrix.of fun i i' => if σ (blk i') = blk i then μ (crd i) (crd i') else 0

theorem permMat_apply (σ : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) F)
    (i i' : Fin (a * m)) :
    permMat σ μ i i' = if σ (blk i') = blk i then μ (crd i) (crd i') else 0 := rfl

/-- Sums over the flattened indices as double sums. -/
theorem sum_fin_mul (g : Fin (a * m) → F) :
    ∑ i, g i = ∑ ν : Fin a, ∑ κ : Fin m, g (finProdFinEquiv (ν, κ)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem permMat_mul (σ σ' : Equiv.Perm (Fin a)) (μ μ' : Matrix (Fin m) (Fin m) F) :
    permMat σ μ * permMat σ' μ' = permMat (σ * σ') (μ * μ') := by
  ext i i''
  rw [Matrix.mul_apply, sum_fin_mul, Finset.sum_eq_single (σ' (blk i''))]
  · simp only [permMat_apply, blk_fpe, crd_fpe, Equiv.Perm.mul_apply, ↓reduceIte]
    by_cases h : σ (σ' (blk i'')) = blk i
    · simp [h, Matrix.mul_apply]
    · simp [h]
  · intro ν _ hν
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [permMat_apply, blk_fpe, crd_fpe]
    rw [ite_eq_right (Ne.symm hν), mul_zero]
  · simp

theorem permMat_one : permMat (1 : Equiv.Perm (Fin a)) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  ext i i'
  rw [permMat_apply, show (1 : Matrix (Fin (a * m)) (Fin (a * m)) F) i i' =
    if i = i' then 1 else 0 from Matrix.one_apply]
  by_cases h : i = i'
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases hb : (1 : Equiv.Perm (Fin a)) (blk i') = blk i
    · rw [ite_eq_left hb, Matrix.one_apply, ite_eq_right]
      intro hc
      apply h
      rw [Equiv.Perm.one_apply] at hb
      rw [← fpe_blk_crd i, ← fpe_blk_crd i', hb, hc]
    · rw [ite_eq_right hb]

/-- **`h ↦ perm(π_h) ⊗ μ_h`** as a homomorphism. -/
def permHom {G : Type*} [Group G] (π : G →* Equiv.Perm (Fin a))
    (μ : G →* Matrix (Fin m) (Fin m) F) : G →* Matrix (Fin (a * m)) (Fin (a * m)) F where
  toFun g := permMat (π g) (μ g)
  map_one' := by rw [map_one, map_one, permMat_one]
  map_mul' g h := by rw [map_mul, map_mul, permMat_mul]

/-- The unflattening of a vector of `F_p^{a m}`. -/
def unflat (v : Fin (a * m) → F) : Fin a → Fin m → F := fun ν κ => v (finProdFinEquiv (ν, κ))

theorem flattenT_unflat {p : ℕ} (v : Fin (a * m) → ZMod p) : flattenT (unflat v) = v := by
  funext i
  exact congrArg v (finProdFinEquiv.apply_symm_apply i)

/-- **`permMat` is `perm(σ) ⊗ μ`** in flattened coordinates. -/
theorem permMat_mulVec {p : ℕ} (σ : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p))
    (v : Fin (a * m) → ZMod p) :
    permMat σ μ *ᵥ v = flattenT (permTens σ μ (unflat v)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, flattenT, permTens, unflat]
  rw [sum_fin_mul, Finset.sum_eq_single (σ.symm (blk i))]
  · simp only [permMat_apply, blk_fpe, crd_fpe, Equiv.apply_symm_apply, ↓reduceIte]
    rfl
  · intro ν _ hν
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [permMat_apply, blk_fpe, crd_fpe]
    rw [ite_eq_right, zero_mul]
    intro h
    apply hν
    rw [← h, Equiv.symm_apply_apply]
  · simp

/-! ### The letter sums -/

/-- **The letter sums** `Σ : F_p^a ⊗ F_p^m → F_p^m`. -/
def sumMat : Matrix (Fin m) (Fin (a * m)) F := Matrix.of fun κ i => if crd i = κ then 1 else 0

theorem inAug_unflat_iff {p : ℕ} (v : Fin (a * m) → ZMod p) :
    InAug (unflat v) ↔ (sumMat : Matrix (Fin m) (Fin (a * m)) (ZMod p)) *ᵥ v = 0 := by
  constructor
  · intro h
    funext κ
    have := h κ
    simp only [Matrix.mulVec, dotProduct, sumMat, Matrix.of_apply, Pi.zero_apply]
    rw [sum_fin_mul]
    simp only [crd_fpe, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm] at *
    simpa [unflat] using this
  · intro h κ
    have := congrFun h κ
    simp only [Matrix.mulVec, dotProduct, sumMat, Matrix.of_apply, Pi.zero_apply] at this
    rw [sum_fin_mul] at this
    simp only [crd_fpe, ite_mul, one_mul, zero_mul] at this
    simpa [unflat] using this

theorem sumMat_mul_permMat (σ : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) F) :
    (sumMat : Matrix (Fin m) (Fin (a * m)) F) * permMat σ μ = μ * sumMat := by
  ext κ i'
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_mul]
  simp only [sumMat, permMat_apply, Matrix.of_apply, blk_fpe, crd_fpe, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (σ (blk i'))]
  · simp only [↓reduceIte, Finset.sum_ite_eq']
    simp [mul_ite]
  · intro ν _ hν
    refine Finset.sum_eq_zero fun κ' _ => ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2.symm hν
  · simp

/-! ### The summands -/

/-- **The summand `F_p e_ν ⊗ F_p^m`**: the vectors supported on the block `ν`. -/
def blockSub (ν : Fin a) : Submodule F (Fin (a * m) → F) where
  carrier := {v | ∀ i, blk i ≠ ν → v i = 0}
  add_mem' hv hw i hi := by simp [hv i hi, hw i hi]
  zero_mem' i _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

theorem mem_blockSub {ν : Fin a} {v : Fin (a * m) → F} :
    v ∈ (blockSub ν : Submodule F (Fin (a * m) → F)) ↔ ∀ i, blk i ≠ ν → v i = 0 := Iff.rfl

/-- The summands form an internal direct sum. -/
theorem blockSub_isInternal :
    DirectSum.IsInternal (fun ν : Fin a => (blockSub ν : Submodule F (Fin (a * m) → F))) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro ν
    rw [Submodule.disjoint_def]
    intro v hv hv'
    -- the vectors vanishing on the block `ν`
    let W : Submodule F (Fin (a * m) → F) :=
      { carrier := {v | ∀ i, blk i = ν → v i = 0}
        add_mem' := fun hv hw i hi => by simp [hv i hi, hw i hi]
        zero_mem' := fun i _ => rfl
        smul_mem' := fun c v hv i hi => by simp [hv i hi] }
    have hle : (⨆ j ≠ ν, (blockSub j : Submodule F (Fin (a * m) → F))) ≤ W := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      intro w hw i hi
      exact hw i (by rw [hi]; exact Ne.symm hj)
    have h2 := hle hv'
    funext i
    by_cases hi : blk i = ν
    · exact h2 i hi
    · exact hv i hi
  · rw [eq_top_iff]
    intro v _
    have : v = ∑ ν : Fin a, (fun i => if blk i = ν then v i else 0) := by
      funext i
      simp [Finset.sum_apply, Finset.sum_ite_eq]
    rw [this]
    refine Submodule.sum_mem _ fun ν _ => Submodule.mem_iSup_of_mem ν ?_
    intro i hi
    simp [hi]

theorem blockSub_ne_bot (hm : 0 < m) (ν : Fin a) :
    (blockSub ν : Submodule F (Fin (a * m) → F)) ≠ ⊥ ↔ Nontrivial F := by
  constructor
  · intro h
    by_contra hF
    rw [not_nontrivial_iff_subsingleton] at hF
    exact h (Submodule.eq_bot_of_subsingleton)
  · intro hF h
    have hmem : (Pi.single (finProdFinEquiv (ν, ⟨0, hm⟩)) 1 : Fin (a * m) → F) ∈
        (blockSub ν : Submodule F (Fin (a * m) → F)) := by
      intro i hi
      rw [Pi.single_apply, ite_eq_right]
      intro he
      apply hi
      rw [he, blk_fpe]
    rw [h, Submodule.mem_bot] at hmem
    have := congrFun hmem (finProdFinEquiv (ν, ⟨0, hm⟩))
    simp at this

/-- `perm(σ) ⊗ μ` maps the summand `ν` into the summand `σ ν`. -/
theorem permMat_mem_blockSub (σ : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) F)
    {ν : Fin a} {v : Fin (a * m) → F} (hv : v ∈ (blockSub ν : Submodule F (Fin (a * m) → F))) :
    permMat σ μ *ᵥ v ∈ (blockSub (σ ν) : Submodule F (Fin (a * m) → F)) := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun i' _ => ?_
  rw [permMat_apply]
  by_cases hb : blk i' = ν
  · rw [ite_eq_right (by rw [hb]; exact Ne.symm hi), zero_mul]
  · rw [hv i' hb, mul_zero]

/-- **`perm(σ) ⊗ μ` maps the summand `ν` onto the summand `σ ν`** when it is invertible with
inverse `perm(σ⁻¹) ⊗ μ'`. -/
theorem map_permMat_blockSub (σ : Equiv.Perm (Fin a)) (μ μ' : Matrix (Fin m) (Fin m) F)
    (hμ : μ * μ' = 1) (ν : Fin a) :
    (blockSub ν : Submodule F (Fin (a * m) → F)).map (Matrix.toLin' (permMat σ μ)) =
      blockSub (σ ν) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact permMat_mem_blockSub σ μ hv
  · intro w hw
    refine ⟨permMat σ⁻¹ μ' *ᵥ w, ?_, ?_⟩
    · have := permMat_mem_blockSub σ⁻¹ μ' hw
      rwa [show σ⁻¹ (σ ν) = ν by simp] at this
    · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, permMat_mul, mul_inv_cancel, hμ,
        permMat_one, Matrix.one_mulVec]

end GroupIso.W11DeepG2
