import GroupIso.Classical.Alg.Cogen.W11.SumModels
import GroupIso.Classical.Alg.Cogen.PowMain

/-!
# Direct sums of answers on lists

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace
`GroupIso.W11Cogen`: the direct sum of two answers of `family:representation-reduction` that are
target models in explicit coordinates (`E = I`, `π = id`, no kernel), on lists.

* `inlL`, `inrL`, `diagL`: a vector in the first or second block of `F_p^{m+n}`, and the
  block-diagonal matrix of two matrices.
* `sumQ`: the direct sum of two presented subquotients (block-diagonal actions, numerators and
  denominators spanned by the block copies of the spanning vectors).
* `sumModel`: the direct sum of two presented target models (the summands of both, the block
  copies of the relations).
* `sumOut`: the direct sum of two answers, with `I = E` the direct sum of their modules `E`.
* `numOf_sumQ`, `denOf_sumQ`, `presRep_sumQ`, `diagGL_isRep`, `get_matMap_diagL`: the decoded
  forms.
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W3Cogen

/-! ### Lists -/

/-- The vector `v` (of `F_p^m`) in the first block of `F_p^{m+n}`. -/
def inlL (m n : ℕ) (v : FVec) : FVec :=
  (List.range (m + n)).map fun k => if k < m then v.getD k [] else []

/-- The vector `v` (of `F_p^n`) in the second block of `F_p^{m+n}`. -/
def inrL (m n : ℕ) (v : FVec) : FVec :=
  (List.range (m + n)).map fun k => if k < m then [] else v.getD (k - m) []

/-- The block-diagonal `(r₁ + r₂) × (c₁ + c₂)` matrix with blocks `A` (`r₁ × c₁`) and `B`
(`r₂ × c₂`). -/
def diagL (r₁ c₁ r₂ c₂ : ℕ) (A B : FMat) : FMat :=
  (List.range (r₁ + r₂)).map fun i => (List.range (c₁ + c₂)).map fun j =>
    if i < r₁ then (if j < c₁ then (A.getD i []).getD j [] else [])
    else (if j < c₁ then [] else (B.getD (i - r₁) []).getD (j - c₁) [])

/-- The direct sum of two presented subquotients. -/
def sumQ (Q₁ Q₂ : QuotPres) : QuotPres where
  dim := Q₁.dim + Q₂.dim
  act := (List.range (max Q₁.act.length Q₂.act.length)).map fun j =>
    diagL Q₁.dim Q₁.dim Q₂.dim Q₂.dim (Q₁.act.getD j []) (Q₂.act.getD j [])
  A := Q₁.A.map (inlL Q₁.dim Q₂.dim) ++ Q₂.A.map (inrL Q₁.dim Q₂.dim)
  B := Q₁.B.map (inlL Q₁.dim Q₂.dim) ++ Q₂.B.map (inrL Q₁.dim Q₂.dim)

/-- The direct sum of two presented target models: the summands of both (so the second model
occupies the second block of the flattened coordinates) and the block copies of the relations. -/
def sumModel (M₁ M₂ : ModelPres) : ModelPres where
  summands := M₁.summands ++ M₂.summands
  rel := M₁.rel.map (inlL M₁.dim M₂.dim) ++ M₂.rel.map (inrL M₁.dim M₂.dim)

/-- **The direct sum of two answers** that are target models in explicit coordinates: `I = E`
is the direct sum of their modules `E`, `π` is the block-diagonal sum of their maps `π`, the kernel
presentation is empty, the target model is the direct sum of theirs, and `toModel` is
block-diagonal. -/
def sumOut (o₁ o₂ : ReprRedOut) : ReprRedOut where
  modI := sumQ o₁.modE o₂.modE
  modE := sumQ o₁.modE o₂.modE
  iota := []
  pi := diagL o₁.modE.dim o₁.modE.dim o₂.modE.dim o₂.modE.dim o₁.pi o₂.pi
  ker := []
  model := sumModel o₁.model o₂.model
  toModel := diagL o₁.model.dim o₁.modE.dim o₂.model.dim o₂.modE.dim o₁.toModel o₂.toModel

/-! ### Decoding -/

section Decode

variable {p : ℕ}

theorem decVec_inlL (m n : ℕ) (v : FVec) :
    decVec (decFp p) (m + n) (inlL m n v) = (vecBi m n).put₁ (decVec (decFp p) m v) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · change _ = Sum.elim _ (0 : Fin n → ZMod p) (finSumFinEquiv.symm (Fin.castAdd n i))
    rw [finSumFinEquiv_symm_apply_castAdd]
    have hi : (i : ℕ) < m + n := by omega
    simp [decVec, inlL, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  · change _ = Sum.elim _ (0 : Fin n → ZMod p) (finSumFinEquiv.symm (Fin.natAdd m i))
    rw [finSumFinEquiv_symm_apply_natAdd]
    have hi : m + (i : ℕ) < m + n := by omega
    simp [decVec, inlL, List.getD_eq_getElem?_getD, decFp_nil]

theorem decVec_inrL (m n : ℕ) (v : FVec) :
    decVec (decFp p) (m + n) (inrL m n v) = (vecBi m n).put₂ (decVec (decFp p) n v) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · change _ = Sum.elim (0 : Fin m → ZMod p) _ (finSumFinEquiv.symm (Fin.castAdd n i))
    rw [finSumFinEquiv_symm_apply_castAdd]
    have hi : (i : ℕ) < m + n := by omega
    simp [decVec, inrL, List.getD_eq_getElem?_getD, List.getElem?_range hi, decFp_nil]
  · change _ = Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd m i))
    rw [finSumFinEquiv_symm_apply_natAdd]
    have hi : m + (i : ℕ) < m + n := by omega
    simp [decVec, inrL, List.getD_eq_getElem?_getD]

theorem decMat_diagL_apply (r₁ c₁ r₂ c₂ : ℕ) (A B : FMat) (i : Fin (r₁ + r₂)) (j : Fin (c₁ + c₂)) :
    decMat (decFp p) (r₁ + r₂) (c₁ + c₂) (diagL r₁ c₁ r₂ c₂ A B) i j =
      Matrix.fromBlocks (decMat (decFp p) r₁ c₁ A) 0 0 (decMat (decFp p) r₂ c₂ B)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
    refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
    simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · have hx : (x : ℕ) < r₁ + r₂ := by omega
    have hy : (y : ℕ) < c₁ + c₂ := by omega
    simp [decMat, diagL, List.getD_eq_getElem?_getD, List.getElem?_range hx, List.getElem?_range hy]
  · have hx : (x : ℕ) < r₁ + r₂ := by omega
    have hy : c₁ + (y : ℕ) < c₁ + c₂ := by omega
    simp [decMat, diagL, List.getD_eq_getElem?_getD, List.getElem?_range hx,
      decFp_nil]
  · have hx : r₁ + (x : ℕ) < r₁ + r₂ := by omega
    have hy : (y : ℕ) < c₁ + c₂ := by omega
    simp [decMat, diagL, List.getD_eq_getElem?_getD, List.getElem?_range hy,
      decFp_nil]
  · have hx : r₁ + (x : ℕ) < r₁ + r₂ := by omega
    have hy : c₁ + (y : ℕ) < c₁ + c₂ := by omega
    simp [decMat, diagL, List.getD_eq_getElem?_getD]

theorem decMat_diagL_sq (m n : ℕ) (A B : FMat) :
    decMat (decFp p) (m + n) (m + n) (diagL m m n n A B) =
      blockSum (decMat (decFp p) m m A) (decMat (decFp p) n n B) := by
  ext i j
  rw [decMat_diagL_apply]
  rfl

/-- The block-diagonal matrix acts blockwise. -/
theorem get_mulVec_diagL (r₁ c₁ r₂ c₂ : ℕ) (A B : FMat) (v : Fin (c₁ + c₂) → ZMod p) :
    (vecBi r₁ r₂).get₁ (decMat (decFp p) (r₁ + r₂) (c₁ + c₂) (diagL r₁ c₁ r₂ c₂ A B) *ᵥ v) =
        decMat (decFp p) r₁ c₁ A *ᵥ (vecBi c₁ c₂).get₁ v ∧
      (vecBi r₁ r₂).get₂ (decMat (decFp p) (r₁ + r₂) (c₁ + c₂) (diagL r₁ c₁ r₂ c₂ A B) *ᵥ v) =
        decMat (decFp p) r₂ c₂ B *ᵥ (vecBi c₁ c₂).get₂ v := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;>
    simp only [vecBi_get₁', vecBi_get₂', Matrix.mulVec, dotProduct, Fin.sum_univ_add,
      decMat_diagL_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]

theorem decMat_nil' (m n : ℕ) : decMat (decFp p) m n ([] : FMat) = 0 := decMat_nil p m n

end Decode

/-! ### Presented subquotients -/

section Quot

variable (I : ReprRedInst)

/-- The span of the block copies of two lists of vectors is the direct sum of their spans. -/
theorem spanVecs_sum (m n : ℕ) (A₁ A₂ : List FVec) :
    (spanVecs (decFp I.p) (m + n) (A₁.map (inlL m n) ++ A₂.map (inrL m n))).toAddSubgroup =
      (vecBi m n).sub (spanVecs (decFp I.p) m A₁).toAddSubgroup
        (spanVecs (decFp I.p) n A₂).toAddSubgroup := by
  let T : Submodule (ZMod I.p) (Fin (m + n) → ZMod I.p) :=
    (spanVecs (decFp I.p) m A₁).comap ((vecBi m n).get₁.toZModLinearMap I.p) ⊓
      (spanVecs (decFp I.p) n A₂).comap ((vecBi m n).get₂.toZModLinearMap I.p)
  have hEq : spanVecs (decFp I.p) (m + n) (A₁.map (inlL m n) ++ A₂.map (inrL m n)) = T := by
    refine le_antisymm (Submodule.span_le.2 ?_) (fun y hy => ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        rw [decVec_inlL]
        refine Submodule.mem_inf.2 ⟨Submodule.mem_comap.2 ?_, Submodule.mem_comap.2 ?_⟩
        · change (vecBi (R := ZMod I.p) m n).get₁ ((vecBi m n).put₁ _) ∈ _
          rw [(vecBi m n).get₁_put₁]
          exact Submodule.subset_span ⟨v, hv, rfl⟩
        · change (vecBi (R := ZMod I.p) m n).get₂ ((vecBi m n).put₁ _) ∈ _
          rw [(vecBi m n).get₂_put₁]
          exact zero_mem _
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        rw [decVec_inrL]
        refine Submodule.mem_inf.2 ⟨Submodule.mem_comap.2 ?_, Submodule.mem_comap.2 ?_⟩
        · change (vecBi (R := ZMod I.p) m n).get₁ ((vecBi m n).put₂ _) ∈ _
          rw [(vecBi m n).get₁_put₂]
          exact zero_mem _
        · change (vecBi (R := ZMod I.p) m n).get₂ ((vecBi m n).put₂ _) ∈ _
          rw [(vecBi m n).get₂_put₂]
          exact Submodule.subset_span ⟨v, hv, rfl⟩
    · rw [← (vecBi m n).put_get y]
      have h1 : (spanVecs (decFp I.p) m A₁).map ((vecBi m n).put₁.toZModLinearMap I.p) ≤
          spanVecs (decFp I.p) (m + n) (A₁.map (inlL m n) ++ A₂.map (inrL m n)) := by
        rw [spanVecs, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨inlL m n v, List.mem_append_left _ (List.mem_map.2 ⟨v, hv, rfl⟩),
          decVec_inlL m n v⟩
      have h2 : (spanVecs (decFp I.p) n A₂).map ((vecBi m n).put₂.toZModLinearMap I.p) ≤
          spanVecs (decFp I.p) (m + n) (A₁.map (inlL m n) ++ A₂.map (inrL m n)) := by
        rw [spanVecs, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨inrL m n v, List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩),
          decVec_inrL m n v⟩
      exact add_mem (h1 ⟨_, hy.1, rfl⟩) (h2 ⟨_, hy.2, rfl⟩)
  rw [hEq]
  rfl

theorem numOf_sumQ (Q₁ Q₂ : QuotPres) :
    I.numOf (sumQ Q₁ Q₂) = (vecBi Q₁.dim Q₂.dim).sub (I.numOf Q₁) (I.numOf Q₂) :=
  spanVecs_sum I Q₁.dim Q₂.dim Q₁.A Q₂.A

theorem denOf_sumQ (Q₁ Q₂ : QuotPres) :
    I.denOf (sumQ Q₁ Q₂) = (vecBi Q₁.dim Q₂.dim).sub (I.denOf Q₁) (I.denOf Q₂) :=
  spanVecs_sum I Q₁.dim Q₂.dim Q₁.B Q₂.B

/-- The block-diagonal sum of two matrix representations. -/
noncomputable def diagGL {G : Type*} [Group G] {m n : ℕ} (ρ₁ : G →* GL (Fin m) (ZMod I.p))
    (ρ₂ : G →* GL (Fin n) (ZMod I.p)) : G →* GL (Fin (m + n)) (ZMod I.p) where
  toFun g := ⟨blockSum ((ρ₁ g : GL (Fin m) (ZMod I.p)) : Matrix (Fin m) (Fin m) (ZMod I.p))
      ((ρ₂ g : GL (Fin n) (ZMod I.p)) : Matrix (Fin n) (Fin n) (ZMod I.p)),
    blockSum ((ρ₁ g⁻¹ : GL (Fin m) (ZMod I.p)) : Matrix (Fin m) (Fin m) (ZMod I.p))
      ((ρ₂ g⁻¹ : GL (Fin n) (ZMod I.p)) : Matrix (Fin n) (Fin n) (ZMod I.p)),
    by rw [← blockSum_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one, map_one, Units.val_one, Units.val_one, blockSum_one],
    by rw [← blockSum_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel,
      map_one, map_one, Units.val_one, Units.val_one, blockSum_one]⟩
  map_one' := by
    ext : 1
    simp only [map_one, Units.val_one, blockSum_one]
  map_mul' g h := by
    ext : 1
    simp only [map_mul, Units.val_mul, blockSum_mul]

theorem diagGL_val {G : Type*} [Group G] {m n : ℕ} (ρ₁ : G →* GL (Fin m) (ZMod I.p))
    (ρ₂ : G →* GL (Fin n) (ZMod I.p)) (g : G) :
    ((diagGL I ρ₁ ρ₂ g : GL _ _) : Matrix _ _ (ZMod I.p)) =
      blockSum ((ρ₁ g : GL (Fin m) (ZMod I.p)) : Matrix (Fin m) (Fin m) (ZMod I.p))
        ((ρ₂ g : GL (Fin n) (ZMod I.p)) : Matrix (Fin n) (Fin n) (ZMod I.p)) := rfl

/-- The block-diagonal representation acts blockwise. -/
theorem diagGL_isRep {G : Type*} [Group G] {m n : ℕ} (ρ₁ : G →* GL (Fin m) (ZMod I.p))
    (ρ₂ : G →* GL (Fin n) (ZMod I.p)) :
    (vecBi m n).IsRep (matRepZ ρ₁) (matRepZ ρ₂) (matRepZ (diagGL I ρ₁ ρ₂)) :=
  BiData.isRep_of_put (fun _ x => W10Cogen.blockSum_mulVec_inlV _ _ x)
    (fun _ x => W10Cogen.blockSum_mulVec_inrV _ _ x)

/-- The listed generator matrices of `sumQ Q₁ Q₂` are the block-diagonal ones. -/
theorem decMat_sumQ_act (Q₁ Q₂ : QuotPres) (j : ℕ) :
    decMat (decFp I.p) (Q₁.dim + Q₂.dim) (Q₁.dim + Q₂.dim) ((sumQ Q₁ Q₂).act.getD j []) =
      blockSum (decMat (decFp I.p) Q₁.dim Q₁.dim (Q₁.act.getD j []))
        (decMat (decFp I.p) Q₂.dim Q₂.dim (Q₂.act.getD j [])) := by
  rw [← decMat_diagL_sq]
  by_cases hj : j < max Q₁.act.length Q₂.act.length
  · simp only [sumQ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
  · have h0 : (sumQ Q₁ Q₂).act.getD j [] = [] := by
      simp only [sumQ, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    have h1 : Q₁.act.getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    have h2 : Q₂.act.getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [h0, h1, h2, decMat_nil']
    ext i k
    rw [decMat_diagL_apply]
    simp only [decMat_nil', Matrix.zero_apply]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm k with b | b <;> rfl

theorem presRep_sumQ (Q₁ Q₂ : QuotPres) [Fact I.p.Prime] (ρ₁ : I.grp →* GL (Fin Q₁.dim) (ZMod I.p))
    (ρ₂ : I.grp →* GL (Fin Q₂.dim) (ZMod I.p)) (h₁ : I.PresRep Q₁ ρ₁) (h₂ : I.PresRep Q₂ ρ₂) :
    I.PresRep (sumQ Q₁ Q₂) (diagGL I ρ₁ ρ₂) := by
  intro j g hg hj
  change blockSum _ _ = decMat (decFp I.p) (Q₁.dim + Q₂.dim) (Q₁.dim + Q₂.dim) _
  rw [decMat_sumQ_act, h₁ j g hg hj, h₂ j g hg hj]

/-- The block-diagonal map acts blockwise. -/
theorem get_matMap_diagL (r₁ c₁ r₂ c₂ : ℕ) (A B : FMat) (v : Fin (c₁ + c₂) → ZMod I.p) :
    (vecBi r₁ r₂).get₁ (I.matMap (r₁ + r₂) (c₁ + c₂) (diagL r₁ c₁ r₂ c₂ A B) v) =
        I.matMap r₁ c₁ A ((vecBi c₁ c₂).get₁ v) ∧
      (vecBi r₁ r₂).get₂ (I.matMap (r₁ + r₂) (c₁ + c₂) (diagL r₁ c₁ r₂ c₂ A B) v) =
        I.matMap r₂ c₂ B ((vecBi c₁ c₂).get₂ v) :=
  get_mulVec_diagL r₁ c₁ r₂ c₂ A B v

end Quot

end GroupIso.W11Cogen
