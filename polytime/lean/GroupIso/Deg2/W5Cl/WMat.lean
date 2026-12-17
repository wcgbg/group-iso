import GroupIso.Deg2.W5Cl.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices on `W⁺`: the pairing, the block projectors and the blocks

The linear algebra of `family:projected-equation-construction` on `W⁺ = ⊕_i (V_i ⊕ V_i^*) ⊕ F_p` (`WIdx R`):

* `Jm R`: the standard hyperbolic pairing between each `V_i` and `V_i^*`, and `1` on the added
  coordinate; `Cm R b`: the projector onto the block `b` (`V_i`, `V_i^*` or the added coordinate).
  Both `Jm` and `Cm b * Jm` are preserved by every `g ∈ ∏_i GL(V_i)` (`pres_Jm`, `pres_CmJm`).
* `struct_of_pres`: "together, `gJgᵗ = J` and `g(CJ)gᵗ = CJ` enforce `gC = Cg`. These constraints
  preserve each natural block and force the corresponding dual block to carry the inverse-transpose
  action" (`family:projected-equation-construction`): a matrix preserving `Jm` and every `Cm b * Jm` is `ε • gamM h`
  with `ε² = 1`, where `ε` is its entry on the added coordinate and `h_i = ε` times its block on
  `V_i`.
* `ιL R s`, `blkL R g s`: the inclusion of the block with label `s` and the action of `g` on it;
  `gamM_mul_ιL`: `gamM g * ιL s = ιL s * blkL g s`. Matrices supported on one pair of blocks
  ("Encode matrix tensors on the corresponding blocks of `W`", `family:projected-equation-construction`) transform by
  `blkL g s₁ * M * (blkL g s₂)ᵀ` (`gamM_single`).
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical

noncomputable section

variable (R : ReprRedInst)

local notation "F" => ZMod R.p
local notation "σ" => WIdx R

/-- The label of a coordinate: `some (i, false)` on `V_i`, `some (i, true)` on `V_i^*`, `none` on
the added coordinate. -/
def lab : σ → Option (Fin R.t × Bool)
  | Sum.inl ⟨i, Sum.inl _⟩ => some (i, false)
  | Sum.inl ⟨i, Sum.inr _⟩ => some (i, true)
  | Sum.inr _ => none

/-- The hyperbolic pairing on `W⁺`. -/
def Jm : Matrix σ σ F := fromBlocks (blockDiagonal' fun _ => fromBlocks 0 1 1 0) 0 0 1

/-- The projector onto the block with label `b`. -/
def Cm (b : Option (Fin R.t × Bool)) : Matrix σ σ F :=
  diagonal fun x => if lab R x = b then 1 else 0

theorem Jm_mul_Jm : Jm R * Jm R = 1 := by
  rw [Jm, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [← blockDiagonal'_mul]
  have : ∀ i : Fin R.t, (fromBlocks 0 1 1 0 : Matrix (Fin (R.d i) ⊕ Fin (R.d i))
      (Fin (R.d i) ⊕ Fin (R.d i)) F) * fromBlocks 0 1 1 0 = 1 := fun i => by
    simp [fromBlocks_multiply, fromBlocks_one]
  simp only [this]
  exact (congrArg (fromBlocks · 0 0 1) blockDiagonal'_one).trans fromBlocks_one

theorem Jm_transpose : (Jm R)ᵀ = Jm R := by
  simp [Jm, fromBlocks_transpose, blockDiagonal'_transpose]

theorem pres_Jm (g : R.Amb) : Pres R g (Jm R) := by
  unfold Pres
  simp only [gamM, MonoidHom.coe_mk, OneHom.coe_mk, Jm, fromBlocks_transpose,
    blockDiagonal'_transpose, fromBlocks_multiply, ← blockDiagonal'_mul, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, transpose_zero, transpose_one]
  congr 1
  congr 1
  funext i
  have h1 : ((g i : GL (Fin (R.d i)) F) : Matrix (Fin (R.d i)) (Fin (R.d i)) F) *
      ((dualHomR (R.d i) (g i) : GL (Fin (R.d i)) F) : Matrix (Fin (R.d i)) (Fin (R.d i)) F)ᵀ =
        1 := by
    simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, transpose_transpose]
    exact Units.mul_inv _
  have h2 : ((dualHomR (R.d i) (g i) : GL (Fin (R.d i)) F) : Matrix (Fin (R.d i)) (Fin (R.d i)) F) *
      ((g i : GL (Fin (R.d i)) F) : Matrix (Fin (R.d i)) (Fin (R.d i)) F)ᵀ = 1 := by
    simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  simp only [pairBlk, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_one, transpose_zero, h1, h2]

theorem gamM_apply_ne {g : R.Amb} {x y : σ} (h : lab R x ≠ lab R y) : gamM R g x y = 0 := by
  rcases x with ⟨i, a | a⟩ | a <;> rcases y with ⟨i', b | b⟩ | b <;>
    simp only [lab, ne_eq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, not_false_eq_true,
      and_true, and_false, not_true_eq_false, Option.some_ne_none] at h <;>
    simp only [gamM, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁]
  all_goals first
    | (rw [blockDiagonal'_apply_ne _ _ _ h]) | rfl
    | (by_cases hi : i = i'
       · subst hi; rw [blockDiagonal'_apply_eq]; simp [pairBlk]
       · rw [blockDiagonal'_apply_ne _ _ _ hi])

theorem Cm_comm_gamM (b : Option (Fin R.t × Bool)) (g : R.Amb) :
    Cm R b * gamM R g = gamM R g * Cm R b := by
  ext x y
  simp only [Cm, diagonal_mul, mul_diagonal]
  by_cases h : lab R x = lab R y
  · rw [h, mul_comm]
  · rw [gamM_apply_ne R h]; simp

theorem pres_CmJm (b : Option (Fin R.t × Bool)) (g : R.Amb) : Pres R g (Cm R b * Jm R) := by
  unfold Pres
  have h := pres_Jm R g
  unfold Pres at h
  calc gamM R g * (Cm R b * Jm R) * (gamM R g)ᵀ
      = (gamM R g * Cm R b) * Jm R * (gamM R g)ᵀ := by simp only [Matrix.mul_assoc]
    _ = Cm R b * (gamM R g * Jm R * (gamM R g)ᵀ) := by
        rw [← Cm_comm_gamM]; simp only [Matrix.mul_assoc]
    _ = Cm R b * Jm R := by rw [h]

/-- A matrix preserving `Jm` and every `Cm b * Jm` commutes with every `Cm b`. -/
theorem comm_of_pres {G : Matrix σ σ F} (hJ : G * Jm R * Gᵀ = Jm R)
    (hC : ∀ b, G * (Cm R b * Jm R) * Gᵀ = Cm R b * Jm R) (b) : G * Cm R b = Cm R b * G := by
  have hinv : G * (Jm R * Gᵀ * Jm R) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Jm_mul_Jm]
  have hinv' : Jm R * Gᵀ * Jm R * G = 1 := mul_eq_one_comm.1 hinv
  have h1 := congrArg (· * (Jm R * G)) (hC b)
  calc G * Cm R b = G * Cm R b * (Jm R * Gᵀ * Jm R * G) := by rw [hinv', Matrix.mul_one]
    _ = G * (Cm R b * Jm R) * Gᵀ * (Jm R * G) := by simp only [Matrix.mul_assoc]
    _ = Cm R b * Jm R * (Jm R * G) := h1
    _ = Cm R b * G := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm R) (Jm R), Jm_mul_Jm, Matrix.one_mul]

/-- A matrix commuting with the block projectors vanishes between different blocks. -/
theorem apply_eq_zero_of_comm {G : Matrix σ σ F} (hG : ∀ b, G * Cm R b = Cm R b * G) {x y : σ}
    (h : lab R x ≠ lab R y) : G x y = 0 := by
  have := congrFun (congrFun (hG (lab R y)) x) y
  simp only [Cm, mul_diagonal, diagonal_mul, ite_true, mul_one, ite_eq_right h, zero_mul] at this
  exact this

/-- The block of `G` on `V_i`. -/
def blkV (G : Matrix σ σ F) (i : Fin R.t) : Matrix (Fin (R.d i)) (Fin (R.d i)) F :=
  Matrix.of fun a b => G (Sum.inl ⟨i, Sum.inl a⟩) (Sum.inl ⟨i, Sum.inl b⟩)

/-- The block of `G` on `V_i^*`. -/
def blkD (G : Matrix σ σ F) (i : Fin R.t) : Matrix (Fin (R.d i)) (Fin (R.d i)) F :=
  Matrix.of fun a b => G (Sum.inl ⟨i, Sum.inr a⟩) (Sum.inl ⟨i, Sum.inr b⟩)

theorem eq_fromBlocks_of_comm {G : Matrix σ σ F} (hG : ∀ b, G * Cm R b = Cm R b * G) :
    G = fromBlocks (blockDiagonal' fun i => fromBlocks (blkV R G i) 0 0 (blkD R G i)) 0 0
      (Matrix.of fun _ _ => G (Sum.inr 0) (Sum.inr 0)) := by
  ext x y
  have hz : ∀ {x y}, lab R x ≠ lab R y → G x y = 0 := apply_eq_zero_of_comm R hG
  rcases x with ⟨i, a | a⟩ | a <;> rcases y with ⟨i', b | b⟩ | b
  · simp only [fromBlocks_apply₁₁]
    by_cases hi : i = i'
    · subst hi; rw [blockDiagonal'_apply_eq]; simp [blkV]
    · rw [blockDiagonal'_apply_ne _ _ _ hi]; exact hz (by simp [lab, hi])
  · simp only [fromBlocks_apply₁₁]
    by_cases hi : i = i'
    · subst hi; rw [blockDiagonal'_apply_eq]; simp only [fromBlocks_apply₁₂]
      exact hz (by simp [lab])
    · rw [blockDiagonal'_apply_ne _ _ _ hi]; exact hz (by simp [lab, hi])
  · simp only [fromBlocks_apply₁₂]; exact hz (by simp [lab])
  · simp only [fromBlocks_apply₁₁]
    by_cases hi : i = i'
    · subst hi; rw [blockDiagonal'_apply_eq]; simp only [fromBlocks_apply₂₁]
      exact hz (by simp [lab])
    · rw [blockDiagonal'_apply_ne _ _ _ hi]; exact hz (by simp [lab, hi])
  · simp only [fromBlocks_apply₁₁]
    by_cases hi : i = i'
    · subst hi; rw [blockDiagonal'_apply_eq]; simp [blkD]
    · rw [blockDiagonal'_apply_ne _ _ _ hi]; exact hz (by simp [lab, hi])
  · simp only [fromBlocks_apply₁₂]; exact hz (by simp [lab])
  · simp only [fromBlocks_apply₂₁]; exact hz (by simp [lab])
  · simp only [fromBlocks_apply₂₁]; exact hz (by simp [lab])
  · simp only [fromBlocks_apply₂₂, of_apply]
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]

theorem blk_Jm (A B : ∀ i : Fin R.t, Matrix (Fin (R.d i)) (Fin (R.d i)) F)
    (E : Matrix (Fin 1) (Fin 1) F) :
    fromBlocks (blockDiagonal' fun i => fromBlocks (A i) 0 0 (B i)) 0 0 E * Jm R *
        (fromBlocks (blockDiagonal' fun i => fromBlocks (A i) 0 0 (B i)) 0 0 E)ᵀ =
      fromBlocks (blockDiagonal' fun i => fromBlocks 0 (A i * (B i)ᵀ) (B i * (A i)ᵀ) 0) 0 0
        (E * Eᵀ) := by
  simp only [Jm, fromBlocks_transpose, blockDiagonal'_transpose, fromBlocks_multiply,
    ← blockDiagonal'_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero,
    Matrix.mul_one]

/-- **The structure of the matrices preserving the pairing and the projected pairings**
(`family:projected-equation-construction`): `G = ε • gamM h` with `ε = G` on the added coordinate, `ε² = 1`, and
`h_i = ε • (G on V_i)`. -/
theorem struct_of_pres {G : Matrix σ σ F} (hJ : G * Jm R * Gᵀ = Jm R)
    (hC : ∀ b, G * (Cm R b * Jm R) * Gᵀ = Cm R b * Jm R) :
    G (Sum.inr 0) (Sum.inr 0) * G (Sum.inr 0) (Sum.inr 0) = 1 ∧
      ∃ h : R.Amb, G = G (Sum.inr 0) (Sum.inr 0) • gamM R h ∧
        ∀ i : Fin R.t, ((h i : GL _ F) : Matrix _ _ F) = G (Sum.inr 0) (Sum.inr 0) • blkV R G i := by
  have hcomm := comm_of_pres R hJ hC
  have hG := eq_fromBlocks_of_comm R hcomm
  have hb := blk_Jm R (blkV R G) (blkD R G) (Matrix.of fun _ _ => G (Sum.inr 0) (Sum.inr 0))
  rw [← hG, hJ, Jm] at hb
  simp only [fromBlocks_inj, blockDiagonal'_inj] at hb
  obtain ⟨hJ1, -, -, hJ2⟩ := hb
  have hAB : ∀ i, blkV R G i * (blkD R G i)ᵀ = 1 := by
    intro i
    have := congrFun hJ1 i
    simp only [fromBlocks_inj] at this
    exact this.2.1.symm
  have hε : G (Sum.inr 0) (Sum.inr 0) * G (Sum.inr 0) (Sum.inr 0) = 1 := by
    have := congrFun (congrFun hJ2 0) 0
    simpa [Matrix.mul_apply] using this.symm
  refine ⟨hε, ?_⟩
  set ε := G (Sum.inr 0) (Sum.inr 0) with hεdef
  let h : R.Amb := fun i => ⟨ε • blkV R G i, ε • (blkD R G i)ᵀ,
    by rw [smul_mul_smul_comm, hε, one_smul, hAB],
    by rw [smul_mul_smul_comm, hε, one_smul]; exact mul_eq_one_comm.1 (hAB i)⟩
  refine ⟨h, ?_, fun i => rfl⟩
  have hdual : ∀ i : Fin R.t, ((dualHomR (R.d i) (h i) : GL _ F) : Matrix _ _ F) =
      ε • blkD R G i := by
    intro i
    simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
    show ((ε • (blkD R G i)ᵀ))ᵀ = ε • blkD R G i
    rw [transpose_smul, transpose_transpose]
  conv_lhs => rw [hG]
  simp only [gamM, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_smul, smul_zero,
    ← blockDiagonal'_smul]
  congr 1
  · congr 1
    funext i
    simp only [pairBlk, hdual, Pi.smul_apply, fromBlocks_smul, smul_zero]
    change _ = fromBlocks (ε • (ε • blkV R G i)) 0 0 (ε • (ε • blkD R G i))
    rw [smul_smul, hε, one_smul, smul_smul, hε, one_smul]
  · ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp

/-! ### Blocks -/

/-- The dimension of the block with label `s`. -/
abbrev dimL : Option (Fin R.t × Bool) → ℕ
  | none => 1
  | some (i, _) => R.d i

/-- The coordinate of `W⁺` of index `a` in the block with label `s`. -/
def posL : (s : Option (Fin R.t × Bool)) → Fin (dimL R s) → σ
  | none, _ => Sum.inr 0
  | some (i, false), a => Sum.inl ⟨i, Sum.inl a⟩
  | some (i, true), a => Sum.inl ⟨i, Sum.inr a⟩

/-- The inclusion of the block with label `s`. -/
def ιL (s : Option (Fin R.t × Bool)) : Matrix σ (Fin (dimL R s)) F :=
  fun x a => if x = posL R s a then 1 else 0

/-- The action of `g` on the block with label `s`. -/
def blkL (g : R.Amb) : (s : Option (Fin R.t × Bool)) → Matrix (Fin (dimL R s)) (Fin (dimL R s)) F
  | none => 1
  | some (i, false) => ((g i : GL _ F) : Matrix _ _ F)
  | some (i, true) => ((dualHomR (R.d i) (g i) : GL _ F) : Matrix _ _ F)

theorem posL_injective (s) : Function.Injective (posL R s) := by
  rcases s with _ | ⟨i, _ | _⟩ <;> intro a b h
  · exact Subsingleton.elim a b
  · simpa [posL] using h
  · simpa [posL] using h

theorem lab_posL (s) (a) : lab R (posL R s a) = s := by
  rcases s with _ | ⟨i, _ | _⟩ <;> rfl

theorem gamM_posL (g : R.Amb) (s) (a b) :
    gamM R g (posL R s a) (posL R s b) = blkL R g s a b := by
  rcases s with _ | ⟨i, _ | _⟩
  · obtain rfl : a = b := Fin.ext (by have := a.2; have := b.2; simp only [dimL] at *; omega)
    simp [posL, blkL, gamM]
  · simp [posL, blkL, gamM, blockDiagonal'_apply_eq, pairBlk]
  · simp [posL, blkL, gamM, blockDiagonal'_apply_eq, pairBlk]

theorem gamM_mul_ιL (g : R.Amb) (s) : gamM R g * ιL R s = ιL R s * blkL R g s := by
  ext x a
  simp only [ιL, Matrix.mul_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (posL R s a), ite_eq_left (Finset.mem_univ _)]
  by_cases hx : lab R x = s
  · -- `x` lies in the block `s`
    have : ∃ b, x = posL R s b := by
      subst hx
      rcases x with ⟨i, b | b⟩ | b
      · exact ⟨b, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨⟨0, by simp [lab, dimL]⟩, by rw [Fin.fin_one_eq_zero b]; rfl⟩
    obtain ⟨b, rfl⟩ := this
    rw [gamM_posL]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      rw [ite_eq_right (fun h => hc (posL_injective R s h).symm)]
    · simp
  · rw [gamM_apply_ne R (by rwa [lab_posL])]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right]
    rintro rfl
    exact hx (lab_posL R s c)

/-- The matrix supported on the blocks `s₁ × s₂` with entries `M`. -/
def single (s₁ s₂ : Option (Fin R.t × Bool)) (M : Matrix (Fin (dimL R s₁)) (Fin (dimL R s₂)) F) :
    Matrix σ σ F :=
  ιL R s₁ * M * (ιL R s₂)ᵀ

theorem gamM_single (g : R.Amb) (s₁ s₂) (M) :
    gamM R g * single R s₁ s₂ M * (gamM R g)ᵀ =
      single R s₁ s₂ (blkL R g s₁ * M * (blkL R g s₂)ᵀ) := by
  calc gamM R g * single R s₁ s₂ M * (gamM R g)ᵀ
      = (gamM R g * ιL R s₁) * M * (gamM R g * ιL R s₂)ᵀ := by
        rw [transpose_mul]; simp only [single, Matrix.mul_assoc]
    _ = (ιL R s₁ * blkL R g s₁) * M * (ιL R s₂ * blkL R g s₂)ᵀ := by
        rw [gamM_mul_ιL, gamM_mul_ιL]
    _ = _ := by rw [transpose_mul]; simp only [single, Matrix.mul_assoc]

theorem single_apply (s₁ s₂) (M : Matrix (Fin (dimL R s₁)) (Fin (dimL R s₂)) F) (a b) :
    single R s₁ s₂ M (posL R s₁ a) (posL R s₂ b) = M a b := by
  simp only [single, ιL, Matrix.mul_apply, transpose_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    rw [ite_eq_right (fun h => hc (posL_injective R _ h).symm)]
  · simp
  · intro c _ hc
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (posL_injective R _ h).symm hc
  · simp

theorem single_ne_zero {s₁ s₂} {M : Matrix (Fin (dimL R s₁)) (Fin (dimL R s₂)) F} (hM : M ≠ 0) :
    single R s₁ s₂ M ≠ 0 := by
  intro h
  apply hM
  ext a b
  rw [← single_apply R s₁ s₂ M a b, h, Matrix.zero_apply, Matrix.zero_apply]

end

end GroupIso.W5Cl
