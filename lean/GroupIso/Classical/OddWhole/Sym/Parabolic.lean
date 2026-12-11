import GroupIso.Classical.OddWhole.Sym.Basic
import GroupIso.Classical.OddWhole.Sym.Semilinear
import GroupIso.Prelim.RestrictionAverage
import Mathlib.GroupTheory.PGroup

/-!
# The Siegel parabolic of the standard symplectic group

Helpers for `odd_whole_hom_symplectic` (`family:odd-whole-hom`): "For the symplectic group, use the
parabolic with Levi `GL(m, K)` and additive radical consisting of symmetric matrices in
`Mat(m, K)`. [...] In either case the parabolic index is prime to `p`."

On `K^{m ⊕ m}` with the standard form `J0 m = [[0, 1], [-1, 0]]`:

* `sp0 m = Sp(J0)`; the Lagrangian `L0 = K^m ⊕ 0`; the Siegel parabolic `parP m`, the stabilizer of
  `L0` in `sp0 m`.
* `lev A = diag(A, A^{-t})` (the Levi `GL(m, K)`) and `uHom S = [[1, S], [0, 1]]` for symmetric `S`
  (the radical `Sym(m)`); `lev_mul_uHom`: `lev A · u(S) = u(A S Aᵀ) · lev A`; `parP_decomp`: every
  element of `parP m` is `lev A · u(S)`.
* `parP_index_modEq`: `[Sp(J0) : P] ≡ 1 (mod p)`, by counting the fixed points of the `p`-group
  `U = {u(S)}` on `Sp(J0)/P` (only the trivial coset is fixed: a `U`-stable `m`-dimensional
  subspace is `L0`). So the index is prime to `p`, as the paper states; we do not count Lagrangians.
* `affCoboundary_of_restrict`: `group:restriction-average` (`restriction_average_one_of_isUnit`)
  for cocycles of a representation.
-/

namespace GroupIso.Classical.P6Sym

open GroupIso.Classical Matrix

/-- The index type `m ⊕ m` of the standard symplectic space. -/
abbrev Ix (m : ℕ) := Fin m ⊕ Fin m

section Groups

variable {K : Type} [Field K] (m : ℕ)

/-- The standard symplectic group `Sp(J0) ≤ GL(K^{m ⊕ m})`. -/
def sp0 : Subgroup (GL (Ix m) K) where
  carrier := {g | (g : Matrix (Ix m) (Ix m) K)ᵀ * J0 m * (g : Matrix (Ix m) (Ix m) K) = J0 m}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.transpose_mul] at *
    calc (h : Matrix (Ix m) (Ix m) K)ᵀ * (g : Matrix (Ix m) (Ix m) K)ᵀ * J0 m *
          ((g : Matrix (Ix m) (Ix m) K) * (h : Matrix (Ix m) (Ix m) K))
        = (h : Matrix (Ix m) (Ix m) K)ᵀ * ((g : Matrix (Ix m) (Ix m) K)ᵀ * J0 m *
            (g : Matrix (Ix m) (Ix m) K)) * (h : Matrix (Ix m) (Ix m) K) := by
          simp only [Matrix.mul_assoc]
      _ = J0 m := by rw [hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    have e1 : ((g⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)ᵀ * (g : Matrix (Ix m) (Ix m) K)ᵀ =
        1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel]
      simp
    have e2 : (g : Matrix (Ix m) (Ix m) K) * ((g⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
        1 := by
      rw [← Units.val_mul, mul_inv_cancel]
      rfl
    calc ((g⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)ᵀ * J0 m *
          ((g⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)
        = ((g⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)ᵀ *
            ((g : Matrix (Ix m) (Ix m) K)ᵀ * J0 m * (g : Matrix (Ix m) (Ix m) K)) *
            ((g⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) := by rw [hg]
      _ = J0 m := by
        simp only [← Matrix.mul_assoc]
        rw [e1, Matrix.one_mul, Matrix.mul_assoc, e2, Matrix.mul_one]

/-- The Lagrangian `L0 = K^m ⊕ 0`. -/
def L0 : Submodule K (Ix m → K) where
  carrier := {v | ∀ i, v (Sum.inr i) = 0}
  add_mem' {u v} hu hv i := by simp [hu i, hv i]
  zero_mem' _ := rfl
  smul_mem' c v hv i := by simp [hv i]

/-- `L0 ≅ K^m`. -/
def L0equiv : L0 (K := K) m ≃ₗ[K] (Fin m → K) where
  toFun v i := (v : Ix m → K) (Sum.inl i)
  invFun x := ⟨Sum.elim x 0, fun _ => rfl⟩
  left_inv v := by
    ext (i | i)
    · rfl
    · exact (v.2 i).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_L0 : Module.finrank K (L0 (K := K) m) = m := by
  rw [(L0equiv m).finrank_eq, Module.finrank_fin_fun]

/-- The image `g W` of a subspace. -/
noncomputable def gmap (g : GL (Ix m) K) (W : Submodule K (Ix m → K)) : Submodule K (Ix m → K) :=
  W.map (Matrix.toLin' (g : Matrix (Ix m) (Ix m) K))

theorem gmap_mul (g h : GL (Ix m) K) (W : Submodule K (Ix m → K)) :
    gmap m (g * h) W = gmap m g (gmap m h W) := by
  simp [gmap, Matrix.toLin'_mul, Submodule.map_comp]

theorem gmap_one (W : Submodule K (Ix m → K)) : gmap m 1 W = W := by
  simp [gmap]

theorem finrank_gmap (g : GL (Ix m) K) (W : Submodule K (Ix m → K)) :
    Module.finrank K (gmap m g W) = Module.finrank K W := by
  have hinj : Function.Injective (Matrix.toLin' (g : Matrix (Ix m) (Ix m) K)) := by
    intro x y hxy
    have := congrArg (Matrix.toLin' ((g⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)) hxy
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm

/-- The Siegel parabolic `P = Stab_{Sp(J0)}(L0)`. -/
noncomputable def parP : Subgroup (sp0 (K := K) m) where
  carrier := {g | gmap m (g : GL (Ix m) K) (L0 m) = L0 m}
  one_mem' := gmap_one m _
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, gmap_mul] at *
    rw [hh, hg]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_inv] at *
    calc gmap m (g : GL (Ix m) K)⁻¹ (L0 m) = gmap m (g : GL (Ix m) K)⁻¹ (gmap m g (L0 m)) := by
          rw [hg]
      _ = L0 m := by rw [← gmap_mul, inv_mul_cancel, gmap_one]

/-- A matrix with zero lower-left block maps `L0` into `L0`. -/
theorem gmap_le_L0 (g : GL (Ix m) K)
    (h : ∀ i j, (g : Matrix (Ix m) (Ix m) K) (Sum.inr i) (Sum.inl j) = 0) :
    gmap m g (L0 m) ≤ L0 m := by
  rintro _ ⟨v, hv, rfl⟩ i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h,
    zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_eq_zero fun j _ => by rw [show v (Sum.inr j) = 0 from hv j, mul_zero]

/-- An element of `Sp(J0)` whose matrix and inverse matrix have zero lower-left blocks lies in
the Siegel parabolic. -/
theorem mem_parP_of_block (g : sp0 (K := K) m)
    (h1 : ∀ i j, ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) (Sum.inr i) (Sum.inl j) = 0)
    (h2 : ∀ i j, (((g : GL (Ix m) K)⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) (Sum.inr i)
      (Sum.inl j) = 0) : g ∈ parP m := by
  refine le_antisymm (gmap_le_L0 m _ h1) ?_
  calc L0 m = gmap m (g : GL (Ix m) K) (gmap m (g : GL (Ix m) K)⁻¹ (L0 m)) := by
        rw [← gmap_mul, mul_inv_cancel, gmap_one]
    _ ≤ gmap m (g : GL (Ix m) K) (L0 m) := Submodule.map_mono (gmap_le_L0 m _ h2)

/-- Elements of the Siegel parabolic have zero lower-left block. -/
theorem parP_block {g : sp0 (K := K) m} (hg : g ∈ parP m) (i j : Fin m) :
    ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) (Sum.inr i) (Sum.inl j) = 0 := by
  have hmem : Matrix.toLin' ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) (Pi.single (Sum.inl j) 1)
      ∈ L0 (K := K) m := by
    rw [← show gmap m (g : GL (Ix m) K) (L0 m) = L0 m from hg]
    exact Submodule.mem_map_of_mem (fun i => by simp)
  have := hmem i
  simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using this

/-! ### The Levi `GL(m, K)` -/

/-- `diag(A, A^{-t})`. -/
noncomputable def levMat (A : GL (Fin m) K) : Matrix (Ix m) (Ix m) K :=
  fromBlocks (A : Matrix (Fin m) (Fin m) K) 0 0 ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ

theorem levMat_mul (A B : GL (Fin m) K) : levMat m (A * B) = levMat m A * levMat m B := by
  simp [levMat, fromBlocks_multiply, _root_.mul_inv_rev, Matrix.transpose_mul]

theorem levMat_one : levMat (K := K) m 1 = 1 := by
  simp [levMat, fromBlocks_one]

/-- `diag(A, A^{-t})` as an element of `GL`. -/
noncomputable def levGL : GL (Fin m) K →* GL (Ix m) K where
  toFun A := ⟨levMat m A, levMat m A⁻¹, by rw [← levMat_mul, _root_.mul_inv_cancel, levMat_one],
    by rw [← levMat_mul, _root_.inv_mul_cancel, levMat_one]⟩
  map_one' := Units.ext (levMat_one m)
  map_mul' A B := Units.ext (levMat_mul m A B)

@[simp] theorem levGL_coe (A : GL (Fin m) K) :
    ((levGL m A : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) = levMat m A := rfl

theorem levGL_mem (A : GL (Fin m) K) : levGL m A ∈ sp0 (K := K) m := by
  have h1 : (A : Matrix (Fin m) (Fin m) K)ᵀ * ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ =
      1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have h2 : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (A : Matrix (Fin m) (Fin m) K) =
      1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  change (levMat m A)ᵀ * J0 m * levMat m A = J0 m
  simp only [levMat, J0, fromBlocks_transpose, fromBlocks_multiply, Matrix.transpose_zero,
    Matrix.transpose_transpose, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, h1, h2, neg_zero]

/-- The Levi embedding `GL(m, K) → Sp(J0)`, `A ↦ diag(A, A^{-t})`. -/
noncomputable def lev : GL (Fin m) K →* sp0 (K := K) m :=
  (levGL m).codRestrict (sp0 m) (levGL_mem m)

@[simp] theorem lev_coe (A : GL (Fin m) K) :
    (((lev m A : sp0 (K := K) m) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) = levMat m A := rfl

theorem lev_mem_parP (A : GL (Fin m) K) : lev m A ∈ parP (K := K) m := by
  refine mem_parP_of_block m _ (fun i j => ?_) (fun i j => ?_)
  · simp [levMat]
  · rw [show ((lev m A : sp0 (K := K) m) : GL (Ix m) K)⁻¹ = ((lev m A⁻¹ : sp0 (K := K) m) :
      GL (Ix m) K) by rw [map_inv, Subgroup.coe_inv], lev_coe]
    simp only [levMat, fromBlocks_apply₂₁, Matrix.zero_apply]

/-! ### The radical `Sym(m)` -/

/-- `[[1, S], [0, 1]]`. -/
def uMat (S : Matrix (Fin m) (Fin m) K) : Matrix (Ix m) (Ix m) K := fromBlocks 1 S 0 1

theorem uMat_add (S T : Matrix (Fin m) (Fin m) K) : uMat m (S + T) = uMat m S * uMat m T := by
  simp [uMat, fromBlocks_multiply, add_comm]

theorem uMat_zero : uMat (K := K) m 0 = 1 := by
  simp [uMat, fromBlocks_one]

theorem uMat_mem (S : gammaSq (F := K) m) :
    (uMat m (S : Matrix (Fin m) (Fin m) K))ᵀ * J0 m * uMat m S = J0 m := by
  have hS : (S : Matrix (Fin m) (Fin m) K)ᵀ = S := S.2
  simp [uMat, J0, fromBlocks_transpose, fromBlocks_multiply, hS]

/-- The radical `S ↦ [[1, S], [0, 1]]`, `Sym(m) → Sp(J0)`. -/
noncomputable def uHom : Multiplicative (gammaSq (F := K) m) →* sp0 (K := K) m where
  toFun x := ⟨⟨uMat m (x.toAdd : Matrix (Fin m) (Fin m) K),
      uMat m (-(x.toAdd : Matrix (Fin m) (Fin m) K)),
      by rw [← uMat_add, add_neg_cancel, uMat_zero], by rw [← uMat_add, neg_add_cancel, uMat_zero]⟩,
    uMat_mem m x.toAdd⟩
  map_one' := Subtype.ext (Units.ext (uMat_zero m))
  map_mul' x y := Subtype.ext (Units.ext (uMat_add m _ _))

@[simp] theorem uHom_coe (S : gammaSq (F := K) m) :
    (((uHom m (Multiplicative.ofAdd S) : sp0 (K := K) m) : GL (Ix m) K) :
      Matrix (Ix m) (Ix m) K) = uMat m (S : Matrix (Fin m) (Fin m) K) := rfl

theorem uHom_mem_parP (S : gammaSq (F := K) m) : uHom m (Multiplicative.ofAdd S) ∈ parP (K := K) m := by
  refine mem_parP_of_block m _ (fun i j => ?_) (fun i j => ?_)
  · simp [uMat]
  · rw [show ((uHom m (Multiplicative.ofAdd S) : sp0 (K := K) m) : GL (Ix m) K)⁻¹ =
      ((uHom m (Multiplicative.ofAdd (-S)) : sp0 (K := K) m) : GL (Ix m) K) by
        rw [← Subgroup.coe_inv, ← map_inv]; rfl, uHom_coe]
    simp only [uMat, fromBlocks_apply₂₁, Matrix.zero_apply]

/-- `lev A · u(S) = u(A S Aᵀ) · lev A`. -/
theorem lev_mul_uHom (A : GL (Fin m) K) (S : gammaSq (F := K) m) :
    lev m A * uHom m (Multiplicative.ofAdd S) =
      uHom m (Multiplicative.ofAdd (symConj m (A : Matrix (Fin m) (Fin m) K) S)) * lev m A := by
  have h1 : (A : Matrix (Fin m) (Fin m) K)ᵀ * ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ =
      1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  apply Subtype.ext
  apply Units.ext
  change levMat m A * uMat m S = uMat m _ * levMat m A
  simp only [levMat, uMat, fromBlocks_multiply, toAdd_ofAdd, symConj_coe, Matrix.mul_one,
    Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.mul_assoc ((A : Matrix (Fin m) (Fin m) K) * (S : Matrix (Fin m) (Fin m) K)), h1,
    Matrix.mul_one]

/-- Every element of the Siegel parabolic is `lev A · u(S)`. -/
theorem parP_decomp {g : sp0 (K := K) m} (hg : g ∈ parP m) :
    ∃ (A : GL (Fin m) K) (S : gammaSq (F := K) m), g = lev m A * uHom m (Multiplicative.ofAdd S) := by
  set G : Matrix (Ix m) (Ix m) K := ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) with hG
  have h21 : G.toBlocks₂₁ = 0 := by
    ext i j
    exact parP_block m hg i j
  have hGb : G = fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ 0 G.toBlocks₂₂ := by
    rw [← h21, fromBlocks_toBlocks]
  have hsp : Gᵀ * J0 m * G = J0 m := g.2
  rw [hGb] at hsp
  simp only [J0, fromBlocks_transpose, fromBlocks_multiply, Matrix.transpose_zero,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul] at hsp
  obtain ⟨-, h12, -, h22⟩ := Matrix.fromBlocks_inj.1 hsp
  -- `G₁₁ᵀ G₂₂ = 1` and `G₁₂ᵀ G₂₂ = G₂₂ᵀ G₁₂`
  have hA1 : G.toBlocks₂₂ᵀ * G.toBlocks₁₁ = 1 := by
    have := congrArg Matrix.transpose h12
    simpa [Matrix.transpose_mul] using this
  have hA2 : G.toBlocks₁₁ * G.toBlocks₂₂ᵀ = 1 := mul_eq_one_comm.1 hA1
  let A : GL (Fin m) K := ⟨G.toBlocks₁₁, G.toBlocks₂₂ᵀ, hA2, hA1⟩
  have hSsym : (G.toBlocks₂₂ᵀ * G.toBlocks₁₂)ᵀ = G.toBlocks₂₂ᵀ * G.toBlocks₁₂ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have : -(G.toBlocks₂₂ᵀ * G.toBlocks₁₂) + G.toBlocks₁₂ᵀ * G.toBlocks₂₂ = 0 := h22
    rw [← sub_eq_zero, ← this]
    abel
  refine ⟨A, ⟨G.toBlocks₂₂ᵀ * G.toBlocks₁₂, hSsym⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change G = levMat m A * uMat m (G.toBlocks₂₂ᵀ * G.toBlocks₁₂)
  have hinv : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = G.toBlocks₂₂ᵀ := rfl
  rw [levMat, uMat, hinv, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    Matrix.transpose_transpose, ← Matrix.mul_assoc]
  change G = fromBlocks G.toBlocks₁₁ (G.toBlocks₁₁ * G.toBlocks₂₂ᵀ * G.toBlocks₁₂) 0 G.toBlocks₂₂
  rw [hA2, Matrix.one_mul]
  exact hGb

end Groups

end GroupIso.Classical.P6Sym
