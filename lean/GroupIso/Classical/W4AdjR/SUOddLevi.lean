import GroupIso.Classical.W4AdjR.SUOddGroup

/-!
# The odd-dimensional special unitary group in characteristic two: the Levi normalization

Helpers for `GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd` (`family:binary-acyclic`, "Every adjoint
Levi block has zero first cohomology. For the blocks joining `K t` with `E` or `E^{\bar *}`,
normalize on the prime-to-two torus ..."), namespace `GroupIso.W4AdjR`. On the Levi
`levO A = diag(A, A^{-†}, 1)`, `det A ∈ K₀`, the module `End_K(V)` splits into the four blocks of
`End_K(E ⊕ E^{\bar *})` (`levi_su`), the four vector blocks `E`, `E^{\bar *}`, `E^*`, `E^{[f]}`
(twists of length one, `vec_blk_h1`, `row_blk_h1`) and the trivial block `End_K(K t)`
(`triv_blk`), all from the hypothesis `hGL` (`family:finite-gl` (i)) for the intermediate group
`SL_m(K) ≤ detK0 ≤ GL_m(K)`. On `detK0` the paper's determinant twist `χ = det^{q₀ - 1}` is
trivial, so no torus normalization is needed here. All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6Sym GroupIso.Classical.P6bC2BA
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0)

variable {K : Type} [Field K] {m : ℕ}

/-- `adS` of `diag(g, 1)` in blocks. -/
theorem adS_dHom (σ : K ≃+* K) (g : su0 m σ) (M' : Matrix (Ix m) (Ix m) K)
    (v : Matrix (Ix m) (Fin 1) K) (w : Matrix (Fin 1) (Ix m) K) (s : Matrix (Fin 1) (Fin 1) K) :
    adS (suO m σ) (dHom σ g) (fromBlocks M' v w s) =
      fromBlocks (adS (su0 m σ) g M') (((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * v)
        (w * (((g : GL (Ix m) K)⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)) s := by
  rw [adS_apply, dHom_inv_coe, dHom_coe, dHom_coe, adS_apply]
  change dO _ * fromBlocks M' v w s * dO (((g : GL (Ix m) K)⁻¹ : GL (Ix m) K) :
    Matrix (Ix m) (Ix m) K) = _
  simp [dO, fromBlocks_multiply]

theorem levU_inv_coe {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ) :
    ((((levU hσσ A : su0 m σ) : GL (Ix m) K))⁻¹ : GL (Ix m) K) =
      ((levU hσσ A⁻¹ : su0 m σ) : GL (Ix m) K) := by
  rw [map_inv]
  rfl

/-- `adS` of the Levi in blocks. -/
theorem adS_levO (σ : K ≃+* K) (hσσ : ∀ x, σ (σ x) = x) (A : detK0 m σ)
    (M : Matrix (Io m) (Io m) K) :
    adS (suO m σ) (levO hσσ A) M =
      fromBlocks (adS (su0 m σ) (levU hσσ A) M.toBlocks₁₁)
        (levUMat σ (A : GL (Fin m) K) * M.toBlocks₁₂)
        (M.toBlocks₂₁ * levUMat σ ((A : GL (Fin m) K)⁻¹)) M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  change adS (suO m σ) (dHom σ (levU hσσ A)) _ = _
  rw [adS_dHom, levU_inv_coe, levU_coe, levU_coe]
  rfl

theorem levUMat_mul_fromRows (σ : K ≃+* K) (A : GL (Fin m) K) (v₁ v₂ : Matrix (Fin m) (Fin 1) K) :
    levUMat σ A * fromRows v₁ v₂ = fromRows ((A : Matrix (Fin m) (Fin m) K) * v₁)
      (cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * v₂) := by
  simp [levUMat, fromBlocks_mul_fromRows]

theorem fromCols_mul_levUMat (σ : K ≃+* K) (A : GL (Fin m) K) (w₁ w₂ : Matrix (Fin 1) (Fin m) K) :
    fromCols w₁ w₂ * levUMat σ A⁻¹ = fromCols (w₁ * ((A⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K)) (w₂ * cT σ (A : Matrix (Fin m) (Fin m) K)) := by
  simp [levUMat, fromCols_mul_fromBlocks]

theorem fromRows_sub' {α β γ : Type*} (a b : Matrix α γ K) (c d : Matrix β γ K) :
    fromRows a c - fromRows b d = fromRows (a - b) (c - d) := by
  ext (i | i) j <;> rfl

theorem fromCols_sub' {α β γ : Type*} (a b : Matrix γ α K) (c d : Matrix γ β K) :
    fromCols a c - fromCols b d = fromCols (a - b) (c - d) := by
  ext i (j | j) <;> rfl

theorem toRows₁_add' {R α β γ : Type*} [Add R] (M N : Matrix (α ⊕ β) γ R) :
    (M + N).toRows₁ = M.toRows₁ + N.toRows₁ := rfl
theorem toRows₂_add' {R α β γ : Type*} [Add R] (M N : Matrix (α ⊕ β) γ R) :
    (M + N).toRows₂ = M.toRows₂ + N.toRows₂ := rfl
theorem toCols₁_add' {R α β γ : Type*} [Add R] (M N : Matrix γ (α ⊕ β) R) :
    (M + N).toCols₁ = M.toCols₁ + N.toCols₁ := rfl
theorem toCols₂_add' {R α β γ : Type*} [Add R] (M N : Matrix γ (α ⊕ β) R) :
    (M + N).toCols₂ = M.toCols₂ + N.toCols₂ := rfl

theorem toBlocks₁₁_add' {R α β : Type*} [Add R] (M N : Matrix (α ⊕ β) (α ⊕ β) R) :
    (M + N).toBlocks₁₁ = M.toBlocks₁₁ + N.toBlocks₁₁ := rfl
theorem toBlocks₁₂_add' {R α β : Type*} [Add R] (M N : Matrix (α ⊕ β) (α ⊕ β) R) :
    (M + N).toBlocks₁₂ = M.toBlocks₁₂ + N.toBlocks₁₂ := rfl
theorem toBlocks₂₁_add' {R α β : Type*} [Add R] (M N : Matrix (α ⊕ β) (α ⊕ β) R) :
    (M + N).toBlocks₂₁ = M.toBlocks₂₁ + N.toBlocks₂₁ := rfl
theorem toBlocks₂₂_add' {R α β : Type*} [Add R] (M N : Matrix (α ⊕ β) (α ⊕ β) R) :
    (M + N).toBlocks₂₂ = M.toBlocks₂₂ + N.toBlocks₂₂ := rfl

variable [CharP K 2]

/-- `H^1(G, E_d^{[r]}) = 0` for `SL_m(K) ≤ G` from `hGL` (a tensor product of length one), with
column vectors as `m × 1` matrices. -/
theorem vec_blk_h1 (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype))
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (r : ℕ) (d : Bool)
    (c : G → Matrix (Fin m) (Fin 1) K)
    (hc : ∀ A B, c (A * B) = c A + ((twistDualHom 2 m r d (A : GL (Fin m) K) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) * c B) :
    ∃ β : Matrix (Fin m) (Fin 1) K, ∀ A, c A = ((twistDualHom 2 m r d (A : GL (Fin m) K) :
      GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * β - β := by
  have h := hGL m hm G hG [⟨0, d, r⟩] (by simp)
  have h' : H1Zero (matRep ((twistDualHom (K := K) 2 m r d).comp G.subtype)) := by
    refine GroupIso.Classical.h1Zero_of_addEquiv _ _ (tensorVec1 m) (fun g v => ?_) h
    rw [matRep_apply, tensorVec1_mulVec]
    change _ = blockSum (kron (factorMat 2 (fun _ => m) (fun _ => glToF (K := K) (F := K) m
      (g : GL (Fin m) K)) ⟨0, d, r⟩) (1 : Matrix (Fin 1) (Fin 1) K))
      (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ tensorVec1 m v
    rw [factorMat_glToF]
    rfl
  obtain ⟨β, hβ⟩ := (h1Zero_iff _).1 h' (fun A i => c A i 0) fun A B => by
    funext i
    simp only [hc A B, Matrix.add_apply, Pi.add_apply, matRep_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype]
    rfl
  refine ⟨Matrix.of fun i _ => β i, fun A => ?_⟩
  ext i j
  fin_cases j
  have := congrFun (hβ A) i
  simp only [matRep_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, Pi.sub_apply] at this
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [Fin.zero_eta, Fin.isValue] at this ⊢
  rw [this]
  simp [Matrix.mulVec, dotProduct]

/-- The row-vector version of `vec_blk_h1`: `c(A B) = c(A) + c(B) R(A)` with `R(A)ᵀ` a basic
twisted factor. -/
theorem row_blk_h1 (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype))
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (r : ℕ) (d : Bool)
    (R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hR : ∀ A, (R A)ᵀ = ((twistDualHom 2 m r d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
    (c : G → Matrix (Fin 1) (Fin m) K)
    (hc : ∀ A B, c (A * B) = c A + c B * R A) :
    ∃ β : Matrix (Fin 1) (Fin m) K, ∀ A, c A = β * R A - β := by
  obtain ⟨β, hβ⟩ := vec_blk_h1 hm hGL G hG r d (fun A => (c A)ᵀ) fun A B => by
    rw [hc, Matrix.transpose_add, Matrix.transpose_mul, hR]
  refine ⟨βᵀ, fun A => ?_⟩
  have := congrArg Matrix.transpose (hβ A)
  rw [Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_mul] at this
  rw [this, ← hR, Matrix.transpose_transpose]

/-- `H^1(G, K) = 0` (trivial action) for `SL_m(K) ≤ G` from `hGL` (the empty tensor product):
an additive function on `G` vanishes. -/
theorem triv_blk (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype))
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (c : G → K)
    (hc : ∀ A B, c (A * B) = c A + c B) : ∀ A, c A = 0 := by
  have h := hGL m hm G hG [] (by simp)
  have hid : ∀ (g : GL (Fin m) K) (v : Fin (shapeDim (fun _ => m) [[]]) → K),
      glTensorRep (K := K) (F := K) 2 m [[]] g v = v := by
    intro g v
    change Matrix.toLin' (blockSum (1 : Matrix (Fin 1) (Fin 1) K) (1 : Matrix (Fin 0) (Fin 0) K)) v
      = v
    rw [blockSum_one, Matrix.toLin'_one]
    rfl
  obtain ⟨β, hβ⟩ := (h1Zero_iff _).1 h (fun A _ => c A) fun A B => by
    funext i
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hid, Pi.add_apply, hc A B]
  intro A
  have := congrFun (hβ A) ⟨0, by simp [shapeDim, compDim]⟩
  simpa [hid] using this

/-- **The Levi normalization** (`family:binary-acyclic`): a cocycle of `End_K(V)` restricted to the
Levi `levO(A) = diag(A, A^{-†}, 1)`, `det A ∈ K₀`, is a coboundary. -/
theorem levi_suO {σ : K ≃+* K} (hσσ : ∀ x, σ (σ x) = x) {f : ℕ}
    (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype))
    (c : detK0 m σ → Matrix (Io m) (Io m) K)
    (hc : ∀ A B, c (A * B) = c A + adS (suO m σ) (levO hσσ A) (c B)) :
    ∃ β, ∀ A, c A = adS (suO m σ) (levO hσσ A) β - β := by
  have hσf : ∀ M : Matrix (Fin m) (Fin m) K, M.map (iterateFrobenius K 2 f) = M.map σ :=
    fun M => by ext i j; simp [hf]
  have hc' := fun A B => congrArg toBlocks₁₁ (hc A B)
  have hc12 := fun A B => congrArg toBlocks₁₂ (hc A B)
  have hc21 := fun A B => congrArg toBlocks₂₁ (hc A B)
  have hc22 := fun A B => congrArg toBlocks₂₂ (hc A B)
  simp only [adS_levO, toBlocks₁₁_add', toBlocks₁₂_add', toBlocks₂₁_add', toBlocks₂₂_add',
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂] at hc' hc12 hc21 hc22
  -- `End_K(E ⊕ E^{\bar *})`
  obtain ⟨β', hβ'⟩ := levi_su hσσ hf hm hGL (fun A => (c A).toBlocks₁₁) hc'
  -- the vector blocks
  have hv : ∀ A B, (c (A * B)).toBlocks₁₂ = (c A).toBlocks₁₂ +
      levUMat σ (A : GL (Fin m) K) * (c B).toBlocks₁₂ := hc12
  have hw : ∀ A B, (c (A * B)).toBlocks₂₁ = (c A).toBlocks₂₁ +
      (c B).toBlocks₂₁ * levUMat σ ((A : GL (Fin m) K)⁻¹) := hc21
  obtain ⟨β₁, hβ₁⟩ := vec_blk_h1 hm hGL (detK0 m σ) (slG_le_detK0 σ) 0 false
    (fun A => (c A).toBlocks₁₂.toRows₁) fun A B => by
      have := congrArg toRows₁ (hv A B)
      rw [← fromRows_toRows (c B).toBlocks₁₂, levUMat_mul_fromRows] at this
      simp only [toRows₁_add', toRows₁_fromRows] at this
      rw [this, twistDualHom_false_coe, map_frob_zero]
  obtain ⟨β₂, hβ₂⟩ := vec_blk_h1 hm hGL (detK0 m σ) (slG_le_detK0 σ) f true
    (fun A => (c A).toBlocks₁₂.toRows₂) fun A B => by
      have := congrArg toRows₂ (hv A B)
      rw [← fromRows_toRows (c B).toBlocks₁₂, levUMat_mul_fromRows] at this
      simp only [toRows₂_add', toRows₂_fromRows] at this
      rw [this, twistDualHom_true_coe, hσf]
      rfl
  obtain ⟨β₃, hβ₃⟩ := row_blk_h1 hm hGL (detK0 m σ) (slG_le_detK0 σ) 0 true
    (fun A => ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
    (fun A => by rw [twistDualHom_true_coe, map_frob_zero])
    (fun A => (c A).toBlocks₂₁.toCols₁) fun A B => by
      have := congrArg toCols₁ (hw A B)
      rw [← fromCols_toCols (c B).toBlocks₂₁, fromCols_mul_levUMat] at this
      simp only [toCols₁_add', toCols₁_fromCols] at this
      exact this
  obtain ⟨β₄, hβ₄⟩ := row_blk_h1 hm hGL (detK0 m σ) (slG_le_detK0 σ) f false
    (fun A => cT σ (A : Matrix (Fin m) (Fin m) K))
    (fun A => by rw [twistDualHom_false_coe, hσf]; rfl)
    (fun A => (c A).toBlocks₂₁.toCols₂) fun A B => by
      have := congrArg toCols₂ (hw A B)
      rw [← fromCols_toCols (c B).toBlocks₂₁, fromCols_mul_levUMat] at this
      simp only [toCols₂_add', toCols₂_fromCols] at this
      exact this
  -- the trivial block
  have hs := triv_blk hm hGL (detK0 m σ) (slG_le_detK0 σ) (fun A => (c A).toBlocks₂₂ 0 0)
    fun A B => by
      have := congrFun (congrFun (hc22 A B) 0) 0
      simpa using this
  refine ⟨fromBlocks β' (fromRows β₁ β₂) (fromCols β₃ β₄) 0, fun A => ?_⟩
  rw [adS_levO]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, levUMat_mul_fromRows, fromCols_mul_levUMat, fromBlocks_sub']
  conv_lhs => rw [← fromBlocks_toBlocks (c A)]
  congr 1
  · exact hβ' A
  · rw [← fromRows_toRows (c A).toBlocks₁₂, fromRows_sub']
    congr 1
    · rw [hβ₁ A, twistDualHom_false_coe, map_frob_zero]
    · rw [hβ₂ A, twistDualHom_true_coe, hσf]
      rfl
  · rw [← fromCols_toCols (c A).toBlocks₂₁, fromCols_sub']
    congr 1
    · exact hβ₃ A
    · exact hβ₄ A
  · ext i j
    fin_cases i; fin_cases j
    simpa using hs A

end GroupIso.W4AdjR
