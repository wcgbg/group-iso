import GroupIso.Classical.GLTensor
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Data.List.NodupEquivFin

/-!
# Invariants of a mixed tensor module and maps between its dual and covariant parts

Helper for `GroupIso.Classical.glTensor_H0Zero_of_hom_zero` (`family:finite-gl`, `tensor:gl-cohomology`),
step P6 (key `DerTr`).

* `wordEquiv`, `compMat_word`: the Kronecker coordinates of a component of length `L` are the
  words `w : Fin L → Fin n`, and the matrix of the component has entries
  `∏_k F_k[w_k, w'_k]`, a product of factor matrices.
* `exists_split`: the positions of a component are the disjoint union of its dual and its
  covariant positions, in the orders of the two filtered lists.
* `h0Zero_of_hom_zero`: tensor duality for invariants. An invariant vector `x`, written
  `Y(u, v)` with `u` a word on the dual positions and `v` a word on the covariant positions,
  defines the map `φ(⨂_i m_i) = Σ_{u, v} Y(u, v) (∏_i m_i(u_i)) e_v` from the tensor product of the
  dual factors (as natural modules) to that of the covariant factors; the invariance of `x` is the
  equation `B(g) φ A(g)⁻¹ = φ`. If every such equivariant map vanishes, `Y = 0`.
-/

namespace GroupIso.Classical.P6bDerTr

open Matrix

/-! ## Kronecker coordinates as words -/

section Words

variable (n : ℕ)

/-- The Kronecker coordinates of a component of length `L` are the words `Fin L → Fin n`
(the first factor is the most significant digit). -/
def wordEquiv : (c : Component) → Fin (compDim (fun _ => n) c) ≃ (Fin c.length → Fin n)
  | [] => (Equiv.ofUnique (Fin 1) (Fin 0 → Fin n) :)
  | _ :: c => (finProdFinEquiv (m := n) (n := compDim (fun _ => n) c)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin n)) (wordEquiv c)).trans (Fin.consEquiv fun _ => Fin n))

theorem wordEquiv_cons_symm (f : Factor) (c : Component) (w : Fin (c.length + 1) → Fin n) :
    (wordEquiv n (f :: c)).symm w =
      finProdFinEquiv (m := n) (n := compDim (fun _ => n) c) (w 0, (wordEquiv n c).symm
        (Fin.tail w)) := rfl

variable {K : Type*} [CommRing K] (p : ℕ)

theorem kron_apply_finProd {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i i' : Fin a) (j j' : Fin b) :
    kron A B (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = A i i' * B j j' := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- **The matrix of a component in word coordinates**: `∏_k F_k[w_k, w'_k]`. -/
theorem compMat_word (M : ℕ → Matrix (Fin n) (Fin n) K) (c : Component)
    (w w' : Fin c.length → Fin n) :
    compMat p (fun _ => n) M c ((wordEquiv n c).symm w) ((wordEquiv n c).symm w') =
      ∏ k, factorMat p (fun _ => n) M (c.get k) (w k) (w' k) := by
  induction c with
  | nil =>
    have h : ∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) K) i j = 1 := fun i j => by
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    exact (h _ _).trans (Fin.prod_univ_zero _).symm
  | cons f c ih =>
    rw [wordEquiv_cons_symm, wordEquiv_cons_symm]
    show kron (factorMat p (fun _ => n) M f) (compMat p (fun _ => n) M c) _ _ = _
    rw [kron_apply_finProd, ih]
    exact (Fin.prod_univ_succ (fun k : Fin (c.length + 1) =>
      factorMat p (fun _ => n) M ((f :: c).get k) (w k) (w' k))).symm

end Words

/-! ## Dual and covariant positions -/

/-- The positions of a component split into its dual positions and its covariant positions, listed
in the orders of `c.filter (·.dual)` and `c.filter (!·.dual)`. -/
theorem exists_split (c : Component) :
    ∃ e : Fin (c.filter (·.dual)).length ⊕ Fin (c.filter (fun x => !x.dual)).length ≃
        Fin c.length,
      (∀ i, c.get (e (Sum.inl i)) = (c.filter (·.dual)).get i) ∧
        ∀ j, c.get (e (Sum.inr j)) = (c.filter (fun x => !x.dual)).get j := by
  obtain ⟨fD, hfD⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1
    (List.filter_sublist (p := (·.dual)) (l := c))
  obtain ⟨fC, hfC⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1
    (List.filter_sublist (p := fun x => !x.dual) (l := c))
  have hD : ∀ i, (c.get (fD i)).dual = true := fun i => by
    rw [← hfD]
    exact (List.mem_filter.1 (List.get_mem _ i)).2
  have hC : ∀ j, (c.get (fC j)).dual = false := fun j => by
    rw [← hfC]
    simpa using (List.mem_filter.1 (List.get_mem _ j)).2
  have hinj : Function.Injective (Sum.elim fD fC) :=
    fD.injective.sumElim fC.injective fun i j h => by
      have h1 := hD i
      rw [h, hC j] at h1
      exact Bool.false_ne_true h1
  have hcard : Fintype.card (Fin (c.filter (·.dual)).length ⊕
      Fin (c.filter (fun x => !x.dual)).length) = Fintype.card (Fin c.length) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact (List.length_eq_length_filter_add (fun x : Factor => x.dual)).symm
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩),
    fun i => (hfD i).symm, fun j => (hfC j).symm⟩

/-! ## Tensor duality for invariants -/

section Main

open scoped TensorProduct

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ}

theorem glTwistF_eq_map (a : ℕ) (g : GL (Fin n) K) :
    glTwistF (K := K) (F := K) p n a g = (glToF (K := K) (F := K) n g).map (· ^ p ^ a) := by
  ext i j
  simp [glTwistF, glToF, twistHom, iterateFrobenius_def]

theorem glTwistF_inv_mul (a : ℕ) (g : GL (Fin n) K) :
    glTwistF (K := K) (F := K) p n a g⁻¹ * glTwistF p n a g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- The factor matrices of `glTensorRep`: `g^{[t]}` on a covariant factor and
`((g^{[t]})⁻¹)ᵀ = ((g⁻¹)^{[t]})ᵀ` on a dual factor. -/
theorem factorMat_glToF (g : GL (Fin n) K) (f : Factor) :
    factorMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) f =
      if f.dual then (glTwistF (K := K) (F := K) p n f.twist g⁻¹)ᵀ
      else glTwistF (K := K) (F := K) p n f.twist g := by
  unfold factorMat
  simp only [← glTwistF_eq_map]
  split
  · rw [Matrix.inv_eq_left_inv (glTwistF_inv_mul f.twist g)]
  · rfl

/-- `glTensorRep` on a single component, in Kronecker coordinates. -/
theorem glTensorRep_single_apply (c : Component) (g : GL (Fin n) K)
    (x : Fin (shapeDim (fun _ => n) [c]) → K) (i : Fin (compDim (fun _ => n) c)) :
    glTensorRep (K := K) (F := K) p n [c] g x i =
      ∑ j : Fin (compDim (fun _ => n) c),
        compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) c i j * x j := by
  show (blockSum (compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) c)
    (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ x) (Fin.castAdd 0 i) = _
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  show blockSum _ _ (Fin.castAdd 0 i) (Fin.castAdd 0 j) * _ = _
  simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]

/-- **Tensor duality for invariants** (`family:finite-gl`, `tensor:gl-cohomology`). Let `e` identify the
positions of a component `c` with the disjoint union of `r` dual positions, of twists `aD`, and `t`
covariant positions, of twists `aC`. If every `G`-map `⨂_i V^{[aD_i]} → ⨂_j V^{[aC_j]}` vanishes,
the tensor module of `c` has no nonzero `G`-invariants. -/
theorem h0Zero_of_hom_zero (G : Subgroup (GL (Fin n) K)) (c : Component) {r t : ℕ}
    (e : Fin r ⊕ Fin t ≃ Fin c.length) (aD : Fin r → ℕ) (aC : Fin t → ℕ)
    (hD : ∀ i, (c.get (e (Sum.inl i))).dual = true ∧ (c.get (e (Sum.inl i))).twist = aD i)
    (hC : ∀ j, (c.get (e (Sum.inr j))).dual = false ∧ (c.get (e (Sum.inr j))).twist = aC j)
    (h : ∀ φ : (⨂[K] _ : Fin r, Fin n → K) →ₗ[K] (⨂[K] _ : Fin t, Fin n → K),
      (∀ g ∈ G, φ ∘ₗ PiTensorProduct.map (fun i => Matrix.toLin'
          (glTwistF (K := K) (F := K) p n (aD i) g)) =
        PiTensorProduct.map (fun j => Matrix.toLin' (glTwistF (K := K) (F := K) p n (aC j) g)) ∘ₗ
          φ) → φ = 0) :
    H0Zero ((glTensorRep (K := K) (F := K) p n [c]).comp G.subtype) := by
  classical
  intro x _ hx
  set W := wordEquiv n c
  set S : (Fin c.length → Fin n) ≃ (Fin r → Fin n) × (Fin t → Fin n) :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hSl : ∀ u v i, S.symm (u, v) (e (Sum.inl i)) = u i := fun u v i => by
    simp [S, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  have hSr : ∀ u v j, S.symm (u, v) (e (Sum.inr j)) = v j := fun u v j => by
    simp [S, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  obtain ⟨Y, hYdef⟩ : ∃ Y : (Fin r → Fin n) → (Fin t → Fin n) → K,
      ∀ u v, Y u v = x (W.symm (S.symm (u, v))) := ⟨_, fun _ _ => rfl⟩
  -- the invariance of `x` in split word coordinates
  have hY : ∀ g ∈ G, ∀ b v', Y b v' = ∑ u, ∑ v,
      (∏ i, glTwistF (K := K) (F := K) p n (aD i) g⁻¹ (u i) (b i)) *
        (∏ j, glTwistF (K := K) (F := K) p n (aC j) g (v' j) (v j)) * Y u v := by
    intro g hg b v'
    have h1 := congrFun (sub_eq_zero.1 (AddSubgroup.mem_bot.1 (hx ⟨g, hg⟩)))
      (W.symm (S.symm (b, v')))
    change glTensorRep (K := K) (F := K) p n [c] g x _ = _ at h1
    rw [glTensorRep_single_apply, ← (S.symm.trans W.symm).sum_comp, Fintype.sum_prod_type] at h1
    rw [hYdef, ← h1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hYdef, Equiv.trans_apply, compMat_word, ← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [factorMat_glToF, (hD i).1, (hD i).2, hSl, ite_true, Matrix.transpose_apply]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [factorMat_glToF, (hC j).1, (hC j).2, hSr, Bool.false_eq_true, ite_false]
  -- the map `φ(⨂_i m_i) = Σ_{u, v} Y(u, v) (∏_i m_i(u_i)) e_v`
  set bC := Basis.piTensorProduct (fun _ : Fin t => Pi.basisFun K (Fin n))
  set z : (Fin r → Fin n) → (⨂[K] _ : Fin t, Fin n → K) := fun u => ∑ v, Y u v • bC v
  set μ : (Π _ : Fin r, Fin n → K) →ₘₗ[K] (⨂[K] _ : Fin t, Fin n → K) :=
    ∑ u, ((MultilinearMap.mkPiAlgebra K (Fin r) K).compLinearMap
      (fun i => LinearMap.proj (R := K) (φ := fun _ : Fin n => K) (u i))).smulRight (z u)
  set φ := PiTensorProduct.lift μ
  have hφ : ∀ m, φ (PiTensorProduct.tprod K m) = ∑ u, (∏ i, m i (u i)) • z u := fun m => by
    simp only [φ, μ, PiTensorProduct.lift.tprod, sum_apply,
      MultilinearMap.smulRight_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply]
  have hz : ∀ u v, bC.repr (z u) v = Y u v := fun u v => by
    simp only [z, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hφr : ∀ m v, bC.repr (φ (PiTensorProduct.tprod K m)) v = ∑ u, (∏ i, m i (u i)) * Y u v :=
    fun m v => by
      simp only [hφ, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, hz, smul_eq_mul]
  have hBr : ∀ (g : GL (Fin n) K) m v, bC.repr (PiTensorProduct.map (fun j => Matrix.toLin'
      (glTwistF (K := K) (F := K) p n (aC j) g)) (φ (PiTensorProduct.tprod K m))) v =
      ∑ u, (∏ i, m i (u i)) * ∑ v₀, Y u v₀ *
        ∏ j, glTwistF (K := K) (F := K) p n (aC j) g (v j) (v₀ j) := fun g m v => by
    simp only [hφ, z, map_sum, map_smul, bC, Basis.piTensorProduct_apply,
      PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
      Matrix.col_apply]
  -- the invariance of `x` is `B(g) φ A(g)⁻¹ = φ`
  have hkey : ∀ g ∈ G, ∀ m, PiTensorProduct.map (fun j => Matrix.toLin'
      (glTwistF (K := K) (F := K) p n (aC j) g)) (φ (PiTensorProduct.tprod K
        (fun i => glTwistF (K := K) (F := K) p n (aD i) g⁻¹ *ᵥ m i))) =
      φ (PiTensorProduct.tprod K m) := fun g hg m => by
    refine bC.ext_elem fun v => ?_
    rw [hBr, hφr]
    simp only [Matrix.mulVec, dotProduct]
    simp only [Fintype.prod_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hY g hg b v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hequiv : ∀ g ∈ G, φ ∘ₗ PiTensorProduct.map (fun i => Matrix.toLin'
      (glTwistF (K := K) (F := K) p n (aD i) g)) =
      PiTensorProduct.map (fun j => Matrix.toLin' (glTwistF (K := K) (F := K) p n (aC j) g)) ∘ₗ
        φ := fun g hg => PiTensorProduct.ext (MultilinearMap.ext fun m => by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, Matrix.toLin'_apply]
    rw [← hkey g hg]
    congr 3
    funext i
    rw [Matrix.mulVec_mulVec, glTwistF_inv_mul, Matrix.one_mulVec])
  have hφ0 := h φ hequiv
  -- hence `Y = 0`
  have hY0 : ∀ u v, Y u v = 0 := fun u v => by
    have h2 := hφr (fun i => Pi.single (u i) 1) v
    rw [hφ0, LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [h2, Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu'
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  refine AddSubgroup.mem_bot.2 (funext fun i₀ => ?_)
  have hi₀ : i₀ = W.symm (S.symm (S (W i₀))) := by
    rw [S.symm_apply_apply]; exact (W.symm_apply_apply i₀).symm
  rw [Pi.zero_apply, hi₀, ← hYdef]
  exact hY0 _ _

end Main

end GroupIso.Classical.P6bDerTr
