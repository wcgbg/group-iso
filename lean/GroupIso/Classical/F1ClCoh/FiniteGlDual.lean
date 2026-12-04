import GroupIso.Classical.TensorMaps

/-!
# `family:finite-gl` (iii): the Hom analogues with dual factors

`family:finite-gl`, assertion (iii): "These assertions, and their Hom analogues with dual factors,
hold for every intermediate group `SL_n(K) ≤ G ≤ GL(n, K)` in the respective stable ranges"; proof of `family:finite-gl`: "Moving dual positions across Hom by tensor duality gives the mixed statements."
`family_finite_gl_hom` (`TensorMaps.lean`) states (ii) and (iii) for tensor products without dual
factors. Here the tensor products may have dual factors: they are the tensor modules
`glTensorRep p n [c]` of single components `c` (natural, dual and twisted factors, Kronecker
coordinates).

* `glHomG`: the `G`-maps between two such tensor modules, a subspace of all linear maps.
* `conj_transport`: a bijection `E` between the index pairs of two matrix spaces carries the
  conjugation `Φ ↦ A' Φ A⁻¹` to `Ψ ↦ B' Ψ B⁻¹` when the matrix entries correspond.
* **`family_finite_gl_hom_dual`**: moving dual positions across Hom. For components `c, c'` of
  total length at most four, `n ≥ 10` and `SL_n(K) ≤ G ≤ GL(n, K)`, the `G`-maps
  `glTensorRep p n [c] → glTensorRep p n [c']` correspond, by reindexing their matrices, to the
  `G`-maps from the tensor product of the covariant factors of `c` and the duals of the dual factors
  of `c'` to the tensor product of the covariant factors of `c'` and the duals of the dual factors
  of `c`, both without dual factors; by `family_finite_gl_hom` the dimension of the Hom space is the
  number of permutation matchings of equal field twists between these two lists, and the Hom space
  is zero when their lengths differ.

All proved.
-/

namespace GroupIso.F1ClCoh

open GroupIso.Classical GroupIso.Classical.P6bDerTr Matrix
open scoped TensorProduct

/-! ## Transport of conjugation along a bijection of index pairs -/

section Transport

variable {R : Type*} [CommRing R] {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
  [Fintype κ₂]

/-- Reindexing a matrix along a bijection of index pairs. -/
def pairReindex (E : κ₂ × κ₁ ≃ ι₂ × ι₁) : Matrix ι₂ ι₁ R ≃ₗ[R] Matrix κ₂ κ₁ R where
  toFun M := fun v u => M (E (v, u)).1 (E (v, u)).2
  invFun N := fun w' w => N (E.symm (w', w)).1 (E.symm (w', w)).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    funext w' w
    simp
  right_inv N := by
    funext v u
    simp

omit [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] in
@[simp] theorem pairReindex_apply (E : κ₂ × κ₁ ≃ ι₂ × ι₁) (M : Matrix ι₂ ι₁ R) (v : κ₂) (u : κ₁) :
    pairReindex E M v u = M (E (v, u)).1 (E (v, u)).2 := rfl

/-- **Transport of conjugation**: if the entries of `A'` and `A⁻¹` (`Ai`) correspond to those of
`B'` and `B⁻¹` (`Bi`) under `E`, then reindexing commutes with conjugation. -/
theorem conj_transport (E : κ₂ × κ₁ ≃ ι₂ × ι₁) (A' : Matrix ι₂ ι₂ R) (Ai : Matrix ι₁ ι₁ R)
    (B' : Matrix κ₂ κ₂ R) (Bi : Matrix κ₁ κ₁ R)
    (hker : ∀ v u y z, A' (E (v, u)).1 (E (y, z)).1 * Ai (E (y, z)).2 (E (v, u)).2 =
      B' v y * Bi z u) (Φ : Matrix ι₂ ι₁ R) :
    pairReindex E (A' * Φ * Ai) = B' * pairReindex E Φ * Bi := by
  funext v u
  rw [pairReindex_apply]
  have hL : ∀ (w' : ι₂) (w : ι₁), (A' * Φ * Ai) w' w =
      ∑ q : ι₂ × ι₁, A' w' q.1 * Φ q.1 q.2 * Ai q.2 w := by
    intro w' w
    simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hR : (B' * pairReindex E Φ * Bi) v u =
      ∑ q : κ₂ × κ₁, B' v q.1 * Φ (E q).1 (E q).2 * Bi q.2 u := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type, pairReindex_apply]
    rw [Finset.sum_comm]
  rw [hL, hR, ← E.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have := hker v u q.1 q.2
  calc A' (E (v, u)).1 (E q).1 * Φ (E q).1 (E q).2 * Ai (E q).2 (E (v, u)).2
      = (A' (E (v, u)).1 (E (q.1, q.2)).1 * Ai (E (q.1, q.2)).2 (E (v, u)).2) *
          Φ (E q).1 (E q).2 := by ring
    _ = B' v q.1 * Φ (E q).1 (E q).2 * Bi q.2 u := by rw [this]; ring

/-- `Φ A = A' Φ` iff `Φ = A' Φ A⁻¹`. -/
theorem comm_iff_conj [DecidableEq ι₁] (Φ : Matrix ι₂ ι₁ R) (A Ai : Matrix ι₁ ι₁ R) (A' : Matrix ι₂ ι₂ R)
    (h1 : A * Ai = 1) (h2 : Ai * A = 1) : Φ * A = A' * Φ ↔ Φ = A' * Φ * Ai := by
  constructor
  · intro h
    calc Φ = Φ * (A * Ai) := by rw [h1, Matrix.mul_one]
      _ = A' * Φ * Ai := by rw [← Matrix.mul_assoc, h]
  · intro h
    calc Φ * A = A' * Φ * Ai * A := by rw [← h]
      _ = A' * Φ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

end Transport

/-! ## Splitting words -/

section Split

/-- `(Fin (a + b) → X) ≃ (Fin a → X) × (Fin b → X)`. -/
def splitArrow (a b : ℕ) (X : Type*) : (Fin (a + b) → X) ≃ (Fin a → X) × (Fin b → X) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem splitArrow_fst {a b : ℕ} {X : Type*} (u : Fin (a + b) → X) (j : Fin a) :
    (splitArrow a b X u).1 j = u (Fin.castAdd b j) := rfl

@[simp] theorem splitArrow_snd {a b : ℕ} {X : Type*} (u : Fin (a + b) → X) (i : Fin b) :
    (splitArrow a b X u).2 i = u (Fin.natAdd a i) := rfl

/-- The words of a component split into words on its dual positions and on its covariant
positions, along an identification `e` of the positions with a disjoint union. -/
def splitWords {L r t n : ℕ} (e : Fin r ⊕ Fin t ≃ Fin L) :
    (Fin L → Fin n) ≃ (Fin r → Fin n) × (Fin t → Fin n) :=
  (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem splitWords_symm_inl {L r t n : ℕ} (e : Fin r ⊕ Fin t ≃ Fin L)
    (x : (Fin r → Fin n) × (Fin t → Fin n)) (i : Fin r) :
    (splitWords e).symm x (e (Sum.inl i)) = x.1 i := by
  simp [splitWords, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]

@[simp] theorem splitWords_symm_inr {L r t n : ℕ} (e : Fin r ⊕ Fin t ≃ Fin L)
    (x : (Fin r → Fin n) × (Fin t → Fin n)) (j : Fin t) :
    (splitWords e).symm x (e (Sum.inr j)) = x.2 j := by
  simp [splitWords, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]

end Split

/-! ## Matrices of the two actions -/

section Matrices

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ}

theorem shapeDim_single (c : Component) :
    shapeDim (fun _ => n) [c] = compDim (fun _ => n) c := by
  simp [shapeDim]

/-- The Kronecker coordinates of the tensor module of one component are words. -/
def wordsC (n : ℕ) (c : Component) : Fin (shapeDim (fun _ => n) [c]) ≃ (Fin c.length → Fin n) :=
  (finCongr (shapeDim_single c)).trans (wordEquiv n c)

/-- The matrix of `glTensorRep p n [c] g` in word coordinates is the component matrix. -/
theorem toMatrix'_glTensorRep (c : Component) (g : GL (Fin n) K) (w x : Fin c.length → Fin n) :
    LinearMap.toMatrix' (glTensorRep (K := K) (F := K) p n [c] g) ((wordsC n c).symm w)
        ((wordsC n c).symm x) =
      compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) c
        ((wordEquiv n c).symm w) ((wordEquiv n c).symm x) := by
  set i := (wordEquiv n c).symm w
  set j := (wordEquiv n c).symm x
  show LinearMap.toMatrix' (Matrix.toLin' (blockSum
    (compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) c)
    (1 : Matrix (Fin 0) (Fin 0) K))) (Fin.castAdd 0 i) (Fin.castAdd 0 j) = _
  rw [LinearMap.toMatrix'_toLin']
  simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]

/-- The matrix of `⨂_k V^{[a_k]}` in the word basis: `∏_k (g^{[a_k]})_{w_k u_k}`. -/
theorem toMatrix_twistTensorAct (r : ℕ) (a : Fin r → ℕ) (g : GL (Fin n) K)
    (w u : Fin r → Fin n) :
    LinearMap.toMatrix (wordBasis K n r) (wordBasis K n r) (twistTensorAct (K := K) p n r a g) w u =
      ∏ k, glTwistF (K := K) (F := K) p n (a k) g (w k) (u k) := by
  classical
  rw [LinearMap.toMatrix_apply]
  unfold twistTensorAct
  rw [wordBasis_repr_map, Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hu'
    simp only [wordBasis_apply, Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (Pi.single_eq_of_ne hk 1))
  · simp

end Matrices

end GroupIso.F1ClCoh

namespace GroupIso.Classical

open GroupIso.F1ClCoh GroupIso.Classical.P6bDerTr Matrix
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The `G`-maps between the tensor modules of two components (natural, dual and twisted factors,
Kronecker coordinates). -/
def glHomG (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (G : Subgroup (GL (Fin n) K))
    (c c' : Component) :
    Submodule K ((Fin (shapeDim (fun _ => n) [c]) → K) →ₗ[K] (Fin (shapeDim (fun _ => n) [c']) → K))
    where
  carrier := {φ | ∀ g ∈ G, φ ∘ₗ glTensorRep (K := K) (F := K) p n [c] g =
    glTensorRep (K := K) (F := K) p n [c'] g ∘ₗ φ}
  add_mem' {φ ψ} hφ hψ g hg := by
    rw [LinearMap.add_comp, LinearMap.comp_add, hφ g hg, hψ g hg]
  zero_mem' g _ := by simp
  smul_mem' c φ hφ g hg := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hφ g hg]

/-- The `G`-maps between two tensor products of twisted natural modules without dual factors. -/
def covHomG (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (G : Subgroup (GL (Fin n) K)) {r t : ℕ}
    (a : Fin r → ℕ) (b : Fin t → ℕ) :
    Submodule K ((⨂[K] _ : Fin r, Fin n → K) →ₗ[K] (⨂[K] _ : Fin t, Fin n → K)) where
  carrier := {ψ | ∀ g ∈ G, ψ ∘ₗ twistTensorAct (K := K) p n r a g =
    twistTensorAct (K := K) p n t b g ∘ₗ ψ}
  add_mem' {φ ψ} hφ hψ g hg := by
    rw [LinearMap.add_comp, LinearMap.comp_add, hφ g hg, hψ g hg]
  zero_mem' g _ := by simp
  smul_mem' c φ hφ g hg := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hφ g hg]

end GroupIso.Classical

namespace GroupIso.Classical

open GroupIso.F1ClCoh GroupIso.Classical.P6bDerTr Matrix
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] in
/-- The entries of the component matrix of a word-split component: `∏` over the dual positions of
`((g^{[a_i]})⁻¹)ᵀ` and over the covariant positions of `g^{[a_j]}`. -/
theorem compMat_split {n : ℕ} (c : Component)
    (e : Fin (c.filter (·.dual)).length ⊕ Fin (c.filter (fun x => !x.dual)).length ≃ Fin c.length)
    (hd : ∀ i, c.get (e (Sum.inl i)) = (c.filter (·.dual)).get i)
    (hc : ∀ j, c.get (e (Sum.inr j)) = (c.filter (fun x => !x.dual)).get j)
    (g : GL (Fin n) K) (x y : (Fin (c.filter (·.dual)).length → Fin n) ×
      (Fin (c.filter (fun x => !x.dual)).length → Fin n)) :
    compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) c
        ((wordEquiv n c).symm ((splitWords e).symm x))
        ((wordEquiv n c).symm ((splitWords e).symm y)) =
      (∏ i, glTwistF (K := K) (F := K) p n ((c.filter (·.dual)).get i).twist g⁻¹ (y.1 i) (x.1 i)) *
        ∏ j, glTwistF (K := K) (F := K) p n ((c.filter (fun x => !x.dual)).get j).twist g
          (x.2 j) (y.2 j) := by
  rw [compMat_word, ← e.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hdual : ((c.filter (·.dual)).get i).dual = true := by
      have := List.mem_filter.1 (List.get_mem _ i)
      simpa using this.2
    rw [hd i, factorMat_glToF, ite_eq_left hdual, Matrix.transpose_apply, splitWords_symm_inl,
      splitWords_symm_inl]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hcov : ((c.filter (fun x => !x.dual)).get j).dual = false := by
      have := List.mem_filter.1 (List.get_mem _ j)
      simpa using this.2
    rw [hc j, factorMat_glToF, hcov, ite_eq_right Bool.false_ne_true, splitWords_symm_inr,
      splitWords_symm_inr]

/-- **`family:finite-gl` (iii), the Hom analogues with dual factors** (`family:finite-gl`; proof of `family:finite-gl`, "Moving dual positions across Hom by tensor duality gives the mixed statements"). Let
`K` be a finite field, `n ≥ 10`, `SL_n(K) ≤ G ≤ GL(n, K)`, and `c, c'` components (tensor products
of natural, dual and Frobenius-twisted natural modules of `V = K^n`) of total length at most four.
Let `a` list the twists of the covariant factors of `c` followed by those of the dual factors of
`c'`, and `b` the twists of the covariant factors of `c'` followed by those of the dual factors of
`c`. Then the space `Hom_G(c, c')` of `G`-maps between the tensor modules has dimension the number
of permutation matchings `π` between the positions of `a` and `b` with equal field twists
(`a_i ≡ b_{π i}` modulo `[K : F_p]`); in particular it is zero when `a` and `b` have different
lengths.

Proved: reindexing matrices along the bijection of index pairs that moves the dual positions across
Hom (`conj_transport`, `compMat_split`) identifies `Hom_G(c, c')` with the `G`-maps
`⨂_i V^{[a_i]} → ⨂_j V^{[b_j]}` between tensor products without dual factors, whose basis of
permutation matchings is `family_finite_gl_hom`. -/
theorem family_finite_gl_hom_dual (n : ℕ) (hn : 10 ≤ n) (G : Subgroup (GL (Fin n) K))
    (hG : slG K n ≤ G) (c c' : Component) (hlen : c.length + c'.length ≤ 4) :
    let f := Nat.log p (Fintype.card K)
    let a : Fin ((c.filter (fun x => !x.dual)).length + (c'.filter (·.dual)).length) → ℕ :=
      Fin.append (fun j => ((c.filter (fun x => !x.dual)).get j).twist)
        (fun i => ((c'.filter (·.dual)).get i).twist)
    let b : Fin ((c'.filter (fun x => !x.dual)).length + (c.filter (·.dual)).length) → ℕ :=
      Fin.append (fun j => ((c'.filter (fun x => !x.dual)).get j).twist)
        (fun i => ((c.filter (·.dual)).get i).twist)
    Module.finrank K (glHomG p n G c c') =
        Nat.card {π : Fin ((c.filter (fun x => !x.dual)).length + (c'.filter (·.dual)).length) ≃
          Fin ((c'.filter (fun x => !x.dual)).length + (c.filter (·.dual)).length) //
            ∀ i, a i % f = b (π i) % f} ∧
      ((c.filter (fun x => !x.dual)).length + (c'.filter (·.dual)).length ≠
          (c'.filter (fun x => !x.dual)).length + (c.filter (·.dual)).length →
        glHomG p n G c c' = ⊥) := by
  classical
  set rc := (c.filter (fun x => !x.dual)).length
  set rd := (c.filter (·.dual)).length
  set rc' := (c'.filter (fun x => !x.dual)).length
  set rd' := (c'.filter (·.dual)).length
  intro f a b
  have hlc : c.length = rd + rc := List.length_eq_length_filter_add _
  have hlc' : c'.length = rd' + rc' := List.length_eq_length_filter_add _
  obtain ⟨e, hed, hec⟩ := exists_split c
  obtain ⟨e', hed', hec'⟩ := exists_split c'
  set W := wordsC n c
  set W' := wordsC n c'
  set S := splitWords (n := n) e
  set S' := splitWords (n := n) e'
  set SR := splitArrow rc rd' (Fin n)
  set ST := splitArrow rc' rd (Fin n)
  -- the bijection of index pairs moving the dual positions across Hom
  let E : (Fin (rc' + rd) → Fin n) × (Fin (rc + rd') → Fin n) ≃
      Fin (shapeDim (fun _ => n) [c']) × Fin (shapeDim (fun _ => n) [c]) :=
    { toFun := fun vu => (W'.symm (S'.symm ((SR vu.2).2, (ST vu.1).1)),
        W.symm (S.symm ((ST vu.1).2, (SR vu.2).1)))
      invFun := fun ww => (ST.symm ((S' (W' ww.1)).2, (S (W ww.2)).1),
        SR.symm ((S (W ww.2)).2, (S' (W' ww.1)).1))
      left_inv := fun vu => by simp
      right_inv := fun ww => by simp }
  set bR := wordBasis K n (rc + rd')
  set bT := wordBasis K n (rc' + rd)
  let Θ : ((Fin (shapeDim (fun _ => n) [c]) → K) →ₗ[K] (Fin (shapeDim (fun _ => n) [c']) → K)) ≃ₗ[K]
      ((⨂[K] _ : Fin (rc + rd'), Fin n → K) →ₗ[K] (⨂[K] _ : Fin (rc' + rd), Fin n → K)) :=
    LinearMap.toMatrix' ≪≫ₗ pairReindex E ≪≫ₗ (LinearMap.toMatrix bR bT).symm
  have hΘ : ∀ φ, LinearMap.toMatrix bR bT (Θ φ) = pairReindex E (LinearMap.toMatrix' φ) :=
    fun φ => by simp [Θ]
  -- the action matrices
  set A : GL (Fin n) K → Matrix _ _ K := fun g =>
    LinearMap.toMatrix' (glTensorRep (K := K) (F := K) p n [c] g)
  set A' : GL (Fin n) K → Matrix _ _ K := fun g =>
    LinearMap.toMatrix' (glTensorRep (K := K) (F := K) p n [c'] g)
  set B : GL (Fin n) K → Matrix _ _ K := fun g =>
    LinearMap.toMatrix bR bR (twistTensorAct (K := K) (F := K) p n (rc + rd') a g)
  set B' : GL (Fin n) K → Matrix _ _ K := fun g =>
    LinearMap.toMatrix bT bT (twistTensorAct (K := K) (F := K) p n (rc' + rd) b g)
  have hAinv : ∀ g, A g * A g⁻¹ = 1 ∧ A g⁻¹ * A g = 1 := fun g => by
    simp only [A, ← LinearMap.toMatrix'_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one]
    exact ⟨LinearMap.toMatrix'_id, LinearMap.toMatrix'_id⟩
  have hBinv : ∀ g, B g * B g⁻¹ = 1 ∧ B g⁻¹ * B g = 1 := fun g => by
    have h1 : ∀ g h : GL (Fin n) K, twistTensorAct (K := K) (F := K) p n (rc + rd') a g ∘ₗ
        twistTensorAct (K := K) (F := K) p n (rc + rd') a h = twistTensorAct (K := K) (F := K) p n (rc + rd') a (g * h) :=
      fun g h => by
        unfold twistTensorAct
        rw [← PiTensorProduct.map_comp]
        congr 1
        funext k
        rw [(glTwistF (K := K) (F := K) p n (a k)).map_mul, Matrix.toLin'_mul]
    have h0 : twistTensorAct (K := K) (F := K) p n (rc + rd') a 1 = LinearMap.id := by
      unfold twistTensorAct
      simp only [map_one, Matrix.toLin'_one]
      exact PiTensorProduct.map_id
    refine ⟨?_, ?_⟩ <;> simp only [B] <;>
      rw [← LinearMap.toMatrix_comp bR bR bR, h1] <;> simp [h0]
  -- the entries correspond
  have hker : ∀ (g : GL (Fin n) K) v u y z, A' g (E (v, u)).1 (E (y, z)).1 *
      A g⁻¹ (E (y, z)).2 (E (v, u)).2 = B' g v y * B g⁻¹ z u := by
    intro g v u y z
    simp only [A, A', B, B', E, Equiv.coe_fn_mk]
    rw [toMatrix'_glTensorRep, toMatrix'_glTensorRep, compMat_split c' e' hed' hec',
      compMat_split c e hed hec, toMatrix_twistTensorAct, toMatrix_twistTensorAct,
      Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [inv_inv, a, b, rc, rd, rc', rd', SR, ST, Fin.append_left, Fin.append_right,
      splitArrow_fst, splitArrow_snd]
    ring
  -- equivariance corresponds
  have key : ∀ φ, φ ∈ glHomG p n G c c' ↔ Θ φ ∈ covHomG p n G a b := by
    intro φ
    refine forall₂_congr fun g _ => ?_
    have e1 : φ ∘ₗ glTensorRep (K := K) (F := K) p n [c] g =
        glTensorRep (K := K) (F := K) p n [c'] g ∘ₗ φ ↔
        LinearMap.toMatrix' φ * A g = A' g * LinearMap.toMatrix' φ := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
      exact LinearMap.toMatrix'.injective.eq_iff.symm
    have e2 : Θ φ ∘ₗ twistTensorAct (K := K) (F := K) p n (rc + rd') a g =
        twistTensorAct (K := K) (F := K) p n (rc' + rd) b g ∘ₗ Θ φ ↔
        LinearMap.toMatrix bR bT (Θ φ) * B g = B' g * LinearMap.toMatrix bR bT (Θ φ) := by
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
      exact (LinearMap.toMatrix bR bT).injective.eq_iff.symm
    show _ ↔ Θ φ ∘ₗ twistTensorAct (K := K) (F := K) p n (rc + rd') a g =
        twistTensorAct (K := K) (F := K) p n (rc' + rd) b g ∘ₗ Θ φ
    rw [e1, e2, comm_iff_conj _ _ _ _ (hAinv g).1 (hAinv g).2,
      comm_iff_conj _ _ _ _ (hBinv g).1 (hBinv g).2, hΘ,
      ← conj_transport E (A' g) (A g⁻¹) (B' g) (B g⁻¹) (hker g)]
    exact (pairReindex E).injective.eq_iff.symm
  have hmap : (glHomG p n G c c').map (Θ : _ →ₗ[K] _) = covHomG p n G a b := by
    ext ψ
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact (key φ).1 hφ
    · intro hψ
      refine ⟨Θ.symm ψ, (key _).2 (by simpa using hψ), by simp⟩
  -- the covariant Hom space
  have hcov := family_finite_gl_hom (K := K) (p := p) n hn G hG (rc + rd') (rc' + rd)
    (by omega) a b
  have hspan : covHomG p n G a b = Submodule.span K (Set.range fun π :
      {π : Fin (rc + rd') ≃ Fin (rc' + rd) // ∀ i, a i % f = b (π i) % f} =>
        (PiTensorProduct.reindex K (fun _ : Fin (rc + rd') => Fin n → K) π.1).toLinearMap) := by
    ext ψ
    exact hcov.2 ψ
  have hfin : Module.finrank K (glHomG p n G c c') =
      Nat.card {π : Fin (rc + rd') ≃ Fin (rc' + rd) // ∀ i, a i % f = b (π i) % f} := by
    rw [← LinearEquiv.finrank_map_eq Θ, hmap, hspan, finrank_span_eq_card hcov.1,
      Nat.card_eq_fintype_card]
  refine ⟨hfin, fun hne => ?_⟩
  have h0 : Module.finrank K (glHomG p n G c c') = 0 := by
    rw [hfin, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨π, _⟩ => hne ?_⟩
    simpa using Fintype.card_congr π
  exact Submodule.finrank_eq_zero.1 h0

end GroupIso.Classical
