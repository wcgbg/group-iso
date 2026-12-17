import GroupIso.Deg2.R4b.W5RecogDefs
import GroupIso.Deg2.R4.SelOut
import GroupIso.Deg2.W4Bridge.Blocks

/-!
# Step L2: block-diagonal matrices in coordinates

Generic facts on block-diagonal matrices (`W5R4.BlockDiagMV`) used for the pieces of the factor
modules in the recognition (`transport:quadratic-terminal`): a change of basis whose columns span blocks
invariant under `A` makes `A` block-diagonal (`blockDiag_of_cols`); block-diagonal matrices with
the same blocks are equal (`blockDiag_unique`); the listed block-diagonal sums (`tensorMatP` on
`sumShapeT`) decode to block-diagonal matrices (`blockDiag_tensorMatP`) and to `bdMat`
(`decMat_tensorMatP_bdMat`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.W5R4 GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg Matrix

/-! ### Blocks -/

theorem offs_inj {sz : List ℕ} {t t' u v : ℕ} (ht : t < sz.length) (ht' : t' < sz.length)
    (hu : u < sz.getD t 0) (hv : v < sz.getD t' 0) (h : offs sz t + u = offs sz t' + v) :
    t = t' ∧ u = v := by
  have h1 := pieceOf_offs sz ht hu
  have h2 := pieceOf_offs sz ht' hv
  rw [h, h2] at h1
  subst h1
  exact ⟨rfl, by omega⟩

theorem offs_add_lt {sz : List ℕ} {t u : ℕ} (ht : t < sz.length) (hu : u < sz.getD t 0) :
    offs sz t + u < sz.sum :=
  lt_of_lt_of_le (Nat.add_lt_add_left hu _) (offs_add_le sz t ht)

section Field

variable {K : Type*} [Field K] {n : ℕ}

theorem mv_of_lt (M : Matrix (Fin n) (Fin n) K) {i j : ℕ} (hi : i < n) (hj : j < n) :
    mv M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [mv, hi, hj]

/-- **A change of basis to invariant blocks makes `A` block-diagonal**: if the columns of `P` in
the block `t` span a subspace on which `A` acts by the matrix `B t` (in these columns), then
`P⁻¹ A P` is block-diagonal with the blocks `B t`. -/
theorem blockDiag_of_cols (P Pinv A : Matrix (Fin n) (Fin n) K) (hPP : Pinv * P = 1) (sz : List ℕ)
    (hsum : sz.sum = n) (B : ℕ → ℕ → ℕ → K)
    (hcol : ∀ t < sz.length, ∀ m < sz.getD t 0, ∀ r < n,
      mv (A * P) r (offs sz t + m) =
        ∑ m' ∈ Finset.range (sz.getD t 0), mv P r (offs sz t + m') * B t m' m) :
    BlockDiagMV sz (Pinv * A * P) B := by
  intro t ht t' ht' u hu v hv
  have hR : offs sz t + u < n := hsum ▸ offs_add_lt ht hu
  have hC : offs sz t' + v < n := hsum ▸ offs_add_lt ht' hv
  rw [mv_of_lt _ hR hC, Matrix.mul_assoc, Matrix.mul_apply]
  have e1 : ∀ r : Fin n, (A * P) r ⟨offs sz t' + v, hC⟩ =
      ∑ m' ∈ Finset.range (sz.getD t' 0), mv P r (offs sz t' + m') * B t' m' v := by
    intro r
    rw [← hcol t' ht' v hv r r.2, mv_of_lt _ r.2 hC]
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ m' ∈ Finset.range (sz.getD t' 0), ∑ r : Fin n,
      Pinv ⟨offs sz t + u, hR⟩ r * (mv P r (offs sz t' + m') * B t' m' v) =
        (if offs sz t + u = offs sz t' + m' then B t' m' v else 0) := by
    intro m' hm'
    have hm'' : offs sz t' + m' < n := hsum ▸ offs_add_lt ht' (Finset.mem_range.1 hm')
    have : ∑ r : Fin n, Pinv ⟨offs sz t + u, hR⟩ r * (mv P r (offs sz t' + m') * B t' m' v) =
        (Pinv * P) ⟨offs sz t + u, hR⟩ ⟨offs sz t' + m', hm''⟩ * B t' m' v := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mv_of_lt _ r.2 hm'', mul_assoc]
    rw [this, hPP, Matrix.one_apply]
    by_cases h : offs sz t + u = offs sz t' + m'
    · simp [h]
    · have : (⟨offs sz t + u, hR⟩ : Fin n) ≠ ⟨offs sz t' + m', hm''⟩ := fun h' => h (congrArg Fin.val h')
      simp [h, this]
  rw [Finset.sum_congr rfl e2]
  by_cases htt : t = t'
  · subst htt
    rw [ite_eq_left rfl, Finset.sum_eq_single u]
    · simp
    · intro m' _ hm'
      rw [ite_eq_right (by omega)]
    · intro h; exact absurd (Finset.mem_range.2 hu) h
  · rw [ite_eq_right htt]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [ite_eq_right]
    intro h
    exact htt (offs_inj ht ht' hu (Finset.mem_range.1 hm') h).1

/-- **Block-diagonal matrices with the same blocks are equal.** -/
theorem blockDiag_unique {sz : List ℕ} (hsum : sz.sum = n) {A A' : Matrix (Fin n) (Fin n) K}
    {B : ℕ → ℕ → ℕ → K} (hA : BlockDiagMV sz A B) (hA' : BlockDiagMV sz A' B) : A = A' := by
  ext i j
  obtain ⟨t, ht, u, hu, hi⟩ := exists_offs sz (x := i) (hsum ▸ i.2)
  obtain ⟨t', ht', v, hv, hj⟩ := exists_offs sz (x := j) (hsum ▸ j.2)
  have h1 := hA t ht t' ht' u hu v hv
  have h2 := hA' t ht t' ht' u hu v hv
  rw [← hi, ← hj, mv_of_lt _ i.2 j.2] at h1 h2
  rw [h1, h2]

end Field

/-! ### Listed block-diagonal sums -/

section Tensor

variable {p : ℕ}

theorem shapeDim_sumShape' (dims : List ℕ) :
    shapeDim (fun k => dims.getD k 0) (sumShape dims.length) = dims.sum := by
  have e : (List.range dims.length).map (fun t => dims.getD t 0) = dims := by
    simpa using map_range_getD dims 0 id
  rw [shapeDim, sumShape, List.map_map]
  conv_rhs => rw [← e]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [compDim]

theorem mv_reindex_finCongr {K : Type*} [Zero K] {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) K)
    (i j : ℕ) : mv (Matrix.reindex (finCongr h) (finCongr h) A) i j = mv A i j := by
  subst h
  simp [mv]

/-- **The block-diagonal sum of factor matrices** is block-diagonal. -/
theorem blockDiag_shapeMat [Fact p.Prime] (dims : List ℕ)
    (M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)) :
    BlockDiagMV dims (shapeMat p (fun k => dims.getD k 0) M (sumShape dims.length))
      (fun t u v => mv (M t) u v) := by
  set d : ℕ → ℕ := fun k => dims.getD k 0 with hd
  let Zs : List TensorShape := (List.range dims.length).map fun i => [W4Bridge.single i]
  have hZs : Zs.flatten = sumShape dims.length := by
    have : ∀ l : List ℕ, (l.map fun i => [W4Bridge.single i]).flatten = l.map W4Bridge.single := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
    exact this _
  have hdim : Zs.map (shapeDim d) = dims := by
    have e : (List.range dims.length).map (fun t => dims.getD t 0) = dims := by
      simpa using map_range_getD dims 0 id
    simp only [Zs, List.map_map]
    conv_rhs => rw [← e]
    refine List.map_congr_left fun i _ => ?_
    simp [shapeDim, W4Bridge.compDim_single, d]
  have hlen : Zs.length = dims.length := by simp [Zs]
  intro t ht t' ht' u hu v hv
  have hZt : ∀ t < dims.length, Zs.getD t [] = [W4Bridge.single t] := by
    intro t ht
    simp only [Zs]
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, List.getElem_range]
  have hsd : ∀ t < dims.length, shapeDim d (Zs.getD t []) = dims.getD t 0 := by
    intro t ht
    rw [hZt t ht]
    simp [shapeDim, W4Bridge.compDim_single, d]
  have := mv_shapeMat_flatten (p := p) (d := d) M Zs (i := t) (j := t') (k := u) (l := v)
    (by omega) (by omega) (by rw [hsd t ht]; exact hu) (by rw [hsd t' ht']; exact hv)
  rw [hZs, hdim] at this
  rw [this]
  by_cases htt : t = t'
  · subst htt
    rw [ite_eq_left rfl, ite_eq_left rfl, hZt t ht, mv_shapeMat_single M _ (by rw [W4Bridge.compDim_single]; exact hu)
      (by rw [W4Bridge.compDim_single]; exact hv)]
    show mv (GroupIso.kron (factorMat p d M ⟨t, false, 0⟩) 1) u v = _
    erw [mv_kron_one_right, FpA.mv_factorMat_nondual]
  · rw [ite_eq_right htt, ite_eq_right htt]

variable [Fact p.Prime]

/-- **A listed block-diagonal sum decodes to a block-diagonal matrix.** -/
theorem blockDiag_tensorMatP (dims : List ℕ) (as ais : List FMat)
    (M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p))
    (hM : ∀ t < dims.length, decMat (decFp p) (dims.getD t 0) (dims.getD t 0) (as.getD t []) = M t)
    (D : ℕ) (hD : D = dims.sum) :
    BlockDiagMV dims (decMat (decFp p) D D (FpA.tensorMatP p D dims as ais (sumShapeT dims.length)))
      (fun t u v => mv (M t) u v) := by
  subst hD
  let ais' : List FMat := (List.range dims.length).map fun k => W3R4.matOfZ (M k)⁻¹
  have hfac : FpA.FacOK p dims as ais' M := by
    intro k
    by_cases hk : k < dims.length
    · refine ⟨hM k hk, ?_⟩
      show decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (ais'.getD k []) = (M k)⁻¹
      rw [FpA.getD_map_range _ _ hk, W3R4.decMat_matOfZ]
    · have h0 : dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      exact ⟨matrix_subsingleton' h0 _ _, matrix_subsingleton' h0 _ _⟩
  have key := FpA.decMat_tensorMatP hfac (sumShape dims.length)
  rw [W3R4.tensorMatP_sumShapeT _ _ _ _ ais ais']
  rw [← shapeDim_sumShape' dims, ← shapeT_sumShape, key]
  exact blockDiag_shapeMat dims M

/-- **A listed block-diagonal sum on the factor modules decodes to `bdMat`.** -/
theorem decMat_tensorMatP_bdMat (I : QTMTInst) (as ais : List FMat)
    (N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (hN : ∀ i < I.dims.length, decMat (decFp p) (I.d i) (I.d i) (as.getD i []) = N i) :
    decMat (decFp p) (dimSum I.dims) (dimSum I.dims)
      (FpA.tensorMatP p (dimSum I.dims) I.dims as ais (sumShapeT I.dims.length)) = W3R4.bdMat p I N := by
  let ais' : List FMat := (List.range I.dims.length).map fun k => W3R4.matOfZ (N k)⁻¹
  have hfac : FpA.FacOK p I.dims as ais' N := by
    intro k
    by_cases hk : k < I.dims.length
    · refine ⟨hN k hk, ?_⟩
      show decMat (decFp p) (I.d k) (I.d k) (ais'.getD k []) = (N k)⁻¹
      rw [FpA.getD_map_range _ _ hk, W3R4.decMat_matOfZ]
    · have h0 : I.dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      exact ⟨matrix_subsingleton' h0 _ _, matrix_subsingleton' h0 _ _⟩
  have key := FpA.decMat_tensorMatP hfac (sumShape I.dims.length)
  have e : FpA.tensorMatP p (dimSum I.dims) I.dims as ais (sumShapeT I.dims.length) =
      FpA.tensorMatP p (shapeDim (fun k => I.dims.getD k 0) (sumShape I.dims.length)) I.dims as ais'
        (FpA.shapeT (sumShape I.dims.length)) := by
    rw [shapeT_sumShape, W3R4.tensorMatP_sumShapeT _ _ _ _ ais ais']
    congr 1
    exact (shapeDim_sumShape (I := I)).symm
  ext r c
  have := congrFun (congrFun key ((finCongr (shapeDim_sumShape (I := I))).symm r))
    ((finCongr (shapeDim_sumShape (I := I))).symm c)
  rw [← e] at this
  exact this

end Tensor

end GroupIso.W6R4
