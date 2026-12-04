import GroupIso.ThreeTensor.TTI.InitPerm
import GroupIso.ThreeTensor.TTI.Local
import Mathlib.RingTheory.Trace.Basic

/-!
# The initial call: action matrices and trace coordinates

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (the trace forms `T̂` and the contragredient action of `Γ`). The listed
argument spaces of the initial call are the duals `V_i = A_i^*` of the paper's `A_i = U_i^*`, in
the basis dual to `θ^s e_k^*`. The element `g` acts on `V_i` by `rhoHom g = (M(g_iᵀ))ᵀ`, where
`M(G)` is the `F_p`-matrix of the `F_q`-linear map `G` in the flat coordinates of `FqLA.flat`
(`Mp`); its list form `repM` needs no inverse. The coordinates of the trace form `T̂` in
`Z = V₁ ⊗ V₂ ⊗ V₃` are `crd T (a, b, c) = Tr_{F_q/F_p}(θ^{s_a + s_b + s_c} T_{k_a k_b k_c})`.

* `crd_smul`: the action of `g` on `Z` maps `crd T` to `crd (g • T)` (the equivariance of the
  trace embedding, `tensor:the-initial-comparison`).
* `crd_injective`: `T ↦ crd T` is injective (the trace pairing is nondegenerate).
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM Matrix

/-! ### Lists -/

/-- The transpose of a `k × k` list matrix. -/
def transposeL (k : ℕ) (A : FMat) : FMat :=
  (List.range k).map fun j => (List.range k).map fun i => (A.getD i []).getD j []

/-- The action matrix of the initial call on `V = A^*`: the transpose of the `F_p`-matrix of
`Gᵀ`. -/
def repM (F : FieldPres) (n : ℕ) (G : FMat) : FMat :=
  transposeL (n * F.deg) (FqLA.expandMat F n n (transposeL n G))

/-- `Tr_{F_q/F_p}(θ^s · e)` as a natural below `p`: the trace of multiplication by `θ^s e`, the sum
of the diagonal coordinates of `θ^{t + s} e`, `t < f`. -/
def trVal (F : FieldPres) (s : ℕ) (e : FElt) : ℕ :=
  (List.range F.deg).foldl
    (fun acc t => (acc + (FqLA.red F (List.replicate (t + s) 0 ++ e)).getD t 0) % max F.p 1) 0

theorem decMat_transposeL {K : Type*} [Zero K] (dec : FElt → K) (k : ℕ) (A : FMat) :
    decMat dec k k (transposeL k A) = (decMat dec k k A)ᵀ := by
  ext i j
  simp [decMat, transposeL]

theorem foldl_mod_cast {p : ℕ} (l : List ℕ) (g : ℕ → ℕ) (init : ℕ) :
    ((l.foldl (fun acc t => (acc + g t) % p) init : ℕ) : ZMod p) =
      (init : ZMod p) + (l.map fun t => (g t : ZMod p)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add]
    ring

theorem list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

section Sem

variable {F : FieldPres} (hF : F.Valid)

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-- The `F_p`-matrix of an `F_q`-linear map of `F_q^n`, in flat coordinates. -/
noncomputable def Mp (n : ℕ) (M : Matrix (Fin n) (Fin n) F.K) :
    Matrix (Fin (n * F.deg)) (Fin (n * F.deg)) (ZMod F.p) :=
  LinearMap.toMatrix' ((FqLA.flat hF n).toLinearMap ∘ₗ
    ((Matrix.mulVecLin M).restrictScalars (ZMod F.p)) ∘ₗ (FqLA.flat hF n).symm.toLinearMap)

theorem Mp_mulVec (n : ℕ) (M : Matrix (Fin n) (Fin n) F.K) (y : Fin (n * F.deg) → ZMod F.p) :
    Mp hF n M *ᵥ y = FqLA.flat hF n (M *ᵥ (FqLA.flat hF n).symm y) := by
  rw [Mp, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem Mp_ext {n : ℕ} {A B : Matrix (Fin (n * F.deg)) (Fin (n * F.deg)) (ZMod F.p)}
    (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

theorem Mp_mul (n : ℕ) (M N : Matrix (Fin n) (Fin n) F.K) :
    Mp hF n (M * N) = Mp hF n M * Mp hF n N :=
  Mp_ext fun y => by
    rw [← Matrix.mulVec_mulVec, Mp_mulVec, Mp_mulVec, Mp_mulVec, LinearEquiv.symm_apply_apply,
      Matrix.mulVec_mulVec]

theorem Mp_one (n : ℕ) : Mp hF n 1 = 1 :=
  Mp_ext fun y => by rw [Mp_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
    LinearEquiv.apply_symm_apply]

theorem decMat_expandMat_eq (n : ℕ) (A : FMat) :
    decMat (decFp F.p) (n * F.deg) (n * F.deg) (FqLA.expandMat F n n A) =
      Mp hF n (decMat F.dec n n A) :=
  Mp_ext fun y => by rw [FqLA.decMat_expandMat_mulVec hF, Mp_mulVec]

theorem decMat_repM (n : ℕ) (G : FMat) :
    decMat (decFp F.p) (n * F.deg) (n * F.deg) (repM F n G) = (Mp hF n (decMat F.dec n n G)ᵀ)ᵀ := by
  rw [repM, decMat_transposeL, decMat_expandMat_eq, decMat_transposeL]

/-- **The action of `GL(n, q)` on `V = (U^*)^*`**: `g ↦ (M(gᵀ))ᵀ`, a homomorphism. -/
noncomputable def rhoHom (n : ℕ) :
    GL (Fin n) F.K →* Matrix (Fin (n * F.deg)) (Fin (n * F.deg)) (ZMod F.p) where
  toFun g := (Mp hF n (g.val)ᵀ)ᵀ
  map_one' := by simp [Mp_one]
  map_mul' g h := by
    simp only [Units.val_mul, Matrix.transpose_mul, Mp_mul]

theorem rhoHom_apply (n : ℕ) (g : GL (Fin n) F.K) (a b : Fin (n * F.deg)) :
    rhoHom hF n g a b =
      FqLA.coord hF (g.val a.divNat b.divNat * θ ^ (a.modNat : ℕ)) b.modNat := by
  change (Mp hF n (g.val)ᵀ) b a = _
  have h := congrFun (Mp_mulVec hF n (g.val)ᵀ (Pi.single a 1)) b
  simp only [Matrix.mulVec_single_one] at h
  rw [show (Mp hF n (g.val)ᵀ) b a = (Mp hF n (g.val)ᵀ).col a b from rfl, h, FqLA.flat_apply]
  rw [Matrix.mulVec, dotProduct]
  have hsingle : ∀ i, (FqLA.flat hF n).symm (Pi.single a 1) i =
      if i = a.divNat then θ ^ (a.modNat : ℕ) else 0 := by
    intro i
    rw [FqLA.flat_symm_apply]
    by_cases hi : i = a.divNat
    · subst hi
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a.modNat]
      · rw [show finProdFinEquiv (a.divNat, a.modNat) = a from
          finProdFinEquiv.apply_symm_apply a]
        simp
      · intro k _ hk
        rw [Pi.single_eq_of_ne, zero_smul]
        intro e
        apply hk
        have := congrArg (fun x => (finProdFinEquiv.symm x).2) e
        simpa using this
      · simp
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_eq_of_ne, zero_smul]
      intro e
      apply hi
      have := congrArg (fun x => (finProdFinEquiv.symm x).1) e
      simpa using this
  simp only [hsingle, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.transpose_apply]

/-! ### Traces -/

include hF in
/-- The trace of `θ^s · e`. -/
theorem trVal_eq (s : ℕ) (e : FElt) :
    (trVal F s e : ZMod F.p) = Algebra.trace (ZMod F.p) F.K (θ ^ s * F.dec e) := by
  have := Fact.mk hF.prime
  rw [Algebra.trace_eq_matrix_trace (FqLA.powBasis hF), Matrix.trace, trVal,
    show max F.p 1 = F.p from max_eq_left hF.prime.one_lt.le, foldl_mod_cast,
    Nat.cast_zero, zero_add, list_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, FqLA.powBasis_apply]
  change _ = FqLA.coord hF _ t
  rw [show θ ^ s * F.dec e * θ ^ (t : ℕ) = F.dec (List.replicate (t + s) 0 ++ e) by
    rw [FqLA.dec_replicate_append, pow_add]; ring, FqLA.coord_dec hF]

/-- Contraction with the power basis: `Σ_s coord(w)_s Tr(θ^s W) = Tr(w W)`. -/
theorem sum_coord_trace (w W : F.K) :
    ∑ s : Fin F.deg, FqLA.coord hF w s * Algebra.trace (ZMod F.p) F.K (θ ^ (s : ℕ) * W) =
      Algebra.trace (ZMod F.p) F.K (w * W) := by
  conv_rhs => rw [← (FqLA.powBasis hF).sum_equivFun w]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, map_smul, FqLA.powBasis_apply, smul_eq_mul]
  rfl

/-- A sum over flat indices is a double sum. -/
theorem sum_flat {n : ℕ} {M : Type*} [AddCommMonoid M] (G : Fin (n * F.deg) → M) :
    ∑ a, G a = ∑ k : Fin n, ∑ s : Fin F.deg, G (finProdFinEquiv (k, s)) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]

/-- **Contraction with a row of `rhoHom g`**: `Σ_y ρ(g)_{x y} Tr(θ^{s_y} W(k_y)) =
Σ_k Tr(g_{k_x k} θ^{s_x} W(k))`. -/
theorem sum_rhoHom_trace {n : ℕ} (g : GL (Fin n) F.K) (x : Fin (n * F.deg)) (W : Fin n → F.K) :
    ∑ y : Fin (n * F.deg), rhoHom hF n g x y *
        Algebra.trace (ZMod F.p) F.K (θ ^ (y.modNat : ℕ) * W y.divNat) =
      ∑ k : Fin n, Algebra.trace (ZMod F.p) F.K
        (g.val x.divNat k * θ ^ (x.modNat : ℕ) * W k) := by
  rw [sum_flat]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rhoHom_apply, FqLA.divNat_finProdFinEquiv, FqLA.modNat_finProdFinEquiv]
  rw [sum_coord_trace, mul_assoc]

end Sem

/-! ### Coordinates in `Z = V₁ ⊗ V₂ ⊗ V₃` -/

/-- The dimensions of the listed argument spaces of the initial call. -/
def dimsOf (F : FieldPres) (n₁ n₂ n₃ : ℕ) : List ℕ := [n₁ * F.deg, n₂ * F.deg, n₃ * F.deg]

/-- The dimension function of the initial call. -/
abbrev dOf (F : FieldPres) (n₁ n₂ n₃ : ℕ) : ℕ → ℕ := fun i => (dimsOf F n₁ n₂ n₃).getD i 0

/-- The dimension of `Z`. -/
abbrev DZ (F : FieldPres) (n₁ n₂ n₃ : ℕ) : ℕ := shapeDim (dOf F n₁ n₂ n₃) rootShape

/-- The index of a triple of indices in a tensor module with one component of three factors,
as laid out by `shapeMat` (Kronecker products over `finProdFinEquiv`, one block of `blockSum`). -/
def idxG (d : ℕ → ℕ) (x : Fin (d 0) × Fin (d 1) × Fin (d 2)) : Fin (shapeDim d rootShape) :=
  Fin.castAdd 0 (finProdFinEquiv (x.1, finProdFinEquiv (x.2.1, finProdFinEquiv (x.2.2,
    (0 : Fin 1)))))

theorem idxG_val (d : ℕ → ℕ) (x : Fin (d 0) × Fin (d 1) × Fin (d 2)) :
    (idxG d x : ℕ) = x.2.2 + d 2 * x.2.1 + d 1 * d 2 * x.1 := by
  have : (idxG d x : ℕ) = (finProdFinEquiv (x.1, finProdFinEquiv (x.2.1,
      finProdFinEquiv (x.2.2, (0 : Fin 1)))) : ℕ) := rfl
  rw [this, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  simp only [Fin.val_zero, zero_add, one_mul]
  ring

theorem idxG_injective (d : ℕ → ℕ) : Function.Injective (idxG d) := by
  intro x y h
  have h1 := (Fin.castAdd_injective _ _) h
  obtain ⟨e1, h2⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective h1)
  obtain ⟨e2, h3⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective h2)
  obtain ⟨e3, -⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective h3)
  exact Prod.ext e1 (Prod.ext e2 e3)

theorem blockSum_castAdd {K : Type*} [CommRing K] {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (i j : Fin a) :
    blockSum A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [blockSum, Matrix.reindex_apply]

theorem kron_apply {K : Type*} [CommRing K] {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (i k : Fin a) (j l : Fin b) :
    kron A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) = A i k * B j l := by
  simp [kron, Matrix.reindex_apply]

/-- The action of a tensor module with one component of three plain factors, in coordinates. -/
theorem shapeMat_root (p : ℕ) (d : ℕ → ℕ) {K : Type*} [CommRing K]
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (x y : Fin (d 0) × Fin (d 1) × Fin (d 2)) :
    shapeMat p d M rootShape (idxG d x) (idxG d y) =
      M 0 x.1 y.1 * (M 1 x.2.1 y.2.1 * M 2 x.2.2 y.2.2) := by
  have e := blockSum_castAdd (kron (factorMat p d M ⟨0, false, 0⟩)
      (kron (factorMat p d M ⟨1, false, 0⟩)
        (kron (factorMat p d M ⟨2, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))))
    (1 : Matrix (Fin 0) (Fin 0) K)
    (finProdFinEquiv (x.1, finProdFinEquiv (x.2.1, finProdFinEquiv (x.2.2, (0 : Fin 1)))))
    (finProdFinEquiv (y.1, finProdFinEquiv (y.2.1, finProdFinEquiv (y.2.2, (0 : Fin 1)))))
  rw [kron_apply, kron_apply, kron_apply] at e
  exact e.trans (by simp [factorMat])

/-- The coordinates of `Z = V₁ ⊗ V₂ ⊗ V₃` of the initial call as triples of flat indices. -/
noncomputable def eι (F : FieldPres) (n₁ n₂ n₃ : ℕ) :
    Fin (n₁ * F.deg) × Fin (n₂ * F.deg) × Fin (n₃ * F.deg) ≃ Fin (DZ F n₁ n₂ n₃) :=
  Equiv.ofBijective (idxG (dOf F n₁ n₂ n₃)) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨idxG_injective _, by
      simp only [Fintype.card_prod, Fintype.card_fin]
      change _ = n₁ * F.deg * (n₂ * F.deg * (n₃ * F.deg * 1)) + 0
      ring⟩

theorem eι_apply (F : FieldPres) (n₁ n₂ n₃ : ℕ)
    (x : Fin (n₁ * F.deg) × Fin (n₂ * F.deg) × Fin (n₃ * F.deg)) :
    eι F n₁ n₂ n₃ x = idxG (dOf F n₁ n₂ n₃) x := rfl

section Coord

variable {F : FieldPres} (hF : F.Valid) {n₁ n₂ n₃ : ℕ}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-- The coordinate of the trace form `T̂` at the flat indices `(a, b, c)`:
`T̂(θ^{s_a} e_{k_a}^*, θ^{s_b} e_{k_b}^*, θ^{s_c} e_{k_c}^*)`. -/
noncomputable def crdF (T : Arr3 F.K n₁ n₂ n₃) (a : Fin (n₁ * F.deg)) (b : Fin (n₂ * F.deg))
    (c : Fin (n₃ * F.deg)) : ZMod F.p :=
  Algebra.trace (ZMod F.p) F.K
    (θ ^ ((a.modNat : ℕ) + b.modNat + c.modNat) * T a.divNat b.divNat c.divNat)

/-- **The coordinates of the trace form** `T̂` in `Z = V₁ ⊗ V₂ ⊗ V₃`. -/
noncomputable def crd (T : Arr3 F.K n₁ n₂ n₃) : Fin (DZ F n₁ n₂ n₃) → ZMod F.p := fun i =>
  crdF T ((eι F n₁ n₂ n₃).symm i).1 ((eι F n₁ n₂ n₃).symm i).2.1 ((eι F n₁ n₂ n₃).symm i).2.2

/-- The action matrices of `g` on the three listed argument spaces. -/
noncomputable def repFun (g : Gam F.K n₁ n₂ n₃) :
    (i : ℕ) → Matrix (Fin (dOf F n₁ n₂ n₃ i)) (Fin (dOf F n₁ n₂ n₃ i)) (ZMod F.p)
  | 0 => rhoHom hF n₁ g.1
  | 1 => rhoHom hF n₂ g.2.1
  | 2 => rhoHom hF n₃ g.2.2
  | _ + 3 => 1

/-- **Equivariance of the trace coordinates** (`tensor:the-initial-comparison`): the action of `g` on `Z` maps
`crd T` to `crd (g • T)`. -/
theorem crd_smul (g : Gam F.K n₁ n₂ n₃) (T : Arr3 F.K n₁ n₂ n₃) :
    shapeMat F.p (dOf F n₁ n₂ n₃) (repFun hF g) rootShape *ᵥ crd T = crd (g • T) := by
  funext i
  obtain ⟨x, rfl⟩ := (eι F n₁ n₂ n₃).surjective i
  rw [Matrix.mulVec, dotProduct, ← (eι F n₁ n₂ n₃).sum_comp]
  simp only [eι_apply, crd]
  simp only [← eι_apply, Equiv.symm_apply_apply]
  have hM : ∀ y, shapeMat F.p (dOf F n₁ n₂ n₃) (repFun hF g) rootShape (eι F n₁ n₂ n₃ x)
      (eι F n₁ n₂ n₃ y) = repFun hF g 0 x.1 y.1 * (repFun hF g 1 x.2.1 y.2.1 *
        repFun hF g 2 x.2.2 y.2.2) := fun y => by
    rw [eι_apply, eι_apply]
    exact shapeMat_root F.p (dOf F n₁ n₂ n₃) (repFun hF g) x y
  simp only [hM]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  -- the innermost contraction (third argument)
  have h3 : ∀ (y₁ : Fin (n₁ * F.deg)) (y₂ : Fin (n₂ * F.deg)),
      ∑ y₃ : Fin (n₃ * F.deg), repFun hF g 0 x.1 y₁ * (repFun hF g 1 x.2.1 y₂ *
        repFun hF g 2 x.2.2 y₃) * crdF T y₁ y₂ y₃ =
      repFun hF g 0 x.1 y₁ * (repFun hF g 1 x.2.1 y₂ * ∑ k₃ : Fin n₃,
        Algebra.trace (ZMod F.p) F.K (g.2.2.val x.2.2.divNat k₃ * θ ^ (x.2.2.modNat : ℕ) *
          (θ ^ ((y₁.modNat : ℕ) + y₂.modNat) * T y₁.divNat y₂.divNat k₃))) := by
    intro y₁ y₂
    rw [← sum_rhoHom_trace hF g.2.2 x.2.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₃ _ => ?_
    simp only [crdF, repFun]
    rw [show θ ^ ((y₁.modNat : ℕ) + y₂.modNat + y₃.modNat) * T y₁.divNat y₂.divNat y₃.divNat =
      θ ^ (y₃.modNat : ℕ) * (θ ^ ((y₁.modNat : ℕ) + y₂.modNat) * T y₁.divNat y₂.divNat y₃.divNat)
      by rw [pow_add]; ring]
    ring
  simp only [h3]
  -- the second argument
  have h2 : ∀ y₁ : Fin (n₁ * F.deg),
      ∑ y₂ : Fin (n₂ * F.deg), repFun hF g 0 x.1 y₁ * (repFun hF g 1 x.2.1 y₂ * ∑ k₃ : Fin n₃,
        Algebra.trace (ZMod F.p) F.K (g.2.2.val x.2.2.divNat k₃ * θ ^ (x.2.2.modNat : ℕ) *
          (θ ^ ((y₁.modNat : ℕ) + y₂.modNat) * T y₁.divNat y₂.divNat k₃))) =
      repFun hF g 0 x.1 y₁ * ∑ k₃ : Fin n₃, ∑ k₂ : Fin n₂,
        Algebra.trace (ZMod F.p) F.K (g.2.1.val x.2.1.divNat k₂ * θ ^ (x.2.1.modNat : ℕ) *
          (g.2.2.val x.2.2.divNat k₃ * θ ^ (x.2.2.modNat : ℕ) *
            (θ ^ (y₁.modNat : ℕ) * T y₁.divNat k₂ k₃))) := by
    intro y₁
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    rw [← sum_rhoHom_trace hF g.2.1 x.2.1]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    simp only [repFun]
    congr 1
    congr 1
    rw [pow_add]; ring
  simp only [h2]
  -- the first argument
  rw [show (∑ y₁ : Fin (n₁ * F.deg), repFun hF g 0 x.1 y₁ * ∑ k₃ : Fin n₃, ∑ k₂ : Fin n₂,
        Algebra.trace (ZMod F.p) F.K (g.2.1.val x.2.1.divNat k₂ * θ ^ (x.2.1.modNat : ℕ) *
          (g.2.2.val x.2.2.divNat k₃ * θ ^ (x.2.2.modNat : ℕ) *
            (θ ^ (y₁.modNat : ℕ) * T y₁.divNat k₂ k₃)))) =
      ∑ k₃ : Fin n₃, ∑ k₂ : Fin n₂, ∑ k₁ : Fin n₁,
        Algebra.trace (ZMod F.p) F.K (g.1.val x.1.divNat k₁ * θ ^ (x.1.modNat : ℕ) *
          (g.2.1.val x.2.1.divNat k₂ * θ ^ (x.2.1.modNat : ℕ) *
            (g.2.2.val x.2.2.divNat k₃ * θ ^ (x.2.2.modNat : ℕ) * T k₁ k₂ k₃))) by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← sum_rhoHom_trace hF g.1 x.1]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    simp only [repFun]
    congr 1
    congr 1
    ring]
  -- the result
  simp only [crdF, gam_smul_def, gamAct, tensorAct, Finset.mul_sum, map_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
    Finset.sum_congr rfl fun k₃ _ => ?_
  congr 1
  rw [pow_add, pow_add]
  ring

include hF in
/-- **The trace coordinates determine the tensor** (the trace pairing is nondegenerate). -/
theorem crd_injective : Function.Injective (crd (F := F) (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) := by
  intro T T' h
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  let _ : Fintype F.K := Fintype.ofEquiv _ (FqLA.coord hF).symm.toEquiv
  have hf : 0 < F.deg := hF.deg_pos
  funext k₁ k₂ k₃
  have key : ∀ s : Fin F.deg,
      Algebra.trace (ZMod F.p) F.K (θ ^ (s : ℕ) * (T k₁ k₂ k₃ - T' k₁ k₂ k₃)) = 0 := by
    intro s
    have e := congrFun h (eι F n₁ n₂ n₃ (finProdFinEquiv (k₁, s),
      finProdFinEquiv (k₂, ⟨0, hf⟩), finProdFinEquiv (k₃, ⟨0, hf⟩)))
    simp only [crd, crdF, Equiv.symm_apply_apply, FqLA.divNat_finProdFinEquiv,
      FqLA.modNat_finProdFinEquiv, add_zero] at e
    rw [mul_sub, map_sub, e, sub_self]
  by_contra hne
  refine sub_ne_zero.2 hne ((traceForm_nondegenerate (ZMod F.p) F.K).1 _ fun y => ?_)
  rw [Algebra.traceForm_apply, mul_comm, ← sum_coord_trace hF]
  exact Finset.sum_eq_zero fun s _ => by rw [key s, mul_zero]

end Coord

/-! ### The coordinate list -/

/-- The coordinates of the trace form of the array `T`, as a list over `F_p` of length
`dim Z`: entry `a (d₂ d₃) + b d₃ + c` is `Tr(θ^{s_a + s_b + s_c} T_{k_a k_b k_c})`. -/
def xList (F : FieldPres) (n₁ n₂ n₃ : ℕ) (T : List (List FVec)) : FVec :=
  (List.range (n₁ * F.deg * (n₂ * F.deg * (n₃ * F.deg * 1)) + 0)).map fun i =>
    [trVal F (i / (n₂ * F.deg * (n₃ * F.deg)) % F.deg +
        i % (n₂ * F.deg * (n₃ * F.deg)) / (n₃ * F.deg) % F.deg +
        i % (n₂ * F.deg * (n₃ * F.deg)) % (n₃ * F.deg) % F.deg)
      (((T.getD (i / (n₂ * F.deg * (n₃ * F.deg)) / F.deg) []).getD
        (i % (n₂ * F.deg * (n₃ * F.deg)) / (n₃ * F.deg) / F.deg) []).getD
        (i % (n₂ * F.deg * (n₃ * F.deg)) % (n₃ * F.deg) / F.deg) [])]

section XList

variable {F : FieldPres} (hF : F.Valid) {n₁ n₂ n₃ : ℕ}

theorem trVal_lt (s : ℕ) (e : FElt) (hp : 0 < F.p) : trVal F s e < F.p := by
  unfold trVal
  rw [show max F.p 1 = F.p from max_eq_left hp]
  have key : ∀ (l : List ℕ) (init : ℕ), init < F.p →
      l.foldl (fun acc t => (acc + (FqLA.red F (List.replicate (t + s) 0 ++ e)).getD t 0) % F.p)
        init < F.p := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons j l ih => intro init _; exact ih _ (Nat.mod_lt _ hp)
  exact key _ 0 hp

include hF in
/-- **The coordinate list decodes to the trace coordinates.** -/
theorem decVec_xList (T : List (List FVec)) :
    decVec (decFp F.p) (DZ F n₁ n₂ n₃) (xList F n₁ n₂ n₃ T) =
      crd (decArr3 F.dec n₁ n₂ n₃ T) := by
  funext i
  obtain ⟨x, rfl⟩ := (eι F n₁ n₂ n₃).surjective i
  have hv := idxG_val (dOf F n₁ n₂ n₃) x
  rw [← eι_apply] at hv
  change (eι F n₁ n₂ n₃ x : ℕ) = (x.2.2 : ℕ) + n₃ * F.deg * x.2.1 + n₂ * F.deg * (n₃ * F.deg) * x.1
    at hv
  have h3 : (x.2.2 : ℕ) < n₃ * F.deg := x.2.2.2
  have h2 : (x.2.1 : ℕ) < n₂ * F.deg := x.2.1.2
  have hlt : (x.2.2 : ℕ) + n₃ * F.deg * x.2.1 < n₂ * F.deg * (n₃ * F.deg) := by nlinarith
  have hdiv : (eι F n₁ n₂ n₃ x : ℕ) / (n₂ * F.deg * (n₃ * F.deg)) = x.1 := by
    rw [hv, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
  have hmod : (eι F n₁ n₂ n₃ x : ℕ) % (n₂ * F.deg * (n₃ * F.deg)) =
      (x.2.2 : ℕ) + n₃ * F.deg * x.2.1 := by
    rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hdiv2 : ((x.2.2 : ℕ) + n₃ * F.deg * x.2.1) / (n₃ * F.deg) = x.2.1 := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h3, zero_add]
  have hmod2 : ((x.2.2 : ℕ) + n₃ * F.deg * x.2.1) % (n₃ * F.deg) = x.2.2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  have hbd : (eι F n₁ n₂ n₃ x : ℕ) < n₁ * F.deg * (n₂ * F.deg * (n₃ * F.deg * 1)) + 0 :=
    (eι F n₁ n₂ n₃ x).2
  simp only [decVec, xList]
  rw [List.getD_eq_getElem _ _ (by simpa using hbd), List.getElem_map, List.getElem_range]
  simp only [decFp, List.headD_cons]
  rw [hdiv, hmod, hdiv2, hmod2, trVal_eq hF]
  simp only [crd, crdF, Equiv.symm_apply_apply, decArr3]
  rfl

end XList

end GroupIso.ThreeTensor.TTI
