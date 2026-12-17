import GroupIso.Classical.GLTensor
import GroupIso.Classical.P6bDerTr.WeightInterp
import GroupIso.Classical.P6bDerTr.OrthFrame
import GroupIso.Classical.P6bDerTr.UnitFrame
import Mathlib.FieldTheory.Finite.Basic

/-!
# Derived and full enveloping algebras: the steps

The steps of the proof of `family:derived-transfer` (`family:finite-field-tools`):

* `envFp_mul_mem`, `envFp_eq_of_gen` (proved): the prime-field enveloping algebra is closed under
  products, so if `L ≤ H ⊔ T` and `ρ(T)` lies in the prime-field enveloping algebra of `H`, the
  enveloping algebras of `H ≤ L` coincide ("the full groups are their special subgroups times
  these tori", `family:derived-transfer`).
* `weight_interpolation` (`family:derived-transfer`; proved, `P6bDerTr/WeightInterp.lean`): if a group
  `T` acts diagonally on a basis by characters `χ_w : T → K^×`, and restriction to `S ≤ T` is
  injective on the Frobenius conjugates `χ_w^{p^a}` of these characters, then
  `ρ(T) ⊆ Span_{F_p} ρ(S)`.
* `diagHom`, `torusHom P` (`λ ↦ P diag(λ) P⁻¹`), `glTensorRep_diagHom` (proved): the tensor
  module is a sum of weight spaces for the diagonal torus, with monomial weights of support at
  most the degree.
* `torus_mem_envFp` (proved from the two previous steps): if every `λ` in a torus `L` agrees on
  any `2r` coordinates with an element of `L ∩ D`, then `ρ(P diag(λ) P⁻¹)` lies in the prime-field
  enveloping algebra of `D` (`family:derived-transfer`: "a difference of two length-`r` weights has
  support at most `2r`").
* The tori, all proved: the diagonal torus of `GL` (`gl_le_sl_sup_torus`); the norm-one torus of
  `U` in an orthonormal basis (`unitary_frame`, `P6bDerTr/UnitFrame.lean`); the diagonal sign group
  of `O` in an orthogonal basis with both square classes occurring more than `2r` times
  (`orthogonal_frame`, `P6bDerTr/OrthFrame.lean`; `signTorus_mem_omega` and
  `oG_le_omega_sup_signTorus` by reflections, `P6bDerTr/Reflections.lean`; `signTorus_mem_oG` and
  the free-coordinate count).
-/

namespace GroupIso.Classical

open Matrix

/-! ## Prime-field enveloping algebras -/

section EnvFp

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- The prime-field enveloping algebra is closed under products. -/
theorem envFp_mul_mem (ρ : Representation k G W) {a b : Module.End k W} (ha : a ∈ envFp ρ)
    (hb : b ∈ envFp ρ) : a * b ∈ envFp ρ := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    induction hb using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨g * h, map_mul ρ g h⟩
    | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact AddSubgroup.add_mem _ hy hz
    | neg y _ hy => rw [mul_neg]; exact AddSubgroup.neg_mem _ hy
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [neg_mul]; exact AddSubgroup.neg_mem _ hx

/-- **The full group is the special subgroup times the torus** (`family:derived-transfer`): if `H ≤ L ≤ H ⊔ T`
and `ρ(T)` lies in the prime-field enveloping algebra of `H`, the enveloping algebras of `H` and
`L` coincide. -/
theorem envFp_eq_of_gen (ρ : Representation k G W) (H L T : Subgroup G) (hHL : H ≤ L)
    (hL : L ≤ H ⊔ T) (hT : ∀ t ∈ T, ρ t ∈ envFp (ρ.comp H.subtype)) :
    envFp (ρ.comp H.subtype) = envFp (ρ.comp L.subtype) := by
  apply le_antisymm
  · exact AddSubgroup.closure_mono (by rintro _ ⟨h, rfl⟩; exact ⟨⟨h, hHL h.2⟩, rfl⟩)
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨l, rfl⟩
    have hl : (l : G) ∈ Subgroup.closure ((H : Set G) ∪ T) := by
      rw [← Subgroup.sup_eq_closure]; exact hL l.2
    have key : ∀ x (hx : x ∈ Subgroup.closure ((H : Set G) ∪ T)),
        ρ x ∈ envFp (ρ.comp H.subtype) ∧ ρ x⁻¹ ∈ envFp (ρ.comp H.subtype) := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with hy | hy
        · exact ⟨AddSubgroup.subset_closure ⟨⟨y, hy⟩, rfl⟩,
            AddSubgroup.subset_closure ⟨⟨y⁻¹, H.inv_mem hy⟩, rfl⟩⟩
        · exact ⟨hT y hy, hT _ (T.inv_mem hy)⟩
      | one =>
        have : ρ 1 ∈ envFp (ρ.comp H.subtype) := AddSubgroup.subset_closure ⟨1, rfl⟩
        exact ⟨this, by rwa [inv_one]⟩
      | mul y z _ _ hy hz =>
        exact ⟨by rw [map_mul]; exact envFp_mul_mem _ hy.1 hz.1,
          by rw [_root_.mul_inv_rev, map_mul]; exact envFp_mul_mem _ hz.2 hy.2⟩
      | inv y _ hy => exact ⟨hy.2, by rw [inv_inv]; exact hy.1⟩
    exact (key _ hl).1

theorem envFp_comp_top (ρ : Representation k G W) :
    envFp (ρ.comp (⊤ : Subgroup G).subtype) = envFp ρ := by
  unfold envFp
  congr 1
  ext x
  exact ⟨fun ⟨g, h⟩ => ⟨g.1, h⟩, fun ⟨g, h⟩ => ⟨⟨g, trivial⟩, h⟩⟩

end EnvFp

/-! ## Weight interpolation -/

/-- **Weight interpolation and linear descent** (`family:derived-transfer`). Let `K` be a finite field
of characteristic `p`, `M` a `K`-space with a finite basis `b`, and `ρ` a representation of a group
`T` acting diagonally on `b` by characters `χ_w : T → K^×`. Let `S ≤ T`. If restriction to `S` is
injective on the characters `χ_w^{p^a}` (the characters of `T` on `F̄_p ⊗_{F_p} M`), then every
`ρ(t)` lies in the prime-field span of `ρ(S)`.

Proved (`P6bDerTr.weight_interp`) in the dual form of the paper's argument, which avoids `F̄_p`
and the assumption `p ∤ |S|`: an `F_p`-linear functional on the diagonal operators is
`Σ_w Tr(c_w x_w)` (the trace form of `K/F_p` is nondegenerate); if it vanishes on `ρ(S)`, then
Dedekind's independence of the distinct characters `χ_w^{p^a}|_S` shows that it vanishes on `ρ(t)`,
and linear descent puts `ρ(t)` in `Span_{F_p} ρ(S)`. -/
theorem weight_interpolation {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {M : Type} [AddCommGroup M] [Module K M] {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    {T : Type} [Group T] (ρ : Representation K T M) (S : Subgroup T) (χ : ι → T →* Kˣ)
    (hχ : ∀ w t, ρ t (b w) = (χ w t : K) • b w)
    (hinj : ∀ w w' (a a' : ℕ), (∀ s ∈ S, (χ w s : K) ^ p ^ a = (χ w' s : K) ^ p ^ a') →
      ∀ t, (χ w t : K) ^ p ^ a = (χ w' t : K) ^ p ^ a') :
    ∀ t, ρ t ∈ envFp (ρ.comp S.subtype) :=
  P6bDerTr.weight_interp b ρ S χ hχ hinj

/-! ## Tori -/

section Tori

variable {K : Type} [Field K]

/-- The diagonal matrices `diag(λ)`, as a homomorphism `(K^×)^n → GL(n, K)`. -/
def diagHom (n : ℕ) : (Fin n → Kˣ) →* GL (Fin n) K where
  toFun l := ⟨diagonal fun i => (l i : K), diagonal fun i => ((l i)⁻¹ : Kˣ),
    by rw [diagonal_mul_diagonal]; simp, by rw [diagonal_mul_diagonal]; simp⟩
  map_one' := by ext : 1; simp
  map_mul' a b := by ext : 1; simp [diagonal_mul_diagonal]

theorem diagHom_coe {n : ℕ} (l : Fin n → Kˣ) :
    ((diagHom n l : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = diagonal fun i => (l i : K) :=
  rfl

theorem det_diagHom {n : ℕ} (l : Fin n → Kˣ) :
    Matrix.GeneralLinearGroup.det (diagHom n l) = ∏ i, l i := by
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, diagHom_coe, Matrix.det_diagonal]

/-- The conjugated torus `λ ↦ P diag(λ) P⁻¹`. -/
def torusHom {n : ℕ} (P : GL (Fin n) K) : (Fin n → Kˣ) →* GL (Fin n) K :=
  (MulAut.conj P).toMonoidHom.comp (diagHom n)

theorem torusHom_apply {n : ℕ} (P : GL (Fin n) K) (l : Fin n → Kˣ) :
    torusHom P l = P * diagHom n l * P⁻¹ := rfl

theorem det_torusHom {n : ℕ} (P : GL (Fin n) K) (l : Fin n → Kˣ) :
    Matrix.GeneralLinearGroup.det (torusHom P l) = ∏ i, l i := by
  rw [torusHom_apply, map_mul, map_mul, det_diagHom, map_inv, mul_comm, ← mul_assoc,
    inv_mul_cancel, one_mul]

/-- `∏_s update f i (f i * a) = a ∏_s f` for `i ∈ s`, in a commutative group. -/
theorem prod_update_mul {ι M : Type*} [DecidableEq ι] [CommGroup M] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (f : ι → M) (a : M) :
    ∏ x ∈ s, Function.update f i (f i * a) x = a * ∏ x ∈ s, f x := by
  rw [Finset.prod_update_of_mem hi, ← Finset.mul_prod_erase s f hi, Finset.sdiff_singleton_eq_erase,
    mul_comm (f i) a, mul_assoc]

end Tori

section Weights

variable (p : ℕ) (n : ℕ)

/-- The exponent vector of the weight of the coordinate vector `e_w` of a component, for the
diagonal torus: a factor `V^{[t]}` contributes `p^t` at its index, a dual factor `-p^t`. -/
def compWeight : (c : Component) → Fin (compDim (fun _ => n) c) → Fin n → ℤ
  | [] => fun _ => 0
  | f :: c => fun w =>
      Pi.single (finProdFinEquiv.symm w).1 ((if f.dual then -1 else 1) * ((p ^ f.twist : ℕ) : ℤ)) +
        compWeight c (finProdFinEquiv.symm w).2

/-- The exponent vector of the weight of `e_w` in a tensor module. -/
def shapeWeight : (Z : TensorShape) → Fin (shapeDim (fun _ => n) Z) → Fin n → ℤ
  | [] => fun _ => 0
  | c :: Z => fun w => Sum.elim (compWeight p n c) (shapeWeight Z) (finSumFinEquiv.symm w)

theorem card_support_compWeight (c : Component) (w : Fin (compDim (fun _ => n) c)) :
    (Finset.univ.filter fun i => compWeight p n c w i ≠ 0).card ≤ c.length := by
  classical
  induction c with
  | nil => simp [compWeight]
  | cons f c ih =>
    set iw := finProdFinEquiv.symm w
    have hsub : (Finset.univ.filter fun i => compWeight p n (f :: c) w i ≠ 0) ⊆
        insert iw.1 (Finset.univ.filter fun i => compWeight p n c iw.2 i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
      by_cases h : i = iw.1
      · exact Or.inl h
      · right
        simpa [compWeight, iw, Pi.single_apply, h] using hi
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ c.length + 1 := Nat.add_le_add_right (ih _) 1
      _ = (f :: c).length := rfl

theorem card_support_shapeWeight (Z : TensorShape) (w : Fin (shapeDim (fun _ => n) Z)) :
    (Finset.univ.filter fun i => shapeWeight p n Z w i ≠ 0).card ≤ Z.degree := by
  classical
  induction Z with
  | nil => simp [shapeWeight]
  | cons c Z ih =>
    change (Finset.univ.filter fun i => Sum.elim (compWeight p n c) (shapeWeight p n Z)
      (finSumFinEquiv.symm (w : Fin (compDim (fun _ => n) c + shapeDim (fun _ => n) Z))) i ≠
        0).card ≤ _
    have key : ∀ x : Fin (compDim (fun _ => n) c) ⊕ Fin (shapeDim (fun _ => n) Z),
        (Finset.univ.filter fun i => Sum.elim (compWeight p n c) (shapeWeight p n Z) x i ≠
          0).card ≤ TensorShape.degree (c :: Z) := by
      rintro (u | u)
      · rw [Sum.elim_inl]
        exact (card_support_compWeight p n c u).trans
          (TensorShape.length_le_degree (List.mem_cons_self))
      · rw [Sum.elim_inr]
        refine (ih u).trans ?_
        simp only [TensorShape.degree, List.map_cons, List.foldr_cons]
        exact le_max_right _ _
    exact key _

variable {K : Type} [Field K] [Fact p.Prime] [CharP K p]

theorem diag_inv {m : ℕ} (a : Fin m → Kˣ) :
    (diagonal fun i => (a i : K))⁻¹ = diagonal fun i => (((a i)⁻¹ : Kˣ) : K) :=
  Matrix.inv_eq_left_inv (by rw [diagonal_mul_diagonal]; simp)

theorem prod_zpow_single {G : Type*} [CommGroup G] (l : Fin n → G) (i : Fin n) (e : ℤ) :
    ∏ j, l j ^ (Pi.single i e : Fin n → ℤ) j = l i ^ e := by
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
    (by simp), Pi.single_eq_same]

omit [CharP K p] in
theorem compMat_diag (l : Fin n → Kˣ) (c : Component) :
    compMat p (fun _ => n) (fun _ => diagonal fun i => (l i : K)) c =
      diagonal fun w => ((∏ i, l i ^ compWeight p n c w i : Kˣ) : K) := by
  classical
  induction c with
  | nil =>
    show (1 : Matrix (Fin 1) (Fin 1) K) = _
    rw [← Matrix.diagonal_one]
    congr 1
    funext w
    simp [compWeight]
  | cons f c ih =>
    show kron (factorMat p (fun _ => n) (fun _ => diagonal fun i => (l i : K)) f)
      (compMat p (fun _ => n) (fun _ => diagonal fun i => (l i : K)) c) = _
    have h0 : (0 : K) ^ p ^ f.twist = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    have hT : (diagonal fun i => (l i : K)).map (· ^ p ^ f.twist) =
        diagonal fun i => (((l i ^ p ^ f.twist : Kˣ)) : K) := by
      rw [Matrix.diagonal_map (f := fun x : K => x ^ p ^ f.twist) h0]
      simp
    have hf : factorMat p (fun _ => n) (fun _ => diagonal fun i => (l i : K)) f =
        diagonal fun i => (((l i ^ ((if f.dual then -1 else 1) * ((p ^ f.twist : ℕ) : ℤ)) : Kˣ)) :
          K) := by
      unfold factorMat
      simp only [hT]
      split
      · rename_i hd
        rw [diag_inv, diagonal_transpose]
        congr 1
        funext i
        rw [neg_one_mul, zpow_neg, zpow_natCast]
      · rename_i hd
        congr 1
        funext i
        rw [one_mul, zpow_natCast]
    rw [hf, ih, kron, Matrix.diagonal_kronecker_diagonal, Matrix.reindex_apply,
      Matrix.submatrix_diagonal_equiv]
    congr 1
    funext w
    rw [Function.comp_apply, show compWeight p n (f :: c) w =
      Pi.single (finProdFinEquiv.symm w).1 ((if f.dual then -1 else 1) * ((p ^ f.twist : ℕ) : ℤ)) +
        compWeight p n c (finProdFinEquiv.symm w).2 from rfl]
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, prod_zpow_single, Units.val_mul]

omit [CharP K p] in
theorem shapeMat_diag (l : Fin n → Kˣ) (Z : TensorShape) :
    shapeMat p (fun _ => n) (fun _ => diagonal fun i => (l i : K)) Z =
      diagonal fun w => ((∏ i, l i ^ shapeWeight p n Z w i : Kˣ) : K) := by
  classical
  induction Z with
  | nil =>
    show (1 : Matrix (Fin 0) (Fin 0) K) = _
    ext i; exact i.elim0
  | cons c Z ih =>
    show blockSum (compMat p (fun _ => n) (fun _ => diagonal fun i => (l i : K)) c)
      (shapeMat p (fun _ => n) (fun _ => diagonal fun i => (l i : K)) Z) = _
    rw [ih, compMat_diag, blockSum, Matrix.fromBlocks_diagonal, Matrix.reindex_apply,
      Matrix.submatrix_diagonal_equiv]
    congr 1
    funext w
    simp only [Function.comp_apply, shapeWeight]
    rcases finSumFinEquiv.symm w with u | u <;> rfl

/-- **Tensor weights of the diagonal torus** (`family:derived-transfer`). For `F = K`, the diagonal
matrix `diag(λ)` acts on the coordinate vector `e_w` of the tensor module of shape `Z` by a
monomial `∏_{i ∈ A} λ_i^{m_i}` with `|A| ≤ deg Z`: factor matrices of `diag(λ)` (twisted, or
inverse-transposed for duals) are diagonal with entries `λ_i^{±p^a}`, and Kronecker products and
block sums of diagonal matrices are diagonal. -/
theorem glTensorRep_diagHom (Z : TensorShape) (w : Fin (shapeDim (fun _ => n) Z)) :
    ∃ A : Finset (Fin n), A.card ≤ Z.degree ∧ ∃ m : Fin n → ℤ, ∀ l : Fin n → Kˣ,
      glTensorRep (K := K) (F := K) p n Z (diagHom n l) (Pi.single w 1) =
        ((∏ i ∈ A, l i ^ m i : Kˣ) : K) • Pi.single w 1 := by
  classical
  refine ⟨Finset.univ.filter fun i => shapeWeight p n Z w i ≠ 0,
    card_support_shapeWeight p n Z w, shapeWeight p n Z w, fun l => ?_⟩
  have hg : glToF (F := K) n (diagHom n l) = diagonal fun i => (l i : K) := by
    show ((diagHom n l : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (algebraMap K K) = _
    rw [diagHom_coe, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]
  have hprod : (∏ i ∈ Finset.univ.filter fun i => shapeWeight p n Z w i ≠ 0,
      l i ^ shapeWeight p n Z w i) = ∏ i, l i ^ shapeWeight p n Z w i :=
    Finset.prod_filter_of_ne fun i _ h h0 => h (by rw [h0, zpow_zero])
  show Matrix.toLin' (shapeMat p (fun _ => n) (fun _ => glToF (F := K) n (diagHom n l)) Z)
    (Pi.single w 1) = _
  rw [hg, shapeMat_diag, Matrix.toLin'_apply, Matrix.mulVec_single_one, hprod]
  ext j
  by_cases hj : j = w
  · subst hj; simp
  · simp [hj]

end Weights

section TorusEnv

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Torus elements lie in the enveloping algebra of the derived group** (`family:derived-transfer`).
Let `L` be a torus `{P diag(λ) P⁻¹ : λ ∈ L}` and `D` a subgroup of `GL(n, K)`. If every `λ ∈ L`
agrees on any `2r` coordinates with some `ν ∈ L` with `P diag(ν) P⁻¹ ∈ D`, then for a tensor module
of degree `≤ r` every torus element acts by an element of the prime-field enveloping algebra of
`D`: two weights of support `≤ r` that agree on `L ∩ D` agree on `L`. -/
theorem torus_mem_envFp {n r : ℕ} (Z : TensorShape) (hZ : Z.degree ≤ r) (P : GL (Fin n) K)
    (L : Subgroup (Fin n → Kˣ)) (D : Subgroup (GL (Fin n) K))
    (hfree : ∀ l ∈ L, ∀ B : Finset (Fin n), B.card ≤ 2 * r →
      ∃ ν ∈ L, torusHom P ν ∈ D ∧ ∀ i ∈ B, ν i = l i) :
    ∀ l ∈ L, glTensorRep (K := K) (F := K) p n Z (torusHom P l) ∈
      envFp ((glTensorRep (K := K) (F := K) p n Z).comp D.subtype) := by
  classical
  choose A hA m hm using glTensorRep_diagHom (K := K) p n Z
  set ρ := glTensorRep (K := K) (F := K) p n Z
  clear_value ρ
  let χ : Fin (shapeDim (fun _ => n) Z) → (L →* Kˣ) := fun w =>
    { toFun := fun l => ∏ i ∈ A w, (l : Fin n → Kˣ) i ^ m w i
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [Subgroup.coe_mul, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib] }
  have hPP : ρ P⁻¹ * ρ P = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hPP' : ρ P * ρ P⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let e : (Fin (shapeDim (fun _ => n) Z) → K) ≃ₗ[K] (Fin (shapeDim (fun _ => n) Z) → K) :=
    LinearEquiv.ofLinearMap (ρ P) (ρ P⁻¹) hPP' hPP
  let b := (Pi.basisFun K (Fin (shapeDim (fun _ => n) Z))).map e
  let ρ' : Representation K L _ := ρ.comp ((torusHom P).comp L.subtype)
  let S : Subgroup L := D.comap ((torusHom P).comp L.subtype)
  have hχ : ∀ w (l : L), ρ' l (b w) = (χ w l : K) • b w := by
    intro w l
    have hb : b w = ρ P (Pi.single w 1) := by
      simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]; rfl
    have hρ' : ρ' l = ρ P * ρ (diagHom n l) * ρ P⁻¹ := by
      simp only [ρ', MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        torusHom_apply, map_mul]
    rw [hb, hρ', mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (ρ P⁻¹),
      hPP, one_apply_eq_self, hm w, map_smul]
    rfl
  have hinj : ∀ w w' (a a' : ℕ), (∀ s ∈ S, (χ w s : K) ^ p ^ a = (χ w' s : K) ^ p ^ a') →
      ∀ t, (χ w t : K) ^ p ^ a = (χ w' t : K) ^ p ^ a' := by
    intro w w' a a' hS l
    obtain ⟨ν, hνL, hνD, hνl⟩ := hfree l.1 l.2 (A w ∪ A w') (by
      calc (A w ∪ A w').card ≤ (A w).card + (A w').card := Finset.card_union_le _ _
        _ ≤ 2 * r := by have := hA w; have := hA w'; omega)
    have hagree : ∀ w'' (hsub : A w'' ⊆ A w ∪ A w'),
        χ w'' l = χ w'' ⟨ν, hνL⟩ := fun w'' hsub => by
      show ∏ i ∈ A w'', (l : Fin n → Kˣ) i ^ m w'' i = ∏ i ∈ A w'', ν i ^ m w'' i
      exact Finset.prod_congr rfl fun i hi => by rw [hνl i (hsub hi)]
    rw [hagree w Finset.subset_union_left, hagree w' Finset.subset_union_right]
    exact hS ⟨ν, hνL⟩ hνD
  intro l hl
  have := weight_interpolation b ρ' S χ hχ hinj ⟨l, hl⟩
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨s, rfl⟩
  exact ⟨⟨_, s.2⟩, rfl⟩

end TorusEnv

/-! ## The general linear group -/

section GeneralLinear

variable {K : Type} [Field K]

/-- `GL(n, K) = SL_n(K) · T` for the diagonal torus `T` (`family:derived-transfer`), `n ≥ 1`. -/
theorem gl_le_sl_sup_torus {n : ℕ} (hn : 0 < n) :
    (⊤ : Subgroup (GL (Fin n) K)) ≤ slG K n ⊔ (⊤ : Subgroup (Fin n → Kˣ)).map (torusHom 1) := by
  classical
  intro g _
  set t := torusHom (1 : GL (Fin n) K) (Pi.mulSingle ⟨0, hn⟩ (Matrix.GeneralLinearGroup.det g))
  have ht : Matrix.GeneralLinearGroup.det t = Matrix.GeneralLinearGroup.det g := by
    rw [det_torusHom, Finset.prod_pi_mulSingle']
    simp
  have : g = (g * t⁻¹) * t := by group
  rw [this]
  refine Subgroup.mul_mem_sup (MonoidHom.mem_ker.2 ?_) ⟨_, trivial, rfl⟩
  rw [map_mul, map_inv, ht, mul_inv_cancel]

/-- The free-coordinate condition for the determinant-one diagonal torus: `2r < n`. -/
theorem sl_free {n r : ℕ} (hr : 2 * r < n) (l : Fin n → Kˣ) (B : Finset (Fin n))
    (hB : B.card ≤ 2 * r) :
    ∃ ν ∈ (⊤ : Subgroup (Fin n → Kˣ)), torusHom 1 ν ∈ slG K n ∧ ∀ i ∈ B, ν i = l i := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B)
    (t := Finset.univ) (by simp; omega)
  refine ⟨Function.update l j (l j * (∏ i, l i)⁻¹), trivial, MonoidHom.mem_ker.2 ?_,
    fun i hi => Function.update_of_ne (by rintro rfl; exact hj hi) _ _⟩
  rw [det_torusHom, prod_update_mul (Finset.mem_univ j), inv_mul_cancel]

end GeneralLinear

/-! ## The unitary group -/

section Unitary

variable {K : Type} [Field K]

/-- The norm-one diagonal torus `{λ : λ_i σ(λ_i) = 1}`. -/
def normTorus (σ : K ≃+* K) (n : ℕ) : Subgroup (Fin n → Kˣ) where
  carrier := {l | ∀ i, (l i : K) * σ (l i : K) = 1}
  one_mem' := fun i => by simp
  mul_mem' {a b} ha hb i := by
    simp only [Pi.mul_apply, Units.val_mul, map_mul]
    calc (a i : K) * b i * (σ (a i) * σ (b i)) = ((a i : K) * σ (a i)) * ((b i : K) * σ (b i)) := by
          ring
      _ = 1 := by rw [ha i, hb i, one_mul]
  inv_mem' {a} ha i := by
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
    rw [← mul_inv, ha i, inv_one]

/-- **An orthonormal basis for a Hermitian form** ([Taylor92, Ch. 10], `family:derived-and-full-groups`, `family:derived-transfer`): over
a finite field, a nondegenerate `σ`-Hermitian form has a basis `P` with `(P^σ)ᵀ H P = I`.

Proved (`P6bDerTr.unit_frame`, the argument of `family:unitary-coordinate-generators`): a nonzero Hermitian form has a
non-isotropic vector (otherwise `Tr(H(u, v)) = 0` for all `u, v`, and scaling `u` forces `H = 0`);
the orthonormal family is extended one vector at a time in the orthogonal complement, rescaled
using the surjectivity of the norm `K^× → K₀^×` of finite fields. -/
theorem unitary_frame [Fintype K] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hH : (ClForm.unitary σ H).Valid) :
    ∃ P : GL (Fin n) K, ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1 :=
  P6bDerTr.unit_frame σ H hH

theorem torusHom_mem_uG {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) {l : Fin n → Kˣ}
    (hl : l ∈ normTorus σ n) : torusHom P l ∈ uG σ H := by
  -- `H = (P⁻¹^σ)ᵀ P⁻¹`
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hQP : Qm * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hσ : ∀ X Y : Matrix (Fin n) (Fin n) K, (X * Y).map σ = X.map σ * Y.map σ := fun X Y =>
    Matrix.map_mul (f := (σ : K →+* K))
  have hHe : H = (Qm.map σ)ᵀ * Qm := by
    calc H = ((Pm * Qm).map σ)ᵀ * H * (Pm * Qm) := by
          rw [hPQ, Matrix.map_one _ (map_zero σ) (map_one σ)]; simp
      _ = (Qm.map σ)ᵀ * (((Pm.map σ)ᵀ * H * Pm) * Qm) := by
          rw [hσ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Qm.map σ)ᵀ * Qm := by rw [hP, Matrix.one_mul]
  set Dm := diagonal fun i => (l i : K)
  have hD : (Dm.map σ)ᵀ * Dm = 1 := by
    rw [Matrix.diagonal_map (map_zero σ), Matrix.diagonal_transpose, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Matrix.one_apply_eq]; rw [mul_comm]; exact hl i
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  show ((((P * diagHom n l * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ)ᵀ * H *
    ((P * diagHom n l * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = H
  simp only [Units.val_mul, diagHom_coe]
  rw [hσ, hσ, Matrix.transpose_mul, Matrix.transpose_mul, hHe]
  calc (Qm.map σ)ᵀ * ((Dm.map σ)ᵀ * (Pm.map σ)ᵀ) * ((Qm.map σ)ᵀ * Qm) * (Pm * Dm * Qm)
      = (Qm.map σ)ᵀ * (Dm.map σ)ᵀ * (((Qm * Pm).map σ)ᵀ) * ((Qm * Pm) * Dm * Qm) := by
        rw [hσ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (Qm.map σ)ᵀ * ((Dm.map σ)ᵀ * Dm) * Qm := by
        rw [hQP, Matrix.map_one _ (map_zero σ) (map_one σ)]; simp [Matrix.mul_assoc]
    _ = (Qm.map σ)ᵀ * Qm := by rw [hD, Matrix.mul_one]

theorem det_mem_norm_of_mem_uG {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hH : IsUnit H.det) {g : GL (Fin n) K} (hg : g ∈ uG σ H) :
    (Matrix.GeneralLinearGroup.det g : K) * σ (Matrix.GeneralLinearGroup.det g : K) = 1 := by
  have h := congrArg Matrix.det hg
  simp only [Matrix.det_mul, Matrix.det_transpose] at h
  have hmap : (((g : Matrix (Fin n) (Fin n) K)).map ((σ : K →+* K) : K → K)).det =
      σ (g : Matrix (Fin n) (Fin n) K).det :=
    (RingHom.map_det (σ : K →+* K) _).symm
  rw [hmap] at h
  have h' : (σ (g : Matrix (Fin n) (Fin n) K).det * (g : Matrix (Fin n) (Fin n) K).det - 1) *
      H.det = 0 := by rw [sub_mul, one_mul, mul_right_comm, h, sub_self]
  rcases mul_eq_zero.1 h' with h0 | h0
  · rw [Matrix.GeneralLinearGroup.val_det_apply, mul_comm]; exact sub_eq_zero.1 h0
  · exact absurd h0 hH.ne_zero

/-- `U = SU · T` for the norm-one torus in an orthonormal basis (`family:derived-transfer`), `n ≥ 1`. -/
theorem uG_le_suG_sup_torus {n : ℕ} (hn : 0 < n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hH : IsUnit H.det) (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) :
    uG σ H ≤ suG σ H ⊔ (normTorus σ n).map (torusHom P) := by
  classical
  intro g hg
  set dg := Matrix.GeneralLinearGroup.det g
  set l0 : Fin n → Kˣ := Pi.mulSingle ⟨0, hn⟩ dg
  have hl0 : l0 ∈ normTorus σ n := fun i => by
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp only [l0, Pi.mulSingle_eq_same]; exact det_mem_norm_of_mem_uG σ H hH hg
    · simp [l0, Pi.mulSingle_eq_of_ne hi]
  set t := torusHom P l0
  have ht : Matrix.GeneralLinearGroup.det t = dg := by
    rw [det_torusHom, Finset.prod_pi_mulSingle']; simp
  have : g = (g * t⁻¹) * t := by group
  rw [this]
  refine Subgroup.mul_mem_sup ⟨(uG σ H).mul_mem hg ((uG σ H).inv_mem
    (torusHom_mem_uG σ H P hP hl0)), MonoidHom.mem_ker.2 ?_⟩ ⟨l0, hl0, rfl⟩
  rw [map_mul, map_inv, ht, mul_inv_cancel]

/-- The free-coordinate condition for the norm-one torus: `2r < n`. -/
theorem su_free {n r : ℕ} (hr : 2 * r < n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (P : GL (Fin n) K) (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1)
    (l : Fin n → Kˣ) (hl : l ∈ normTorus σ n) (B : Finset (Fin n)) (hB : B.card ≤ 2 * r) :
    ∃ ν ∈ normTorus σ n, torusHom P ν ∈ suG σ H ∧ ∀ i ∈ B, ν i = l i := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B)
    (t := Finset.univ) (by simp; omega)
  set ν := Function.update l j (l j * (∏ i, l i)⁻¹)
  have hν : ν ∈ normTorus σ n := by
    have hl' : (fun _ : Fin n => ∏ i, l i) ∈ normTorus σ n := fun _ => by
      have : ∀ s : Finset (Fin n), ((∏ i ∈ s, l i : Kˣ) : K) * σ ((∏ i ∈ s, l i : Kˣ) : K) = 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Units.val_mul, map_mul]
          calc (l a : K) * ((∏ i ∈ s, l i : Kˣ) : K) * (σ (l a) * σ ((∏ i ∈ s, l i : Kˣ) : K))
              = ((l a : K) * σ (l a)) * (((∏ i ∈ s, l i : Kˣ) : K) *
                  σ ((∏ i ∈ s, l i : Kˣ) : K)) := by ring
            _ = 1 := by rw [hl a, ih, one_mul]
      exact this Finset.univ
    have hupd : ν = l * Function.update (1 : Fin n → Kˣ) j (∏ i, l i)⁻¹ := by
      ext1 i
      by_cases hi : i = j
      · subst hi; simp [ν]
      · simp [ν, Function.update_of_ne hi]
    rw [hupd]
    refine (normTorus σ n).mul_mem hl fun i => ?_
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact (normTorus σ n).inv_mem hl' i
    · simp [Function.update_of_ne hi]
  refine ⟨ν, hν, ⟨torusHom_mem_uG σ H P hP hν, MonoidHom.mem_ker.2 ?_⟩,
    fun i hi => Function.update_of_ne (by rintro rfl; exact hj hi) _ _⟩
  rw [det_torusHom, prod_update_mul (Finset.mem_univ j), inv_mul_cancel]

end Unitary

/-! ## The orthogonal group in odd characteristic -/

section Orthogonal

open scoped _root_.Classical commutatorElement

variable {K : Type} [Field K] [Fintype K]

/-- The `i`-th column `P e_i` of a matrix. -/
abbrev colv {n : ℕ} (P : GL (Fin n) K) (i : Fin n) : Fin n → K :=
  (P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1

/-- The diagonal sign group `{λ : λ_i = ±1}`. -/
def signTorus (n : ℕ) : Subgroup (Fin n → Kˣ) where
  carrier := {l | ∀ i, l i ^ 2 = 1}
  one_mem' := fun i => by simp
  mul_mem' {a b} ha hb i := by simp only [Pi.mul_apply, mul_pow, ha i, hb i, one_mul]
  inv_mem' {a} ha i := by simp only [Pi.inv_apply, inv_pow, ha i, inv_one]

/-- **An orthogonal basis with both square classes occurring often** (`family:derived-transfer`). In odd
characteristic, a quadratic form with nondegenerate polar form on `K^n`, `n ≥ 4r + 3`, has an
orthogonal basis `P e_1, …, P e_n` in which more than `2r` of the values `Q(P e_i)` are squares and
more than `2r` are non-squares.

Proved (`P6bDerTr.orth_frame`): diagonalize (odd characteristic); two diagonal entries `a, a` of
one square class can be replaced by two of the other class, since every element of a finite field
is a sum of two squares (`⟨a, a⟩ ≅ ⟨b, b⟩`); this changes the number of square entries by `2`, and
the interval `[2r + 1, n - 2r - 1]` contains two consecutive integers. -/
theorem orthogonal_frame {p : ℕ} [CharP K p] (hp : p ≠ 2) {n r : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid) (hn : 4 * r + 3 ≤ n) :
    ∃ P : GL (Fin n) K, (∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) ∧
      2 * r < (Finset.univ.filter fun i => IsSquare (Q (colv P i))).card ∧
      2 * r < (Finset.univ.filter fun i => ¬IsSquare (Q (colv P i))).card :=
  P6bDerTr.orth_frame hp Q hQ hn

omit [Fintype K] in
/-- **The sign group of an orthogonal basis lies in `O(Q)`**: `Q(Σ_i x_i P e_i) = Σ_i x_i² Q(P e_i)`
for an orthogonal basis, and `λ_i² = 1`. -/
theorem signTorus_mem_oG {n : ℕ} (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) {l : Fin n → Kˣ}
    (hl : l ∈ signTorus n) : torusHom P l ∈ oG Q := by
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  -- `Q(P x) = Σ_i x_i² Q(P e_i)`
  have hcol : ∀ x : Fin n → K, Pm *ᵥ x = ∑ i, x i • colv P i := fun x => by
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul]
    congr 1
    congr 1
    ext j
    simp [Pi.single_apply, eq_comm]
  have hQ : ∀ x : Fin n → K, Q (Pm *ᵥ x) = ∑ i, x i * x i * Q (colv P i) := fun x => by
    rw [hcol, QuadraticMap.map_sum]
    have h0 : ∑ ij ∈ (Finset.univ : Finset (Fin n)).sym2 with ¬ij.IsDiag,
        QuadraticMap.polarSym2 Q (ij.map fun i => x i • colv P i) = 0 := by
      refine Finset.sum_eq_zero fun ij hij => ?_
      induction ij using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := by
          simpa using (Finset.mem_filter.1 hij).2
        rw [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right, hP a b hab, smul_zero, smul_zero]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [QuadraticMap.map_smul, smul_eq_mul]
  intro v
  set y := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v
  have hv : v = Pm *ᵥ y := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hT : ((torusHom P l : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v =
      Pm *ᵥ fun i => (l i : K) * y i := by
    rw [torusHom_apply, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, diagHom_coe]
    congr 1
    ext i
    rw [Matrix.mulVec_diagonal]
  rw [hT, hQ, hv, hQ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (l i : K) * (l i : K) = 1 := by
    have := congrArg Units.val (hl i)
    simpa [sq] using this
  calc (l i : K) * y i * ((l i : K) * y i) * Q (colv P i)
      = ((l i : K) * (l i : K)) * (y i * y i) * Q (colv P i) := by ring
    _ = y i * y i * Q (colv P i) := by rw [h2, one_mul]

omit [Fintype K] in
/-- The sign element `-1` at position `i` acts as the reflection in the basis vector `P e_i`:
`P diag(δ_i) P⁻¹ (P y) = P y - 2 y_i P e_i` and `β(P e_i, P y) = 2 y_i Q(P e_i)`. -/
theorem torusHom_mulSingle_isRefl {n : ℕ} (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) (i : Fin n)
    (hi : Q (colv P i) ≠ 0) :
    P6bDerTr.IsRefl Q (colv P i) (torusHom P (Pi.mulSingle i (-1))) := fun x => by
  obtain ⟨y, rfl⟩ : ∃ y, x = (P : Matrix (Fin n) (Fin n) K) *ᵥ y :=
    ⟨_, (P6bDerTr.mulVec_inv_mulVec P x).symm⟩
  have hPy : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      ((P : Matrix (Fin n) (Fin n) K) *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hpol : QuadraticMap.polar Q (colv P i) ((P : Matrix (Fin n) (Fin n) K) *ᵥ y) =
      2 * y i * Q (colv P i) := by
    have e : ∀ z, QuadraticMap.polarBilin Q (colv P i) z = QuadraticMap.polar Q (colv P i) z :=
      fun _ => rfl
    rw [← e, P6bDerTr.mulVec_eq_sum_col, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, e, P6bDerTr.polar_self', smul_eq_mul]; ring
    · intro j _ hj
      rw [map_smul, e, hP i j (Ne.symm hj), smul_zero]
    · simp
  have hdiag : (fun j => ((Pi.mulSingle i (-1) : Fin n → Kˣ) j : K) * y j) =
      y - (2 * y i) • Pi.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj]
  have hmd : (diagonal fun j => ((Pi.mulSingle i (-1) : Fin n → Kˣ) j : K)) *ᵥ y =
      fun j => ((Pi.mulSingle i (-1) : Fin n → Kˣ) j : K) * y j :=
    funext fun j => Matrix.mulVec_diagonal _ _ _
  rw [torusHom_apply, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hPy, diagHom_coe, hmd, hdiag, hpol,
    Matrix.mulVec_sub, Matrix.mulVec_smul]
  congr 2
  field_simp

omit [Fintype K] in
theorem mulSingle_mem_signTorus {n : ℕ} (i : Fin n) :
    (Pi.mulSingle i (-1) : Fin n → Kˣ) ∈ signTorus n := fun j => by
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.mulSingle_eq_of_ne hj]

/-- Two sign reflections `r_i r_j` in basis vectors of the same square class form a commutator
`[r_i, h]`, `h ∈ O(Q)` with `h r_i h⁻¹ = r_j` (`P6bDerTr.exists_conj_refl`). -/
theorem torusHom_pair_mem_omega {p : ℕ} [CharP K p] (hp : p ≠ 2) {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) (i j : Fin n)
    (hij : IsSquare (Q (colv P i)) ↔ IsSquare (Q (colv P j))) :
    torusHom P (Pi.mulSingle i (-1)) * torusHom P (Pi.mulSingle j (-1)) ∈ omegaG Q := by
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  have hb0 := P6bDerTr.map_col_ne_zero hQ P hP
  have hri := torusHom_mulSingle_isRefl Q P hP i (hb0 i)
  obtain ⟨h, hh, hconj⟩ := P6bDerTr.exists_conj_refl hK (hb0 i) (hb0 j) hij hri
    (torusHom_mulSingle_isRefl Q P hP j (hb0 j))
  have e : torusHom P (Pi.mulSingle i (-1)) * torusHom P (Pi.mulSingle j (-1)) =
      ⁅torusHom P (Pi.mulSingle i (-1)), h⁆ := by
    rw [commutatorElement_def, hri.inv_eq (hb0 i), ← hconj]
    group
  rw [e]
  exact Subgroup.commutator_mem_commutator (hri.mem_oG (hb0 i)) hh

/-- The induction behind `signTorus_mem_omega`: a sign element with an even number of `-1`'s in
each square class is a product of pairs `r_i r_j` in the same class, removed two at a time. -/
theorem signTorus_mem_omega_aux {p : ℕ} [CharP K p] (hp : p ≠ 2) {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) (m : ℕ) :
    ∀ l : Fin n → Kˣ, l ∈ signTorus n → (Finset.univ.filter fun i => l i ≠ 1).card ≤ m →
      (∀ A ∈ ({Finset.univ.filter (fun i => IsSquare (Q (colv P i))),
        Finset.univ.filter (fun i => ¬IsSquare (Q (colv P i)))} : Finset (Finset (Fin n))),
        ∏ i ∈ A, l i = 1) →
      torusHom P l ∈ omegaG Q := by
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  have hne : (-1 : Kˣ) ≠ 1 := fun h => by
    have := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at this
    exact Ring.neg_one_ne_one_of_char_ne_two hK this
  have hsign : ∀ l : Fin n → Kˣ, l ∈ signTorus n → ∀ i, l i ≠ 1 → l i = -1 := fun l hl i hi => by
    have h1 := congrArg Units.val (hl i)
    simp only [Units.val_one, sq] at h1
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd (Units.ext h) hi
    · exact Units.ext (by simpa using h)
  induction m with
  | zero =>
    intro l _ hc _
    have : l = 1 := funext fun i => by
      by_contra hi
      have : i ∈ Finset.univ.filter fun i => l i ≠ 1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
      exact Finset.notMem_empty _ this
    rw [this, map_one]
    exact (omegaG Q).one_mem
  | succ m ih =>
    intro l hl hc hA
    by_cases hall : ∀ i, l i = 1
    · rw [show l = 1 from funext hall, map_one]; exact (omegaG Q).one_mem
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    -- the square class of `i`
    set A := Finset.univ.filter fun k => (IsSquare (Q (colv P k)) ↔ IsSquare (Q (colv P i)))
    have hAmem : A ∈ ({Finset.univ.filter (fun i => IsSquare (Q (colv P i))),
        Finset.univ.filter (fun i => ¬IsSquare (Q (colv P i)))} : Finset (Finset (Fin n))) := by
      by_cases hsq : IsSquare (Q (colv P i))
      · refine Finset.mem_insert.2 (Or.inl ?_)
        ext k; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 ?_))
        ext k; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hiA : i ∈ A := by simp [A]
    obtain ⟨j, hjA, hji, hj⟩ : ∃ j ∈ A, j ≠ i ∧ l j ≠ 1 := by
      by_contra hno
      push Not at hno
      have := hA A hAmem
      rw [Finset.prod_eq_single_of_mem i hiA fun k hk hki => hno k hk hki,
        hsign l hl i hi] at this
      exact hne this
    have hjA' : IsSquare (Q (colv P j)) ↔ IsSquare (Q (colv P i)) := (Finset.mem_filter.1 hjA).2
    set δ := (Pi.mulSingle i (-1) : Fin n → Kˣ) * Pi.mulSingle j (-1)
    set l' := l * δ
    have hδ2 : δ * δ = 1 := by
      ext1 k
      simp only [δ, Pi.mul_apply, Pi.one_apply]
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [hki, hkj, Pi.mulSingle_eq_of_ne, hji, Ne.symm hji]
    have hll : l = l' * δ := by rw [mul_assoc, hδ2, mul_one]
    have hl' : l' ∈ signTorus n := (signTorus n).mul_mem hl
      ((signTorus n).mul_mem (mulSingle_mem_signTorus i) (mulSingle_mem_signTorus j))
    have hl'i : l' i = 1 := by
      simp [l', δ, Pi.mulSingle_eq_of_ne hji.symm, hsign l hl i hi]
    have hl'j : l' j = 1 := by
      simp [l', δ, Pi.mulSingle_eq_of_ne hji, hsign l hl j hj]
    have hl'k : ∀ k, k ≠ i → k ≠ j → l' k = l k := fun k hki hkj => by
      simp [l', δ, Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj]
    have hc' : (Finset.univ.filter fun k => l' k ≠ 1).card ≤ m := by
      have hsub : (Finset.univ.filter fun k => l' k ≠ 1) ⊆
          ((Finset.univ.filter fun k => l k ≠ 1).erase i) := by
        intro k hk
        have hk' := (Finset.mem_filter.1 hk).2
        have hki : k ≠ i := fun h => hk' (h ▸ hl'i)
        have hkj : k ≠ j := fun h => hk' (h ▸ hl'j)
        exact Finset.mem_erase.2 ⟨hki, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by rw [← hl'k k hki hkj]; exact hk'⟩⟩
      have him : i ∈ Finset.univ.filter fun k => l k ≠ 1 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem him] at this
      omega
    have hA' : ∀ B ∈ ({Finset.univ.filter (fun i => IsSquare (Q (colv P i))),
        Finset.univ.filter (fun i => ¬IsSquare (Q (colv P i)))} : Finset (Finset (Fin n))),
        ∏ k ∈ B, l' k = 1 := by
      intro B hB
      have hij : i ∈ B ↔ j ∈ B := by
        rcases Finset.mem_insert.1 hB with rfl | hB
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hjA'.symm
        · rw [Finset.mem_singleton.1 hB]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_congr hjA'.symm
      simp only [l', δ, Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle', hA B hB,
        one_mul, hij]
      split_ifs <;> simp
    have hω := ih l' hl' hc' hA'
    rw [hll, map_mul]
    refine (omegaG Q).mul_mem hω ?_
    rw [map_mul]
    exact torusHom_pair_mem_omega hp Q hQ P hP i j hjA'.symm

/-- **Sign elements in `Ω`** (`family:derived-transfer`: the determinant and spinor norm of the diagonal
sign group are the total parity and the parity on the non-square positions). A sign element with
an even number of `-1`'s on the square positions and on the non-square positions lies in
`Ω(Q) = [O(Q), O(Q)]`.

Proved: such an element is a product of pairs `r_{b_i} r_{b_j}` of reflections in basis vectors
with `Q(b_i) = μ² Q(b_j)` of the same square class (`signTorus_mem_omega_aux`); an isometry `h`
with `h b_i = ±μ b_j` (a reflection, `P6bDerTr.exists_conj_refl`) conjugates `r_{b_i}` to `r_{b_j}`,
so `r_{b_i} r_{b_j} = r_{b_i} h r_{b_i}⁻¹ h⁻¹` is a commutator (`torusHom_pair_mem_omega`). -/
theorem signTorus_mem_omega {p : ℕ} [CharP K p] (hp : p ≠ 2) {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) {l : Fin n → Kˣ}
    (hl : l ∈ signTorus n) (h1 : ∏ i, l i = 1)
    (h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬IsSquare (Q (colv P i))), l i = 1) :
    torusHom P l ∈ omegaG Q := by
  refine signTorus_mem_omega_aux hp Q hQ P hP _ l hl le_rfl fun A hA => ?_
  rcases Finset.mem_insert.1 hA with rfl | hA
  · have := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => IsSquare (Q (colv P i))) l
    rw [h1, h2, mul_one] at this
    exact this
  · rw [Finset.mem_singleton.1 hA]; exact h2

/-- **`O = Ω · D`** (`family:derived-transfer`: `O(Q)/Ω(Q)` is detected by the determinant and the spinor
norm, both realized on the sign group). If both square classes occur among the `Q(P e_i)`, every
element of `O(Q)` is a product of an element of `Ω(Q)` and a sign element.

Proved: `O(Q)` is generated by reflections (`P6bDerTr.oG_le_closure_refl`, the case of
Cartan–Dieudonné over an orthogonal basis). A reflection `r_v` is conjugate in `O(Q)` to the sign
reflection `r_{P e_i}` for any `i` with `Q(P e_i) ∈ Q(v) K^{×2}` (`P6bDerTr.exists_conj_refl`, by a
reflection rather than Witt's theorem), so `r_v = [h, r_{P e_i}] r_{P e_i}`. -/
theorem oG_le_omega_sup_signTorus {p : ℕ} [CharP K p] (hp : p ≠ 2) {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0)
    (hsq : ∃ i, IsSquare (Q (colv P i))) (hns : ∃ i, ¬IsSquare (Q (colv P i))) :
    oG Q ≤ omegaG Q ⊔ (signTorus n).map (torusHom P) := by
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  have hb0 := P6bDerTr.map_col_ne_zero hQ P hP
  refine (P6bDerTr.oG_le_closure_refl (Ring.two_ne_zero hK) hQ P hP).trans
    ((Subgroup.closure_le _).2 ?_)
  rintro g ⟨v, hv, hg⟩
  obtain ⟨i, hi⟩ : ∃ i, (IsSquare (Q (colv P i)) ↔ IsSquare (Q v)) := by
    by_cases hsv : IsSquare (Q v)
    · obtain ⟨i, hi⟩ := hsq; exact ⟨i, iff_of_true hi hsv⟩
    · obtain ⟨i, hi⟩ := hns; exact ⟨i, iff_of_false hi hsv⟩
  have hri := torusHom_mulSingle_isRefl Q P hP i (hb0 i)
  obtain ⟨h, hh, hconj⟩ := P6bDerTr.exists_conj_refl hK (hb0 i) hv hi hri hg
  have e : g = ⁅h, torusHom P (Pi.mulSingle i (-1))⁆ * torusHom P (Pi.mulSingle i (-1)) := by
    rw [← hconj, commutatorElement_def]
    group
  rw [e]
  exact Subgroup.mul_mem_sup (Subgroup.commutator_mem_commutator hh (hri.mem_oG (hb0 i)))
    ⟨_, mulSingle_mem_signTorus i, rfl⟩

/-- The free-coordinate condition for the sign group (`family:derived-transfer`): the annihilator of
`D ∩ Ω` has supports of size `> 2r`, so any sign element can be corrected on two coordinates
outside a set `B` of size `≤ 2r` (one of each square class) into `D ∩ Ω`. -/
theorem omega_free {p : ℕ} [CharP K p] (hp : p ≠ 2) {n r : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0)
    (hsq : 2 * r < (Finset.univ.filter fun i => IsSquare (Q (colv P i))).card)
    (hns : 2 * r < (Finset.univ.filter fun i => ¬IsSquare (Q (colv P i))).card)
    (l : Fin n → Kˣ) (hl : l ∈ signTorus n) (B : Finset (Fin n)) (hB : B.card ≤ 2 * r) :
    ∃ ν ∈ signTorus n, torusHom P ν ∈ omegaG Q ∧ ∀ i ∈ B, ν i = l i := by
  classical
  set Sq := Finset.univ.filter fun i => IsSquare (Q (colv P i))
  set Ns := Finset.univ.filter fun i => ¬IsSquare (Q (colv P i))
  obtain ⟨j1, hj1S, hj1B⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Sq)
    (by omega)
  obtain ⟨j2, hj2N, hj2B⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Ns)
    (by omega)
  have hj1N : j1 ∉ Ns := by
    simp only [Sq, Ns, Finset.mem_filter, Finset.mem_univ, true_and] at hj1S ⊢
    exact fun h => h hj1S
  have hsq1 : ∀ x : Fin n → Kˣ, x ∈ signTorus n → (∏ i ∈ Finset.univ, x i) ^ 2 = 1 ∧
      (∏ i ∈ Ns, x i) ^ 2 = 1 := fun x hx => by
    refine ⟨?_, ?_⟩ <;> rw [← Finset.prod_pow] <;> exact Finset.prod_eq_one fun i _ => hx i
  -- correct the non-square parity at `j2`, then the total parity at `j1`
  set a := ∏ i ∈ Ns, l i
  have ha2 : a ^ 2 = 1 := (hsq1 l hl).2
  set ν1 := Function.update l j2 (l j2 * a)
  have hν1 : ν1 ∈ signTorus n := fun i => by
    by_cases hi : i = j2
    · subst hi; simp only [ν1, Function.update_self, mul_pow, hl i, ha2, one_mul]
    · simp only [ν1, Function.update_of_ne hi]; exact hl i
  have hν1N : ∏ i ∈ Ns, ν1 i = 1 := by
    rw [prod_update_mul hj2N, ← sq, ha2]
  set b := ∏ i, ν1 i
  have hb2 : b ^ 2 = 1 := (hsq1 ν1 hν1).1
  set ν := Function.update ν1 j1 (ν1 j1 * b)
  have hν : ν ∈ signTorus n := fun i => by
    by_cases hi : i = j1
    · subst hi; simp only [ν, Function.update_self, mul_pow, hν1 i, hb2, one_mul]
    · simp only [ν, Function.update_of_ne hi]; exact hν1 i
  have hνt : ∏ i, ν i = 1 := by
    rw [prod_update_mul (Finset.mem_univ j1), ← sq]; exact hb2
  have hνN : ∏ i ∈ Ns, ν i = 1 := by
    rw [Finset.prod_update_of_notMem hj1N]; exact hν1N
  refine ⟨ν, hν, signTorus_mem_omega hp Q hQ P hP hν hνt hνN, fun i hi => ?_⟩
  have h1 : i ≠ j1 := by rintro rfl; exact hj1B hi
  have h2 : i ≠ j2 := by rintro rfl; exact hj2B hi
  simp only [ν, ν1, Function.update_of_ne h1, Function.update_of_ne h2]

end Orthogonal

end GroupIso.Classical
