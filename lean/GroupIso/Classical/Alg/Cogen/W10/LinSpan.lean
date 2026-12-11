import GroupIso.Classical.Alg.Cogen.W9.Env

/-!
# The degree-one case of the characteristic-two target model: degree-one modules

A helper for `W9Cogen.twoEnvCover_alg` (`family:representation-reduction`), namespace `GroupIso.W10Cogen`.

"Separate only the semisimple direct factors whose simple modules occur in degree at most one
[...] Take `π_lin : I_lin → 0` to be zero" (`family:representation-reduction`). When every component of the
shape has at most one factor, the whole module `M` is of this kind: over `F_p` it is the direct
sum of trivial lines and of the natural modules of the factors and their duals (a Frobenius twist
acts trivially on `F_p`-coordinates).

* `closure_typeImgs_map`: spans of type images are carried along equivariant additive maps.
* `mrep`, `shRep`: the action of `D` on the tensor module of a shape, as a representation.
* `inlV`, `inrV`, `kronOneV`: the block coordinates of `blockSum` and of a Kronecker product
  with a `1 × 1` identity.
* `factorMat_eq`: over `F_p` a factor matrix is the natural action or its contragredient.
* `shape_lin_span`: a tensor module whose components have at most one factor is spanned by the
  images of equivariant maps from the trivial line, the natural modules and their duals.
-/

namespace GroupIso.W10Cogen

open GroupIso.Classical GroupIso.W9Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- Type images are carried along equivariant additive maps. -/
theorem closure_typeImgs_map {W W' : Type} [AddCommGroup W] [AddCommGroup W']
    (σ : Representation ℤ I.grp W) (σ' : Representation ℤ I.grp W') (F : W →+ W')
    (hF : ∀ g w, F (σ g w) = σ' g (F w)) {w : W}
    (hw : w ∈ AddSubgroup.closure (typeImgs I σ)) :
    F w ∈ AddSubgroup.closure (typeImgs I σ') := by
  have : AddSubgroup.closure (typeImgs I σ) ≤
      (AddSubgroup.closure (typeImgs I σ')).comap F := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact AddSubgroup.subset_closure ⟨τ, hτ, F.comp X, fun g x' => by
      simp only [AddMonoidHom.comp_apply, hX, hF], x, rfl⟩
  exact this hw

/-- The representation on `R^n` given by a monoid homomorphism into matrices. -/
noncomputable def mrep {n : ℕ} (ρ : I.grp →* Matrix (Fin n) (Fin n) (ZMod I.p)) :
    Representation ℤ I.grp (Fin n → ZMod I.p) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun v => ρ g *ᵥ v
      map_zero' := by simp
      map_add' := fun v w => by simp [Matrix.mulVec_add] }
  map_one' := LinearMap.ext fun v => by simp
  map_mul' g h := LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

theorem mrep_apply {n : ℕ} (ρ : I.grp →* Matrix (Fin n) (Fin n) (ZMod I.p)) (g : I.grp)
    (v : Fin n → ZMod I.p) : mrep I ρ g v = ρ g *ᵥ v := rfl


/-! ### Block sums -/

section Blocks

variable {R : Type*} [CommRing R]

/-- The first block of `R^{m+n}`. -/
def inlV (m n : ℕ) : (Fin m → R) →+ (Fin (m + n) → R) where
  toFun v := Sum.elim v 0 ∘ finSumFinEquiv.symm
  map_zero' := by ext k; simp
  map_add' v w := by
    ext k
    rcases h : finSumFinEquiv.symm k with a | a <;> simp [h]

/-- The second block of `R^{m+n}`. -/
def inrV (m n : ℕ) : (Fin n → R) →+ (Fin (m + n) → R) where
  toFun v := Sum.elim 0 v ∘ finSumFinEquiv.symm
  map_zero' := by ext k; simp
  map_add' v w := by
    ext k
    rcases h : finSumFinEquiv.symm k with a | a <;> simp [h]

theorem blockSum_mulVec_inlV {m n : ℕ} (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (v : Fin m → R) : blockSum A B *ᵥ inlV m n v = inlV m n (A *ᵥ v) := by
  change (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ
    (Sum.elim v 0 ∘ finSumFinEquiv.symm) = Sum.elim (A *ᵥ v) 0 ∘ finSumFinEquiv.symm
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec]
  congr 1
  ext (k | k) <;> simp [Function.comp_def, Matrix.mulVec, dotProduct]

theorem blockSum_mulVec_inrV {m n : ℕ} (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) : blockSum A B *ᵥ inrV m n v = inrV m n (B *ᵥ v) := by
  change (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ
    (Sum.elim (0 : Fin m → R) v ∘ finSumFinEquiv.symm) =
      Sum.elim (0 : Fin m → R) (B *ᵥ v) ∘ finSumFinEquiv.symm
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec]
  congr 1
  ext (k | k) <;> simp [Function.comp_def, Matrix.mulVec, dotProduct]

theorem inlV_add_inrV {m n : ℕ} (w : Fin (m + n) → R) :
    inlV m n (fun k => w (finSumFinEquiv (Sum.inl k))) +
      inrV m n (fun k => w (finSumFinEquiv (Sum.inr k))) = w := by
  ext k
  change Sum.elim (fun k => w (finSumFinEquiv (Sum.inl k))) (0 : Fin n → R)
      (finSumFinEquiv.symm k) + Sum.elim (0 : Fin m → R)
      (fun k => w (finSumFinEquiv (Sum.inr k))) (finSumFinEquiv.symm k) = w k
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
  rcases x with a | a <;> simp

/-- The vector `x` in the coordinates `Fin (d * 1)` of a Kronecker product with a `1 × 1`
identity. -/
def kronOneV (d : ℕ) : (Fin d → R) →+ (Fin (d * 1) → R) where
  toFun x k := x (finProdFinEquiv.symm k).1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem kron_one_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) R) (x : Fin d → R) :
    kron A (1 : Matrix (Fin 1) (Fin 1) R) *ᵥ kronOneV d x = kronOneV d (A *ᵥ x) := by
  change (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin 1) (Fin 1) R)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm *ᵥ ((fun ij : Fin d × Fin 1 => x ij.1) ∘
      finProdFinEquiv.symm) = (fun ij : Fin d × Fin 1 => (A *ᵥ x) ij.1) ∘ finProdFinEquiv.symm
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]
  congr 1
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.kroneckerMap_apply, Fin.fin_one_eq_zero j, Matrix.one_apply_eq, mul_one]

end Blocks

/-! ### Degree-one shapes are spanned by type images -/

/-- The action of `D` on the tensor module of shape `Z` over `F_p`. -/
noncomputable def shRep (Z : TensorShape) :
    I.grp →* Matrix (Fin (shapeDim I.d Z)) (Fin (shapeDim I.d Z)) (ZMod I.p) :=
  tensorRep (p := I.p) (d := I.d) (fun i => (Units.coeHom _).comp (I.natGL i)) Z

theorem repM_eq : I.repM = mrep I (shRep I I.shape) := rfl

/-- Over `F_p` a factor matrix is the natural action or its contragredient (twists are
trivial). -/
theorem factorMat_eq (g : I.grp) (f : Factor) :
    factorMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) f =
      ((I.kerTypeRep (some (f.idx, f.dual)) g : GL _ _) : Matrix _ _ (ZMod I.p)) := by
  have hT : Matrix.map (↑(I.natGL f.idx g) : Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx)) (ZMod I.p))
      (· ^ (I.p ^ f.twist)) = (↑(I.natGL f.idx g) : Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx))
        (ZMod I.p)) := by
    ext a b
    exact ZMod.pow_card_pow _
  unfold factorMat
  simp only [hT]
  cases f.dual
  · rfl
  · change _ = (↑((I.natGL f.idx g)⁻¹) : Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx))
      (ZMod I.p))ᵀ
    rw [Matrix.coe_units_inv]
    rfl

theorem shRep_cons (c : Component) (Z : TensorShape) (g : I.grp) :
    shRep I (c :: Z) g =
      blockSum (compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) c)
        (shRep I Z g) := rfl

/-- The inductive step: the second block is handled by induction, the first block by
`hinl`. -/
theorem shape_span_cons (c : Component) (Z : TensorShape)
    (ih : ∀ w : Fin (shapeDim I.d Z) → ZMod I.p,
      w ∈ AddSubgroup.closure (typeImgs I (mrep I (shRep I Z))))
    (hinl : ∀ v : Fin (compDim I.d c) → ZMod I.p, inlV (compDim I.d c) (shapeDim I.d Z) v ∈
      AddSubgroup.closure (typeImgs I (mrep I (shRep I (c :: Z)))))
    (w : Fin (shapeDim I.d (c :: Z)) → ZMod I.p) :
    w ∈ AddSubgroup.closure (typeImgs I (mrep I (shRep I (c :: Z)))) := by
  have e := inlV_add_inrV (R := ZMod I.p) (m := compDim I.d c) (n := shapeDim I.d Z) w
  rw [← e]
  refine add_mem (hinl _) (closure_typeImgs_map I (mrep I (shRep I Z))
    (mrep I (shRep I (c :: Z))) (inrV _ _) (fun g v => ?_) (ih _))
  exact (blockSum_mulVec_inrV _ _ v).symm

/-- **A degree-one tensor module is spanned by type images**: if every component of `Z` has at
most one factor, every vector of the tensor module lies in the span of the images of equivariant
maps from the trivial line and the natural modules of the factors and their duals. -/
theorem shape_lin_span (Z : TensorShape) (hZ : ∀ c ∈ Z, c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < I.t)
    (w : Fin (shapeDim I.d Z) → ZMod I.p) :
    w ∈ AddSubgroup.closure (typeImgs I (mrep I (shRep I Z))) := by
  induction Z with
  | nil =>
    have : w = 0 := funext fun k => k.elim0
    rw [this]
    exact zero_mem _
  | cons c Z ih =>
    have hZ' : ∀ c ∈ Z, c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < I.t := fun c hc =>
      hZ c (List.mem_cons_of_mem _ hc)
    have hc := hZ c List.mem_cons_self
    refine shape_span_cons I c Z (ih hZ') (fun v => AddSubgroup.subset_closure ?_) w
    rcases c with _ | ⟨f, _ | ⟨f', c⟩⟩
    · refine ⟨none, fun u hu => (Option.some_ne_none u hu.symm).elim, inlV _ _, fun g x => ?_, v, rfl⟩
      refine Eq.trans ?_ (blockSum_mulVec_inlV (compMat I.p I.d
        (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) []) (shRep I Z g) x).symm
      rfl
    · refine ⟨some (f.idx, f.dual), fun u hu => ?_, (inlV _ _).comp (kronOneV (I.d f.idx)),
        fun g x => ?_, fun i => v (finProdFinEquiv (m := I.d f.idx) (n := 1) (i, 0)), ?_⟩
      · cases hu
        exact hc.2 f List.mem_cons_self
      · refine Eq.trans ?_ (blockSum_mulVec_inlV _ _ _).symm
        change inlV _ _ (kronOneV _ _) =
          inlV _ _ (kron (factorMat I.p I.d _ f) 1 *ᵥ kronOneV _ x)
        rw [kron_one_mulVec]
        congr 3
        exact (factorMat_eq I g f).symm
      · change inlV _ _ v = inlV _ _ (kronOneV _ _)
        congr 1
        funext k
        change _ = v (finProdFinEquiv (m := I.d f.idx) (n := 1) ((finProdFinEquiv.symm k).1, 0))
        congr 1
        have h2 : (finProdFinEquiv (m := I.d f.idx) (n := 1)).symm k =
            (((finProdFinEquiv (m := I.d f.idx) (n := 1)).symm k).1, 0) :=
          Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _)
        exact (congrArg (finProdFinEquiv (m := I.d f.idx) (n := 1)) h2).symm.trans
          (Equiv.apply_symm_apply _ _) |>.symm
    · simp at hc

end GroupIso.W10Cogen
