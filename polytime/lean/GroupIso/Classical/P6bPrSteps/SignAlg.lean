import GroupIso.Classical.P6bPrSteps.PairInj
import GroupIso.Classical.GLTensor

/-!
# Linear algebra for the central-sign argument

Helpers for `GroupIso.Classical.odd_constituent_basic` (`tensor:insertion-support`: "The central signs
in the full classical groups separate the eigenspaces of those signs"), namespace
`GroupIso.Classical.P6bPrSteps`.

* `compDec`, `compMat_apply`: the entries of the matrix `compMat c` of a tensor component with
  all factors of dimension `n` are products of entries of the factor matrices, in the mixed-radix
  coordinates, a bijection `compDec c : Fin (compDim c) → (Fin c.length → Fin n)`.
* `compMat_neg_one`: in odd characteristic (more generally when `(-1)^{p^r} = -1`), the component
  matrix of `-1` is `(-1)^{length} • 1`.
* `blockSum_sum`, `blockSum_inj`: block sums are linear and injective.
* `asAlgebraHom_apply`: the action of `c ∈ K[G]` is `Σ_g c_g ρ(g)`.
* `asAlgebraHom_liftMap`: the action of the image of `c ∈ K[H]` under a homomorphism `H → G` is
  the action of `c` on the pulled-back representation.
* `cube_asAlgebraHom_eq_smul`, `sq_asAlgebraHom_eq_smul`: `c ∈ K[G]` acts on a tensor product of
  two or three matrix representations as the scalar `ε` once its matrix coefficients satisfy the
  corresponding scalar identities.
* `sum_prod_split`: a scalar identity on a set `S` of positions extends to all positions when the
  other positions contribute constants.

All proved.
-/

namespace GroupIso.Classical.P6bPrSteps

open Matrix Module GroupIso GroupIso.Classical
open scoped TensorProduct

/-! ## Entries of component matrices -/

section CompMat

variable {K : Type*} [CommRing K] (p n : ℕ)

/-- The mixed-radix coordinates of an index of a component with all factors of dimension `n`. -/
def compDec : (c : Component) → Fin (compDim (fun _ => n) c) → Fin c.length → Fin n
  | [], _ => Fin.elim0
  | _ :: c, x => Fin.cons (finProdFinEquiv.symm x).1 (compDec c (finProdFinEquiv.symm x).2)

theorem compDec_injective : ∀ c : Component, Function.Injective (compDec n c)
  | [] => fun x y _ => Subsingleton.elim (h := by
      change Subsingleton (Fin 1); infer_instance) x y
  | f :: c => by
    intro x y h
    have h0 := congrFun h 0
    have hs : ∀ k, compDec n c (finProdFinEquiv.symm x).2 k =
        compDec n c (finProdFinEquiv.symm y).2 k := fun k => by
      simpa [compDec] using congrFun h k.succ
    have h1 := compDec_injective c (funext hs)
    simp only [compDec, Fin.cons_zero] at h0
    exact finProdFinEquiv.symm.injective (Prod.ext h0 h1)

theorem compDec_surjective : ∀ c : Component, Function.Surjective (compDec n c)
  | [] => fun a => ⟨⟨0, by simp [compDim]⟩, funext fun k => Fin.elim0 k⟩
  | f :: c => by
    intro a
    obtain ⟨y, hy⟩ := compDec_surjective c (Fin.tail a)
    refine ⟨finProdFinEquiv (a 0, y), ?_⟩
    simp only [compDec, Equiv.symm_apply_apply, hy]
    exact Fin.cons_self_tail a

variable (M : (i : ℕ) → Matrix (Fin n) (Fin n) K)

/-- **The entries of a component matrix** are products of factor-matrix entries. -/
theorem compMat_apply (c : Component) : ∀ xa ya : Fin (compDim (fun _ => n) c),
    compMat p (fun _ => n) M c xa ya =
      ∏ k : Fin c.length,
        factorMat p (fun _ => n) M (c.get k) (compDec n c xa k) (compDec n c ya k) := by
  induction c with
  | nil =>
    intro xa ya
    have hsub : Subsingleton (Fin (compDim (fun _ => n) ([] : Component))) := by
      change Subsingleton (Fin 1); infer_instance
    obtain rfl : xa = ya := Subsingleton.elim xa ya
    simp [compMat]
  | cons f c ih =>
    intro xa ya
    change _ = ∏ k : Fin (c.length + 1),
      factorMat p (fun _ => n) M ((f :: c).get k) (compDec n (f :: c) xa k) (compDec n (f :: c) ya k)
    rw [Fin.prod_univ_succ]
    change factorMat p (fun _ => n) M f (finProdFinEquiv.symm xa).1 (finProdFinEquiv.symm ya).1 *
      compMat p (fun _ => n) M c (finProdFinEquiv.symm xa).2 (finProdFinEquiv.symm ya).2 = _
    refine (congrArg _ (ih _ _)).trans ?_
    rfl

end CompMat

/-! ## The component matrix of `-1` -/

section NegOne

variable {K : Type*} [Field K] (p n : ℕ)

theorem kron_smul_one {a b : ℕ} (u v : K) :
    kron (u • (1 : Matrix (Fin a) (Fin a) K)) (v • (1 : Matrix (Fin b) (Fin b) K)) =
      (u * v) • (1 : Matrix (Fin (a * b)) (Fin (a * b)) K) := by
  ext x y
  obtain ⟨⟨x1, x2⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨y1, y2⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Equiv.symm_apply_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The factor matrix of `-1`, when `(-1)^{p^r} = -1` for all `r`. -/
theorem factorMat_neg_one (hp0 : 0 < p) (hodd : ∀ r : ℕ, (-1 : K) ^ p ^ r = -1) (f : Factor) :
    factorMat p (fun _ => n) (fun _ => (-1 : Matrix (Fin n) (Fin n) K)) f =
      (-1 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
  have hp : 0 < p ^ f.twist := pow_pos hp0 _
  have hmap : (-1 : Matrix (Fin n) (Fin n) K).map (· ^ (p ^ f.twist)) =
      (-1 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    ext x y
    by_cases h : x = y
    · subst h; simp [hodd]
    · simp [h, zero_pow hp.ne']
  unfold factorMat
  rw [hmap]
  split
  · show (((-1 : K) • (1 : Matrix (Fin n) (Fin n) K))⁻¹)ᵀ = (-1 : K) • 1
    rw [neg_one_smul, Matrix.inv_eq_left_inv (B := -1) (by simp), Matrix.transpose_neg,
      Matrix.transpose_one]
  · rfl

/-- **The component matrix of `-1`** is `(-1)^{length} • 1`. -/
theorem compMat_neg_one (hp0 : 0 < p) (hodd : ∀ r : ℕ, (-1 : K) ^ p ^ r = -1) :
    ∀ c : Component, compMat p (fun _ => n) (fun _ => (-1 : Matrix (Fin n) (Fin n) K)) c =
      ((-1 : K) ^ c.length) • (1 : Matrix (Fin (compDim (fun _ => n) c))
        (Fin (compDim (fun _ => n) c)) K)
  | [] => by simp [compMat]
  | f :: c => by
    simp only [compMat, factorMat_neg_one p n hp0 hodd, compMat_neg_one hp0 hodd c,
      List.length_cons]
    refine (kron_smul_one (-1) ((-1) ^ c.length)).trans ?_
    congr 1
    rw [pow_succ, mul_comm]

end NegOne

/-! ## Block sums -/

section BlockSum

variable {K : Type*} [CommRing K] {a b : ℕ}

theorem blockSum_add (A A' : Matrix (Fin a) (Fin a) K) (B B' : Matrix (Fin b) (Fin b) K) :
    blockSum (A + A') (B + B') = blockSum A B + blockSum A' B' := by
  have h := map_add (Matrix.reindexLinearEquiv K K (finSumFinEquiv (m := a) (n := b))
    finSumFinEquiv) (fromBlocks A 0 0 B) (fromBlocks A' 0 0 B')
  simp only [Matrix.coe_reindexLinearEquiv, Matrix.fromBlocks_add, add_zero] at h
  exact h

theorem blockSum_smul (r : K) (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    blockSum (r • A) (r • B) = r • blockSum A B := by
  have h := map_smul (Matrix.reindexLinearEquiv K K (finSumFinEquiv (m := a) (n := b))
    finSumFinEquiv) r (fromBlocks A 0 0 B)
  simp only [Matrix.coe_reindexLinearEquiv, Matrix.fromBlocks_smul, smul_zero] at h
  exact h

theorem blockSum_zero : blockSum (0 : Matrix (Fin a) (Fin a) K) (0 : Matrix (Fin b) (Fin b) K) = 0 := by
  simp only [blockSum, Matrix.reindex_apply, Matrix.fromBlocks_zero, Matrix.submatrix_zero]
  rfl

theorem blockSum_sum {ι : Type*} (s : Finset ι) (r : ι → K) (A : ι → Matrix (Fin a) (Fin a) K)
    (B : ι → Matrix (Fin b) (Fin b) K) :
    ∑ i ∈ s, r i • blockSum (A i) (B i) = blockSum (∑ i ∈ s, r i • A i) (∑ i ∈ s, r i • B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockSum_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, ih, ← blockSum_smul,
      blockSum_add]

theorem blockSum_inj {A A' : Matrix (Fin a) (Fin a) K} {B B' : Matrix (Fin b) (Fin b) K}
    (h : blockSum A B = blockSum A' B') : A = A' ∧ B = B' := by
  simp only [blockSum, Matrix.reindex_apply] at h
  have h' := congrArg (fun X => X.submatrix finSumFinEquiv finSumFinEquiv) h
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at h'
  obtain ⟨h1, -, -, h4⟩ := Matrix.fromBlocks_inj.1 h'
  exact ⟨h1, h4⟩

end BlockSum

/-! ## Actions of group-algebra elements -/

section Action

variable {K : Type} [Field K] {G H : Type} [Group G] [Group H]

/-- The action of `c ∈ K[G]` is `Σ_g c_g ρ(g)`. -/
theorem asAlgebraHom_apply {W : Type} [AddCommGroup W] [Module K W] (ρ : Representation K G W)
    (c : MonoidAlgebra K G) (x : W) :
    ρ.asAlgebraHom c x = ∑ g ∈ c.coeff.support, c.coeff g • ρ g x := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum,
    LinearMap.sum_apply]
  rfl

/-- The algebra homomorphism `K[H] → K[G]` induced by `f : H → G`. -/
noncomputable def liftMap (f : H →* G) : MonoidAlgebra K H →ₐ[K] MonoidAlgebra K G :=
  MonoidAlgebra.lift K (MonoidAlgebra K G) H ((MonoidAlgebra.of K G).comp f)

/-- The image of `c ∈ K[H]` in `K[G]` acts as `c` acts on the pulled-back representation. -/
theorem asAlgebraHom_liftMap {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (f : H →* G) (c : MonoidAlgebra K H) :
    ρ.asAlgebraHom (liftMap f c) =
      Representation.asAlgebraHom (ρ.comp f : Representation K H W) c := by
  have : ρ.asAlgebraHom.comp (liftMap (K := K) f) =
      Representation.asAlgebraHom (ρ.comp f : Representation K H W) := by
    refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
    simp [liftMap]
  exact congrArg (fun F => F c) this

end Action

/-! ## Coordinates of tensor products of matrix representations -/

section Coords

variable {K : Type} [Field K] {G : Type} [Group G] {a b c : ℕ}

theorem mulVec_single_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (A *ᵥ Pi.single j 1) i = A i j := by
  rw [Matrix.mulVec_single_one]; rfl

theorem ite_prod3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] (x₁ y₁ : α) (x₂ y₂ : β) (x₃ y₃ : γ) :
    (if (x₁, (x₂, x₃)) = (y₁, (y₂, y₃)) then (1 : K) else 0) =
      (if y₁ = x₁ then 1 else 0) * ((if y₂ = x₂ then 1 else 0) * (if y₃ = x₃ then 1 else 0)) := by
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem ite_prod2 {α β : Type*} [DecidableEq α] [DecidableEq β] (x₁ y₁ : α) (x₂ y₂ : β) :
    (if (x₁, x₂) = (y₁, y₂) then (1 : K) else 0) =
      (if y₁ = x₁ then 1 else 0) * (if y₂ = x₂ then 1 else 0) := by
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **A group-algebra element acting as a scalar on a cubic tensor product**: if the matrix
coefficients of `c` on `K^a ⊗ K^b ⊗ K^c` satisfy the scalar identities of `ε • 1`, then `c` acts
as `ε`. -/
theorem cube_asAlgebraHom_eq_smul (ψ₁ : G →* GL (Fin a) K) (ψ₂ : G →* GL (Fin b) K)
    (ψ₃ : G →* GL (Fin c) K) (x : MonoidAlgebra K G) (ε : K)
    (h : ∀ (a₁ b₁ : Fin a) (a₂ b₂ : Fin b) (a₃ b₃ : Fin c),
      ∑ g ∈ x.coeff.support, x.coeff g * (((ψ₁ g : GL (Fin a) K) : Matrix _ _ K) a₁ b₁ *
        (((ψ₂ g : GL (Fin b) K) : Matrix _ _ K) a₂ b₂ *
          ((ψ₃ g : GL (Fin c) K) : Matrix _ _ K) a₃ b₃)) =
      ε * ((if a₁ = b₁ then 1 else 0) * ((if a₂ = b₂ then 1 else 0) *
        (if a₃ = b₃ then 1 else 0)))) :
    ((matRep ψ₁).tprod ((matRep ψ₂).tprod (matRep ψ₃))).asAlgebraHom x = ε • 1 := by
  let B := (Pi.basisFun K (Fin a)).tensorProduct
    ((Pi.basisFun K (Fin b)).tensorProduct (Pi.basisFun K (Fin c)))
  refine B.ext fun ⟨b₁, b₂, b₃⟩ => B.ext_elem fun ⟨a₁, a₂, a₃⟩ => ?_
  rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, ite_prod3, smul_eq_mul, ← h a₁ b₁ a₂ b₂ a₃ b₃,
    asAlgebraHom_apply, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [B, Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Representation.tprod_apply,
    TensorProduct.map_tmul, matRep_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, mulVec_single_apply,
    smul_eq_mul]
  ring

/-- The same for a tensor product of two matrix representations. -/
theorem sq_asAlgebraHom_eq_smul (ψ₁ : G →* GL (Fin a) K) (ψ₂ : G →* GL (Fin b) K)
    (x : MonoidAlgebra K G) (ε : K)
    (h : ∀ (a₁ b₁ : Fin a) (a₂ b₂ : Fin b),
      ∑ g ∈ x.coeff.support, x.coeff g * (((ψ₁ g : GL (Fin a) K) : Matrix _ _ K) a₁ b₁ *
        ((ψ₂ g : GL (Fin b) K) : Matrix _ _ K) a₂ b₂) =
      ε * ((if a₁ = b₁ then 1 else 0) * (if a₂ = b₂ then 1 else 0))) :
    ((matRep ψ₁).tprod (matRep ψ₂)).asAlgebraHom x = ε • 1 := by
  let B := (Pi.basisFun K (Fin a)).tensorProduct (Pi.basisFun K (Fin b))
  refine B.ext fun ⟨b₁, b₂⟩ => B.ext_elem fun ⟨a₁, a₂⟩ => ?_
  rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, ite_prod2, smul_eq_mul, ← h a₁ b₁ a₂ b₂,
    asAlgebraHom_apply, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [B, Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Representation.tprod_apply,
    TensorProduct.map_tmul, matRep_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, mulVec_single_apply,
    smul_eq_mul]
  ring

end Coords

/-! ## Scalar identities on sets of positions -/

section Split

variable {K : Type} [Field K] {G : Type}

/-- A scalar identity over the positions in `S` extends to all positions when the positions
outside `S` contribute constants. -/
theorem sum_prod_split {q : ℕ} (supp : Finset G) (x : G → K) (w : Fin q → G → K) (δ : Fin q → K)
    (S : Finset (Fin q)) (ε : K) (hout : ∀ j ∉ S, ∀ g, w j g = δ j)
    (hin : ∑ g ∈ supp, x g * ∏ j ∈ S, w j g = ε * ∏ j ∈ S, δ j) :
    ∑ g ∈ supp, x g * ∏ j, w j g = ε * ∏ j, δ j := by
  have e : ∀ g, ∏ j, w j g = (∏ j ∈ S, w j g) * ∏ j ∈ Sᶜ, δ j := fun g => by
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    exact Finset.prod_congr rfl fun j hj => hout j (Finset.mem_compl.1 hj) g
  simp_rw [e, ← mul_assoc, ← Finset.sum_mul, hin, mul_assoc, Finset.prod_mul_prod_compl]

variable (p n : ℕ)

/-- **Entrywise form of a component identity**: if `Σ_g x_g compMat(M_g) = ε • 1`, then the
corresponding identity holds for products of factor-matrix entries at all coordinates. -/
theorem comp_identity (supp : Finset G) (x : G → K) (M : G → ℕ → Matrix (Fin n) (Fin n) K)
    (cc : Component) (ε : K)
    (h : ∑ g ∈ supp, x g • compMat p (fun _ => n) (M g) cc = ε • 1) (a b : Fin cc.length → Fin n) :
    ∑ g ∈ supp, x g * ∏ k, factorMat p (fun _ => n) (M g) (cc.get k) (a k) (b k) =
      ε * ∏ k, (if a k = b k then 1 else 0) := by
  obtain ⟨xa, rfl⟩ := compDec_surjective n cc a
  obtain ⟨ya, rfl⟩ := compDec_surjective n cc b
  have h' := congrArg (fun A => A xa ya) h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h'
  simp only [compMat_apply] at h'
  rw [h', Fintype.prod_boole]
  congr 1
  by_cases hxy : xa = ya
  · subst hxy; simp
  · have : ¬∀ k, compDec n cc xa k = compDec n cc ya k := fun hk =>
      hxy (compDec_injective n cc (funext hk))
    simp [hxy, this]

/-- The component identity for the factors `F j`, `j ∈ S` (in the order of `S.equivFin`), in the
form of a product over `S`. -/
theorem comp_identity_finset {q : ℕ} (supp : Finset G) (x : G → K)
    (M : G → ℕ → Matrix (Fin n) (Fin n) K) (F : Fin q → Factor) (S : Finset (Fin q)) (ε : K)
    (h : ∑ g ∈ supp, x g • compMat p (fun _ => n) (M g)
      (List.ofFn fun k : Fin S.card => F (S.equivFin.symm k)) = ε • 1)
    (a b : Fin q → Fin n) :
    ∑ g ∈ supp, x g * ∏ j ∈ S, factorMat p (fun _ => n) (M g) (F j) (a j) (b j) =
      ε * ∏ j ∈ S, (if a j = b j then 1 else 0) := by
  set cc := List.ofFn fun k : Fin S.card => F (S.equivFin.symm k)
  have hlen : cc.length = S.card := List.length_ofFn
  let e : Fin cc.length ≃ S := (finCongr hlen).trans S.equivFin.symm
  have hget : ∀ k, cc.get k = F (e k) := fun k => by
    simp only [cc, List.get_ofFn]
    rfl
  have := comp_identity p n supp x M cc ε h (fun k => a (e k)) (fun k => b (e k))
  simp only [hget] at this
  have e1 : ∀ g, ∏ j ∈ S, factorMat p (fun _ => n) (M g) (F j) (a j) (b j) =
      ∏ k, factorMat p (fun _ => n) (M g) (F (e k)) (a (e k)) (b (e k)) := fun g => by
    rw [← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  have e2 : ∏ j ∈ S, (if a j = b j then (1 : K) else 0) =
      ∏ k, (if a (e k) = b (e k) then (1 : K) else 0) := by
    rw [← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  simp only [e1, e2]
  exact this

end Split

end GroupIso.Classical.P6bPrSteps
