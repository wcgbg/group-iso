import GroupIso.Classical.Pairing.Steps

/-!
# Helpers for `binary_distinct_factors`: transvection pairs and separation

Helpers for `GroupIso.Classical.binary_distinct_factors` (`tensor:binary-insertion-support`), in the
namespace `GroupIso.Classical.P6bPrCubA`.

* `tpair v w p q = (1 + v pᵀ)(1 + w qᵀ)`: a product of two transvections with
  `p·v = q·w = 0` and `p·w = q·v = 1` (`TQ`). In characteristic 2 it has order dividing three
  (`tpair_pow_three`), it moves `u` unless `p·u = q·u = 0` (`tpair_fix`), and its transpose is
  again such a product (`tpair_transpose`).
* `Rich F`: every nonzero vector is moved by an element `g ∈ F.derived` with `g³ = 1`, and also
  by the transpose of such an element. `rich_twistDual`: then every nonzero vector of every
  Frobenius twist and dual is moved by such an element.
* `sep_lTensor`, `sep_rTensor`: if a family of endomorphisms of `X` has no common nonzero kernel
  vector, neither has the family of their tensor products with the identity.
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped TensorProduct

section TPair

variable {K : Type} [Field K] {n : ℕ}

/-- The transvection `1 + v pᵀ`. -/
def tv (v p : Fin n → K) : Matrix (Fin n) (Fin n) K := 1 + vecMulVec v p

theorem tv_mulVec (v p u : Fin n → K) : tv v p *ᵥ u = u + (p ⬝ᵥ u) • v := by
  rw [tv, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

theorem tv_transpose (v p : Fin n → K) : (tv v p)ᵀ = tv p v := by
  rw [tv, tv, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec]

theorem tv_map {L : Type} [Field L] (φ : K →+* L) (v p : Fin n → K) :
    (tv v p).map φ = tv (fun i => φ (v i)) (fun i => φ (p i)) := by
  ext i j
  simp [tv, Matrix.one_apply, vecMulVec_apply, apply_ite φ]

/-- The product of two transvections. -/
def tpair (v w p q : Fin n → K) : Matrix (Fin n) (Fin n) K := tv v p * tv w q

/-- The relations of a transvection pair. -/
def TQ (v w p q : Fin n → K) : Prop :=
  p ⬝ᵥ v = 0 ∧ q ⬝ᵥ w = 0 ∧ p ⬝ᵥ w = 1 ∧ q ⬝ᵥ v = 1

theorem tpair_mulVec {v w p q : Fin n → K} (h : p ⬝ᵥ w = 1) (u : Fin n → K) :
    tpair v w p q *ᵥ u = u + (q ⬝ᵥ u) • w + (p ⬝ᵥ u + q ⬝ᵥ u) • v := by
  rw [tpair, ← Matrix.mulVec_mulVec, tv_mulVec, tv_mulVec, dotProduct_add, dotProduct_smul, h,
    smul_eq_mul, mul_one]

/-- Two matrices with the same action on vectors are equal. -/
theorem mat_ext {M N : Matrix (Fin n) (Fin n) K} (h : ∀ u, M *ᵥ u = N *ᵥ u) : M = N := by
  apply Matrix.toLin'.injective
  exact LinearMap.ext fun u => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h]

theorem tpair_pow_three [CharP K 2] {v w p q : Fin n → K} (h : TQ v w p q) :
    tpair v w p q ^ 3 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h2' : (2 : K) = 0 := CharTwo.two_eq_zero
  apply mat_ext
  intro u
  rw [pow_succ, pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.one_mulVec, tpair_mulVec h3, tpair_mulVec h3, tpair_mulVec h3]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((2 * (p ⬝ᵥ u) + 4 * (q ⬝ᵥ u)) * w i +
    (4 * (p ⬝ᵥ u) + 6 * (q ⬝ᵥ u)) * v i) * h2'

/-- A vector fixed by a transvection pair is killed by `p` and `q`. -/
theorem tpair_fix {v w p q : Fin n → K} (h : TQ v w p q) {u : Fin n → K}
    (hu : tpair v w p q *ᵥ u = u) : p ⬝ᵥ u = 0 ∧ q ⬝ᵥ u = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [tpair_mulVec h3] at hu
  have e : (q ⬝ᵥ u) • w + (p ⬝ᵥ u + q ⬝ᵥ u) • v = 0 := by
    have := congrArg (fun x => x - u) hu
    simp only [sub_self] at this
    rw [← this]; abel
  have ep := congrArg (fun x => p ⬝ᵥ x) e
  have eq := congrArg (fun x => q ⬝ᵥ x) e
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4, dotProduct_zero]
    at ep eq
  refine ⟨?_, by linear_combination ep⟩
  linear_combination eq - ep

theorem tq_transpose {v w p q : Fin n → K} (h : TQ v w p q) : TQ q p w v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [dotProduct_comm, h2], by rw [dotProduct_comm, h1], by rw [dotProduct_comm, h3],
    by rw [dotProduct_comm, h4]⟩

theorem tpair_transpose (v w p q : Fin n → K) : (tpair v w p q)ᵀ = tpair q p w v := by
  rw [tpair, tpair, Matrix.transpose_mul, tv_transpose, tv_transpose]

theorem tpair_mul_self_mulVec_ne [CharP K 2] {v w p q : Fin n → K} (h : TQ v w p q)
    {u : Fin n → K} (hu : p ⬝ᵥ u ≠ 0 ∨ q ⬝ᵥ u ≠ 0) : tpair v w p q *ᵥ u ≠ u := by
  intro hf
  have := tpair_fix h hf
  rcases hu with hu | hu
  · exact hu this.1
  · exact hu this.2

/-- A matrix `M` with `M³ = 1` and `M² u = u` fixes `u`. -/
theorem fix_of_sq_fix {M : Matrix (Fin n) (Fin n) K} (h3 : M ^ 3 = 1) {u : Fin n → K}
    (hu : (M * M) *ᵥ u = u) : M *ᵥ u = u := by
  have h4 : M * M * (M * M) = M := by
    calc M * M * (M * M) = M ^ 3 * M := by rw [pow_succ, pow_succ, pow_one]; noncomm_ring
      _ = M := by rw [h3, Matrix.one_mul]
  calc M *ᵥ u = (M * M * (M * M)) *ᵥ u := by rw [h4]
    _ = u := by rw [← Matrix.mulVec_mulVec, hu, hu]

end TPair

/-! ## Rich families of elements of order three -/

section Rich

variable {K : Type} [Field K] {n : ℕ}

/-- Every nonzero vector is moved by some `g ∈ F.derived` with `g³ = 1`, and by the transpose of
some such element. -/
def Rich (F : ClForm K n) : Prop :=
  ∀ u : Fin n → K, u ≠ 0 →
    (∃ g ∈ F.derived, g ^ 3 = 1 ∧ (g : Matrix (Fin n) (Fin n) K) *ᵥ u ≠ u) ∧
    (∃ g ∈ F.derived, g ^ 3 = 1 ∧ (g : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ u ≠ u)

theorem twistHom_coe [Fintype K] [CharP K 2] (r : ℕ) (g : GL (Fin n) K) :
    (twistHom 2 n r g : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K 2 r) := rfl

theorem frob_bijective [Fintype K] [CharP K 2] (r : ℕ) :
    Function.Bijective (iterateFrobenius K 2 r) :=
  (Finite.injective_iff_bijective).1 (iterateFrobenius K 2 r).injective

/-- A Frobenius-mapped matrix moves `u` when the matrix moves the preimage of `u`. -/
theorem map_frob_moves [Fintype K] [CharP K 2] (r : ℕ) (M : Matrix (Fin n) (Fin n) K)
    {u₀ : Fin n → K} (h : M *ᵥ u₀ ≠ u₀) :
    M.map (iterateFrobenius K 2 r) *ᵥ (fun i => iterateFrobenius K 2 r (u₀ i)) ≠
      fun i => iterateFrobenius K 2 r (u₀ i) := by
  intro he
  apply h
  funext i
  have e2 := RingHom.map_mulVec (iterateFrobenius K 2 r) M u₀ i
  exact (frob_bijective r).1 (e2.trans (congrFun he i))

theorem rich_twistDual [Fintype K] [CharP K 2] {F : ClForm K n} (hF : Rich F) (r : ℕ)
    (d : Bool) {u : Fin n → K} (hu : u ≠ 0) :
    ∃ g ∈ F.derived, g ^ 3 = 1 ∧ (twistDualHom 2 n r d g : Matrix (Fin n) (Fin n) K) *ᵥ u ≠ u := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin n → K, (fun i => iterateFrobenius K 2 r (u₀ i)) = u :=
    ⟨fun i => Function.surjInv (frob_bijective (K := K) r).2 (u i),
      funext fun i => Function.surjInv_eq _ _⟩
  have hu₀0 : u₀ ≠ 0 := by
    rintro rfl
    apply hu
    rw [← hu₀]
    funext i
    simp
  obtain ⟨⟨g, hg, hg3, hmv⟩, ⟨g', hg', hg'3, hmv'⟩⟩ := hF u₀ hu₀0
  cases d with
  | false =>
    refine ⟨g, hg, hg3, ?_⟩
    simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte, twistHom_coe]
    rw [← hu₀]
    exact map_frob_moves r _ hmv
  | true =>
    refine ⟨g', hg', hg'3, ?_⟩
    simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply]
    intro he
    -- `(t⁻¹)ᵀ u = u` gives `tᵀ u = u` for `t` the twist of `g'`
    set t := twistHom 2 n r g'
    have hd : (dualHom n t : Matrix (Fin n) (Fin n) K) =
        ((t⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl
    rw [hd] at he
    have hinv : (t : Matrix (Fin n) (Fin n) K)ᵀ * ((t⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
        = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]
    have ht : (t : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ u = u := by
      conv_lhs => rw [← he]
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have htt : (t : Matrix (Fin n) (Fin n) K)ᵀ =
        ((g' : Matrix (Fin n) (Fin n) K)ᵀ).map (iterateFrobenius K 2 r) := by
      rw [twistHom_coe, Matrix.transpose_map]
    rw [htt, ← hu₀] at ht
    exact map_frob_moves r _ hmv' ht

end Rich

/-! ## Separation in tensor products -/

section Sep

variable {K : Type} [Field K] {W X : Type} [AddCommGroup W] [Module K W] [AddCommGroup X]
  [Module K X] [FiniteDimensional K W] {A : Type}

/-- If a family of endomorphisms of `X` has no common nonzero kernel vector, neither has the
family `id_W ⊗ π_a` on `W ⊗ X`. -/
theorem sep_lTensor (π : A → Module.End K X) (hπ : ∀ x, (∀ a, π a x = 0) → x = 0)
    (y : W ⊗[K] X) (hy : ∀ a, LinearMap.lTensor W (π a) y = 0) : y = 0 := by
  classical
  let b := Module.finBasis K W
  let e := TensorProduct.equivFinsuppOfBasisLeft (M := W) (N := X) b
  have hcomm : ∀ (f : Module.End K X) (z : W ⊗[K] X) (i : Fin (Module.finrank K W)),
      e (LinearMap.lTensor W f z) i = f (e z i) := by
    intro f z i
    induction z using TensorProduct.inductionOn with
    | tmul w x =>
      simp [e, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have : e y = 0 := by
    ext i
    refine hπ _ fun a => ?_
    rw [← hcomm, hy a, map_zero, Finsupp.zero_apply]
  simpa using congrArg e.symm this

omit [FiniteDimensional K W] in
/-- The same for `π_a ⊗ id_W` on `X ⊗ W`. -/
theorem sep_rTensor [FiniteDimensional K W] (π : A → Module.End K X)
    (hπ : ∀ x, (∀ a, π a x = 0) → x = 0) (y : X ⊗[K] W)
    (hy : ∀ a, LinearMap.rTensor W (π a) y = 0) : y = 0 := by
  have key : ∀ (f : Module.End K X) (z : X ⊗[K] W), TensorProduct.comm K X W
      (LinearMap.rTensor W f z) = LinearMap.lTensor W f (TensorProduct.comm K X W z) := by
    intro f z
    induction z using TensorProduct.inductionOn with
    | tmul x w => simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h := sep_lTensor (W := W) π hπ (TensorProduct.comm K X W y) fun a => by
    rw [← key, hy a, map_zero]
  simpa using h

end Sep

end GroupIso.Classical.P6bPrCubA
