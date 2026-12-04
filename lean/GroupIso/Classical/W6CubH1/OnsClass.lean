import GroupIso.Classical.W6CubH1.OnsQuot

/-!
# The quotient radical of the nonsplit orthogonal parabolic: maps from `W_a` (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. The Levi subgroup `L₀ × S` acts on the quotient radical parameters
`X ∈ Hom_K(Z, A) = Mat_{m×2}(K)` by `X ↦ A X T⁻¹` (`κQ`: the contragredient of `S` on `Z`).

* `G_equivA`, `G_equivS`: the coordinates of a fixed tensor of `W_a^* ⊗ T` are equivariant;
* `PZ₁_equiv` etc.: the coordinates of the special products of blocks under the Levi;
* `schur₁` etc.: on a special product of blocks the coordinate map is
  `X ↦ X_i(μ)` with one coefficient tensor `μ ∈ Z ⊗ Z ⊗ Z` ("`F(X) = X_1(b_1) + X_2(b_2) +
  X_3(b_3)`, `b_i ∈ (Z^{[a_1]} ⊗ Z^{[a_2]} ⊗ Z^{[a_3]})^S`", `tensor:omega-cubic-cohomology`), and `μ` is
  `S`-fixed (`sactC`); it vanishes unless the twists agree (`twist_schur`, through `SL_m(K)`);
* `quo_nomap_ons`: outside weight four a map from the quotient parameters lies in `J`
  (`tensor:omega-cubic-cohomology`); `quo_wt4_ons`: in weight four it is `Σ_i X_i(b_i)` modulo `J` with
  `S`-fixed `b_i`.

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section DualTwist

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
theorem dualHom_dualHom (X : GL (Fin n) K) : dualHom n (dualHom n X) = X := by
  apply Units.ext
  change Matrix.transpose (((dualHom n X)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = _
  rw [← map_inv]
  change Matrix.transpose (Matrix.transpose (((X⁻¹)⁻¹ : GL (Fin n) K) :
    Matrix (Fin n) (Fin n) K)) = _
  simp

theorem twistHom_dualHom (a : ℕ) (T : GL (Fin n) K) :
    twistHom 2 n a (dualHom n T) = dualHom n (twistHom 2 n a T) := by
  apply Units.ext
  change ((((dualHom n T : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)).map
      (iterateFrobenius K 2 a) =
    Matrix.transpose ((((twistHom 2 n a T)⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)
  rw [← map_inv]
  change (Matrix.transpose (((T⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)).map _ =
    Matrix.transpose ((((T⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K).map _)
  rw [Matrix.transpose_map]

theorem twistDual_dual (a : ℕ) (T : GL (Fin n) K) :
    twistDualHom 2 n a true (dualHom n T) = twistHom 2 n a T := by
  simp only [twistDualHom, ite_true, MonoidHom.comp_apply]
  rw [twistHom_dualHom, dualHom_dualHom]

theorem tw_one' (a : ℕ) : tw a (1 : GL (Fin n) K) = 1 := by simp [tw]

theorem tw_dual_transpose (a : ℕ) (T : GL (Fin n) K) :
    (tw a (dualHom n T))ᵀ = (((twistHom 2 n a T)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  rw [tw, twistHom_dualHom]
  change Matrix.transpose (Matrix.transpose _) = _
  rw [Matrix.transpose_transpose]

end DualTwist

section Setting

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} {L₀ : Subgroup (GL (Fin m) K)}
  {S : Type} [CommGroup S] {ν : S →* GL (Fin 2) K}

/-- The action of `L₀ × S` on the second index of the quotient parameters: `T ↦ T^{-t}`. -/
noncomputable abbrev κQ (L₀ : Subgroup (GL (Fin m) K)) (ν : S →* GL (Fin 2) K) :
    (L₀ × S) →* GL (Fin 2) K :=
  (dualHom 2).comp (φZ L₀ ν)

omit [Fintype K] in
theorem basic_κQ (a : ℕ) : basic 2 (κQ L₀ ν) (a + 0, true) = bZ L₀ ν (a, false) := by
  refine MonoidHom.ext fun g => ?_
  change matRep (twistDualHom 2 2 (a + 0) true) (dualHom 2 (ν g.2)) =
    matRep (twistDualHom 2 2 a false) (ν g.2)
  refine LinearMap.ext fun v => ?_
  rw [matRep_apply, matRep_apply, add_zero, twistDual_dual]
  rfl

omit [Fintype K] in
theorem parQ_eq (a : ℕ) :
    tp (basic 2 (φA L₀ S) (a, true)) (basic 2 (κQ L₀ ν) (a + 0, true)) = parQ L₀ ν a := by
  rw [basic_κQ]

variable {V V₁ V₂ V₃ : Type} [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

omit [Fintype K] in
theorem upZ_blk {ρ : Representation K (L₀ × S) V} {e} {a b : ℕ} (h : IsBlockZ L₀ ν ρ e a b)
    (g : L₀ × S) (v : V) : upZ e (ρ g v) = tw a (g.1 : GL (Fin m) K) *ᵥ upZ e v :=
  congrArg Prod.fst (h g v)

omit [Fintype K] in
theorem miZ_blk {ρ : Representation K (L₀ × S) V} {e} {a b : ℕ} (h : IsBlockZ L₀ ν ρ e a b)
    (g : L₀ × S) (v : V) : miZ e (ρ g v) = tw a (ν g.2) *ᵥ miZ e v :=
  congrArg (fun x => x.2.1) (h g v)

variable {ρ₁ : Representation K (L₀ × S) V₁} {ρ₂ : Representation K (L₀ × S) V₂}
  {ρ₃ : Representation K (L₀ × S) V₃} {e₁ : V₁ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))}
  {e₂ : V₂ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))}
  {e₃ : V₃ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}

omit [Fintype K] [CharP K 2] in
theorem mulVec_mul3 (M : Matrix (Fin m) (Fin m) K) (N P : Matrix (Fin 2) (Fin 2) K)
    (x : Fin m → K) (y z : Fin 2 → K) (k : Fin m) (r t : Fin 2) :
    (M *ᵥ x) k * ((N *ᵥ y) r * (P *ᵥ z) t) =
      ∑ l, ∑ r', ∑ t', M k l * (N r r' * (P t t' * (x l * (y r' * z t')))) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  ring

omit [Fintype K] in
theorem PZ₁_equiv (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (g : L₀ × S) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) (k : Fin m)
    (r t : Fin 2) :
    PZ₁ e₁ e₂ e₃ k r t (tp ρ₁ (tp ρ₂ ρ₃) g w) = ∑ l, ∑ r', ∑ t', tw a₁ (g.1 : GL (Fin m) K) k l *
      (tw a₂ (ν g.2) r r' * (tw a₃ (ν g.2) t t' * PZ₁ e₁ e₂ e₃ l r' t' w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [tp_apply, TensorProduct.map_tmul, PZ₁_tmul, upZ_blk h₁, miZ_blk h₂, miZ_blk h₃]
      exact mulVec_mul3 _ _ _ _ _ _ _ _ _
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]

omit [Fintype K] in
theorem PZ₂_equiv (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (g : L₀ × S) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) (k : Fin m)
    (r t : Fin 2) :
    PZ₂ e₁ e₂ e₃ k r t (tp ρ₁ (tp ρ₂ ρ₃) g w) = ∑ l, ∑ r', ∑ t', tw a₂ (g.1 : GL (Fin m) K) k l *
      (tw a₁ (ν g.2) r r' * (tw a₃ (ν g.2) t t' * PZ₂ e₁ e₂ e₃ l r' t' w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [tp_apply, TensorProduct.map_tmul, PZ₂_tmul, miZ_blk h₁, upZ_blk h₂, miZ_blk h₃]
      rw [show ∀ (x y z : K), x * (y * z) = y * (x * z) from fun _ _ _ => by ring,
        mulVec_mul3]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r' _ =>
        Finset.sum_congr rfl fun t' _ => ?_
      ring
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]

omit [Fintype K] in
theorem PZ₃_equiv (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (g : L₀ × S) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) (k : Fin m)
    (r t : Fin 2) :
    PZ₃ e₁ e₂ e₃ k r t (tp ρ₁ (tp ρ₂ ρ₃) g w) = ∑ l, ∑ r', ∑ t', tw a₃ (g.1 : GL (Fin m) K) k l *
      (tw a₁ (ν g.2) r r' * (tw a₂ (ν g.2) t t' * PZ₃ e₁ e₂ e₃ l r' t' w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      simp only [tp_apply, TensorProduct.map_tmul, PZ₃_tmul, miZ_blk h₁, miZ_blk h₂, upZ_blk h₃]
      rw [show ∀ (x y z : K), x * (y * z) = z * (x * y) from fun _ _ _ => by ring,
        mulVec_mul3]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r' _ =>
        Finset.sum_congr rfl fun t' _ => ?_
      ring
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]


/-! ### Coefficients of the special maps -/

section Coef

variable (e₁ e₂ e₃)

omit [Fintype K] [CharP K 2] in
theorem mulVec_ev_apply (Y : Matrix (Fin m) (Fin 2) K) (p : Fin 2) (k : Fin m) :
    (Y *ᵥ (ev p : Fin 2 → K)) k = Y k p := by
  simp [ev, Matrix.mulVec_single]

omit [Fintype K] [CharP K 2] in
theorem PZ₁_ιZ₁ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) (k : Fin m) (r t : Fin 2) :
    PZ₁ e₁ e₂ e₃ k r t (ιZ₁ e₁ e₂ e₃ Y b) = ∑ q, Y k q * b q r t := by
  simp only [ιZ₁, map_sum, map_smul, PZ₁_tmul, upZ_uZ, miZ_zZ, mulVec_ev_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [ev, Pi.single_apply, mul_comm]

omit [Fintype K] [CharP K 2] in
theorem PZ₂_ιZ₂ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) (k : Fin m) (r t : Fin 2) :
    PZ₂ e₁ e₂ e₃ k r t (ιZ₂ e₁ e₂ e₃ Y b) = ∑ q, Y k q * b r q t := by
  simp only [ιZ₂, map_sum, map_smul, PZ₂_tmul, upZ_uZ, miZ_zZ, mulVec_ev_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r (fun p _ hp => by simp [ev, Pi.single_apply, Ne.symm hp]) (by simp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [ev, Pi.single_apply, mul_comm]

omit [Fintype K] [CharP K 2] in
theorem PZ₃_ιZ₃ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) (k : Fin m) (r t : Fin 2) :
    PZ₃ e₁ e₂ e₃ k r t (ιZ₃ e₁ e₂ e₃ Y b) = ∑ q, Y k q * b r t q := by
  simp only [ιZ₃, map_sum, map_smul, PZ₃_tmul, upZ_uZ, miZ_zZ, mulVec_ev_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r (fun p _ hp => by simp [ev, Pi.single_apply, Ne.symm hp]) (by simp)]
  rw [Finset.sum_eq_single t (fun p _ hp => by simp [ev, Ne.symm hp]) (by simp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [ev, mul_comm]

omit [Fintype K] [CharP K 2] in
theorem Qb3_ιZ₁ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) :
    Qb3 e₁ e₂ e₃ (2, 1, 1) (ιZ₁ e₁ e₂ e₃ Y b) = ιZ₁ e₁ e₂ e₃ Y b := by
  simp only [ιZ₁, map_sum, map_smul, Qb3, TensorProduct.map_tmul, bq3_uZ, bq3_zZ]

omit [Fintype K] [CharP K 2] in
theorem Qb3_ιZ₂ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) :
    Qb3 e₁ e₂ e₃ (1, 2, 1) (ιZ₂ e₁ e₂ e₃ Y b) = ιZ₂ e₁ e₂ e₃ Y b := by
  simp only [ιZ₂, map_sum, map_smul, Qb3, TensorProduct.map_tmul, bq3_uZ, bq3_zZ]

omit [Fintype K] [CharP K 2] in
theorem Qb3_ιZ₃ (Y : Matrix (Fin m) (Fin 2) K) (b : Cf K) :
    Qb3 e₁ e₂ e₃ (1, 1, 2) (ιZ₃ e₁ e₂ e₃ Y b) = ιZ₃ e₁ e₂ e₃ Y b := by
  simp only [ιZ₃, map_sum, map_smul, Qb3, TensorProduct.map_tmul, bq3_uZ, bq3_zZ]

omit [Fintype K] [CharP K 2] in
theorem ιZ₁_add (Y : Matrix (Fin m) (Fin 2) K) (b b' : Cf K) :
    ιZ₁ e₁ e₂ e₃ Y (b + b') = ιZ₁ e₁ e₂ e₃ Y b + ιZ₁ e₁ e₂ e₃ Y b' := by
  simp only [ιZ₁, Pi.add_apply, add_smul, Finset.sum_add_distrib]

omit [Fintype K] [CharP K 2] in
theorem ιZ₂_add (Y : Matrix (Fin m) (Fin 2) K) (b b' : Cf K) :
    ιZ₂ e₁ e₂ e₃ Y (b + b') = ιZ₂ e₁ e₂ e₃ Y b + ιZ₂ e₁ e₂ e₃ Y b' := by
  simp only [ιZ₂, Pi.add_apply, add_smul, Finset.sum_add_distrib]

omit [Fintype K] [CharP K 2] in
theorem ιZ₃_add (Y : Matrix (Fin m) (Fin 2) K) (b b' : Cf K) :
    ιZ₃ e₁ e₂ e₃ Y (b + b') = ιZ₃ e₁ e₂ e₃ Y b + ιZ₃ e₁ e₂ e₃ Y b' := by
  simp only [ιZ₃, Pi.add_apply, add_smul, Finset.sum_add_distrib]

omit [Fintype K] [CharP K 2] in
theorem ιZ₁_zero (Y : Matrix (Fin m) (Fin 2) K) : ιZ₁ e₁ e₂ e₃ Y 0 = 0 := by simp [ιZ₁]

omit [Fintype K] [CharP K 2] in
theorem ιZ₂_zero (Y : Matrix (Fin m) (Fin 2) K) : ιZ₂ e₁ e₂ e₃ Y 0 = 0 := by simp [ιZ₂]

omit [Fintype K] [CharP K 2] in
theorem ιZ₃_zero (Y : Matrix (Fin m) (Fin 2) K) : ιZ₃ e₁ e₂ e₃ Y 0 = 0 := by simp [ιZ₃]

end Coef

/-- The action of `S` on the coefficients of `Z ⊗ Z ⊗ Z`. -/
noncomputable def sactC (T₁ T₂ T₃ : Matrix (Fin 2) (Fin 2) K) (b : Cf K) : Cf K :=
  fun p₁ p₂ p₃ => ∑ q₁, ∑ q₂, ∑ q₃, T₁ p₁ q₁ * (T₂ p₂ q₂ * (T₃ p₃ q₃ * b q₁ q₂ q₃))

omit [Fintype K] [CharP K 2] in
theorem sactC_add (T₁ T₂ T₃ : Matrix (Fin 2) (Fin 2) K) (b b' : Cf K) :
    sactC T₁ T₂ T₃ (b + b') = sactC T₁ T₂ T₃ b + sactC T₁ T₂ T₃ b' := by
  funext p₁ p₂ p₃
  simp only [sactC, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype K] [CharP K 2] in
theorem sactC_zero (T₁ T₂ T₃ : Matrix (Fin 2) (Fin 2) K) : sactC T₁ T₂ T₃ 0 = 0 := by
  funext p₁ p₂ p₃
  simp [sactC]

omit [Fintype K] [CharP K 2] in
theorem tw_mul_single (M : Matrix (Fin m) (Fin m) K) (j : Fin m) (q : Fin 2) :
    M * (Matrix.single j q (1 : K) : Matrix (Fin m) (Fin 2) K) =
      ∑ l, M l j • (Matrix.single l q (1 : K) : Matrix (Fin m) (Fin 2) K) := by
  ext p c
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hc : q = c
  · simp [hc, Finset.sum_ite_eq, eq_comm]
  · simp [hc]

/-! ### Schur's lemma on the special products of blocks -/

section Schur

variable (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
  (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (a : ℕ)
  (y : ((Fin m → K) ⊗[K] (Fin 2 → K)) ⊗[K] (V₁ ⊗[K] (V₂ ⊗[K] V₃)))
  (hy : ∀ g, tp (tp (basic 2 (φA L₀ S) (a, true)) (basic 2 (κQ L₀ ν) (a + 0, true)))
    (tp ρ₁ (tp ρ₂ ρ₃)) g y = y)
include hy

omit [Fintype K] in
theorem G_equivA (A : L₀) (X : Matrix (Fin m) (Fin 2) K) :
    coordMapR y (tw a (A : GL (Fin m) K) * X) = tp ρ₁ (tp ρ₂ ρ₃) (A, 1) (coordMapR y X) := by
  have h := fixed_rect_equiv (tp ρ₁ (tp ρ₂ ρ₃)) (φA L₀ S) (κQ L₀ ν) a (a + 0) y hy (A, 1) X
  have hk : κQ L₀ ν (A, 1) = 1 := by simp [κQ]
  rwa [hk, tw_one', Matrix.transpose_one, Matrix.mul_one] at h

omit [Fintype K] in
theorem G_equivS (t : S) (X : Matrix (Fin m) (Fin 2) K) :
    coordMapR y (X * (((twistHom 2 2 a (ν t))⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) =
      tp ρ₁ (tp ρ₂ ρ₃) (1, t) (coordMapR y X) := by
  have h := fixed_rect_equiv (tp ρ₁ (tp ρ₂ ρ₃)) (φA L₀ S) (κQ L₀ ν) a (a + 0) y hy (1, t) X
  have hA : (φA L₀ S (1, t) : GL (Fin m) K) = 1 := by simp
  rw [hA, tw_one', Matrix.one_mul, show κQ L₀ ν (1, t) = dualHom 2 (ν t) from rfl,
    tw_dual_transpose, add_zero] at h
  exact h

omit [Fintype K] hy [CharP K 2] in
theorem G_lin (X : Matrix (Fin m) (Fin 2) K) (F : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K) :
    F (coordMapR y X) = ∑ j, ∑ q, X j q * F (coordMapR y (Matrix.single j q 1)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single j q (X j q) = X j q • Matrix.single j q (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul]

include h₁ h₂ h₃ in
omit [Fintype K] in
/-- **Schur's lemma in position one** (`tensor:omega-cubic-cohomology`, "Uniqueness follows by varying every
coordinate functional `Z → K` in the corresponding output coordinate of `A`"). -/
theorem schur₁ (hm : 2 ≤ m) (hSL : slG K m ≤ L₀) : ∃ μ : Cf K,
    (∀ Y k r t, PZ₁ e₁ e₂ e₃ k r t (coordMapR y Y) = ∑ q, Y k q * μ q r t) ∧
      ∀ q r t, μ q r t ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c = iterateFrobenius K 2 a₁ c := by
  classical
  have key : ∀ q r t, ∃ μ : K, (∀ k j, PZ₁ e₁ e₂ e₃ k r t (coordMapR y (Matrix.single j q 1)) =
      if k = j then μ else 0) ∧ (μ ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c =
        iterateFrobenius K 2 a₁ c) := by
    intro q r t
    set M : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun k j => PZ₁ e₁ e₂ e₃ k r t (coordMapR y (Matrix.single j q 1)) with hMdef
    have hM : ∀ A : GL (Fin m) K, A ∈ slG K m → M * tw a A = tw a₁ A * M := by
      intro A hA
      ext k j
      have e1 : (M * tw a A) k j =
          PZ₁ e₁ e₂ e₃ k r t (coordMapR y (tw a A * (Matrix.single j q (1 : K) : Matrix (Fin m) (Fin 2) K))) := by
        rw [tw_mul_single, map_sum, map_sum]
        simp only [Matrix.mul_apply, hMdef, Matrix.of_apply, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      have e2 := G_equivA a y hy (S := S) (ν := ν) ⟨A, hSL hA⟩ (Matrix.single j q (1 : K))
      rw [e1, e2, PZ₁_equiv h₁ h₂ h₃]
      simp only [map_one, tw_one', Matrix.one_apply, Matrix.mul_apply, hMdef, Matrix.of_apply]
      simp [Finset.sum_ite_eq]
    obtain ⟨μ, hμ, hfrob⟩ := twist_schur hm M a a₁ hM
    refine ⟨μ, fun k j => ?_, hfrob⟩
    have := congrFun (congrFun hμ k) j
    simp only [hMdef, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [this]
    split_ifs <;> simp
  choose μ hμ hfr using key
  refine ⟨fun q r t => μ q r t, fun Y k r t => ?_, hfr⟩
  rw [G_lin y Y]
  simp only [hμ]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

include h₁ h₂ h₃ in
omit [Fintype K] in
/-- **Schur's lemma in position two**. -/
theorem schur₂ (hm : 2 ≤ m) (hSL : slG K m ≤ L₀) : ∃ μ : Cf K,
    (∀ Y k r t, PZ₂ e₁ e₂ e₃ k r t (coordMapR y Y) = ∑ q, Y k q * μ r q t) ∧
      ∀ q r t, μ r q t ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c = iterateFrobenius K 2 a₂ c := by
  classical
  have key : ∀ q r t, ∃ μ : K, (∀ k j, PZ₂ e₁ e₂ e₃ k r t (coordMapR y (Matrix.single j q 1)) =
      if k = j then μ else 0) ∧ (μ ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c =
        iterateFrobenius K 2 a₂ c) := by
    intro q r t
    set M : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun k j => PZ₂ e₁ e₂ e₃ k r t (coordMapR y (Matrix.single j q 1)) with hMdef
    have hM : ∀ A : GL (Fin m) K, A ∈ slG K m → M * tw a A = tw a₂ A * M := by
      intro A hA
      ext k j
      have e1 : (M * tw a A) k j =
          PZ₂ e₁ e₂ e₃ k r t (coordMapR y (tw a A * (Matrix.single j q (1 : K) : Matrix (Fin m) (Fin 2) K))) := by
        rw [tw_mul_single, map_sum, map_sum]
        simp only [Matrix.mul_apply, hMdef, Matrix.of_apply, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      have e2 := G_equivA a y hy (S := S) (ν := ν) ⟨A, hSL hA⟩ (Matrix.single j q (1 : K))
      rw [e1, e2, PZ₂_equiv h₁ h₂ h₃]
      simp only [map_one, tw_one', Matrix.one_apply, Matrix.mul_apply, hMdef, Matrix.of_apply]
      simp [Finset.sum_ite_eq]
    obtain ⟨μ, hμ, hfrob⟩ := twist_schur hm M a a₂ hM
    refine ⟨μ, fun k j => ?_, hfrob⟩
    have := congrFun (congrFun hμ k) j
    simp only [hMdef, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [this]
    split_ifs <;> simp
  choose μ hμ hfr using key
  refine ⟨fun r q t => μ q r t, fun Y k r t => ?_, fun q r t h => hfr q r t h⟩
  rw [G_lin y Y]
  simp only [hμ]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

include h₁ h₂ h₃ in
omit [Fintype K] in
/-- **Schur's lemma in position three**. -/
theorem schur₃ (hm : 2 ≤ m) (hSL : slG K m ≤ L₀) : ∃ μ : Cf K,
    (∀ Y k r t, PZ₃ e₁ e₂ e₃ k r t (coordMapR y Y) = ∑ q, Y k q * μ r t q) ∧
      ∀ q r t, μ r t q ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c = iterateFrobenius K 2 a₃ c := by
  classical
  have key : ∀ q r t, ∃ μ : K, (∀ k j, PZ₃ e₁ e₂ e₃ k r t (coordMapR y (Matrix.single j q 1)) =
      if k = j then μ else 0) ∧ (μ ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c =
        iterateFrobenius K 2 a₃ c) := by
    intro q r t
    set M : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun k j => PZ₃ e₁ e₂ e₃ k r t (coordMapR y (Matrix.single j q 1)) with hMdef
    have hM : ∀ A : GL (Fin m) K, A ∈ slG K m → M * tw a A = tw a₃ A * M := by
      intro A hA
      ext k j
      have e1 : (M * tw a A) k j =
          PZ₃ e₁ e₂ e₃ k r t (coordMapR y (tw a A * (Matrix.single j q (1 : K) : Matrix (Fin m) (Fin 2) K))) := by
        rw [tw_mul_single, map_sum, map_sum]
        simp only [Matrix.mul_apply, hMdef, Matrix.of_apply, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      have e2 := G_equivA a y hy (S := S) (ν := ν) ⟨A, hSL hA⟩ (Matrix.single j q (1 : K))
      rw [e1, e2, PZ₃_equiv h₁ h₂ h₃]
      simp only [map_one, tw_one', Matrix.one_apply, Matrix.mul_apply, hMdef, Matrix.of_apply]
      simp [Finset.sum_ite_eq]
    obtain ⟨μ, hμ, hfrob⟩ := twist_schur hm M a a₃ hM
    refine ⟨μ, fun k j => ?_, hfrob⟩
    have := congrFun (congrFun hμ k) j
    simp only [hMdef, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [this]
    split_ifs <;> simp
  choose μ hμ hfr using key
  refine ⟨fun r t q => μ q r t, fun Y k r t => ?_, fun q r t h => hfr q r t h⟩
  rw [G_lin y Y]
  simp only [hμ]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp


omit [Fintype K] in
include h₁ h₂ h₃ in
/-- **The coefficient tensor in position one is `S`-fixed** (`tensor:omega-cubic-cohomology`,
"all are one `S`-fixed tensor `b`"). -/
theorem inv₁ (hm : 1 ≤ m) (μ : Cf K)
    (hμ : ∀ Y k r t, PZ₁ e₁ e₂ e₃ k r t (coordMapR y Y) = ∑ q, Y k q * μ q r t)
    (hfr : ∀ q r t, μ q r t ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c = iterateFrobenius K 2 a₁ c)
    (s : S) : sactC (tw a₁ (ν s)) (tw a₂ (ν s)) (tw a₃ (ν s)) μ = μ := by
  classical
  by_cases h0 : μ = 0
  · rw [h0, sactC_zero]
  obtain ⟨q₀, r₀, t₀, hne⟩ : ∃ q r t, μ q r t ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (funext fun q => funext fun r => funext fun t => h q r t)
  have hfrob := hfr q₀ r₀ t₀ hne
  have htw : tw a₁ (ν s) = tw a (ν s) := by
    ext i j
    simp [tw, twistHom, hfrob]
  set k₀ : Fin m := ⟨0, by omega⟩
  set N : Matrix (Fin 2) (Fin 2) K := (((twistHom 2 2 a (ν s))⁻¹ : GL (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K) with hN
  have hTN : tw a (ν s) * N = 1 := by rw [hN, tw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hid : ∀ q r t, ∑ q', N q q' * μ q' r t =
      ∑ r', ∑ t', tw a₂ (ν s) r r' * (tw a₃ (ν s) t t' * μ q r' t') := by
    intro q r t
    have e := congrArg (PZ₁ e₁ e₂ e₃ k₀ r t)
      (G_equivS a y hy s (Matrix.single k₀ q (1 : K)))
    rw [PZ₁_equiv h₁ h₂ h₃, hμ] at e
    simp only [hμ, Matrix.single_mul_apply_same, one_mul] at e
    rw [e]
    have h1 : ((((1 : L₀ × S).1 : L₀) : GL (Fin m) K)) = 1 := rfl
    simp only [OneMemClass.coe_one, tw_one', Matrix.one_apply, Matrix.single_apply]
    simp [Finset.sum_ite_eq, ite_and]
  funext p r t
  simp only [sactC]
  have step : ∀ q₁, (∑ q₂, ∑ q₃, tw a₁ (ν s) p q₁ * (tw a₂ (ν s) r q₂ *
      (tw a₃ (ν s) t q₃ * μ q₁ q₂ q₃))) = tw a₁ (ν s) p q₁ * ∑ q', N q₁ q' * μ q' r t := by
    intro q₁
    rw [hid]
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun q₁ _ => step q₁]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.mul_apply, htw, hTN, Matrix.one_apply]
  simp

omit [Fintype K] hy in
/-- **The component in position one** (`tensor:omega-cubic-cohomology`). -/
theorem form₁ (μ : Cf K)
    (hμ : ∀ Y k r t, PZ₁ e₁ e₂ e₃ k r t (coordMapR y Y) = ∑ q, Y k q * μ q r t)
    (hfr : ∀ q r t, μ q r t ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c = iterateFrobenius K 2 a₁ c)
    (X : Matrix (Fin m) (Fin 2) K) :
    Qb3 e₁ e₂ e₃ (2, 1, 1) (coordMapR y (mtw a X)) = ιZ₁ e₁ e₂ e₃ (mtw a₁ X) μ := by
  rw [Qb3_211_Z, ← Qb3_ιZ₁, Qb3_211_Z]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun t _ => ?_
  rw [hμ, PZ₁_ιZ₁]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : μ q r t = 0
  · simp [h]
  · simp [mtw, hfr q r t h]

omit [Fintype K] hy in
/-- **The component in position two**. -/
theorem form₂ (μ : Cf K)
    (hμ : ∀ Y k r t, PZ₂ e₁ e₂ e₃ k r t (coordMapR y Y) = ∑ q, Y k q * μ r q t)
    (hfr : ∀ q r t, μ r q t ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c = iterateFrobenius K 2 a₂ c)
    (X : Matrix (Fin m) (Fin 2) K) :
    Qb3 e₁ e₂ e₃ (1, 2, 1) (coordMapR y (mtw a X)) = ιZ₂ e₁ e₂ e₃ (mtw a₂ X) μ := by
  rw [Qb3_121_Z, ← Qb3_ιZ₂, Qb3_121_Z]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun t _ => ?_
  rw [hμ, PZ₂_ιZ₂]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : μ r q t = 0
  · simp [h]
  · simp [mtw, hfr q r t h]

omit [Fintype K] hy in
/-- **The component in position three**. -/
theorem form₃ (μ : Cf K)
    (hμ : ∀ Y k r t, PZ₃ e₁ e₂ e₃ k r t (coordMapR y Y) = ∑ q, Y k q * μ r t q)
    (hfr : ∀ q r t, μ r t q ≠ 0 → ∀ c : K, iterateFrobenius K 2 a c = iterateFrobenius K 2 a₃ c)
    (X : Matrix (Fin m) (Fin 2) K) :
    Qb3 e₁ e₂ e₃ (1, 1, 2) (coordMapR y (mtw a X)) = ιZ₃ e₁ e₂ e₃ (mtw a₃ X) μ := by
  rw [Qb3_112_Z, ← Qb3_ιZ₃, Qb3_112_Z]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [hμ, PZ₃_ιZ₃]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : μ r t q = 0
  · simp [h]
  · simp [mtw, hfr q r t h]

end Schur

end Setting

end GroupIso.W6CubH1
