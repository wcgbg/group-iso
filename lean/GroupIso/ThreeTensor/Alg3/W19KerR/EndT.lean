import GroupIso.ThreeTensor.Alg3.W19KerR.Sub

/-!
# Simple subquotients of a conjugation module `∏_a End(V_a)`

Generic helpers for the first step of "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`: "Since
`Hom_{F_p}(X_{a,j}, X_{a,i}) ≅ X_{a,j}^* ⊗ X_{a,i}`, each of its composition factors occurs in a
tensor product of at most two such natural modules"), in the language of `W7Cubic.SQ`.

* `sq_map`: an equivariant linear map `π` with `N ∩ ker π ≤ P` carries a simple subquotient
  `N/P` isomorphically onto `π(N)/π(P)`.
* `sq_kernels`: for equivariant maps `π_i` (`i ∈ s`, a finite set) with no common kernel on `N`
  outside `s`, a nonzero simple subquotient `N/P` is isomorphic to one `N'/P'` with
  `N' ∩ ker π_i ≤ P'` for some `i ∈ s` (the Jordan–Hölder step for a direct product).
* `vmv`, `conj_tensor`: the outer product `v ⊗ w ↦ v wᵀ` is a linear isomorphism
  `F^n ⊗ F^n ≅ Matrix (Fin n) (Fin n) F` carrying `M ⊗ M^*` (`slotM`) to the conjugation
  `x ↦ M(g) x M(g)⁻¹`; `conj_tensor_idx`: the same along an equality of indices.
* `deg2M_of_proj`: if a representation `W` embeds equivariantly, by three maps `π_a`, into the
  modules `M_a ⊗ M_a^*`, every simple subquotient of `W` occurs in degree at most two
  (`Deg2M`) for the `M_a`.
-/

namespace GroupIso.W19KerR

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W9Cubic Matrix
open scoped TensorProduct

section Generic

variable {F G V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V']

/-- **A simple subquotient through an equivariant map** whose kernel meets `N` inside `P`. -/
theorem sq_map {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (π : V →ₗ[F] V')
    (hπ : ∀ g x, π (A g x) = B g (π x)) {N P : Submodule F V} (hs : SQ A N P)
    (hk : N ⊓ LinearMap.ker π ≤ P) :
    SQ B (N.map π) (P.map π) ∧ SQIso A N P B (N.map π) (P.map π) := by
  have hiso : SQIso A N P B (N.map π) (P.map π) := by
    refine ⟨π, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨fun h => ?_, fun h => ⟨x, h, rfl⟩⟩,
      fun y hy => ?_, fun g x _ => by simp [hπ]⟩
    · obtain ⟨y, hy, hxy⟩ := h
      have hm : x - y ∈ N ⊓ LinearMap.ker π :=
        ⟨N.sub_mem hx (hs.le hy), by simp [LinearMap.mem_ker, hxy]⟩
      have := P.add_mem (hk hm) hy
      simpa using this
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by simp⟩
  exact ⟨hs.of_sqIso hiso (Submodule.map_mono hs.le) (inv_map π hπ hs.invN)
    (inv_map π hπ hs.invP), hiso⟩

/-- **The Jordan–Hölder step for a direct product.** For equivariant maps `π_i`, if `N` lies in
the kernels of the `π_i` with `i ∉ s` and the `π_i` have no common kernel, a nonzero simple
subquotient `N/P` is isomorphic to a simple subquotient `N'/P'` with `N' ∩ ker π_i ≤ P'` for
some `i ∈ s`. -/
theorem sq_kernels {ι : Type*} [DecidableEq ι] {V' : ι → Type*} [∀ i, AddCommGroup (V' i)]
    [∀ i, Module F (V' i)] {A : G → V →ₗ[F] V} {B : ∀ i, G → V' i →ₗ[F] V' i}
    (π : ∀ i, V →ₗ[F] V' i) (hπ : ∀ i g x, π i (A g x) = B i g (π i x))
    (hinj : ∀ x, (∀ i, π i x = 0) → x = 0) (s : Finset ι) :
    ∀ N P : Submodule F V, SQ A N P → N ≠ P → (∀ x ∈ N, ∀ i ∉ s, π i x = 0) →
      ∃ i ∈ s, ∃ N' P' : Submodule F V, SQ A N' P' ∧ SQIso A N P A N' P' ∧
        N' ⊓ LinearMap.ker (π i) ≤ P' := by
  induction s using Finset.induction_on with
  | empty =>
    intro N P hs hne hN
    refine absurd ?_ hne
    have hbot : N = ⊥ := eq_bot_iff.2 fun x hx =>
      (Submodule.mem_bot F).2 (hinj x fun i => hN x hx i (Finset.notMem_empty i))
    exact le_antisymm (hbot ▸ bot_le) hs.le
  | insert j s hj ih =>
    intro N P hs hne hN
    by_cases hk : N ⊓ LinearMap.ker (π j) ≤ P
    · exact ⟨j, Finset.mem_insert_self j s, N, P, hs, W10Ax.sqIso_refl, hk⟩
    have hK : Inv A (LinearMap.ker (π j)) := inv_ker (π j) (hπ j)
    rcases hs.simple _ le_sup_right (sup_le inf_le_left hs.le) ((hs.invN.inf hK).sup hs.invP)
      with h | h
    · exact absurd (h ▸ le_sup_left) hk
    have hNle : N ≤ LinearMap.ker (π j) ⊔ P := h ▸ sup_le_sup_right inf_le_right P
    obtain ⟨hs₁, hiso₁⟩ := sq_inf hs hK hNle
    obtain ⟨i, hi, N', P', hs', hiso', hk'⟩ := ih _ _ hs₁ (ne_of_sqIso hs hne hiso₁)
      (fun x hx i hi => by
        by_cases hij : i = j
        · subst hij; exact hx.2
        · exact hN x hx.1 i (by simp [hij, hi]))
    exact ⟨i, Finset.mem_insert_of_mem hi, N', P', hs',
      sqIso_trans (inf_le_inf_right _ hs.le) hiso₁ hiso', hk'⟩

end Generic

section Outer

variable {F G : Type} [Field F] [Group G] {n : ℕ}

/-- **The outer product** `v ⊗ w ↦ v wᵀ`. -/
noncomputable def vmv (F : Type) [Field F] (n : ℕ) :
    (Fin n → F) ⊗[F] (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F :=
  TensorProduct.lift (LinearMap.mk₂ F vecMulVec
    (fun v v' w => by ext i j; simp [vecMulVec_apply, add_mul])
    (fun c v w => by ext i j; simp [vecMulVec_apply, mul_assoc])
    (fun v w w' => by ext i j; simp [vecMulVec_apply, mul_add])
    (fun c v w => by ext i j; simp [vecMulVec_apply, mul_left_comm]))

theorem vmv_tmul (v w : Fin n → F) : vmv F n (v ⊗ₜ w) = vecMulVec v w := rfl

theorem vmv_surjective : Function.Surjective (vmv F n) := by
  intro A
  refine ⟨∑ i, Pi.single i 1 ⊗ₜ A i, ?_⟩
  rw [map_sum]
  ext k l
  simp [vmv_tmul, vecMulVec_apply, Matrix.sum_apply, Pi.single_apply]

theorem vmv_bijective : Function.Bijective (vmv F n) := by
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 vmv_surjective,
    vmv_surjective⟩
  simp [Module.finrank_tensorProduct, Module.finrank_matrix]

/-- The outer product intertwines `M ⊗ M^*` with the conjugation by `M`. -/
theorem vmv_equivariant (M : G →* Matrix (Fin n) (Fin n) F) (g : G)
    (t : (Fin n → F) ⊗[F] (Fin n → F)) :
    vmv F n (((slotM M false).tprod (slotM M true)) g t) = M g * vmv F n t * M g⁻¹ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, vmv_tmul, vmv_tmul, slotM_apply,
      slotM_apply]
    simp only [Bool.false_eq_true, ite_false, ite_true, dualMat_apply]
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose]
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]

/-- **`End(F^n) ≅ F^n ⊗ (F^n)^*` as representations**: an injective linear map from the
conjugation module of `M` to `slotM M false ⊗ slotM M true`. -/
theorem conj_tensor (M : G →* Matrix (Fin n) (Fin n) F) :
    ∃ π : Matrix (Fin n) (Fin n) F →ₗ[F] (Fin n → F) ⊗[F] (Fin n → F),
      Function.Injective π ∧ ∀ g x, π (M g * x * M g⁻¹) =
        ((slotM M false).tprod (slotM M true)) g (π x) := by
  let e := LinearEquiv.ofBijective (vmv F n) vmv_bijective
  refine ⟨e.symm.toLinearMap, e.symm.injective, fun g x => ?_⟩
  apply e.injective
  change e (e.symm _) = vmv F n _
  rw [vmv_equivariant, LinearEquiv.apply_symm_apply]
  change _ = M g * e (e.symm x) * M g⁻¹
  rw [LinearEquiv.apply_symm_apply]

/-- `conj_tensor` along an equality of indices. -/
theorem conj_tensor_idx {d : ℕ → ℕ} (M : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) F)
    {i j : ℕ} (h : i = j) :
    ∃ π : Matrix (Fin (d i)) (Fin (d i)) F →ₗ[F] (Fin (d j) → F) ⊗[F] (Fin (d j) → F),
      Function.Injective π ∧ ∀ g x, π (M i g * x * M i g⁻¹) =
        ((slotM (M j) false).tprod (slotM (M j) true)) g (π x) := by
  subst h
  exact conj_tensor (M i)

/-- **Simple subquotients of a module embedded in `∏_a M_a ⊗ M_a^*` occur in degree at most
two** (`tensor:restriction-c-r`: `Hom(X, X') ≅ X^* ⊗ X'`, here with `X = X' = M_a`). -/
theorem deg2M_of_proj {d : Fin 3 → ℕ} (M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F)
    {W : Type} [AddCommGroup W] [Module F W] (σ : Representation F G W)
    (π : (a : Fin 3) → W →ₗ[F] (Fin (d a) → F) ⊗[F] (Fin (d a) → F))
    (hπ : ∀ a g x, π a (σ g x) = ((slotM (M a) false).tprod (slotM (M a) true)) g (π a x))
    (hinj : ∀ x, (∀ a, π a x = 0) → x = 0) {N P : Submodule F W}
    (hs : IsSimpleSubquot σ N P) : Deg2M M σ N P := by
  obtain ⟨hsq, hne⟩ := (isq_iff _ _ _).1 hs
  obtain ⟨a, -, N', P', hs', hiso, hk⟩ :=
    sq_kernels (A := fun g => σ g) π hπ hinj Finset.univ N P hsq hne
      (fun x _ i hi => absurd (Finset.mem_univ i) hi)
  obtain ⟨hs₂, hiso₂⟩ := sq_map (B := fun g => ((slotM (M a) false).tprod (slotM (M a) true)) g)
    (π a) (hπ a) hs' hk
  have hne' : N' ≠ P' := ne_of_sqIso hsq hne hiso
  refine Or.inr (Or.inr ⟨a, false, a, true, N'.map (π a), P'.map (π a),
    (isq_iff _ _ _).2 ⟨hs₂, ne_of_sqIso hs' hne' hiso₂⟩, sqIso_trans hs'.le hiso hiso₂⟩)

end Outer

end GroupIso.W19KerR
