import GroupIso.Classical.W6CubH1.Weights

/-!
# The pairing submodule is homogeneous (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`, "`J(T)` is homogeneous"; `tensor:omega-cubic-cohomology`), namespace `GroupIso.W6CubH1`. An invariant tensor `η` of
two factors of the classical group is in particular invariant under the Levi `SL_m(K) ≤ L`; its
upper-upper component lies in `E^{[a]} ⊗ E^{[b]}` and its lower-lower component in
`E^{[a']*} ⊗ E^{[b']*}`, which have no `SL_m(K)`-invariants (`family:finite-tensor-maps`,
`tensor_hom_zero_of_ne`, maps between tensor products of lengths `0` and `2`). Hence `η` has weight
one (`pair_homog`), and every weight projection maps `J(T)` into itself (`piW_mem_pairingSub`).

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section Pair

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

/-- The component of two basic factors. -/
def comp2 (s₁ s₂ : ℕ × Bool) : Component := [⟨0, s₁.2, s₁.1⟩, ⟨0, s₂.2, s₂.1⟩]

omit [Fintype K] in
/-- **Kronecker coordinates of two basic modules**. -/
theorem pair_glTensor_equiv {n : ℕ} {G : Type} [Group G] (φ : G →* GL (Fin n) K)
    (s₁ s₂ : ℕ × Bool) :
    ∃ e : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin (shapeDim (fun _ => n) [comp2 s₁ s₂]) → K),
      ∀ g x, e ((tp (basic 2 φ s₁) (basic 2 φ s₂)) g x) =
        glTensorRep (K := K) (F := K) 2 n [comp2 s₁ s₂] (φ g) (e x) := by
  let e₂ : (Fin n → K) ≃ₗ[K] (Fin (n * 1) → K) := kronOneE (LinearEquiv.refl K _)
  let e : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin (n * (n * 1)) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₂).trans (kronE K n (n * 1))
  refine ⟨e, fun g x => ?_⟩
  set A : ℕ × Bool → Matrix (Fin n) (Fin n) K :=
    fun s => ((twistDualHom 2 n s.1 s.2 (φ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hA : ∀ s v, basic 2 φ s g v = A s *ᵥ v := fun _ _ => rfl
  have h₂ : ∀ y, e₂ (basic 2 φ s₂ g y) = kron (A s₂) (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ e₂ y :=
    kronOneE_map _ _ _ fun y => hA s₂ y
  have h := kronE_coords (LinearEquiv.refl K (Fin n → K)) e₂ (basic 2 φ s₁ g) (basic 2 φ s₂ g)
    (A s₁) (kron (A s₂) 1) (fun y => hA s₁ y) h₂ x
  have hgl : ∀ v : Fin (n * (n * 1)) → K,
      glTensorRep (K := K) (F := K) 2 n [comp2 s₁ s₂] (φ g) v = kron (A s₁) (kron (A s₂) 1) *ᵥ v := by
    intro v
    let Fa := fun s : ℕ × Bool =>
      factorMat 2 (fun _ => n) (fun _ => glToF (F := K) n (φ g)) ⟨0, s.2, s.1⟩
    show Matrix.toLin' (blockSum (kron (Fa s₁) (kron (Fa s₂) (1 : Matrix (Fin 1) (Fin 1) K)))
      (1 : Matrix (Fin 0) (Fin 0) K)) v = _
    rw [blockSum_one_zero']
    simp only [Fa, factorMat_slot, Matrix.toLin'_apply, A]
  have : tp (basic 2 φ s₁) (basic 2 φ s₂) g x =
      TensorProduct.map (basic 2 φ s₁ g) (basic 2 φ s₂ g) x := rfl
  rw [this]
  exact h.trans (hgl (e x)).symm

/-- **No invariants in a tensor product of two covariant or two contravariant factors**
(`family:finite-tensor-maps`: the maps between tensor products of lengths `0` and
`2` vanish), for `SL_m(K) ≤ L`, `m ≥ 4`. -/
theorem pair_h0 {L0 : Subgroup (GL (Fin m) K)} (hSL : slG K m ≤ L0) (hm : 4 ≤ m) (a b : ℕ)
    (d : Bool) : H0Zero (tp (bas L0 (a, d)) (bas L0 (b, d))) := by
  obtain ⟨e, he⟩ := pair_glTensor_equiv (n := m) L0.subtype (a, d) (b, d)
  refine h0QuotZero_of_equiv _
    ((glTensorRep (K := K) (F := K) 2 m [comp2 (a, d) (b, d)]).comp L0.subtype) e he
    (N' := ⊤) (P' := ⊥) (fun _ => by simp) (mem_bot_iff_of_equiv e) ?_
  refine glTensor_H0Zero_of_hom_zero L0 (comp2 (a, d) (b, d)) fun φ hφ =>
    tensor_hom_zero_of_ne ?_ ?_ _ _ L0 hSL φ hφ
  · cases d <;> simp [comp2]
  · cases d <;> simp [comp2] <;> omega

end Pair

section Homog

variable {K : Type} [Field K] {m : ℕ} {G : Type} [Group G] {L0 : Subgroup (GL (Fin m) K)}
  [CharP K 2] {Vi Vj : Type} [AddCommGroup Vi] [Module K Vi] [AddCommGroup Vj] [Module K Vj]

/-- **Invariant tensors of two factors have weight one** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`). -/
theorem pair_homog (hH : ∀ a b d, H0Zero (tp (bas L0 (a, d)) (bas L0 (b, d)))) (ψ : L0 →* G)
    (ρi : Representation K G Vi) (ρj : Representation K G Vj) {ei ej} {ai bi aj bj : ℕ}
    (hi : IsBlock L0 (ρi.comp ψ) ei ai bi) (hj : IsBlock L0 (ρj.comp ψ) ej aj bj)
    (η : Vi ⊗[K] Vj) (hη : ∀ g, TensorProduct.map (ρi g) (ρj g) η = η) :
    TensorProduct.map (bq ei true) (bq ej true) η = 0 ∧
      TensorProduct.map (bq ei false) (bq ej false) η = 0 := by
  have gen : ∀ (fi : Vi →ₗ[K] (Fin m → K)) (fj : Vj →ₗ[K] (Fin m → K)) (si sj : ℕ × Bool),
      (∀ (A : L0) v, fi (ρi (ψ A) v) = bas L0 si A (fi v)) →
      (∀ (A : L0) v, fj (ρj (ψ A) v) = bas L0 sj A (fj v)) →
      H0Zero (tp (bas L0 si) (bas L0 sj)) → TensorProduct.map fi fj η = 0 := by
    intro fi fj si sj hfi hfj h0
    have hinv : ∀ A : L0, tp (bas L0 si) (bas L0 sj) A (TensorProduct.map fi fj η) =
        TensorProduct.map fi fj η := by
      intro A
      conv_rhs => rw [← hη (ψ A)]
      rw [tp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        ← LinearMap.comp_apply (TensorProduct.map fi fj), ← TensorProduct.map_comp]
      congr 2
      · exact LinearMap.ext fun v => (hfi A v).symm
      · exact LinearMap.ext fun v => (hfj A v).symm
    have := h0 _ (AddSubgroup.mem_top _) fun A => by
      rw [AddSubgroup.mem_bot, sub_eq_zero]
      exact hinv A
    simpa using this
  constructor
  · have hζ := gen (LinearMap.fst K _ _ ∘ₗ ei.toLinearMap) (LinearMap.fst K _ _ ∘ₗ ej.toLinearMap)
      (ai, false) (aj, false) (fun A v => congrArg Prod.fst (hi A v))
      (fun A v => congrArg Prod.fst (hj A v)) (hH ai aj false)
    have : TensorProduct.map (bq ei true) (bq ej true) =
        TensorProduct.map (ei.symm.toLinearMap ∘ₗ LinearMap.inl K _ _)
          (ej.symm.toLinearMap ∘ₗ LinearMap.inl K _ _) ∘ₗ
        TensorProduct.map (LinearMap.fst K _ _ ∘ₗ ei.toLinearMap)
          (LinearMap.fst K _ _ ∘ₗ ej.toLinearMap) := by
      rw [← TensorProduct.map_comp]
      rfl
    rw [this, LinearMap.comp_apply, hζ, map_zero]
  · have hζ := gen (LinearMap.snd K _ _ ∘ₗ ei.toLinearMap) (LinearMap.snd K _ _ ∘ₗ ej.toLinearMap)
      (bi, true) (bj, true) (fun A v => congrArg Prod.snd (hi A v))
      (fun A v => congrArg Prod.snd (hj A v)) (hH bi bj true)
    have : TensorProduct.map (bq ei false) (bq ej false) =
        TensorProduct.map (ei.symm.toLinearMap ∘ₗ LinearMap.inr K _ _)
          (ej.symm.toLinearMap ∘ₗ LinearMap.inr K _ _) ∘ₗ
        TensorProduct.map (LinearMap.snd K _ _ ∘ₗ ei.toLinearMap)
          (LinearMap.snd K _ _ ∘ₗ ej.toLinearMap) := by
      rw [← TensorProduct.map_comp]
      rfl
    rw [this, LinearMap.comp_apply, hζ, map_zero]

end Homog

section HomogJ

variable {K : Type} [Field K] {X V₁ V₂ V₃ : Type} [AddCommGroup X] [Module K X]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
  (e₁ : V₁ ≃ₗ[K] X × X) (e₂ : V₂ ≃ₗ[K] X × X) (e₃ : V₃ ≃ₗ[K] X × X)

theorem ite_lin_apply' {A : Type} [AddCommGroup A] [Module K A] (c : Prop) [Decidable c]
    (f : A →ₗ[K] A) (a : A) : (if c then f else 0) a = if c then f a else 0 := by
  split_ifs <;> simp

theorem piW_apply (d : ℕ) (x : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    piW e₁ e₂ e₃ d x = ∑ β, if wt β = d then Qb e₁ e₂ e₃ β x else 0 := by
  simp only [piW, LinearMap.sum_apply, ite_lin_apply']

/-- A weight-one tensor of two factors is the sum of its two mixed components. -/
theorem homog_split {Vi Vj : Type} [AddCommGroup Vi] [Module K Vi] [AddCommGroup Vj] [Module K Vj]
    (ei : Vi ≃ₗ[K] X × X) (ej : Vj ≃ₗ[K] X × X) (η : Vi ⊗[K] Vj)
    (hTT : TensorProduct.map (bq ei true) (bq ej true) η = 0)
    (hFF : TensorProduct.map (bq ei false) (bq ej false) η = 0) :
    η = TensorProduct.map (bq ei true) (bq ej false) η +
      TensorProduct.map (bq ei false) (bq ej true) η := by
  have h := LinearMap.congr_fun (show TensorProduct.map (bq ei true + bq ei false)
    (bq ej true + bq ej false) = LinearMap.id by rw [bq_add, bq_add, TensorProduct.map_id]) η
  rw [TensorProduct.map_add_left, TensorProduct.map_add_right, TensorProduct.map_add_right] at h
  simp only [LinearMap.add_apply, hTT, hFF, LinearMap.id_apply, zero_add, add_zero] at h
  exact h.symm

theorem piW_tmul_left (v : V₁) (η : V₂ ⊗[K] V₃)
    (hTT : TensorProduct.map (bq e₂ true) (bq e₃ true) η = 0)
    (hFF : TensorProduct.map (bq e₂ false) (bq e₃ false) η = 0) (d : ℕ) :
    piW e₁ e₂ e₃ d (v ⊗ₜ η) = (if 2 = d then bq e₁ true v ⊗ₜ η else 0) +
      (if 1 = d then bq e₁ false v ⊗ₜ η else 0) := by
  have hs := homog_split e₂ e₃ η hTT hFF
  rw [piW_apply]
  simp only [Qb, TensorProduct.map_tmul, Fintype.sum_prod_type, Fintype.sum_bool, wt,
    Bool.toNat_true, Bool.toNat_false, hTT, hFF, TensorProduct.tmul_zero, ite_self, add_zero,
    zero_add]
  conv_rhs => rw [hs]
  simp only [TensorProduct.tmul_add]
  simp only [show (1 : ℕ) + 1 = 2 from rfl]
  split_ifs with h1 h2 <;> (try (exfalso; omega)) <;> abel

theorem Qb_kappa₂ (β : Bool × Bool × Bool) (η : V₁ ⊗[K] V₃) (y : V₂) :
    Qb e₁ e₂ e₃ β (kappa₂ (η ⊗ₜ y)) =
      kappa₂ (TensorProduct.map (bq e₁ β.1) (bq e₃ β.2.2) η ⊗ₜ bq e₂ β.2.1 y) := by
  have : Qb e₁ e₂ e₃ β ∘ₗ kappa₂ = kappa₂ ∘ₗ TensorProduct.map
      (TensorProduct.map (bq e₁ β.1) (bq e₃ β.2.2)) (bq e₂ β.2.1) :=
    TensorProduct.ext_threefold fun x z y => by simp [Qb, kappa₂]
  exact LinearMap.congr_fun this (η ⊗ₜ y)

theorem Qb_kappa₃ (β : Bool × Bool × Bool) (η : V₁ ⊗[K] V₂) (z : V₃) :
    Qb e₁ e₂ e₃ β (kappa₃ (η ⊗ₜ z)) =
      kappa₃ (TensorProduct.map (bq e₁ β.1) (bq e₂ β.2.1) η ⊗ₜ bq e₃ β.2.2 z) := by
  have : Qb e₁ e₂ e₃ β ∘ₗ kappa₃ = kappa₃ ∘ₗ TensorProduct.map
      (TensorProduct.map (bq e₁ β.1) (bq e₂ β.2.1)) (bq e₃ β.2.2) :=
    TensorProduct.ext_threefold fun x y z => by simp [Qb, kappa₃]
  exact LinearMap.congr_fun this (η ⊗ₜ z)

theorem piW_kappa₂ (η : V₁ ⊗[K] V₃) (y : V₂)
    (hTT : TensorProduct.map (bq e₁ true) (bq e₃ true) η = 0)
    (hFF : TensorProduct.map (bq e₁ false) (bq e₃ false) η = 0) (d : ℕ) :
    piW e₁ e₂ e₃ d (kappa₂ (η ⊗ₜ y)) = (if 2 = d then kappa₂ (η ⊗ₜ bq e₂ true y) else 0) +
      (if 1 = d then kappa₂ (η ⊗ₜ bq e₂ false y) else 0) := by
  have hs := homog_split e₁ e₃ η hTT hFF
  rw [piW_apply]
  simp only [Qb_kappa₂, Fintype.sum_prod_type, Fintype.sum_bool, wt,
    Bool.toNat_true, Bool.toNat_false, hTT, hFF, TensorProduct.zero_tmul, map_zero, ite_self,
    add_zero, zero_add]
  conv_rhs => rw [hs]
  simp only [TensorProduct.add_tmul, map_add]
  simp only [show (1 : ℕ) + 1 = 2 from rfl]
  split_ifs with h1 h2 <;> (try (exfalso; omega)) <;> abel

theorem piW_kappa₃ (η : V₁ ⊗[K] V₂) (z : V₃)
    (hTT : TensorProduct.map (bq e₁ true) (bq e₂ true) η = 0)
    (hFF : TensorProduct.map (bq e₁ false) (bq e₂ false) η = 0) (d : ℕ) :
    piW e₁ e₂ e₃ d (kappa₃ (η ⊗ₜ z)) = (if 2 = d then kappa₃ (η ⊗ₜ bq e₃ true z) else 0) +
      (if 1 = d then kappa₃ (η ⊗ₜ bq e₃ false z) else 0) := by
  have hs := homog_split e₁ e₂ η hTT hFF
  rw [piW_apply]
  simp only [Qb_kappa₃, Fintype.sum_prod_type, Fintype.sum_bool, wt,
    Bool.toNat_true, Bool.toNat_false, hTT, hFF, TensorProduct.zero_tmul, map_zero, ite_self,
    add_zero, zero_add]
  conv_rhs => rw [hs]
  simp only [TensorProduct.add_tmul, map_add]
  simp only [show (1 : ℕ) + 1 = 2 from rfl]
  split_ifs with h1 h2 <;> (try (exfalso; omega)) <;> abel

end HomogJ

end GroupIso.W6CubH1
