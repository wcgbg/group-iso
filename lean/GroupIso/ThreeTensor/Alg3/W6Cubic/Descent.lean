import GroupIso.ThreeTensor.Alg3.W6Cubic.Pair

/-!
# Prime-field descent of the cubic quotient `H^1`

The field descent in the proof of `tensor:cubic-cohomology` ("Scalar
extension is exact and cohomology is the kernel modulo image of finite-dimensional linear
systems, so all assertions descend"; `tensor:cubic-cohomology`: the assertions "hold after prime-field
descent"), used for `GroupIso.W5Cubic.fp_cubic_h1_one`.

Let `V₁, V₂, V₃` be `F_p`-representations of a group `G`, identified additively with `K^n`
(`|K| = p^f`) through `e_i`, such that the action is `K`-linear in these coordinates and its
Frobenius twists are given representations `τ_i(r)` of `G` over `K`
(`fv r ∘ e_i ∘ ρ_i(g) = τ_i(r)(g) ∘ fv r ∘ e_i`). Then

  `triMap : V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃ → ∏_{(r, s) ∈ Fin f × Fin f} K^n ⊗_K K^n ⊗_K K^n`,
  `x ⊗ y ⊗ z ↦ (e₁(x) ⊗ e₂(y)^{[r]} ⊗ e₃(z)^{[s]})_{r, s}`

is an `F_p`-linear bijection (`triMap_bijective`; this is `K ⊗_{F_p} K ⊗_{F_p} K ≅ K^{f²}`),
equivariant for the actions `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)` on the components (`triMap_equivariant`),
and it carries the prime-field pairing submodule `J(T)` (`tensor:pairing-submodule`) onto the product of the pairing submodules of the components
(`mem_pairingSub_iff`): the insertions of invariant pairings over `F_p` are, componentwise, the
insertions of invariant pairings of the twisted components (`exists_pair_invariant`). Hence
`H^1(G, T/J(T)) = 0` as soon as it vanishes for every component (`h1_descent`).
-/

namespace GroupIso.W6Cubic

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {f n : ℕ}
  {G : Type} [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁]
  [AddCommGroup V₂] [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]

/-- The coordinate target of a component: `K^n ⊗_K K^n ⊗_K K^n`. -/
abbrev Tgt (K : Type) [Field K] (n : ℕ) : Type :=
  (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))

/-- The biadditive map `(x, η) ↦ (e₁(x) ⊗ pairMap r η s)_{r, s}`. -/
noncomputable def triBil (f : ℕ) (e₁ : V₁ ≃+ (Fin n → K)) (e₂ : V₂ ≃+ (Fin n → K))
    (e₃ : V₃ ≃+ (Fin n → K)) : V₁ →+ (V₂ ⊗[ZMod p] V₃) →+ (Fin f × Fin f → Tgt K n) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun η rs => e₁ x ⊗ₜ pairMap f e₂ e₃ rs.1 η rs.2)
      (fun η η' => by funext rs; simp [TensorProduct.tmul_add]))
    (fun x x' => AddMonoidHom.ext fun η => funext fun rs => by simp [TensorProduct.add_tmul])

/-- **The twisted decomposition** `x ⊗ y ⊗ z ↦ (e₁(x) ⊗ e₂(y)^{[r]} ⊗ e₃(z)^{[s]})_{r, s}`. -/
noncomputable def triMap (f : ℕ) (e₁ : V₁ ≃+ (Fin n → K)) (e₂ : V₂ ≃+ (Fin n → K))
    (e₃ : V₃ ≃+ (Fin n → K)) : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃) →+ (Fin f × Fin f → Tgt K n) :=
  liftZ (triBil f e₁ e₂ e₃)

variable (e₁ : V₁ ≃+ (Fin n → K)) (e₂ : V₂ ≃+ (Fin n → K)) (e₃ : V₃ ≃+ (Fin n → K))

@[simp] theorem triMap_tmul (x : V₁) (η : V₂ ⊗[ZMod p] V₃) (r s : Fin f) :
    triMap f e₁ e₂ e₃ (x ⊗ₜ η) (r, s) = e₁ x ⊗ₜ pairMap f e₂ e₃ r η s := rfl

theorem triMap_kappa₂ (ξ : V₁ ⊗[ZMod p] V₃) (y : V₂) (r s : Fin f) :
    triMap f e₁ e₂ e₃ (kappa₂ (ξ ⊗ₜ y)) (r, s) =
      kappa₂ (pairMap f e₁ e₃ 0 ξ s ⊗ₜ fv p r (e₂ y)) := by
  induction ξ using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, ha, hb]
  | tmul x z => simp [kappa₂]

theorem triMap_kappa₃ (ξ : V₁ ⊗[ZMod p] V₂) (z : V₃) (r s : Fin f) :
    triMap f e₁ e₂ e₃ (kappa₃ (ξ ⊗ₜ z)) (r, s) =
      kappa₃ (pairMap f e₁ e₂ 0 ξ r ⊗ₜ fv p s (e₃ z)) := by
  induction ξ using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, ha, hb]
  | tmul x y => simp [kappa₃]

/-! ### Equivariance and scalar actions -/

section Twist

variable (ρ₁ : Representation (ZMod p) G V₁) (ρ₂ : Representation (ZMod p) G V₂)
  (ρ₃ : Representation (ZMod p) G V₃) (τ₁ τ₂ τ₃ : ℕ → Representation K G (Fin n → K))

/-- The twisted actions: `fv r ∘ e_i ∘ ρ_i(g) = τ_i(r)(g) ∘ fv r ∘ e_i`. -/
def TwistOK : Prop :=
  (∀ r g x, fv p r (e₁ (ρ₁ g x)) = τ₁ r g (fv p r (e₁ x))) ∧
    (∀ r g x, fv p r (e₂ (ρ₂ g x)) = τ₂ r g (fv p r (e₂ x))) ∧
    ∀ r g x, fv p r (e₃ (ρ₃ g x)) = τ₃ r g (fv p r (e₃ x))

variable {e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃}

theorem triMap_equivariant (hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃) (g : G)
    (t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) (r s : Fin f) :
    triMap f e₁ e₂ e₃ (cubeRep ρ₁ ρ₂ ρ₃ g t) (r, s) =
      cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g (triMap f e₁ e₂ e₃ t (r, s)) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  | tmul x η =>
    have h1 := hτ.1 0 g x
    simp only [fv_zero] at h1
    simp only [cubeRep, Representation.tprod_apply, TensorProduct.map_tmul, triMap_tmul]
    rw [← Representation.tprod_apply, pairMap_equivariant e₂ e₃ ρ₂ ρ₃ τ₂ τ₃ hτ.2.1 hτ.2.2, h1]
    rfl

end Twist

theorem triMap_mulK₁ (c : K) (t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) (rs : Fin f × Fin f) :
    triMap f e₁ e₂ e₃ (TensorProduct.map (mulK e₁ c) (TensorProduct.map LinearMap.id
      LinearMap.id) t) rs = c • triMap f e₁ e₂ e₃ t rs := by
  obtain ⟨r, s⟩ := rs
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb, smul_add]
  | tmul x η => simp [TensorProduct.map_id, TensorProduct.smul_tmul']

theorem triMap_mulK₂ (c : K) (t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) (r s : Fin f) :
    triMap f e₁ e₂ e₃ (TensorProduct.map LinearMap.id (TensorProduct.map (mulK e₂ c)
      LinearMap.id) t) (r, s) = fr p r c • triMap f e₁ e₂ e₃ t (r, s) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb, smul_add]
  | tmul x η =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, triMap_tmul, pairMap_mulK_left,
      TensorProduct.tmul_smul]

theorem triMap_mulK₃ (c : K) (t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) (r s : Fin f) :
    triMap f e₁ e₂ e₃ (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
      (mulK e₃ c)) t) (r, s) = fr p s c • triMap f e₁ e₂ e₃ t (r, s) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb, smul_add]
  | tmul x η =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, triMap_tmul, pairMap_mulK_right,
      TensorProduct.tmul_smul]

/-! ### Closure under multiplication by functions -/

/-- An additive subgroup of `T` stable under the three scalar actions of `K` has an image under
`triMap` closed under multiplication by every function `Fin f × Fin f → K`. -/
theorem triMap_closed [Fintype K] (hK : Fintype.card K = p ^ f)
    (S : AddSubgroup (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (h₁ : ∀ c, ∀ t ∈ S, TensorProduct.map (mulK e₁ c) (TensorProduct.map LinearMap.id
      LinearMap.id) t ∈ S)
    (h₂ : ∀ c, ∀ t ∈ S, TensorProduct.map LinearMap.id (TensorProduct.map (mulK e₂ c)
      LinearMap.id) t ∈ S)
    (h₃ : ∀ c, ∀ t ∈ S, TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id
      (mulK e₃ c)) t ∈ S) :
    ∀ c : Fin f × Fin f → K, ∀ y ∈ S.map (triMap f e₁ e₂ e₃),
      (fun rs => c rs • y rs) ∈ S.map (triMap f e₁ e₂ e₃) := by
  refine closed_mul_all _ ?_ ({g | ∃ c : K, g = fun rs : Fin f × Fin f => fr p rs.1 c} ∪
    {g | ∃ c : K, g = fun rs : Fin f × Fin f => fr p rs.2 c}) ?_ ?_
  · rintro c _ ⟨t, ht, rfl⟩
    exact ⟨_, h₁ c t ht, funext fun rs => triMap_mulK₁ e₁ e₂ e₃ c t rs⟩
  · rintro g (⟨c, rfl⟩ | ⟨c, rfl⟩) _ ⟨t, ht, rfl⟩
    · exact ⟨_, h₂ c t ht, funext fun rs => triMap_mulK₂ e₁ e₂ e₃ c t rs.1 rs.2⟩
    · exact ⟨_, h₃ c t ht, funext fun rs => triMap_mulK₃ e₁ e₂ e₃ c t rs.1 rs.2⟩
  · rintro ⟨r, s⟩ ⟨r', s'⟩ hne
    by_cases hr : r = r'
    · subst hr
      have hs : s ≠ s' := fun h => hne (by rw [h])
      obtain ⟨c, hc⟩ := fr_separates hK hs
      exact ⟨_, Or.inr ⟨c, rfl⟩, hc⟩
    · obtain ⟨c, hc⟩ := fr_separates hK hr
      exact ⟨_, Or.inl ⟨c, rfl⟩, hc⟩

/-! ### Bijectivity -/

omit [CharP K p] in
/-- The basis tensors span `K^n ⊗_K K^n ⊗_K K^n`. -/
theorem span_basis_tmul₃ :
    Submodule.span K (Set.range fun ijk : Fin n × Fin n × Fin n =>
      (Pi.single ijk.1 (1 : K) : Fin n → K) ⊗ₜ[K] ((Pi.single ijk.2.1 (1 : K) : Fin n → K) ⊗ₜ[K]
        (Pi.single ijk.2.2 (1 : K) : Fin n → K))) = ⊤ := by
  have := ((Pi.basisFun K (Fin n)).tensorProduct
    ((Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n)))).span_eq
  convert this using 2
  ext w
  simp only [Set.mem_range, Prod.exists]
  constructor <;> rintro ⟨i, j, k, rfl⟩ <;>
    exact ⟨i, j, k, by simp [Module.Basis.tensorProduct_apply]⟩

/-- **The twisted decomposition is bijective.** -/
theorem triMap_bijective [Fintype K] (hK : Fintype.card K = p ^ f) :
    Function.Bijective (triMap f e₁ e₂ e₃) := by
  have hsurj : Function.Surjective (triMap f e₁ e₂ e₃) := by
    have hcl := triMap_closed e₁ e₂ e₃ hK ⊤ (fun _ _ _ => AddSubgroup.mem_top _)
      (fun _ _ _ => AddSubgroup.mem_top _) (fun _ _ _ => AddSubgroup.mem_top _)
    intro y
    obtain ⟨t, -, ht⟩ := mem_of_closed _ hcl (fun _ => ⊤) (fun _ => Set.range
      fun ijk : Fin n × Fin n × Fin n =>
        (Pi.single ijk.1 (1 : K) : Fin n → K) ⊗ₜ[K] ((Pi.single ijk.2.1 (1 : K) : Fin n → K) ⊗ₜ[K]
          (Pi.single ijk.2.2 (1 : K) : Fin n → K)))
      (fun _ => span_basis_tmul₃) (by
        rintro ⟨r, s⟩ _ ⟨⟨i, j, k⟩, rfl⟩
        refine ⟨_, ⟨e₁.symm (Pi.single i 1) ⊗ₜ (e₂.symm (Pi.single j 1) ⊗ₜ
          e₃.symm (Pi.single k 1)), AddSubgroup.mem_top _, rfl⟩, ?_⟩
        simp [fv_single_one]) y fun _ => Submodule.mem_top
    exact ⟨t, ht⟩
  have := finite_of_equiv e₁
  have := finite_of_equiv e₂
  have := finite_of_equiv e₃
  have : Module.Finite (ZMod p) V₁ := Module.Finite.of_finite
  have : Module.Finite (ZMod p) V₂ := Module.Finite.of_finite
  have : Module.Finite (ZMod p) V₃ := Module.Finite.of_finite
  have : Finite (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) := Module.finite_of_finite (ZMod p)
  have c1 : Nat.card (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) = p ^ ((f * n) * ((f * n) * (f * n))) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)),
      Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_of_equiv e₁ hK,
      finrank_of_equiv e₂ hK, finrank_of_equiv e₃ hK, Nat.card_zmod]
  have c2 : Nat.card (Tgt K n) = p ^ (f * (n * (n * n))) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := Tgt K n), Module.finrank_tensorProduct,
      Module.finrank_tensorProduct, Module.finrank_fin_fun, Nat.card_eq_fintype_card, hK,
      ← pow_mul]
  refine hsurj.bijective_of_nat_card_le ?_
  rw [Nat.card_fun, c1, c2, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    ← pow_mul]
  exact le_of_eq (congrArg _ (by ring))

/-! ### The pairing submodule -/

section Pairing

variable {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
  {ρ₃ : Representation (ZMod p) G V₃} {τ₁ τ₂ τ₃ : ℕ → Representation K G (Fin n → K)}
  {e₁ e₂ e₃}

/-- The image of an invariant tensor under one component of a pair map is invariant. -/
theorem pairMap_mem_invariants {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (eX : X ≃+ (Fin n → K)) (eY : Y ≃+ (Fin n → K))
    (ρX : Representation (ZMod p) G X) (ρY : Representation (ZMod p) G Y)
    (τX τY : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x)))
    (hY : ∀ r g y, fv p r (eY (ρY g y)) = τY r g (fv p r (eY y))) (a : ℕ) (b : Fin f)
    {η : X ⊗[ZMod p] Y} (hη : η ∈ (ρX.tprod ρY).invariants) :
    pairMap f eX eY a η b ∈ ((τX a).tprod (τY b)).invariants := fun g => by
  rw [← pairMap_equivariant eX eY ρX ρY τX τY hX hY, hη g]

theorem triMap_mem_of_mem (hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃)
    {t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)} (ht : t ∈ pairingSub ρ₁ ρ₂ ρ₃) (r s : Fin f) :
    triMap f e₁ e₂ e₃ t (r, s) ∈ pairingSub (τ₁ 0) (τ₂ r) (τ₃ s) := by
  obtain ⟨h₁, h₂, h₃⟩ := hτ
  rw [pairingSub_eq_span] at ht
  induction ht using Submodule.span_induction with
  | mem w hw =>
    rw [pairingSub_eq_span]
    refine Submodule.subset_span ?_
    rcases hw with ⟨v, η, rfl⟩ | ⟨ξ, v, rfl⟩ | ⟨ξ, v, rfl⟩
    · exact Or.inl ⟨e₁ v, ⟨_, pairMap_mem_invariants e₂ e₃ ρ₂ ρ₃ τ₂ τ₃ h₂ h₃ r s η.2⟩, rfl⟩
    · refine Or.inr (Or.inl ⟨⟨_, pairMap_mem_invariants e₁ e₃ ρ₁ ρ₃ τ₁ τ₃ h₁ h₃ 0 s ξ.2⟩,
        fv p r (e₂ v), ?_⟩)
      rw [triMap_kappa₂]
    · refine Or.inr (Or.inr ⟨⟨_, pairMap_mem_invariants e₁ e₂ ρ₁ ρ₂ τ₁ τ₂ h₁ h₂ 0 r ξ.2⟩,
        fv p s (e₃ v), ?_⟩)
      rw [triMap_kappa₃]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [zmod_smul_eq, map_nsmul, Pi.smul_apply]
    exact Submodule.smul_of_tower_mem _ _ ha

/-- `mulK` is equivariant. -/
theorem mulK_comm' {X : Type} [AddCommGroup X] [Module (ZMod p) X] (eX : X ≃+ (Fin n → K))
    (ρX : Representation (ZMod p) G X) (τX : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x))) (c : K) (g : G) (x : X) :
    mulK (p := p) eX c (ρX g x) = ρX g (mulK (p := p) eX c x) :=
  mulK_comm eX ρX (τX 0) (fun g x => by simpa using hX 0 g x) c g x

/-- **The prime-field pairing submodule is the product of the component pairing submodules.** -/
theorem mem_pairingSub_iff [Fintype K] (hK : Fintype.card K = p ^ f)
    (hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃) (t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) :
    t ∈ pairingSub ρ₁ ρ₂ ρ₃ ↔
      ∀ r s : Fin f, triMap f e₁ e₂ e₃ t (r, s) ∈ pairingSub (τ₁ 0) (τ₂ r) (τ₃ s) := by
  refine ⟨fun ht r s => triMap_mem_of_mem hτ ht r s, fun h => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hτ
  have hm₁ := mulK_comm' e₁ ρ₁ τ₁ h₁
  have hm₂ := mulK_comm' e₂ ρ₂ τ₂ h₂
  have hm₃ := mulK_comm' e₃ ρ₃ τ₃ h₃
  have hid₁ : ∀ g (x : V₁), (LinearMap.id : V₁ →ₗ[ZMod p] V₁) (ρ₁ g x) =
      ρ₁ g ((LinearMap.id : V₁ →ₗ[ZMod p] V₁) x) := fun _ _ => rfl
  have hid₂ : ∀ g (x : V₂), (LinearMap.id : V₂ →ₗ[ZMod p] V₂) (ρ₂ g x) =
      ρ₂ g ((LinearMap.id : V₂ →ₗ[ZMod p] V₂) x) := fun _ _ => rfl
  have hid₃ : ∀ g (x : V₃), (LinearMap.id : V₃ →ₗ[ZMod p] V₃) (ρ₃ g x) =
      ρ₃ g ((LinearMap.id : V₃ →ₗ[ZMod p] V₃) x) := fun _ _ => rfl
  set S := (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup
  have hcl := triMap_closed e₁ e₂ e₃ hK S
    (fun c t ht => pairingSub_map_mem ρ₁ ρ₂ ρ₃ _ _ _ (hm₁ c) hid₂ hid₃ ht)
    (fun c t ht => pairingSub_map_mem ρ₁ ρ₂ ρ₃ _ _ _ hid₁ (hm₂ c) hid₃ ht)
    (fun c t ht => pairingSub_map_mem ρ₁ ρ₂ ρ₃ _ _ _ hid₁ hid₂ (hm₃ c) ht)
  obtain ⟨t', ht', heq⟩ := mem_of_closed _ hcl
    (fun rs => pairingSub (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2))
    (fun rs => pairingGens (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2))
    (fun rs => (pairingSub_eq_span _ _ _).symm) (by
      rintro ⟨r₀, s₀⟩ m hm
      rcases hm with ⟨v, μ, rfl⟩ | ⟨ξ, v, rfl⟩ | ⟨ξ, v, rfl⟩
      · obtain ⟨η, hη, hημ⟩ := exists_pair_invariant e₂ e₃ hK ρ₂ ρ₃ τ₂ τ₃ h₂ h₃ r₀ s₀ μ.2
        refine ⟨_, ⟨e₁.symm v ⊗ₜ η, ?_, rfl⟩, ?_⟩
        · show _ ∈ pairingSub ρ₁ ρ₂ ρ₃
          rw [pairingSub_eq_span]
          exact Submodule.subset_span (Or.inl ⟨_, ⟨η, hη⟩, rfl⟩)
        · simp [hημ]
      · obtain ⟨ξ', hξ', hξμ⟩ := exists_pair_invariant e₁ e₃ hK ρ₁ ρ₃ τ₁ τ₃ h₁ h₃ 0 s₀ ξ.2
        obtain ⟨w, hw⟩ := fv_surjective (K := K) (p := p) (n := n) r₀ v
        refine ⟨_, ⟨kappa₂ (ξ' ⊗ₜ e₂.symm w), ?_, rfl⟩, ?_⟩
        · show _ ∈ pairingSub ρ₁ ρ₂ ρ₃
          rw [pairingSub_eq_span]
          exact Submodule.subset_span (Or.inr (Or.inl ⟨⟨ξ', hξ'⟩, _, rfl⟩))
        · rw [triMap_kappa₂, hξμ, AddEquiv.apply_symm_apply, hw, Pi.single_eq_same]
      · obtain ⟨ξ', hξ', hξμ⟩ := exists_pair_invariant e₁ e₂ hK ρ₁ ρ₂ τ₁ τ₂ h₁ h₂ 0 r₀ ξ.2
        obtain ⟨w, hw⟩ := fv_surjective (K := K) (p := p) (n := n) s₀ v
        refine ⟨_, ⟨kappa₃ (ξ' ⊗ₜ e₃.symm w), ?_, rfl⟩, ?_⟩
        · show _ ∈ pairingSub ρ₁ ρ₂ ρ₃
          rw [pairingSub_eq_span]
          exact Submodule.subset_span (Or.inr (Or.inr ⟨⟨ξ', hξ'⟩, _, rfl⟩))
        · rw [triMap_kappa₃, hξμ, AddEquiv.apply_symm_apply, hw, Pi.single_eq_same])
    (triMap f e₁ e₂ e₃ t) (fun rs => h rs.1 rs.2)
  rw [(triMap_bijective e₁ e₂ e₃ hK).1 heq] at ht'
  exact ht'

/-- **Prime-field descent of `H^1(G, T/J(T)) = 0`** (`tensor:cubic-cohomology`): if the cubic quotient
`H^1` vanishes for every twisted component `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)` over `K`, it vanishes for the
prime-field tensor product `V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` and its prime-field pairing submodule. -/
theorem h1_descent [Fintype K] (hK : Fintype.card K = p ^ f)
    (hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃)
    (hcomp : ∀ r s : Fin f, H1QuotZero (cubeRep (τ₁ 0) (τ₂ r) (τ₃ s)) ⊤
      (pairingSub (τ₁ 0) (τ₂ r) (τ₃ s)).toAddSubgroup) :
    H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  intro c _ hc
  set Φ := triMap f e₁ e₂ e₃
  have hb : ∀ rs : Fin f × Fin f, ∃ b, ∀ g, Φ (c g) rs -
      (cubeRep (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) g b - b) ∈ pairingSub (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) := by
    rintro ⟨r, s⟩
    obtain ⟨b, -, hb⟩ := hcomp r s (fun g => Φ (c g) (r, s)) (fun _ => AddSubgroup.mem_top _)
      fun g h => by
        have := triMap_mem_of_mem hτ (hc g h) r s
        rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, triMap_equivariant hτ] at this
        exact this
    exact ⟨b, hb⟩
  choose b' hb' using hb
  obtain ⟨b, rfl⟩ := (triMap_bijective e₁ e₂ e₃ hK).2 b'
  refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
  rw [Submodule.mem_toAddSubgroup, mem_pairingSub_iff hK hτ]
  intro r s
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, triMap_equivariant hτ]
  exact hb' (r, s) g

end Pairing

end GroupIso.W6Cubic
