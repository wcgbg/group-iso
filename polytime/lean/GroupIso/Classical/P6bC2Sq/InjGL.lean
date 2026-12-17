import GroupIso.Classical.P6bC2Sq.InjGeneral

/-!
# The injective models of `End_{K[x]}(T)`

Helpers for `GroupIso.Classical.sqX_injective_models` (`family:gl-square`, `family:general-linear-symplectic-unitary-tensor-squares`).
In matrix coordinates `T = V ⊗ V ≅ Mat(n, K)`, the algebra `𝒜 = End_{K[x]}(T)`, `x = 1 + τ`, is the
commutant of the transpose (`mem_commutant_sqX_iff'`). Instead of the block form of `family:gl-square` we use two families of explicit elements of `𝒜`:

* `aOp φ M : X ↦ φ(X) M + φ(Xᵀ) Mᵀ` for a functional `φ` and a matrix `M`;
* `sOp ψ S : X ↦ ψ(X) S` for a functional `ψ` vanishing on `A` (hence `ψ(Xᵀ) = ψ(X)` in
  characteristic two) and a symmetric `S`.

They give the essential simple socles: every nonzero `𝒜`-submodule of `T` contains `A`
(`alt_le_of_ne_bot`) and every `𝒜`-submodule strictly above `A` contains `Γ` (`sym_le_of_alt_lt`),
hence indecomposability. Injectivity is the duality of equation `family:dual-right-evaluation`
(`isAInjectiveK_of_functional`) for the idempotents `e = aOp (X ↦ X₀₁) E₀₁` (the projection onto
the free `K[x]`-summand spanned by `E₀₁`, with `(e 𝒜)^* ≅ T`) and `e = sOp (X ↦ X₀₀) E₀₀` (the
projection onto the trivial summand spanned by `E₀₀`, with `(e 𝒜)^* ≅ T/A`): `e b` is `aOp β E₀₁`,
resp. `sOp β E₀₀`, for the functional `β = (b ·)₀₁`, resp. `(b ·)₀₀`, so a functional on `e 𝒜` is
evaluation at a vector of `T` by reflexivity.
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section InjGL

variable {K : Type} [Field K] {n : ℕ}

/-- `End_{K[x]}(T)` is the commutant of the transpose. -/
theorem mem_commutant_sqX_iff' (b : Module.End K (Matrix (Fin n) (Fin n) K)) :
    b ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) ↔
      ∀ X, b Xᵀ = (b X)ᵀ := by
  show (∀ s ∈ ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))), b * s = s * b) ↔ _
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h X
    have h1 := LinearMap.congr_fun h X
    change b (X + Xᵀ) = b X + (b X)ᵀ at h1
    rw [map_add] at h1
    exact add_left_cancel h1
  · intro h
    ext X : 1
    change b (X + Xᵀ) = b X + (b X)ᵀ
    rw [map_add, h]

/-- `X ↦ φ(X) M + φ(Xᵀ) Mᵀ`. -/
def aOp (φ : Module.Dual K (Matrix (Fin n) (Fin n) K)) (M : Matrix (Fin n) (Fin n) K) :
    Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun X := φ X • M + φ Xᵀ • Mᵀ
  map_add' X Y := by simp only [map_add, Matrix.transpose_add, add_smul]; abel
  map_smul' c X := by simp [Matrix.transpose_smul, smul_add, smul_smul]

@[simp] theorem aOp_apply (φ : Module.Dual K (Matrix (Fin n) (Fin n) K))
    (M X : Matrix (Fin n) (Fin n) K) : aOp φ M X = φ X • M + φ Xᵀ • Mᵀ := rfl

theorem aOp_mem (φ : Module.Dual K (Matrix (Fin n) (Fin n) K)) (M : Matrix (Fin n) (Fin n) K) :
    aOp φ M ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
  rw [mem_commutant_sqX_iff']
  intro X
  simp only [aOp_apply, Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_smul]
  exact add_comm _ _

/-- `φ ↦ aOp φ M` is linear. -/
def aOpL (M : Matrix (Fin n) (Fin n) K) :
    Module.Dual K (Matrix (Fin n) (Fin n) K) →ₗ[K] Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun φ := aOp φ M
  map_add' φ ψ := by ext X : 1; simp only [aOp_apply, LinearMap.add_apply, add_smul]; abel
  map_smul' c φ := by ext X : 1; simp [smul_add, smul_smul]

/-- `X ↦ ψ(X) S`. -/
def sOp (ψ : Module.Dual K (Matrix (Fin n) (Fin n) K)) (S : Matrix (Fin n) (Fin n) K) :
    Module.End K (Matrix (Fin n) (Fin n) K) :=
  (LinearMap.toSpanSingleton K _ S).comp ψ

@[simp] theorem sOp_apply (ψ : Module.Dual K (Matrix (Fin n) (Fin n) K))
    (S X : Matrix (Fin n) (Fin n) K) : sOp ψ S X = ψ X • S := rfl

theorem sOp_mem {ψ : Module.Dual K (Matrix (Fin n) (Fin n) K)} (hψ : ∀ X, ψ Xᵀ = ψ X)
    {S : Matrix (Fin n) (Fin n) K} (hS : Sᵀ = S) :
    sOp ψ S ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
  rw [mem_commutant_sqX_iff']
  intro X
  simp [hψ, hS]

/-- `ψ ↦ sOp ψ S` is linear. -/
def sOpL (S : Matrix (Fin n) (Fin n) K) :
    Module.Dual K (Matrix (Fin n) (Fin n) K) →ₗ[K] Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun ψ := sOp ψ S
  map_add' φ ψ := by ext X : 1; simp [add_smul]
  map_smul' c φ := by ext X : 1; simp [smul_smul]

/-- A subspace invariant under the group is invariant under its enveloping algebra. -/
theorem mem_of_envAlg {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (X : Submodule K W) (hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X)
    {b : Module.End K W} (hb : b ∈ envAlg ρ) : ∀ x ∈ X, b x ∈ X :=
  act_mem ρ ρ LinearMap.id (fun _ => rfl) X hX hb

variable [CharP K 2]

/-- A functional vanishing on `A` is symmetric (characteristic two). -/
theorem symm_of_alt {ψ : Module.Dual K (Matrix (Fin n) (Fin n) K)}
    (hψ : ∀ X ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)), ψ X = 0) (X : Matrix (Fin n) (Fin n) K) :
    ψ Xᵀ = ψ X := by
  have h := hψ (X + Xᵀ) ⟨X, rfl⟩
  rw [map_add] at h
  rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  exact h

omit [CharP K 2] in
/-- A functional vanishing on `A` with value `1` at a vector outside `A`. -/
theorem exists_dual_alt {t : Matrix (Fin n) (Fin n) K}
    (ht : t ∉ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    ∃ ψ : Module.Dual K (Matrix (Fin n) (Fin n) K),
      (∀ X ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)), ψ X = 0) ∧ ψ t = 1 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  refine ⟨(f t)⁻¹ • f, fun X hX => ?_, inv_mul_cancel₀ hf⟩
  have : f X ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)).map f := ⟨X, hX, rfl⟩
  rw [hmap, Submodule.mem_bot] at this
  simp [this]

theorem diag_alt {X : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) (i : Fin n) : X i i = 0 := by
  obtain ⟨Y, rfl⟩ := hX
  change Y i i + Y i i = 0
  exact CharTwo.add_self_eq_zero _

/-- **The socle of `T`** (`family:general-linear-symplectic-unitary-tensor-squares`): every nonzero `𝒜`-submodule contains `A`. -/
theorem alt_le_of_ne_bot (X : Submodule K (Matrix (Fin n) (Fin n) K))
    (hX : ∀ b ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))), ∀ x ∈ X, b x ∈ X)
    (h0 : X ≠ ⊥) : (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ X := by
  obtain ⟨t, htX, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K ht0
  set c := φ tᵀ
  have hM : ∀ M, M + c • Mᵀ ∈ X := fun M => by
    have := hX _ (aOp_mem φ M) t htX
    rwa [aOp_apply, hφ, one_smul] at this
  rintro _ ⟨M, rfl⟩
  change M + Mᵀ ∈ X
  by_cases hc : c = 1
  · simpa [hc] using hM M
  · -- `c² ≠ 1`, and `(M + c Mᵀ) - c (Mᵀ + c M) = (1 - c²) M`
    have hc2 : 1 - c * c ≠ 0 := by
      intro h
      apply hc
      have : (c + 1) * (c + 1) = 0 := by
        have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
        linear_combination (-1 : K) * h + (c + 1) * h2
      have := mul_self_eq_zero.1 this
      rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq]
      exact this
    have hall : ∀ M, M ∈ X := fun M => by
      have h1 : (1 - c * c) • M ∈ X := by
        have h1 := X.sub_mem (hM M) (X.smul_mem c (hM Mᵀ))
        convert h1 using 1
        rw [Matrix.transpose_transpose]
        module
      have h2 := X.smul_mem (1 - c * c)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hc2, one_smul] at h2
    exact hall _

/-- **The socle of `T/A`** (`family:general-linear-symplectic-unitary-tensor-squares`): every `𝒜`-submodule strictly above `A`
contains `Γ`. -/
theorem sym_le_of_alt_lt (X : Submodule K (Matrix (Fin n) (Fin n) K))
    (hX : ∀ b ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))), ∀ x ∈ X, b x ∈ X)
    (hlt : (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) < X) :
    (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ X := by
  obtain ⟨t, htX, htA⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
  intro S hS
  have hSt : Sᵀ = S := by
    have h : S + Sᵀ = 0 := hS
    have := congrArg (· + Sᵀ) h
    simp only [add_assoc, zero_add] at this
    rw [← this, show Sᵀ + Sᵀ = (2 : K) • Sᵀ by rw [two_smul], CharTwo.two_eq_zero, zero_smul,
      add_zero]
  have := hX _ (sOp_mem (symm_of_alt hψA) hSt) t htX
  rwa [sOp_apply, hψ, one_smul] at this

omit [CharP K 2] in
/-- `A ≠ 0` for `n ≥ 2`. -/
theorem alt_ne_bot (hn : 2 ≤ n) : (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≠ ⊥ := by
  intro h
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hmem : sqX (Matrix.single i0 i1 (1 : K)) ∈
      (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := ⟨_, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  have := congrFun (congrFun hmem i0) i1
  change (Matrix.single i0 i1 (1 : K) + (Matrix.single i0 i1 (1 : K))ᵀ) i0 i1 = 0 at this
  simp [h01] at this

/-- `E₀₀ ∈ Γ \ A`. -/
theorem single00_sym (hn : 1 ≤ n) :
    Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : K) ∈
      (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  change Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : K) +
    (Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : K))ᵀ = 0
  rw [Matrix.transpose_single, ← two_smul K, CharTwo.two_eq_zero, zero_smul]

theorem single00_not_alt (hn : 1 ≤ n) :
    Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : K) ∉
      (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  intro h
  have := diag_alt h ⟨0, by omega⟩
  simp at this

/-- The injective-models statement, for any algebra-valued hypothesis on `ρ` (this is
`GroupIso.Classical.sqX_injective_models`). -/
theorem sqX_injective_models_aux {G : Type*} [Group G]
    (ρ : Representation K G (Matrix (Fin n) (Fin n) K)) (hn : 3 ≤ n)
    (hρ : envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K)))) :
    IsAInjectiveK ρ ρ ⊤ ⊥ ∧ IsAInjectiveK ρ ρ ⊤ altSub ∧
    IsIndecK ρ ⊤ ⊥ ∧ IsIndecK ρ ⊤ altSub ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X ≠ ⊥ →
      altSub ≤ X) ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → altSub < X →
      symSub ≤ X) := by
  have hinv : ∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      ∀ b ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))), ∀ x ∈ X, b x ∈ X :=
    fun X hX b hb => mem_of_envAlg ρ X hX (hρ ▸ hb)
  have hsoc1 : ∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      X ≠ ⊥ → altSub ≤ X := fun X hX h0 => alt_le_of_ne_bot X (hinv X hX) h0
  have hsoc2 : ∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      altSub < X → symSub ≤ X := fun X hX hlt => sym_le_of_alt_lt X (hinv X hX) hlt
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_, hsoc1, hsoc2⟩
  · -- `T` is injective: the idempotent `aOp (X ↦ X₀₁) E₀₁`
    let φ : Module.Dual K (Matrix (Fin n) (Fin n) K) :=
      (LinearMap.proj i1).comp (LinearMap.proj (R := K) (φ := fun _ : Fin n => Fin n → K) i0)
    have hφ : ∀ X : Matrix (Fin n) (Fin n) K, φ X = X i0 i1 := fun X => rfl
    let E : Matrix (Fin n) (Fin n) K := Matrix.single i0 i1 1
    have hE01 : ∀ (c d : K), (c • E + d • Eᵀ) i0 i1 = c := fun c d => by
      simp [E, h01, h01.symm]
    have hE10 : ∀ (c d : K), (c • E + d • Eᵀ) i1 i0 = d := fun c d => by
      simp [E, h01, h01.symm]
    let e := aOp φ E
    have hem : e ∈ envAlg ρ := hρ ▸ aOp_mem φ E
    have hee : e * e = e := by
      ext X : 1
      change aOp φ E (aOp φ E X) = aOp φ E X
      simp only [aOp_apply, hφ, Matrix.transpose_apply, hE01, hE10]
    have heb : ∀ Y, φ (e Y) = φ Y := fun Y => by
      change (φ Y • E + φ Yᵀ • Eᵀ) i0 i1 = Y i0 i1
      rw [hE01, hφ]
    refine isAInjectiveK_of_functional ρ ρ ⊤ ⊥ (fun _ _ _ => trivial) (fun g x hx => by
      rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]) LinearMap.id (fun _ => rfl) e hem hee φ
      (fun t ht => by rw [Submodule.mem_bot] at ht; rw [ht, map_zero]) ?_ ?_
    · intro t _ ht
      rw [Submodule.mem_bot]
      by_contra ht0
      obtain ⟨φ', hφ'⟩ := Module.Projective.exists_dual_eq_one K ht0
      have h := ht (aOp φ' E) (hρ ▸ aOp_mem φ' E)
      rw [LinearMap.id_apply, mul_apply_eq_comp, heb, hφ, aOp_apply, hE01, hφ'] at h
      exact one_ne_zero h
    · intro χ hχ
      let lam : Module.Dual K (Module.Dual K (Matrix (Fin n) (Fin n) K)) := χ.comp (aOpL E)
      refine ⟨(Module.evalEquiv K _).symm lam, trivial, fun b hb => ?_⟩
      have hbc : ∀ X, b Xᵀ = (b X)ᵀ := (mem_commutant_sqX_iff' b).1 (hρ ▸ hb)
      have heq : e * b = aOp (φ.comp b) E := by
        ext X : 1
        change aOp φ E (b X) = aOp (φ.comp b) E X
        simp only [aOp_apply, LinearMap.comp_apply, hbc]
      rw [LinearMap.id_apply, mul_apply_eq_comp, heb, ← hχ b hb, heq]
      change φ (b _) = lam (φ.comp b)
      rw [← LinearMap.comp_apply φ b, Module.apply_evalEquiv_symm_apply]
  · -- `T/A` is injective: the idempotent `sOp (X ↦ X₀₀) E₀₀`
    let δ : Module.Dual K (Matrix (Fin n) (Fin n) K) :=
      (LinearMap.proj i0).comp (LinearMap.proj (R := K) (φ := fun _ : Fin n => Fin n → K) i0)
    have hδ : ∀ X : Matrix (Fin n) (Fin n) K, δ X = X i0 i0 := fun X => rfl
    let E : Matrix (Fin n) (Fin n) K := Matrix.single i0 i0 1
    have hE : ∀ c : K, (c • E) i0 i0 = c := fun c => by simp [E]
    let e := sOp δ E
    have hem : e ∈ envAlg ρ := hρ ▸ sOp_mem (fun X => by simp [hδ]) (by simp [E])
    have hee : e * e = e := by
      ext X : 1
      change sOp δ E (sOp δ E X) = sOp δ E X
      simp only [sOp_apply, hδ, hE]
    have heb : ∀ Y, δ (e Y) = δ Y := fun Y => by
      change (δ Y • E) i0 i0 = Y i0 i0
      rw [hE, hδ]
    have hP : ∀ t ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)), δ t = 0 :=
      fun t ht => diag_alt ht i0
    have hAinv : ∀ b ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))),
        ∀ x ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)), b x ∈ altSub := by
      intro b hb x hx
      obtain ⟨Y, rfl⟩ := hx
      refine ⟨b Y, ?_⟩
      change b Y + (b Y)ᵀ = b (Y + Yᵀ)
      rw [map_add, (mem_commutant_sqX_iff' b).1 hb]
    refine isAInjectiveK_of_functional ρ ρ ⊤ altSub (fun _ _ _ => trivial)
      (fun g x hx => hAinv (ρ g) (hρ ▸ Submodule.subset_span ⟨g, rfl⟩) x hx)
      LinearMap.id (fun _ => rfl) e hem hee δ hP ?_ ?_
    · intro t _ ht
      by_contra htA
      obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
      have h := ht (sOp ψ E) (hρ ▸ sOp_mem (symm_of_alt hψA) (by simp [E]))
      rw [LinearMap.id_apply, mul_apply_eq_comp, heb, hδ, sOp_apply, hE, hψ] at h
      exact one_ne_zero h
    · intro χ hχ
      let lam : Module.Dual K (Module.Dual K (Matrix (Fin n) (Fin n) K)) := χ.comp (sOpL E)
      refine ⟨(Module.evalEquiv K _).symm lam, trivial, fun b hb => ?_⟩
      have heq : e * b = sOp (δ.comp b) E := rfl
      rw [LinearMap.id_apply, mul_apply_eq_comp, heb, ← hχ b hb, heq]
      change δ (b _) = lam (δ.comp b)
      rw [← LinearMap.comp_apply δ b, Module.apply_evalEquiv_symm_apply]
  · -- `T` is indecomposable
    refine ⟨bot_lt_iff_ne_bot.2 (by
      intro h
      exact alt_ne_bot (K := K) (by omega) (eq_bot_iff.2 (h ▸ le_top))), ?_⟩
    intro N₁ N₂ _ _ h₁ h₂ hinf _
    by_contra hne
    push Not at hne
    have := le_inf (hsoc1 N₁ h₁ hne.1) (hsoc1 N₂ h₂ hne.2)
    rw [hinf] at this
    exact alt_ne_bot (K := K) (by omega) (eq_bot_iff.2 this)
  · -- `T/A` is indecomposable
    have hS : ¬ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ altSub := fun h =>
      single00_not_alt (K := K) (by omega) (h (single00_sym (by omega)))
    refine ⟨lt_top_iff_ne_top.2 (fun h => hS (h ▸ le_top)), ?_⟩
    intro N₁ N₂ hP₁ hP₂ h₁ h₂ hinf _
    by_contra hne
    push Not at hne
    have := le_inf (hsoc2 N₁ h₁ (lt_of_le_of_ne hP₁ (Ne.symm hne.1)))
      (hsoc2 N₂ h₂ (lt_of_le_of_ne hP₂ (Ne.symm hne.2)))
    rw [hinf] at this
    exact hS this

end InjGL

end GroupIso.Classical.P6bC2Sq
