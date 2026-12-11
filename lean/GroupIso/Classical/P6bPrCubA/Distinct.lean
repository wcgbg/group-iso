import GroupIso.Classical.P6bPrCubA.RichForm

/-!
# Helpers for `binary_distinct_factors`: the averaging elements

The argument of `tensor:binary-insertion-support` ("Three independent factors give zero immediately by support
three"), in the namespace `GroupIso.Classical.P6bPrCubA`. For an element `g` of order dividing
three of factor `i`, the group-algebra element `ε(g) = g + g²` (`sqE`) is `1 - e_A` for the
averaging idempotent `e_A = 1 + g + g²` of `A = ⟨g⟩` (characteristic 2). It acts as zero on every
module on which factor `i` acts trivially, and as the idempotent `M + M²` (`M` the matrix of `g`),
whose kernel is the fixed space of `M`, on a basic module of factor `i`.

For three positions in three different factors, the product of three such elements acts on `T`
as `π₁ ⊗ π₂ ⊗ π₃`, an idempotent, and as zero in degree at most two (two positions miss one of
the three factors). So `WeightKilled` gives `(π₁ ⊗ π₂ ⊗ π₃) x = 0` for `x ∈ P` and all choices; when
every nonzero vector of each basic module is moved by such an element (`Rich`), `x = 0`
(`sep3`). This is `distinct_factors_of_rich`. Every factor in the range of
`tensor:binary-insertion-support` is `Rich` (`rich_of_inRange`, from `rich_linear`,
`rich_symplectic`, `rich_unitary`, `rich_orthogonal`).
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped TensorProduct

/-! ## Separation in triple tensor products -/

section Sep3

variable {K : Type} [Field K] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  [FiniteDimensional K V₃] {A₁ A₂ A₃ : Type}

omit [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃] in
theorem map_map_eq (f₁ : Module.End K V₁) (f₂ : Module.End K V₂) (f₃ : Module.End K V₃)
    (x : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    TensorProduct.map f₁ (TensorProduct.map f₂ f₃) x =
      LinearMap.rTensor _ f₁ (LinearMap.lTensor V₁ (LinearMap.rTensor V₃ f₂)
        (LinearMap.lTensor V₁ (LinearMap.lTensor V₂ f₃) x)) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.comp_assoc,
    ← LinearMap.lTensor_comp, LinearMap.rTensor_comp_lTensor, LinearMap.rTensor_comp_lTensor]

/-- Separation for `π₁ ⊗ π₂ ⊗ π₃`: if each family has no common nonzero kernel vector, a tensor
killed by every `π₁ ⊗ π₂ ⊗ π₃` is zero. -/
theorem sep3 (π₁ : A₁ → Module.End K V₁) (π₂ : A₂ → Module.End K V₂)
    (π₃ : A₃ → Module.End K V₃) (h₁ : ∀ x, (∀ a, π₁ a x = 0) → x = 0)
    (h₂ : ∀ x, (∀ a, π₂ a x = 0) → x = 0) (h₃ : ∀ x, (∀ a, π₃ a x = 0) → x = 0)
    (x : V₁ ⊗[K] (V₂ ⊗[K] V₃))
    (hx : ∀ a₁ a₂ a₃, TensorProduct.map (π₁ a₁) (TensorProduct.map (π₂ a₂) (π₃ a₃)) x = 0) :
    x = 0 := by
  by_contra hne
  have h₃' : ∀ y : V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ a, LinearMap.lTensor V₁ (LinearMap.lTensor V₂ (π₃ a)) y = 0) → y = 0 :=
    sep_lTensor (fun a => LinearMap.lTensor V₂ (π₃ a)) (sep_lTensor π₃ h₃)
  have h₂' : ∀ y : V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ a, LinearMap.lTensor V₁ (LinearMap.rTensor V₃ (π₂ a)) y = 0) → y = 0 :=
    sep_lTensor (fun a => LinearMap.rTensor V₃ (π₂ a)) (sep_rTensor π₂ h₂)
  have h₁' : ∀ y : V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ a, LinearMap.rTensor (V₂ ⊗[K] V₃) (π₁ a) y = 0) → y = 0 :=
    sep_rTensor π₁ h₁
  obtain ⟨a₃, ha₃⟩ : ∃ a₃, LinearMap.lTensor V₁ (LinearMap.lTensor V₂ (π₃ a₃)) x ≠ 0 := by
    by_contra h; push Not at h; exact hne (h₃' x h)
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, LinearMap.lTensor V₁ (LinearMap.rTensor V₃ (π₂ a₂))
      (LinearMap.lTensor V₁ (LinearMap.lTensor V₂ (π₃ a₃)) x) ≠ 0 := by
    by_contra h; push Not at h; exact ha₃ (h₂' _ h)
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, LinearMap.rTensor (V₂ ⊗[K] V₃) (π₁ a₁)
      (LinearMap.lTensor V₁ (LinearMap.rTensor V₃ (π₂ a₂))
        (LinearMap.lTensor V₁ (LinearMap.lTensor V₂ (π₃ a₃)) x)) ≠ 0 := by
    by_contra h; push Not at h; exact ha₂ (h₁' _ h)
  exact ha₁ (by rw [← map_map_eq]; exact hx a₁ a₂ a₃)

end Sep3

/-! ## The elements `g + g²` -/

section Glue

variable {K : Type} [Field K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- `g + g²` in the group algebra. -/
noncomputable def sqE {D : Type} [Group D] (h : D) : MonoidAlgebra K D :=
  MonoidAlgebra.of K D h + MonoidAlgebra.of K D h * MonoidAlgebra.of K D h

omit [CharP K 2] in
theorem asAlg_sqE {D W : Type} [Group D] [AddCommGroup W] [Module K W]
    (ρ : Representation K D W) (h : D) :
    ρ.asAlgebraHom (sqE (K := K) h) = ρ h + ρ h * ρ h := by
  simp only [sqE, map_add, map_mul, Representation.asAlgebraHom_of]

theorem asAlg_sqE_of_one {D W : Type} [Group D] [AddCommGroup W] [Module K W]
    (ρ : Representation K D W) (h : D) (h1 : ρ h = 1) :
    ρ.asAlgebraHom (sqE (K := K) h) = 0 := by
  rw [asAlg_sqE, h1, mul_one, ← two_smul K, CharTwo.two_eq_zero, zero_smul]

theorem basicRep_mulSingle_ne {i j : Fin t} (hji : j ≠ i) (r : ℕ) (d : Bool)
    (g : (Fm i).derived) : basicRep (Fm := Fm) 2 j r d (Pi.mulSingle i g) = 1 := by
  refine LinearMap.ext fun v => ?_
  simp [basicRep, matRep_apply, Pi.mulSingle_eq_of_ne hji]

theorem basicRep_mulSingle_self (i : Fin t) (r : ℕ) (d : Bool) (g : (Fm i).derived)
    (v : Fin (ns i) → K) : basicRep (Fm := Fm) 2 i r d (Pi.mulSingle i g) v =
      (twistDualHom 2 (ns i) r d (g : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        v := by
  simp [basicRep, matRep_apply]

/-- A slot of degree at most two that does not belong to factor `i`. -/
def Miss (s : Option (Fin t × ℕ × Bool)) (i : Fin t) : Prop := ∀ x, s = some x → x.1 ≠ i

theorem slotRep_mulSingle_of_miss {s : Option (Fin t × ℕ × Bool)} {i : Fin t} (hs : Miss s i)
    (g : (Fm i).derived) : slotRep (Fm := Fm) 2 s (Pi.mulSingle i g) = 1 := by
  cases s with
  | none => rfl
  | some x =>
    obtain ⟨j, r, d⟩ := x
    exact basicRep_mulSingle_ne (hs _ rfl) r d g

/-- Two positions miss one of three different factors. -/
theorem exists_miss {i₁ i₂ i₃ : Fin t} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (s s' : Option (Fin t × ℕ × Bool)) :
    (Miss s i₁ ∧ Miss s' i₁) ∨ (Miss s i₂ ∧ Miss s' i₂) ∨ (Miss s i₃ ∧ Miss s' i₃) := by
  by_contra h
  simp only [Miss, not_or, not_and, not_forall, not_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ i, ((∀ x, s = some x → x.1 ≠ i) → ∃ y, s' = some y ∧ y.1 = i) →
      (∃ x, s = some x ∧ x.1 = i) ∨ (∃ y, s' = some y ∧ y.1 = i) := by
    intro i hi
    by_cases hs : ∀ x, s = some x → x.1 ≠ i
    · exact Or.inr (hi hs)
    · push Not at hs
      exact Or.inl hs
  have uniq : ∀ (o : Option (Fin t × ℕ × Bool)) (i j : Fin t), (∃ x, o = some x ∧ x.1 = i) →
      (∃ x, o = some x ∧ x.1 = j) → i = j := by
    rintro o i j ⟨x, rfl, rfl⟩ ⟨y, hy, rfl⟩
    rw [Option.some_inj] at hy
    rw [hy]
  have h1' := key _ fun hs => by obtain ⟨x, hx1, hx2⟩ := h1 hs; exact ⟨x, hx1, hx2⟩
  have h2' := key _ fun hs => by obtain ⟨x, hx1, hx2⟩ := h2 hs; exact ⟨x, hx1, hx2⟩
  have h3' := key _ fun hs => by obtain ⟨x, hx1, hx2⟩ := h3 hs; exact ⟨x, hx1, hx2⟩
  rcases h1' with a | a <;> rcases h2' with b | b <;> rcases h3' with c | c
  all_goals first
    | exact h12 (uniq _ _ _ a b)
    | exact h13 (uniq _ _ _ a c)
    | exact h23 (uniq _ _ _ b c)

omit [CharP K 2] in
/-- On `T₁ ⊗ T₂ ⊗ T₃`, an element acting trivially on `T₂` and `T₃` acts through `T₁`. -/
theorem asAlg_sqE_cube₁ {D V₁ V₂ V₃ : Type} [Group D] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (ρ₁ : Representation K D V₁) (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃) (h : D)
    (h2 : ρ₂ h = 1) (h3 : ρ₃ h = 1) :
    (cubeRep ρ₁ ρ₂ ρ₃).asAlgebraHom (sqE (K := K) h) =
      TensorProduct.map (ρ₁ h + ρ₁ h * ρ₁ h) 1 := by
  rw [asAlg_sqE, cubeRep, Representation.tprod_apply, Representation.tprod_apply, h2, h3,
    TensorProduct.map_one, TensorProduct.map_add_left, ← TensorProduct.map_mul, mul_one]

omit [CharP K 2] in
theorem asAlg_sqE_cube₂ {D V₁ V₂ V₃ : Type} [Group D] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (ρ₁ : Representation K D V₁) (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃) (h : D)
    (h1 : ρ₁ h = 1) (h3 : ρ₃ h = 1) :
    (cubeRep ρ₁ ρ₂ ρ₃).asAlgebraHom (sqE (K := K) h) =
      TensorProduct.map 1 (TensorProduct.map (ρ₂ h + ρ₂ h * ρ₂ h) 1) := by
  rw [asAlg_sqE, cubeRep, Representation.tprod_apply, Representation.tprod_apply, h1, h3,
    ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, ← TensorProduct.map_add_right]
  simp only [mul_one]
  rw [← TensorProduct.map_add_left]

omit [CharP K 2] in
theorem asAlg_sqE_cube₃ {D V₁ V₂ V₃ : Type} [Group D] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (ρ₁ : Representation K D V₁) (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃) (h : D)
    (h1 : ρ₁ h = 1) (h2 : ρ₂ h = 1) :
    (cubeRep ρ₁ ρ₂ ρ₃).asAlgebraHom (sqE (K := K) h) =
      TensorProduct.map 1 (TensorProduct.map 1 (ρ₃ h + ρ₃ h * ρ₃ h)) := by
  rw [asAlg_sqE, cubeRep, Representation.tprod_apply, Representation.tprod_apply, h1, h2,
    ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, ← TensorProduct.map_add_right]
  simp only [mul_one]
  rw [← TensorProduct.map_add_right]

/-- `M + M²` is idempotent when `M³ = 1` (characteristic 2). -/
theorem sq_add_idem {W : Type} [AddCommGroup W] [Module K W] (M : Module.End K W)
    (h3 : M * M * M = 1) : (M + M * M) * (M + M * M) = M + M * M := by
  have e : (M + M * M) * (M + M * M) = M * M + (M * M * M + M * M * M) + M * M * M * M := by
    noncomm_ring
  rw [e, h3, one_mul, ← two_smul K (1 : Module.End K W), CharTwo.two_eq_zero, zero_smul, add_zero]
  abel

omit [CharP K 2] in
/-- The kernel of `M + M²` is the fixed space of `M`. -/
theorem fix_of_sq_add {W : Type} [AddCommGroup W] [Module K W] (M : Module.End K W)
    (h3 : M * M * M = 1) {x : W} (hx : (M + M * M) x = 0) : M x = x := by
  have h1 : M x + M (M x) = 0 := hx
  have h2 : M (M x) + x = 0 := by
    have := congrArg M h1
    rw [map_add, map_zero] at this
    have e : M (M (M x)) = x := by
      have := congrArg (fun f : Module.End K W => f x) h3
      simpa using this
    rwa [e] at this
  have := congrArg₂ (· - ·) h1 h2
  simp only [sub_self] at this
  rw [← sub_eq_zero, ← this]
  abel

/-- **Glue of `binary_distinct_factors`** (`tensor:binary-insertion-support`). If every factor is `Rich`, an
invariant subspace `P` of a cubic module with positions in three different factors that is killed
by the weight projectors is zero. -/
theorem distinct_factors_of_rich [Fintype K] (hR : ∀ i, Rich (Fm i)) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 ≠ s₂.1) (h13 : s₁.1 ≠ s₃.1) (h23 : s₂.1 ≠ s₃.1) (P : Submodule K _)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    P = ⊥ := by
  set ρ₁ := sRep (Fm := Fm) 2 s₁
  set ρ₂ := sRep (Fm := Fm) 2 s₂
  set ρ₃ := sRep (Fm := Fm) 2 s₃
  -- the elements of order dividing three of each factor
  let A : Fin t → Type := fun i => {g : (Fm i).derived // g ^ 3 = 1}
  let h : (i : Fin t) → A i → KProd K ns Fm := fun i a => Pi.mulSingle i a.1
  have hcube : ∀ (s : Slot t) (a : A s.1),
      (sRep (Fm := Fm) 2 s (h s.1 a)) * (sRep (Fm := Fm) 2 s (h s.1 a)) *
        (sRep (Fm := Fm) 2 s (h s.1 a)) = 1 := by
    intro s a
    rw [← map_mul, ← map_mul, ← pow_two, ← pow_succ]
    have : h s.1 a ^ 3 = 1 := by
      simp only [h, ← Pi.mulSingle_pow, a.2, Pi.mulSingle_one]
    rw [this, map_one]
  let π : (s : Slot t) → A s.1 → Module.End K (Fin (ns s.1) → K) := fun s a =>
    sRep (Fm := Fm) 2 s (h s.1 a) + sRep (Fm := Fm) 2 s (h s.1 a) * sRep (Fm := Fm) 2 s (h s.1 a)
  have hsep : ∀ s : Slot t, ∀ x, (∀ a, π s a x = 0) → x = 0 := by
    intro s x hx
    by_contra hx0
    obtain ⟨g, hg, hg3, hmv⟩ := rich_twistDual (hR s.1) s.2.1 s.2.2 hx0
    let a : A s.1 := ⟨⟨g, hg⟩, Subtype.ext (by simpa using hg3)⟩
    apply hmv
    have := fix_of_sq_add _ (hcube s a) (hx a)
    simpa [h, sRep, basicRep_mulSingle_self, a] using this
  -- the actions on `T`
  have hT : ∀ (a₁ : A s₁.1) (a₂ : A s₂.1) (a₃ : A s₃.1),
      (cubeRep ρ₁ ρ₂ ρ₃).asAlgebraHom
        (sqE (K := K) (h s₁.1 a₁) * sqE (K := K) (h s₂.1 a₂) * sqE (K := K) (h s₃.1 a₃)) =
      TensorProduct.map (π s₁ a₁) (TensorProduct.map (π s₂ a₂) (π s₃ a₃)) := by
    intro a₁ a₂ a₃
    rw [map_mul, map_mul,
      asAlg_sqE_cube₁ ρ₁ ρ₂ ρ₃ _ (basicRep_mulSingle_ne (Ne.symm h12) _ _ _)
        (basicRep_mulSingle_ne (Ne.symm h13) _ _ _),
      asAlg_sqE_cube₂ ρ₁ ρ₂ ρ₃ _ (basicRep_mulSingle_ne h12 _ _ _)
        (basicRep_mulSingle_ne (Ne.symm h23) _ _ _),
      asAlg_sqE_cube₃ ρ₁ ρ₂ ρ₃ _ (basicRep_mulSingle_ne h13 _ _ _)
        (basicRep_mulSingle_ne h23 _ _ _)]
    simp only [← TensorProduct.map_mul, mul_one, one_mul, π]
    rfl
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine sep3 (π s₁) (π s₂) (π s₃) (hsep s₁) (hsep s₂) (hsep s₃) x fun a₁ a₂ a₃ => ?_
  rw [← hT]
  refine hW _ ?_ ?_ x hx
  · -- zero in degree at most two
    intro s s'
    rw [map_mul, map_mul]
    rcases exists_miss h12 h13 h23 s s' with ⟨m, m'⟩ | ⟨m, m'⟩ | ⟨m, m'⟩
    · rw [asAlg_sqE_of_one _ _ (by
        rw [Representation.tprod_apply, slotRep_mulSingle_of_miss m,
          slotRep_mulSingle_of_miss m', TensorProduct.map_one]), zero_mul, zero_mul]
    · rw [asAlg_sqE_of_one _ (h s₂.1 a₂) (by
        rw [Representation.tprod_apply, slotRep_mulSingle_of_miss m,
          slotRep_mulSingle_of_miss m', TensorProduct.map_one]), mul_zero, zero_mul]
    · rw [asAlg_sqE_of_one _ (h s₃.1 a₃) (by
        rw [Representation.tprod_apply, slotRep_mulSingle_of_miss m,
          slotRep_mulSingle_of_miss m', TensorProduct.map_one]), mul_zero]
  · -- idempotent on `T`
    rw [hT, IsIdempotentElem, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
      sq_add_idem _ (hcube s₁ a₁), sq_add_idem _ (hcube s₂ a₂), sq_add_idem _ (hcube s₃ a₃)]

/-- Every factor of a product in the range of `tensor:binary-insertion-support` is `Rich`. -/
theorem rich_of_inRange (hF : KProd.InRange Fm 36 12) (i : Fin t) [Fintype K] :
    Rich (Fm i) := by
  obtain ⟨hV, hn, hW⟩ := hF i
  generalize Fm i = F at hV hW ⊢
  cases F with
  | linear => exact rich_linear (by omega)
  | symplectic J => exact rich_symplectic J hV
  | unitary σ H =>
    obtain ⟨U, hU, hUiso⟩ := hW
    have hne : U ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hU
      omega
    obtain ⟨e, heU, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact rich_unitary hV he0 (hUiso e heU e heU)
  | orthogonal Q => exact rich_orthogonal Q hV (by omega)

end Glue

end GroupIso.Classical.P6bPrCubA
