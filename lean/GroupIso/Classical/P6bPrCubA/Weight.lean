import GroupIso.Classical.P6bPrCubA.Distinct

/-!
# The weight-space step of `tensor:binary-insertion-support`

The character-support argument of `family:char2-invariant-tools`, `tensor:binary-insertion-support`, in the namespace
`GroupIso.Classical.P6bPrCubA`: "a natural module has characters supported on one plane, whereas
a tensor product of at most two natural modules, duals, or twists has characters supported on at
most two planes. Taking invariants and weight spaces for this torus is exact. Thus `P` has no
component whose three positions lie in three different planes. This remains true after every
group conjugation."

Three commuting elements `h₀, h₁, h₂` of `D` of order dividing three are *admissible*
(`Adm3`) when, on every natural, dual, twisted or trivial module, `(h_j - 1)(h_l - 1) = 0` for
`j ≠ l` (for elements acting on mutually orthogonal blocks, the image of `h_l - 1` lies in the
fixed space of `h_j`). For `E(h) = h + h²` (the complement of the averaging idempotent of `⟨h⟩`
in characteristic 2), the element `c = E(h₀) E(h₁) E(h₂)` of `K[D]`:

* acts as zero on every tensor product of at most two basic modules (`killsDeg2_adm`): on such a
  product decompose each factor by the commuting idempotents `E(h_j)` and `1 + Σ_j E(h_j)`; each
  piece is fixed by some `h_j` in both factors (two factors miss one of the three indices), where
  `E(h_j)` acts as `1 + 1 = 0` (`kill_two`);
* is an idempotent on `T`, and `(E₁(h₀) ⊗ E₂(h₁) ⊗ E₃(h₂)) ∘ c = E₁(h₀) ⊗ E₂(h₁) ⊗ E₃(h₂)`,
  `E_k(h)` the action of `E(h)` on the `k`-th position.

Hence `WeightKilled` gives `(E₁(h₀) ⊗ E₂(h₁) ⊗ E₃(h₂)) x = 0` for every `x ∈ P` and every
admissible triple (`triKilled_of_weightKilled`). This is the property `TriKilled`, the input of the
coordinate steps of the same-factor and two-factor cases.
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped TensorProduct

/-! ## Commuting elements of order three with orthogonal supports -/

section Abstract

variable {K : Type} [Field K] [CharP K 2] {A : Type} [AddCommGroup A] [Module K A]

/-- `M + M²`. -/
def eP (M : Module.End K A) : Module.End K A := M + M * M

theorem eP_mul_sub (M L : Module.End K A) (hML : (M - 1) * (L - 1) = 0) :
    eP M * (L - 1) = 0 := by
  have e1 : M * (L - 1) = L - 1 := by
    have : M * (L - 1) = (M - 1) * (L - 1) + (L - 1) := by noncomm_ring
    rw [this, hML, zero_add]
  have e2 : M * M * (L - 1) = L - 1 := by rw [mul_assoc, e1, e1]
  rw [eP, add_mul, e1, e2, ← two_smul K, CharTwo.two_eq_zero, zero_smul]

theorem sub_mul_eP (M L : Module.End K A) (hLM : (L - 1) * (M - 1) = 0) :
    (L - 1) * eP M = 0 := by
  have e1 : (L - 1) * M = L - 1 := by
    have : (L - 1) * M = (L - 1) * (M - 1) + (L - 1) := by noncomm_ring
    rw [this, hLM, zero_add]
  have e2 : (L - 1) * (M * M) = L - 1 := by rw [← mul_assoc, e1, e1]
  rw [eP, mul_add, e1, e2, ← two_smul K, CharTwo.two_eq_zero, zero_smul]

theorem mul_eP_eq (M L : Module.End K A) (hLM : (L - 1) * (M - 1) = 0) : L * eP M = eP M := by
  have := sub_mul_eP M L hLM
  rw [sub_mul, one_mul, sub_eq_zero] at this
  exact this

theorem eP_mul_eq (M L : Module.End K A) (hML : (M - 1) * (L - 1) = 0) : eP M * L = eP M := by
  have := eP_mul_sub M L hML
  rw [mul_sub, mul_one, sub_eq_zero] at this
  exact this

theorem eP_idem (M : Module.End K A) (h3 : M * M * M = 1) : eP M * eP M = eP M :=
  sq_add_idem M h3

omit [CharP K 2] in
theorem mul_one_add_eP (M : Module.End K A) (h3 : M * M * M = 1) :
    M * (1 + eP M) = 1 + eP M := by
  have : M * (1 + eP M) = M + M * M + M * M * M := by rw [eP]; noncomm_ring
  rw [this, h3, eP]
  abel

omit [CharP K 2] in
theorem commute_of_sub (M L : Module.End K A) (hML : (M - 1) * (L - 1) = 0)
    (hLM : (L - 1) * (M - 1) = 0) : M * L = L * M := by
  have e : M * L - L * M = (M - 1) * (L - 1) - (L - 1) * (M - 1) := by noncomm_ring
  rw [← sub_eq_zero, e, hML, hLM, sub_zero]

/-- The pieces of the decomposition `1 = R + E(M₀) + E(M₁) + E(M₂)`, `R = 1 + Σ_j E(M_j)`. -/
def piece (M : Fin 3 → Module.End K A) : Option (Fin 3) → Module.End K A
  | none => 1 + ∑ l, eP (M l)
  | some j => eP (M j)

theorem sum_piece (M : Fin 3 → Module.End K A) (x : A) :
    ∑ α : Option (Fin 3), piece M α x = x := by
  rw [Fintype.sum_option]
  simp only [piece, LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply]
  rw [add_assoc, ← two_smul K (∑ l, eP (M l) x), CharTwo.two_eq_zero, zero_smul, add_zero]

/-- Every piece is fixed by `M_j` for every `j` it does not name. -/
theorem mul_piece (M : Fin 3 → Module.End K A) (h3 : ∀ j, M j * M j * M j = 1)
    (hX : ∀ j l, j ≠ l → (M j - 1) * (M l - 1) = 0) (α : Option (Fin 3)) (j : Fin 3)
    (hα : α ≠ some j) : M j * piece M α = piece M α := by
  cases α with
  | some l =>
    have hl : l ≠ j := fun h => hα (by rw [h])
    exact mul_eP_eq _ _ (hX j l (Ne.symm hl))
  | none =>
    have key : ∀ l ∈ Finset.univ.erase j, M j * eP (M l) = eP (M l) := fun l hl =>
      mul_eP_eq _ _ (hX j l (Ne.symm (Finset.ne_of_mem_erase hl)))
    have e := mul_one_add_eP (M j) (h3 j)
    simp only [piece]
    rw [mul_add, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl key, ← add_assoc,
      ← mul_add, e, add_assoc]

/-- Two positions miss one of three indices. -/
theorem exists_avoid (α β : Option (Fin 3)) : ∃ j : Fin 3, α ≠ some j ∧ β ≠ some j := by
  revert α β
  decide

end Abstract

section TwoSlot

variable {K : Type} [Field K] [CharP K 2] {A B : Type} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]

/-- `M ⊗ N + M² ⊗ N²`, the action of `h + h²` on a tensor product. -/
def eT (M : Module.End K A) (N : Module.End K B) : Module.End K (A ⊗[K] B) :=
  TensorProduct.map M N + TensorProduct.map (M * M) (N * N)

theorem eT_tmul_fix {M : Module.End K A} {N : Module.End K B} {a : A} {b : B} (ha : M a = a)
    (hb : N b = b) : eT M N (a ⊗ₜ b) = 0 := by
  simp only [eT, LinearMap.add_apply, TensorProduct.map_tmul, mul_apply_eq_comp, ha, hb]
  rw [← two_smul K (a ⊗ₜ[K] b), CharTwo.two_eq_zero, zero_smul]

omit [CharP K 2] in
theorem eT_commute {M L : Module.End K A} {N N' : Module.End K B} (hM : M * L = L * M)
    (hN : N * N' = N' * N) : eT M N * eT L N' = eT L N' * eT M N := by
  have hM2 : M * (L * L) = L * L * M := by
    rw [← mul_assoc, hM, mul_assoc, hM, mul_assoc]
  have hM3 : M * M * L = L * (M * M) := by
    rw [mul_assoc, hM, ← mul_assoc, hM, mul_assoc]
  have hM4 : M * M * (L * L) = L * L * (M * M) := by
    rw [← mul_assoc, hM3, mul_assoc, hM3, ← mul_assoc]
  have hN2 : N * (N' * N') = N' * N' * N := by
    rw [← mul_assoc, hN, mul_assoc, hN, mul_assoc]
  have hN3 : N * N * N' = N' * (N * N) := by
    rw [mul_assoc, hN, ← mul_assoc, hN, mul_assoc]
  have hN4 : N * N * (N' * N') = N' * N' * (N * N) := by
    rw [← mul_assoc, hN3, mul_assoc, hN3, ← mul_assoc]
  simp only [eT, add_mul, mul_add, ← TensorProduct.map_mul]
  rw [hM, hN, hM2, hN2, hM3, hN3, hM4, hN4]
  abel

/-- **Two slots**: for commuting `M_j` (on `A`) and `N_j` (on `B`) of order dividing three with
`(M_j - 1)(M_l - 1) = 0`, `(N_j - 1)(N_l - 1) = 0` (`j ≠ l`), the product of the three
`M_j ⊗ N_j + M_j² ⊗ N_j²` is zero. -/
theorem kill_two (M : Fin 3 → Module.End K A) (N : Fin 3 → Module.End K B)
    (hM3 : ∀ j, M j * M j * M j = 1) (hN3 : ∀ j, N j * N j * N j = 1)
    (hMX : ∀ j l, j ≠ l → (M j - 1) * (M l - 1) = 0)
    (hNX : ∀ j l, j ≠ l → (N j - 1) * (N l - 1) = 0) :
    eT (M 0) (N 0) * eT (M 1) (N 1) * eT (M 2) (N 2) = 0 := by
  have hc : ∀ j l, eT (M j) (N j) * eT (M l) (N l) = eT (M l) (N l) * eT (M j) (N j) := by
    intro j l
    by_cases hjl : j = l
    · rw [hjl]
    · exact eT_commute (commute_of_sub _ _ (hMX j l hjl) (hMX l j (Ne.symm hjl)))
        (commute_of_sub _ _ (hNX j l hjl) (hNX l j (Ne.symm hjl)))
  apply TensorProduct.ext'
  intro a b
  rw [LinearMap.zero_apply, ← sum_piece M a, ← sum_piece N b, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_eq_zero fun β _ => ?_
  obtain ⟨j, hα, hβ⟩ := exists_avoid α β
  have hz : eT (M j) (N j) (piece M α a ⊗ₜ piece N β b) = 0 :=
    eT_tmul_fix (by rw [← mul_apply_eq_comp, mul_piece M hM3 hMX α j hα])
      (by rw [← mul_apply_eq_comp, mul_piece N hN3 hNX β j hβ])
  fin_cases j
  · simp only [Fin.zero_eta] at hz
    have : eT (M 0) (N 0) * (eT (M 1) (N 1) * eT (M 2) (N 2)) =
        eT (M 1) (N 1) * eT (M 2) (N 2) * eT (M 0) (N 0) := by
      rw [← mul_assoc, hc 0 1, mul_assoc, hc 0 2, ← mul_assoc]
    rw [mul_assoc, this, mul_apply_eq_comp, hz, map_zero]
  · simp only [Fin.mk_one] at hz
    have : eT (M 0) (N 0) * eT (M 1) (N 1) * eT (M 2) (N 2) =
        eT (M 0) (N 0) * eT (M 2) (N 2) * eT (M 1) (N 1) := by
      rw [mul_assoc, hc 1 2, ← mul_assoc]
    rw [this, mul_apply_eq_comp, hz, map_zero]
  · simp only [Fin.reduceFinMk] at hz
    rw [mul_apply_eq_comp, hz, map_zero]

end TwoSlot

/-! ## Admissible triples and `TriKilled` -/

section Cube

variable {K : Type} [Field K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-- An **admissible triple** `h₀, h₁, h₂` of `D`: commuting, of order dividing three, and
`(h_j - 1)(h_l - 1) = 0` (`j ≠ l`) on every natural, dual, twisted or trivial module. -/
def Adm3 (h : Fin 3 → KProd K ns Fm) : Prop :=
  (∀ j, h j ^ 3 = 1) ∧ (∀ j l, Commute (h j) (h l)) ∧
    ∀ (s : Option (Fin t × ℕ × Bool)) (j l : Fin 3), j ≠ l →
      (slotRep (Fm := Fm) 2 s (h j) - 1) * (slotRep (Fm := Fm) 2 s (h l) - 1) = 0

/-- **`TriKilled`**: for every admissible triple, `E₁(h₀) ⊗ E₂(h₁) ⊗ E₃(h₂)` kills `P`, where
`E_k(h) = ρ_k(h) + ρ_k(h)²`. -/
def TriKilled {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] (ρ₁ : Representation K (KProd K ns Fm) V₁)
    (ρ₂ : Representation K (KProd K ns Fm) V₂) (ρ₃ : Representation K (KProd K ns Fm) V₃)
    (P : Submodule K (V₁ ⊗[K] (V₂ ⊗[K] V₃))) : Prop :=
  ∀ h : Fin 3 → KProd K ns Fm, Adm3 h → ∀ x ∈ P,
    TensorProduct.map (eP (ρ₁ (h 0))) (TensorProduct.map (eP (ρ₂ (h 1))) (eP (ρ₃ (h 2)))) x = 0

omit [CharP K 2] in
theorem rep_cube {D W : Type} [Group D] [AddCommGroup W] [Module K W]
    (ρ : Representation K D W) {h : D} (h3 : h ^ 3 = 1) : ρ h * ρ h * ρ h = 1 := by
  rw [← map_mul, ← map_mul, ← pow_two, ← pow_succ, h3, map_one]

omit [CharP K 2] in
theorem tprod_apply_eq {D W W' : Type} [Group D] [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (ρ : Representation K D W) (ρ' : Representation K D W') (h : D) :
    ρ.tprod ρ' h = TensorProduct.map (ρ h) (ρ' h) := Representation.tprod_apply ρ ρ' h

omit [CharP K 2] in
theorem asAlg_sqE_tprod {D W W' : Type} [Group D] [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] (ρ : Representation K D W) (ρ' : Representation K D W')
    (h : D) : (ρ.tprod ρ').asAlgebraHom (sqE (K := K) h) = eT (ρ h) (ρ' h) := by
  rw [asAlg_sqE, tprod_apply_eq, eT, ← TensorProduct.map_mul]

/-- `c = E(h₀) E(h₁) E(h₂)` acts as zero in degree at most two. -/
theorem killsDeg2_adm {h : Fin 3 → KProd K ns Fm} (hA : Adm3 h) :
    KillsDeg2 (Fm := Fm) 2 (sqE (K := K) (h 0) * sqE (K := K) (h 1) * sqE (K := K) (h 2)) := by
  intro s₁ s₂
  rw [map_mul, map_mul, asAlg_sqE_tprod, asAlg_sqE_tprod, asAlg_sqE_tprod]
  exact kill_two (fun j => slotRep (Fm := Fm) 2 s₁ (h j)) (fun j => slotRep (Fm := Fm) 2 s₂ (h j))
    (fun j => rep_cube _ (hA.1 j)) (fun j => rep_cube _ (hA.1 j)) (hA.2.2 s₁) (hA.2.2 s₂)

/-- The orthogonality relations on a slot module. -/
theorem adm_slot {h : Fin 3 → KProd K ns Fm} (hA : Adm3 h) (s : Slot t) (j l : Fin 3)
    (hjl : j ≠ l) :
    (sRep (Fm := Fm) 2 s (h j) - 1) * (sRep (Fm := Fm) 2 s (h l) - 1) = 0 :=
  hA.2.2 (some s) j l hjl

section Proj

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]

omit [CharP K 2] in
theorem cube_apply_eq {D : Type} [Group D] (ρ₁ : Representation K D V₁)
    (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃) (h : D) :
    cubeRep ρ₁ ρ₂ ρ₃ h = TensorProduct.map (ρ₁ h) (TensorProduct.map (ρ₂ h) (ρ₃ h)) := by
  rw [cubeRep, Representation.tprod_apply, Representation.tprod_apply]

omit [CharP K 2] in
theorem asAlg_sqE_cube {D : Type} [Group D] (ρ₁ : Representation K D V₁)
    (ρ₂ : Representation K D V₂) (ρ₃ : Representation K D V₃) (h : D) :
    (cubeRep ρ₁ ρ₂ ρ₃).asAlgebraHom (sqE (K := K) h) =
      TensorProduct.map (ρ₁ h) (TensorProduct.map (ρ₂ h) (ρ₃ h)) +
      TensorProduct.map (ρ₁ h * ρ₁ h) (TensorProduct.map (ρ₂ h * ρ₂ h) (ρ₃ h * ρ₃ h)) := by
  rw [asAlg_sqE, cube_apply_eq, ← TensorProduct.map_mul, ← TensorProduct.map_mul]

omit [CharP K 2] in
theorem sq_of_mul {W : Type} [AddCommGroup W] [Module K W] {F M : Module.End K W}
    (h : F * M = F) : F * (M * M) = F := by rw [← mul_assoc, h, h]

omit [CharP K 2] in
/-- Composition with `E(h)` when `h` acts through `E` in the first position and trivially
modulo the kernels in the other two. -/
theorem proj_sqE₁ {F₁ M₁ : Module.End K V₁} {F₂ M₂ : Module.End K V₂} {F₃ M₃ : Module.End K V₃}
    (e₁ : F₁ * (M₁ + M₁ * M₁) = F₁) (e₂ : F₂ * M₂ = F₂) (e₃ : F₃ * M₃ = F₃) :
    TensorProduct.map F₁ (TensorProduct.map F₂ F₃) *
        (TensorProduct.map M₁ (TensorProduct.map M₂ M₃) +
          TensorProduct.map (M₁ * M₁) (TensorProduct.map (M₂ * M₂) (M₃ * M₃))) =
      TensorProduct.map F₁ (TensorProduct.map F₂ F₃) := by
  simp only [mul_add, ← TensorProduct.map_mul]
  rw [e₂, e₃, sq_of_mul e₂, sq_of_mul e₃, ← TensorProduct.map_add_left, ← mul_add, e₁]

omit [CharP K 2] in
theorem proj_sqE₂ {F₁ M₁ : Module.End K V₁} {F₂ M₂ : Module.End K V₂} {F₃ M₃ : Module.End K V₃}
    (e₁ : F₁ * M₁ = F₁) (e₂ : F₂ * (M₂ + M₂ * M₂) = F₂) (e₃ : F₃ * M₃ = F₃) :
    TensorProduct.map F₁ (TensorProduct.map F₂ F₃) *
        (TensorProduct.map M₁ (TensorProduct.map M₂ M₃) +
          TensorProduct.map (M₁ * M₁) (TensorProduct.map (M₂ * M₂) (M₃ * M₃))) =
      TensorProduct.map F₁ (TensorProduct.map F₂ F₃) := by
  simp only [mul_add, ← TensorProduct.map_mul]
  rw [e₁, e₃, sq_of_mul e₁, sq_of_mul e₃, ← TensorProduct.map_add_right,
    ← TensorProduct.map_add_left, ← mul_add, e₂]

omit [CharP K 2] in
theorem proj_sqE₃ {F₁ M₁ : Module.End K V₁} {F₂ M₂ : Module.End K V₂} {F₃ M₃ : Module.End K V₃}
    (e₁ : F₁ * M₁ = F₁) (e₂ : F₂ * M₂ = F₂) (e₃ : F₃ * (M₃ + M₃ * M₃) = F₃) :
    TensorProduct.map F₁ (TensorProduct.map F₂ F₃) *
        (TensorProduct.map M₁ (TensorProduct.map M₂ M₃) +
          TensorProduct.map (M₁ * M₁) (TensorProduct.map (M₂ * M₂) (M₃ * M₃))) =
      TensorProduct.map F₁ (TensorProduct.map F₂ F₃) := by
  simp only [mul_add, ← TensorProduct.map_mul]
  rw [e₁, e₂, sq_of_mul e₁, sq_of_mul e₂, ← TensorProduct.map_add_right,
    ← TensorProduct.map_add_right, ← mul_add, e₃]

end Proj

omit [CharP K 2] in
theorem commute_sqE {D : Type} [Group D] {a b : D} (hab : Commute a b) :
    Commute (sqE (K := K) a) (sqE (K := K) b) := by
  have hc : Commute (MonoidAlgebra.of K D a) (MonoidAlgebra.of K D b) := hab.map _
  exact (hc.add_right (hc.mul_right hc)).add_left
    ((hc.add_right (hc.mul_right hc)).mul_left (hc.add_right (hc.mul_right hc)))

/-- **The weight-space step** (`family:char2-invariant-tools`, `tensor:binary-insertion-support`): `WeightKilled` implies
`TriKilled`. For an admissible triple, `c = E(h₀) E(h₁) E(h₂)` is an idempotent on `T` that acts as
zero in degree at most two (`killsDeg2_adm`), so it kills `P`; and
`(E₁(h₀) ⊗ E₂(h₁) ⊗ E₃(h₂)) ∘ c = E₁(h₀) ⊗ E₂(h₁) ⊗ E₃(h₂)`. -/
theorem triKilled_of_weightKilled (s₁ s₂ s₃ : Slot t) (P : Submodule K _)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    TriKilled (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) P := by
  intro h hA x hx
  set ρ₁ := sRep (Fm := Fm) 2 s₁
  set ρ₂ := sRep (Fm := Fm) 2 s₂
  set ρ₃ := sRep (Fm := Fm) 2 s₃
  set ρ := cubeRep ρ₁ ρ₂ ρ₃
  have hi : ∀ j, IsIdempotentElem (ρ.asAlgebraHom (sqE (K := K) (h j))) := fun j => by
    rw [asAlg_sqE]; exact sq_add_idem _ (rep_cube _ (hA.1 j))
  have hcm : ∀ j l, Commute (ρ.asAlgebraHom (sqE (K := K) (h j)))
      (ρ.asAlgebraHom (sqE (K := K) (h l))) := fun j l =>
    (commute_sqE (hA.2.1 j l)).map _
  have hidem : IsIdempotentElem (ρ.asAlgebraHom
      (sqE (K := K) (h 0) * sqE (K := K) (h 1) * sqE (K := K) (h 2))) := by
    rw [map_mul, map_mul]
    exact IsIdempotentElem.mul_of_commute ((hcm 0 2).mul_left (hcm 1 2))
      (IsIdempotentElem.mul_of_commute (hcm 0 1) (hi 0) (hi 1)) (hi 2)
  have hcx := hW _ (killsDeg2_adm hA) hidem x hx
  -- the projection absorbs `c`
  have hid : ∀ (k : Slot t) (j : Fin 3), eP (sRep (Fm := Fm) 2 k (h j)) *
      (sRep (Fm := Fm) 2 k (h j) + sRep (Fm := Fm) 2 k (h j) * sRep (Fm := Fm) 2 k (h j)) =
      eP (sRep (Fm := Fm) 2 k (h j)) := fun k j =>
    eP_idem _ (rep_cube _ (hA.1 j))
  have hne : ∀ (k : Slot t) (j l : Fin 3), j ≠ l →
      eP (sRep (Fm := Fm) 2 k (h j)) * sRep (Fm := Fm) 2 k (h l) =
        eP (sRep (Fm := Fm) 2 k (h j)) := fun k j l hjl =>
    eP_mul_eq _ _ (adm_slot hA k j l hjl)
  have habs : TensorProduct.map (eP (ρ₁ (h 0))) (TensorProduct.map (eP (ρ₂ (h 1)))
        (eP (ρ₃ (h 2)))) * ρ.asAlgebraHom
        (sqE (K := K) (h 0) * sqE (K := K) (h 1) * sqE (K := K) (h 2)) =
      TensorProduct.map (eP (ρ₁ (h 0))) (TensorProduct.map (eP (ρ₂ (h 1))) (eP (ρ₃ (h 2)))) := by
    rw [map_mul, map_mul, asAlg_sqE_cube, asAlg_sqE_cube, asAlg_sqE_cube, ← mul_assoc,
      ← mul_assoc, proj_sqE₁ (hid s₁ 0) (hne s₂ 1 0 (by decide)) (hne s₃ 2 0 (by decide)),
      proj_sqE₂ (hne s₁ 0 1 (by decide)) (hid s₂ 1) (hne s₃ 2 1 (by decide)),
      proj_sqE₃ (hne s₁ 0 2 (by decide)) (hne s₂ 1 2 (by decide)) (hid s₃ 2)]
  rw [← habs, mul_apply_eq_comp, hcx, map_zero]

end Cube

end GroupIso.Classical.P6bPrCubA
