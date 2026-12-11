import GroupIso.Classical.P6bPrCubA.SpCoordC

/-!
# Two positions in one factor: the glue

Helpers for `GroupIso.Classical.binary_two_factors_tri` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`, characteristic 2.

When exactly two positions of the cubic module `T` belong to one factor `i` and the third to a
different factor `i'`, admissible triples made of two elements of factor `i` and one element of
order three of factor `i'` kill `P`. Since every nonzero vector of the free position is moved by
an element of order three of its factor (`P6bPrCubA.Rich`: "the free factor has no fixed natural
vector; conjugating its torus tests every free coordinate", `tensor:binary-insertion-support`), the free position
can be dropped: every slice of `u ∈ P` along a basis of the free position is killed by the
admissible pairs of factor `i` (`PairKilled`). If such slices are always invariants
(`PairInvStmt`, the two-position statement for the type of factor `i`), then `P ≤ J(T)`
(`two_factors_12`, `two_factors_13`, `two_factors_23` in `TwoFac.lean`).
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section Defs

variable {K : Type} [Field K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-- A tensor of two positions of factor `i` is killed by the admissible pairs of factor `i`. -/
def PairKilled (i : Fin t) (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool)
    (v : (Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)) : Prop :=
  ∀ g₀ g₁ : (Fm i).derived, g₀ ^ 3 = 1 → g₁ ^ 3 = 1 →
    (((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      (((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0 →
    (((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      (((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0 →
    TensorProduct.map (eP (sRep (Fm := Fm) 2 (i, rA, dA) (Pi.mulSingle i g₀)))
      (eP (sRep (Fm := Fm) 2 (i, rB, dB) (Pi.mulSingle i g₁))) v = 0

/-- **The two-position statement** for factor `i`: a subspace of `V_A ⊗ V_B` (two positions of
factor `i`) that is invariant under factor `i` and killed by its admissible pairs consists of
invariants. -/
def PairInvStmt (i : Fin t) (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool) : Prop :=
  ∀ S : Submodule K ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)),
    (∀ x : (Fm i).derived, ∀ v ∈ S,
      ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))) (Pi.mulSingle i x) v
        ∈ S) →
    (∀ v ∈ S, PairKilled (Fm := Fm) i rA dA rB dB v) →
    S ≤ ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))).invariants

end Defs

section Adm

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] in
theorem adm3_perm {h : Fin 3 → KProd K ns Fm} (hA : Adm3 h) (σ : Equiv.Perm (Fin 3)) :
    Adm3 (h ∘ σ) :=
  ⟨fun j => hA.1 (σ j), fun j l => hA.2.1 (σ j) (σ l),
    fun s j l hjl => hA.2.2 s (σ j) (σ l) (σ.injective.ne hjl)⟩

/-- Two elements of factor `i` with the relations and one element of order dividing three of
another factor form an admissible triple. -/
theorem adm3_mix {i i' : Fin t} (hii' : i ≠ i') (g₀ g₁ : (Fm i).derived) (g₂ : (Fm i').derived)
    (h0 : g₀ ^ 3 = 1) (h1 : g₁ ^ 3 = 1) (h2 : g₂ ^ 3 = 1)
    (h01 : (((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      (((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0)
    (h10 : (((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      (((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0) :
    Adm3 (![Pi.mulSingle i g₀, Pi.mulSingle i g₁, Pi.mulSingle i' g₂] : Fin 3 → KProd K ns Fm) := by
  -- the pair in factor `i` is an admissible triple with the identity
  have hA := adm3_single (Fm := Fm) i ![g₀, g₁, 1]
    (fun j => by fin_cases j; exacts [h0, h1, one_pow 3])
    (fun j l hjl => by
      fin_cases j <;> fin_cases l
      all_goals first | exact absurd rfl hjl | exact h01 | exact h10 | simp)
  have hc01 : Commute (Pi.mulSingle i g₀ : KProd K ns Fm) (Pi.mulSingle i g₁) := hA.2.1 0 1
  have hcomm : ∀ (x : (Fm i).derived) (y : (Fm i').derived),
      Commute (Pi.mulSingle i x : KProd K ns Fm) (Pi.mulSingle i' y) :=
    fun x y => Pi.mulSingle_commute (f := fun k => (Fm k).derived) hii' x y
  have hpow : ∀ {k : Fin t} (x : (Fm k).derived), x ^ 3 = 1 →
      (Pi.mulSingle k x : KProd K ns Fm) ^ 3 = 1 := fun x hx => by
    rw [← Pi.mulSingle_pow, hx, Pi.mulSingle_one]
  refine ⟨fun j => ?_, fun j l => ?_, fun s j l hjl => ?_⟩
  · fin_cases j
    exacts [hpow _ h0, hpow _ h1, hpow _ h2]
  · fin_cases j <;> fin_cases l
    exacts [Commute.refl _, hc01, hcomm _ _, hc01.symm, Commute.refl _, hcomm _ _,
      (hcomm _ _).symm, (hcomm _ _).symm, Commute.refl _]
  · -- the factor `i'` element acts trivially where the others act
    have key : ∀ (x : (Fm i).derived),
        (slotRep (Fm := Fm) 2 s (Pi.mulSingle i x) - 1) *
          (slotRep (Fm := Fm) 2 s (Pi.mulSingle i' g₂) - 1) = 0 ∧
        (slotRep (Fm := Fm) 2 s (Pi.mulSingle i' g₂) - 1) *
          (slotRep (Fm := Fm) 2 s (Pi.mulSingle i x) - 1) = 0 := by
      intro x
      cases s with
      | none =>
        show ((1 : Representation K (KProd K ns Fm) (Fin 1 → K)) _ - 1) *
          ((1 : Representation K (KProd K ns Fm) (Fin 1 → K)) _ - 1) = 0 ∧
          ((1 : Representation K (KProd K ns Fm) (Fin 1 → K)) _ - 1) *
          ((1 : Representation K (KProd K ns Fm) (Fin 1 → K)) _ - 1) = 0
        simp
      | some y =>
        obtain ⟨k, r, d⟩ := y
        show (basicRep (Fm := Fm) 2 k r d (Pi.mulSingle i x) - 1) *
          (basicRep (Fm := Fm) 2 k r d (Pi.mulSingle i' g₂) - 1) = 0 ∧
          (basicRep (Fm := Fm) 2 k r d (Pi.mulSingle i' g₂) - 1) *
          (basicRep (Fm := Fm) 2 k r d (Pi.mulSingle i x) - 1) = 0
        by_cases hk : k = i
        · subst hk
          rw [basicRep_mulSingle_ne hii', sub_self, mul_zero, zero_mul]
          exact ⟨rfl, rfl⟩
        · rw [basicRep_mulSingle_ne hk (Fm := Fm), sub_self, zero_mul, mul_zero]
          exact ⟨rfl, rfl⟩
    fin_cases j <;> fin_cases l
    exacts [absurd rfl hjl, hA.2.2 s 0 1 (by decide), (key g₀).1, hA.2.2 s 1 0 (by decide),
      absurd rfl hjl, (key g₁).1, (key g₀).2, (key g₁).2, absurd rfl hjl]

end Adm

section Slices

variable {K : Type} [Field K] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

/-- The slice along a functional on the third position. -/
noncomputable def sl₃ (f : V₃ →ₗ[K] K) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] V₁ ⊗[K] V₂ :=
  (TensorProduct.rid K (V₁ ⊗[K] V₂)).toLinearMap ∘ₗ
    (TensorProduct.assoc K V₁ V₂ K).symm.toLinearMap ∘ₗ
      LinearMap.lTensor V₁ (LinearMap.lTensor V₂ f)

/-- The slice along a functional on the second position. -/
noncomputable def sl₂ (f : V₂ →ₗ[K] K) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] V₁ ⊗[K] V₃ :=
  LinearMap.lTensor V₁ ((TensorProduct.lid K V₃).toLinearMap ∘ₗ LinearMap.rTensor V₃ f)

/-- The slice along a functional on the first position. -/
noncomputable def sl₁ (f : V₁ →ₗ[K] K) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] V₂ ⊗[K] V₃ :=
  (TensorProduct.lid K (V₂ ⊗[K] V₃)).toLinearMap ∘ₗ LinearMap.rTensor (V₂ ⊗[K] V₃) f

theorem sl₃_tmul (f : V₃ →ₗ[K] K) (x : V₁) (y : V₂) (z : V₃) :
    sl₃ (V₁ := V₁) (V₂ := V₂) f (x ⊗ₜ (y ⊗ₜ z)) = f z • (x ⊗ₜ y) := by
  simp [sl₃, TensorProduct.smul_tmul']

theorem sl₂_tmul (f : V₂ →ₗ[K] K) (x : V₁) (y : V₂) (z : V₃) :
    sl₂ (V₁ := V₁) (V₃ := V₃) f (x ⊗ₜ (y ⊗ₜ z)) = f y • (x ⊗ₜ z) := by
  simp [sl₂, TensorProduct.smul_tmul']

theorem sl₁_tmul (f : V₁ →ₗ[K] K) (x : V₁) (y : V₂) (z : V₃) :
    sl₁ (V₂ := V₂) (V₃ := V₃) f (x ⊗ₜ (y ⊗ₜ z)) = f x • (y ⊗ₜ z) := by
  simp [sl₁]

variable {ι : Type} [Fintype ι]

theorem recon₃ (β : Module.Basis ι K V₃) (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    u = ∑ c, kappa₃ (sl₃ (β.coord c) u ⊗ₜ β c) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [← ha, ← hb]
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [← ha, ← hb]
    | tmul y z =>
      simp only [sl₃_tmul, kappa₃, LinearEquiv.coe_coe, TensorProduct.smul_tmul,
        TensorProduct.assoc_tmul]
      rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_sum]
      congr 2
      simp only [Module.Basis.coord_apply]
      exact (β.sum_repr z).symm

theorem recon₂ (β : Module.Basis ι K V₂) (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    u = ∑ b, kappa₂ (sl₂ (β.coord b) u ⊗ₜ β b) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [← ha, ← hb]
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [← ha, ← hb]
    | tmul y z =>
      simp only [sl₂_tmul, kappa₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      have := congrArg (fun y' => y' ⊗ₜ[K] z) (β.sum_repr y)
      simp only [TensorProduct.sum_tmul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Module.Basis.coord_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem recon₁ (β : Module.Basis ι K V₁) (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    u = ∑ a, β a ⊗ₜ sl₁ (β.coord a) u := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← ha, ← hb]
  | tmul x yz =>
    have e : ∀ a, β a ⊗ₜ[K] sl₁ (β.coord a) (x ⊗ₜ[K] yz) = (β.repr x a • β a) ⊗ₜ[K] yz := by
      intro a
      simp [sl₁, TensorProduct.smul_tmul]
    simp only [e]
    rw [← TensorProduct.sum_tmul, β.sum_repr x]

end Slices

end GroupIso.W4PrA
