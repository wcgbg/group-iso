import GroupIso.Classical.P6bC2Adj.Inj
import GroupIso.Classical.P6bC2Adj.Factor

/-!
# The joint conjugation module of a product of special linear and unitary factors

Helpers for `chainInjectives_of_jointChainAlgebra` (`family:binary-adjoint`):
the summands `atIdx`, the realization of block operators by the joint enveloping algebra
(`JointChainAlgebra`), and the fact that an element of `Span_{F_p} ρ(D)` vanishing on `⊕_i M_i`
vanishes on `⊕_i Mat(n_i, K_i)` (`envFp_eq_zero_of_adjM`): `ρ(D)` is `K_i`-linear on each summand
and `Mat(n_i, K_i)` is the `K_i`-span of `M_i` (for unitary factors, of the Hermitian matrices).
-/

namespace GroupIso.Classical.P6bC2Adj

open GroupIso.Classical Matrix

variable {p t : ℕ} (Fs : Fin t → ClFactor p)

/-- The joint module `⊕_i Mat(n_i, K_i)`. -/
abbrev JW : Type := ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K

instance (i : Fin t) : Finite (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) :=
  inferInstanceAs (Finite (Fin (Fs i).n → Fin (Fs i).n → (Fs i).K))

instance : Finite (JW Fs) := Pi.finite

theorem jW_p (w : JW Fs) : p • w = 0 := by
  funext i
  ext a b
  simp

/-- `⊕_i M_i`. -/
noncomputable abbrev jN : AddSubgroup (JW Fs) := AddSubgroup.pi Set.univ fun i => adjM (Fs i).form

theorem jointConjRep_apply (g : ClProd Fs) (X : JW Fs) (i : Fin t) :
    jointConjRep Fs g X i = conjRep (Fs i).form (g i) (X i) := rfl

theorem isInv_jN (hF : ClProd.Stable Fs) : IsInv (jointConjRep Fs) (jN Fs) := fun g _ hX i _ =>
  conjRep_mem_adjM _ (hF i).1 (g i) (hX i trivial)

theorem mem_atIdx {i : Fin t} {S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}
    {x : JW Fs} : x ∈ atIdx Fs i S ↔ x i ∈ S ∧ ∀ j, j ≠ i → x j = 0 := by
  simp only [atIdx, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨by simpa using h i, fun j hj => ?_⟩
    have := h j
    simp only [hj, ↓reduceDIte] at this
    exact (AddSubgroup.mem_bot).1 this
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; simpa using h1
    · simp only [hj, ↓reduceDIte, h2 j hj]; exact (⊥ : AddSubgroup _).zero_mem

theorem single_mem_atIdx {i : Fin t} {S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}
    {Y : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K} (hY : Y ∈ S) :
    (Pi.single i Y : JW Fs) ∈ atIdx Fs i S :=
  (mem_atIdx Fs).2 ⟨by simpa using hY, fun j hj => by simp [hj]⟩

theorem eq_single_of_mem_atIdx {i : Fin t}
    {S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)} {x : JW Fs}
    (hx : x ∈ atIdx Fs i S) : x = Pi.single i (x i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [((mem_atIdx Fs).1 hx).2 j hj, Pi.single_eq_of_ne hj]

theorem atIdx_le_jN (i : Fin t)
    {S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)} (hS : S ≤ adjM (Fs i).form) :
    atIdx Fs i S ≤ jN Fs := by
  intro x hx j _
  by_cases hj : j = i
  · subst hj; exact hS ((mem_atIdx Fs).1 hx).1
  · rw [((mem_atIdx Fs).1 hx).2 j hj]; exact (adjM _).zero_mem

theorem single_mem_jN (i : Fin t) {Y : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K}
    (hY : Y ∈ adjM (Fs i).form) : (Pi.single i Y : JW Fs) ∈ jN Fs := by
  intro j _
  by_cases hj : j = i
  · subst hj; simpa using hY
  · rw [Pi.single_eq_of_ne hj]; exact (adjM _).zero_mem

theorem isInv_atIdx (i : Fin t) {S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}
    (hS : ∀ g, ∀ X ∈ S, conjRep (Fs i).form g X ∈ S) : IsInv (jointConjRep Fs) (atIdx Fs i S) := by
  intro g x hx
  refine (mem_atIdx Fs).2 ⟨hS _ _ ((mem_atIdx Fs).1 hx).1, fun j hj => ?_⟩
  rw [jointConjRep_apply, ((mem_atIdx Fs).1 hx).2 j hj, map_zero]

/-! ## Block operators -/

/-- The additive operator `X ↦ c X + (a_i(X_i))_i`. -/
def blockOp (c : ℤ) (a : ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
    Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) : JW Fs →+ JW Fs where
  toFun X := c • X + fun i => a i (X i)
  map_zero' := by funext i; simp
  map_add' X Y := by funext i; simp [smul_add]; abel

/-- `JointChainAlgebra` realizes every operator `c + ⊕_i a_i` with chain blocks `a_i`. -/
theorem exists_envFp_of_blocks (hJ : JointChainAlgebra Fs) (c : ℤ)
    (a : ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
      Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) (ha : ∀ i, IsChainBlock (Fs i).form (a i)) :
    ∃ A ∈ envFp (jointConjRep Fs), ∀ X ∈ jN Fs, A X = c • X + fun i => a i (X i) := by
  obtain ⟨A, hA, hAT⟩ := (hJ (blockOp Fs c a)).2 ⟨c, a, ha, fun X _ => rfl⟩
  exact ⟨A, hA, fun X hX => hAT X fun i => hX i trivial⟩

/-- `JointChainAlgebra` decomposes every element of the enveloping algebra. -/
theorem envFp_decomp (hJ : JointChainAlgebra Fs) {A : Module.End ℤ (JW Fs)}
    (hA : A ∈ envFp (jointConjRep Fs)) :
    ∃ (c : ℤ) (a : ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
      (∀ i, IsChainBlock (Fs i).form (a i)) ∧ ∀ X ∈ jN Fs, A X = c • X + fun i => a i (X i) := by
  obtain ⟨c, a, ha, hT⟩ := (hJ A.toAddMonoidHom).1 ⟨A, hA, fun _ _ => rfl⟩
  exact ⟨c, a, ha, fun X hX => hT X fun i => hX i trivial⟩

theorem isChainBlock_zero {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) :
    IsChainBlock F (0 : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K) :=
  ⟨fun c _ X _ => by simp, fun X _ => rfl, fun X _ => zero_mem _⟩

theorem isChainBlock_single (i : Fin t) {b : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
    Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K} (hb : IsChainBlock (Fs i).form b) (j : Fin t) :
    IsChainBlock (Fs j).form
      ((Pi.single (M := fun j => Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K →+
        Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) i b) j) := by
  by_cases hj : j = i
  · subst hj; simpa using hb
  · rw [Pi.single_eq_of_ne hj]; exact isChainBlock_zero _

theorem single_blocks_apply (i : Fin t) (b : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
    Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) (X : JW Fs) :
    (fun j => (Pi.single (M := fun j => Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K →+
        Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) i b) j (X j)) =
      (Pi.single i (b (X i)) : JW Fs) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, AddMonoidHom.zero_apply]

/-- The operator `X ↦ Pi.single i (b (X i))` for a chain block `b` at `i`, realized in the
enveloping algebra. -/
theorem exists_envFp_single (hJ : JointChainAlgebra Fs) (i : Fin t)
    {b : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
      Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K} (hb : IsChainBlock (Fs i).form b) :
    ∃ A ∈ envFp (jointConjRep Fs), ∀ X ∈ jN Fs, A X = Pi.single i (b (X i)) := by
  obtain ⟨A, hA, hAX⟩ := exists_envFp_of_blocks Fs hJ 0 _ (isChainBlock_single Fs i hb)
  refine ⟨A, hA, fun X hX => ?_⟩
  rw [hAX X hX, zero_smul, zero_add, single_blocks_apply]

/-! ## The annihilator of `⊕_i M_i` -/

/-- An element of the joint prime-field enveloping algebra commutes with scaling one summand. -/
theorem envFp_update_smul {A : Module.End ℤ (JW Fs)} (hA : A ∈ envFp (jointConjRep Fs))
    (i : Fin t) (c : (Fs i).K) (X : JW Fs) :
    A (Function.update X i (c • X i)) = Function.update (A X) i (c • A X i) := by
  classical
  induction hA using AddSubgroup.closure_induction generalizing X with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [jointConjRep_apply, Function.update_self]
      change _ * (c • X j) * _ = c • (_ * X j * _)
      rw [Matrix.mul_smul, Matrix.smul_mul]
    · simp only [jointConjRep_apply, Function.update_of_ne hj]
  | zero => funext j; by_cases hj : j = i <;> simp [hj]
  | add x y _ _ hx hy =>
    rw [LinearMap.add_apply, hx, hy, LinearMap.add_apply]
    funext j
    by_cases hj : j = i
    · subst hj; simp [smul_add]
    · simp [Function.update_of_ne hj]
  | neg x _ hx =>
    rw [LinearMap.neg_apply, hx, LinearMap.neg_apply]
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- An element of `Span_{F_p} ρ(D)` vanishing on `⊕_i M_i` vanishes: for linear factors
`M_i = Mat(n_i, K)`; for unitary factors every matrix is a `K`-combination of Hermitian matrices
(`exists_adjM_decomp`), and `ρ(D)` is `K`-linear on each summand. -/
theorem envFp_eq_zero_of_adjM (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H)
    {A : Module.End ℤ (JW Fs)} (hA : A ∈ envFp (jointConjRep Fs))
    (h0 : ∀ X ∈ jN Fs, A X = 0) : A = 0 := by
  classical
  have hsc : ∀ (i : Fin t) (c : (Fs i).K) (S : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
      S ∈ adjM (Fs i).form → A (Pi.single i (c • S)) = 0 := by
    intro i c S hS
    have e : (Pi.single i (c • S) : JW Fs) =
        Function.update (Pi.single i S) i (c • (Pi.single i S : JW Fs) i) := by
      rw [Pi.single_eq_same]
      exact (Function.update_idem _ _ _).symm
    rw [e, envFp_update_smul Fs hA, h0 _ (single_mem_jN Fs i hS)]
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hdec : ∀ (i : Fin t) (Y : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
      ∃ (α β : (Fs i).K) (S T : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
        S ∈ adjM (Fs i).form ∧ T ∈ adjM (Fs i).form ∧ Y = α • S + β • T := by
    intro i Y
    rcases hlin i with h | ⟨σ, H, h⟩
    · refine ⟨1, 0, Y, 0, ?_, zero_mem _, by simp⟩
      rw [h]; exact AddSubgroup.mem_top _
    · have hV := (hF i).1
      rw [h] at hV ⊢
      exact exists_adjM_decomp σ H hV Y
  refine LinearMap.ext fun X => ?_
  rw [← Finset.univ_sum_single X, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨α, β, S, T, hS, hT, hY⟩ := hdec i (X i)
  rw [hY, Pi.single_add, map_add, hsc i α S hS, hsc i β T hT, add_zero]

end GroupIso.Classical.P6bC2Adj
