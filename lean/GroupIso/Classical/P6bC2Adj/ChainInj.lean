import GroupIso.Classical.P6bC2Adj.Joint

/-!
# The injective modules of the joint chain algebra

The core of `chainInjectives_of_jointChainAlgebra` (`family:binary-adjoint`,
with the argument of `family:chain-injectives`), for special linear and
special unitary factors whose chains `K_i I < M_{i,0} < M_i` are present (`K_i I < M_{i,0}`) and
whose joint enveloping algebra on `⊕_i M_i` is `F_p I + ⊕_i R_i` (`JointChainAlgebra`).

* `atIdx_injective`: `M_i/K_i I` is injective. The right ideal is `e_i A` for the operator
  `e_i = (X ↦ ν(X_i) y)` (`y ∈ M_{i,0} ∖ K_i I`, `ν` a `K_i`-functional with `ν(I) = 0`,
  `ν(y) = 1`), a rank-one element of the middle matrix algebra, and the pairing is
  `(a, q) ↦ Tr_{K_i/F_p}(ν((a q)_i))` (`family:chain-injectives`).
* `jN_injective`: `(⊕_i M_i)/P_*` is injective. The right ideal is `e_0 A` for the operator
  `e_0 = 1 + ⊕_i (X ↦ β_i(π_i X) I - π_i X)`, the identity on both scalar positions and zero on
  each `H_i` (`π_i` a projection onto `M_{i,0}`, `β_i(I) = 1`), and the pairing is
  `(a, q) ↦ Σ_i Tr_{K_i/F_p}(β_i((a q)_i))`, the sum of the field traces of the first coordinates
  (`family:chain-injectives`).
* the essential socles (`atIdx_socle`, `jN_socle`), from the full row blocks of `R_i`.

Both injectivity proofs go through `isAInjective_of_pairing`; nondegeneracy on the side of the
right ideal uses `envFp_eq_zero_of_adjM`.
-/

namespace GroupIso.Classical.P6bC2Adj

open GroupIso.Classical Matrix

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

omit [Fact p.Prime] in
theorem hn_pos (hF : ClProd.Stable Fs) (i : Fin t) : 0 < (Fs i).n :=
  lt_of_lt_of_le (by norm_num) (hF i).2.1

omit [Fact p.Prime] in
/-- The scalar line is invariant (pointwise fixed). -/
theorem conjRep_mem_scalM {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) (g : F.derived)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ scalM F) : conjRep F g X ∈ scalM F := by
  rw [scalM_le_fixedSub F hX g]
  exact hX

omit [Fact p.Prime] in
theorem conjRep_mem_adjM0 {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) (hV : F.Valid)
    (g : F.derived) {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ adjM0 F) : conjRep F g X ∈ adjM0 F := by
  refine ⟨conjRep_mem_adjM F hV g hX.1, ?_⟩
  change Matrix.trace (_ * X * _) = 0
  have h : Matrix.trace X = 0 := hX.2
  rw [Matrix.trace_mul_cycle]
  simp [h]

omit [Fact p.Prime] in
/-- A `K_i`-functional killing `I` kills the scalar line. -/
theorem functional_scalM {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) (hV : F.Valid)
    (hn : 0 < n) (ν : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F) (hν : ν 1 = 0)
    {Z : Matrix (Fin n) (Fin n) K} (hZ : Z ∈ scalM F) : ν Z = 0 := by
  obtain ⟨c, hc, rfl⟩ := (mem_scalM_iff F hV hn).1 hZ
  have e : c • (1 : Matrix (Fin n) (Fin n) K) = (⟨c, (mem_defSub F c).2 hc⟩ : defSub F) • 1 := rfl
  rw [e, map_smul, hν, smul_zero]

omit [Fact p.Prime] in
theorem functional_smul {K : Type*} [Field K] {n : ℕ} (F : ClForm K n)
    (ν : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F) {c : K} (hc : c ∈ defField F)
    (Z : Matrix (Fin n) (Fin n) K) : ((ν (c • Z) : defSub F) : K) = c * (ν Z : K) := by
  have e : c • Z = (⟨c, (mem_defSub F c).2 hc⟩ : defSub F) • Z := rfl
  rw [e, map_smul]
  rfl

omit [Fact p.Prime] in
theorem mem_defFieldSub {K : Type*} [Field K] {n : ℕ} (F : ClForm K n) (c : K) :
    c ∈ defFieldSub F ↔ c ∈ defField F := by
  cases F <;> simp [defFieldSub, defField, sub_eq_zero]

/-- A tuple of scalars `(c_j I)_j` with `c_j ∈ K_j` and `Σ_j Tr_{K_j/F_p}(c_j) = 0` lies in `P_*`. -/
theorem smul_one_mem_traceDen (c : ∀ j, (Fs j).K) (hc : ∀ j, c j ∈ defField (Fs j).form)
    (hs : ∑ j, trDef (Fs j) (c j) = 0) :
    (fun j => c j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K)) ∈ traceDen Fs := by
  refine AddSubgroup.mem_map.2 ⟨c, ⟨fun j _ => (mem_defFieldSub _ _).2 (hc j), ?_⟩, ?_⟩
  · change (∑ j, (trDef (Fs j)).comp (Pi.evalAddMonoidHom (fun i => (Fs i).K) j)) c = 0
    rw [AddMonoidHom.finsetSum_apply]
    exact hs
  · funext j
    show Matrix.scalar _ (c j) = _
    exact (smul_one_eq_scalar (c j)).symm

/-- The elements of `P_*`. -/
theorem exists_of_mem_traceDen {x : JW Fs} (hx : x ∈ traceDen Fs) :
    ∃ c : ∀ j, (Fs j).K, (∀ j, c j ∈ defField (Fs j).form) ∧ ∑ j, trDef (Fs j) (c j) = 0 ∧
      x = fun j => c j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) := by
  obtain ⟨c, ⟨hc, hs⟩, rfl⟩ := AddSubgroup.mem_map.1 hx
  refine ⟨c, fun j => (mem_defFieldSub _ _).1 (hc j trivial), ?_, ?_⟩
  · have : (∑ j, (trDef (Fs j)).comp (Pi.evalAddMonoidHom (fun i => (Fs i).K) j)) c = 0 := hs
    rwa [AddMonoidHom.finsetSum_apply] at this
  · funext j
    show Matrix.scalar _ (c j) = _
    exact (smul_one_eq_scalar (c j)).symm

omit [Fact p.Prime] in
theorem traceDen_le_jN' (hF : ClProd.Stable Fs) {x : JW Fs}
    (hx : ∀ j, ∃ c ∈ defField (Fs j).form, x j = c • 1) : x ∈ jN Fs := by
  intro j _
  obtain ⟨c, hc, h⟩ := hx j
  rw [h, smul_one_eq_scalar]
  exact scalar_mem_adjM _ (hF j).1 hc

section Index

variable (hF : ClProd.Stable Fs) (hJ : JointChainAlgebra Fs)
include hF hJ

omit [Fact p.Prime] in
/-- **Essential socle of `M_i/K_i I`**: every invariant subgroup strictly between `K_i I` and
`M_i` (in the `i`-th summand) contains `M_{i,0}`; a vector outside `K_i I` is moved onto any
element of `M_{i,0}` by a full row block of `R_i`. -/
theorem atIdx_socle (i : Fin t) (X : AddSubgroup (JW Fs)) (hX : IsInv (jointConjRep Fs) X)
    (hlt : atIdx Fs i (scalM (Fs i).form) < X) (hle : X ≤ atIdx Fs i (adjM (Fs i).form)) :
    atIdx Fs i (adjM0 (Fs i).form) ≤ X := by
  obtain ⟨x, hxX, hxP⟩ := IsConcreteLE.exists_of_lt hlt
  have hxN := hle hxX
  have hxi : x i ∉ scalM (Fs i).form := fun h =>
    hxP ((mem_atIdx Fs).2 ⟨h, ((mem_atIdx Fs).1 hxN).2⟩)
  obtain ⟨φ, hφ1, hφx⟩ := exists_functional_of_notMem _ (hF i).1 hxi
  intro z hz
  have hzi := ((mem_atIdx Fs).1 hz).1
  obtain ⟨A, hA, hAX⟩ := exists_envFp_single Fs hJ i
    (isChainBlock_smulRight _ (hF i).1 (hn_pos Fs hF i) φ hφ1 hzi)
  have h := envFp_mem_of_isInv hX hA hxX
  rw [hAX x (atIdx_le_jN Fs i le_rfl hxN), smulRightBlock_apply, hφx] at h
  rw [eq_single_of_mem_atIdx Fs hz]
  simpa using h

variable (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H)
include hlin

/-- **`M_i/K_i I` is injective** over the joint enveloping algebra (`family:chain-injectives`): the
dual of the right ideal `e_i A`, through the pairing `(a, q) ↦ Tr_{K_i/F_p}(ν((a q)_i))`. -/
theorem atIdx_injective (i : Fin t) (hsc : scalM (Fs i).form < adjM0 (Fs i).form) :
    IsAInjective (jointConjRep Fs) (jointConjRep Fs) (atIdx Fs i (adjM (Fs i).form))
      (atIdx Fs i (scalM (Fs i).form)) := by
  classical
  have hV := (hF i).1
  have hn := hn_pos Fs hF i
  obtain ⟨y, hy0, hys⟩ := IsConcreteLE.exists_of_lt hsc
  obtain ⟨ν, hν1, hνy⟩ := exists_functional_of_notMem _ hV hys
  obtain ⟨e, he, heX⟩ := exists_envFp_single Fs hJ i (isChainBlock_smulRight _ hV hn ν hν1 hy0)
  let E : AddSubgroup (Module.End ℤ (JW Fs)) :=
    (envFp (jointConjRep Fs)).map (AddMonoidHom.mulLeft e)
  let lam : JW Fs →+ ZMod p := (trDef (Fs i)).comp
    ((defSub (Fs i).form).subtype.toAddMonoidHom.comp
      (ν.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)))
  have hlam : ∀ X, lam X = trDef (Fs i) ((ν (X i) : defSub (Fs i).form) : (Fs i).K) :=
    fun _ => rfl
  have hνc : ∀ c ∈ defField (Fs i).form, ((ν (c • y) : defSub (Fs i).form) : (Fs i).K) = c := by
    intro c hc
    rw [functional_smul _ ν hc, hνy]
    simp
  -- the value of the pairing on `e X`
  have hle : ∀ X ∈ jN Fs, lam (e X) = trDef (Fs i) ((ν (X i) : defSub (Fs i).form) : (Fs i).K) := by
    intro X hX
    rw [heX X hX, hlam, Pi.single_eq_same, smulRightBlock_apply,
      hνc _ ((mem_defSub _ _).1 (ν (X i)).2)]
  have hPinv : IsInv (jointConjRep Fs) (atIdx Fs i (scalM (Fs i).form)) :=
    isInv_atIdx Fs i fun g _ hX => conjRep_mem_scalM _ g hX
  have hPN : atIdx Fs i (scalM (Fs i).form) ≤ jN Fs := atIdx_le_jN Fs i inf_le_left
  refine isAInjective_of_pairing (jointConjRep Fs) (jW_p Fs) _ _
    (isInv_atIdx Fs i fun g _ hX => conjRep_mem_adjM _ hV g hX) E ?_ ?_ lam ?_ ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mul_mem_envFp he ha
  · rintro _ ⟨a, ha, rfl⟩ g
    exact ⟨a * jointConjRep Fs g, mul_mem_envFp ha (AddSubgroup.subset_closure ⟨g, rfl⟩),
      by simp [mul_assoc]⟩
  · intro x hx
    rw [hlam, functional_scalM _ hV hn ν hν1 ((mem_atIdx Fs).1 hx).1]
    simp
  · rintro _ ⟨a, ha, rfl⟩ x hx
    have hax := envFp_mem_of_isInv hPinv ha hx
    simp only [AddMonoidHom.coe_mulLeft, mul_apply_eq_comp]
    rw [hle _ (hPN hax), functional_scalM _ hV hn ν hν1 ((mem_atIdx Fs).1 hax).1]
    simp
  · intro q hq h0
    refine (mem_atIdx Fs).2 ⟨?_, ((mem_atIdx Fs).1 hq).2⟩
    by_contra hqs
    obtain ⟨φ, hφ1, hφq⟩ := exists_functional_of_notMem _ hV hqs
    obtain ⟨c, hc, hc0⟩ := exists_trDef_ne_zero (Fs i) hV (hlin i)
    have hm : c • y ∈ adjM0 (Fs i).form := smul_mem_adjM0 _ hc hy0
    obtain ⟨A, hA, hAX⟩ := exists_envFp_single Fs hJ i (isChainBlock_smulRight _ hV hn φ hφ1 hm)
    have h := h0 (e * A) ⟨A, hA, rfl⟩
    rw [mul_apply_eq_comp, hAX q (atIdx_le_jN Fs i le_rfl hq), smulRightBlock_apply, hφq,
      OneMemClass.coe_one, one_smul, hle _ (single_mem_jN Fs i hm.1), Pi.single_eq_same,
      hνc c hc] at h
    exact hc0 h
  · rintro _ ⟨A, hA, rfl⟩ h0
    simp only [AddMonoidHom.coe_mulLeft] at h0 ⊢
    refine envFp_eq_zero_of_adjM Fs hF hlin (mul_mem_envFp he hA) fun X hX => ?_
    obtain ⟨c', a', ha', hA'⟩ := envFp_decomp Fs hJ hA
    -- `γ(Y) = ν(c' Y + a'_i Y)` vanishes on `M_i`
    have hγ : ∀ Y ∈ adjM (Fs i).form, ν (c' • Y + a' i Y) = 0 := by
      intro Y hY
      have hγk : ∀ d ∈ defField (Fs i).form,
          trDef (Fs i) (d * (ν (c' • Y + a' i Y) : (Fs i).K)) = 0 := by
        intro d hd
        have hdY : d • Y ∈ adjM (Fs i).form := smul_mem_adjM _ hd hY
        have hq : (Pi.single i (d • Y) : JW Fs) ∈ atIdx Fs i (adjM (Fs i).form) :=
          single_mem_atIdx Fs hdY
        have h := h0 _ hq
        have hAq := envFp_mem_of_isInv (isInv_jN Fs hF) hA (single_mem_jN Fs i hdY)
        rw [mul_apply_eq_comp, hle _ hAq, hA' _ (single_mem_jN Fs i hdY)] at h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same] at h
        rwa [(ha' i).1 d hd Y hY, smul_comm, ← smul_add, functional_smul _ ν hd] at h
      have := trDef_nondeg (Fs i) hV (hlin i) ((mem_defSub _ _).1 (ν (c' • Y + a' i Y)).2) hγk
      exact Subtype.ext this
    have hAX := envFp_mem_of_isInv (isInv_jN Fs hF) hA hX
    rw [mul_apply_eq_comp, heX _ hAX, hA' X hX]
    simp only [Pi.add_apply, Pi.smul_apply, smulRightBlock_apply]
    rw [hγ _ (hX i trivial)]
    simp

/-- **Essential socle of `(⊕_i M_i)/P_*`**: every invariant subgroup strictly between `P_*` and
`⊕_i M_i` contains `⊕_i K_i I`: either it contains a vector with a coordinate outside `K_i I`,
which a full row block of `R_i` moves onto `K_i I`, or a scalar tuple outside `P_*`, whose
multiples cover `(⊕_i K_i I)/P_* ≅ F_p`. -/
theorem jN_socle (X : AddSubgroup (JW Fs)) (hX : IsInv (jointConjRep Fs) X)
    (hsc : ∀ i, scalM (Fs i).form < adjM0 (Fs i).form)
    (hlt : traceDen Fs < X) (hle : X ≤ jN Fs) :
    AddSubgroup.pi Set.univ (fun i => scalM (Fs i).form) ≤ X := by
  classical
  obtain ⟨x, hxX, hxP⟩ := IsConcreteLE.exists_of_lt hlt
  have hxN := hle hxX
  intro y hy
  have hyc : ∀ j, ∃ c ∈ defField (Fs j).form, y j = c • 1 := fun j =>
    (mem_scalM_iff _ (hF j).1 (hn_pos Fs hF j)).1 (hy j trivial)
  choose cy hcy hy' using hyc
  by_cases hA : ∃ i, x i ∉ scalM (Fs i).form
  · obtain ⟨i, hi⟩ := hA
    obtain ⟨φ, hφ1, hφx⟩ := exists_functional_of_notMem _ (hF i).1 hi
    -- every `Pi.single i (d I)` lies in `X`
    have hsing : ∀ d ∈ defField (Fs i).form, (Pi.single i (d • 1) : JW Fs) ∈ X := by
      intro d hd
      have hm : d • (1 : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) ∈ adjM0 (Fs i).form :=
        (hsc i).le ((mem_scalM_iff _ (hF i).1 (hn_pos Fs hF i)).2 ⟨d, hd, rfl⟩)
      obtain ⟨A, hA, hAX⟩ := exists_envFp_single Fs hJ i
        (isChainBlock_smulRight _ (hF i).1 (hn_pos Fs hF i) φ hφ1 hm)
      have h := envFp_mem_of_isInv hX hA hxX
      rwa [hAX x hxN, smulRightBlock_apply, hφx, OneMemClass.coe_one, one_smul] at h
    obtain ⟨d, hd, hds⟩ := trDef_surj (Fs i) (hF i).1 (hlin i) (∑ j, trDef (Fs j) (cy j))
    have hmem : y - Pi.single i (d • 1) ∈ X := by
      refine hlt.le ?_
      have e : y - Pi.single i (d • 1) = fun j => (cy j - Pi.single (M := fun j => (Fs j).K) i d j) •
          (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hy', sub_smul]
        · simp [hy', hj]
      rw [e]
      refine smul_one_mem_traceDen Fs _ (fun j => ?_) ?_
      · by_cases hj : j = i
        · rw [hj, Pi.single_eq_same]
          have h1 := hcy i
          rw [← mem_defSub] at h1 hd ⊢
          exact sub_mem h1 hd
        · rw [Pi.single_eq_of_ne hj, sub_zero]; exact hcy j
      · have hsum : ∑ j, trDef (Fs j) (Pi.single (M := fun j => (Fs j).K) i d j) =
            trDef (Fs i) d := by
          rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
            (by simp), Pi.single_eq_same]
        simp only [map_sub, Finset.sum_sub_distrib]
        rw [hsum, hds, sub_self]
    have := add_mem hmem (hsing d hd)
    rwa [sub_add_cancel] at this
  · push Not at hA
    have hxc : ∀ j, ∃ c ∈ defField (Fs j).form, x j = c • 1 := fun j =>
      (mem_scalM_iff _ (hF j).1 (hn_pos Fs hF j)).1 (hA j)
    choose cx hcx hx' using hxc
    have hs : ∑ j, trDef (Fs j) (cx j) ≠ 0 := by
      intro h0
      apply hxP
      have : x = fun j => cx j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) := funext hx'
      rw [this]
      exact smul_one_mem_traceDen Fs cx hcx h0
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ZMod p) = (∑ j, trDef (Fs j) (cy j)) *
        (∑ j, trDef (Fs j) (cx j))⁻¹ := ⟨_, ZMod.natCast_zmod_val _⟩
    have hmem : y - k • x ∈ X := by
      refine hlt.le ?_
      have e : y - k • x = fun j => (cy j - k • cx j) •
          (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) := by
        funext j
        simp only [Pi.sub_apply, Pi.smul_apply, hy', hx', sub_smul, smul_assoc]
      rw [e]
      refine smul_one_mem_traceDen Fs _ (fun j => ?_) ?_
      · have h1 := hcy j
        have h2 := hcx j
        rw [← mem_defSub] at h1 h2 ⊢
        exact sub_mem h1 (nsmul_mem h2 k)
      · simp only [map_sub, map_nsmul, Finset.sum_sub_distrib]
        rw [← Finset.smul_sum, nsmul_eq_mul, hk, mul_assoc, inv_mul_cancel₀ hs, mul_one, sub_self]
    have := add_mem hmem (nsmul_mem hxX k)
    rwa [sub_add_cancel] at this

/-- **`(⊕_i M_i)/P_*` is injective** over the joint enveloping algebra (`family:chain-injectives`): the
dual of the right ideal `e_0 A`, through the pairing `(a, q) ↦ Σ_i Tr_{K_i/F_p}(β_i((a q)_i))`.
Its annihilator in `⊕_i M_i` is `P_*`. -/
theorem jN_injective (hsc : ∀ i, scalM (Fs i).form < adjM0 (Fs i).form) :
    IsAInjective (jointConjRep Fs) (jointConjRep Fs) (jN Fs) (traceDen Fs) := by
  classical
  have hV : ∀ i, (Fs i).form.Valid := fun i => (hF i).1
  have hn : ∀ i, 0 < (Fs i).n := hn_pos Fs hF
  choose β hβ using fun i => exists_functional_one (Fs i).form (hn i)
  choose π hπ hπ' using fun i => exists_proj_adjM0 (Fs i).form
  let cb : ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
      Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K := fun i => cornerBlock _ (β i) (π i)
  have hcb : ∀ i, IsChainBlock (Fs i).form (cb i) := fun i =>
    isChainBlock_corner _ (hV i) (hn i) (hsc i).le (β i) (hβ i) (π i) (hπ i) (hπ' i)
  obtain ⟨e, he, heX⟩ := exists_envFp_of_blocks Fs hJ 1 cb hcb
  -- `β_i(c I) = c`
  have hβc : ∀ i, ∀ c ∈ defField (Fs i).form,
      ((β i (c • 1) : defSub (Fs i).form) : (Fs i).K) = c := by
    intro i c hc
    rw [functional_smul _ (β i) hc, hβ i]
    simp
  -- `β_i ∘ (1 + cb_i) = β_i`
  have hβe : ∀ i (Z : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
      β i (Z + cb i Z) = β i Z := by
    intro i Z
    have h := hβc i _ ((mem_defSub _ _).1 (β i (π i Z)).2)
    simp only [cb, cornerBlock_apply, map_add, map_sub]
    rw [Subtype.ext h]
    abel
  -- `(1 + cb_i) Z = β_i(Z) I` on `M_{i,0}`
  have hM0 : ∀ i, ∀ Z ∈ adjM0 (Fs i).form, Z + cb i Z = ((β i Z : defSub (Fs i).form) :
      (Fs i).K) • 1 := by
    intro i Z hZ
    simp only [cb, cornerBlock_apply, hπ' i Z hZ]
    abel
  let lam : JW Fs →+ ZMod p := ∑ i, (trDef (Fs i)).comp
    ((defSub (Fs i).form).subtype.toAddMonoidHom.comp
      ((β i).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)))
  have hlam : ∀ X, lam X = ∑ i, trDef (Fs i) ((β i (X i) : defSub (Fs i).form) : (Fs i).K) := by
    intro X
    simp only [lam, AddMonoidHom.finsetSum_apply]
    rfl
  have heZ : ∀ Z ∈ jN Fs, ∀ i, e Z i = Z i + cb i (Z i) := by
    intro Z hZ i
    rw [heX Z hZ]
    simp
  have hle : ∀ Z ∈ jN Fs, lam (e Z) = lam Z := by
    intro Z hZ
    rw [hlam, hlam]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heZ Z hZ i, hβe]
  -- `lam` of a single scalar
  have hlam_single : ∀ i, ∀ c ∈ defField (Fs i).form,
      lam (Pi.single i (c • 1)) = trDef (Fs i) c := by
    intro i c hc
    rw [hlam, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]; simp)
      (by simp), Pi.single_eq_same, hβc i c hc]
  have hlam_single' : ∀ i (Y : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K),
      lam (Pi.single i Y) = trDef (Fs i) ((β i Y : defSub (Fs i).form) : (Fs i).K) := by
    intro i Y
    rw [hlam, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]; simp)
      (by simp), Pi.single_eq_same]
  have hlamP : ∀ x ∈ traceDen Fs, lam x = 0 := by
    intro x hx
    obtain ⟨c, hc, hs, rfl⟩ := exists_of_mem_traceDen Fs hx
    rw [hlam, ← hs]
    exact Finset.sum_congr rfl fun i _ => by rw [hβc i (c i) (hc i)]
  have hPN : ∀ x ∈ traceDen Fs, x ∈ jN Fs := by
    intro x hx
    obtain ⟨c, hc, -, rfl⟩ := exists_of_mem_traceDen Fs hx
    exact traceDen_le_jN' Fs hF fun j => ⟨c j, hc j, rfl⟩
  have hPinv : IsInv (jointConjRep Fs) (traceDen Fs) := fun g x hx => by
    rw [traceDen_le_fixedSub Fs hx g]; exact hx
  let E : AddSubgroup (Module.End ℤ (JW Fs)) :=
    (envFp (jointConjRep Fs)).map (AddMonoidHom.mulLeft e)
  refine isAInjective_of_pairing (jointConjRep Fs) (jW_p Fs) _ _ (isInv_jN Fs hF) E ?_ ?_ lam
    hlamP ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mul_mem_envFp he ha
  · rintro _ ⟨a, ha, rfl⟩ g
    exact ⟨a * jointConjRep Fs g, mul_mem_envFp ha (AddSubgroup.subset_closure ⟨g, rfl⟩),
      by simp [mul_assoc]⟩
  · rintro _ ⟨a, ha, rfl⟩ x hx
    have hax := envFp_mem_of_isInv hPinv ha hx
    simp only [AddMonoidHom.coe_mulLeft, mul_apply_eq_comp]
    rw [hle _ (hPN _ hax)]
    exact hlamP _ hax
  · intro q hq h0
    -- every coordinate of `q` is a scalar
    have hqs : ∀ i, q i ∈ scalM (Fs i).form := by
      intro i
      by_contra hqs
      obtain ⟨φ, hφ1, hφq⟩ := exists_functional_of_notMem _ (hV i) hqs
      obtain ⟨c, hc, hc0⟩ := exists_trDef_ne_zero (Fs i) (hV i) (hlin i)
      have hm : c • (1 : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) ∈ adjM0 (Fs i).form :=
        (hsc i).le ((mem_scalM_iff _ (hV i) (hn i)).2 ⟨c, hc, rfl⟩)
      obtain ⟨A, hA, hAX⟩ := exists_envFp_single Fs hJ i
        (isChainBlock_smulRight _ (hV i) (hn i) φ hφ1 hm)
      have h := h0 (e * A) ⟨A, hA, rfl⟩
      rw [mul_apply_eq_comp, hAX q hq, smulRightBlock_apply, hφq, OneMemClass.coe_one, one_smul,
        hle _ (single_mem_jN Fs i hm.1), hlam_single i c hc] at h
      exact hc0 h
    choose c hc hqc using fun i => (mem_scalM_iff _ (hV i) (hn i)).1 (hqs i)
    have hq' : q = fun j => c j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) :=
      funext hqc
    have h := h0 (e * 1) ⟨1, one_mem_envFp _, rfl⟩
    rw [mul_one, hle q hq, hlam] at h
    rw [hq']
    refine smul_one_mem_traceDen Fs c hc ?_
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq']
    simp only
    rw [hβc i (c i) (hc i)]
  · rintro _ ⟨A, hA, rfl⟩ h0
    simp only [AddMonoidHom.coe_mulLeft] at h0 ⊢
    refine envFp_eq_zero_of_adjM Fs hF hlin (mul_mem_envFp he hA) fun X hX => ?_
    obtain ⟨c', a', ha', hA'⟩ := envFp_decomp Fs hJ hA
    -- `γ_j(Y) = β_j(c' Y + a'_j Y)` vanishes on `M_j`
    have hγ : ∀ j, ∀ Y ∈ adjM (Fs j).form, β j (c' • Y + a' j Y) = 0 := by
      intro j Y hY
      have hγk : ∀ d ∈ defField (Fs j).form,
          trDef (Fs j) (d * (β j (c' • Y + a' j Y) : (Fs j).K)) = 0 := by
        intro d hd
        have hdY : d • Y ∈ adjM (Fs j).form := smul_mem_adjM _ hd hY
        have h := h0 _ (single_mem_jN Fs j hdY)
        have hAq := envFp_mem_of_isInv (isInv_jN Fs hF) hA (single_mem_jN Fs j hdY)
        rw [mul_apply_eq_comp, hle _ hAq, hA' _ (single_mem_jN Fs j hdY)] at h
        have e2 : (c' • (Pi.single j (d • Y) : JW Fs) + fun i => a' i ((Pi.single j (d • Y) :
            JW Fs) i)) = Pi.single j (d • (c' • Y + a' j Y)) := by
          funext i
          by_cases hi : i = j
          · subst hi
            simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
            rw [(ha' i).1 d hd Y hY, smul_comm, ← smul_add]
          · simp [Pi.single_eq_of_ne hi]
        rwa [e2, hlam_single', functional_smul _ (β j) hd] at h
      exact Subtype.ext (trDef_nondeg (Fs j) (hV j) (hlin j)
        ((mem_defSub _ _).1 (β j (c' • Y + a' j Y)).2) hγk)
    -- the common scalar `c'` vanishes
    have hc' : ∀ j, ∀ Y : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K, c' • Y = 0 := by
      intro j Y
      have h1 := hγ j 1 (one_mem_adjM _ (hV j))
      rw [(ha' j).2.1 1 ((mem_scalM_iff _ (hV j) (hn j)).2 ⟨1, by
        rw [← mem_defSub]; exact one_mem _, (one_smul _ _).symm⟩), add_zero, map_zsmul,
        hβ j] at h1
      have h2 : (c' : (Fs j).K) = 0 := by
        have := congrArg (fun z : defSub (Fs j).form => (z : (Fs j).K)) h1
        simpa using this
      rw [← Int.cast_smul_eq_zsmul (Fs j).K, h2, zero_smul]
    have hAX := envFp_mem_of_isInv (isInv_jN Fs hF) hA hX
    rw [mul_apply_eq_comp]
    funext j
    rw [heZ _ hAX j, hA' X hX]
    simp only [Pi.add_apply, Pi.smul_apply, hc' j, zero_add, Pi.zero_apply]
    have hγ' := hγ j (X j) (hX j trivial)
    rw [hc' j, zero_add] at hγ'
    rw [hM0 j _ ((ha' j).2.2 _ (hX j trivial)), hγ']
    simp

end Index

end GroupIso.Classical.P6bC2Adj
