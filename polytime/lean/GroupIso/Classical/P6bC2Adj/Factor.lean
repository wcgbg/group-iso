import GroupIso.Classical.OddCharBase
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Linear algebra over the defining field of one adjoint chain

Helpers for `chainInjectives_of_jointChainAlgebra` (`family:binary-adjoint`;
`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`), for a special linear or special unitary factor:

* the defining field `K_i` (`K`, or `K₀ = K^σ`) as a subfield `defSub`, so that `M_i` and
  `M_{i,0}` are `K_i`-subspaces of `Mat(n, K)`;
* the scalar line is `K_i I` (`mem_scalM_iff`);
* `Tr_{K_i/F_p}` (`trDef`) is not identically zero on `K_i`, hence nondegenerate
  (`trDef_nondeg`); for unitary factors this uses `θ + σ θ = 1` and the `σ`-invariance of the
  trace;
* `Mat(n, K)` is the `K`-span of the Hermitian matrices (`exists_adjM_decomp`);
* the chain blocks `X ↦ φ(X) m` and `X ↦ β(π X) I - π X` of `R_i` (`isChainBlock_smulRight`,
  `isChainBlock_corner`).
-/

namespace GroupIso.Classical.P6bC2Adj

open GroupIso.Classical Matrix

section DefSub

variable {K : Type*} [Field K] {n : ℕ}

/-- The defining field `K_i` of the matrix module `M` (`defField`) as a subfield. -/
def defSub : ClForm K n → Subfield K
  | .unitary σ _ =>
    { carrier := {c | σ c = c}
      mul_mem' := fun {a b} (ha : σ a = a) (hb : σ b = b) => by
        show σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := fun {a b} (ha : σ a = a) (hb : σ b = b) => by
        show σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      neg_mem' := fun {a} (ha : σ a = a) => by show σ (-a) = -a; rw [map_neg, ha]
      inv_mem' := fun a (ha : σ a = a) => by show σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  | _ => ⊤

theorem mem_defSub (F : ClForm K n) (c : K) : c ∈ defSub F ↔ c ∈ defField F := by
  cases F <;> simp [defSub, defField]

/-- `M₀` is a `K_i`-subspace. -/
theorem smul_mem_adjM0 (F : ClForm K n) {c : K} (hc : c ∈ defField F)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ adjM0 F) : c • X ∈ adjM0 F := by
  refine ⟨smul_mem_adjM F hc hX.1, ?_⟩
  change Matrix.trace (c • X) = 0
  have h : Matrix.trace X = 0 := hX.2
  rw [Matrix.trace_smul, h, smul_zero]

/-- `M` as a `K_i`-subspace. -/
noncomputable def adjMk (F : ClForm K n) : Submodule (defSub F) (Matrix (Fin n) (Fin n) K) where
  carrier := adjM F
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' c _ hX := smul_mem_adjM F ((mem_defSub F c).1 c.2) hX

/-- `M₀` as a `K_i`-subspace. -/
noncomputable def adjM0k (F : ClForm K n) : Submodule (defSub F) (Matrix (Fin n) (Fin n) K) where
  carrier := adjM0 F
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' c _ hX := smul_mem_adjM0 F ((mem_defSub F c).1 c.2) hX

theorem smul_one_eq_scalar (c : K) : c • (1 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) c := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

/-- The scalar line of `M` is `K_i I`. -/
theorem mem_scalM_iff (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    {X : Matrix (Fin n) (Fin n) K} : X ∈ scalM F ↔ ∃ c ∈ defField F, X = c • 1 := by
  constructor
  · rintro ⟨hX, c, rfl⟩
    refine ⟨c, ?_, (smul_one_eq_scalar c).symm⟩
    cases F with
    | unitary σ H =>
      have hX' := (mem_fixedOf _ _).1 hX
      change H⁻¹ * ((Matrix.scalar (Fin n) c).map σ)ᵀ * H = Matrix.scalar (Fin n) c at hX'
      clear hX
      rename_i hX
      have hX := hX'
      have e : (Matrix.scalar (Fin n) c).map σ = Matrix.scalar (Fin n) (σ c) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
      rw [e, scalar_transpose', Matrix.mul_assoc,
        (Matrix.scalar_commute (σ c) (fun r => Commute.all (σ c) r) H).eq, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hV.2.2.2, Matrix.one_mul] at hX
      have := congrFun (congrFun hX ⟨0, hn⟩) ⟨0, hn⟩
      exact (by simpa [Matrix.scalar_apply] using this : σ c = c)
    | linear => trivial
    | symplectic J => trivial
    | orthogonal Q => trivial
  · rintro ⟨c, hc, rfl⟩
    rw [smul_one_eq_scalar]
    exact ⟨scalar_mem_adjM F hV hc, c, rfl⟩

theorem one_mem_adjM (F : ClForm K n) (hV : F.Valid) : (1 : Matrix (Fin n) (Fin n) K) ∈ adjM F := by
  have := scalar_mem_adjM F hV (c := 1) (by cases F <;> simp [defField])
  simpa using this

end DefSub

/-! ## The field trace on the defining field -/

section Trace

variable {p : ℕ} [Fact p.Prime]

theorem exists_trZ_ne_zero (L : Type) [Field L] [Fintype L] [CharP L p] :
    ∃ x : L, trZ p L x ≠ 0 := by
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  by_contra h
  push Not at h
  apply Algebra.trace_ne_zero (ZMod p) L
  ext x
  simpa [trZ] using h x

theorem trZ_map (L : Type) [Field L] [Fintype L] [CharP L p] (σ : L ≃+* L) (x : L) :
    trZ p L (σ x) = trZ p L x := by
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  let e : L ≃ₐ[ZMod p] L := AlgEquiv.ofRingEquiv (f := σ) fun c => by
    have := RingHom.ext_zmod ((σ : L →+* L).comp (algebraMap (ZMod p) L)) (algebraMap (ZMod p) L)
    exact congrArg (fun f : ZMod p →+* L => f c) this
  exact Algebra.trace_eq_of_algEquiv e x

/-- For a nontrivial involution `σ`, the chosen `θ = halfElt σ` satisfies `θ + σ θ = 1`. -/
theorem halfElt_spec {L : Type*} [Field L] (σ : L ≃+* L) (hσ : σ ≠ RingEquiv.refl L)
    (hinv : ∀ x, σ (σ x) = x) : halfElt σ + σ (halfElt σ) = 1 := by
  have hex : ∃ θ : L, θ + σ θ = 1 := by
    obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
      by_contra h
      push Not at h
      exact hσ (RingEquiv.ext h)
    by_cases h2 : (2 : L) = 0
    · have hs : y + σ y ≠ 0 := by
        intro h0
        apply hy
        have : σ y = -y := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, h0]
        rw [this, neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
      refine ⟨y / (y + σ y), ?_⟩
      have hfix : σ (y + σ y) = y + σ y := by rw [map_add, hinv, add_comm]
      rw [map_div₀, hfix, ← add_div, div_self hs]
    · refine ⟨2⁻¹, ?_⟩
      rw [map_inv₀, map_ofNat, ← two_mul, mul_inv_cancel₀ h2]
  unfold halfElt
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- `Tr_{K_i/F_p}` is not identically zero on the defining field (linear and unitary factors). -/
theorem exists_trDef_ne_zero (F : ClFactor p) (hV : F.form.Valid)
    (hlin : F.form = .linear ∨ ∃ σ H, F.form = .unitary σ H) :
    ∃ c ∈ defField F.form, trDef F c ≠ 0 := by
  rcases hlin with h | ⟨σ, H, h⟩
  · obtain ⟨x, hx⟩ := exists_trZ_ne_zero (p := p) F.K
    refine ⟨x, by rw [h]; trivial, ?_⟩
    have e : trDef F = trZ p F.K := by unfold trDef; rw [h]
    rwa [e]
  · rw [h] at hV
    have e : trDef F = (trZ p F.K).comp (AddMonoidHom.mulLeft (halfElt σ)) := by
      unfold trDef; rw [h]
    have hθ := halfElt_spec σ hV.1 hV.2.1
    set θ := halfElt σ
    by_contra hc
    push Not at hc
    obtain ⟨x, hx⟩ := exists_trZ_ne_zero (p := p) F.K
    apply hx
    have hfix : σ (x + σ x) = x + σ x := by rw [map_add, hV.2.1, add_comm]
    have h0 : trZ p F.K (θ * (x + σ x)) = 0 := by
      have := hc _ (by rw [h]; exact hfix)
      rwa [e] at this
    have e1 : θ * σ x = σ (σ θ * x) := by rw [map_mul, hV.2.1]
    rw [mul_add, map_add, e1, trZ_map, ← map_add, ← add_mul, hθ, one_mul] at h0
    exact h0

/-- Nondegeneracy of `Tr_{K_i/F_p}` on `K_i`. -/
theorem trDef_nondeg (F : ClFactor p) (hV : F.form.Valid)
    (hlin : F.form = .linear ∨ ∃ σ H, F.form = .unitary σ H) {x : F.K}
    (hx : x ∈ defField F.form) (h : ∀ c ∈ defField F.form, trDef F (c * x) = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨c, hc, hc0⟩ := exists_trDef_ne_zero F hV hlin
  have hm : c * x⁻¹ ∈ defField F.form := by
    rw [← mem_defSub] at hc hx ⊢
    exact mul_mem hc (inv_mem hx)
  have := h _ hm
  rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one] at this
  exact hc0 this

/-- An additive map onto `ZMod p` that is nonzero is onto: every value is attained on `K_i`. -/
theorem trDef_surj (F : ClFactor p) (hV : F.form.Valid)
    (hlin : F.form = .linear ∨ ∃ σ H, F.form = .unitary σ H) (s : ZMod p) :
    ∃ c ∈ defField F.form, trDef F c = s := by
  obtain ⟨c, hc, hc0⟩ := exists_trDef_ne_zero F hV hlin
  have hu : IsUnit (trDef F c) := isUnit_iff_ne_zero.2 hc0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ZMod p) = s * (trDef F c)⁻¹ := ⟨_, ZMod.natCast_zmod_val _⟩
  refine ⟨k • c, ?_, ?_⟩
  · rw [← mem_defSub] at hc ⊢
    exact nsmul_mem hc k
  · rw [map_nsmul, nsmul_eq_mul, hk, mul_assoc, inv_mul_cancel₀ hc0, mul_one]

end Trace

/-! ## Hermitian matrices span all matrices -/

section Hermitian

variable {K : Type*} [Field K] {n : ℕ}

private theorem inv_map_transpose (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hH : (H.map σ)ᵀ = H) (hu : IsUnit H.det) : ((H⁻¹).map σ)ᵀ = H⁻¹ := by
  symm
  refine Matrix.inv_eq_left_inv ?_
  calc ((H⁻¹).map σ)ᵀ * H = ((H⁻¹).map σ)ᵀ * (H.map σ)ᵀ := by rw [hH]
    _ = ((H * H⁻¹).map σ)ᵀ := by rw [← Matrix.transpose_mul, Matrix.map_mul]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero σ) (map_one σ),
        Matrix.transpose_one]

/-- `H⁻¹ S` is `H`-Hermitian when `S` is Hermitian in the usual sense. -/
private theorem inv_mul_mem_adjM (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hH : (H.map σ)ᵀ = H) (hu : IsUnit H.det) (S : Matrix (Fin n) (Fin n) K)
    (hS : (S.map σ)ᵀ = S) : H⁻¹ * S ∈ adjM (ClForm.unitary σ H) := by
  rw [adjM, mem_fixedOf]
  change H⁻¹ * ((H⁻¹ * S).map σ)ᵀ * H = H⁻¹ * S
  rw [Matrix.map_mul, Matrix.transpose_mul, hS, inv_map_transpose σ H hH hu, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

/-- Every matrix is a `K`-combination of two `H`-Hermitian matrices. -/
theorem exists_adjM_decomp (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (Y : Matrix (Fin n) (Fin n) K) :
    ∃ (α β : K) (S T : Matrix (Fin n) (Fin n) K), S ∈ adjM (ClForm.unitary σ H) ∧
      T ∈ adjM (ClForm.unitary σ H) ∧ Y = α • S + β • T := by
  obtain ⟨hσ, hinv, hH, hu⟩ := hV
  obtain ⟨θ, hθ⟩ : ∃ θ, σ θ ≠ θ := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  let dag : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K := fun A => (A.map σ)ᵀ
  have hdd : ∀ A, dag (dag A) = A := fun A => by
    ext i j; simp [dag, hinv]
  have hdadd : ∀ A B, dag (A + B) = dag A + dag B := fun A B => by
    ext i j; simp [dag]
  have hdsmul : ∀ (c : K) A, dag (c • A) = σ c • dag A := fun c A => by
    ext i j; simp [dag]
  have hherm : ∀ A, dag (A + dag A) = A + dag A := fun A => by
    rw [hdadd, hdd, add_comm]
  set Z := H * Y
  refine ⟨(σ θ - θ)⁻¹ * σ θ, -(σ θ - θ)⁻¹, H⁻¹ * (Z + dag Z), H⁻¹ * (θ • Z + dag (θ • Z)),
    inv_mul_mem_adjM σ H hH hu _ (hherm Z), inv_mul_mem_adjM σ H hH hu _ (hherm _), ?_⟩
  have hne : σ θ - θ ≠ 0 := sub_ne_zero.2 hθ
  have e : σ θ • (Z + dag Z) - (θ • Z + dag (θ • Z)) = (σ θ - θ) • Z := by
    rw [hdsmul, smul_add, sub_smul]; abel
  have hY : Y = H⁻¹ * Z := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  calc Y = (σ θ - θ)⁻¹ • (H⁻¹ * ((σ θ - θ) • Z)) := by
        rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, hY]
    _ = (σ θ - θ)⁻¹ • (H⁻¹ * (σ θ • (Z + dag Z) - (θ • Z + dag (θ • Z)))) := by rw [e]
    _ = _ := by
        rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]

end Hermitian

/-! ## Functionals and chain blocks -/

section Blocks

variable {K : Type*} [Field K] {n : ℕ}

/-- For `q ∈ M ∖ K_i I` a `K_i`-functional killing `I` and taking the value `1` at `q`. -/
theorem exists_functional_of_notMem (F : ClForm K n) (hV : F.Valid)
    {q : Matrix (Fin n) (Fin n) K} (hqs : q ∉ scalM F) :
    ∃ φ : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F, φ 1 = 0 ∧ φ q = 1 := by
  have hnot : q ∉ Submodule.span (defSub F) {(1 : Matrix (Fin n) (Fin n) K)} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    apply hqs
    rw [← hc]
    change (c : K) • (1 : Matrix (Fin n) (Fin n) K) ∈ scalM F
    rw [smul_one_eq_scalar]
    exact ⟨scalar_mem_adjM F hV ((mem_defSub F c).1 c.2), c, rfl⟩
  obtain ⟨φ, hφ, hφq⟩ := LinearMap.exists_extend_of_notMem (K := defSub F)
    (0 : Submodule.span (defSub F) {(1 : Matrix (Fin n) (Fin n) K)} →ₗ[defSub F] defSub F) hnot
    (1 : defSub F)
  refine ⟨φ, ?_, hφq⟩
  have := LinearMap.congr_fun hφ ⟨1, Submodule.mem_span_singleton_self _⟩
  simpa using this

/-- A `K_i`-functional taking the value `1` at `I`. -/
theorem exists_functional_one (F : ClForm K n) (hn : 0 < n) :
    ∃ β : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F, β 1 = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∉ (⊥ : Submodule (defSub F) _) := by
    rw [Submodule.mem_bot]
    intro h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  obtain ⟨β, -, hβ⟩ := LinearMap.exists_extend_of_notMem (K := defSub F)
    (0 : (⊥ : Submodule (defSub F) (Matrix (Fin n) (Fin n) K)) →ₗ[defSub F] defSub F) h1
    (1 : defSub F)
  exact ⟨β, hβ⟩

/-- A `K_i`-linear projection of `Mat(n, K)` onto `M₀`. -/
theorem exists_proj_adjM0 (F : ClForm K n) :
    ∃ π : Matrix (Fin n) (Fin n) K →ₗ[defSub F] Matrix (Fin n) (Fin n) K,
      (∀ X, π X ∈ adjM0 F) ∧ ∀ Y ∈ adjM0 F, π Y = Y := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (adjM0k F)
  refine ⟨(adjM0k F).subtype ∘ₗ (adjM0k F).projectionOnto C hC, fun X => ?_, fun Y hY => ?_⟩
  · exact ((adjM0k F).projectionOnto C hC X).2
  · have := Submodule.projectionOnto_apply_left hC ⟨Y, hY⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [this]

/-- The chain block `X ↦ φ(X) m` (`φ(I) = 0`, `m ∈ M₀`). -/
def smulRightBlock (F : ClForm K n) (φ : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F)
    (m : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K where
  toFun X := ((φ X : defSub F) : K) • m
  map_zero' := by simp
  map_add' X Y := by simp [add_smul]

theorem smulRightBlock_apply (F : ClForm K n) (φ : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F)
    (m X : Matrix (Fin n) (Fin n) K) : smulRightBlock F φ m X = ((φ X : defSub F) : K) • m := rfl

theorem isChainBlock_smulRight (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    (φ : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F) (hφ : φ 1 = 0)
    {m : Matrix (Fin n) (Fin n) K} (hm : m ∈ adjM0 F) : IsChainBlock F (smulRightBlock F φ m) := by
  refine ⟨fun c hc X _ => ?_, fun X hX => ?_, fun X _ => ?_⟩
  · have e : c • X = (⟨c, (mem_defSub F c).2 hc⟩ : defSub F) • X := rfl
    rw [smulRightBlock_apply, smulRightBlock_apply, e, map_smul, smul_smul]
    rfl
  · obtain ⟨c, hc, rfl⟩ := (mem_scalM_iff F hV hn).1 hX
    have e : c • (1 : Matrix (Fin n) (Fin n) K) = (⟨c, (mem_defSub F c).2 hc⟩ : defSub F) • 1 := rfl
    rw [smulRightBlock_apply, e, map_smul, hφ, smul_zero]
    simp
  · exact smul_mem_adjM0 F ((mem_defSub F _).1 (φ X).2) hm

/-- The chain block `X ↦ β(π X) I - π X` (`β(I) = 1`, `π` a projection onto `M₀`), so that
`1 + (this block)` is the identity on `K_i I` and maps `M₀` onto `K_i I` by `β`. -/
def cornerBlock (F : ClForm K n) (β : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F)
    (π : Matrix (Fin n) (Fin n) K →ₗ[defSub F] Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K where
  toFun X := ((β (π X) : defSub F) : K) • 1 - π X
  map_zero' := by simp
  map_add' X Y := by simp [add_smul]; abel

theorem cornerBlock_apply (F : ClForm K n) (β : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F)
    (π : Matrix (Fin n) (Fin n) K →ₗ[defSub F] Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    cornerBlock F β π X = ((β (π X) : defSub F) : K) • 1 - π X := rfl

theorem isChainBlock_corner (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    (hsc : scalM F ≤ adjM0 F)
    (β : Matrix (Fin n) (Fin n) K →ₗ[defSub F] defSub F) (hβ : β 1 = 1)
    (π : Matrix (Fin n) (Fin n) K →ₗ[defSub F] Matrix (Fin n) (Fin n) K)
    (hπ : ∀ X, π X ∈ adjM0 F) (hπ' : ∀ Y ∈ adjM0 F, π Y = Y) :
    IsChainBlock F (cornerBlock F β π) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ adjM0 F :=
    hsc ((mem_scalM_iff F hV hn).2 ⟨1, by cases F <;> simp [defField], (one_smul _ _).symm⟩)
  refine ⟨fun c hc X _ => ?_, fun X hX => ?_, fun X _ => ?_⟩
  · have e : c • X = (⟨c, (mem_defSub F c).2 hc⟩ : defSub F) • X := rfl
    rw [cornerBlock_apply, cornerBlock_apply, e, map_smul, map_smul, smul_sub, smul_smul]
    rfl
  · obtain ⟨c, hc, rfl⟩ := (mem_scalM_iff F hV hn).1 hX
    have e : c • (1 : Matrix (Fin n) (Fin n) K) = (⟨c, (mem_defSub F c).2 hc⟩ : defSub F) • 1 := rfl
    rw [cornerBlock_apply, hπ' _ (hsc ((mem_scalM_iff F hV hn).2 ⟨c, hc, rfl⟩)), e, map_smul, hβ]
    simp only [smul_eq_mul, mul_one]
    rw [← e, sub_self]
  · exact sub_mem (smul_mem_adjM0 F ((mem_defSub F _).1 (β (π X)).2) h1) (hπ X)

end Blocks

end GroupIso.Classical.P6bC2Adj
