import GroupIso.Cited.Structural.SteinbergSquare
import GroupIso.Classical.CharTwo.OrthH1

/-!
# Square constituents: the distinct-twist case from Steinberg's theorems

`square_witness` (`cubic:highest-weight-setup`, `cubic:different-twists`, `cubic:finite-restriction`): for a stable derived classical
group `D = F.derived` over its defining field `K` and the square `S = V_{s₁} ⊗_K V_{s₂}` of two
twisted natural or dual modules, every simple subquotient `N/P` of `S` outside degree one is
absolutely irreducible and lies in an actual submodule `Q ≤ S` with no other type outside degree
one. From wave 10 (first version) this was the derived-form axiom `Cited.steinberg_square_witness`
for all exponents; the axiom is now `Cited.steinberg_square_witness_eqTwist`, restricted to
exponents congruent modulo the twist period (the square constituents of [GuralnickTiep2005,
§3.2]).

When the exponents differ modulo the twist period, `S` is absolutely irreducible by the existing
cited axiom `Cited.steinberg_twistProduct_absIrred` ([SteinbergLectures, Thms 41, 43]: "products
with distinct Frobenius-twist exponents are simple", `family:odd-image`), stated in the tensor
basis `Mat(n, K)`. It is carried to `V ⊗ V` by `Classical.vvTensorMatEquiv` (`envAlg_eq_top_of_equiv`);
then `N/P = S/0`, and `Q = S` (`square_witness_distinct`).
-/

namespace GroupIso.W10Ax

open GroupIso.Classical Matrix
open scoped TensorProduct

section Generic

variable {K G V W : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- `V ⊗ V ≅ Mat(n, K)` intertwines `A ⊗ B` with `X ↦ A X Bᵀ`. -/
theorem vvTensorMatEquiv_map₂ {n : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (t : (Fin n → K) ⊗[K] (Fin n → K)) :
    vvTensorMatEquiv (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) t) =
      A * vvTensorMatEquiv t * Bᵀ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [TensorProduct.map_tmul, Matrix.toLin'_apply]
    change vecMulVec (A *ᵥ v) (B *ᵥ w) = A * vecMulVec v w * Bᵀ
    ext i j
    simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]

/-- A full enveloping algebra is carried along an equivariant linear isomorphism. -/
theorem envAlg_eq_top_of_equiv (ρ : Representation K G V) (σ : Representation K G W)
    (E : V ≃ₗ[K] W) (hE : ∀ g v, E (ρ g v) = σ g (E v)) (h : envAlg σ = ⊤) : envAlg ρ = ⊤ := by
  let c : Module.End K W ≃ₗ[K] Module.End K V := E.symm.conj
  have hc : ∀ g, c (σ g) = ρ g := by
    intro g
    ext v
    simp only [c, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.symm_symm]
    rw [← hE, LinearEquiv.symm_apply_apply]
  have h2 : Submodule.map c.toLinearMap (envAlg σ) ≤ envAlg ρ := by
    rw [envAlg, envAlg, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (hc g).symm⟩
  rw [eq_top_iff]
  intro ψ _
  have h1 : c.symm ψ ∈ envAlg σ := h ▸ Submodule.mem_top
  have := h2 ⟨_, h1, rfl⟩
  simpa using this

/-- With a full enveloping algebra, the only invariant subspaces are `⊥` and `⊤`. -/
theorem inv_eq_bot_or_top (ρ : Representation K G V) (h : envAlg ρ = ⊤) (X : Submodule K V)
    (hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X) : X = ⊥ ∨ X = ⊤ := by
  have hspan : ∀ a ∈ envAlg ρ, ∀ x ∈ X, a x ∈ X := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      exact hX g
    | zero => intro x _; simp
    | add a b _ _ ha hb =>
      intro x hx
      rw [LinearMap.add_apply]
      exact X.add_mem (ha x hx) (hb x hx)
    | smul c a _ ha =>
      intro x hx
      rw [LinearMap.smul_apply]
      exact X.smul_mem c (ha x hx)
  by_cases hb : X = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K V, f x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 ((Module.forall_dual_apply_eq_zero_iff K x).1 hc)
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have hφ := hspan ((f x)⁻¹ • f.smulRight y) (h ▸ Submodule.mem_top) x hx
  simpa [smul_smul, inv_mul_cancel₀ hf] using hφ

end Generic

section Square

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The square of two twists in distinct classes** (`family:odd-image`, `cubic:different-twists` for the
cubic analogue; [SteinbergLectures, Thms 41, 43] through `Cited.steinberg_twistProduct_absIrred`).
If the exponents of `s₁` and `s₂` differ modulo the twist period, `S = V_{s₁} ⊗ V_{s₂}` has a full
enveloping algebra; hence its only simple subquotient is `S/0`, which is absolutely irreducible,
and `Q = S` serves. -/
theorem square_witness_distinct (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (s₁ s₂ : ℕ × Bool) (h : ¬s₁.1 ≡ s₂.1 [MOD Cited.twistPeriod p F]) :
    let ρS : Representation K F.derived ((Fin n → K) ⊗[K] (Fin n → K)) :=
      (Cited.lineRep p F (some s₁)).tprod (Cited.lineRep p F (some s₂))
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)),
      IsSimpleSubquot ρS N P →
      Cited.IsAbsIrredSubquot ρS N P ∧
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), (∀ g, ∀ x ∈ Q, ρS g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρS N' P' ∧ SubquotIso ρS N' P' ρS N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρS N' P' →
          Cited.OccursDeg1 p F ρS N' P' ∨ SubquotIso ρS N' P' ρS N P := by
  intro ρS
  have hE : ∀ g t, vvTensorMatEquiv (ρS g t) =
      Cited.clPairRep p F s₁.1 s₁.2 s₂.1 s₂.2 g (vvTensorMatEquiv t) := by
    intro g t
    show vvTensorMatEquiv (TensorProduct.map
        (Matrix.toLin' ((twistDualHom p n s₁.1 s₁.2 g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
        (Matrix.toLin' ((twistDualHom p n s₂.1 s₂.2 g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
        t) = _
    rw [vvTensorMatEquiv_map₂]
    rfl
  have htop : envAlg ρS = ⊤ := envAlg_eq_top_of_equiv ρS _ vvTensorMatEquiv hE
    (Cited.steinberg_twistProduct_absIrred F hV hS s₁.1 s₂.1 s₁.2 s₂.2 h)
  have hinv := inv_eq_bot_or_top ρS htop
  -- the only simple subquotient is `S/0`
  have huniq : ∀ N P : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), IsSimpleSubquot ρS N P →
      N = ⊤ ∧ P = ⊥ := by
    intro N P hs
    refine ⟨(hinv N hs.invN).resolve_left fun h0 => ?_, (hinv P hs.invP).resolve_right fun h0 => ?_⟩
    · have := hs.le
      rw [h0] at this
      exact not_lt_bot this
    · have := hs.le
      rw [h0] at this
      exact not_top_lt this
  have hrefl : SubquotIso ρS ⊤ ⊥ ρS ⊤ ⊥ :=
    ⟨LinearMap.id, fun _ h => h, fun _ _ => Iff.rfl, fun y hy => ⟨y, hy, by simp⟩,
      fun _ _ _ => by simp⟩
  intro N P hs
  obtain ⟨rfl, rfl⟩ := huniq N P hs
  refine ⟨⟨hs.le, hs.invN, hs.invP, fun φ _ _ => ⟨φ, htop ▸ Submodule.mem_top, fun x _ => by
    simp⟩⟩, ⊤, fun _ _ _ => Submodule.mem_top, ⟨⊤, ⊥, le_rfl, hs, hrefl⟩,
    fun N' P' _ hs' => Or.inr ?_⟩
  obtain ⟨rfl, rfl⟩ := huniq N' P' hs'
  exact hrefl

/-- **Square constituents and actual square submodules** (`cubic:highest-weight-setup`, `cubic:different-twists`, `cubic:finite-restriction`; the statement of the first wave-10 axiom `Cited.steinberg_square_witness`,
unchanged). Let `D = F.derived` be a stable derived classical group over a finite field `K` and
`S = V_{s₁} ⊗_K V_{s₂}` the tensor product of two twisted natural or dual modules. If a simple
subquotient `N/P` of `S` does not occur in degree at most one (`OccursDeg1`), then `N/P` is
absolutely irreducible and there is a `D`-submodule `Q ≤ S` that has a simple subquotient
isomorphic to `N/P` and every simple subquotient of which occurs in degree at most one or is
isomorphic to `N/P`.

Proof: exponents congruent modulo the twist period, the derived-form axiom
`Cited.steinberg_square_witness_eqTwist` ([GuralnickTiep2005, §3.2]); otherwise
`square_witness_distinct` (`Cited.steinberg_twistProduct_absIrred`). -/
theorem square_witness (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ : ℕ × Bool) :
    let ρS := (Cited.lineRep p F (some s₁)).tprod (Cited.lineRep p F (some s₂))
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)),
      IsSimpleSubquot ρS N P → ¬Cited.OccursDeg1 p F ρS N P →
      Cited.IsAbsIrredSubquot ρS N P ∧
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), (∀ g, ∀ x ∈ Q, ρS g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρS N' P' ∧ SubquotIso ρS N' P' ρS N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρS N' P' →
          Cited.OccursDeg1 p F ρS N' P' ∨ SubquotIso ρS N' P' ρS N P := by
  by_cases h : s₁.1 ≡ s₂.1 [MOD Cited.twistPeriod p F]
  · exact Cited.steinberg_square_witness_eqTwist F hV hS s₁ s₂ h
  · intro ρS N P hs _
    exact square_witness_distinct F hV hS s₁ s₂ h N P hs

end Square

end GroupIso.W10Ax
