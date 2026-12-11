import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Atoms
import GroupIso.ThreeTensor.FieldGluing

/-!
# Field quotients of operator algebras

Algebraic statements used by Steps G7 and T2–T3 (`tensor:field-quotient-alternative`, `tensor:compatible-field-quotients`). Throughout,
`A` is a vector space over a finite field `𝔽 ⊇ F_p` of degree `f`, and `𝓑 ≤ End_{F_p}(A)` is a
unital `F_p`-subalgebra containing the scalar operators of `𝔽` (which need not be central).

* A *field quotient* of `𝓑` is a surjective ring homomorphism `φ : 𝓑 → F` onto a field; its
  annihilator is `Ann_A(ker φ) = {v | b v = 0 for b ∈ ker φ}` (`annOf`). Since `ker φ` is a
  two-sided ideal containing no nonzero scalar, the annihilator is `𝔽`-stable, so its
  `F_p`-dimension is `f` times its `𝔽`-dimension; the statements use `F_p`-dimensions.

The compatible embeddings are constructed by `tensor_compatible_field_quotients`.
The commuting-family bound of `tensor:what-matching-contraction-operators-forces` is proved in `W19NatSmall.qpass_of_simple`.
-/

namespace GroupIso.ThreeTensor

open Module

variable (p : ℕ) [Fact p.Prime] {𝔽 A : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod p) 𝔽]
  [AddCommGroup A] [Module 𝔽 A] [Module (ZMod p) A] [IsScalarTower (ZMod p) 𝔽 A]

/-- The scalar operator `v ↦ t v` of `t ∈ 𝔽`, as an `F_p`-linear endomorphism. -/
def scalarOp (t : 𝔽) : Module.End (ZMod p) A :=
  (LinearMap.lsmul 𝔽 A t).restrictScalars (ZMod p)

/-- The annihilator `Ann_A(I) = {v ∈ A | b v = 0 for all b ∈ I}`. -/
def annOf {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)} (I : Set 𝓑) :
    Submodule (ZMod p) A :=
  ⨅ b ∈ I, LinearMap.ker (b : Module.End (ZMod p) A)

/-! ### Field quotients with large annihilators -/

/-- Membership in the annihilator `annOf`. -/
theorem mem_annOf {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)} {I : Set 𝓑} {v : A} :
    v ∈ annOf p I ↔ ∀ b ∈ I, (b : Module.End (ZMod p) A) v = 0 := by
  simp [annOf, Submodule.mem_iInf]

/-- If `b ∈ ker ψ` but `b ∉ ker ψ'` for field quotients, the kernels are comaximal. -/
theorem exists_comax {B G G' : Type*} [Ring B] [Field G] [Field G'] (ψ : B →+* G) (ψ' : B →+* G')
    (hψ' : Function.Surjective ψ') (b : B) (hb : b ∈ RingHom.ker ψ) (hb' : b ∉ RingHom.ker ψ') :
    ∃ x ∈ RingHom.ker ψ, 1 - x ∈ RingHom.ker ψ' := by
  rw [RingHom.mem_ker] at hb hb'
  obtain ⟨b', hb''⟩ := hψ' (ψ' b)⁻¹
  refine ⟨b' * b, ?_, ?_⟩
  · rw [RingHom.mem_ker, map_mul, hb, mul_zero]
  · rw [RingHom.mem_ker, map_sub, map_one, map_mul, hb'', inv_mul_cancel₀ hb', sub_self]

/-- Two field quotients of `𝓑` whose annihilators have total dimension larger than `dim A` have
the same kernel: distinct kernels are comaximal, so their annihilators meet trivially. -/
theorem ker_eq_of_finrank_annOf [Module.Finite (ZMod p) A]
    (𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)) {F F' : Type*} [Field F] [Field F']
    (φ : 𝓑 →+* F) (φ' : 𝓑 →+* F') (hφ : Function.Surjective φ) (hφ' : Function.Surjective φ')
    (hdim : Module.finrank (ZMod p) A < Module.finrank (ZMod p) (annOf p (RingHom.ker φ : Set 𝓑)) +
      Module.finrank (ZMod p) (annOf p (RingHom.ker φ' : Set 𝓑))) :
    RingHom.ker φ' = RingHom.ker φ := by
  have hdisj : ∀ x ∈ RingHom.ker φ, 1 - x ∈ RingHom.ker φ' →
      annOf p (RingHom.ker φ : Set 𝓑) ⊓ annOf p (RingHom.ker φ' : Set 𝓑) = ⊥ := by
    intro x hx hx'
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
    have e1 := (mem_annOf p).1 h1 x hx
    have e2 := (mem_annOf p).1 h2 _ hx'
    simp only [Subalgebra.coe_sub, Subalgebra.coe_one, LinearMap.sub_apply, one_apply_eq_self,
      e1, sub_zero] at e2
    exact (Submodule.mem_bot _).2 e2
  by_contra hne
  have hbot : annOf p (RingHom.ker φ : Set 𝓑) ⊓ annOf p (RingHom.ker φ' : Set 𝓑) = ⊥ := by
    by_cases h : ∃ b ∈ RingHom.ker φ, b ∉ RingHom.ker φ'
    · obtain ⟨b, hb, hb'⟩ := h
      obtain ⟨x, hx, hx'⟩ := exists_comax φ φ' hφ' b hb hb'
      exact hdisj x hx hx'
    · push Not at h
      obtain ⟨b, hb', hb⟩ : ∃ b ∈ RingHom.ker φ', b ∉ RingHom.ker φ := by
        by_contra h'
        push Not at h'
        exact hne (le_antisymm h' h)
      obtain ⟨x, hx, hx'⟩ := exists_comax φ' φ hφ b hb' hb
      exact hdisj (1 - x) hx' (by rwa [sub_sub_cancel])
  have := Submodule.finrank_sup_add_finrank_inf_eq (annOf p (RingHom.ker φ : Set 𝓑))
    (annOf p (RingHom.ker φ' : Set 𝓑))
  rw [hbot, finrank_bot, add_zero] at this
  have hle := Submodule.finrank_le (annOf p (RingHom.ker φ : Set 𝓑) ⊔ annOf p (RingHom.ker φ' : Set 𝓑))
  omega

/-- Dimension bookkeeping: `A` is finite over `F_p`, `dim_{F_p} A = f a`, and `f ≥ 1`. -/
theorem finrank_setup_fieldQuot (f n : ℕ) (hf : finrank (ZMod p) 𝔽 = f) (hn : finrank 𝔽 A = n)
    (hn0 : 0 < n) :
    Module.Finite (ZMod p) A ∧ finrank (ZMod p) A = f * n ∧ 0 < f := by
  have : Module.Finite 𝔽 A := Module.finite_of_finrank_pos (hn ▸ hn0)
  have : Module.Finite (ZMod p) 𝔽 := Module.Finite.of_finite
  have : Module.Finite (ZMod p) A := Module.Finite.trans 𝔽 A
  refine ⟨this, by rw [← hf, ← hn, Module.finrank_mul_finrank], hf ▸ Module.finrank_pos⟩

/-- The algebra `𝓑_I` generated by the scalars of `𝔽` and the operators of the marks in `I`. -/
def markAlg {ι : Type*} (ops : ι → Set (Module.End (ZMod p) A)) (I : Finset ι) :
    Subalgebra (ZMod p) (Module.End (ZMod p) A) :=
  Algebra.adjoin (ZMod p) (Set.range (scalarOp (𝔽 := 𝔽) p) ∪ ⋃ v ∈ I, ops v)

omit [Fintype 𝔽] in
/-- `𝓑_I ≤ 𝓑_J` for `I ⊆ J`. -/
theorem markAlg_mono {ι : Type*} (ops : ι → Set (Module.End (ZMod p) A)) {I J : Finset ι}
    (h : I ⊆ J) : markAlg (𝔽 := 𝔽) p ops I ≤ markAlg (𝔽 := 𝔽) p ops J :=
  Algebra.adjoin_mono (Set.union_subset_union_right _
    (Set.biUnion_subset_biUnion_left fun _ hv => h hv))

omit [Fintype 𝔽] in
/-- For nonempty `I`, `𝓑_I` is generated as a ring by the singleton algebras `𝓑_{v}`. -/
theorem markAlg_le_closure {ι : Type*} (ops : ι → Set (Module.End (ZMod p) A)) {I : Finset ι}
    (hI : I.Nonempty) : (markAlg (𝔽 := 𝔽) p ops I).toSubring ≤
      Subring.closure (⋃ v ∈ I, ((markAlg (𝔽 := 𝔽) p ops {v}).toSubring : Set _)) := by
  obtain ⟨w, hw⟩ := hI
  rw [markAlg, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
  rintro x (⟨r, rfl⟩ | ⟨t, rfl⟩ | hx)
  · refine Subring.subset_closure (Set.mem_biUnion hw ?_)
    exact (markAlg (𝔽 := 𝔽) p ops {w}).algebraMap_mem r
  · refine Subring.subset_closure (Set.mem_biUnion hw ?_)
    exact Algebra.subset_adjoin (Or.inl ⟨t, rfl⟩)
  · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 hx
    refine Subring.subset_closure (Set.mem_biUnion hv ?_)
    exact Algebra.subset_adjoin (Or.inr (Set.mem_biUnion (Finset.mem_singleton_self v) hxv))

/-- Two subspaces of more than half the dimension meet nontrivially. -/
theorem exists_ne_zero_mem_inf [Module.Finite (ZMod p) A] (U U' : Submodule (ZMod p) A)
    (h : finrank (ZMod p) A < finrank (ZMod p) U + finrank (ZMod p) U') :
    ∃ v ∈ U ⊓ U', v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hbot : U ⊓ U' = ⊥ := eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (hcon v hv)
  have := Submodule.finrank_sup_add_finrank_inf_eq U U'
  rw [hbot, finrank_bot, add_zero] at this
  have hle := Submodule.finrank_le (U ⊔ U')
  omega

/-- **`tensor:compatible-field-quotients`**, existence part. Let
`A = 𝔽^a`, `2r < a`, and let `𝓘` be a finite set of marks with operator sets `ops v`. Suppose
that for every `I ⊆ 𝓘` with `|I| ≤ 3`, the algebra `𝓑_I` generated by `𝔽` and the operators of
the marks in `I` has a field quotient `φ_I : 𝓑_I → 𝕂_I` whose annihilator has `𝔽`-dimension at
least `a - r`. Then the `𝕂_I` embed compatibly into one finite field `𝕂`: the images of
`b + P_I` and `b + P_{I'}` agree for `b ∈ 𝓑_I`, `I ⊆ I'`, `|I'| ≤ 3`. The degree formula
`[𝕂 : 𝔽] = lcm_v [𝕂_{v} : 𝔽] ≤ lcm(1, …, a)`, uniqueness up to a common Frobenius
automorphism and the transport by one field isomorphism are in
`tensor_compatible_field_quotients_full` (`ThreeTensor/F1Tens/FieldCompat.lean`); the general
construction is not formalized.

Corrected statement: the embeddings `ψ_I` are asked for only for `I ⊆ 𝓘` with `|I| ≤ 3`. The
earlier formalization asked for `ψ_I : 𝕂_I → 𝕂` for every `I`, which is false (for `I` outside
this range, `𝕂_I` is unconstrained, e.g. an infinite field of characteristic `p`); the
manuscript only uses these `I`.

Proof: the large annihilators of `I ⊆ I'` meet nontrivially, so `P_I ⊆ P_{I'}`, which gives the
embeddings `𝕂_I → 𝕂_{I'}`; `𝓑_I` is generated by the singleton algebras; then the
Frobenius-correction argument is `exists_compatible_field_embeddings` (`FieldGluing.lean`). -/

theorem tensor_compatible_field_quotients {ι : Type*} [DecidableEq ι]
    (ops : ι → Set (Module.End (ZMod p) A)) (𝓘 : Finset ι) (f a r : ℕ)
    (hf : finrank (ZMod p) 𝔽 = f) (ha : finrank 𝔽 A = a) (hr : 2 * r < a)
    (Kq : Finset ι → Type) [∀ I, Field (Kq I)]
    (φ : ∀ I, markAlg (𝔽 := 𝔽) p ops I →+* Kq I)
    (hφ : ∀ I ⊆ 𝓘, I.card ≤ 3 → Function.Surjective (φ I) ∧
      f * (a - r) ≤
        finrank (ZMod p) (annOf p (RingHom.ker (φ I) : Set (markAlg (𝔽 := 𝔽) p ops I)))) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K)
      (ψ : ∀ I : Finset ι, I ⊆ 𝓘 → I.card ≤ 3 → (Kq I →+* K)),
      ∀ (I I' : Finset ι) (hII' : I ⊆ I') (hI' : I' ⊆ 𝓘) (hc : I'.card ≤ 3)
        (b : Module.End (ZMod p) A) (hb : b ∈ markAlg (𝔽 := 𝔽) p ops I)
        (hb' : b ∈ markAlg (𝔽 := 𝔽) p ops I'),
          ψ I (hII'.trans hI') ((Finset.card_le_card hII').trans hc) (φ I ⟨b, hb⟩) =
            ψ I' hI' hc (φ I' ⟨b, hb'⟩) := by
  obtain ⟨hfin, hdim, hf0⟩ := finrank_setup_fieldQuot p (𝔽 := 𝔽) (A := A) f a hf ha (by omega)
  have : Finite A := Module.finite_of_finite (ZMod p)
  have : Finite (Module.End (ZMod p) A) :=
    Finite.of_injective (fun g : Module.End (ZMod p) A => (g : A → A)) DFunLike.coe_injective
  have key : f * a < 2 * (f * (a - r)) := by
    calc f * a < f * (2 * (a - r)) := Nat.mul_lt_mul_of_pos_left (by omega) hf0
      _ = 2 * (f * (a - r)) := by ring
  let R : Finset ι → Subring (Module.End (ZMod p) A) := fun I => (markAlg (𝔽 := 𝔽) p ops I).toSubring
  let φ' : ∀ I, R I →+* Kq I := fun I =>
    { toFun := fun x => φ I ⟨x.1, x.2⟩
      map_one' := (φ I).map_one
      map_mul' := fun x y => (φ I).map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_zero' := (φ I).map_zero
      map_add' := fun x y => (φ I).map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  have hchar : ∀ I, CharP (Kq I) p := fun I => by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    rw [← map_natCast (φ I) p, ← map_natCast (algebraMap (ZMod p) (markAlg (𝔽 := 𝔽) p ops I)),
      ZMod.natCast_self, map_zero, map_zero]
  have hker : ∀ I J, I ⊆ J → J ⊆ 𝓘 → J.card ≤ 3 → ∀ (b : Module.End (ZMod p) A)
      (hb : b ∈ R I) (hb' : b ∈ R J), φ' I ⟨b, hb⟩ = 0 → φ' J ⟨b, hb'⟩ = 0 := by
    intro I J hIJ hJ hJc b hb hb' h0
    change φ I ⟨b, hb⟩ = 0 at h0
    change φ J ⟨b, hb'⟩ = 0
    by_contra hne
    have hI := hφ I (hIJ.trans hJ) ((Finset.card_le_card hIJ).trans hJc)
    have hJ' := hφ J hJ hJc
    obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_inf p _ _ (by omega : finrank (ZMod p) A <
      finrank (ZMod p) (annOf p (RingHom.ker (φ I) : Set (markAlg (𝔽 := 𝔽) p ops I))) +
      finrank (ZMod p) (annOf p (RingHom.ker (φ J) : Set (markAlg (𝔽 := 𝔽) p ops J))))
    obtain ⟨hvI, hvJ⟩ := Submodule.mem_inf.1 hv
    have hbv : b v = 0 := (mem_annOf p).1 hvI ⟨b, hb⟩ h0
    obtain ⟨c, hc⟩ := hJ'.1 (φ J ⟨b, hb'⟩)⁻¹
    have h1 : (1 - c * ⟨b, hb'⟩ : markAlg (𝔽 := 𝔽) p ops J) ∈ RingHom.ker (φ J) := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, hc, inv_mul_cancel₀ hne, sub_self]
    have h2 := (mem_annOf p).1 hvJ _ h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, hbv, map_zero, sub_zero] at h2
    exact hv0 h2
  obtain ⟨K, hK, hKf, ψ, hψ⟩ := exists_compatible_field_embeddings p 𝓘 R
    (fun I J h => markAlg_mono p ops h) (fun I hI => markAlg_le_closure p ops hI) Kq φ'
    (fun I hI hc => fun y => by
      obtain ⟨x, hx⟩ := (hφ I hI hc).1 y
      exact ⟨⟨x.1, x.2⟩, hx⟩) hker
  exact ⟨K, hK, hKf, ψ, fun I I' hII' hI' hc b hb hb' => hψ I I' hII' hI' hc b hb hb'⟩

end GroupIso.ThreeTensor
