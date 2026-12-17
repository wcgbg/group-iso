import GroupIso.Classical.Alg.Cogen.W15.ResScal
import Mathlib.FieldTheory.Finite.Trace

/-!
# Descent of separating group-algebra elements from the defining field to `F_p`

A helper for `W17Cogen.envCoverK_fqOut_linear` (`family:binary-images`: "That construction separates
their full defining-field augmentation ideals"), namespace `GroupIso.W20CogenSL`.

Let `L` be a finite field, `|L| = p^f`, and let the `F_p`-spaces `F_p^d` carry actions `B₁, B₂` of a
group that become `L`-linear actions `A₁, A₂` on `L^n` in coordinates `U, V` (`U B₁ = A₁ U`,
`V B₂ = A₂ V`). Then `F_p^d ⊗_{F_p} F_p^d = Mat(d, F_p)` (`X ↦ B₁ X B₂ᵀ`) splits as
`⊕_{j < f} L^n ⊗_L (L^n)^{[j]}` (`W15Cogen.twistSplit`). Suppose `c ∈ L[G]` acts as `ε ∈ F_p` on
every twisted product `(L^n)^{[i]} ⊗ (L^n)^{[j]}`. For `λ ∈ L` of trace `1`, the element
`Σ_g Tr(λ c_g) g ∈ F_p[G]` acts as `ε` on `Mat(d, F_p)` (`trace_descent`): on the component `j`
it acts as `Σ_{l < f} Fr^l(λ c) = Σ_l λ^{p^l} ε = Tr(λ) ε` after moving the Frobenius powers
`Fr^l` from the coefficients to the twists. This is the paper's "annihilator-product
construction of `family:augmentation-descent`" applied to a separating idempotent.

* `fr`, `frM`: entrywise Frobenius powers of matrices.
* `trace_descent`: the descent.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open Matrix GroupIso.W15Cogen

variable {p : ℕ} [hp : Fact p.Prime] {L : Type} [Field L] [Fintype L] [CharP L p]

/-- The Frobenius power `z ↦ z^{p^l}`. -/
noncomputable abbrev fr (l : ℕ) : L →+* L := iterateFrobenius L p l

omit [Fintype L] in
theorem fr_apply (l : ℕ) (z : L) : fr (p := p) l z = z ^ p ^ l := rfl

omit [Fintype L] in
theorem fr_add (l m : ℕ) (z : L) : fr (p := p) l (fr (p := p) m z) = fr (p := p) (l + m) z := by
  rw [fr_apply, fr_apply, fr_apply, ← pow_mul, ← pow_add, add_comm]

theorem fr_period {f : ℕ} (hf : Fintype.card L = p ^ f) (q : ℕ) (z : L) :
    fr (p := p) (f * q) z = z := by
  rw [fr_apply, pow_mul, ← hf, FiniteField.pow_card_pow]

theorem fr_mod {f : ℕ} (hf : Fintype.card L = p ^ f) (i : ℕ) (z : L) :
    fr (p := p) i z = fr (p := p) (i % f) z := by
  conv_lhs => rw [← Nat.mod_add_div i f, ← fr_add, fr_period hf]

omit [Fintype L] in
theorem frM_frM {m : ℕ} (l i : ℕ) (M : Matrix (Fin m) (Fin m) L) :
    (M.map (fr (p := p) i)).map (fr (p := p) l) = M.map (fr (p := p) (l + i)) := by
  ext a b
  simp only [map_apply, fr_add]

omit [Fintype L] in
/-- The coefficient map `F_p → L` is the algebra map. -/
theorem cL_eq_algebraMap [Algebra (ZMod p) L] (t : ZMod p) :
    cL (p := p) (L := L) t = algebraMap (ZMod p) L t := by
  rw [Subsingleton.elim (cL (p := p) (L := L)) (algebraMap (ZMod p) L)]

omit [CharP L p] in
theorem finrank_eq {f : ℕ} [Algebra (ZMod p) L] (hf : Fintype.card L = p ^ f) :
    Module.finrank (ZMod p) L = f := by
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
  rw [hf, ZMod.card] at h
  exact (Nat.pow_right_injective hp.out.two_le h).symm

/-- **The trace as a sum of Frobenius powers.** -/
theorem cL_trace {f : ℕ} [Algebra (ZMod p) L] (hf : Fintype.card L = p ^ f) (z : L) :
    cL (p := p) (L := L) (Algebra.trace (ZMod p) L z) = ∑ l ∈ Finset.range f, fr (p := p) l z := by
  rw [cL_eq_algebraMap, FiniteField.algebraMap_trace_eq_sum_pow, finrank_eq hf, Nat.card_zmod]
  rfl

/-- **Some element has trace `1`** (Dedekind's independence of the Frobenius powers). -/
theorem exists_trace_one {f : ℕ} [Algebra (ZMod p) L] (hf : Fintype.card L = p ^ f) (hf1 : 1 ≤ f) :
    ∃ μ : L, Algebra.trace (ZMod p) L μ = 1 := by
  by_contra hcon
  push Not at hcon
  -- the trace vanishes identically
  have h0 : ∀ z : L, Algebra.trace (ZMod p) L z = 0 := by
    intro z
    by_contra hz
    apply hcon ((Algebra.trace (ZMod p) L z)⁻¹ • z)
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
  have := frob_linIndep (p := p) hf (fun _ => 1) fun x => by
    have := cL_trace hf x
    rw [h0, map_zero] at this
    rw [this, Finset.sum_range]
    simp [fr_apply]
  have := congrFun this ⟨0, hf1⟩
  simp at this

omit [Fintype L] in
/-- `twistSplit` is additive and `F_p`-linear. -/
theorem twistSplit_sum_smul {f n d : ℕ} (U V : Matrix (Fin n) (Fin d) L) {ι : Type*}
    (s : Finset ι) (t : ι → ZMod p) (M : ι → Matrix (Fin d) (Fin d) (ZMod p)) (j : Fin f) :
    twistSplit (p := p) f U V (∑ g ∈ s, t g • M g) j =
      ∑ g ∈ s, cL (p := p) (L := L) (t g) • twistSplit (p := p) f U V (M g) j := by
  simp only [twistSplit]
  have hmap : (∑ g ∈ s, t g • M g).map (cL (p := p) (L := L)) =
      ∑ g ∈ s, cL (p := p) (L := L) (t g) • (M g).map cL := by
    ext a b
    simp [Matrix.sum_apply, map_sum]
  rw [hmap, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype L] in
theorem frM_smul {m : ℕ} (l : ℕ) (a : L) (M : Matrix (Fin m) (Fin m) L) :
    (a • M).map (fr (p := p) l) = fr (p := p) l a • M.map (fr l) := by
  ext x y
  simp [map_mul]

omit [Fintype L] in
theorem frM_sum_smul {m : ℕ} {ι : Type*} (l : ℕ) (s : Finset ι) (a : ι → L)
    (M : ι → Matrix (Fin m) (Fin m) L) :
    (∑ g ∈ s, a g • M g).map (fr (p := p) l) = ∑ g ∈ s, fr (p := p) l (a g) • (M g).map (fr l) := by
  ext x y
  simp [Matrix.sum_apply, map_sum]

/-- **The descent** (`family:binary-images`). With `t_g = Tr(λ c_g)`, the element `Σ_g t_g g` of
`F_p[G]` acts on `Mat(d, F_p)` (by `X ↦ B₁(g) X B₂(g)ᵀ`) as `ε`, when `c` acts as `ε` on every
twisted product `X ↦ A₁(g)^{[i]} X (A₂(g)^{[j]})ᵀ`. -/
theorem trace_descent [Algebra (ZMod p) L] {f n d : ℕ} (hf : Fintype.card L = p ^ f) {G : Type*}
    {U V : Matrix (Fin n) (Fin d) L} (hU : CoordBij (p := p) U) (hV : CoordBij (p := p) V)
    (B₁ B₂ : G → Matrix (Fin d) (Fin d) (ZMod p)) (A₁ A₂ : G → Matrix (Fin n) (Fin n) L)
    (h₁ : ∀ g, U * (B₁ g).map cL = A₁ g * U) (h₂ : ∀ g, V * (B₂ g).map cL = A₂ g * V)
    (s : Finset G) (c : G → L) (ε : ZMod p)
    (hc : ∀ i j : ℕ, ∀ Y : Matrix (Fin n) (Fin n) L,
      ∑ g ∈ s, c g • ((A₁ g).map (fr (p := p) i) * Y * ((A₂ g).map (fr (p := p) j))ᵀ) =
        cL (p := p) (L := L) ε • Y)
    (μ : L) (hμ : Algebra.trace (ZMod p) L μ = 1) (X : Matrix (Fin d) (Fin d) (ZMod p)) :
    ∑ g ∈ s, Algebra.trace (ZMod p) L (μ * c g) • (B₁ g * X * (B₂ g)ᵀ) = ε • X := by
  apply twistSplit_injective (f := f) hf hU hV
  funext j
  rw [twistSplit_sum_smul]
  have hX : twistSplit (p := p) f U V (ε • X) j = cL (p := p) (L := L) ε •
      twistSplit (p := p) f U V X j := by
    have := twistSplit_sum_smul (p := p) (L := L) (f := f) U V {()} (fun _ => ε) (fun _ => X) j
    simpa using this
  rw [hX]
  set Y := twistSplit (p := p) f U V X j
  have heq : ∀ g, twistSplit (p := p) f U V (B₁ g * X * (B₂ g)ᵀ) j =
      A₁ g * Y * ((A₂ g).map (fr (p := p) j))ᵀ := fun g =>
    twistSplit_equivariant f (h₁ g) (h₂ g) X j
  simp only [heq, cL_trace hf, Finset.sum_smul]
  rw [Finset.sum_comm]
  -- each Frobenius power contributes `λ^{p^l} ε Y`
  have hl : ∀ l ∈ Finset.range f, ∑ g ∈ s, fr (p := p) l (μ * c g) •
      (A₁ g * Y * ((A₂ g).map (fr (p := p) j))ᵀ) =
      fr (p := p) l μ • (cL (p := p) (L := L) ε • Y) := by
    intro l hl
    have hlf : l < f := Finset.mem_range.1 hl
    -- untwist by `Fr^{f - l}`
    have key := hc (f - l) (j + (f - l)) (Y.map (fr (p := p) (f - l)))
    have key' := congrArg (fun M => M.map (fr (p := p) l)) key
    have e1 : l + (f - l) = f * 1 := by omega
    have e2 : l + (j + (f - l)) = j + f * 1 := by omega
    have hA : ∀ (A : Matrix (Fin n) (Fin n) L) (r : ℕ), A.map (fr (p := p) (r + f * 1)) =
        A.map (fr (p := p) r) := by
      intro A r
      ext a b
      simp only [map_apply]
      rw [← fr_add, fr_period hf]
    have hA0 : ∀ A : Matrix (Fin n) (Fin n) L, A.map (fr (p := p) (f * 1)) = A := by
      intro A
      ext a b
      simp only [map_apply, fr_period hf]
    have hcε : fr (p := p) l (cL (p := p) (L := L) ε) = cL ε := by
      rw [fr_apply, ← map_pow, ZMod.pow_card_pow]
    simp only [frM_sum_smul, frM_smul, Matrix.map_mul, Matrix.transpose_map, frM_frM, e1, e2,
      hA, hA0, hcε] at key'
    rw [← key', Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, smul_smul]
  rw [Finset.sum_congr rfl hl, ← Finset.sum_smul, ← cL_trace hf, hμ, map_one, one_smul]

end GroupIso.W20CogenSL
