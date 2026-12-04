import GroupIso.Classical.CharTwo.Density
import GroupIso.Classical.CharTwo.P6bC2Img.SqEnvFp
import GroupIso.Classical.CharTwo.P6bC2Img.OrthInj
import GroupIso.Classical.CharTwo.W4ImgR.Twist
import GroupIso.Classical.CharTwo.W5OrthImg.Field

/-!
# Characteristic two (Appendix C.4): part OrthImage

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

Status of `family:orthogonal-image`: proved. The containment
`envAlg_subset_orthAlg`, the block calculations `orthAlg_subset_envAlg_odd`,
`orthAlg_subset_envAlg_even` (wave 5, key `OrthImg`, both from `W5OrthImg.orthAlg_subset_envAlg`,
helpers in `GroupIso/Classical/CharTwo/W5OrthImg/`), the injective models `orthInjModels_spec`,
`orthogonal_envFp` and the twist hypothesis `P6bC2Img.orthogonal_sqTwistNoCommon` (from
`Cited.steinberg_eqTwist_disjoint`; helpers in `GroupIso/Classical/CharTwo/W4ImgR/`).
-/

namespace GroupIso.Classical

open Matrix

/-! ## `family:orthogonal-image`: containment, block calculation, injectives -/
section OrthImage

variable {K : Type} [Field K] {n : ℕ}

theorem polPair_add_left (J Y Y' Z : Matrix (Fin n) (Fin n) K) :
    polPair J (Y + Y') Z = polPair J Y Z + polPair J Y' Z := by
  simp only [polPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem polPair_add_right (J Y Z Z' : Matrix (Fin n) (Fin n) K) :
    polPair J Y (Z + Z') = polPair J Y Z + polPair J Y Z' := by
  simp only [polPair, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem polPair_smul_left (J Y Z : Matrix (Fin n) (Fin n) K) (c : K) :
    polPair J (c • Y) Z = c * polPair J Y Z := by
  simp only [polPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem polPair_smul_right (J Y Z : Matrix (Fin n) (Fin n) K) (c : K) :
    polPair J Y (c • Z) = c * polPair J Y Z := by
  simp only [polPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨Y, Z⟩ = Σ_{a,b} Y_ab (J Z Jᵀ)_ab`. -/
theorem polPair_eq (J Y Z : Matrix (Fin n) (Fin n) K) :
    polPair J Y Z = ∑ a, ∑ b, Y a b * (J * Z * Jᵀ) a b := by
  simp only [polPair, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_mul_eq_trace (P M : Matrix (Fin n) (Fin n) K) :
    ∑ a, ∑ b, P a b * M a b = Matrix.trace (Pᵀ * M) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem sum_mul_conj (A Y M : Matrix (Fin n) (Fin n) K) :
    ∑ a, ∑ b, (A * Y * Aᵀ) a b * M a b = ∑ a, ∑ b, Y a b * (Aᵀ * M * A) a b := by
  rw [sum_mul_eq_trace, sum_mul_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The tensor-square action of an isometry is adjoint to that of its inverse for the tensor polar
pairing: `⟨g Y gᵀ, Z⟩ = ⟨Y, g⁻¹ Z g⁻ᵀ⟩`. -/
theorem polPair_conj (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K} (hg : g ∈ oG Q)
    (Y Z : Matrix (Fin n) (Fin n) K) :
    polPair (polarMat Q) ((g : Matrix (Fin n) (Fin n) K) * Y * (g : Matrix (Fin n) (Fin n) K)ᵀ) Z =
      polPair (polarMat Q) Y (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Z *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) := by
  set J := polarMat Q
  set G := (g : Matrix (Fin n) (Fin n) K)
  set Gi := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hG : Gᵀ * J * G = J := oG_gram Q hg
  have h1 : G * Gi = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hJt : Jᵀ = J := polarMat_transpose Q
  rw [polPair_eq, polPair_eq, sum_mul_conj]
  -- `Gᵀ (J Z Jᵀ) G = J (G⁻¹ Z G⁻ᵀ) Jᵀ`
  have e1 : Gᵀ * J = J * Gi := by
    calc Gᵀ * J = Gᵀ * J * (G * Gi) := by rw [h1, Matrix.mul_one]
      _ = J * Gi := by rw [← Matrix.mul_assoc, hG]
  have e2 : Jᵀ * G = Giᵀ * Jᵀ := by
    rw [← Matrix.transpose_transpose (Jᵀ * G), Matrix.transpose_mul, Matrix.transpose_transpose,
      hJt, e1, Matrix.transpose_mul, hJt]
  have key : Gᵀ * (J * Z * Jᵀ) * G = J * (Gi * Z * Giᵀ) * Jᵀ :=
    calc Gᵀ * (J * Z * Jᵀ) * G = (Gᵀ * J) * Z * (Jᵀ * G) := by simp only [Matrix.mul_assoc]
      _ = J * (Gi * Z * Giᵀ) * Jᵀ := by rw [e1, e2]; simp only [Matrix.mul_assoc]
  rw [key]

/-- **Containment** in `family:orthogonal-image` ("Containment follows from
Lemma `family:dickson` and self-duality"): the defining-field enveloping algebra of `Ω(Q)` on `T`
lies in `𝓑` (`orthAlg`). -/
theorem envAlg_subset_orthAlg [Fintype K] [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) ⊆ orthAlg Q := by
  set J := polarMat Q
  set X := qRepX Q
  have hJt : Jᵀ = J := polarMat_transpose Q
  -- the Dickson coefficient vanishes on `Ω(Q)`
  have hdick : ∀ g ∈ omegaG Q, (g : Matrix (Fin n) (Fin n) K) * X * (g : Matrix (Fin n) (Fin n) K)ᵀ
      - X ∈ ellKer J := by
    intro g hg
    have hgO : g ∈ oG Q := ClForm.derived_le_full (.orthogonal Q) hg
    obtain ⟨hA, hl⟩ := family_dickson Q hV hS g hgO
    have hev : Even (1 - (g : Matrix (Fin n) (Fin n) K)).rank := by
      have : g ∈ dicksonKer Q := by
        rw [← GroupIso.Cited.taylor92_omega_two Q hV hS]; exact hg
      exact this.2
    refine ⟨hA, ?_⟩
    change ellMat J _ = 0
    rw [hl]; simp [hev]
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have hgO : (g : GL (Fin n) K) ∈ oG Q := ClForm.derived_le_full (.orthogonal Q) g.2
    have e : ∀ Y, sqRep (omegaG Q) g Y = ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := fun _ => rfl
    refine ⟨?_, 1, sqRep (omegaG Q) g⁻¹, ?_, ?_, ?_, ?_⟩
    · rintro s (rfl | rfl)
      · refine LinearMap.ext fun Y => ?_
        change sqRep (omegaG Q) g (sqX Y) = sqX (sqRep (omegaG Q) g Y)
        rw [e, e]
        change _ * (Y + Yᵀ) * _ = _ + (_)ᵀ
        simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      · refine LinearMap.ext fun Y => ?_
        change sqRep (omegaG Q) g (ellMat J (sqX (Y)) • omegaMat J) =
          ellMat J (sqX (sqRep (omegaG Q) g Y)) • omegaMat J
        have hc : sqX (sqRep (omegaG Q) g Y) = sqRep (omegaG Q) g (sqX Y) := by
          rw [e, e]
          change _ + (_)ᵀ = _ * (Y + Yᵀ) * _
          simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        rw [map_smul, hc, e, e, ellMat_conj Q hgO (LinearMap.mem_range_self sqX Y)]
        congr 1
        exact oG_inv_gram Q hV hgO
    · rw [one_smul, e]; exact oG_inv_gram Q hV hgO
    · intro Y Z
      rw [e]
      exact polPair_conj Q hgO Y Z
    · rw [one_smul, e]; exact hdick _ g.2
    · rw [one_smul]
      exact hdick _ (g⁻¹).2
  | zero =>
    refine ⟨Submodule.zero_mem _, 0, 0, by simp, fun Y Z => ?_, by simp, by simp⟩
    simp [polPair]
  | add x y _ _ hx hy =>
    obtain ⟨hxc, c, x', hxω, hxadj, hxX, hx'X⟩ := hx
    obtain ⟨hyc, d, y', hyω, hyadj, hyX, hy'X⟩ := hy
    refine ⟨Submodule.add_mem _ hxc hyc, c + d, x' + y', ?_, fun Y Z => ?_, ?_, ?_⟩
    · rw [LinearMap.add_apply, hxω, hyω, add_smul]
    · rw [LinearMap.add_apply, LinearMap.add_apply, polPair_add_left, polPair_add_right,
        hxadj, hyadj]
    · have : (x + y) X - (c + d) • X = (x X - c • X) + (y X - d • X) := by
        rw [LinearMap.add_apply, add_smul]; abel
      rw [this]; exact Submodule.add_mem _ hxX hyX
    · have : (x' + y') X - (c + d) • X = (x' X - c • X) + (y' X - d • X) := by
        rw [LinearMap.add_apply, add_smul]; abel
      rw [this]; exact Submodule.add_mem _ hx'X hy'X
  | smul r x _ hx =>
    obtain ⟨hxc, c, x', hxω, hxadj, hxX, hx'X⟩ := hx
    refine ⟨Submodule.smul_mem _ r hxc, r * c, r • x', ?_, fun Y Z => ?_, ?_, ?_⟩
    · rw [LinearMap.smul_apply, hxω, smul_smul]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, polPair_smul_left, polPair_smul_right, hxadj]
    · have : (r • x) X - (r * c) • X = r • (x X - c • X) := by
        rw [LinearMap.smul_apply, smul_sub, smul_smul]
      rw [this]; exact Submodule.smul_mem _ r hxX
    · have : (r • x') X - (r * c) • X = r • (x' X - c • X) := by
        rw [LinearMap.smul_apply, smul_sub, smul_smul]
      rw [this]; exact Submodule.smul_mem _ r hx'X

end OrthImage

/-- **The block calculation, odd `m`** (`family:orthogonal-image`). For `n = 2m` with `m` odd, every
operator of `𝓑` (`orthAlg`) lies in the defining-field enveloping algebra of `Ω(Q)` on `T`.

In the paper's coordinates `H_t, W, K X, H_b, K ω` (`H = ker ℓ`, `W ≅ Γ/A ≅ V^{[1]}`), `𝓑` has the
diagonal `Mat(H) × Mat(W) × K` and the radical blocks `H_t → H_b`, `H_t → W`, `W → H_b`,
`H_t → K ω`, `K X → H_b`; the paper shows that the enveloping algebra has the full semisimple
diagonal and every radical block.

Proof (`W5OrthImg.orthAlg_subset_envAlg`, uniform in the parity of `m`; it does not use the
odd parity): every element of `𝓑` is `c · 1 + Σ s_{p,q} + Σ r_{p',q'}` with `p, q ∈ ω^⊥` and
`p', q' ∈ Γ ∩ X^⊥` (`W5OrthImg.mem_span_of_orthAlg`, the coordinate-free form of the block list).
After extension of scalars to `F = K̄`, the span `𝓔` of the finite group contains the tensor
squares of all Siegel transformations (the generation step of `family:orthogonal-density`), hence
the coefficients `L₁, L₂, L₄` of `t ↦ ρ(ρ_{c,t d})`; these give the seeds `r_{e eᵀ, e eᵀ} = L₄` and
`s_{e e₁ᵀ, e e₁ᵀ} ≡ L₂`, and the subspaces `{p : r_{p,q} ∈ 𝓔}`, `{p : s_{p,q} ∈ 𝓔}` are moved by
the `Lᵢ` onto `Γ ∩ X^⊥` and `ω^⊥` (`W5OrthImg.genR`, `W5OrthImg.genS`, with three orthogonal
hyperbolic pairs; this replaces the root argument for `H` and the paper's use of
`tensor:binary-cubic-invariants` for the radical blocks). Each term descends to `K`
(`W4SqR.mem_of_bcE_mem_span`). -/
theorem orthAlg_subset_envAlg_odd {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (hm : Odd (n / 2)) :
    orthAlg Q ⊆ (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) :=
  let _ := hm
  W5OrthImg.orthAlg_subset_envAlg Q hV hS

/-- **The block calculation, even `m`** (`family:orthogonal-image`). For `n = 2m` with `m` even, every
operator of `𝓑` (`orthAlg`) lies in the defining-field enveloping algebra of `Ω(Q)` on `T`.

In the paper's coordinates `H_t, W, K X, K Y, H_b, K ω, K a` (`H = ker ℓ / K ω`, `x Y = a`,
`ℓ(a) = 1`), `𝓑` has diagonal `Mat(h - 2, K) × Mat(n, K) × K` and the radical blocks listed at
`family:orthogonal-image`, generated by `a₁, a₃, b₁, b₂` and the `H ⇄ W` blocks (`R⁵ = 0`).

Proof: as for odd `m` (`W5OrthImg.orthAlg_subset_envAlg`, which does not depend on the parity);
the paper's arguments with `tensor:binary-cubic-invariants` and `family:orthogonal-h1` are replaced
by the generation lemmas `W5OrthImg.genR`, `W5OrthImg.genS` for the Siegel coefficients. -/
theorem orthAlg_subset_envAlg_even {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (hm : Even (n / 2)) :
    orthAlg Q ⊆ (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) :=
  let _ := hm
  W5OrthImg.orthAlg_subset_envAlg Q hV hS

/-- **The injective models** (`family:orthogonal-image`). Given that the enveloping algebra of `Ω(Q)` on
`T` is `𝓑`, the three quotients `I_H = T/Kω`, `I_W = T/(A + K X)` and `I_0` (`orthInjModels`) are
injective over it and indecomposable.

Proof, following the paper with explicit idempotents: each model is the dual `D(e 𝓑)` of the right
ideal of a primitive idempotent `e ∈ 𝓑` (equation `family:dual-right-evaluation`,
through a functional `μ`: `P6bC2Img.isAInjectiveK_of_functional`, `P6bC2Img.hsurj_of_faithful`),
where `e` is the projection onto a summand `C/(y)`, a trivial summand, and `C/(x + y)` (`m` odd)
or the four-dimensional summand `⟨X, Y, ω, a⟩` (`m` even); the socles `H`, `W`, `K` are simple
and essential, computed with the explicit elements `r_{u,v}`, `s_{u,v}` of `𝓑` and the
orthogonal complements for the tensor polar pairing (`P6bC2Img.hModel`, `P6bC2Img.wModel`,
`P6bC2Img.oddModel`, `P6bC2Img.evenModel`). -/
theorem orthInjModels_spec {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) = orthAlg Q) :
    ∀ NP ∈ orthInjModels Q, IsAInjectiveK (sqRep (omegaG Q)) (sqRep2 (omegaG Q)) NP.1 NP.2 ∧
      IsIndecK (sqRep2 (omegaG Q)) NP.1 NP.2 := by
  intro NP hNP
  simp only [orthInjModels, orthInjModelsJX, List.mem_cons, List.not_mem_nil, or_false] at hNP
  rcases hNP with rfl | rfl | rfl
  · exact P6bC2Img.hModel Q hV hS hB
  · exact P6bC2Img.wModel Q hV hS hB
  · by_cases he : Even (n / 2)
    · simp only [he, ite_true]
      exact P6bC2Img.evenModel Q hV hS he hB
    · simp only [he, ite_false]
      exact P6bC2Img.oddModel Q hV hS (Nat.not_even_iff_odd.1 he) hB

/-- **The twist hypothesis for the orthogonal tensor square** (`family:orthogonal-image`). Given that
the defining-field enveloping algebra of `Ω(Q)` on `T` is `𝓑` (`hB`), for `|K| = 2^e` and
`0 ≤ i < j < e`, the Frobenius twists `T^{[i]}`, `T^{[j]}` over `F = AlgebraicClosure K` share no
nontrivial simple subquotient: every isomorphism between a simple subquotient of
`T^{[i]} = V_{A_i} ⊗ V_{A_i}` and one of `T^{[j]}` (`A_r(g) = g^{[r]}` over `F`, in the tensor basis
`X ↦ A_r(g) X A_r(g)ᵀ`) is between trivial modules (`SqTwistNoCommon`). This is the twist
hypothesis of `family_augmentation_descent`, in the matrix form used for `family:sp-square`.

The paper's argument: the nontrivial composition factors of `T^{[r]}` are `L(2^r ω₂)` and
`L(2^{r+1} ω₁)` (indices modulo `e`), pairwise distinct by [SteinbergLectures, Thm 43]; over `K`
this is `Cited.steinberg_eqTwist_disjoint` (the orthogonal equal-twist products at `r = i` and
`r' = j` are not linked, `eqTwistLinked`). It passes to `F` because the composition factors
`H`, `W ≅ V^{[1]}`, `K` of `T` are absolutely simple: by `hB` the enveloping algebra induces the
full matrix algebra on each of them (the block coordinates of `family:orthogonal-image`), so every
simple subquotient of `T^{[r]}_F` is the base change of one over `K`, and an isomorphism of base
changes of absolutely simple modules descends to `K` (`Hom_F(S_F, S'_F) = Hom_K(S, S') ⊗ F`).

Proof (`W4ImgR.orth_sqTwistNoCommon`): the chains `0 < K ω < A < Γ < Γ + K X < T` (`m` odd) and
`0 < K ω < ker ℓ < Γ ∩ X^⊥ < Γ < Γ + K X < ω^⊥ < T` (`m` even) have steps on which `𝓑` induces
every rank-one map, through the explicit elements `r_{u,v}`, `s_{u,v}` (`W4ImgR.richChain_sqRep`);
they are carried to `T^{[i]}`, `T^{[j]}` by the Frobenius automorphism (`W4ImgR.richChain_twist`);
then base change, the Jordan–Hölder step and descent of isomorphisms
(`W4ImgR.noCommon_of_richChains`) reduce the claim to `Cited.steinberg_eqTwist_disjoint`. -/
theorem P6bC2Img.orthogonal_sqTwistNoCommon {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) = orthAlg Q)
    {e : ℕ} (hK : Fintype.card K = 2 ^ e) (i j : ℕ) (hij : i < j) (hje : j < e) :
    SqTwistNoCommon (AlgebraicClosure K) (omegaG Q) i j :=
  W4ImgR.orth_sqTwistNoCommon Q hV hS hB hK i j hij hje

/-- **The prime-field enveloping algebra** (`family:orthogonal-image`). Given that the enveloping
algebra of `Ω(Q)` on `T` is `𝓑`, the `F_2`-span of the tensor-square matrices of `Ω(Q)` is
`F_2 I + ker α`, `α` the scalar on `K ω`.

Proof (`family:orthogonal-image`): `family_augmentation_descent` applied to the Kronecker
square `sqHom (omegaG Q)` over `AlgebraicClosure K`, with the fixed vector `ω` (`oG_inv_gram`,
`omegaMat_ne_zero`), perfectness of `Ω(Q)` (`Cited.steinberg81_derived_perfect_centralExt_split`),
and the twist hypothesis `P6bC2Img.orthogonal_sqTwistNoCommon` (through `sqHom_twist_noCommon`);
the conclusion is transported back to `T` by `P6bC2Img.envFp_sqRep_transport`. -/
theorem orthogonal_envFp {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K (Matrix (Fin n) (Fin n) K))) = orthAlg Q) :
    envFp (sqRep (omegaG Q)) = AddSubgroup.zmultiples 1 ⊔
      (envAlg (sqRep (omegaG Q)) ⊓
        LinearMap.ker (LinearMap.applyₗ (R := K) (omegaMat (polarMat Q)))).toAddSubgroup := by
  obtain ⟨e, -, he⟩ := FiniteField.card K 2
  have hn : 0 < n := by have := hS.1; omega
  have hperf : ⁅(⊤ : Subgroup (omegaG Q)), (⊤ : Subgroup (omegaG Q))⁆ = ⊤ :=
    (Cited.steinberg81_derived_perfect_centralExt_split (ClForm.orthogonal Q) hV (Or.inl hS)).1
  have hfix : ∀ g : omegaG Q,
      sqRep (omegaG Q) g (omegaMat (polarMat Q)) = omegaMat (polarMat Q) := fun g =>
    oG_inv_gram Q hV (ClForm.derived_le_full (.orthogonal Q) g.2)
  have hdesc := family_augmentation_descent (F := AlgebraicClosure K) he hperf
    (sqHom (omegaG Q))
    (fun i j hij hje => sqHom_twist_noCommon (omegaG Q) i j
      (P6bC2Img.orthogonal_sqTwistNoCommon Q hV hS hB he i j hij hje))
    (matVecEquiv (omegaMat (polarMat Q)))
    ((LinearEquiv.map_ne_zero_iff _).2 (omegaMat_ne_zero Q hV hn))
    (fun g => by rw [← sqHom_equivariant, hfix])
  exact P6bC2Img.envFp_sqRep_transport (omegaG Q) (omegaMat (polarMat Q)) hdesc.1

/-- **`family:orthogonal-image`**, `p = 2`, stable range. The defining-field
enveloping algebra of `Ω(V, Q)` on `T` is exactly `𝓑` (`orthAlg`); its injectives are
`I_H = T/Kω`, `I_W = T/(A + K X)` and `I_0` (`orthInjModels`), each injective over the enveloping
algebra and indecomposable; and the prime-field enveloping algebra is `F_2 I + ker α`.

Proof (`family:orthogonal-image`): the containment in `𝓑` is `envAlg_subset_orthAlg` (from
`family:dickson` and the self-duality `polPair_conj`); the reverse inclusion is the block
calculation (`orthAlg_subset_envAlg_odd`, `orthAlg_subset_envAlg_even`); the injective models are
`orthInjModels_spec`; the prime-field algebra is `orthogonal_envFp` (through
`family_augmentation_descent` and the twist hypothesis `P6bC2Img.orthogonal_sqTwistNoCommon`).
That every indecomposable injective module over `𝓑` is isomorphic to one of the three models, and
that the three are pairwise non-isomorphic, is `family_orthogonal_image_types`
(`F1ClInj/OrthTypes.lean`). -/
theorem family_orthogonal_image {K : Type} [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) :
    let ρ := sqRep (omegaG Q)
    (envAlg ρ : Set (Module.End K (Matrix (Fin n) (Fin n) K))) = orthAlg Q ∧
    (∀ NP ∈ orthInjModels Q, IsAInjectiveK ρ (sqRep2 (omegaG Q)) NP.1 NP.2 ∧
      IsIndecK (sqRep2 (omegaG Q)) NP.1 NP.2) ∧
    envFp ρ = AddSubgroup.zmultiples 1 ⊔
      (envAlg ρ ⊓ LinearMap.ker (LinearMap.applyₗ (R := K) (omegaMat (polarMat Q)))).toAddSubgroup := by
  intro ρ
  have hB : (envAlg ρ : Set (Module.End K (Matrix (Fin n) (Fin n) K))) = orthAlg Q :=
    Set.Subset.antisymm (envAlg_subset_orthAlg Q hV hS)
      ((Nat.even_or_odd (n / 2)).elim (orthAlg_subset_envAlg_even Q hV hS)
        (orthAlg_subset_envAlg_odd Q hV hS))
  exact ⟨hB, orthInjModels_spec Q hV hS hB, orthogonal_envFp Q hV hS hB⟩

/-- **`family:orthogonal-projection`**. The equivariant maps into one or two
copies of `I_H = T/Kω`: `I_H → I_H` the identity; `I_W → I_H`, `[Y] ↦ x Y + Kω`; `I_0 → I_H`,
`[Y] ↦ x Y + Kω` (`m` odd); `I_0 → I_H²`, `[(Y, Z)] ↦ (x Y + Kω, Z + Kω)` (`m` even). They are
well defined (denominators go into denominators), equivariant (`x` commutes with the action), and
their kernels are `Γ/A ≅ V^{[1]}` (of dimension `n`) for `I_W` and a scalar line for `I_0`: the
preimage of `Kω` under `x` is `Γ + K X`, and the stated dimension counts hold. The identification
of the second kernel with `V^{[1]}` and the triviality of the scalar lines are
`family_orthogonal_projection_twisted` and `family_orthogonal_projection_trivial`
(`F1ClInj/OrthProj.lean`); the clause "these maps kill the full scalar socle" is
`family_orthogonal_projection_socle` (`F1ClInj/OrthTypes.lean`). -/
theorem family_orthogonal_projection {K : Type} [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    let J := polarMat Q
    let X := qRepX Q
    let ω := omegaMat J
    (∀ g : omegaG Q, ∀ Y, sqX (sqRep (omegaG Q) g Y) = sqRep (omegaG Q) g (sqX Y)) ∧
    (altSub ⊔ K ∙ X).map sqX ≤ K ∙ ω ∧
    (Submodule.comap sqX (K ∙ ω) = symSub ⊔ K ∙ X) ∧
    Module.finrank K ↥(symSub ⊔ K ∙ X) = Module.finrank K ↥(altSub ⊔ K ∙ X) + n ∧
    (Odd (n / 2) → ((symSub ⊓ LinearMap.ker (fQ J X)) ⊔ K ∙ X).map sqX ≤ K ∙ ω ∧
      Module.finrank K ↥(symSub ⊔ K ∙ X) =
        Module.finrank K ↥((symSub ⊓ LinearMap.ker (fQ J X)) ⊔ K ∙ X) + 1) ∧
    (Even (n / 2) → ∀ NP ∈ orthInjModels Q, NP = (orthInjModels Q)[2]! →
      NP.2.map (sqX.prodMap LinearMap.id) ≤ (K ∙ ω).prod (K ∙ ω) ∧
      Module.finrank K ↥((symSub ⊔ K ∙ X).prod (K ∙ ω)) = Module.finrank K NP.2 + 1) := by
  intro J X ω
  have hn : 0 < n := by have := hS.1; omega
  have hxX : sqX X = ω := sqX_qRepX Q hV
  have hω0 : ω ≠ 0 := omegaMat_ne_zero Q hV hn
  have hXΓ : X ∉ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := fun h =>
    hω0 (by rw [← hxX]; exact h)
  have hXA : X ∉ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := fun h =>
    hXΓ (altSub_le_symSub h)
  have hΓ0 : ∀ Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), sqX Y = 0 := fun Y h => h
  -- `K ∙ X` maps into `K ∙ ω`
  have hKX : (K ∙ X) ≤ (K ∙ ω).comap sqX := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, hxX]
    exact Submodule.mem_span_singleton_self ω
  have hΓle : (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ (K ∙ ω).comap sqX :=
    fun Y h => by rw [Submodule.mem_comap, hΓ0 Y h]; exact Submodule.zero_mem _
  have hdimΓX := finrank_sup_span_singleton hXΓ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g Y
    have e : ∀ Z, sqRep (omegaG Q) g Z = ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Z *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := fun Z => rfl
    rw [e, e]
    change _ + (_)ᵀ = _ * (Y + Yᵀ) * _
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  · rw [Submodule.map_le_iff_le_comap]
    exact sup_le (altSub_le_symSub.trans hΓle) hKX
  · ext Y
    simp only [Submodule.mem_comap, Submodule.mem_span_singleton, Submodule.mem_sup]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨Y - c • X, ?_, c • X, ⟨c, rfl⟩, sub_add_cancel _ _⟩
      change sqX (Y - c • X) = 0
      rw [map_sub, map_smul, hxX, hc, sub_self]
    · rintro ⟨y, hy, z, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, by rw [map_add, map_smul, hxX, hΓ0 y hy, zero_add]⟩
  · rw [hdimΓX, finrank_sup_span_singleton hXA, finrank_symSub]
    ring
  · intro _
    refine ⟨?_, ?_⟩
    · rw [Submodule.map_le_iff_le_comap]
      exact sup_le (inf_le_left.trans hΓle) hKX
    · rw [hdimΓX, finrank_sup_span_singleton (fun h => hXΓ (Submodule.mem_inf.1 h).1)]
      -- `f_Q` is nonzero on `Γ`
      obtain ⟨v, hv⟩ := exists_quad_ne_zero Q hV hn
      have hvv : vecMulVec v v ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
        change vecMulVec v v + (vecMulVec v v)ᵀ = 0
        rw [Matrix.transpose_vecMulVec]
        ext i j
        simp only [Matrix.add_apply, Matrix.zero_apply]
        exact CharTwo.add_self_eq_zero _
      have hfv : fQ J X (vecMulVec v v) = Q v := fQ_vecMulVec Q hV v
      let fΓ := (fQ J X).comp (symSub : Submodule K (Matrix (Fin n) (Fin n) K)).subtype
      have hrange : LinearMap.range fΓ = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨(c / Q v) • ⟨vecMulVec v v, hvv⟩, ?_⟩
        simp only [fΓ, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, hfv, smul_eq_mul]
        field_simp
      have hker : LinearMap.ker fΓ =
          (symSub ⊓ LinearMap.ker (fQ J X)).comap
            (symSub : Submodule K (Matrix (Fin n) (Fin n) K)).subtype := by
        ext ⟨Y, hY⟩
        simp [fΓ]
      have := LinearMap.finrank_range_add_finrank_ker fΓ
      rw [hrange, finrank_top, Module.finrank_self, hker,
        (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at this
      omega
  · intro he NP _ hNP
    have hNP2 : NP.2 = (Submodule.prod symSub (⊤ : Submodule K K)).map
        (LinearMap.prod ((LinearMap.fst K _ K) + (LinearMap.toSpanSingleton K _ X).comp
            (LinearMap.snd K _ K))
          ((LinearMap.toSpanSingleton K _ ω).comp ((fQ J X).comp (LinearMap.fst K _ K)))) := by
      subst hNP
      simp [orthInjModels, orthInjModelsJX, he, X, ω, J]
    set L := LinearMap.prod ((LinearMap.fst K (Matrix (Fin n) (Fin n) K) K) +
        (LinearMap.toSpanSingleton K _ X).comp (LinearMap.snd K _ K))
      ((LinearMap.toSpanSingleton K _ ω).comp ((fQ J X).comp (LinearMap.fst K _ K))) with hL
    refine ⟨?_, ?_⟩
    · rw [hNP2]
      rintro _ ⟨_, ⟨⟨s, c⟩, hsc, rfl⟩, rfl⟩
      have hs : s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := (Submodule.mem_prod.1 hsc).1
      have hLsc : L (s, c) = (s + c • X, fQ J X s • ω) := rfl
      rw [LinearMap.prodMap_apply, hLsc]
      refine Submodule.mem_prod.2 ⟨?_, ?_⟩
      · change sqX (s + c • X) ∈ _
        rw [map_add, map_smul, hxX, hΓ0 s hs, zero_add]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    · have hinj : Function.Injective (L.domRestrict (Submodule.prod symSub (⊤ : Submodule K K))) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨⟨s, c⟩, hsc⟩ h
        have hs : s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := (Submodule.mem_prod.1 hsc).1
        rw [LinearMap.mem_ker] at h
        have h1 : s + c • X = 0 := congrArg (fun z => (z : Matrix (Fin n) (Fin n) K × _).1) h
        have hc : c = 0 := by
          have := congrArg sqX h1
          rw [map_add, map_smul, hxX, hΓ0 s hs, zero_add, map_zero] at this
          exact (smul_eq_zero.1 this).resolve_right hω0
        subst hc
        rw [zero_smul, add_zero] at h1
        subst h1
        rfl
      have := LinearMap.finrank_range_of_inj hinj
      rw [LinearMap.range_domRestrict, ← hNP2, finrank_subProd, finrank_top,
        Module.finrank_self] at this
      rw [finrank_subProd, hdimΓX, finrank_span_singleton hω0, this]

/-- An orthogonal injective summand `I_W` or `I_0` (`family:orthogonal-image`) of a natural, dual or
twisted natural module of an orthogonal factor `i`, with action `M(g)`; `J` and `X` are the polar
Gram matrix and the representative of the quadratic class of the module (`M(g)ᵀ J M(g) = J`,
`x X = ω`, and `M(g) X M(g)ᵀ - X ∈ A`). -/
structure OrthSummand {p t : ℕ} [Fact p.Prime] (F : Fin t → ClFactor p) where
  i : Fin t
  r : ℕ
  dual : Bool
  /-- `false`: `I_W`; `true`: `I_0`. -/
  isI0 : Bool
  J : Matrix (Fin (F i).n) (Fin (F i).n) (F i).K
  X : Matrix (Fin (F i).n) (Fin (F i).n) (F i).K
  orth : (F i).form.IsOrthogonal
  formOK : Jᵀ = J ∧ (∀ x, J x x = 0) ∧ IsUnit J.det ∧ sqX X = omegaMat J ∧
    ∀ g, let M := ((twistDualHom p (F i).n r dual (ClProd.nat F i g) : GL (Fin (F i).n) (F i).K) :
      Matrix (Fin (F i).n) (Fin (F i).n) (F i).K)
    Mᵀ * J * M = J ∧ M * X * Mᵀ - X ∈ (altSub : Submodule (F i).K _)

end GroupIso.Classical
