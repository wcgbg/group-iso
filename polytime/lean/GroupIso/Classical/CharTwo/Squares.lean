import GroupIso.Classical.CharTwo.Adjoint
import GroupIso.Classical.P6bC2Sq.Scalars
import GroupIso.Classical.P6bC2Sq.GLBinary
import GroupIso.Classical.P6bC2Sq.InjGL
import GroupIso.Classical.P6bC2Sq.SpGen
import GroupIso.Classical.P6bC2Sq.InjSpD
import GroupIso.Classical.P6bC2Sq.SpEnv
import GroupIso.Classical.W4SqR.SpSquare
import GroupIso.Classical.W4SqR.SuSquare

/-!
# Characteristic two (Appendix C.4): part Squares

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.
-/

namespace GroupIso.Classical

open Matrix

/-! ## General linear, symplectic and unitary tensor squares -/

section Squares

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

omit [Fintype K] in
/-- `Γ/A ≅ V^{[1]}` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:gl-square`): the diagonal `X ↦ (X_ii)_i` maps the
symmetric matrices `Γ` onto `K^n` with kernel `A`, intertwining `X ↦ g X gᵀ` with the
Frobenius-twisted natural action `v ↦ g^{[1]} v`. -/
theorem gammaModA_equiv (g : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) (hX : Xᵀ = X) :
    (fun i => ((g : Matrix (Fin n) (Fin n) K) * X * (g : Matrix (Fin n) (Fin n) K)ᵀ) i i) =
      ((g : Matrix (Fin n) (Fin n) K).map (· ^ 2)).mulVec (fun i => X i i) := by
  funext i
  have hXs : ∀ a b, X b a = X a b := fun a b => by
    have := congrFun (congrFun hX a) b
    simpa [Matrix.transpose_apply] using this
  set M := (g : Matrix (Fin n) (Fin n) K) with hM
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Finset.sum_mul]
  -- split the double sum into the two triangles and the diagonal
  have key : ∀ a b : Fin n, M i a * X a b * M i b =
      (if a < b then M i a * X a b * M i b else 0) +
        (if b < a then M i b * X b a * M i a else 0) +
        (if a = b then M i a ^ 2 * X a a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.2 h.le, h.ne]
    · simp; ring
    · simp [h, not_lt.2 h.le, h.ne', hXs a b]; ring
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key a b]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b < a then M i b * X b a * M i a else 0),
    CharTwo.add_self_eq_zero, zero_add]
  simp

omit [Fintype K] [CharP K 2] in
/-- The tensor square `X ↦ g X gᵀ` is the matrix-pair module `V ⊗ V` of `SteinbergLectures.lean`. -/
theorem sqRep_eq_matPairRep (G : Subgroup (GL (Fin n) K)) :
    sqRep G = Cited.matPairRep G.subtype G.subtype := rfl

omit [Fintype K] [CharP K 2] in
/-- `End_{K[x]}(T)` is the commutant of the swap `τ`, since `x = 1 + τ`. -/
theorem mem_commutant_sqX_iff (a : Module.End K (Matrix (Fin n) (Fin n) K)) :
    a ∈ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) ↔
      a * Cited.transposeEnd = Cited.transposeEnd * a := by
  have hx : (sqX : Module.End K (Matrix (Fin n) (Fin n) K)) = 1 + Cited.transposeEnd := by
    ext X : 1; rfl
  show (∀ s ∈ ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))), a * s = s * a) ↔ _
  simp only [Set.mem_singleton_iff, forall_eq, hx, mul_add, add_mul, mul_one, one_mul,
    add_right_inj]

omit [Fintype K] [CharP K 2] in
/-- Every `g ⊗ g` commutes with `x`, so the enveloping algebra lies in `End_{K[x]}(T)`. -/
theorem envAlg_sqRep_le_commutant (G : Subgroup (GL (Fin n) K)) :
    envAlg (sqRep G) ≤ commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
  rw [envAlg, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  show ∀ s ∈ ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))), sqRep G g * s = s * sqRep G g
  rintro s rfl
  ext X : 1
  show ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (X + Xᵀ) *
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
    ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ +
      (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ)ᵀ
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype K] [CharP K 2] in
/-- Degree-two Schur–Weyl duality for `|K| > 2` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:gl-square`): for `GL_n(K)` and
`SL_n(K)` the enveloping algebra on `T` is `End_{K[x]}(T)`, by `Cited.bensonDoty09_schurWeyl_two`. -/
theorem envAlg_sqRep_eq_commutant_of_large (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    (G : Subgroup (GL (Fin n) K)) (hG : G = ⊤ ∨ G = slG K n) :
    envAlg (sqRep G) = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
  ext a
  rw [mem_commutant_sqX_iff, ← Cited.bensonDoty09_schurWeyl_two hK n G hG a]
  exact Iff.rfl

omit [Fintype K] in
/-- **The binary case of `family:gl-square`**: over `F_2` and for `n ≥ 3`, the
enveloping algebra of `GL_n(F_2)` on `T` is `End_{K[x]}(T)`.

Proof: the paper's argument in dual form. An operator commuting with `x` is `Σ c_{pq} E_p ⊗ E_q`
with `c` symmetric (the count `n²(n² + 1)/2` of `family:gl-square`), so it suffices that every
`E_p ⊗ E_q + E_q ⊗ E_p` (`p ≠ q`) and every `E_p ⊗ E_p` lies in the span of the `g ⊗ g`: the
first is the alternating sum of the squares of the invertible `P + s E_p + t E_q` (`family:gl-square`; `P = I` after permuting rows and columns), the second follows from `I, I + E_ij`
(`family:gl-square`); `GroupIso.Classical.P6bC2Sq.commutant_le_envAlg_gl`. The argument does
not use `|K| = 2`, so `hK` is not needed. -/
theorem gl_square_envAlg_binary (hK : ∀ a : K, a = 0 ∨ a = 1) (hn : 3 ≤ n) :
    envAlg (sqRep (⊤ : Subgroup (GL (Fin n) K))) =
      commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
  -- Neither `|K| = 2` nor the characteristic is needed.
  let _ := hK
  let _ := ‹CharP K 2›
  exact le_antisymm (envAlg_sqRep_le_commutant ⊤) (P6bC2Sq.commutant_le_envAlg_gl hn)

omit [Fintype K] in
/-- **The injective models of `End_{K[x]}(T)`** (`family:general-linear-symplectic-unitary-tensor-squares`): whenever a group acts on
`T = V ⊗ V` with enveloping algebra `End_{K[x]}(T)`, `n ≥ 3`, the modules `T` and `T/A = Sym² V`
are injective and indecomposable over it, with essential simple socles `A = Λ² V` and `Γ/A ≅ V^{[1]}`.

Proof (`GroupIso.Classical.P6bC2Sq.sqX_injective_models_aux`): `End_{K[x]}(T)` is the commutant of
the transpose, and contains `X ↦ φ(X) M + φ(Xᵀ) Mᵀ` for every functional `φ` and matrix `M`, and
`X ↦ ψ(X) S` for `ψ` vanishing on `A` and `S` symmetric. These give the socles directly (a nonzero
vector is moved onto every element of `A`, a vector outside `A` onto every element of `Γ`), hence
indecomposability. For injectivity, equation `family:dual-right-evaluation` is
applied to the idempotents onto the free summand spanned by `E₀₁` and onto the trivial summand
spanned by `E₀₀` (the primitive idempotents of the two diagonal components of `family:gl-square`):
their dual right ideals are `T` and `T/A`. -/
theorem sqX_injective_models {G : Type*} [Group G]
    (ρ : Representation K G (Matrix (Fin n) (Fin n) K)) (hn : 3 ≤ n)
    (hρ : envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K)))) :
    IsAInjectiveK ρ ρ ⊤ ⊥ ∧ IsAInjectiveK ρ ρ ⊤ altSub ∧
    IsIndecK ρ ⊤ ⊥ ∧ IsIndecK ρ ⊤ altSub ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X ≠ ⊥ →
      altSub ≤ X) ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → altSub < X →
      symSub ≤ X) :=
  P6bC2Sq.sqX_injective_models_aux ρ hn hρ

/-- **`family:gl-square`**, `p = 2`, `n ≥ 3`: the defining-field enveloping algebra
`Span_K{g ⊗ g : g ∈ GL(V)}` on `T = V ⊗ V` is `End_{K[x]}(T)`, the commutant of `x = 1 + τ`. Its
indecomposable injective types are `T` and `Sym² V = T/A`, with simple socles `Λ² V = A` and
`Γ/A ≅ V^{[1]}`: both are injective and indecomposable, with these essential simple socles (every
nonzero invariant subspace of `T` contains `A`, and every invariant subspace of `T` strictly above
`A` contains `Γ`).

Reduced to `gl_square_envAlg_binary` (`|K| = 2`) and `sqX_injective_models`; for `|K| > 2` the
enveloping algebra is `envAlg_sqRep_eq_commutant_of_large` ([BensonDoty09, Cor 4.4]). That `T` and
`T/A` are all the indecomposable injective types, and are distinct, is `family_gl_square_types`
(`F1ClInj/SquareTypes.lean`). -/
theorem family_gl_square (hn : 3 ≤ n) :
    let ρ := sqRep (⊤ : Subgroup (GL (Fin n) K))
    envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) ∧
    IsAInjectiveK ρ ρ ⊤ ⊥ ∧ IsAInjectiveK ρ ρ ⊤ altSub ∧
    IsIndecK ρ ⊤ ⊥ ∧ IsIndecK ρ ⊤ altSub ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X ≠ ⊥ →
      altSub ≤ X) ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, ρ g x ∈ X) → altSub < X →
      symSub ≤ X) := by
  intro ρ
  have henv : envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
    by_cases hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1
    · exact envAlg_sqRep_eq_commutant_of_large hK ⊤ (Or.inl rfl)
    · push Not at hK
      exact gl_square_envAlg_binary (fun a => (em (a = 0)).imp id (hK a)) hn
  exact ⟨henv, sqX_injective_models ρ hn henv⟩

omit [Fintype K] in
/-- The relations `x² = y² = xy = yx = 0` of `family:sp-square`, for a symmetric `J` (an alternating
form in characteristic 2). -/
theorem sp_square_relations (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = J) :
    sqX * sqX = (0 : Module.End K (Matrix (Fin n) (Fin n) K)) ∧ yOp J * yOp J = 0 ∧
      sqX * yOp J = 0 ∧ yOp J * sqX = 0 := by
  have h2 : ∀ a : K, a + a = 0 := fun a => CharTwo.add_self_eq_zero a
  have hxx : ∀ X : Matrix (Fin n) (Fin n) K, sqX (sqX X) = 0 := by
    intro X
    show (X + Xᵀ) + (X + Xᵀ)ᵀ = 0
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
    rw [show X i j + X j i + (X j i + X i j) = (X i j + X j i) + (X i j + X j i) by ring]
    exact h2 _
  have hω : sqX (omegaMat J) = 0 := by
    have hs : (omegaMat J)ᵀ = omegaMat J := by
      rw [omegaMat, Matrix.transpose_nonsing_inv, hJ]
    show omegaMat J + (omegaMat J)ᵀ = 0
    rw [hs]
    ext i j
    exact h2 _
  have hyx : ∀ X, yOp J (sqX X) = 0 := fun X => by simp [yOp, hxx X]
  have hyy : ∀ X, yOp J (yOp J X) = 0 := fun X => by simp [yOp, hω]
  have hxy : ∀ X, sqX (yOp J X) = 0 := fun X => by simp [yOp, hω]
  exact ⟨LinearMap.ext hxx, LinearMap.ext hyy, LinearMap.ext hxy, LinearMap.ext hyx⟩

/-- The conclusion of `Cited.steinberg_leviSquare_disjoint` for a Levi `G ≤ GL_m(K)` and the twist
`c`: with `E = K^m` and `F = (E^{[c]})^*`, `E` and `F` are composition-disjoint, and so are the three
tensor-square components `E ⊗ E`, `E ⊗ F`, `F ⊗ F`. -/
def LeviSquareDisjoint (K : Type) [Field K] [CharP K 2] (m c : ℕ) (G : Subgroup (GL (Fin m) K)) :
    Prop :=
  CompDisjoint (matRep G.subtype) ⊤ (matRep ((twistDualHom 2 m c true).comp G.subtype)) ⊤ ∧
    CompDisjoint (Cited.matPairRep G.subtype G.subtype) ⊤
      (Cited.matPairRep G.subtype ((twistDualHom 2 m c true).comp G.subtype)) ⊤ ∧
    CompDisjoint (Cited.matPairRep G.subtype G.subtype) ⊤
      (Cited.matPairRep ((twistDualHom 2 m c true).comp G.subtype)
        ((twistDualHom 2 m c true).comp G.subtype)) ⊤ ∧
    CompDisjoint (Cited.matPairRep G.subtype ((twistDualHom 2 m c true).comp G.subtype)) ⊤
      (Cited.matPairRep ((twistDualHom 2 m c true).comp G.subtype)
        ((twistDualHom 2 m c true).comp G.subtype)) ⊤

omit [Fintype K] [CharP K 2] in
/-- A nondegenerate alternating Gram matrix stays one after extension of scalars. -/
theorem symplectic_valid_map {F : Type} [Field F] (f : K →+* F) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) K} (hJ : (ClForm.symplectic J).Valid) :
    (ClForm.symplectic (J.map f)).Valid := by
  obtain ⟨h1, h2, h3⟩ := hJ
  refine ⟨?_, fun i => ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun h1 j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    simp [Matrix.transpose_apply, this]
  · simp [h2 i]
  · have := RingHom.map_det f J
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]; exact h3.map f

omit [Fintype K] [CharP K 2] in
/-- `g J⁻¹ gᵀ = J⁻¹` for `g ∈ Sp(J)`: the invariant tensor `ω` is fixed. -/
theorem sqRep_spG_omega {J : Matrix (Fin n) (Fin n) K} (hJ : IsUnit J.det) (g : spG J) :
    sqRep (spG J) g (omegaMat J) = omegaMat J := by
  have hg : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * J *
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := by
    have := g.2
    simpa [spG, formStab] using this
  set G := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set Gi := (((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have h1 : G * Gi = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  show G * J⁻¹ * Gᵀ = J⁻¹
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc G * J⁻¹ * Gᵀ * J = G * J⁻¹ * (Gᵀ * J * G) * Gi := by
        simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = 1 := by rw [hg, Matrix.mul_assoc G, Matrix.nonsing_inv_mul _ hJ, Matrix.mul_one, h1]

/-- **`End_C(T)` lies in the defining-field enveloping algebra of `Sp(J)`** (`family:general-linear-symplectic-unitary-tensor-squares`):
the inclusion `End_C(T) ≤ Span_K{g ⊗ g : g ∈ Sp(J)}` of the first assertion of `family:sp-square`,
from its two cited inputs. `hLevi` is the composition-disjointness of the Siegel-Levi components of
`T` for `m ≥ 5` ([SteinbergLectures, Thms 41, 43]; `Cited.steinberg_leviSquare_disjoint` with
`c = 0`), and `hDDH` is degree-two symplectic Schur–Weyl duality over an algebraically closed
`F ⊇ K` ([DipperDotyHu, Prop 1.3 with Eq. (1.1)]; `Cited.dipperDotyHu_sp_schurWeyl_two` for `J`
extended to `F`).

Proof (the paper's argument; `GroupIso.W4SqR.sp_commutant_le`): in a symplectic basis
`V = E ⊕ E^*`, the three tensor-grade projectors lie in the enveloping algebra of the Levi `GL(E)` by
`hLevi` and `family_joint_enveloping_splitting` (`W4SqR.sp_levi_proj_mem`); they isolate the terms
`L_B`, `Q_B` of `ρ(u(B)) = I + L_B + Q_B` for the Siegel radicals (`W4SqR.radical_parts`); over `F`
the scalar-extended span `𝓔` therefore contains `ρ(u(S)) = I + L_S + Q_S` for every symmetric `S`
over `F` (`L` is linear, `u(S + S') = u(S) u(S')`, `ρ(u(tB)) = I + t L_B + t² Q_B`;
`W4SqR.rad_mem`), and likewise for the opposite radical; the two opposite radicals generate
`Sp(J)(F)` (`GroupIso.Classical.P6bC2Sq.radGen_eq_top`, proved over any field; `W4SqR.gen_mem`); by
`hDDH` (in characteristic 2 the signed swap is `1 + x` and the Brauer contraction is `y`) the
`F`-span of `Sp(J)(F)` is the commutant of `x` and `y`; centralizers commute with extension of
scalars, and an element of `End_K(T)` in the `F`-span of a `K`-subspace lies in that subspace
(`W4SqR.mem_of_bcE_mem_span`). -/
theorem sp_square_commutant_le_of_cited {F : Type} [Field F] [IsAlgClosed F] [Algebra K F] (m : ℕ)
    (hm : 5 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid)
    (hLevi : LeviSquareDisjoint K m 0 ⊤)
    (hDDH : ∀ a : Module.End F (Matrix (Fin (2 * m)) (Fin (2 * m)) F),
      a ∈ envAlg (Cited.matPairRep (spG (J.map (algebraMap K F))).subtype
        (spG (J.map (algebraMap K F))).subtype) ↔
        a * Cited.transposeEnd = Cited.transposeEnd * a ∧
          a * Cited.brauerContraction (J.map (algebraMap K F)) =
            Cited.brauerContraction (J.map (algebraMap K F)) * a) :
    commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))) ≤
      envAlg (sqRep (spG J)) := by
  -- `m ≥ 5` enters only through `hLevi`.
  let _ := hm
  exact W4SqR.sp_commutant_le m J hJ hLevi hDDH

/-- **The defining-field enveloping algebra of `Sp(J)` on `T`** (`family:general-linear-symplectic-unitary-tensor-squares`): the first
assertion of `family:sp-square`, from its two cited inputs. `hLevi` is the composition-disjointness of
the Siegel-Levi components of `T` for `m ≥ 5` ([SteinbergLectures, Thms 41, 43];
`Cited.steinberg_leviSquare_disjoint` with `c = 0`), and `hDDH` is degree-two symplectic Schur–Weyl
duality over an algebraically closed `F ⊇ K` ([DipperDotyHu, Prop 1.3 with Eq. (1.1)];
`Cited.dipperDotyHu_sp_schurWeyl_two` for `J` extended to `F`).

With `sp_square_commutant_le_of_cited` (`≥`). The inclusion `≤` is proved
(`GroupIso.Classical.P6bC2Sq.sp_envAlg_le`): every `g ⊗ g` commutes with `x`, fixes `ω`
(`g ω gᵀ = ω`), and preserves `ℓ` on `A`, since `ℓ(x Y) = tr(Yᵀ J)` in characteristic 2. -/
theorem sp_square_envAlg_of_cited {F : Type} [Field F] [IsAlgClosed F] [Algebra K F] (m : ℕ)
    (hm : 5 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid)
    (hLevi : LeviSquareDisjoint K m 0 ⊤)
    (hDDH : ∀ a : Module.End F (Matrix (Fin (2 * m)) (Fin (2 * m)) F),
      a ∈ envAlg (Cited.matPairRep (spG (J.map (algebraMap K F))).subtype
        (spG (J.map (algebraMap K F))).subtype) ↔
        a * Cited.transposeEnd = Cited.transposeEnd * a ∧
          a * Cited.brauerContraction (J.map (algebraMap K F)) =
            Cited.brauerContraction (J.map (algebraMap K F)) * a) :
    envAlg (sqRep (spG J)) =
      commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))) :=
  le_antisymm (P6bC2Sq.sp_envAlg_le hJ) (sp_square_commutant_le_of_cited m hm J hJ hLevi hDDH)

/-- **`Sp_{2m}(K)` is perfect for `m ≥ 5`** (`family:sp-square`: "The group is perfect in this range").

Proof (`GroupIso.Classical.P6bC2Sq.spG_perfect_aux`, valid over any field for `m ≥ 3`): in a
symplectic basis, `Sp_{2m}(K)` is generated by the two opposite Siegel radicals
(`P6bC2Sq.radGen_eq_top`: the Levi is generated by the elements `diag(S, S⁻¹)`, `S` symmetric, the
big cell is `U⁻ · Levi · U`, and a partial Weyl element moves every element into it); the
commutators `[diag(A, A^{-t}), u(S)] = u(A S Aᵀ - S)` with `A` a transvection give every radical
element, and `J0` conjugates the upper radical onto the lower one. Neither finiteness nor the
characteristic is used. -/
theorem spG_perfect (m : ℕ) (hm : 5 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) :
    ⁅(⊤ : Subgroup (spG J)), (⊤ : Subgroup (spG J))⁆ = ⊤ := by
  -- Neither finiteness nor the characteristic is needed.
  let _ := ‹Fintype K›
  let _ := ‹CharP K 2›
  exact P6bC2Sq.spG_perfect_aux m (by omega) J hJ

omit [Fintype K] [CharP K 2] in
/-- Row-major coordinates `Mat(n, K) ≅ K^{n·n}`. -/
noncomputable def matVecEquiv : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin (n * n) → K) :=
  (LinearEquiv.curry K K (Fin n) (Fin n)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft K K finProdFinEquiv.symm

omit [Fintype K] [CharP K 2] in
/-- The tensor square `X ↦ g X gᵀ` as a matrix representation `g ↦ g ⊗ g` (Kronecker product),
in the coordinates `matVecEquiv`. -/
noncomputable def sqHom (G : Subgroup (GL (Fin n) K)) : G →* GL (Fin (n * n)) K :=
  MonoidHom.toHomUnits
    { toFun := fun g => kron ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      map_one' := by simp only [OneMemClass.coe_one, Units.val_one]; exact kron_one
      map_mul' := fun g h => by simp only [Subgroup.coe_mul, Units.val_mul]; exact kron_mul _ _ _ _ }

omit [Fintype K] [CharP K 2] in
theorem matVecEquiv_apply (X : Matrix (Fin n) (Fin n) K) (k : Fin (n * n)) :
    matVecEquiv X k = X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

omit [Fintype K] [CharP K 2] in
/-- `matVecEquiv` intertwines `X ↦ g X gᵀ` with `g ⊗ g`: `(g X gᵀ)_{ij} = Σ_{k,l} g_ik g_jl X_kl`. -/
theorem sqHom_equivariant (G : Subgroup (GL (Fin n) K)) (g : G) (X : Matrix (Fin n) (Fin n) K) :
    matVecEquiv (sqRep G g X) = matRep (sqHom G) g (matVecEquiv X) := by
  ext k
  set M := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  rw [matRep_apply, matVecEquiv_apply]
  show (M * X * Mᵀ) _ _ = (kron M M *ᵥ matVecEquiv X) k
  simp only [Matrix.mulVec, dotProduct, kron, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, matVecEquiv_apply]
  rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype K] in
/-- The conclusion of `Cited.steinberg_spSquare_twist_disjoint` for a group `G ≤ GL_n(K)`: the
twists `T^{[i]}`, `T^{[j]}` over `F` share no nontrivial simple subquotient. -/
def SqTwistNoCommon (F : Type) [Field F] [Algebra K F] (G : Subgroup (GL (Fin n) K)) (i j : ℕ) :
    Prop :=
  let A : ℕ → G →* GL (Fin n) F := fun r =>
    (Matrix.GeneralLinearGroup.map (algebraMap K F)).comp ((twistHom 2 n r).comp G.subtype)
  ∀ N P N' P', IsSimpleSubquot (Cited.matPairRep (A i) (A i)) N P →
    IsSimpleSubquot (Cited.matPairRep (A j) (A j)) N' P' →
    SubquotIso (Cited.matPairRep (A i) (A i)) N P (Cited.matPairRep (A j) (A j)) N' P' →
    ∀ g, ∀ x ∈ N, Cited.matPairRep (A i) (A i) g x - x ∈ P

omit [Fintype K] [CharP K 2] in
/-- Simple subquotients pull back along an equivariant linear isomorphism. -/
theorem isSimpleSubquot_comap {k G W V : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
    [AddCommGroup V] [Module k V] {ρ : Representation k G W} {σ : Representation k G V}
    (e : W ≃ₗ[k] V) (he : ∀ g x, e (ρ g x) = σ g (e x)) {N P : Submodule k V}
    (hs : IsSimpleSubquot σ N P) :
    IsSimpleSubquot ρ (N.comap (e : W →ₗ[k] V)) (P.comap (e : W →ₗ[k] V)) := by
  obtain ⟨hlt, hN, hP, hsimple⟩ := hs
  refine ⟨?_, fun g x hx => ?_, fun g x hx => ?_, fun X hPX hXN hX => ?_⟩
  · rw [IsConcreteLE.lt_iff_le_and_exists] at hlt ⊢
    obtain ⟨hle, y, hyN, hyP⟩ := hlt
    refine ⟨Submodule.comap_mono hle, e.symm y, ?_, ?_⟩
    · show e (e.symm y) ∈ N; rwa [LinearEquiv.apply_symm_apply]
    · show e (e.symm y) ∉ P; rwa [LinearEquiv.apply_symm_apply]
  · show e (ρ g x) ∈ N; rw [he]; exact hN g _ hx
  · show e (ρ g x) ∈ P; rw [he]; exact hP g _ hx
  · have hmap := hsimple (X.map (e : W →ₗ[k] V))
      (fun y hy => ⟨e.symm y, hPX (show e (e.symm y) ∈ P by rwa [LinearEquiv.apply_symm_apply]),
        LinearEquiv.apply_symm_apply e y⟩)
      (by rintro _ ⟨x, hx, rfl⟩; exact hXN hx)
      (by rintro g _ ⟨x, hx, rfl⟩; exact ⟨ρ g x, hX g x hx, he g x⟩)
    have hX' : X = (X.map (e : W →ₗ[k] V)).comap (e : W →ₗ[k] V) :=
      (Submodule.comap_map_eq_of_injective e.injective X).symm
    rcases hmap with h | h
    · left; rw [hX', h]
    · right; rw [hX', h]

omit [Fintype K] [CharP K 2] in
/-- `NoCommonNontrivial` is invariant under equivariant linear isomorphisms. -/
theorem noCommon_of_equiv {k G W₁ W₂ V₁ V₂ : Type*} [Field k] [Group G] [AddCommGroup W₁]
    [Module k W₁] [AddCommGroup W₂] [Module k W₂] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] {ρ₁ : Representation k G W₁} {ρ₂ : Representation k G W₂}
    {σ₁ : Representation k G V₁} {σ₂ : Representation k G V₂} (e₁ : W₁ ≃ₗ[k] V₁)
    (he₁ : ∀ g x, e₁ (ρ₁ g x) = σ₁ g (e₁ x)) (e₂ : W₂ ≃ₗ[k] V₂)
    (he₂ : ∀ g x, e₂ (ρ₂ g x) = σ₂ g (e₂ x)) (h : NoCommonNontrivial ρ₁ ρ₂) :
    NoCommonNontrivial σ₁ σ₂ := by
  intro N P N' P' hs hs' hiso g x hx
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hiso
  have he₂' : ∀ g y, e₂.symm (σ₂ g y) = ρ₂ g (e₂.symm y) := fun g y => by
    apply e₂.injective; rw [he₂, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let f' : W₁ →ₗ[k] W₂ := (e₂.symm : V₂ →ₗ[k] W₂) ∘ₗ f ∘ₗ (e₁ : W₁ →ₗ[k] V₁)
  have hf' : ∀ x, e₂ (f' x) = f (e₁ x) := fun x => by simp [f']
  have key := h (N.comap (e₁ : W₁ →ₗ[k] V₁)) (P.comap (e₁ : W₁ →ₗ[k] V₁))
    (N'.comap (e₂ : W₂ →ₗ[k] V₂)) (P'.comap (e₂ : W₂ →ₗ[k] V₂))
    (isSimpleSubquot_comap e₁ he₁ hs) (isSimpleSubquot_comap e₂ he₂ hs')
    ⟨f', fun x hx => by show e₂ (f' x) ∈ N'; rw [hf']; exact hf1 _ hx,
      fun x hx => by
        show e₂ (f' x) ∈ P' ↔ e₁ x ∈ P
        rw [hf']; exact hf2 _ hx,
      fun y hy => by
        obtain ⟨x', hx', hfx⟩ := hf3 (e₂ y) hy
        refine ⟨e₁.symm x', show e₁ (e₁.symm x') ∈ N by rwa [LinearEquiv.apply_symm_apply], ?_⟩
        show e₂ (f' (e₁.symm x') - y) ∈ P'
        rw [map_sub, hf', LinearEquiv.apply_symm_apply]; exact hfx,
      fun g x hx => by
        show e₂ (f' (ρ₁ g x) - ρ₂ g (f' x)) ∈ P'
        rw [map_sub, hf', he₁, he₂, hf']; exact hf4 g _ hx⟩
    g (e₁.symm x) (show e₁ (e₁.symm x) ∈ N by rwa [LinearEquiv.apply_symm_apply])
  have : e₁ (ρ₁ g (e₁.symm x) - e₁.symm x) ∈ P := key
  rwa [map_sub, he₁, LinearEquiv.apply_symm_apply] at this

omit [Fintype K] [CharP K 2] in
/-- `matVecEquiv` intertwines `X ↦ M X Mᵀ` with the Kronecker square `M ⊗ M`. -/
theorem matVecEquiv_kron (M X : Matrix (Fin n) (Fin n) K) :
    matVecEquiv (M * X * Mᵀ) = kron M M *ᵥ matVecEquiv X := by
  ext k
  rw [matVecEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, kron, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, matVecEquiv_apply]
  rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype K] in
/-- The twist hypothesis of `family_augmentation_descent` for `sqHom G`, from the matrix form: the
entrywise Frobenius twist of `g ⊗ g` is `g^{[r]} ⊗ g^{[r]}`, and `matVecEquiv` over `F` is an
equivariant isomorphism between `matRep` of the twisted Kronecker matrices and
`X ↦ A_r(g) X A_r(g)ᵀ`; `NoCommonNontrivial` is invariant under such isomorphisms. -/
theorem sqHom_twist_noCommon {F : Type} [Field F] [Algebra K F] (G : Subgroup (GL (Fin n) K))
    (i j : ℕ) (h : SqTwistNoCommon F G i j) :
    NoCommonNontrivial
      (matRep ((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp
        ((twistHom 2 (n * n) i).comp (sqHom G))))
      (matRep ((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp
        ((twistHom 2 (n * n) j).comp (sqHom G)))) := by
  have hmap : ∀ (r : ℕ) (g : G),
      (((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp
        ((twistHom 2 (n * n) r).comp (sqHom G)) g : GL (Fin (n * n)) F) :
          Matrix (Fin (n * n)) (Fin (n * n)) F) =
        kron (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
            ((algebraMap K F).comp (iterateFrobenius K 2 r)))
          (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
            ((algebraMap K F).comp (iterateFrobenius K 2 r))) := by
    intro r g
    ext a b
    simp [sqHom, twistHom, kron, Matrix.GeneralLinearGroup.map_apply, Matrix.kroneckerMap_apply]
  have hA : ∀ (r : ℕ) (g : G),
      (((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp
        ((twistHom 2 n r).comp G.subtype) g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
          ((algebraMap K F).comp (iterateFrobenius K 2 r)) := by
    intro r g
    ext a b
    simp [twistHom, Matrix.GeneralLinearGroup.map_apply]
  refine noCommon_of_equiv (matVecEquiv (K := F)) (fun g x => ?_) (matVecEquiv (K := F))
    (fun g x => ?_) h
  · rw [Cited.matPairRep_apply, matRep_apply, hA, hmap, matVecEquiv_kron]
  · rw [Cited.matPairRep_apply, matRep_apply, hA, hmap, matVecEquiv_kron]

omit [Fintype K] [CharP K 2] in
/-- Conjugation by an equivariant linear isomorphism carries the enveloping algebra. -/
theorem envAlg_conj {G W W' : Type*} [Group G] [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (ρ : Representation K G W) (ρ' : Representation K G W') (e : W ≃ₗ[K] W')
    (he : ∀ g x, e (ρ g x) = ρ' g (e x)) :
    envAlg ρ' = (envAlg ρ).map (e.conj : Module.End K W →ₗ[K] Module.End K W') := by
  have hc : ∀ g, e.conj (ρ g) = ρ' g := fun g => by
    ext x; simp [LinearEquiv.conj_apply_apply, he]
  rw [envAlg, envAlg, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext a
  simp [hc]

omit [Fintype K] [CharP K 2] in
/-- Conjugation by an equivariant linear isomorphism carries the prime-field enveloping algebra. -/
theorem envFp_conj {G W W' : Type*} [Group G] [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (ρ : Representation K G W) (ρ' : Representation K G W') (e : W ≃ₗ[K] W')
    (he : ∀ g x, e (ρ g x) = ρ' g (e x)) :
    envFp ρ' = (envFp ρ).map (e.conj : Module.End K W →ₗ[K] Module.End K W').toAddMonoidHom := by
  have hc : ∀ g, e.conj (ρ g) = ρ' g := fun g => by
    ext x; simp [LinearEquiv.conj_apply_apply, he]
  rw [envFp, envFp, AddMonoidHom.map_closure, ← Set.range_comp]
  congr 1
  ext a
  simp [hc]

omit [Fintype K] [CharP K 2] in
/-- Transport of the conclusion of `family_augmentation_descent` from the Kronecker coordinates
`sqHom` back to `T = Mat(2m, K)`: conjugation by `matVecEquiv` carries `matRep (sqHom G) g` to
`sqRep G g`, hence the prime-field and the defining-field enveloping algebras, the scalars and the
annihilator of the fixed vector `matVecEquiv ω` to those of `ω`. -/
theorem sp_square_envFp_transport (m : ℕ) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (henv : envAlg (sqRep (spG J)) =
      commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))))
    (hdesc : envFp (matRep (sqHom (spG J))) = AddSubgroup.zmultiples 1 ⊔
      (envAlg (matRep (sqHom (spG J))) ⊓
        LinearMap.ker (LinearMap.applyₗ (R := K) (matVecEquiv (omegaMat J)))).toAddSubgroup) :
    envFp (sqRep (spG J)) = AddSubgroup.zmultiples 1 ⊔
      (commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin _) (Fin _) K))) ⊓
        LinearMap.ker (LinearMap.applyₗ (R := K) (omegaMat J))).toAddSubgroup := by
  set e := (matVecEquiv (K := K) (n := 2 * m)).symm with he_def
  have he : ∀ (g : spG J) x, e (matRep (sqHom (spG J)) g x) = sqRep (spG J) g (e x) := by
    intro g x
    have := sqHom_equivariant (spG J) g (e x)
    rw [he_def, LinearEquiv.apply_symm_apply] at this
    rw [he_def, ← this, LinearEquiv.symm_apply_apply]
  rw [envFp_conj _ _ e he, hdesc, AddSubgroup.map_sup, AddMonoidHom.map_zmultiples]
  have h1 : (e.conj : Module.End K (Fin (2 * m * (2 * m)) → K) →ₗ[K]
      Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)).toAddMonoidHom 1 = 1 := by
    ext X : 1; simp [LinearEquiv.conj_apply_apply]
  rw [h1]
  congr 1
  ext b
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_inf,
    LinearMap.mem_ker, LinearMap.applyₗ_apply_apply, LinearMap.toAddMonoidHom_coe]
  have hω : e.symm (omegaMat J) = matVecEquiv (omegaMat J) := by rw [he_def, LinearEquiv.symm_symm]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← henv, envAlg_conj _ _ e he]
      exact Submodule.mem_map_of_mem ha1
    · show e (a (e.symm (omegaMat J))) = 0
      rw [hω, ha2, map_zero]
  · rintro ⟨hb1, hb2⟩
    rw [← henv, envAlg_conj _ _ e he] at hb1
    obtain ⟨a, ha, rfl⟩ := hb1
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    have : e (a (e.symm (omegaMat J))) = 0 := hb2
    rw [hω] at this
    exact (LinearEquiv.map_eq_zero_iff e).1 this

/-- **The defining-field enveloping algebra of `Sp(J)` on `T`** (`family:general-linear-symplectic-unitary-tensor-squares`), the first
assertion of `family:sp-square`: `sp_square_envAlg_of_cited` over `AlgebraicClosure K`, fed by
`Cited.steinberg_leviSquare_disjoint` (`c = 0`) and `Cited.dipperDotyHu_sp_schurWeyl_two`. Shared by
`family_sp_square` and `family_sp_injectives`, so that the latter does not depend on the prime-field
assertion. -/
theorem sp_square_envAlg (m : ℕ) (hm : 5 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) :
    envAlg (sqRep (spG J)) =
      commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))) :=
  sp_square_envAlg_of_cited (F := AlgebraicClosure K) m hm J hJ
    (Cited.steinberg_leviSquare_disjoint hm 0 ⊤ le_top)
    (fun a => Cited.dipperDotyHu_sp_schurWeyl_two (J.map (algebraMap K (AlgebraicClosure K)))
      (symplectic_valid_map _ hJ) a)

/-- **`family:sp-square`**, `p = 2`, `V = K^{2m}` with a nonsingular alternating
form of Gram matrix `J`, `m ≥ 5`. With `ω`, `ℓ`, `y(t) = ℓ(x t) ω`: `x² = y² = xy = yx = 0`
(`sp_square_relations`), the defining-field enveloping algebra of `Sp(J)` on `T` is
`End_C(T)`, `C = K[x, y]/(x², y², xy)` (the commutant of `x` and `y`), and its prime-field
enveloping algebra is `F_2 I_T + ker α`, where `a ω = α(a) ω` for `a ∈ End_C(T)`.

Reduced to `sp_square_envAlg` (`sp_square_envAlg_of_cited` with
`Cited.steinberg_leviSquare_disjoint` and `Cited.dipperDotyHu_sp_schurWeyl_two` over
`AlgebraicClosure K`) and, for the prime-field assertion,
to `family_augmentation_descent` in the Kronecker coordinates `sqHom`, with `spG_perfect` and
`Cited.steinberg_spSquare_twist_disjoint`. -/
theorem family_sp_square (m : ℕ) (hm : 5 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) :
    let ρ := sqRep (spG J)
    envAlg ρ = commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin _) (Fin _) K))) ∧
    envFp ρ = AddSubgroup.zmultiples 1 ⊔
      (commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin _) (Fin _) K))) ⊓ LinearMap.ker (LinearMap.applyₗ (R := K) (omegaMat J))).toAddSubgroup := by
  intro ρ
  have henv : envAlg ρ = commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin _) (Fin _) K))) :=
    sp_square_envAlg m hm J hJ
  refine ⟨henv, ?_⟩
  obtain ⟨e, -, he⟩ := FiniteField.card K 2
  have hJu : IsUnit J.det := hJ.2.2
  have hω : omegaMat J ≠ 0 := by
    intro h0
    have h1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJu
    rw [show J⁻¹ = omegaMat J from rfl, h0, Matrix.zero_mul] at h1
    have h2 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h2
  have hdesc := family_augmentation_descent (F := AlgebraicClosure K) he
    (spG_perfect m hm J hJ) (sqHom (spG J))
    (fun i j hij hje => sqHom_twist_noCommon (spG J) i j
      (Cited.steinberg_spSquare_twist_disjoint hm he J hJ i j hij hje))
    (matVecEquiv (omegaMat J)) ((LinearEquiv.map_ne_zero_iff _).2 hω)
    (fun g => by rw [← sqHom_equivariant, sqRep_spG_omega hJu])
  exact sp_square_envFp_transport m J henv hdesc.1

/-- The three symplectic injective models (`family:sp-injectives`): `I_H = T/Kω`, `I_W = T/A`, and
`I_0 = T/ker ℓ` (`m` odd) or `(T ⊕ T)/{(a, ℓ(a) ω) : a ∈ A}` (`m` even), as subquotients of
`T ⊕ T` (`sqNum`, `sqDen`). -/
noncomputable def spInjModels {m : ℕ} (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    List (Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K × Matrix (Fin (2 * m)) (Fin (2 * m)) K) ×
      Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K × Matrix (Fin (2 * m)) (Fin (2 * m)) K)) :=
  [(sqNum .TmodOmega m, sqDen .TmodOmega m J), (sqNum .TmodA m, sqDen .TmodA m J),
    (sqNum .I0 m, sqDen .I0 m J)]

/-- **The symplectic injective models** (`family:general-linear-symplectic-unitary-tensor-squares`): whenever a group acts on
`T = Mat(2m, K)` with enveloping algebra `End_C(T)` (`C = K[x, y]/(x², y², xy)`), each of the three
models `I_H = T/Kω`, `I_W = T/A`, `I_0` of `spInjModels` is injective over that algebra and
indecomposable.

Proof, following the paper with explicit idempotents: for the projection `e` onto a summand of
each of the three types of `family:sp-injectives` (`C/(y)`, `K`, and `C/(x + y)` for `m` odd or `R` for
`m` even, with `ℓ(ω) = m`), the dual of the right ideal `e End_C(T)` is identified with the
displayed quotient through a functional (equation `family:dual-right-evaluation`),
which gives injectivity; indecomposability follows from an essential socle, computed with explicit
elements of `End_C(T)` (`GroupIso.Classical.P6bC2Sq.hModel`, `wModel`, `oddModel`, `evenModel`). -/
theorem sp_injective_models {G : Type*} [Group G] (m : ℕ) (hm : 5 ≤ m)
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid)
    (ρ : Representation K G (Matrix (Fin (2 * m)) (Fin (2 * m)) K))
    (hρ : envAlg ρ =
      commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)))) :
    ∀ NP ∈ spInjModels J, IsAInjectiveK ρ (prodRep ρ ρ) NP.1 NP.2 ∧
      IsIndecK (prodRep ρ ρ) NP.1 NP.2 := by
  -- Finiteness is not needed.
  let _ := ‹Fintype K›
  have hρ' : envAlg ρ = P6bC2Sq.spComm J := hρ
  intro NP hNP
  simp only [spInjModels, List.mem_cons, List.not_mem_nil, or_false] at hNP
  rcases hNP with rfl | rfl | rfl
  · simpa [sqNum, sqDen] using P6bC2Sq.hModel hJ (by omega) ρ hρ'
  · simpa [sqNum, sqDen] using P6bC2Sq.wModel hJ (by omega) ρ hρ'
  · by_cases he : Even m
    · simpa [sqNum, sqDen, he] using P6bC2Sq.evenModel hJ (by omega) he ρ hρ'
    · simpa [sqNum, sqDen, he] using P6bC2Sq.oddModel hJ (by omega) he ρ hρ'

/-- **`family:sp-injectives`**: the algebra `End_C(T)` of `family:sp-square` has
three indecomposable injective types, `I_H = T/Kω`, `I_W = T/A = Sym² V` and `I_0` (parity
dependent): each is injective over the enveloping algebra and indecomposable.

Reduced to the first assertion of `family:sp-square` (`sp_square_envAlg`, which does not use the
prime-field assertion or `Cited.steinberg_spSquare_twist_disjoint`) and `sp_injective_models`.
That every indecomposable injective module is isomorphic to one of the three, and that they are
pairwise non-isomorphic, is `family_sp_injectives_types` (`F1ClInj/SpTypes.lean`). -/
theorem family_sp_injectives (m : ℕ) (hm : 5 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) :
    ∀ NP ∈ spInjModels J, IsAInjectiveK (sqRep (spG J)) (sqRep2 (spG J)) NP.1 NP.2 ∧
      IsIndecK (sqRep2 (spG J)) NP.1 NP.2 := by
  exact sp_injective_models m hm J hJ (sqRep (spG J)) (sp_square_envAlg m hm J hJ)

end Squares

/-- A field with a nontrivial automorphism has more than two elements. -/
theorem exists_ne_zero_one_of_ne_refl {L : Type} [Field L] (σ : L ≃+* L)
    (hσ : σ ≠ RingEquiv.refl L) : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := by
  by_contra h
  push Not at h
  apply hσ
  ext x
  rcases em (x = 0) with rfl | hx
  · simp
  · rw [h x hx]; simp

/-- **The unitary group contains the special linear tensor square** (`family:su-square`): the
enveloping algebra of `U_n(K/K₀)` on `T = V ⊗ V` contains `g ⊗ g` for every `g ∈ SL_n(K)`. The
input `hLevi` is the composition-disjointness of the components of `T` under the Levi `GL_m(K)`,
`m = ⌊n/2⌋`, with the conjugate dual `E^{\bar *} = (E^{[f]})^*`, `f = [K₀ : F_2]`
([SteinbergLectures, Thms 41, 43]; `Cited.steinberg_leviSquare_disjoint`).

Proof (the paper's argument, performed over `K`; `GroupIso.W4SqR.su_sl_le`): `σ = Frob^f`
(`W4SqR.invol_eq_frob`). In a hyperbolic basis `V = E ⊕ E^{\bar *}` (`⊕ Z`, `dim Z = 1`, for `n`
odd; `W4SqR.exists_uCoords`) the projections onto the Levi weight classes lie in the enveloping algebra
by `hLevi`, `family_joint_enveloping_splitting` for `GL_m(K) × U_1` and, for `n` odd, the central
character of `U_1` on the `Z`-components (`W4SqR.u_class_proj_mem`); hence so does the Levi torus
`ρ(diag(α, β, γ))` for all `α, β, γ ∈ K` (`W4SqR.u_torus_mem`). Conjugating the radical elements
`u(B)`, `B` Hermitian, by `diag(t, 1, 1)` gives `u(tB)`, and the Hermitian matrices span `Mat(m, K)`
over `K`, so `ρ(u(B))` lies there for every `B ∈ Mat(m, K)`, and likewise for the opposite radical
(`W4SqR.UCoords.up_mem`); the torus conjugates of the odd-dimensional root element
`1 + θ e_{1 1'} + e_{1 z} + e_{z 1'}` (`θ + σ(θ) = 1`) give the elementary matrices through `Z`
(`family:su-square`; `W4SqR.UCoords.z_mem`); upper and lower block unipotents and these elementary
matrices generate `SL_n(K)` (`W4SqR.UCoords.sl_mem`). The paper performs the span closure over the
algebraic closure; over `K` the torus identities suffice. -/
theorem su_square_contains_sl {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (hS : (ClForm.unitary σ H).Stable)
    (hLevi : LeviSquareDisjoint K (n / 2) (Nat.log 2 (Fintype.card K) / 2) ⊤) :
    envAlg (sqRep (slG K n)) ≤ envAlg (sqRep (uG σ H)) :=
  W4SqR.su_sl_le σ H hV hS hLevi

/-- **The full scalar field in the prime-field enveloping algebra** (`family:su-square`): a central
norm-one scalar `λ I ∈ U_n(K/K₀)` acts on `T` by `λ²`; the norm-one scalars have order `|K₀| + 1`
and generate `K` over `F_2`, so `c · 1 ∈ Span_{F_2} ρ(U)` for every `c ∈ K`.

Proof (`GroupIso.Classical.P6bC2Sq.su_scalars`): `envFp` is closed under products, so it contains
the subring generated by `{λ² · 1 : λ σ(λ) = 1}`, a subfield of `K` containing a cyclic group of
order `|K₀| + 1`; every proper subfield has at most `|K₀|` elements. -/
theorem su_square_scalars {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid) :
    ∀ c : K, c • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) ∈ envFp (sqRep (uG σ H)) :=
  P6bC2Sq.su_scalars σ H hV

/-- **`family:su-square`**, `p = 2`, `K/K₀` quadratic, `V = K^n` the natural
unitary module in the stable range: on `T = V ⊗ V` the defining-field enveloping algebra of
`U_n(K/K₀)` is `End_{K[x]}(T)`, with the same two injective types `T`, `T/A` as
`family:gl-square`; its prime-field enveloping algebra contains the full scalar field `K · I`;
and `SU_n` has the same joint prime-field enveloping algebra as `U_n` on tensor products of length
`r` with `n > 2r` (the range of `family:derived-transfer`).

Proof: from `su_square_contains_sl` (with `Cited.steinberg_leviSquare_disjoint`),
`Cited.bensonDoty09_schurWeyl_two` for `SL_n(K)`, `sqX_injective_models` and `su_square_scalars`;
reduced to `family_derived_transfer` (another target) for the last assertion. That `T` and `T/A`
are all the indecomposable injective types is `family_su_square_types`
(`F1ClInj/SquareTypes.lean`). -/
theorem family_su_square {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (hS : (ClForm.unitary σ H).Stable) :
    let ρ := sqRep (uG σ H)
    envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) ∧
    IsAInjectiveK ρ ρ ⊤ ⊥ ∧ IsAInjectiveK ρ ρ ⊤ altSub ∧ IsIndecK ρ ⊤ ⊥ ∧ IsIndecK ρ ⊤ altSub ∧
    (∀ c : K, c • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) ∈ envFp ρ) ∧
    ∀ (r : ℕ) (Z : TensorShape), Z.degree ≤ r → 2 * r < n →
      envFp ((glTensorRep (K := K) (F := K) 2 n Z).comp (suG σ H).subtype) =
        envFp ((glTensorRep (K := K) (F := K) 2 n Z).comp (uG σ H).subtype) := by
  intro ρ
  have hn : 64 ≤ n := hS.1
  have hK := exists_ne_zero_one_of_ne_refl σ hV.1
  have henv : envAlg ρ = commutant ({sqX} : Set (Module.End K (Matrix (Fin n) (Fin n) K))) := by
    refine le_antisymm (envAlg_sqRep_le_commutant _) ?_
    rw [← envAlg_sqRep_eq_commutant_of_large hK (slG K n) (Or.inr rfl)]
    exact su_square_contains_sl σ H hV hS
      (Cited.steinberg_leviSquare_disjoint (by omega) _ ⊤ le_top)
  obtain ⟨h1, h2, h3, h4, -, -⟩ := sqX_injective_models ρ (by omega) henv
  exact ⟨henv, h1, h2, h3, h4, su_square_scalars σ H hV, fun r Z hZ hr =>
    (family_derived_transfer (p := 2) n r Z hZ).2.1 σ H hV hr⟩

end GroupIso.Classical
