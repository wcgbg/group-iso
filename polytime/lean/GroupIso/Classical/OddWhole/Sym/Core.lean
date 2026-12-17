import GroupIso.Classical.OddWhole.Sym.Index
import GroupIso.Classical.OddWhole.Basic

/-!
# `H^1 = 0` for the matrix modules of the standard symplectic group

The argument of `family:odd-whole-hom` for `Sp(J0)`, `J0 = [[0, 1], [-1, 0]]` on `K^{m ⊕ m}`, and the
module `Mat(2m, K)` with `g · X = g^{[a]} X (g^{[b]})ᵀ` (`pairRep`), `a, b < [K : F_p]`:

1. restriction to the Siegel parabolic `P` is injective (`parP_index_isUnit`,
   `affCoboundary_of_restrict`; `family:odd-whole-hom`);
2. normalize a cocycle on the Levi `GL(m, K)` (`levi_h1`: the four blocks of `Mat(2m, K)` are
   `E_{d₁}^{[a]} ⊗ E_{d₂}^{[b]}`, and `family:finite-gl` (i) (`hgl`) kills their `H^1`);
3. on the radical `Sym(m)` the normalized cocycle is `C(S) = c(u(S))`, with
   `C(S + T) = C(S) + u(S) C(T)` and `C(A S Aᵀ) = lev(A) C(S)`; block by block, from the bottom
   grade up, its grades are additive equivariant maps from the parameter module `Γ²(E)`
   (`radical`): the three blocks with a dual target factor vanish (`sym_addHom_dual_zero`), and the
   top block is `S ↦ κ S^{[a]}`, `κ = 0` unless `a = b` (`sym_addHom_eq`; `family:odd-whole-hom`);
4. that value is the coboundary of the `Levi`-invariant matrix `[[0, κ], [0, 0]]` (the first-half
   projector, `family:odd-whole-hom`), and `P = Levi · radical` (`parP_decomp`).

`sp0_pairRep_h1` is the result; `sp0_natRep_h1` is the basic module `K^{2m}` (and its twists and
duals), where `-1 ∈ Sp(J0)` acts by `-1` (`h1Zero_of_central_neg`).
-/

namespace GroupIso.Classical.P6Sym

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (m : ℕ)

/-! ## The modules -/

/-- The module `Mat(2m, K)` of `Sp(J0)` with `g · X = g^{[a]} X (g^{[b]})ᵀ`. -/
noncomputable def pairRep (a b : ℕ) : Representation K (sp0 (K := K) m) (Matrix (Ix m) (Ix m) K) where
  toFun g :=
    { toFun := fun X => ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K p a) *
        X * (((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K p b))ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by
    ext X : 1
    simp [Matrix.map_one]
  map_mul' g h := by
    ext X : 1
    simp [Matrix.map_mul, Matrix.mul_assoc, Matrix.transpose_mul]

omit [Fintype K] in
theorem pairRep_apply (a b : ℕ) (g : sp0 (K := K) m) (X : Matrix (Ix m) (Ix m) K) :
    pairRep p m a b g X = ((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K p a) *
      X * (((g : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K p b))ᵀ := rfl

/-! ## Block formulas -/

omit [Fintype K] hp [CharP K p] in
/-- A block-diagonal sandwich, block by block. -/
theorem sandwich_blocks (P₁ P₂ Q₁ Q₂ : Matrix (Fin m) (Fin m) K) (X : Matrix (Ix m) (Ix m) K) :
    fromBlocks P₁ 0 0 P₂ * X * (fromBlocks Q₁ 0 0 Q₂)ᵀ =
      fromBlocks (P₁ * X.toBlocks₁₁ * Q₁ᵀ) (P₁ * X.toBlocks₁₂ * Q₂ᵀ) (P₂ * X.toBlocks₂₁ * Q₁ᵀ)
        (P₂ * X.toBlocks₂₂ * Q₂ᵀ) := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  simp [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_assoc]

omit [Fintype K] hp [CharP K p] in
/-- The radical sandwich, block by block. -/
theorem u_blocks (Sa Sb : Matrix (Fin m) (Fin m) K) (hSb : Sbᵀ = Sb) (X : Matrix (Ix m) (Ix m) K) :
    fromBlocks 1 Sa 0 1 * X * (fromBlocks 1 Sb 0 1)ᵀ =
      fromBlocks (X.toBlocks₁₁ + Sa * X.toBlocks₂₁ + (X.toBlocks₁₂ + Sa * X.toBlocks₂₂) * Sb)
        (X.toBlocks₁₂ + Sa * X.toBlocks₂₂) (X.toBlocks₂₁ + X.toBlocks₂₂ * Sb) X.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  simp [fromBlocks_transpose, fromBlocks_multiply, hSb]

omit [Fintype K] in
theorem twistDualHom_false_coe (a : ℕ) (A : GL (Fin m) K) :
    ((twistDualHom p m a false A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a) := by
  ext i j
  simp [twistDualHom, twistHom]

omit [Fintype K] in
theorem twistDualHom_true_coe (a : ℕ) (A : GL (Fin m) K) :
    ((twistDualHom p m a true A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      (((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a))ᵀ := by
  simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply]
  change ((((twistHom p m a A)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ = _
  rw [← map_inv]
  rfl

omit [Fintype K] in
/-- The twisted Levi matrix is `diag(T_a(A), T_a^*(A))` with the basic factor actions
`T = twistDualHom`. -/
theorem levMat_map (a : ℕ) (A : GL (Fin m) K) :
    (levMat m A).map (iterateFrobenius K p a) =
      fromBlocks ((twistDualHom p m a false A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) 0 0
        ((twistDualHom p m a true A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  rw [levMat, fromBlocks_map, twistDualHom_false_coe, twistDualHom_true_coe, Matrix.transpose_map]
  simp

omit [Fintype K] in
/-- The twisted radical matrix. -/
theorem uMat_map (a : ℕ) (S : Matrix (Fin m) (Fin m) K) :
    (uMat m S).map (iterateFrobenius K p a) = uMat m (S.map (iterateFrobenius K p a)) := by
  rw [uMat, uMat, fromBlocks_map]
  simp [Matrix.map_one]

omit [Fintype K] in
/-- The basic factor actions in the notation of `family:parabolic-hom`. -/
theorem twistDualHom_eq_glTwistF (a : ℕ) (A : GL (Fin m) K) :
    ((twistDualHom p m a false A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      glTwistF (F := K) p m a A ∧
    ((twistDualHom p m a true A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      ((glTwistF (F := K) p m a A)⁻¹)ᵀ := by
  have hA := levMat_map p m a A
  rw [levMat, fromBlocks_map, Matrix.fromBlocks_inj] at hA
  obtain ⟨h1, -, -, h2⟩ := hA
  refine ⟨by rw [← h1, glTwistF_self], ?_⟩
  rw [← h2, glTwistF_self, Matrix.transpose_map]
  congr 1
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

omit [Fintype K] in
/-- The Levi acts block-diagonally, through the basic factor actions `twistDualHom`. -/
theorem pairRep_lev' (a b : ℕ) (A : GL (Fin m) K) (X : Matrix (Ix m) (Ix m) K) :
    pairRep p m a b (lev m A) X =
      fromBlocks (sideRep (twistDualHom p m a false) (twistDualHom p m b false) A X.toBlocks₁₁)
        (sideRep (twistDualHom p m a false) (twistDualHom p m b true) A X.toBlocks₁₂)
        (sideRep (twistDualHom p m a true) (twistDualHom p m b false) A X.toBlocks₂₁)
        (sideRep (twistDualHom p m a true) (twistDualHom p m b true) A X.toBlocks₂₂) := by
  rw [pairRep_apply, lev_coe, levMat_map, levMat_map, sandwich_blocks]
  simp only [sideRep_apply]

omit [Fintype K] in
/-- The Levi acts block-diagonally. -/
theorem pairRep_lev (a b : ℕ) (A : GL (Fin m) K) (X : Matrix (Ix m) (Ix m) K) :
    pairRep p m a b (lev m A) X =
      fromBlocks (glTwistF (F := K) p m a A * X.toBlocks₁₁ * (glTwistF (F := K) p m b A)ᵀ)
        (glTwistF (F := K) p m a A * X.toBlocks₁₂ * (((glTwistF (F := K) p m b A)⁻¹)ᵀ)ᵀ)
        (((glTwistF (F := K) p m a A)⁻¹)ᵀ * X.toBlocks₂₁ * (glTwistF (F := K) p m b A)ᵀ)
        (((glTwistF (F := K) p m a A)⁻¹)ᵀ * X.toBlocks₂₂ * (((glTwistF (F := K) p m b A)⁻¹)ᵀ)ᵀ) := by
  rw [pairRep_apply, lev_coe, levMat_map, levMat_map, sandwich_blocks,
    (twistDualHom_eq_glTwistF p m a A).1, (twistDualHom_eq_glTwistF p m a A).2,
    (twistDualHom_eq_glTwistF p m b A).1, (twistDualHom_eq_glTwistF p m b A).2]

omit [Fintype K] in
/-- The radical acts unipotently. -/
theorem pairRep_u (a b : ℕ) (S : gammaSq (F := K) m) (X : Matrix (Ix m) (Ix m) K) :
    pairRep p m a b (uHom m (Multiplicative.ofAdd S)) X =
      fromBlocks (X.toBlocks₁₁ + (S : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a) *
          X.toBlocks₂₁ + (X.toBlocks₁₂ + (S : Matrix (Fin m) (Fin m) K).map
          (iterateFrobenius K p a) * X.toBlocks₂₂) *
          (S : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p b))
        (X.toBlocks₁₂ + (S : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a) * X.toBlocks₂₂)
        (X.toBlocks₂₁ + X.toBlocks₂₂ * (S : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p b))
        X.toBlocks₂₂ := by
  rw [pairRep_apply, uHom_coe, uMat_map, uMat_map, uMat, uMat, u_blocks]
  rw [← Matrix.transpose_map, show (S : Matrix (Fin m) (Fin m) K)ᵀ = S from S.2]

/-! ## Step 2: the Levi -/

/-- `H^1(GL(m, K), E_{d₁}^{[a]} ⊗ E_{d₂}^{[b]}) = 0`, from `family:finite-gl` (i) (`hgl`, with
`G = GL(m, K)`) in the tensor basis `tensorVec2`, as in `linear_factorH1_aux`. -/
theorem gl_block_h1 (hm : 8 ≤ m) (hgl : FiniteGLH1 p K) (a b : ℕ) (d₁ d₂ : Bool) :
    H1Zero (sideRep (twistDualHom (K := K) p m a d₁) (twistDualHom p m b d₂)) := by
  have hG := hgl m hm ⊤ le_top
  have h := hG.1 [⟨0, d₁, a⟩, ⟨0, d₂, b⟩] (by simp)
  refine h1Zero_of_equiv _ _ Subgroup.topEquiv.symm (tensorVec2 m) (fun g X => ?_) h
  rw [sideRep_apply, tensorVec2_mul]
  change _ = blockSum (kron (factorMat p (fun _ => m) (fun _ => glToF (K := K) (F := K) m g)
    ⟨0, d₁, a⟩) (kron (factorMat p (fun _ => m) (fun _ => glToF (K := K) (F := K) m g)
      ⟨0, d₂, b⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ
    tensorVec2 m X
  rw [factorMat_glToF, factorMat_glToF]

/-- **The Levi step** (`family:odd-whole-hom`: "Normalize a cocycle on the Levi"):
`H^1(GL(m, K), Mat(2m, K)) = 0` for the Levi `A ↦ diag(A, A^{-t})`. The four blocks are the
modules `E_{d₁}^{[a]} ⊗ E_{d₂}^{[b]}` (`pairRep_lev'`), each with `H^1 = 0` (`gl_block_h1`). -/
theorem levi_h1 (hm : 8 ≤ m) (hgl : FiniteGLH1 p K) (a b : ℕ) :
    H1Zero ((pairRep (K := K) p m a b).comp (lev m)) := by
  rw [h1Zero_iff]
  intro c hc
  have hcb : ∀ A B, c (A * B) = c A + pairRep p m a b (lev m A) (c B) := hc
  have blk : ∀ (d₁ d₂ : Bool) (t : Matrix (Ix m) (Ix m) K → Matrix (Fin m) (Fin m) K),
      (∀ X Y, t (X + Y) = t X + t Y) →
      (∀ A X, t (pairRep p m a b (lev m A) X) =
        sideRep (twistDualHom p m a d₁) (twistDualHom p m b d₂) A (t X)) →
      ∃ β, ∀ A, t (c A) = sideRep (twistDualHom p m a d₁) (twistDualHom p m b d₂) A β - β := by
    intro d₁ d₂ t ht hteq
    exact (h1Zero_iff _).1 (gl_block_h1 p m hm hgl a b d₁ d₂) (fun A => t (c A)) fun A B => by
      show t (c (A * B)) = t (c A) + _
      rw [hcb, ht, hteq]
  obtain ⟨β₁₁, h₁₁⟩ := blk false false toBlocks₁₁ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₁₁])
  obtain ⟨β₁₂, h₁₂⟩ := blk false true toBlocks₁₂ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₁₂])
  obtain ⟨β₂₁, h₂₁⟩ := blk true false toBlocks₂₁ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₂₁])
  obtain ⟨β₂₂, h₂₂⟩ := blk true true toBlocks₂₂ (fun _ _ => rfl)
    (fun A X => by rw [pairRep_lev', toBlocks_fromBlocks₂₂])
  refine ⟨fromBlocks β₁₁ β₁₂ β₂₁ β₂₂, fun A => ?_⟩
  change c A = pairRep p m a b (lev m A) (fromBlocks β₁₁ β₁₂ β₂₁ β₂₂) - fromBlocks β₁₁ β₁₂ β₂₁ β₂₂
  rw [pairRep_lev']
  refine Matrix.ext_iff_blocks.2 ⟨?_, ?_, ?_, ?_⟩
  · exact (h₁₁ A).trans rfl
  · exact (h₁₂ A).trans rfl
  · exact (h₂₁ A).trans rfl
  · exact (h₂₂ A).trans rfl

/-! ## Step 3: the radical -/

/-- **The radical step** (`family:odd-whole-hom`). Let `C(S) = c(u(S))` for a cocycle `c` of `Sp(J0)`
on `Mat(2m, K)` normalized on the Levi, so that `C(S + T) = C(S) + u(S) C(T)` and
`C(A S Aᵀ) = lev(A) C(S)`. Then `C` is the coboundary of a Levi-invariant matrix: from the bottom
grade up, the blocks of `C` are additive equivariant maps from `Γ²(E)`; the blocks with a dual
target factor vanish (`sym_addHom_dual_zero`, part (2) of `family:parabolic-hom`), and the top
block is `S ↦ κ S^{[a]}`, `κ = 0` unless `a = b` (`sym_addHom_eq`, part (1)), which is the
coboundary of the first-half projector `[[0, κ], [0, 0]]` (in the coordinates of the module
`g X (g^{[b]})ᵀ`). -/
theorem radical (hp2 : p ≠ 2) (hm : 6 ≤ m) {a b : ℕ} (ha : a < Nat.log p (Fintype.card K))
    (hb : b < Nat.log p (Fintype.card K)) (C : gammaSq (F := K) m → Matrix (Ix m) (Ix m) K)
    (hadd : ∀ S T, C (S + T) = C S + pairRep p m a b (uHom m (Multiplicative.ofAdd S)) (C T))
    (hequiv : ∀ (A : GL (Fin m) K) S,
      C (symConj m (A : Matrix (Fin m) (Fin m) K) S) = pairRep p m a b (lev m A) (C S)) :
    ∃ β : Matrix (Ix m) (Ix m) K, (∀ A, pairRep p m a b (lev m A) β = β) ∧
      ∀ S, C S = pairRep p m a b (uHom m (Multiplicative.ofAdd S)) β - β := by
  have hadd' := fun S T => (hadd S T).trans (by rw [pairRep_u])
  have hequiv' := fun A S => (hequiv A S).trans (by rw [pairRep_lev])
  have h0 : C 0 = 0 := by
    have := hadd 0 0
    rw [add_zero, ofAdd_zero, map_one, map_one, one_apply_eq_self] at this
    exact (left_eq_add.1 this)
  -- the bottom grade
  let φ₂₂ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₂₂
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by rw [hadd' S T]; rfl }
  have h₂₂ := sym_addHom_dual_zero (p := p) hp2 hm a b _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) φ₂₂
    fun A S => by
      change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₂ = _
      rw [hequiv' A S, toBlocks_fromBlocks₂₂]
      rfl
  have h22 : ∀ S, (C S).toBlocks₂₂ = 0 := h₂₂
  -- the middle grades
  let φ₁₂ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₁₂
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by
        rw [hadd' S T]
        change (C S).toBlocks₁₂ + ((C T).toBlocks₁₂ + _ * (C T).toBlocks₂₂) = _
        rw [h22, Matrix.mul_zero, add_zero] }
  have h₁₂ := sym_addHom_dual_zero (p := p) hp2 hm a b _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) φ₁₂
    fun A S => by
      change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₂ = _
      rw [hequiv' A S, toBlocks_fromBlocks₁₂]
      rfl
  have h12 : ∀ S, (C S).toBlocks₁₂ = 0 := h₁₂
  let φ₂₁ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₂₁
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by
        rw [hadd' S T]
        change (C S).toBlocks₂₁ + ((C T).toBlocks₂₁ + (C T).toBlocks₂₂ * _) = _
        rw [h22, Matrix.zero_mul, add_zero] }
  have h₂₁ := sym_addHom_dual_zero (p := p) hp2 hm a b _ _ (Or.inl ⟨rfl, rfl⟩) φ₂₁
    fun A S => by
      change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₁ = _
      rw [hequiv' A S, toBlocks_fromBlocks₂₁]
      rfl
  have h21 : ∀ S, (C S).toBlocks₂₁ = 0 := h₂₁
  -- the top grade
  let φ₁₁ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₁₁
      map_zero' := by rw [h0]; rfl
      map_add' := fun S T => by
        rw [hadd' S T]
        change (C S).toBlocks₁₁ + ((C T).toBlocks₁₁ + _ * (C T).toBlocks₂₁ +
          ((C T).toBlocks₁₂ + _ * (C T).toBlocks₂₂) * _) = _
        rw [h22, h21, h12, Matrix.mul_zero, add_zero, add_zero, Matrix.zero_mul, add_zero] }
  obtain ⟨κ, hκ, h11⟩ := sym_addHom_eq (p := p) hm ha hb φ₁₁ fun A S => by
    change (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₁ = _
    rw [hequiv' A S, toBlocks_fromBlocks₁₁]
    rfl
  refine ⟨fromBlocks 0 (κ • 1) 0 0, fun A => ?_, fun S => ?_⟩
  · rw [pairRep_lev']
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, sideRep_apply, Matrix.mul_zero, Matrix.zero_mul]
    congr 1
    by_cases hab : a = b
    · subst hab
      rw [twistDualHom_false_coe, twistDualHom_true_coe, Matrix.transpose_transpose,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    · simp [hκ hab]
  · have s₁₁ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₁₁ = X.toBlocks₁₁ - Y.toBlocks₁₁ :=
      fun _ _ => rfl
    have s₁₂ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₁₂ = X.toBlocks₁₂ - Y.toBlocks₁₂ :=
      fun _ _ => rfl
    have s₂₁ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₂₁ = X.toBlocks₂₁ - Y.toBlocks₂₁ :=
      fun _ _ => rfl
    have s₂₂ : ∀ X Y : Matrix (Ix m) (Ix m) K, (X - Y).toBlocks₂₂ = X.toBlocks₂₂ - Y.toBlocks₂₂ :=
      fun _ _ => rfl
    refine Matrix.ext_iff_blocks.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [show (C S).toBlocks₁₁ = φ₁₁ S from rfl, h11 S, s₁₁, pairRep_u]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, zero_add, sub_zero, Matrix.smul_mul,
        Matrix.one_mul]
      by_cases hab : a = b
      · subst hab
        rfl
      · simp [hκ hab]
    · rw [h12 S, s₁₂, pairRep_u]
      simp
    · rw [h21 S, s₂₁, pairRep_u]
      simp
    · rw [h22 S, s₂₂, pairRep_u]
      simp

/-! ## The matrix modules of `Sp(J0)` -/

/-- **`H^1(Sp(J0), Mat(2m, K)) = 0`** for `g · X = g^{[a]} X (g^{[b]})ᵀ`, `a, b < [K : F_p]`,
in odd characteristic, given `family:finite-gl` (i) (`hgl`): the Siegel-parabolic argument of
`family:odd-whole-hom`. A cocycle is normalized on the Levi (`levi_h1`), is then a coboundary on the
radical by `radical`, hence on the parabolic `P = Levi · radical` (`parP_decomp`), and restriction
to `P` is injective (`parP_index_isUnit`, `affCoboundary_of_restrict`). -/
theorem sp0_pairRep_h1 (hp2 : p ≠ 2) (hm : 10 ≤ m) (hgl : FiniteGLH1 p K) {a b : ℕ}
    (ha : a < Nat.log p (Fintype.card K)) (hb : b < Nat.log p (Fintype.card K)) :
    H1Zero (pairRep (K := K) p m a b) := by
  rw [h1Zero_iff]
  intro c hc
  have hcb : ∀ g h, c (g * h) = c g + pairRep p m a b g (c h) := hc
  -- normalize on the Levi
  obtain ⟨β, hβ⟩ := (h1Zero_iff _).1 (levi_h1 p m (by omega) hgl a b) (fun A => c (lev m A))
    fun A B => by
      show c (lev m (A * B)) = c (lev m A) + _
      rw [map_mul, hcb]
      rfl
  set c' : sp0 (K := K) m → Matrix (Ix m) (Ix m) K :=
    fun g => c g - (pairRep p m a b g β - β) with hc'def
  have hc' : ∀ g h, c' (g * h) = c' g + pairRep p m a b g (c' h) := by
    intro g h
    simp only [hc'def, hcb, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc'lev : ∀ A, c' (lev m A) = 0 := fun A => by
    simp only [hc'def]
    rw [show c (lev m A) = _ from hβ A]
    simp
  -- the radical
  set C : gammaSq (F := K) m → Matrix (Ix m) (Ix m) K :=
    fun S => c' (uHom m (Multiplicative.ofAdd S)) with hCdef
  have hadd : ∀ S T, C (S + T) = C S + pairRep p m a b (uHom m (Multiplicative.ofAdd S)) (C T) :=
    fun S T => by simp only [hCdef, ofAdd_add, map_mul, hc']
  have hequiv : ∀ (A : GL (Fin m) K) S,
      C (symConj m (A : Matrix (Fin m) (Fin m) K) S) = pairRep p m a b (lev m A) (C S) := by
    intro A S
    have h := congrArg c' (lev_mul_uHom m A S)
    rw [hc', hc', hc'lev, map_zero, add_zero, zero_add] at h
    exact h.symm
  obtain ⟨β₀, hβ₀lev, hβ₀⟩ := radical p m hp2 (by omega) ha hb C hadd hequiv
  -- a coboundary on the parabolic
  have hP : ∀ x ∈ parP m, c' x = pairRep p m a b x β₀ - β₀ := by
    intro x hx
    obtain ⟨A, S, rfl⟩ := parP_decomp m hx
    rw [hc', hc'lev, zero_add, show c' (uHom m (Multiplicative.ofAdd S)) = C S from rfl, hβ₀ S,
      map_sub, map_mul, mul_apply_eq_comp, hβ₀lev]
  obtain ⟨b', hb'⟩ := affCoboundary_of_restrict (pairRep (K := K) p m a b) (parP m)
    (parP_index_isUnit m p) (show AffCocycle (pairRep (K := K) p m a b) c' from hc') β₀ hP
  refine ⟨b' + β, fun g => ?_⟩
  have h := hb' g
  simp only [hc'def] at h
  rw [map_add]
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

end GroupIso.Classical.P6Sym
