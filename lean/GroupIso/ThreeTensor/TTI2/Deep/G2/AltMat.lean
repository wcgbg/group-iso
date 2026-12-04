import GroupIso.ThreeTensor.TTI2.Deep.G2.AltAlg
import GroupIso.Algo.FpLinAlg.Spec

/-!
# Step G2 for an alternating component: the matrices `E`, `S`, `Σ`, `K`

`tensor:degree-two-exit`, `app:matrix-alternating-realization`: `ε : P_aug ⊗ F_p^m → V_k`
is onto with kernel `(P_aug ∩ F_p 1) ⊗ F_p^m` and intertwines `perm(π_h) ⊗ μ_h` with `h`. Here,
for the listed data of the presentation (`TTI2/Deep/G2/AltDefs.lean`):

* `mulVec_augA`: the augmented matrix `[E; Σ]`;
* `exists_sol`, `Sm_spec`: the computed section satisfies `E S = 1` and `Σ S = 0` (a solution
  exists since `ε` is onto on `ker Σ`).

The corresponding facts for the computed kernel basis `Km` (a basis of `ker E ∩ ker Σ`, from
`FpLA.kernel_span` and `FpLA.kernel_linearIndependent`) are `Km_spec`, `Km_inj`, `Km_span`
(`TTI2/Deep/G2/AltDec.lean`), and the factorization of `E (perm(π_g) ⊗ μ_g) - g E` through `Σ`
is `exists_E_perm` (`TTI2/Deep/G2/AltRepA.lean`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.MatrixGroup (GLin Vec Tens permTens flattenT InAug DeletedPresentation tensLin
  AltRealOut)
open GroupIso.Deg2.Alg2.FpA (unitV)

variable {p : ℕ} [Fact p.Prime]

/-- The matrix `E` of `ε`. -/
noncomputable def Em (p dk : ℕ) (o : AltRealOut) : Matrix (Fin dk) (Fin (o.1 * o.2.1)) (ZMod p) :=
  decMat (decFp p) dk (o.1 * o.2.1) o.2.2.2.1

/-- The computed section `S`: its columns are the vectors `secCol`. -/
noncomputable def Sm (p dk : ℕ) (o : AltRealOut) : Matrix (Fin (o.1 * o.2.1)) (Fin dk) (ZMod p) :=
  Matrix.of fun b c => decFp p ((secCol p dk o c).getD b [])

/-- The computed kernel basis `K`: its columns are the vectors `kerCols`. -/
noncomputable def Km (p dk : ℕ) (o : AltRealOut) :
    Matrix (Fin (o.1 * o.2.1)) (Fin (kerCols p dk o).length) (ZMod p) :=
  Matrix.of fun b c => decFp p (((kerCols p dk o).getD c []).getD b [])

variable {dk : ℕ} {o : AltRealOut}

/-- **The augmented matrix `[E; Σ]`.** -/
theorem mulVec_augA (v : Fin (o.1 * o.2.1) → ZMod p) :
    decMat (decFp p) (dk + o.2.1) (o.1 * o.2.1) (augA dk o) *ᵥ v =
      Fin.append (Em p dk o *ᵥ v) (sumMat *ᵥ v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun κ => ?_) i
  · rw [Fin.append_left]
    simp only [Matrix.mulVec, dotProduct, decMat, Em, augA]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.val_castAdd, List.getD_append _ _ _ _ (by simp), getD_map_range _ i.2]
  · rw [Fin.append_right]
    simp only [Matrix.mulVec, dotProduct, decMat, augA, sumMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.val_natAdd, List.getD_append_right _ _ _ _ (by simp), List.length_map,
      List.length_range, Nat.add_sub_cancel_left, sumRows, getD_map_range _ κ.2,
      getD_map_range _ c.2]
    simp only [decFp, List.headD_cons]
    by_cases h : (c : ℕ) % o.2.1 = κ
    · rw [ite_eq_left h, ite_eq_left (Fin.ext (by rw [crd_val]; exact h))]; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← crd_val, h']))]; simp

theorem decVec_rhs (i : Fin dk) :
    decVec (decFp p) (dk + o.2.1) (unitV dk i ++ zerosV o.2.1) =
      Fin.append (Pi.single i 1) (0 : Fin o.2.1 → ZMod p) := by
  funext t
  refine Fin.addCases (fun j => ?_) (fun κ => ?_) t
  · rw [Fin.append_left]
    simp only [decVec, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by simp [unitV])]
    exact congrFun (GroupIso.W10DeepG2.decVec_unitV (p := p) dk i) j
  · rw [Fin.append_right]
    simp only [decVec, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by simp [unitV])]
    simp [zerosV, unitV, decFp]

/-- A solution of `E y = e_i`, `Σ y = 0` exists since `ε` is onto on `ker Σ`. -/
theorem exists_sol {P : Subgroup (GLin (ZMod p) (Vec p dk))}
    {π : P →* Equiv.Perm (Fin o.1)} {μ : P →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod p)}
    (hD : DeletedPresentation ⊥ ⊤ P o.1 o.2.1 (tensLin p dk o.1 o.2.1 o.2.2.2.1) π μ)
    (i : Fin dk) : ∃ x : Fin (o.1 * o.2.1) → ZMod p,
      Em p dk o *ᵥ x = Pi.single i 1 ∧
        (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod p)) *ᵥ x = 0 := by
  obtain ⟨Y, hY, hYL⟩ := hD.onto (Pi.single i 1) Submodule.mem_top
  rw [Submodule.mem_bot, sub_eq_zero] at hYL
  refine ⟨flattenT Y, hYL.symm, ?_⟩
  have h := (inAug_unflat_iff (flattenT Y)).1
  have hu : unflat (flattenT Y) = Y := by funext ν κ; simp [unflat, flattenT]
  rw [hu] at h
  exact h hY

/-- **The computed section satisfies `E S = 1` and `Σ S = 0`.** -/
theorem Sm_spec {P : Subgroup (GLin (ZMod p) (Vec p dk))}
    {π : P →* Equiv.Perm (Fin o.1)} {μ : P →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod p)}
    (hD : DeletedPresentation ⊥ ⊤ P o.1 o.2.1 (tensLin p dk o.1 o.2.1 o.2.2.2.1) π μ) :
    Em p dk o * Sm p dk o = 1 ∧
      (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod p)) * Sm p dk o = 0 := by
  have hcol : ∀ i : Fin dk, Em p dk o *ᵥ (fun b => Sm p dk o b i) = Pi.single i 1 ∧
      (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod p)) *ᵥ
        (fun b => Sm p dk o b i) = 0 := by
    intro i
    obtain ⟨x, hx1, hx2⟩ := exists_sol hD i
    have hne : GroupIso.FpLA.solve p (dk + o.2.1) (o.1 * o.2.1) (augA dk o)
        (unitV dk i ++ zerosV o.2.1) ≠ none := by
      intro hn
      rw [GroupIso.FpLA.solve_eq_none_iff] at hn
      exact hn ⟨x, by rw [mulVec_augA, hx1, hx2, decVec_rhs]⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hy1, -⟩ := GroupIso.FpLA.solve_some hy
    have hsec : (fun b => Sm p dk o b i) = decVec (decFp p) (o.1 * o.2.1) y := by
      funext b
      simp only [Sm, Matrix.of_apply, secCol, hy, Option.getD_some, decVec]
    rw [mulVec_augA, decVec_rhs] at hy1
    rw [hsec]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · have := congrFun hy1 (Fin.castAdd o.2.1 j)
      simpa using this
    · have := congrFun hy1 (Fin.natAdd dk j)
      simpa using this
  constructor
  · ext a c
    have := congrFun (hcol c).1 a
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  · ext a c
    have := congrFun (hcol c).2 a
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using this

end GroupIso.W11DeepG2
