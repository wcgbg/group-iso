import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.BRep

/-!
# The map `𝒥 : 𝒮 → Z` is equivariant

`tensor:pairing-map-its-parameters`: "Define `𝒥 : 𝒮 → Z` by inserting the `B_i` coordinate in positions `j, ℓ`
and the `V_i` coordinate in position `i` ... The insertion maps commute with these induced
actions, so `𝒥` is `H`-equivariant."

* `jM C I`: the matrix of `𝒥` (columns: the listed spanning vectors `W9Deep.jBasis C I`);
* `jM_col0`, `jM_col1`, `jM_col2`: the column of `κ_i(e_a ⊗ η_k)` in the coordinates of
  `𝒮 = ⊕_i B_i ⊗ V_i` (`sShape`);
* `jM_mul`: `𝒥 ∘ L'_h = L_h ∘ 𝒥` for matrices `M'` on `V_0, V_1, V_2, B_0, B_1, B_2` that agree with
  `M` on `V_0, V_1, V_2` and restrict `M_j ⊗ M_l` on `B_i`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix
open GroupIso.W9Deep (bSp othJ othL jBasis jPart insV insG zDim)
open GroupIso.W10Deep (ins0 ins1 ins2 insL0 insL1 insL2 mulVec_ins0 mulVec_ins1 mulVec_ins2
  decVec_insG0 decVec_insG1 decVec_insG2)
open GroupIso.ThreeTensor.TTI (rootShape kron_apply blockSum_castAdd)

/-! ### Indexing the listed spanning vectors -/

theorem getD_flatMap_range {l : List FVec} {n : ℕ} (g : FVec → ℕ → FVec) {k a : ℕ}
    (hk : k < l.length) (ha : a < n) :
    (l.flatMap fun η => (List.range n).map (g η)).getD (a + n * k) [] = g l[k] a := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons η l ih =>
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [Nat.mul_zero, Nat.add_zero, List.getD_append _ _ _ _ (by simpa using ha),
        GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ ha]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; nlinarith)]
      have e : a + n * (k + 1) - ((List.range n).map (g η)).length = a + n * k := by
        simp; ring_nf; omega
      rw [e, ih (by simpa using hk)]
      rfl

theorem length_flatMap_range (l : List FVec) (n : ℕ) (g : FVec → ℕ → FVec) :
    (l.flatMap fun η => (List.range n).map (g η)).length = l.length * n := by
  induction l with
  | nil => simp
  | cons η l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem length_jPart (C : ℕ) (I : QTMTInst) (i : ℕ) :
    (jPart C I i).length = eB C I i * I.d i :=
  length_flatMap_range _ _ _

theorem jBasis_getD0 (C : ℕ) (I : QTMTInst) {k a : ℕ} (hk : k < eB C I 0) (ha : a < I.d 0) :
    (jBasis C I).getD (a + I.d 0 * k) [] = insV I 0 a ((bB C I 0)[k]'hk) := by
  have hlt : a + I.d 0 * k < (jPart C I 0).length := by
    rw [length_jPart]; nlinarith
  rw [jBasis, List.append_assoc, List.getD_append _ _ _ _ hlt]
  exact getD_flatMap_range (fun η a => insV I 0 a η) hk ha

theorem jBasis_getD1 (C : ℕ) (I : QTMTInst) {k a : ℕ} (hk : k < eB C I 1) (ha : a < I.d 1) :
    (jBasis C I).getD (eB C I 0 * I.d 0 + (a + I.d 1 * k)) [] =
      insV I 1 a ((bB C I 1)[k]'hk) := by
  have hlt : a + I.d 1 * k < (jPart C I 1).length := by
    rw [length_jPart]; nlinarith
  rw [jBasis, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [length_jPart]; omega),
    length_jPart, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ hlt]
  exact getD_flatMap_range (fun η a => insV I 1 a η) hk ha

theorem jBasis_getD2 (C : ℕ) (I : QTMTInst) {k a : ℕ} (hk : k < eB C I 2) (ha : a < I.d 2) :
    (jBasis C I).getD (eB C I 0 * I.d 0 + (eB C I 1 * I.d 1 + (a + I.d 2 * k))) [] =
      insV I 2 a ((bB C I 2)[k]'hk) := by
  rw [jBasis, List.getD_append_right _ _ _ _ (by
      rw [List.length_append, length_jPart, length_jPart]; omega),
    List.length_append, length_jPart, length_jPart,
    show eB C I 0 * I.d 0 + (eB C I 1 * I.d 1 + (a + I.d 2 * k)) -
      (eB C I 0 * I.d 0 + eB C I 1 * I.d 1) = a + I.d 2 * k by omega]
  exact getD_flatMap_range (fun η a => insV I 2 a η) hk ha

theorem length_jBasis (C : ℕ) (I : QTMTInst) :
    (jBasis C I).length = eB C I 0 * I.d 0 + (eB C I 1 * I.d 1 + eB C I 2 * I.d 2) := by
  simp only [jBasis, List.length_append, length_jPart]; ring

/-! ### The dimension of `𝒮` -/


theorem jz_D (C : ℕ) (I : QTMTInst) : (jzInst C I).D =
    eB C I 0 * (I.d 0 * 1) + (eB C I 1 * (I.d 1 * 1) + (eB C I 2 * (I.d 2 * 1) + 0)) := rfl

theorem jz_D_eq (C : ℕ) (I : QTMTInst) : (jzInst C I).D = nJ C I := by
  rw [jz_D, nJ, length_jBasis]; ring

/-! ### The coordinates of `𝒮` -/

/-- The coordinate of `e_k ⊗ e_a` in the summand `B_0 ⊗ V_0` of `𝒮`. -/
noncomputable def sIdx0 (C : ℕ) (I : QTMTInst) (k : Fin (eB C I 0)) (a : Fin (I.d 0)) : Fin (jzInst C I).D :=
  (Fin.castAdd (eB C I 1 * (I.d 1 * 1) + (eB C I 2 * (I.d 2 * 1) + 0))
    (finProdFinEquiv (k, finProdFinEquiv (a, (0 : Fin 1)))) :
    Fin (eB C I 0 * (I.d 0 * 1) + (eB C I 1 * (I.d 1 * 1) + (eB C I 2 * (I.d 2 * 1) + 0))))

/-- The coordinate of `e_k ⊗ e_a` in the summand `B_1 ⊗ V_1` of `𝒮`. -/
noncomputable def sIdx1 (C : ℕ) (I : QTMTInst) (k : Fin (eB C I 1)) (a : Fin (I.d 1)) : Fin (jzInst C I).D :=
  (Fin.natAdd (eB C I 0 * (I.d 0 * 1)) (Fin.castAdd (eB C I 2 * (I.d 2 * 1) + 0)
    (finProdFinEquiv (k, finProdFinEquiv (a, (0 : Fin 1))))) :
    Fin (eB C I 0 * (I.d 0 * 1) + (eB C I 1 * (I.d 1 * 1) + (eB C I 2 * (I.d 2 * 1) + 0))))

/-- The coordinate of `e_k ⊗ e_a` in the summand `B_2 ⊗ V_2` of `𝒮`. -/
noncomputable def sIdx2 (C : ℕ) (I : QTMTInst) (k : Fin (eB C I 2)) (a : Fin (I.d 2)) : Fin (jzInst C I).D :=
  (Fin.natAdd (eB C I 0 * (I.d 0 * 1)) (Fin.natAdd (eB C I 1 * (I.d 1 * 1))
    (Fin.castAdd 0 (finProdFinEquiv (k, finProdFinEquiv (a, (0 : Fin 1)))))) :
    Fin (eB C I 0 * (I.d 0 * 1) + (eB C I 1 * (I.d 1 * 1) + (eB C I 2 * (I.d 2 * 1) + 0))))

theorem sIdx0_val (C : ℕ) (I : QTMTInst) (k : Fin (eB C I 0)) (a : Fin (I.d 0)) :
    (sIdx0 C I k a : ℕ) = a + I.d 0 * k := by
  simp only [sIdx0, Fin.val_castAdd, finProdFinEquiv_apply_val]; simp

theorem sIdx1_val (C : ℕ) (I : QTMTInst) (k : Fin (eB C I 1)) (a : Fin (I.d 1)) :
    (sIdx1 C I k a : ℕ) = eB C I 0 * I.d 0 + (a + I.d 1 * k) := by
  simp only [sIdx1, Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val]; simp

theorem sIdx2_val (C : ℕ) (I : QTMTInst) (k : Fin (eB C I 2)) (a : Fin (I.d 2)) :
    (sIdx2 C I k a : ℕ) = eB C I 0 * I.d 0 + (eB C I 1 * I.d 1 + (a + I.d 2 * k)) := by
  simp only [sIdx2, Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val]; simp

/-- **Every coordinate of `𝒮` is one of the `sIdx`.** -/
theorem sIdx_cases (C : ℕ) (I : QTMTInst) {P : Fin (jzInst C I).D → Prop}
    (h0 : ∀ k a, P (sIdx0 C I k a)) (h1 : ∀ k a, P (sIdx1 C I k a))
    (h2 : ∀ k a, P (sIdx2 C I k a)) (t : Fin (jzInst C I).D) : P t := by
  have key : ∀ t : Fin (eB C I 0 * (I.d 0 * 1) + (eB C I 1 * (I.d 1 * 1) +
      (eB C I 2 * (I.d 2 * 1) + 0))), P t := by
    intro t
    refine Fin.addCases (fun t0 => ?_) (fun t1 => ?_) t
    · obtain ⟨⟨k, u⟩, rfl⟩ := finProdFinEquiv.surjective t0
      obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective u
      rw [Fin.fin_one_eq_zero j]
      exact h0 k a
    · refine Fin.addCases (fun t2 => ?_) (fun t3 => ?_) t1
      · obtain ⟨⟨k, u⟩, rfl⟩ := finProdFinEquiv.surjective t2
        obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective u
        rw [Fin.fin_one_eq_zero j]
        exact h1 k a
      · refine Fin.addCases (fun t4 => ?_) (fun t5 => absurd t5.2 (Nat.not_lt_zero _)) t3
        obtain ⟨⟨k, u⟩, rfl⟩ := finProdFinEquiv.surjective t4
        obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective u
        rw [Fin.fin_one_eq_zero j]
        exact h2 k a
  exact key t

/-! ### The matrix of `𝒥` -/

section J

variable (C : ℕ) (I : QTMTInst)

/-- **The matrix of `𝒥 : 𝒮 → Z`.** -/
noncomputable def jM : Matrix (Fin I.D) (Fin (jzInst C I).D) (ZMod I.field.p) :=
  decMat (decFp I.field.p) _ _ (jCols C I)

variable {C I}

theorem jM_col (hD : I.D = zDim I) (t : Fin (jzInst C I).D) :
    (jM C I).col t = decVec (decFp I.field.p) I.D ((jBasis C I).getD t []) := by
  funext z
  simp only [Matrix.col_apply, jM, decMat, jCols, colsOf, decVec]
  have hz : (z : ℕ) < zDim I := hD ▸ z.2
  rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ hz]
  by_cases ht : (t : ℕ) < (jBasis C I).length
  · rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
      List.getD_eq_getElem _ _ ht]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using ht),
      List.getD_eq_default (jBasis C I) [] (show (jBasis C I).length ≤ (t : ℕ) by omega)]
    rfl

theorem jM_col0 (hD : I.D = zDim I) (k : Fin (eB C I 0)) (a : Fin (I.d 0)) :
    (jM C I).col (sIdx0 C I k a) =
      decVec (decFp I.field.p) I.D (insV I 0 a ((bB C I 0)[(k : ℕ)]'k.2)) := by
  rw [jM_col hD, sIdx0_val, jBasis_getD0 C I k.2 a.2]

theorem jM_col1 (hD : I.D = zDim I) (k : Fin (eB C I 1)) (a : Fin (I.d 1)) :
    (jM C I).col (sIdx1 C I k a) =
      decVec (decFp I.field.p) I.D (insV I 1 a ((bB C I 1)[(k : ℕ)]'k.2)) := by
  rw [jM_col hD, sIdx1_val, jBasis_getD1 C I k.2 a.2]

theorem jM_col2 (hD : I.D = zDim I) (k : Fin (eB C I 2)) (a : Fin (I.d 2)) :
    (jM C I).col (sIdx2 C I k a) =
      decVec (decFp I.field.p) I.D (insV I 2 a ((bB C I 2)[(k : ℕ)]'k.2)) := by
  rw [jM_col hD, sIdx2_val, jBasis_getD2 C I k.2 a.2]

end J

/-! ### Sums over the coordinates of a tensor module -/

section Shape

variable {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ) (d : ℕ → ℕ)
  (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

theorem bs_cc {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i j : Fin a) : blockSum A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [blockSum, Matrix.reindex_apply]

theorem bs_nc {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i : Fin b) (j : Fin a) : blockSum A B (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [blockSum, Matrix.reindex_apply]

theorem bs_cn {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i : Fin a) (j : Fin b) : blockSum A B (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  simp [blockSum, Matrix.reindex_apply]

theorem bs_nn {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i j : Fin b) : blockSum A B (Fin.natAdd a i) (Fin.natAdd a j) = B i j := by
  simp [blockSum, Matrix.reindex_apply]

theorem col_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin b) (Fin c) K)
    (t : Fin c) : (A * B).col t = ∑ s, B s t • A.col s := by
  funext z
  simp only [Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem sum_shapeMat_castAdd (c : Component) (Z : TensorShape)
    (F : Fin (compDim d c + shapeDim d Z) → V) (u : Fin (compDim d c)) :
    ∑ s : Fin (compDim d c + shapeDim d Z),
        shapeMat p d M (c :: Z) s (Fin.castAdd (shapeDim d Z) u) • F s =
      ∑ u', compMat p d M c u' u • F (Fin.castAdd (shapeDim d Z) u') :=
  (Fin.sum_univ_add _).trans <| (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => congrArg (· • F (Fin.castAdd _ i))
      (bs_cc (compMat p d M c) (shapeMat p d M Z) i u))
    (Finset.sum_eq_zero fun i _ => (congrArg (· • F (Fin.natAdd _ i))
      (bs_nc (compMat p d M c) (shapeMat p d M Z) i u)).trans (zero_smul _ _))).trans (add_zero _)

theorem sum_shapeMat_natAdd (c : Component) (Z : TensorShape)
    (F : Fin (compDim d c + shapeDim d Z) → V) (t : Fin (shapeDim d Z)) :
    ∑ s : Fin (compDim d c + shapeDim d Z),
        shapeMat p d M (c :: Z) s (Fin.natAdd (compDim d c) t) • F s =
      ∑ t', shapeMat p d M Z t' t • F (Fin.natAdd (compDim d c) t') :=
  (Fin.sum_univ_add _).trans <| (congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun i _ => (congrArg (· • F (Fin.castAdd _ i))
      (bs_cn (compMat p d M c) (shapeMat p d M Z) i t)).trans (zero_smul _ _))
    (Finset.sum_congr rfl fun i _ => congrArg (· • F (Fin.natAdd _ i))
      (bs_nn (compMat p d M c) (shapeMat p d M Z) i t))).trans (zero_add _)

theorem sum_comp2 (f1 f2 : Factor) (F : Fin (d f1.idx * (d f2.idx * 1)) → V)
    (k : Fin (d f1.idx)) (a : Fin (d f2.idx)) :
    ∑ u', compMat p d M [f1, f2] u' (finProdFinEquiv (k, finProdFinEquiv (a, (0 : Fin 1)))) •
        F u' =
      ∑ k', ∑ a', (factorMat p d M f1 k' k * factorMat p d M f2 a' a) •
        F (finProdFinEquiv (k', finProdFinEquiv (a', (0 : Fin 1)))) := by
  show ∑ u' : Fin (d f1.idx * (d f2.idx * 1)), kron (factorMat p d M f1)
      (kron (factorMat p d M f2) 1) u' (finProdFinEquiv (k, finProdFinEquiv (a, (0 : Fin 1)))) •
        F u' = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fin.sum_univ_one]
  simp [kron_apply]

theorem factorMat_plain (i : ℕ) : factorMat p d M ⟨i, false, 0⟩ = M i := by
  simp [factorMat]

/-- **The algebra of one summand.** -/
theorem col_identity {W : Type*} [AddCommGroup W] [Module K W] {e n : ℕ}
    (insF : Fin n → W →ₗ[K] V) (bcol : Fin e → W) (M'' : Matrix (Fin e) (Fin e) K)
    (Mi : Matrix (Fin n) (Fin n) K) (Kz : W → W) (Lz : V → V)
    (hL : ∀ a w, Lz (insF a w) = ∑ a', Mi a' a • insF a' (Kz w))
    (hK : ∀ k, Kz (bcol k) = ∑ k', M'' k' k • bcol k') (k : Fin e) (a : Fin n) :
    ∑ k', ∑ a', (M'' k' k * Mi a' a) • insF a' (bcol k') = Lz (insF a (bcol k)) := by
  rw [hL, hK]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun k' _ => by rw [mul_comm]

theorem mul_col {a b c : ℕ} (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin b) (Fin c) K)
    (t : Fin c) : (A * B).col t = A *ᵥ B.col t := by
  funext z
  simp only [Matrix.col_apply, Matrix.mul_apply, mulVec, dotProduct]

end Shape

/-! ### Equivariance -/

section Equiv

variable {C : ℕ} {I : QTMTInst} [Fact I.field.p.Prime]

/-- The matrix `M_j ⊗ M_l` on `V_j ⊗ V_l` for the summand `i`. -/
noncomputable def kzM (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) (i : ℕ) :
    Matrix (Fin (nB I i)) (Fin (nB I i)) (ZMod I.field.p) :=
  GroupIso.kron (M (othJ i)) (M (othL i))

theorem kron_col_eq {n e : ℕ} {K : Type*} [CommRing K] {Bm : Matrix (Fin n) (Fin e) K}
    {Mb : Matrix (Fin e) (Fin e) K} {Kz : Matrix (Fin n) (Fin n) K} (hb : Bm * Mb = Kz * Bm)
    (k : Fin e) : Kz *ᵥ Bm.col k = ∑ k', Mb k' k • Bm.col k' := by
  rw [← mul_col, ← hb, col_mul]

/-- The action of `M'` on `𝒮`. -/
noncomputable def lS (C : ℕ) (I : QTMTInst)
    (M' : (i : ℕ) → Matrix (Fin ((jzInst C I).d i)) (Fin ((jzInst C I).d i)) (ZMod I.field.p)) :
    Matrix (Fin (jzInst C I).D) (Fin (jzInst C I).D) (ZMod I.field.p) :=
  shapeMat I.field.p (jzInst C I).d M' sShape

/-- The action of `M` on `Z`. -/
noncomputable def lZ (I : QTMTInst)
    (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :
    Matrix (Fin I.D) (Fin I.D) (ZMod I.field.p) :=
  shapeMat I.field.p I.d M I.shape

/-- The coordinates of `Z` for an instance of shape `TTI.rootShape`. -/
noncomputable def reD (I : QTMTInst) (hs : I.shape = rootShape) :
    (Fin (shapeDim I.d rootShape) → ZMod I.field.p) ≃ₗ[ZMod I.field.p] (Fin I.D → ZMod I.field.p) :=
  LinearEquiv.funCongrLeft _ _ (finCongr (by rw [QTMTInst.D, hs]))

omit [Fact I.field.p.Prime] in
theorem L_reD (hs : I.shape = rootShape)
    (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (w : Fin (shapeDim I.d rootShape) → ZMod I.field.p) :
    lZ I M *ᵥ reD I hs w =
      reD I hs (shapeMat I.field.p I.d M rootShape *ᵥ w) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  rfl

omit [Fact I.field.p.Prime] in
theorem insV_reD0 (hs : I.shape = rootShape) (η : FVec) {a : ℕ} (ha : a < I.d 0) :
    decVec (decFp I.field.p) I.D (insV I 0 a η) =
      reD I hs (ins0 I.d ⟨a, ha⟩ (decVec (decFp I.field.p) (I.d 1 * I.d 2) η)) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  exact decVec_insG0 _ η ha

omit [Fact I.field.p.Prime] in
theorem insV_reD1 (hs : I.shape = rootShape) (η : FVec) {a : ℕ} (ha : a < I.d 1) :
    decVec (decFp I.field.p) I.D (insV I 1 a η) =
      reD I hs (ins1 I.d ⟨a, ha⟩ (decVec (decFp I.field.p) (I.d 0 * I.d 2) η)) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  exact decVec_insG1 _ η ha

omit [Fact I.field.p.Prime] in
theorem insV_reD2 (hs : I.shape = rootShape) (η : FVec) {a : ℕ} (ha : a < I.d 2) :
    decVec (decFp I.field.p) I.D (insV I 2 a η) =
      reD I hs (ins2 I.d ⟨a, ha⟩ (decVec (decFp I.field.p) (I.d 0 * I.d 1) η)) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  exact decVec_insG2 _ η ha

/-- The summand `B_0 ⊗ V_0`. -/
theorem comp0_eq (hs : I.shape = rootShape)
    (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (Mb : Matrix (Fin (eB C I 0)) (Fin (eB C I 0)) (ZMod I.field.p))
    (hb : bMat C I 0 * Mb = kzM M 0 * bMat C I 0)
    (k : Fin (eB C I 0)) (a : Fin (I.d 0)) :
    ∑ k', ∑ a', (Mb k' k * M 0 a' a) •
        decVec (decFp I.field.p) I.D (insV I 0 a' ((bB C I 0)[(k' : ℕ)]'k'.2)) =
      lZ I M *ᵥ decVec (decFp I.field.p) I.D (insV I 0 a ((bB C I 0)[(k : ℕ)]'k.2)) := by
  have hins : ∀ (a : Fin (I.d 0)) (k : Fin (eB C I 0)),
      decVec (decFp I.field.p) I.D (insV I 0 a ((bB C I 0)[(k : ℕ)]'k.2)) =
        ((reD I hs).toLinearMap ∘ₗ insL0 I.d a) ((bMat C I 0).col k) := fun a k => by
    rw [insV_reD0 hs _ a.2, bMat_col]; rfl
  simp only [hins]
  refine col_identity (fun a => (reD I hs).toLinearMap ∘ₗ insL0 I.d a) ((bMat C I 0).col) Mb
    (M 0) (fun w => GroupIso.kron (M 1) (M 2) *ᵥ w)
    (fun v => lZ I M *ᵥ v) (fun a w => ?_)
    (kron_col_eq (Kz := GroupIso.kron (M 1) (M 2)) hb) k a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, L_reD]
  rw [show insL0 I.d a w = ins0 I.d a w from rfl, mulVec_ins0, map_sum]
  simp only [map_smul]
  rfl

/-- The summand `B_1 ⊗ V_1`. -/
theorem comp1_eq (hs : I.shape = rootShape)
    (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (Mb : Matrix (Fin (eB C I 1)) (Fin (eB C I 1)) (ZMod I.field.p))
    (hb : bMat C I 1 * Mb = kzM M 1 * bMat C I 1)
    (k : Fin (eB C I 1)) (a : Fin (I.d 1)) :
    ∑ k', ∑ a', (Mb k' k * M 1 a' a) •
        decVec (decFp I.field.p) I.D (insV I 1 a' ((bB C I 1)[(k' : ℕ)]'k'.2)) =
      lZ I M *ᵥ decVec (decFp I.field.p) I.D (insV I 1 a ((bB C I 1)[(k : ℕ)]'k.2)) := by
  have hins : ∀ (a : Fin (I.d 1)) (k : Fin (eB C I 1)),
      decVec (decFp I.field.p) I.D (insV I 1 a ((bB C I 1)[(k : ℕ)]'k.2)) =
        ((reD I hs).toLinearMap ∘ₗ insL1 I.d a) ((bMat C I 1).col k) := fun a k => by
    rw [insV_reD1 hs _ a.2, bMat_col]; rfl
  simp only [hins]
  refine col_identity (fun a => (reD I hs).toLinearMap ∘ₗ insL1 I.d a) ((bMat C I 1).col) Mb
    (M 1) (fun w => GroupIso.kron (M 0) (M 2) *ᵥ w)
    (fun v => lZ I M *ᵥ v) (fun a w => ?_)
    (kron_col_eq (Kz := GroupIso.kron (M 0) (M 2)) hb) k a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, L_reD]
  rw [show insL1 I.d a w = ins1 I.d a w from rfl, mulVec_ins1, map_sum]
  simp only [map_smul]
  rfl

/-- The summand `B_2 ⊗ V_2`. -/
theorem comp2_eq (hs : I.shape = rootShape)
    (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (Mb : Matrix (Fin (eB C I 2)) (Fin (eB C I 2)) (ZMod I.field.p))
    (hb : bMat C I 2 * Mb = kzM M 2 * bMat C I 2)
    (k : Fin (eB C I 2)) (a : Fin (I.d 2)) :
    ∑ k', ∑ a', (Mb k' k * M 2 a' a) •
        decVec (decFp I.field.p) I.D (insV I 2 a' ((bB C I 2)[(k' : ℕ)]'k'.2)) =
      lZ I M *ᵥ decVec (decFp I.field.p) I.D (insV I 2 a ((bB C I 2)[(k : ℕ)]'k.2)) := by
  have hins : ∀ (a : Fin (I.d 2)) (k : Fin (eB C I 2)),
      decVec (decFp I.field.p) I.D (insV I 2 a ((bB C I 2)[(k : ℕ)]'k.2)) =
        ((reD I hs).toLinearMap ∘ₗ insL2 I.d a) ((bMat C I 2).col k) := fun a k => by
    rw [insV_reD2 hs _ a.2, bMat_col]; rfl
  simp only [hins]
  refine col_identity (fun a => (reD I hs).toLinearMap ∘ₗ insL2 I.d a) ((bMat C I 2).col) Mb
    (M 2) (fun w => GroupIso.kron (M 0) (M 1) *ᵥ w)
    (fun v => lZ I M *ᵥ v) (fun a w => ?_)
    (kron_col_eq (Kz := GroupIso.kron (M 0) (M 1)) hb) k a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, L_reD]
  rw [show insL2 I.d a w = ins2 I.d a w from rfl, mulVec_ins2, map_sum]
  simp only [map_smul]
  rfl

/-- **`𝒥` is equivariant** (`tensor:pairing-map-its-parameters`): `𝒥 L'_h = L_h 𝒥` when the matrices `M'` on
`V_0, V_1, V_2, B_0, B_1, B_2` agree with `M` on `V_0, V_1, V_2` and restrict `M_j ⊗ M_l` to
`B_i`. -/
theorem jM_mul (hs : I.shape = rootShape)
    (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (M' : (i : ℕ) → Matrix (Fin ((jzInst C I).d i)) (Fin ((jzInst C I).d i)) (ZMod I.field.p))
    (h0 : M' 0 = M 0) (h1 : M' 1 = M 1) (h2 : M' 2 = M 2)
    (Mb0 : Matrix (Fin (eB C I 0)) (Fin (eB C I 0)) (ZMod I.field.p)) (h3 : M' 3 = Mb0)
    (hb0 : bMat C I 0 * Mb0 = kzM M 0 * bMat C I 0)
    (Mb1 : Matrix (Fin (eB C I 1)) (Fin (eB C I 1)) (ZMod I.field.p)) (h4 : M' 4 = Mb1)
    (hb1 : bMat C I 1 * Mb1 = kzM M 1 * bMat C I 1)
    (Mb2 : Matrix (Fin (eB C I 2)) (Fin (eB C I 2)) (ZMod I.field.p)) (h5 : M' 5 = Mb2)
    (hb2 : bMat C I 2 * Mb2 = kzM M 2 * bMat C I 2) :
    jM C I * lS C I M' = lZ I M * jM C I := by
  have hD : I.D = zDim I := by
    rw [QTMTInst.D, hs, GroupIso.W4Deep.shapeDim_root]; rfl
  have key : ∀ t, (jM C I * lS C I M').col t = (lZ I M * jM C I).col t := by
    refine sIdx_cases C I (fun k a => ?_) (fun k a => ?_) (fun k a => ?_)
    · rw [col_mul, mul_col, jM_col0 hD, ← comp0_eq hs M Mb0 hb0 k a]
      refine (sum_shapeMat_castAdd I.field.p (jzInst C I).d M' [⟨3, false, 0⟩, ⟨0, false, 0⟩] [[⟨4, false, 0⟩, ⟨1, false, 0⟩], [⟨5, false, 0⟩, ⟨2, false, 0⟩]]
        (jM C I).col _).trans ?_
      refine (sum_comp2 I.field.p (jzInst C I).d M' ⟨3, false, 0⟩ ⟨0, false, 0⟩ _ k a).trans ?_
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [factorMat_plain, factorMat_plain, h0, h3]
      exact congrArg _ (jM_col0 hD k' a')
    · rw [col_mul, mul_col, jM_col1 hD, ← comp1_eq hs M Mb1 hb1 k a]
      refine (sum_shapeMat_natAdd I.field.p (jzInst C I).d M' [⟨3, false, 0⟩, ⟨0, false, 0⟩] [[⟨4, false, 0⟩, ⟨1, false, 0⟩], [⟨5, false, 0⟩, ⟨2, false, 0⟩]]
        (jM C I).col _).trans ?_
      refine (sum_shapeMat_castAdd I.field.p (jzInst C I).d M' [⟨4, false, 0⟩, ⟨1, false, 0⟩] [[⟨5, false, 0⟩, ⟨2, false, 0⟩]] _ _).trans ?_
      refine (sum_comp2 I.field.p (jzInst C I).d M' ⟨4, false, 0⟩ ⟨1, false, 0⟩ _ k a).trans ?_
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [factorMat_plain, factorMat_plain, h1, h4]
      exact congrArg _ (jM_col1 hD k' a')
    · rw [col_mul, mul_col, jM_col2 hD, ← comp2_eq hs M Mb2 hb2 k a]
      refine (sum_shapeMat_natAdd I.field.p (jzInst C I).d M' [⟨3, false, 0⟩, ⟨0, false, 0⟩] [[⟨4, false, 0⟩, ⟨1, false, 0⟩], [⟨5, false, 0⟩, ⟨2, false, 0⟩]]
        (jM C I).col _).trans ?_
      refine (sum_shapeMat_natAdd I.field.p (jzInst C I).d M' [⟨4, false, 0⟩, ⟨1, false, 0⟩] [[⟨5, false, 0⟩, ⟨2, false, 0⟩]] _ _).trans ?_
      refine (sum_shapeMat_castAdd I.field.p (jzInst C I).d M' [⟨5, false, 0⟩, ⟨2, false, 0⟩] [] _ _).trans ?_
      refine (sum_comp2 I.field.p (jzInst C I).d M' ⟨5, false, 0⟩ ⟨2, false, 0⟩ _ k a).trans ?_
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [factorMat_plain, factorMat_plain, h2, h5]
      exact congrArg _ (jM_col2 hD k' a')
  ext z t
  exact congrFun (key t) z

end Equiv

end GroupIso.W16Jz
