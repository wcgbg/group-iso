import GroupIso.GroupIsoSec.ModuleTransport.LiftCohDefs
import GroupIso.GroupIsoSec.ModuleTransport.LiftOne

/-!
# Coordinates for the instance of `group:h1-transport` on `Hom(V, U)`

`group:lifting-the-triples`, in the proof of `group:module-transport`, and the cochain conventions of
`group:cohomology-problem` (`group:problem-and-main-results`). Mathematical facts, independent of the listed
instance `ModAlg4.liftInst`, used to read it in coordinates:

* block upper triangular matrices `[[u, t], [0, v]]` multiply blockwise (`blockMat_mul`), and their
  blocks are determined (`blockMat_inj`); for a block upper triangular representation the upper
  right blocks satisfy `C(qr) = A(q) C(r) + C(q) B(r)` (`upperRight_mul_of`);
* the tensor module `U ⊗ V^*` (`homShape`) has coordinates `Fin s × Fin t` (`homIdx`), in which
  its matrix acts by `T ↦ M₀ T M₁⁻¹` (`shapeMat_homIdx_mulVec`), the action `q · t = θ_U(q) t
  θ_V(q)⁻¹` on `Hom(V, U)` of `GroupIso.homAct`;
* the coboundary in degrees zero and one (`cobdry_zero_apply`, `cobdry_one_apply`);
* the matrix form of the cocycles of `ModuleCompat.lean`: `z(q) = C(q) B(q)⁻¹` is a 1-cocycle
  (`isZ1_blockCocycle`, `BlockRep.z_mul`), and so is the pullback `u⁻¹ z'(σ q) v` along a pair
  of intertwiners (`isZ1_pullback`, `pullback_cocycle`);
* index arithmetic and sums with indicators, for the listed matrix of `δ`.
-/

namespace GroupIso.GroupIsoSec.ModAlg5

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3 Matrix

/-! ### Block upper triangular matrices -/

section Blocks

variable {K : Type*} [Field K] {a s : ℕ}

/-- Block upper triangular matrices multiply blockwise. -/
theorem blockMat_mul (hs : s ≤ a) (u u' : Matrix (Fin s) (Fin s) K)
    (t t' : Matrix (Fin s) (Fin (a - s)) K) (v v' : Matrix (Fin (a - s)) (Fin (a - s)) K) :
    blockMat s u t v * blockMat s u' t' v' = blockMat s (u * u') (u * t' + t * v') (v * v') := by
  rw [blockMat_eq_submatrix hs, blockMat_eq_submatrix hs, blockMat_eq_submatrix hs,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

/-- The blocks of a block upper triangular matrix are determined by it. -/
theorem blockMat_inj (hs : s ≤ a) {u u' : Matrix (Fin s) (Fin s) K}
    {t t' : Matrix (Fin s) (Fin (a - s)) K} {v v' : Matrix (Fin (a - s)) (Fin (a - s)) K}
    (h : blockMat s u t v = blockMat (a := a) s u' t' v') : u = u' ∧ t = t' ∧ v = v' :=
  ⟨by rw [← blockMat_upperLeft hs u t v, h, blockMat_upperLeft hs],
    by rw [← blockMat_upperRight hs u t v, h, blockMat_upperRight hs],
    by rw [← blockMat_lowerRight u t v, h, blockMat_lowerRight]⟩

/-- **The upper right blocks of a block upper triangular representation**: if `X(qr) = X(q) X(r)`
with vanishing lower left blocks, then `C(qr) = A(q) C(r) + C(q) B(r)` for the blocks
`X = [[A, C], [0, B]]`. -/
theorem upperRight_mul_of {G : Type*} [Mul G] (hs : s ≤ a) {X : G → Matrix (Fin a) (Fin a) K}
    (hX : ∀ q r, X (q * r) = X q * X r) (hZ : ∀ q, LowerZero s (X q)) (q r : G) :
    upperRight s (X (q * r)) =
      upperLeft s (X q) * upperRight s (X r) + upperRight s (X q) * lowerRight s (X r) := by
  have h := hX q r
  rw [← blockMat_eq hs (hZ (q * r)), ← blockMat_eq hs (hZ q), ← blockMat_eq hs (hZ r),
    blockMat_mul hs] at h
  exact (blockMat_inj hs h).2.1

end Blocks

/-! ### The tensor module `U ⊗ V^*` -/

section Shape

/-- The shape `U ⊗ V^*` of `Hom(V, U)`, with `U = V_0` and `V = V_1`. -/
abbrev homShape : TensorShape := [[⟨0, false, 0⟩, ⟨1, true, 0⟩]]

theorem homShape_dim (d : ℕ → ℕ) : d 0 * d 1 = shapeDim d homShape := by
  simp [shapeDim, compDim]

/-- The coordinates of `U ⊗ V^*`: the pair `(i, j)` at `i · dim V + j`. -/
def homIdx (d : ℕ → ℕ) : Fin (d 0) × Fin (d 1) ≃ Fin (shapeDim d homShape) :=
  finProdFinEquiv.trans (finCongr (homShape_dim d))

theorem homIdx_val (d : ℕ → ℕ) (x : Fin (d 0) × Fin (d 1)) :
    (homIdx d x : ℕ) = x.2 + d 1 * x.1 := rfl

variable {K : Type*} [CommRing K]

theorem kron_apply_finProd {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i i' : Fin a) (j j' : Fin b) :
    kron A B (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = A i i' * B j j' := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

theorem blockSum_apply_castAdd' {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (i j : Fin a) :
    blockSum A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [blockSum, finSumFinEquiv_symm_apply_castAdd]

/-- **The matrix of `U ⊗ V^*`**: the entry at `((i, j), (i', j'))` is `M₀(i, i') (M₁⁻¹)(j', j)`. -/
theorem shapeMat_homIdx (p : ℕ) (d : ℕ → ℕ) (M : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) K)
    (i i' : Fin (d 0)) (j j' : Fin (d 1)) :
    shapeMat p d M homShape (homIdx d (i, j)) (homIdx d (i', j')) = M 0 i i' * (M 1)⁻¹ j' j := by
  have e : ∀ x : Fin (d 0) × Fin (d 1), homIdx d x =
      (Fin.castAdd 0 (finProdFinEquiv (x.1, finProdFinEquiv (x.2, (0 : Fin 1)))) :
        Fin (d 0 * (d 1 * 1) + 0)) := by
    intro x
    ext
    simp only [homIdx_val, Fin.val_castAdd, finProdFinEquiv_apply_val, Fin.val_zero, zero_add,
      mul_one, one_mul]
  rw [e, e]
  refine (blockSum_apply_castAdd' (a := d 0 * (d 1 * 1)) (b := 0)
    (kron (factorMat p d M ⟨0, false, 0⟩) (kron (factorMat p d M ⟨1, true, 0⟩) 1)) 1 _ _).trans ?_
  rw [kron_apply_finProd, kron_apply_finProd]
  simp [factorMat]

/-- **The action on `U ⊗ V^*` in coordinates**: `T ↦ M₀ T M₁⁻¹`. -/
theorem shapeMat_homIdx_mulVec (p : ℕ) (d : ℕ → ℕ)
    (M : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) K) (v : Fin (shapeDim d homShape) → K)
    (i : Fin (d 0)) (j : Fin (d 1)) :
    (shapeMat p d M homShape *ᵥ v) (homIdx d (i, j)) =
      (M 0 * (Matrix.of fun i' j' => v (homIdx d (i', j'))) * (M 1)⁻¹) i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (homIdx d).sum_comp, Fintype.sum_prod_type]
  simp only [shapeMat_homIdx, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

end Shape

/-! ### The coboundary in degrees zero and one -/

section Cobdry

variable {G V : Type*} [Group G] [AddCommGroup V] (L : G → V →+ V)

theorem cobdry_zero_apply (u : (Fin 0 → G) → V) (g : Fin 1 → G) :
    cobdry L u g = L (g 0) (u ![]) - u ![] := by
  have e1 : (fun i : Fin 0 => g i.succ) = ![] := funext fun i => i.elim0
  have e2 : (fun i : Fin 0 => g i.castSucc) = ![] := funext fun i => i.elim0
  simp only [cobdry, Finset.univ_eq_empty, Finset.sum_empty, e1, e2]
  simp
  abel

theorem cobdry_one_apply (u : (Fin 1 → G) → V) (g : Fin 2 → G) :
    cobdry L u g = L (g 0) (u ![g 1]) - u ![g 0 * g 1] + u ![g 0] := by
  have e1 : (fun i : Fin 1 => g i.succ) = ![g 1] := by
    funext i; fin_cases i; rfl
  have e2 : Fin.contractNth (Fin.castSucc (0 : Fin 1)) (· * ·) g = ![g 0 * g 1] := by
    funext i; fin_cases i; rfl
  have e4 : (fun i : Fin 1 => g i.castSucc) = ![g 0] := by
    funext i; fin_cases i; rfl
  simp only [cobdry, Fin.sum_univ_one, e1, e2, e4]
  simp
  abel

theorem fin_one_eta {α : Type*} (q : Fin 1 → α) : q = ![q 0] := by
  funext i; fin_cases i; rfl

theorem fin_two_eta {α : Type*} (q : Fin 2 → α) : q = ![q 0, q 1] := by
  funext i; fin_cases i <;> rfl

end Cobdry

/-! ### Cocycles on `Hom(V, U)` in matrix form -/

section Cocycles

variable {G : Type*} [Group G] {K : Type*} [Field K] {s t : ℕ}

/-- The 1-cocycle condition `F(qr) = F(q) + A(q) F(r) B(q)⁻¹` for the action
`q · T = A(q) T B(q)⁻¹` on `s × t` matrices (`GroupIso.homAct`). -/
def IsZ1 (A : G → Matrix (Fin s) (Fin s) K) (B : G → Matrix (Fin t) (Fin t) K)
    (F : G → Matrix (Fin s) (Fin t) K) : Prop :=
  ∀ q r, F (q * r) = F q + A q * F r * B q⁻¹

theorem hom_mul_inv {n : ℕ} (B : G →* Matrix (Fin n) (Fin n) K) (q : G) : B q * B q⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem hom_inv_mul {n : ℕ} (B : G →* Matrix (Fin n) (Fin n) K) (q : G) : B q⁻¹ * B q = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem hom_nonsing_inv {n : ℕ} (B : G →* Matrix (Fin n) (Fin n) K) (q : G) :
    (B q)⁻¹ = B q⁻¹ :=
  Matrix.inv_eq_right_inv (hom_mul_inv B q)

/-- **`z(q) = C(q) B(q)⁻¹` is a cocycle** (`BlockRep.z_mul`, `group:lifting-the-triples`), when
`C(qr) = A(q) C(r) + C(q) B(r)`. -/
theorem isZ1_blockCocycle (A : G →* Matrix (Fin s) (Fin s) K) (B : G →* Matrix (Fin t) (Fin t) K)
    {C : G → Matrix (Fin s) (Fin t) K} (hC : ∀ q r, C (q * r) = A q * C r + C q * B r) :
    IsZ1 A B (fun q => C q * B q⁻¹) := by
  intro q r
  simp only
  rw [hC, _root_.mul_inv_rev, map_mul, Matrix.add_mul]
  have e : C q * B r * (B r⁻¹ * B q⁻¹) = C q * B q⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B r), hom_mul_inv, Matrix.one_mul]
  rw [e, add_comm]
  simp only [Matrix.mul_assoc]

/-- **The pullback of a cocycle along intertwiners is a cocycle** (`pullback_cocycle`, `group:lifting-the-triples`): if `u A(q) = A'(σ q) u` and `v B(q) = B'(σ q) v` with `u` invertible, then
`q ↦ u⁻¹ z'(σ q) v` is a cocycle for `(A, B)` whenever `z'` is one for `(A', B')`. -/
theorem isZ1_pullback {A : G →* Matrix (Fin s) (Fin s) K} {B : G →* Matrix (Fin t) (Fin t) K}
    {A' : G →* Matrix (Fin s) (Fin s) K} {B' : G →* Matrix (Fin t) (Fin t) K} (σ : G →* G)
    (u : GL (Fin s) K) (v : Matrix (Fin t) (Fin t) K) (hu : ∀ q, u.val * A q = A' (σ q) * u.val)
    (hv : ∀ q, v * B q = B' (σ q) * v) {z' : G → Matrix (Fin s) (Fin t) K}
    (hz : IsZ1 A' B' z') :
    IsZ1 A B (fun q => (u⁻¹ : GL (Fin s) K).val * z' (σ q) * v) := by
  intro q r
  simp only
  have hu' : (u⁻¹ : GL (Fin s) K).val * A' (σ q) = A q * (u⁻¹ : GL (Fin s) K).val :=
    calc (u⁻¹ : GL (Fin s) K).val * A' (σ q)
        = (u⁻¹ : GL (Fin s) K).val * A' (σ q) * (u.val * (u⁻¹ : GL (Fin s) K).val) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = (u⁻¹ : GL (Fin s) K).val * (A' (σ q) * u.val) * (u⁻¹ : GL (Fin s) K).val := by
          simp only [Matrix.mul_assoc]
      _ = (u⁻¹ : GL (Fin s) K).val * (u.val * A q) * (u⁻¹ : GL (Fin s) K).val := by rw [hu q]
      _ = ((u⁻¹ : GL (Fin s) K).val * u.val) * A q * (u⁻¹ : GL (Fin s) K).val := by
          simp only [Matrix.mul_assoc]
      _ = A q * (u⁻¹ : GL (Fin s) K).val := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hv' : B' ((σ q)⁻¹) * v = v * B q⁻¹ := by
    rw [hv q⁻¹, map_inv σ q]
  rw [map_mul, hz, Matrix.mul_add, Matrix.add_mul]
  congr 1
  calc (u⁻¹ : GL (Fin s) K).val * (A' (σ q) * z' (σ r) * B' ((σ q)⁻¹)) * v
      = ((u⁻¹ : GL (Fin s) K).val * A' (σ q)) * z' (σ r) * (B' ((σ q)⁻¹) * v) := by
        simp only [Matrix.mul_assoc]
    _ = (A q * (u⁻¹ : GL (Fin s) K).val) * z' (σ r) * (v * B q⁻¹) := by rw [hu', hv']
    _ = A q * ((u⁻¹ : GL (Fin s) K).val * z' (σ r) * v) * B q⁻¹ := by
        simp only [Matrix.mul_assoc]

end Cocycles

/-! ### Index arithmetic and sums with indicators -/

section Index

theorem idx1_lt {n D q j : ℕ} (hq : q < n) (hj : j < D) : q * D + j < n * D := by
  calc q * D + j < q * D + D := by omega
    _ = (q + 1) * D := by ring
    _ ≤ n * D := Nat.mul_le_mul_right _ hq

theorem idx2_lt {n D q r j : ℕ} (hq : q < n) (hr : r < n) (hj : j < D) :
    (q * n + r) * D + j < n * n * D := by
  have h1 : q * n + r + 1 ≤ n * n := by nlinarith
  calc (q * n + r) * D + j < (q * n + r) * D + D := by omega
    _ = (q * n + r + 1) * D := by ring
    _ ≤ n * n * D := Nat.mul_le_mul_right _ h1

theorem div_mod_mul_add {D x i : ℕ} (hi : i < D) : (x * D + i) / D = x ∧ (x * D + i) % D = i := by
  have hD : 0 < D := by omega
  constructor
  · rw [mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt hi, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem decode2 {n D q r j : ℕ} (hr : r < n) (hj : j < D) :
    ((q * n + r) * D + j) / D / n = q ∧ ((q * n + r) * D + j) / D % n = r ∧
      ((q * n + r) * D + j) % D = j := by
  obtain ⟨h1, h2⟩ := div_mod_mul_add (x := q * n + r) hj
  obtain ⟨h3, h4⟩ := div_mod_mul_add (x := q) hr
  rw [h1, h3, h4]
  exact ⟨rfl, rfl, h2⟩

theorem encode1 {n D c : ℕ} (hc : c < n * D) : c / D < n ∧ c % D < D ∧ c / D * D + c % D = c := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hc
    · exact h
  refine ⟨(Nat.div_lt_iff_lt_mul hD).2 hc, Nat.mod_lt _ hD, ?_⟩
  rw [Nat.div_add_mod' c D]

theorem encode2 {n D c : ℕ} (hc : c < n * n * D) :
    c / D / n < n ∧ c / D % n < n ∧ c % D < D ∧ (c / D / n * n + c / D % n) * D + c % D = c := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hc
    · exact h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hc
    · exact h
  have hcD : c / D < n * n := (Nat.div_lt_iff_lt_mul hD).2 hc
  refine ⟨(Nat.div_lt_iff_lt_mul hn).2 hcD, Nat.mod_lt _ hn, Nat.mod_lt _ hD, ?_⟩
  rw [Nat.div_add_mod' (c / D) n, Nat.div_add_mod' c D]

end Index

section Sums

variable {R : Type*} [CommRing R]

theorem sum_add3_mul {N : ℕ} (f g h W : Fin N → R) :
    ∑ c, (f c + g c + h c) * W c = ∑ c, f c * W c + ∑ c, g c * W c + ∑ c, h c * W c := by
  simp only [add_mul, Finset.sum_add_distrib]

theorem sum_ite_val_eq {N : ℕ} (idx : ℕ) (hidx : idx < N) (k : R) (W : Fin N → R) :
    ∑ c : Fin N, (if (c : ℕ) = idx then k else 0) * W c = k * W ⟨idx, hidx⟩ := by
  rw [Finset.sum_eq_single ⟨idx, hidx⟩]
  · simp
  · intro c _ hc
    rw [ite_eq_right (fun h => hc (Fin.ext h)), zero_mul]
  · simp

theorem sum_blk_eq {M D s : ℕ} (hs : s < M) (g : ℕ → R) (W : Fin (M * D) → R) :
    ∑ c : Fin (M * D), (if (c : ℕ) / D = s then g ((c : ℕ) % D) else 0) * W c =
      ∑ j : Fin D, g j * W ⟨s * D + j, idx1_lt hs j.2⟩ := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single ⟨s, hs⟩]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((finProdFinEquiv (⟨s, hs⟩, j) : Fin (M * D)) : ℕ) = s * D + j := by
      rw [finProdFinEquiv_apply_val]; ring
    obtain ⟨h1, h2⟩ := div_mod_mul_add (x := s) j.2
    rw [hj, h1, ite_eq_left rfl, h2]
    congr 2
    exact Fin.ext hj
  · intro r _ hr
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ((finProdFinEquiv (r, j) : Fin (M * D)) : ℕ) = r * D + j := by
      rw [finProdFinEquiv_apply_val]; ring
    obtain ⟨h1, -⟩ := div_mod_mul_add (x := (r : ℕ)) j.2
    rw [hj, h1, ite_eq_right (fun h => hr (Fin.ext h)), zero_mul]
  · simp

end Sums

theorem natCast_pred_self {p : ℕ} [Fact p.Prime] : ((p - 1 : ℕ) : ZMod p) = -1 := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [Nat.cast_sub hp.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

end GroupIso.GroupIsoSec.ModAlg5
