import GroupIso.Classical.Alg.Cogen.W5.UnivSums

/-!
# The odd-characteristic cogenerator: scalar matrices in the chain components

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`, `family:odd-target-models`), namespace
`GroupIso.Classical.W5Cogen`. The matrices `X ∈ F_p[θ_i]` placed in a chain component are fixed by
`D`, lie in the numerator, and their block maps are scalar matrices over `L_i`: `θ_i ↦` the root of
`L_i` (`linMat_pow`, `linMat_smul_one`, `linMat_sub`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W4Cogen GroupIso.MatrixGroup

variable (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)

/-! ### Matrices over `L_i` of polynomials in `θ_i` -/

section Lin

variable [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)]

include hI hi in
theorem linMat_pow (s : ℕ) : (coordOK I hI hi).linMat
    (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s) =
      AdjoinRoot.root (coordField I.p (iPoly I i)).toPoly ^ s • 1 := by
  refine (coordOK I hI hi).linMat_eq (fun y => ?_) (pow_mul_comm' _ _)
  induction s generalizing y with
  | zero => simp
  | succ s ih =>
    rw [show decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ (s + 1) =
        decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) *
          decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s from pow_succ' _ _,
      ← Matrix.mulVec_mulVec, (coordOK I hI hi).theta, ← ih]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, pow_succ', mul_smul]

include hI hi in
theorem linMat_smul_one (c : ZMod I.p) : (coordOK I hI hi).linMat
    (c • (1 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) =
      algebraMap (ZMod I.p) (coordField I.p (iPoly I i)).K c • 1 := by
  refine (coordOK I hI hi).linMat_eq (fun y => ?_) (by simp)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← CoordOK.equiv_apply (coordOK I hI hi), ← CoordOK.equiv_apply (coordOK I hI hi),
    LinearEquiv.map_smul, algebraMap_smul]

include hI hi in
theorem linMat_sub {A B : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)} :
    (coordOK I hI hi).linMat (A - B) = (coordOK I hI hi).linMat A - (coordOK I hI hi).linMat B := by
  ext x y
  simp only [CoordOK.linMat, Matrix.of_apply, Matrix.sub_apply, CoordOK.conj_apply,
    Matrix.sub_mulVec, ← CoordOK.equiv_apply (coordOK I hI hi), map_sub, Pi.sub_apply]

end Lin

end GroupIso.Classical.W5Cogen

/-! ### Matrices placed in a chain component -/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W4Cogen GroupIso.MatrixGroup

variable (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid)

/-- The index of the chain component `m`. -/
def jm {m : ℕ} (hm : m < 2 * I.t) : Fin (univM I).s :=
  ⟨I.shape.length + m, by rw [univM_s, length_extZ]; omega⟩

omit [Fact I.p.Prime] in
theorem univComp_jm {m : ℕ} (hm : m < 2 * I.t) :
    univComp I (jm I hm) = [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] :=
  extZ_getElem_chain I hm

omit [Fact I.p.Prime] in
theorem compDim_jm {m : ℕ} (hm : m < 2 * I.t) :
    compDim I.d (univComp I (jm I hm)) = I.d (m % I.t) * I.d (m % I.t) := by
  rw [univComp_jm]; simp [compDim]

theorem univNj_jm {m : ℕ} (hm : m < 2 * I.t) :
    univNj I (jm I hm) = numChain I (m % I.t) _ := by
  simp only [univNj, univN, jm, show ¬ (I.shape.length + m < I.shape.length) by omega,
    Nat.add_sub_cancel_left]
  exact ite_eq_right not_false

theorem univC_jm {m : ℕ} (hm : m < 2 * I.t) (g : I.grp)
    (w : Fin (compDim I.d (univComp I (jm I hm))) → ZMod I.p) :
    unvecM I (I.d (m % I.t)) (univC I (jm I hm) g *ᵥ w) =
      ((I.natGL (m % I.t) g : GL _ _) : Matrix _ _ (ZMod I.p)) * unvecM I (I.d (m % I.t)) w *
        ((I.natGL (m % I.t) g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
  have key : ∀ c', c' = [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] →
      ∀ (w : Fin (compDim I.d c') → ZMod I.p), unvecM I (I.d (m % I.t))
        (compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) :
          Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) c' *ᵥ w) =
        ((I.natGL (m % I.t) g : GL _ _) : Matrix _ _ (ZMod I.p)) * unvecM I (I.d (m % I.t)) w *
          ((I.natGL (m % I.t) g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
    rintro c' rfl w
    ext x y
    have := compMat_mulVec I g [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] (by simp)
      (unvecM I (I.d (m % I.t)) w) w (fun _ _ => rfl) x y
    refine this.trans ?_
    have hZ : ((dualHom (I.d (m % I.t)) (compX I [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] g) :
        GL _ _) : Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t))) (ZMod I.p))ᵀ =
        ((I.natGL (m % I.t) g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
      show ((dualHom (I.d (m % I.t)) (dualHom (I.d (m % I.t)) (dualHom (I.d (m % I.t))
        (I.natGL (m % I.t) g))) : GL _ _) : Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t)))
          (ZMod I.p))ᵀ = _
      rw [W3Cogen.dualHom_dualHom, dualHom_val_transpose, ← map_inv]
    exact congrFun (congrFun (congrArg (fun Z => ((I.natGL (m % I.t) g : GL _ _) :
      Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t))) (ZMod I.p)) *
        unvecM I (I.d (m % I.t)) w * Z) hZ) x) y
  exact key _ (univComp_jm I hm) w

theorem blkV_placeV_self {P : ℕ} {d : ℕ → ℕ} (Z : TensorShape) {j : ℕ} (hj : j < Z.length)
    (u : Fin (compDim d Z[j]) → ZMod P) : blkV Z j hj (placeV Z j hj u) = u := by
  funext r; rw [blkV_placeV Z hj hj, ite_eq_left rfl, vget_of_lt _ r.2]

theorem blkV_placeV_ne {P : ℕ} {d : ℕ → ℕ} (Z : TensorShape) {j j' : ℕ} (hj : j < Z.length)
    (hj' : j' < Z.length) (h : j' ≠ j) (u : Fin (compDim d Z[j]) → ZMod P) :
    blkV Z j' hj' (placeV Z j hj u) = 0 := by
  funext r; rw [blkV_placeV Z hj hj', ite_eq_right h]; rfl

/-- `X` placed in the chain component `m` (of the factor `i = m mod t`). -/
noncomputable def placedX {m : ℕ} (hm : m < 2 * I.t) (i : ℕ)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) : Fin (shapeDim I.d (extZ I)) → ZMod I.p :=
  placeV (extZ I) (jm I hm) (extZ_idx I _) (vecU (I.d i) _ X)

include hI in
theorem placedX_mem {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hX : decMat (decFp I.p) _ _ (iθ I i) * X = X * decMat (decFp I.p) _ _ (iθ I i)) :
    placedX I hm i X ∈ univNI I := by
  subst hi
  refine univ_hNI2 I hI _ _ _ ?_
  change _ ∈ univNj I (jm I hm)
  rw [univNj_jm]
  show _ * unvecM I _ _ = unvecM I _ _ * _
  rw [unvecM_vecU I _ _ (by rw [compDim_jm])]
  exact hX

theorem placedX_fixed {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hX : ∀ g : I.grp, ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * X =
      X * ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) (g : I.grp) :
    ((rhoN I _ rfl g : GL _ _) : Matrix (Fin (shapeDim I.d (extZ I)))
      (Fin (shapeDim I.d (extZ I))) (ZMod I.p)) *ᵥ placedX I hm i X = placedX I hm i X := by
  subst hi
  refine ext_blkV (extZ I) fun j hj r => ?_
  have hj' : j < (univM I).s := by rw [univM_s]; exact hj
  have := univ_hρ I g (placedX I hm (m % I.t) X) ⟨j, hj'⟩
  change blkV (extZ I) j hj _ = univC I ⟨j, hj'⟩ g *ᵥ blkV (extZ I) j hj _ at this
  rw [this]
  by_cases hjj : j = (jm I hm : ℕ)
  · subst hjj
    simp only [placedX]
    rw [blkV_placeV_self]
    have hcd := compDim_jm I hm
    have e : univC I (jm I hm) g *ᵥ vecU (I.d (m % I.t)) _ X = vecU (I.d (m % I.t)) _ X := by
      rw [← vecU_unvecM I _ _ hcd (univC I (jm I hm) g *ᵥ _), univC_jm,
        unvecM_vecU I _ _ hcd.ge]
      congr 1
      rw [hX, Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        Matrix.mul_one]
    exact congrFun e r
  · simp only [placedX]
    rw [blkV_placeV_ne _ _ _ hjj, Matrix.mulVec_zero]

end GroupIso.Classical.W5Cogen
