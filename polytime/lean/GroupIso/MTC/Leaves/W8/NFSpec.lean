import GroupIso.MTC.Leaves.W8.NFAlg
import Mathlib.FieldTheory.Finite.Basic

/-!
# Normal forms of `σt`-symmetric matrices: correctness

For `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`). `SInv x σ (k, P)`: `P` is invertible,
`k ≤ r`, `k` is even in the alternating case, and `P^{σt} B P` has the rows of the normal form
`nfMat σ B` below `k`. Each step of `stepL` preserves it (`stepL_spec`, from `pairL_spec`,
`caseD_spec`, `caseH_spec` and the steps of `NFSteps.lean`) and increases `k`; after the run,
`k = r` (`nfAlg_spec`).
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

/-! ### The field `F_{2^f}` -/

section Field

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem ringHom_zmod_smul (hF : F.Valid) (τ : F.K →+* F.K) (c : ZMod F.p) (y : F.K) :
    τ (c • y) = c • τ y := by
  have := Fact.mk hF.prime
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod (τ.comp (algebraMap _ _))
    (algebraMap (ZMod F.p) F.K))) c

variable [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

theorem pow_two_pow_sub_one (hF : F.Valid) (hp : F.p = 2) {a : F.K} (ha : a ≠ 0) :
    a ^ (2 ^ F.deg - 1) = 1 := by
  let _ : Fintype F.K := Fintype.ofEquiv _ (coord hF).symm.toEquiv
  have hcard : Fintype.card F.K = 2 ^ F.deg := by
    rw [Module.card_fintype (powBasis hF), ZMod.card, Fintype.card_fin, hp]
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one a ha

/-- `(a^m)^2 a = 1` for `m = 2^{f-1} - 1`, `a ≠ 0`. -/
theorem isq_sq_mul (hF : F.Valid) (hp : F.p = 2) {a : F.K} (ha : a ≠ 0) :
    a ^ (2 ^ (F.deg - 1) - 1) * a ^ (2 ^ (F.deg - 1) - 1) * a = 1 := by
  rw [← pow_add, ← pow_succ, ← pow_two_pow_sub_one hF hp ha]
  congr 1
  have h1 := hF.deg_pos
  have h2 : 2 ^ F.deg = 2 * 2 ^ (F.deg - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : 1 ≤ 2 ^ (F.deg - 1) := Nat.one_le_two_pow
  omega

/-- In the Hermitian case, `t d + (t d)^σ ≠ 0` for some `t = θ^l` (`lem:semisimple-quotient`). -/
theorem exists_trace_ne (hF : F.Valid) (h2 : (2 : F.K) = 0) {σ : F.K →+* F.K}
    (hσ : σ ≠ RingHom.id F.K) {d : F.K} (hd : d ≠ 0) :
    ∃ l < F.deg, d * θ ^ l + σ (d * θ ^ l) ≠ 0 := by
  by_contra h
  push Not at h
  have hall : ∀ y, d * y + σ (d * y) = 0 := by
    intro y
    rw [← (powBasis hF).sum_repr y, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm, ringHom_zmod_smul hF, ← smul_add, powBasis_apply, h i i.isLt, smul_zero]
  refine hσ (RingHom.ext fun z => ?_)
  have := hall (d⁻¹ * z)
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul] at this
  rw [RingHom.id_apply]
  have hz : z + z = 0 := two_mul_eq_zero h2 z
  calc σ z = σ z + (z + z) := by rw [hz, add_zero]
    _ = (z + σ z) + z := by ring
    _ = z := by rw [this, zero_add]

end Field

/-! ### The invariant -/

section Spec

variable {x : HermInst} (hx : x.Valid) {σ : x.F.K →+* x.F.K} (hσ : x.SigOK σ)

/-- The invariant of the reduction. -/
def SInv (x : HermInst) (σ : x.F.K →+* x.F.K) (st : ℕ × FMat) : Prop :=
  IsUnit (x.dM st.2) ∧ Inv (nfMat σ (x.dM x.B)) (gram σ st.2) st.1 ∧ st.1 ≤ x.r ∧
    (IsAltF σ (x.dM x.B) → Even st.1)

theorem isUnit_mat_iff {n : ℕ} {K : Type*} [CommRing K] (M : Matrix (Fin n) (Fin n) K) :
    IsUnit M ↔ IsUnit M.det := Matrix.isUnit_iff_isUnit_det M

theorem exists_ne_of_isUnit {n : ℕ} {K : Type*} [Field K] {M : Matrix (Fin n) (Fin n) K}
    (hM : IsUnit M) (i : Fin n) : ∃ j, M i j ≠ 0 := by
  by_contra h
  push Not at h
  have := (Matrix.isUnit_iff_isUnit_det M).1 hM
  rw [Matrix.det_eq_zero_of_row_eq_zero i h] at this
  exact not_isUnit_zero this

theorem dec_entry (G : FMat) {i j : ℕ} (hi : i < x.r) (hj : j < x.r) :
    x.F.dec (entry G i j) = x.dM G ⟨i, hi⟩ ⟨j, hj⟩ := rfl

include hx hσ

theorem gram_isUnit {P : FMat} (hP : IsUnit (x.dM P)) : IsUnit (gram σ P) := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  obtain ⟨hBu, -, -, -⟩ := HermInst.forms hx hσ
  refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
  rw [gram, Matrix.det_mul, Matrix.det_mul, conjT, Matrix.det_transpose,
    show ((x.dM P).map ⇑σ).det = σ (x.dM P).det from (RingHom.map_det σ (x.dM P)).symm]
  exact ((((Matrix.isUnit_iff_isUnit_det _).1 hP).map σ).mul
    ((Matrix.isUnit_iff_isUnit_det _).1 hBu)).mul ((Matrix.isUnit_iff_isUnit_det _).1 hP)

omit hσ in
theorem gram_swMove (P : FMat) {a b : ℕ} (ha : a < x.r) (hb : b < x.r) :
    gram σ (swMove x a b P) = cg σ (swM ⟨a, ha⟩ ⟨b, hb⟩) (gram σ P) ∧
      x.dM (swMove x a b P) = x.dM P * swM ⟨a, ha⟩ ⟨b, hb⟩ := by
  have h : x.dM (swL x.r a b) = swM ⟨a, ha⟩ ⟨b, hb⟩ := decMat_swL x.r ha hb
  exact ⟨by rw [swMove, gram_mvL hx, h], by rw [swMove, decMat_mvL hx, h]⟩

omit hσ in
theorem gram_scMove (P : FMat) {a : ℕ} (ha : a < x.r) (c : FElt) :
    gram σ (scMove x a c P) = cg σ (dgM ⟨a, ha⟩ (x.F.dec c)) (gram σ P) ∧
      x.dM (scMove x a c P) = x.dM P * dgM ⟨a, ha⟩ (x.F.dec c) := by
  have h : x.dM (dgL x.r a c) = dgM ⟨a, ha⟩ (x.F.dec c) := decMat_dgL x.r ha c
  exact ⟨by rw [scMove, gram_mvL hx, h], by rw [scMove, decMat_mvL hx, h]⟩

theorem gram_elimL (P : FMat) {a ri : ℕ} (ha : a < x.r) (hri : ri < x.r) (lim : ℕ) :
    gram σ (elimL x a ri lim P) =
        cg σ (elM ⟨a, ha⟩ fun l => if lim < (l : ℕ) then gram σ P ⟨ri, hri⟩ l else 0)
          (gram σ P) ∧
      x.dM (elimL x a ri lim P) =
        x.dM P * elM ⟨a, ha⟩ fun l => if lim < (l : ℕ) then gram σ P ⟨ri, hri⟩ l else 0 := by
  have h : x.dM (elL x.r a (vecL x.r ri lim (gramL x P))) =
      elM ⟨a, ha⟩ fun l => if lim < (l : ℕ) then gram σ P ⟨ri, hri⟩ l else 0 := by
    rw [HermInst.dM, decMat_elL x.r ha]
    congr 1
    funext l
    rw [decVec_vecL x.r ri lim hri, ← HermInst.dM, decMat_gramL hx hσ]
  exact ⟨by rw [elimL, gram_mvL hx, h], by rw [elimL, decMat_mvL hx, h]⟩

omit hσ in
theorem gram_tvL (P : FMat) {a b : ℕ} (ha : a < x.r) (hb : b < x.r) (c : FElt) :
    gram σ (tvL x a b c P) = cg σ (elM ⟨a, ha⟩ (Pi.single ⟨b, hb⟩ (x.F.dec c))) (gram σ P) ∧
      x.dM (tvL x a b c P) = x.dM P * elM ⟨a, ha⟩ (Pi.single ⟨b, hb⟩ (x.F.dec c)) := by
  have h : x.dM (elL x.r a (unitVL x.r b c)) = elM ⟨a, ha⟩ (Pi.single ⟨b, hb⟩ (x.F.dec c)) := by
    rw [HermInst.dM, decMat_elL x.r ha, decVec_unitVL x.r b hb]
  exact ⟨by rw [tvL, gram_mvL hx, h], by rw [tvL, decMat_mvL hx, h]⟩

/-- **`pickJ` finds a basis vector `e_j`, `j > k`, with `b(e_k, e_j) ≠ 0`.** -/
theorem pickJ_spec {N : Matrix (Fin x.r) (Fin x.r) x.F.K} {k : ℕ} {P : FMat} (hk : k < x.r)
    (hP : IsUnit (x.dM P)) (hI : Inv N (gram σ P) k) (hB : Blk N k)
    (hkk : gram σ P ⟨k, hk⟩ ⟨k, hk⟩ = 0) :
    ∃ hj : pickJ x k (gramL x P) < x.r, k < pickJ x k (gramL x P) ∧
      gram σ P ⟨k, hk⟩ ⟨pickJ x k (gramL x P), hj⟩ ≠ 0 := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  obtain ⟨j, hj⟩ := exists_ne_of_isUnit (gram_isUnit hx hσ hP) ⟨k, hk⟩
  obtain ⟨hlt, hp⟩ := firstT_spec (t := x.r) (d := k)
    (p := fun j => nzL x.F (entry (gramL x P) k j)) ⟨j, j.isLt, by
      rw [nzL_iff hF, dec_entry (gramL x P) hk j.isLt, decMat_gramL hx hσ]; exact hj⟩
  change pickJ x k (gramL x P) < x.r at hlt
  change nzL x.F (entry (gramL x P) k (pickJ x k (gramL x P))) = true at hp
  rw [nzL_iff hF, dec_entry (gramL x P) hk hlt, decMat_gramL hx hσ] at hp
  refine ⟨hlt, ?_, hp⟩
  by_contra hle
  push Not at hle
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact hp (by rw [hI _ _ (Or.inr h), (hB _ _ h le_rfl).2])
  · have e : (⟨pickJ x k (gramL x P), hlt⟩ : Fin x.r) = ⟨k, hk⟩ := Fin.ext h
    exact hp (by rw [e]; exact hkk)

/-- **A hyperbolic pair** (`σ = 1`), in coordinates: `pairL` (`lem:semisimple-quotient`). -/
theorem pairL_spec (hσ1 : σ = RingHom.id x.F.K) {N : Matrix (Fin x.r) (Fin x.r) x.F.K} {k : ℕ}
    {P : FMat} (hk : k < x.r) (hP : IsUnit (x.dM P)) (hI : Inv N (gram σ P) k) (hB : Blk N k)
    (hd : ∀ i : Fin x.r, k ≤ (i : ℕ) → gram σ P i i = 0) :
    ∃ hk1 : k + 1 < x.r, IsUnit (x.dM (pairL x k P)) ∧ Inv N (gram σ (pairL x k P)) k ∧
      conjT σ (gram σ (pairL x k P)) = gram σ (pairL x k P) ∧
      gram σ (pairL x k P) ⟨k, hk⟩ ⟨k, hk⟩ = 0 ∧
      gram σ (pairL x k P) ⟨k, hk⟩ ⟨k + 1, hk1⟩ = 1 ∧
      gram σ (pairL x k P) ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩ = 0 ∧
      ∀ l : Fin x.r, k + 1 < (l : ℕ) →
        gram σ (pairL x k P) ⟨k, hk⟩ l = 0 ∧ gram σ (pairL x k P) ⟨k + 1, hk1⟩ l = 0 := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  have h2 := HermInst.two_eq_zero hx
  obtain ⟨hj, hkj, hne⟩ := pickJ_spec hx hσ hk hP hI hB (hd ⟨k, hk⟩ le_rfl)
  set j := pickJ x k (gramL x P)
  have hk1 : k + 1 < x.r := by omega
  refine ⟨hk1, ?_⟩
  -- the moves
  set P1 := pP1 x k P
  obtain ⟨g1, d1⟩ := gram_swMove hx (σ := σ) P hk1 hj
  change gram σ P1 = _ at g1
  change x.dM P1 = _ at d1
  set a := gram σ P1 ⟨k, hk⟩ ⟨k + 1, hk1⟩
  have ha : a = gram σ P ⟨k, hk⟩ ⟨j, hj⟩ := by
    simp only [a, g1, cg_swM_apply]
    congr 1
    · exact Equiv.swap_apply_of_ne_of_ne (fun h => by
        have := congrArg Fin.val h; simp at this) (fun h => by
        have := congrArg Fin.val h; simp only at this; omega)
    · exact Equiv.swap_apply_left _ _
  have hane : a ≠ 0 := ha ▸ hne
  set P2 := pP2 x k P1
  obtain ⟨g2, d2⟩ := gram_scMove hx (σ := σ) P1 hk1 (invE x.F (entry (gramL x P1) k (k + 1)))
  change gram σ P2 = _ at g2
  change x.dM P2 = _ at d2
  have hc : x.F.dec (invE x.F (entry (gramL x P1) k (k + 1))) =
      a ^ (2 ^ (x.F.deg - 1) - 1) * a ^ (2 ^ (x.F.deg - 1) - 1) := by
    rw [dec_invE hF, dec_entry _ hk hk1, decMat_gramL hx hσ]
  set c := x.F.dec (invE x.F (entry (gramL x P1) k (k + 1)))
  have hac : a * c = 1 := by rw [hc, mul_comm]; exact isq_sq_mul hF hx.1 hane
  have hcne : c ≠ 0 := fun h => by rw [h, mul_zero] at hac; exact zero_ne_one hac
  set P3 := elimL x (k + 1) k (k + 1) P2
  obtain ⟨g3, d3⟩ := gram_elimL hx hσ P2 hk1 hk (k + 1)
  set P4 := elimL x k (k + 1) (k + 1) P3
  obtain ⟨g4, d4⟩ := gram_elimL hx hσ P3 hk hk1 (k + 1)
  have hP4 : pairL x k P = P4 := rfl
  rw [hP4]
  subst hσ1
  have hBs := (HermInst.forms hx hσ).2.2.1
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := pair_block h2 (gram_symm hx hσ P) hk1 hI hB hkj
    (hd ⟨k, hk⟩ le_rfl) (hd ⟨j, hj⟩ hkj.le) g1 hac g2 (fun l => rfl) g3 (fun l => rfl) g4
  refine ⟨?_, r1, r2, r3, r4, r5, r6⟩
  rw [d4, d3, d2, d1]
  refine (isUnit_mat_iff _).2 ?_
  simp only [Matrix.det_mul]
  refine ((((((isUnit_mat_iff _).1 hP).mul (isUnit_det_swM _ _)).mul
    (isUnit_det_dgM _ (Ne.isUnit hcne))).mul (isUnit_det_elM _ ?_)).mul (isUnit_det_elM _ ?_))
  · simp
  · simp

end Spec

end GroupIso.W8MTC
