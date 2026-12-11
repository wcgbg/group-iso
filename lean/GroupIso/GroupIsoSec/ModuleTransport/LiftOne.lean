import GroupIso.GroupIsoSec.ModuleTransport.LiftBlocks
import GroupIso.GroupIsoSec.ModuleTransport.Intertwiner
import GroupIso.GroupIsoSec.ModuleTransport.SubsetData

/-!
# A compatible lift of a liftable triple, by linear equations

`group:lifting-the-triples`, in the proof of `group:module-transport`: "For a liftable witness and each
liftable source generator, find the off-diagonal block `t` by solving
\eqref{group:module-condition} on generators of `Q`. The diagonal blocks are invertible, so every
solution is an isomorphism."

In the adapted bases `P`, `P'`, put `X_r = P⁻¹ θ(q_r) P` and `Y_r = P'⁻¹ θ'(β_g q_r) P'`. The
unknown is the whole matrix `Z = P'⁻¹ α P`, as an `a²`-vector:

* `Z X_r = Y_r Z` for every generator `q_r` (rows `commRow2`);
* the entries of `Z` outside the upper right block are those of `[[u, 0], [0, v]]` (`fixRow`,
  `blk0`).

`FpLA.solve` finds a solution when there is one, and `α = P' Z P⁻¹` (`liftCore`). A block upper
triangular matrix with invertible diagonal blocks is invertible (`blockMat_isUnit`).
-/

namespace GroupIso.GroupIsoSec.ModAlg3

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 Matrix Turing.MultiTapeTM
  GroupIso.CayleyTable

/-! ### Block upper triangular matrices are invertible when their diagonal blocks are -/

section Blocks

variable {K : Type*} [Field K] {a s : ℕ}

/-- `Fin s ⊕ Fin (a - s) ≃ Fin a`, the first `s` indices on the left. -/
def blockEquiv (hs : s ≤ a) : Fin s ⊕ Fin (a - s) ≃ Fin a :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem blockEquiv_symm_lt (hs : s ≤ a) (i : Fin a) (hi : (i : ℕ) < s) :
    (blockEquiv hs).symm i = Sum.inl ⟨i, hi⟩ := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [blockEquiv]

theorem blockEquiv_symm_ge (hs : s ≤ a) (i : Fin a) (hi : ¬ (i : ℕ) < s) :
    (blockEquiv hs).symm i = Sum.inr ⟨i - s, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [blockEquiv]
  omega

theorem blockMat_eq_submatrix (hs : s ≤ a) (u : Matrix (Fin s) (Fin s) K)
    (t : Matrix (Fin s) (Fin (a - s)) K) (v : Matrix (Fin (a - s)) (Fin (a - s)) K) :
    blockMat s u t v =
      (Matrix.fromBlocks u t 0 v).submatrix (blockEquiv hs).symm (blockEquiv hs).symm := by
  ext i j
  simp only [blockMat, Matrix.submatrix_apply]
  by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s
  · rw [dite_eq_left hi, dite_eq_left hj, blockEquiv_symm_lt hs i hi, blockEquiv_symm_lt hs j hj,
      Matrix.fromBlocks_apply₁₁]
  · rw [dite_eq_left hi, dite_eq_right hj, blockEquiv_symm_lt hs i hi, blockEquiv_symm_ge hs j hj,
      Matrix.fromBlocks_apply₁₂]
  · rw [dite_eq_right hi, ite_eq_left hj, blockEquiv_symm_ge hs i hi, blockEquiv_symm_lt hs j hj,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [dite_eq_right hi, ite_eq_right hj, blockEquiv_symm_ge hs i hi, blockEquiv_symm_ge hs j hj,
      Matrix.fromBlocks_apply₂₂]

theorem blockMat_upperRight (hs : s ≤ a) (u : Matrix (Fin s) (Fin s) K)
    (t : Matrix (Fin s) (Fin (a - s)) K) (v : Matrix (Fin (a - s)) (Fin (a - s)) K) :
    upperRight s (blockMat s u t v) = t := by
  ext i j
  simp only [upperRight, dite_eq_left (show (i : ℕ) < a by omega), blockMat, dite_eq_left i.2,
    dite_eq_right (show ¬ s + (j : ℕ) < s by omega)]
  congr 1
  ext
  simp

/-- **A block upper triangular matrix with invertible diagonal blocks is invertible** (`group:lifting-the-triples`). -/
theorem blockMat_isUnit (hs : s ≤ a) {u : Matrix (Fin s) (Fin s) K}
    (t : Matrix (Fin s) (Fin (a - s)) K) {v : Matrix (Fin (a - s)) (Fin (a - s)) K}
    (hu : IsUnit u) (hv : IsUnit v) : IsUnit (blockMat s u t v) := by
  rw [blockMat_eq_submatrix hs, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self,
    ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨hu, hv⟩

/-- Conjugating an intertwining relation by the adapted bases. -/
theorem conj_comm_iff {P P' Z A B : Matrix (Fin a) (Fin a) K} (hP : IsUnit P) (hP' : IsUnit P') :
    (P' * Z * P⁻¹) * A = B * (P' * Z * P⁻¹) ↔ Z * (P⁻¹ * A * P) = (P'⁻¹ * B * P') * Z := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hd' : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det _).1 hP'
  constructor
  · intro h
    calc Z * (P⁻¹ * A * P) = P'⁻¹ * ((P' * Z * P⁻¹) * A) * P := by
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd', Matrix.one_mul]
      _ = P'⁻¹ * (B * (P' * Z * P⁻¹)) * P := by rw [h]
      _ = (P'⁻¹ * B * P') * Z := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc _ P⁻¹ P, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  · intro h
    calc (P' * Z * P⁻¹) * A = P' * (Z * (P⁻¹ * A * P)) * P⁻¹ := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc _ P P⁻¹, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
      _ = P' * ((P'⁻¹ * B * P') * Z) * P⁻¹ := by rw [h]
      _ = B * (P' * Z * P⁻¹) := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv _ hd', Matrix.one_mul]

end Blocks

/-! ### The linear system -/

/-- The entry `(k, l)` of `[[u, 0], [0, v]]`. -/
def blk0 (s : ℕ) (u v : FMat) (k l : ℕ) : FElt :=
  if k < s then (if l < s then [velt (u.getD k []) l] else [0])
  else (if l < s then [0] else [velt (v.getD (k - s) []) (l - s)])

/-- The row fixing the entry `(k, l)` of the unknown `a × a` matrix, unless it lies in the upper
right block (then the zero row). -/
def fixRow (a s k l : ℕ) : FVec :=
  (List.range (a * a)).map fun t =>
    if t = k * a + l then (if k < s then (if l < s then [1] else [0]) else [1]) else [0]

/-- The linear system of a lift, as pairs (row, right-hand side): `Z X_r = Y_r Z` on the
generators, and the entries of `Z` outside the upper right block. -/
def liftSys (p a s : ℕ) (Xs Ys : List FMat) (u v : FMat) : List (FVec × FElt) :=
  (List.range Xs.length).flatMap (fun r => (List.range a).flatMap fun k =>
    (List.range a).map fun l => (commRow2 p a (Xs.getD r []) (Ys.getD r []) k l, [0])) ++
  (List.range a).flatMap fun k => (List.range a).map fun l => (fixRow a s k l, blk0 s u v k l)

/-- A solution of a system given as pairs, or `[]`. -/
def solvePairs (p m : ℕ) (sys : List (FVec × FElt)) : FVec :=
  (FpLA.solve p sys.length m (sys.map Prod.fst) (sys.map Prod.snd)).getD []

/-- **A compatible lift** `P' Z P⁻¹` (`group:lifting-the-triples`), from the generator matrices `θs` of
the source, the twisted generator matrices `tws` of the target, the adapted bases `P`, `P'`, the
socle dimension `s`, and the diagonal blocks `u`, `v`. -/
def liftCore (p a s : ℕ) (θs tws : List FMat) (P P' u v : FMat) : FMat :=
  normM p a (matMulF p a (matMulF p a P' (vecToMat a (solvePairs p (a * a)
    (liftSys p a s (θs.map fun T => matMulF p a (matMulF p a (invL p a P) T) P)
      (tws.map fun T => matMulF p a (matMulF p a (invL p a P') T) P') u v)))) (invL p a P))

/-- The algorithm of `liftOne_step`, for a computation `tw` of the twisted generators. -/
def liftOneL (tw : ModuleCompatInst × List ℕ → List FMat)
    (x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL) : FMat :=
  liftCore x.1.1.base.p x.1.1.a x.1.2.1.s x.1.1.θ (tw (x.1.1, x.2.2.2)) x.1.2.1.P x.1.2.2.P
    x.2.1 x.2.2.1

/-! ### Correctness -/

section Correct

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-- A system given as pairs (row, right-hand side). -/
theorem pairs_mulVec_iff {m : ℕ} (sys : List (FVec × FElt)) (x : Fin m → ZMod p) :
    (decMat (decFp p) sys.length m (sys.map Prod.fst)) *ᵥ x =
        decVec (decFp p) sys.length (sys.map Prod.snd) ↔
      ∀ R ∈ sys, ∑ t : Fin m, decFp p (R.1.getD t []) * x t = decFp p R.2 := by
  have hmap : ∀ {β : Type} (f : FVec × FElt → β) (d : β) (i : ℕ) (hi : i < sys.length),
      (sys.map f).getD i d = f sys[i] := fun f d i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  constructor
  · intro h R hR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
    have := congrFun h ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, decMat, decVec, hmap _ _ i hi] at this
    exact this
  · intro h
    funext i
    have := h _ (List.getElem_mem i.2)
    simp only [Matrix.mulVec, dotProduct, decMat, decVec, hmap _ _ i i.2]
    exact this

theorem fixRow_dot {a s : ℕ} (k l : Fin a) (y : Fin (a * a) → ZMod p) :
    ∑ t : Fin (a * a), decFp p ((fixRow a s k l).getD t []) * y t =
      if (k : ℕ) < s ∧ s ≤ (l : ℕ) then 0 else unvecM y k l := by
  rw [sum_fpe]
  have h1 : ∀ u w : Fin a, decFp p ((fixRow a s k l).getD (finProdFinEquiv (u, w)) []) =
      if u = k ∧ w = l ∧ ¬ ((k : ℕ) < s ∧ s ≤ (l : ℕ)) then 1 else 0 := by
    intro u w
    rw [fixRow, getD_map_range _ _ _ (finProdFinEquiv (u, w)).2, finProdFinEquiv_apply_val]
    have hiff : (w : ℕ) + a * u = k * a + l ↔ u = k ∧ w = l := by
      constructor
      · intro h
        have ha : 0 < a := by have := w.2; omega
        have e1 : ((w : ℕ) + a * u) / a = u := by
          rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt w.2, zero_add]
        have e2 : ((k : ℕ) * a + l) / a = k := by
          rw [show (k : ℕ) * a + l = l + a * k by ring, Nat.add_mul_div_left _ _ ha,
            Nat.div_eq_of_lt l.2, zero_add]
        have hu : (u : ℕ) = k := by rw [← e1, h, e2]
        refine ⟨Fin.ext hu, Fin.ext ?_⟩
        rw [hu] at h
        linarith
      · rintro ⟨rfl, rfl⟩
        ring
    by_cases h : (w : ℕ) + a * u = k * a + l
    · obtain ⟨rfl, rfl⟩ := hiff.1 h
      rw [ite_eq_left h]
      by_cases hk : (u : ℕ) < s <;> by_cases hl : (w : ℕ) < s <;> simp [hk, hl, decFp]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.2 ⟨hc.1, hc.2.1⟩))]
      simp [decFp]
  simp only [h1]
  by_cases hc : (k : ℕ) < s ∧ s ≤ (l : ℕ)
  · simp [hc]
  · rw [ite_eq_right hc, Finset.sum_eq_single k, Finset.sum_eq_single l]
    · simp [hc, unvecM]
    · intro w _ hw; simp [hw]
    · simp
    · intro u _ hu
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [hu]
    · simp

/-- The fixed entries are those of a block matrix `[[u, t], [0, v]]`. -/
theorem fix_iff {a s : ℕ} (u v : FMat) (Z : Matrix (Fin a) (Fin a) (ZMod p)) :
    (∀ k l : Fin a, ¬ ((k : ℕ) < s ∧ s ≤ (l : ℕ)) → Z k l = decFp p (blk0 s u v k l)) ↔
      Z = blockMat s (decMat (decFp p) s s u) (upperRight s Z)
        (decMat (decFp p) (a - s) (a - s) v) := by
  constructor
  · intro h
    ext i j
    have hij := h i j
    simp only [blockMat, blk0] at hij ⊢
    by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s
    · rw [dite_eq_left hi, dite_eq_left hj, hij (fun h => by omega), ite_eq_left hi, ite_eq_left hj]
      simp [decFp, decMat, velt]
    · rw [dite_eq_left hi, dite_eq_right hj]
      simp only [upperRight, dite_eq_left i.2]
      congr 1
      ext
      simp only
      omega
    · rw [dite_eq_right hi, ite_eq_left hj, hij (fun h => by omega), ite_eq_right hi, ite_eq_left hj]
      simp [decFp]
    · rw [dite_eq_right hi, ite_eq_right hj, hij (fun h => by omega), ite_eq_right hi, ite_eq_right hj]
      simp [decFp, decMat, velt]
  · intro h k l hkl
    rw [h]
    simp only [blockMat, blk0]
    by_cases hk : (k : ℕ) < s <;> by_cases hl : (l : ℕ) < s
    · rw [dite_eq_left hk, dite_eq_left hl, ite_eq_left hk, ite_eq_left hl]
      simp [decFp, decMat, velt]
    · exact absurd ⟨hk, by omega⟩ hkl
    · rw [dite_eq_right hk, ite_eq_left hl, ite_eq_right hk, ite_eq_left hl]
      simp [decFp]
    · rw [dite_eq_right hk, ite_eq_right hl, ite_eq_right hk, ite_eq_right hl]
      simp [decFp, decMat, velt]

/-- **The solutions of the system** are the block matrices `[[u, t], [0, v]]` with `Z X_r = Y_r Z`
on the generators. -/
theorem liftSys_iff {a s : ℕ} (Xs Ys : List FMat) (u v : FMat)
    (z : Fin (a * a) → ZMod p) :
    (∀ R ∈ liftSys p a s Xs Ys u v, ∑ t : Fin (a * a), decFp p (R.1.getD t []) * z t =
        decFp p R.2) ↔
      (∀ r < Xs.length, unvecM z * (M[a] (Xs.getD r [])) = (M[a] (Ys.getD r [])) * unvecM z) ∧
        unvecM z = blockMat s (decMat (decFp p) s s u) (upperRight s (unvecM z))
          (decMat (decFp p) (a - s) (a - s) v) := by
  rw [← fix_iff]
  have hmem : ∀ R, R ∈ liftSys p a s Xs Ys u v ↔
      (∃ r < Xs.length, ∃ k < a, ∃ l < a,
        R = (commRow2 p a (Xs.getD r []) (Ys.getD r []) k l, [0])) ∨
        ∃ k < a, ∃ l < a, R = (fixRow a s k l, blk0 s u v k l) := by
    intro R
    simp only [liftSys, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨r, hr, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩)
      · exact Or.inl ⟨r, hr, k, hk, l, hl, rfl⟩
      · exact Or.inr ⟨k, hk, l, hl, rfl⟩
    · rintro (⟨r, hr, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩)
      · exact Or.inl ⟨r, hr, k, hk, l, hl, rfl⟩
      · exact Or.inr ⟨k, hk, l, hl, rfl⟩
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun k l hkl => ?_⟩
    · ext k l
      have := h _ ((hmem _).2 (Or.inl ⟨r, hr, k, k.2, l, l.2, rfl⟩))
      rw [commRow2_dot] at this
      exact sub_eq_zero.1 (by simpa [decFp] using this)
    · have := h _ ((hmem _).2 (Or.inr ⟨k, k.2, l, l.2, rfl⟩))
      rw [fixRow_dot, ite_eq_right hkl] at this
      exact this
  · rintro ⟨h1, h2⟩ R hR
    rcases (hmem R).1 hR with ⟨r, hr, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩
    · have := commRow2_dot a (Xs.getD r []) (Ys.getD r []) ⟨k, hk⟩ ⟨l, hl⟩ z
      rw [h1 r hr, sub_self] at this
      simpa [decFp] using this
    · show _ = decFp p (blk0 s u v k l)
      rw [fixRow_dot (k := ⟨k, hk⟩) (l := ⟨l, hl⟩)]
      by_cases hkl : k < s ∧ s ≤ l
      · rw [ite_eq_left hkl]
        simp [blk0, hkl.1, show ¬ l < s by omega, decFp]
      · rw [ite_eq_right hkl]
        exact h2 ⟨k, hk⟩ ⟨l, hl⟩ hkl

omit [Fact p.Prime] in
theorem getD_map_lt {α β : Type*} (f : α → β) (l : List α) (d : α) (e : β) {r : ℕ}
    (hr : r < l.length) : (l.map f).getD r e = f (l.getD r d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map,
    List.getD_eq_getElem _ _ hr]

/-- **Correctness of `liftCore`** (`group:lifting-the-triples`). If some block matrix `[[u, t], [0, v]]`
gives a lift intertwining the generator matrices, `liftCore` returns an invertible lift with the
diagonal blocks `u`, `v`. -/
theorem liftCore_spec {a s : ℕ} (hs : s ≤ a) {θs tws : List FMat} {P P' u v : FMat}
    (hP : IsUnit (M[a] P)) (hP' : IsUnit (M[a] P')) (hlen : tws.length = θs.length)
    (U : GL (Fin s) (ZMod p)) (V : GL (Fin (a - s)) (ZMod p))
    (hU : decMat (decFp p) s s u = U.val) (hV : decMat (decFp p) (a - s) (a - s) v = V.val)
    (hex : ∃ t, ∀ r < θs.length,
      ((M[a] P') * blockMat s U.val t V.val * (M[a] P)⁻¹) * (M[a] (θs.getD r [])) =
        (M[a] (tws.getD r [])) * ((M[a] P') * blockMat s U.val t V.val * (M[a] P)⁻¹)) :
    ∃ α : GL (Fin a) (ZMod p), (M[a] (liftCore p a s θs tws P P' u v)) = α.val ∧
      (∀ r < θs.length, α.val * (M[a] (θs.getD r [])) = (M[a] (tws.getD r [])) * α.val) ∧
      upperLeft s ((M[a] P')⁻¹ * α.val * (M[a] P)) = U.val ∧
      lowerRight s ((M[a] P')⁻¹ * α.val * (M[a] P)) = V.val := by
  have hd : IsUnit (M[a] P).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hd' : IsUnit (M[a] P').det := (Matrix.isUnit_iff_isUnit_det _).1 hP'
  have hPi := (invL_dec a P hP).1
  have hP'i := (invL_dec a P' hP').1
  set Xs := θs.map fun T => matMulF p a (matMulF p a (invL p a P) T) P
  set Ys := tws.map fun T => matMulF p a (matMulF p a (invL p a P') T) P'
  have hXs : ∀ r < θs.length, (M[a] (Xs.getD r [])) = (M[a] P)⁻¹ * (M[a] (θs.getD r [])) * (M[a] P) := by
    intro r hr
    rw [getD_map_lt _ _ [] [] hr, matMulF_dec, matMulF_dec, hPi]
  have hYs : ∀ r < θs.length, (M[a] (Ys.getD r [])) =
      (M[a] P')⁻¹ * (M[a] (tws.getD r [])) * (M[a] P') := by
    intro r hr
    rw [getD_map_lt _ _ [] [] (hlen ▸ hr), matMulF_dec, matMulF_dec, hP'i]
  have hXlen : Xs.length = θs.length := by simp [Xs]
  set sys := liftSys p a s Xs Ys u v
  -- the system has a solution
  obtain ⟨t₀, ht₀⟩ := hex
  have hsol : ∃ z : Fin (a * a) → ZMod p, (decMat (decFp p) sys.length (a * a)
      (sys.map Prod.fst)) *ᵥ z = decVec (decFp p) sys.length (sys.map Prod.snd) := by
    refine ⟨vecM (blockMat s U.val t₀ V.val), (pairs_mulVec_iff sys _).2 ((liftSys_iff _ _ _ _ _).2
      ⟨fun r hr => ?_, ?_⟩)⟩
    · rw [unvecM_vecM, hXs r (hXlen ▸ hr), hYs r (hXlen ▸ hr)]
      exact (conj_comm_iff hP hP').1 (ht₀ r (hXlen ▸ hr))
    · rw [unvecM_vecM, blockMat_upperRight hs, hU, hV]
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
    (fun h => ((FpLA.solve_eq_none_iff _ _ _ _).1 h) hsol)
  have hzs : solvePairs p (a * a) sys = z := by rw [solvePairs, hz]; rfl
  obtain ⟨hz1, -⟩ := FpLA.solve_some hz
  obtain ⟨hc, hb⟩ := (liftSys_iff _ _ _ _ _).1 ((pairs_mulVec_iff sys _).1 hz1)
  set Z := unvecM (V[a * a] z)
  set T := upperRight s Z
  have hZ : Z = blockMat s U.val T V.val := by rw [← hU, ← hV]; exact hb
  have hZu : IsUnit Z := by rw [hZ]; exact blockMat_isUnit hs T U.isUnit V.isUnit
  have hout : (M[a] (liftCore p a s θs tws P P' u v)) = (M[a] P') * Z * (M[a] P)⁻¹ := by
    rw [liftCore, normM_dec, matMulF_dec, matMulF_dec, hPi, vecToMat_dec']
    show (M[a] P') * unvecM (V[a * a] (solvePairs p (a * a) sys)) * (M[a] P)⁻¹ = _
    rw [hzs]
  have hαu : IsUnit ((M[a] P') * Z * (M[a] P)⁻¹) :=
    (hP'.mul hZu).mul ((Matrix.isUnit_nonsing_inv_iff).2 hP)
  refine ⟨hαu.unit, by rw [hout, IsUnit.unit_spec], fun r hr => ?_, ?_, ?_⟩
  · rw [IsUnit.unit_spec]
    refine (conj_comm_iff hP hP').2 ?_
    rw [← hXs r hr, ← hYs r hr]
    exact hc r (hXlen ▸ hr)
  · have : (M[a] P')⁻¹ * hαu.unit.val * (M[a] P) = Z := by
      rw [IsUnit.unit_spec]
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd', Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
    rw [this, hZ, blockMat_upperLeft hs]
  · have : (M[a] P')⁻¹ * hαu.unit.val * (M[a] P) = Z := by
      rw [IsUnit.unit_spec]
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd', Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
    rw [this, hZ, blockMat_lowerRight]

end Correct

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem blk0_polyTime : ComputableInPolyTime
    (fun x : (ℕ × FMat × FMat) × ℕ × ℕ => blk0 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encFMat encFMat)) (encPair encUnary encUnary)) encFElt := by
  unfold blk0
  polytime

@[fun_prop]
theorem blk0_polyTime' {s k l : γ → ℕ} {u v : γ → FMat}
    (hs : ComputableInPolyTime s enc encUnary) (hu : ComputableInPolyTime u enc encFMat)
    (hv : ComputableInPolyTime v enc encFMat) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => blk0 (s x) (u x) (v x) (k x) (l x)) enc encFElt :=
  blk0_polyTime.comp (g := fun x => ((s x, u x, v x), k x, l x))
    ((hs.prod (hu.prod hv)).prod (hk.prod hl))

theorem fixRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × ℕ × ℕ => fixRow x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encFVec := by
  unfold fixRow
  polytime

@[fun_prop]
theorem fixRow_polyTime' {a s k l : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => fixRow (a x) (s x) (k x) (l x)) enc encFVec :=
  fixRow_polyTime.comp (g := fun x => ((a x, s x), k x, l x)) ((ha.prod hs).prod (hk.prod hl))

/-- The encoding of the parameters of `liftSys`. -/
abbrev encLS : (ℕ × ℕ × ℕ) × (List FMat × List FMat) × FMat × FMat ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encPair (encList encFMat) (encList encFMat)) (encPair encFMat encFMat))

theorem liftSys_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × (List FMat × List FMat) × FMat × FMat =>
      liftSys x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    encLS (encList (encPair encFVec encFElt)) := by
  unfold liftSys
  polytime

@[fun_prop]
theorem liftSys_polyTime' {p a s : γ → ℕ} {Xs Ys : γ → List FMat} {u v : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hX : ComputableInPolyTime Xs enc (encList encFMat))
    (hY : ComputableInPolyTime Ys enc (encList encFMat)) (hu : ComputableInPolyTime u enc encFMat)
    (hv : ComputableInPolyTime v enc encFMat) :
    ComputableInPolyTime (fun x => liftSys (p x) (a x) (s x) (Xs x) (Ys x) (u x) (v x)) enc
      (encList (encPair encFVec encFElt)) :=
  liftSys_polyTime.comp (g := fun x => ((p x, a x, s x), (Xs x, Ys x), u x, v x))
    ((hp.prod (ha.prod hs)).prod ((hX.prod hY).prod (hu.prod hv)))

theorem solvePairs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List (FVec × FElt) => solvePairs x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList (encPair encFVec encFElt)))) encFVec := by
  have h : ComputableInPolyTime (fun x : ℕ × ℕ × List (FVec × FElt) =>
      ((x.1, x.2.2.length, x.2.1, x.2.2.map Prod.fst), x.2.2.map Prod.snd))
      (encPair encUnary (encPair encUnary (encList (encPair encFVec encFElt))))
      (encPair FpLA.encMatIn encFVec) := by
    polytime
  have h2 : ComputableInPolyTime (fun o : Option FVec => o.getD []) (encOption encFVec)
      encFVec := by
    polytime
  exact h2.comp (FpLA.solve_polyTime.comp h)

@[fun_prop]
theorem solvePairs_polyTime' {p m : γ → ℕ} {sys : γ → List (FVec × FElt)}
    (hp : ComputableInPolyTime p enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hs : ComputableInPolyTime sys enc (encList (encPair encFVec encFElt))) :
    ComputableInPolyTime (fun x => solvePairs (p x) (m x) (sys x)) enc encFVec :=
  solvePairs_polyTime.comp (g := fun x => (p x, m x, sys x)) (hp.prod (hm.prod hs))

/-- The encoding of the parameters of `liftCore`. -/
abbrev encLC : (ℕ × ℕ × ℕ) × (List FMat × List FMat) × (FMat × FMat) × FMat × FMat ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encPair (encList encFMat) (encList encFMat))
      (encPair (encPair encFMat encFMat) (encPair encFMat encFMat)))

theorem liftCore_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × (List FMat × List FMat) × (FMat × FMat) × FMat × FMat =>
      liftCore x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2)
    encLC encFMat := by
  unfold liftCore
  polytime

theorem so_P_polyTime : ComputableInPolyTime (fun o : SocleOut => o.P) SocleOut.enc encFMat := by
  have h : ComputableInPolyTime (fun t : FMat × ℕ × List FMat => t.1) encSOT encFMat := by
    polytime
  exact h.comp so_equivTuple_polyTime

theorem liftOneL_polyTime {tw : ModuleCompatInst × List ℕ → List FMat}
    (htw : ComputableInPolyTime tw (encPair ModuleCompatInst.enc encPermL) (encList encFMat)) :
    ComputableInPolyTime (liftOneL tw)
      (encPair (encPair ModuleCompatInst.enc SocleOut.encPair') encTripleL) encFMat := by
  let E := encPair (encPair ModuleCompatInst.enc SocleOut.encPair') encTripleL
  have hx1 : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.1) E (encPair ModuleCompatInst.enc SocleOut.encPair') := ComputableInPolyTime.fst _ _
  have hI : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.1.1) E ModuleCompatInst.enc := (ComputableInPolyTime.fst _ _).comp hx1
  have hd : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.1.2) E SocleOut.encPair' := (ComputableInPolyTime.snd _ _).comp hx1
  have hd1 : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.1.2.1) E SocleOut.enc := (ComputableInPolyTime.fst _ _).comp hd
  have hd2 : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.1.2.2) E SocleOut.enc := (ComputableInPolyTime.snd _ _).comp hd
  have he : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.2) E encTripleL := ComputableInPolyTime.snd _ _
  have hu : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.2.1) E encFMat := (ComputableInPolyTime.fst _ _).comp he
  have hvg : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.2.2) E (encPair encFMat encPermL) := (ComputableInPolyTime.snd _ _).comp he
  have hv : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.2.2.1) E encFMat := (ComputableInPolyTime.fst _ _).comp hvg
  have hg : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
      x.2.2.2) E encPermL := (ComputableInPolyTime.snd _ _).comp hvg
  have htw' := htw.comp (g := fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
    (x.1.1, x.2.2.2)) (hI.prod hg)
  have h1 := (mc_p_polyTime.comp hI).prod ((mc_a_polyTime.comp hI).prod (so_s_polyTime.comp hd1))
  have h2 := (mc_θ_polyTime.comp hI).prod htw'
  have h3 := (so_P_polyTime.comp hd1).prod (so_P_polyTime.comp hd2)
  exact liftCore_polyTime.comp (g := fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL =>
    ((x.1.1.base.p, x.1.1.a, x.1.2.1.s), (x.1.1.θ, tw (x.1.1, x.2.2.2)), (x.1.2.1.P, x.1.2.2.P),
      x.2.1, x.2.2.1)) (h1.prod (h2.prod (h3.prod (hu.prod hv))))

end PolyTime

/-! ### The sub-step -/

/-- **A compatible lift of a liftable triple** (`group:lifting-the-triples`): the statement of
`ModAlg2.liftOne_step`. For a liftable triple `(u, v, g)`, the twisted generator matrices
`θ'(β_g q_r)` come from `twist_step`; `liftCore` solves the linear system of the lift
`P' [[u, t], [0, v]] P⁻¹` on the generators of `Q`, and the solution is invertible because its
diagonal blocks are. -/
theorem liftOne_exists : ∃ lift1 : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleL → FMat,
    ComputableInPolyTime lift1 (encPair (encPair ModuleCompatInst.enc SocleOut.encPair')
      encTripleL) encFMat ∧
    (∀ x, (encFMat (lift1 x)).length ≤ cleanMatSize x.1.1.base.p x.1.1.a) ∧
    ∀ I d e (x : Triple I d), LayerOK I d → TripleRep I d e x →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β → x ∈ Liftable I d hQ θ θ' β →
          ∃ α : GL (Fin I.a) (ZMod I.base.p),
            decMat (decFp I.base.p) I.a I.a (lift1 ((I, d), e)) = α.val ∧
            (α, x.2.2) ∈ I.Compatible hQ θ θ' β ∧
            upperLeft d.1.s ((tgtP I d)⁻¹ * α.val * srcP I d) = x.1.val ∧
            lowerRight d.1.s ((tgtP I d)⁻¹ * α.val * srcP I d) = x.2.1.val := by
  obtain ⟨tw, htwP, htw⟩ := twist_step
  refine ⟨liftOneL tw, liftOneL_polyTime htwP, fun x => length_normM_le _ _ _, ?_⟩
  intro I d e x hL hrep hQ θ θ' β hθ hθ' hβ hx
  have := Fact.mk hL.valid.base.prime
  let := hQ.group
  obtain ⟨S, S'⟩ := hL.socle hQ θ θ' hθ hθ'
  have hP : IsUnit (srcP I d) := S.2.1
  have hP' : IsUnit (tgtP I d) := S'.2.1
  have hs : d.1.s ≤ I.a := S.2.2.1
  obtain ⟨hg, t, -, hc⟩ := hx
  obtain ⟨hlen, htwOK⟩ := htw I e.2.2 x.2.2 hL.valid hrep.2.2 hg hQ θ' β hθ' hβ
  have hlen₁ : I.θ.length = I.base.qgens.length := hL.valid.theta_len.1
  have hiff := fun Y => intertwine_gens_iff hL.valid.base.gens hlen₁ hlen hθ htwOK Y
  obtain ⟨α, hα, hcomm, hU, hV⟩ := liftCore_spec (p := I.base.p) hs (θs := I.θ)
    (tws := tw (I, e.2.2)) (P := d.1.P) (P' := d.2.P) (u := e.1) (v := e.2.1) hP hP'
    (hlen.trans hlen₁.symm) x.1 x.2.1 hrep.1 hrep.2.1
    ⟨t, (hiff (liftMat I d x t)).2 fun q => hc q⟩
  exact ⟨α, hα, ⟨hg, (hiff α.val).1 hcomm⟩, hU, hV⟩

end GroupIso.GroupIsoSec.ModAlg3
