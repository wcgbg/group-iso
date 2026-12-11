import GroupIso.Classical.Basic
import GroupIso.MatrixGroup.LC.CentBasic

/-!
# Invariant pairings of the derived classical groups extend to the full groups

An `F_p`-bilinear pairing on `V = K^n` is `(v, w) ↦ Tr(v · f(w))` for an additive `f : V → V`; it
is invariant under `g` iff `gᵀ f(g w) = f(w)`. This file shows that this identity for the derived
group implies it for the containing full group:

* `dual_zero_sl`: for `SL_n(K)`, `n ≥ 3`, such an `f` is zero (elementary transvections).
* `dual_full_form`: if the full group `G` preserves a nondegenerate `σ₀`-sesquilinear form `B₀`
  (`σ₀` an involution or the identity) and every additive map commuting with `T ≤ G` is a scalar,
  the identity for `T` implies the identity for `G` (`f(w) = σ₀(κ) B₀^{σ₀} σ₀(w)`).

These are the facts behind `family:representation-reduction` ("the fixed denominators … are preserved by the
corresponding full classical groups").
-/

namespace GroupIso.F3ReprRed

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {n : ℕ}

/-- **`SL_n(K)` preserves no nonzero `F_p`-pairing** (`n ≥ 3`): an additive `f` with
`tᵀ f(t w) = f(w)` for the elementary transvections `t = 1 + e_i e_jᵀ` vanishes. -/
theorem dual_zero_sl (hn : 3 ≤ n) (f : (Fin n → K) →+ (Fin n → K))
    (hf : ∀ g : GL (Fin n) K, (g : Matrix (Fin n) (Fin n) K).det = 1 →
      ∀ w, (g : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ f ((g : Matrix (Fin n) (Fin n) K) *ᵥ w) = f w) :
    f = 0 := by
  classical
  -- `f (w_j e_i) + ((f w)_i + f (w_j e_i)_i) e_j = 0` for `i ≠ j`
  have E : ∀ i j : Fin n, i ≠ j → ∀ w : Fin n → K,
      f (w j • Pi.single i 1) + (f w i + f (w j • Pi.single i 1) i) • Pi.single j 1 = 0 := by
    intro i j hij w
    have hvv : (Pi.single j (1 : K) : Fin n → K) ⬝ᵥ Pi.single i 1 = 0 := by
      rw [single_dotProduct, one_mul, Pi.single_eq_of_ne hij.symm]
    have h1 := hf (GroupIso.MatrixGroup.LCCent.transv (Pi.single i (1 : K)) (Pi.single j 1) hvv)
      (GroupIso.MatrixGroup.LCCent.det_transv hvv) w
    rw [GroupIso.MatrixGroup.LCCent.transv_val, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_vecMulVec, GroupIso.MatrixGroup.LCCent.transv_mulVec,
      GroupIso.MatrixGroup.LCCent.transv_mulVec, single_dotProduct, one_mul, map_add,
      single_dotProduct, one_mul, Pi.add_apply] at h1
    have h2 := congrArg (fun u => u - f w) h1
    simp only [sub_self] at h2
    rw [← h2]
    abel
  -- two distinct indices avoiding a given pair
  have hne : ∀ i l : Fin n, ∃ j : Fin n, j ≠ i ∧ j ≠ l := by
    intro i l
    have hcard : ({i, l} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_two).trans_lt (by omega)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ⟨j, hj.1, hj.2⟩
  -- `f (c e_i) = 0`
  have hz : ∀ (i : Fin n) (c : K), f (c • Pi.single i 1) = 0 := by
    intro i c
    funext l
    obtain ⟨j, hji, hjl⟩ := hne i l
    have := E l j hjl.symm (c • Pi.single i 1)
    have hc : (c • Pi.single i (1 : K) : Fin n → K) j = 0 := by
      simp [Pi.single_eq_of_ne hji]
    rw [hc, zero_smul, map_zero, Pi.zero_apply, add_zero, zero_add] at this
    have := congrFun this j
    simpa using this
  refine AddMonoidHom.ext fun w => funext fun i => ?_
  obtain ⟨j, hji, -⟩ := hne i i
  have := E i j hji.symm w
  rw [hz, Pi.zero_apply, add_zero, zero_add] at this
  have := congrFun this j
  simpa using this

/-- `σ` applied to the entries of a vector. -/
def sv (σ : K →+* K) (u : Fin n → K) : Fin n → K := fun i => σ (u i)

theorem sv_mulVec (σ : K →+* K) (M : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    sv σ (M *ᵥ u) = M.map σ *ᵥ sv σ u := funext fun i => RingHom.map_mulVec σ M u i

/-- **Invariant pairings extend from `T` to `G`** when `G` preserves a nondegenerate
`σ₀`-sesquilinear form and the commutant of `T` consists of scalars. -/
theorem dual_full_form (T G : Subgroup (GL (Fin n) K)) (hTG : T ≤ G) (σ₀ : K →+* K)
    (hσ₀ : ∀ x, σ₀ (σ₀ x) = x) (B₀ : Matrix (Fin n) (Fin n) K) (hB₀ : IsUnit B₀.det)
    (hG : ∀ g ∈ G, ((g : Matrix (Fin n) (Fin n) K).map σ₀)ᵀ * B₀ * g = B₀)
    (hcomm : ∀ f : (Fin n → K) →+ (Fin n → K),
      (∀ g ∈ T, ∀ v, f ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = (g : Matrix _ _ K) *ᵥ f v) →
        ∃ κ : K, ∀ v, f v = κ • v)
    (f : (Fin n → K) →+ (Fin n → K))
    (hf : ∀ g ∈ T, ∀ w, (g : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ f ((g : Matrix _ _ K) *ᵥ w) = f w)
    {h : GL (Fin n) K} (hh : h ∈ G) (w : Fin n → K) :
    (h : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ f ((h : Matrix _ _ K) *ᵥ w) = f w := by
  set C := B₀.map σ₀
  have hmm : ∀ M : Matrix (Fin n) (Fin n) K, (M.map σ₀).map σ₀ = M := fun M => by
    ext i j; simp [hσ₀]
  have hsv : ∀ u : Fin n → K, sv σ₀ (sv σ₀ u) = u := fun u => funext fun i => hσ₀ (u i)
  have hC : IsUnit C.det := by
    have := RingHom.map_det σ₀ B₀
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]; exact hB₀.map σ₀
  have hCC : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  have hCC' : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC
  -- `gᵀ C g^{σ₀} = C` on `G`
  have hGC : ∀ g ∈ G, (g : Matrix _ _ K)ᵀ * C * (g : Matrix _ _ K).map σ₀ = C := by
    intro g hg
    have := congrArg (fun M => M.map σ₀) (hG g hg)
    simp only [Matrix.map_mul, Matrix.transpose_map, hmm] at this
    exact this
  -- hence `gᵀ u = v` gives `u = C g^{σ₀} C⁻¹ v` on `G`
  have hstep : ∀ g ∈ G, ∀ u v : Fin n → K, (g : Matrix _ _ K)ᵀ *ᵥ u = v →
      u = C *ᵥ ((g : Matrix _ _ K).map σ₀ *ᵥ (C⁻¹ *ᵥ v)) := by
    intro g hg u v huv
    have e1 : (g : Matrix _ _ K)ᵀ * (C * (g : Matrix _ _ K).map σ₀ * C⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGC g hg, hCC]
    have e2 := mul_eq_one_comm.1 e1
    rw [← huv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e2,
      Matrix.one_mulVec]
  let f1 : (Fin n → K) →+ (Fin n → K) :=
    { toFun := fun w => sv σ₀ (C⁻¹ *ᵥ f w)
      map_zero' := by funext i; simp [sv]
      map_add' := fun v w => by funext i; simp [sv, Matrix.mulVec_add] }
  obtain ⟨κ, hκ⟩ := hcomm f1 fun g hg v => by
    change sv σ₀ (C⁻¹ *ᵥ f _) = _ *ᵥ sv σ₀ (C⁻¹ *ᵥ f v)
    rw [hstep g (hTG hg) _ _ (hf g hg v), Matrix.mulVec_mulVec (M := C⁻¹) (N := C), hCC',
      Matrix.one_mulVec,
      sv_mulVec, hmm]
  have hfw : ∀ w, f w = C *ᵥ (σ₀ κ • sv σ₀ w) := by
    intro w
    have e := congrArg (sv σ₀) (hκ w)
    change sv σ₀ (sv σ₀ (C⁻¹ *ᵥ f w)) = _ at e
    rw [hsv] at e
    have e' : sv σ₀ (κ • w) = σ₀ κ • sv σ₀ w := funext fun i => by simp [sv]
    rw [e'] at e
    rw [← e, Matrix.mulVec_mulVec, hCC, Matrix.one_mulVec]
  rw [hfw, hfw, Matrix.mulVec_smul, Matrix.mulVec_smul, sv_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hGC h hh, Matrix.mulVec_smul]

end GroupIso.F3ReprRed
