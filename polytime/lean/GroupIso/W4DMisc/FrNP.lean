import GroupIso.W4DMisc.FrDec
import GroupIso.W4DMisc.FrSub

/-!
# `transport:frames`: the numerator and the denominator

`transport:actions-exact-quotient-changes`, `transport:frames`: the numerator of the instance is `N = Hom(E, V ⊗ U₀)` and
the denominator `P = Hom(E, V ⊗ K₀)` (the quotient `U₀/K₀ ≅ M` pulled back). In the coordinates
`frPsi`, the listed spanning vectors `frHom us` span the image of `homSub (V ⊗ span us)`
(`spanVecs_frHom`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.Alg2.FpA Matrix

section NP

variable (r c : ℕ) (I : FramesInst) [Fact I.p.Prime] (hs : I.s ≤ I.dims.length)
  (hvs : I.vIdx < I.s) (hcap : ∀ cc ∈ I.C₀, compDim I.d cc ≤ frCap r I)

theorem decFp_getD_zero (u : FVec) (k : ℕ) :
    decFp I.p (u.getD k [0]) = decFp I.p (u.getD k []) := by
  by_cases hk : k < u.length
  · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    simp [decFp]

include hcap in
theorem decMat_colMat {i j : ℕ} (hi : i < I.d I.vIdx) (hj : j < I.e) (u : FVec) :
    decMat (decFp I.p) (I.d I.vIdx * I.D₀) I.e (colMat r I i u j) =
      colX ⟨j, hj⟩ (pureL ⟨i, hi⟩ (decVec (decFp I.p) I.D₀ u)) := by
  ext rr jj
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective rr
  have hk := k.2
  have hrr : ((finProdFinEquiv (i', k) : Fin (I.d I.vIdx * I.D₀)) : ℕ) < frA I * frD0 r I := by
    rw [frD0_eq_D₀ r I hcap]; exact (finProdFinEquiv (i', k)).2
  simp only [decMat, colMat]
  rw [FqLA.getD_map_range _ _ _ hrr, FqLA.getD_map_range _ _ _ jj.2]
  simp only [colX, pureL, pureT, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Equiv.symm_apply_apply, frD0_eq_D₀ r I hcap, finProdFinEquiv_apply_val]
  have h1 : (k + I.D₀ * i') / I.D₀ = i' := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
  have h2 : (k + I.D₀ * i') % I.D₀ = k := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  rw [h1, h2]
  by_cases hjj : jj = ⟨j, hj⟩
  · subst hjj
    by_cases hii : i' = ⟨i, hi⟩
    · subst hii; simpa [decVec, List.getD_eq_getElem?_getD] using decFp_getD_zero I u k
    · have : (i' : ℕ) ≠ i := fun h => hii (Fin.ext h)
      simp [this, hii, decFp]
  · have : (jj : ℕ) ≠ j := fun h => hjj (Fin.ext h)
    simp [this, hjj, decFp]

include hcap in
/-- **The listed vectors `frHom us` span `Hom(E, V ⊗ span us)`** (in the coordinates `frPsi`). -/
theorem spanVecs_frHom (us : List FVec) :
    spanVecs (decFp I.p) (frBase r c I).D (frHom r I us) =
      (homSub (tensorLeft (I.d I.vIdx) (spanVecs (decFp I.p) I.D₀ us)) I.e).map
        (frPsi r c I hs hvs) := by
  rw [spanVecs, spanVecs, homSub_tensorLeft_span, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image, frHom, List.mem_flatMap, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨v, ⟨i, hi, u, hu, j, hj, rfl⟩, rfl⟩
    refine ⟨colX ⟨j, hj⟩ (pureL ⟨i, hi⟩ (decVec (decFp I.p) I.D₀ u)),
      ⟨⟨i, hi⟩, _, ⟨j, hj⟩, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
    rw [decVec_frVec r c I hs hvs hcap, decMat_colMat r I hcap hi hj]
    rfl
  · rintro ⟨X, ⟨i, _, j, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨i, i.2, u, hu, j, j.2, rfl⟩, ?_⟩
    rw [decVec_frVec r c I hs hvs hcap, decMat_colMat r I hcap i.2 j.2]

end NP

end GroupIso.W4DMisc
