import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The rank of the compressed contraction

An elementary fact for the loss in `ν` of the high-rank marked family
(`tensor:g7-unbalanced-pairing`): if `P = 1 - W X Q` (in
the application `X = (Q W)⁻¹`), then `P` is the identity on `ker Q`, so the rank of `C P` is at
least the dimension of `C (ker Q)`, which is `rank [C; Q] - rank Q`: the compressed contraction
`D_{v,w}(T) = T(v, -) ∘ P_{v,w}` has rank at least the compressed rank `rank D̃_v - rank Q(v, -)`
(`W17Unbal.crk`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix Module

/-- **The rank of `C P` is at least `rank [C; Q] - rank Q`** for `P = 1 - W (Q W)⁻¹ Q`, which is
the identity on `ker Q` (`tensor:g7-unbalanced-pairing`: "`im P_{v,w} = ker Q(v, -)`"). -/
theorem rank_proj_ge {K : Type*} [Field K] {a n b : ℕ}
    (M : Matrix (Fin (a + n)) (Fin b) K) (Cm : Matrix (Fin a) (Fin b) K)
    (Q : Matrix (Fin n) (Fin b) K) (hM1 : ∀ r c, M (Fin.castAdd n r) c = Cm r c)
    (hM2 : ∀ r c, M (Fin.natAdd a r) c = Q r c) (W : Matrix (Fin b) (Fin n) K) :
    M.rank - Q.rank ≤ (Cm * (1 - W * (Q * W)⁻¹ * Q)).rank := by
  set f := Cm.mulVecLin
  set q := Q.mulVecLin
  set m := M.mulVecLin
  set Pm := 1 - W * (Q * W)⁻¹ * Q
  -- `ker M = ker C ⊓ ker Q`
  have hker : ∀ y, y ∈ LinearMap.ker m ↔ Cm *ᵥ y = 0 ∧ Q *ᵥ y = 0 := by
    intro y
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      refine ⟨funext fun r => ?_, funext fun r => ?_⟩
      · have := congrFun h (Fin.castAdd n r)
        simpa [mulVec, dotProduct, hM1] using this
      · have := congrFun h (Fin.natAdd a r)
        simpa [mulVec, dotProduct, hM2] using this
    · rintro ⟨h1, h2⟩
      funext r
      refine Fin.addCases (fun r => ?_) (fun r => ?_) r
      · have := congrFun h1 r
        simpa [mulVec, dotProduct, hM1] using this
      · have := congrFun h2 r
        simpa [mulVec, dotProduct, hM2] using this
  -- `P` is the identity on `ker Q`
  have hP : ∀ y, Q *ᵥ y = 0 → Pm *ᵥ y = y := by
    intro y hy
    simp only [Pm, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hy,
      Matrix.mulVec_zero, sub_zero]
  -- the image of `ker Q` under `C`
  set g := f.domRestrict (LinearMap.ker q)
  have hrg : LinearMap.range g ≤ LinearMap.range (Cm * Pm).mulVecLin := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    refine ⟨y, ?_⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    simp only [Matrix.mulVecLin_apply, LinearMap.domRestrict_apply, g, f]
    rw [← Matrix.mulVec_mulVec, hP y hy]
  -- the kernel of the restriction embeds in `ker M`
  have hkg : finrank K (LinearMap.ker g) ≤ finrank K (LinearMap.ker m) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((LinearMap.ker q).subtype.comp (LinearMap.ker g).subtype).codRestrict
        (LinearMap.ker m) fun x => ?_) ?_
    · have hx := x.2
      rw [LinearMap.mem_ker] at hx
      have hxq := (x.1).2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxq
      refine (hker _).2 ⟨?_, hxq⟩
      exact hx
    · intro x y hxy
      have := congrArg Subtype.val hxy
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype] at this
      exact Subtype.ext (Subtype.ext this)
  have h1 := g.finrank_range_add_finrank_ker
  have h2 := q.finrank_range_add_finrank_ker
  have h3 := m.finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono hrg
  simp only [Module.finrank_fin_fun] at h2 h3
  have e1 : M.rank = finrank K (LinearMap.range m) := rfl
  have e2 : Q.rank = finrank K (LinearMap.range q) := rfl
  have e3 : (Cm * Pm).rank = finrank K (LinearMap.range (Cm * Pm).mulVecLin) := rfl
  omega

end GroupIso.W18Unbal
