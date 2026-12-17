import GroupIso.Classical.Models
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duals of basic modules

The dual of a basic module (`family:representation-reduction`, `family:odd-target-models`) is a basic module: the contragredient
`g ↦ ρ(g)^{-t}` of a natural, dual or Frobenius-twisted module `V` of a factor, restricted along
`e : L → K_i` and written in an `L`-basis `b`, is the dual or natural module of the same twist,
written in the basis dual to `b` for the nondegenerate `L`-bilinear form `(v, w) ↦ φ(v ⬝ w)`, where
`φ : K_i → L` is any nonzero `L`-linear functional. This is used to read a summand
`A ↦ ρ₁(g) A ρ₂(g)ᵀ` of a presented target model as `Hom(X, Y)` with `ρ_X = ρ₂^{-t}`
(`family:odd-target-models`).

* `dualHom_dualHom`: `(g^{-t})^{-t} = g`.
* `twistDualHom_not`: the twisted module of the opposite kind is the contragredient.
* `isBasicRep_dual`: basic modules are closed under the contragredient.
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical

theorem dualHom_dualHom {K : Type*} [Field K] (n : ℕ) (g : GL (Fin n) K) :
    dualHom n (dualHom n g) = g :=
  Units.ext rfl

theorem dualHom_comp_dualHom {K : Type*} [Field K] {G : Type*} [Group G] (n : ℕ)
    (ρ : G →* GL (Fin n) K) : (dualHom n).comp ((dualHom n).comp ρ) = ρ := by
  ext g : 1
  exact dualHom_dualHom n (ρ g)

theorem twistDualHom_not {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n r : ℕ)
    (dual : Bool) (g : GL (Fin n) K) :
    twistDualHom p n r (!dual) g = dualHom n (twistDualHom p n r dual g) := by
  cases dual
  · simp [twistDualHom]
  · simp [twistDualHom, dualHom_dualHom]

variable {p t : ℕ} [Fact p.Prime]

/-- **The contragredient of a basic module is basic.** If `ρ` is trivial or the natural, dual or
twisted module `V` of a factor written in an `L`-basis `b`, then `g ↦ ρ(g)^{-t}` is trivial or the
module of the opposite kind (`dual ↦ !dual`, the contragredient of `V`), written in the basis dual
to `b` for the `L`-bilinear form `(v, w) ↦ φ(v ⬝ w)` (`φ ≠ 0` an `L`-linear functional on `K_i`),
which is nondegenerate and satisfies `φ(M^{-t} v ⬝ M w) = φ(v ⬝ w)`. -/
theorem isBasicRep_dual (F : Fin t → ClFactor p) {L : Type} [Field L] {a : ℕ}
    (ρ : ClProd F →* GL (Fin a) L) (h : IsBasicRep F ρ) :
    IsBasicRep F ((dualHom a).comp ρ) := by
  rcases h with h | ⟨i, e, r, dual, b, hb⟩
  · left
    intro g
    simp [h g]
  · right
    refine ⟨i, e, r, !dual, ?_⟩
    let _ : Module L (Fin (F i).n → (F i).K) := Module.compHom _ e
    let _ : Module L (F i).K := Module.compHom _ e
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : (F i).K) ≠ 0)
    -- the bilinear form `(v, w) ↦ φ (v ⬝ w)`
    let B : LinearMap.BilinForm L (Fin (F i).n → (F i).K) :=
      LinearMap.mk₂ L (fun (v w : Fin (F i).n → (F i).K) => φ (v ⬝ᵥ w))
        (fun v v' w => by rw [add_dotProduct, map_add])
        (fun c v w => by
          change φ ((e c • v) ⬝ᵥ w) = c • φ (v ⬝ᵥ w)
          rw [smul_dotProduct]
          exact φ.map_smul c (v ⬝ᵥ w))
        (fun v w w' => by rw [dotProduct_add, map_add])
        (fun c v w => by
          change φ (v ⬝ᵥ (e c • w)) = c • φ (v ⬝ᵥ w)
          rw [dotProduct_smul]
          exact φ.map_smul c (v ⬝ᵥ w))
    have hB : ∀ v w, B v w = φ (v ⬝ᵥ w) := fun _ _ => rfl
    have hsep : ∀ v : Fin (F i).n → (F i).K, (∀ w, φ (v ⬝ᵥ w) = 0) → v = 0 := by
      intro v hv
      funext k
      by_contra hk
      apply hφ
      have := hv (Pi.single k (v k)⁻¹)
      rwa [dotProduct_single, mul_inv_cancel₀ hk] at this
    have hnd : B.Nondegenerate := by
      refine ⟨fun v hv => hsep v fun w => hv w, fun w hw => hsep w fun v => ?_⟩
      rw [dotProduct_comm]
      exact hw v
    let b' := B.dualBasis hnd b
    have hb' : ∀ k l, B (b' k) (b l) = if l = k then 1 else 0 :=
      fun k l => LinearMap.BilinForm.apply_dualBasis_left hnd b k l
    refine ⟨b', fun g c => ?_⟩
    -- compare the `b'`-coordinates, which are the values of `B (·) (b l)`
    apply b'.repr.injective
    ext l
    rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply]
    -- the left side
    have hL : ∀ (x : Fin a → L) (l' : Fin a), B (∑ k, x k • b' k) (b l') = x l' := by
      intro x l'
      rw [map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, hb', smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hL]
    -- the right side: move the matrix to the other argument
    set M : GL (Fin (F i).n) (F i).K := twistDualHom p (F i).n r dual (ClProd.nat F i g) with hM
    have hM' : twistDualHom p (F i).n r (!dual) (ClProd.nat F i g) = dualHom _ M := by
      rw [twistDualHom_not]
    have hMinv : ((M⁻¹ : GL (Fin (F i).n) (F i).K) : Matrix (Fin (F i).n) (Fin (F i).n) (F i).K) =
        (↑(twistDualHom p (F i).n r dual (ClProd.nat F i g⁻¹)) :
          Matrix (Fin (F i).n) (Fin (F i).n) (F i).K) := by
      rw [map_inv, map_inv]
    have hbl : b l = ∑ k, (Pi.single l (1 : L) : Fin a → L) k • b k := by
      rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
      simp
    have hmove : ∀ v : Fin (F i).n → (F i).K,
        B (((dualHom _ M : GL _ _) : Matrix _ _ (F i).K) *ᵥ v) (b l) =
          B v (((M⁻¹ : GL _ _) : Matrix _ _ (F i).K) *ᵥ b l) := by
      intro v
      rw [hB, hB]
      congr 1
      simp only [dualHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
      rw [mulVec_transpose, dotProduct_mulVec]
    rw [hM', hmove, hMinv, hbl, ← hb (g⁻¹) (Pi.single l 1), map_sum]
    simp only [map_smul, hL, smul_eq_mul]
    -- both sides are `Σ_k ρ(g⁻¹)_{k l} c_k`
    have hdual : (((dualHom a).comp ρ) g : Matrix (Fin a) (Fin a) L) =
        ((ρ g⁻¹ : GL (Fin a) L) : Matrix _ _ L)ᵀ := by
      simp [dualHom, map_inv]
    rw [hdual]
    simp only [mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end GroupIso.Classical.W3Cogen
