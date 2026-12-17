import GroupIso.Cited.Structural.DjamentVespa2010
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The functors `I_a` and `I_a ⊗ I_b ⊗ I_c` evaluated on `K^{2m}` (wave 23, key DV)

`evalRep (twT K ![a]) (spG J)` is the twisted natural module `V^{[a]}` (`spTwistRep J a`) and
`evalRep (twT K ![a, b, c]) (spG J)` is `V^{[a]} ⊗ (V^{[b]} ⊗ V^{[c]})`, so with
[DV10, Cor 3.33] (`Cited.djamentVespa10_sp_h1_ext`) the dimensions of `H^1(Sp(J), V^{[a]})` and
`H^1(Sp(J), V^{[a]} ⊗ V^{[b]} ⊗ V^{[c]})` are those of `Ext¹_𝓕(K[Λ²], I_a)` and
`Ext¹_𝓕(K[Λ²], I_a ⊗ I_b ⊗ I_c)` (`tensor:sp-cubic-cohomology`).
-/

namespace GroupIso.W23DV

open GroupIso.Classical GroupIso.Cited CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]

theorem finrank_H_eq_of_equiv {G V V' : Type} [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (ρ : Representation K G V) (ρ' : Representation K G V')
    (e : V ≃ₗ[K] V') (he : ∀ g, e.toLinearMap ∘ₗ ρ g = ρ' g ∘ₗ e.toLinearMap) (i : ℕ) :
    Module.finrank K (groupCohomology (Rep.of ρ) i) =
      Module.finrank K (groupCohomology (Rep.of ρ') i) :=
  (groupCohomology.mapIso (MulEquiv.refl G) e (A := Rep.of ρ') (B := Rep.of ρ)
    (fun g => he g) i).toLinearEquiv.finrank_eq

variable [CharP K 2] {N : ℕ}

theorem frob_eq (r : ℕ) (x : K) : iterateFrobenius K 2 r x = x ^ 2 ^ r := by
  simp [iterateFrobenius_def]

/-- `I_a(K^N) = V^{[a]}`. -/
noncomputable def evalOneEquiv (N : ℕ) : (twT K ![(0 : ℕ)]).obj (FinV.ofFin N) ≃ₗ[K] (Fin N → K) :=
  LinearEquiv.funCongrLeft K K (Equiv.funUnique (Fin 1) (Fin N)).symm

theorem evalOne_equivariant (J : Matrix (Fin N) (Fin N) K) (a : ℕ) (g : spG J) :
    (LinearEquiv.funCongrLeft K K (Equiv.funUnique (Fin 1) (Fin N)).symm).toLinearMap ∘ₗ
        evalRep (twT K ![a]) (spG J) g =
      spTwistRep J a g ∘ₗ
        (LinearEquiv.funCongrLeft K K (Equiv.funUnique (Fin 1) (Fin N)).symm).toLinearMap := by
  ext v i
  simp only [Function.comp_apply, spTwistRep, MonoidHom.coe_comp, Subgroup.coe_subtype]
  show ∑ x : Fin 1 → Fin N, twEnt K ![a] (((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K))
      (fun _ => i) x * v x = _
  simp only [twEnt, Matrix.of_apply, Fin.prod_univ_one, Matrix.cons_val_zero, twistHom,
    Matrix.GeneralLinearGroup.map]
  rw [← (Equiv.funUnique (Fin 1) (Fin N)).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

/-- Coordinates of `(Fin 3 → Fin N)`. -/
def idx3 (N : ℕ) : (Fin 3 → Fin N) ≃ Fin N × (Fin N × Fin N) where
  toFun y := (y 0, (y 1, y 2))
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv y := by funext t; fin_cases t <;> rfl
  right_inv p := rfl

@[simp] theorem idx3_apply (N : ℕ) (y : Fin 3 → Fin N) : idx3 N y = (y 0, (y 1, y 2)) := rfl

@[simp] theorem idx3_symm_apply (N : ℕ) (p : Fin N × (Fin N × Fin N)) :
    (idx3 N).symm p = ![p.1, p.2.1, p.2.2] := rfl

/-- The basis `e_i ⊗ (e_j ⊗ e_k)` of `V ⊗ (V ⊗ V)`. -/
noncomputable def cubeBasis (N : ℕ) :
    Module.Basis (Fin N × (Fin N × Fin N)) K ((Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K))) :=
  (Pi.basisFun K (Fin N)).tensorProduct
    ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))

/-- `V ⊗ (V ⊗ V) = (I_a ⊗ I_b ⊗ I_c)(K^N)` as functions on `Fin 3 → Fin N`. -/
noncomputable def evalCubeInv (N : ℕ) :
    (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K)) ≃ₗ[K] ((Fin 3 → Fin N) → K) :=
  (cubeBasis N).equivFun ≪≫ₗ LinearEquiv.funCongrLeft K K (idx3 N)

omit [CharP K 2] in
theorem evalCubeInv_apply (N : ℕ) (t : (Fin N → K) ⊗[K] ((Fin N → K) ⊗[K] (Fin N → K)))
    (y : Fin 3 → Fin N) : evalCubeInv N t y = (cubeBasis N).repr t (idx3 N y) := rfl

omit [CharP K 2] in
theorem evalCubeInv_tmul (N : ℕ) (u v w : Fin N → K) (y : Fin 3 → Fin N) :
    evalCubeInv N (u ⊗ₜ[K] (v ⊗ₜ[K] w)) y = u (y 0) * (v (y 1) * w (y 2)) := by
  rw [evalCubeInv_apply, cubeBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [idx3_apply, Pi.basisFun_repr]
  ring

theorem twist_mulVec_single (J : Matrix (Fin N) (Fin N) K) (a : ℕ) (g : spG J) (i p : Fin N) :
    spTwistRep J a g (Pi.single i 1) p =
      (((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) p i) ^ 2 ^ a := by
  simp only [spTwistRep, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    matRep_apply, twistHom, Matrix.GeneralLinearGroup.map]
  rw [Matrix.mulVec_single]
  simp [frob_eq, RingHom.mapMatrix_apply]

theorem evalCube_equivariant (J : Matrix (Fin N) (Fin N) K) (a b c : ℕ) (g : spG J) :
    (evalCubeInv N).toLinearMap ∘ₗ
        ((spTwistRep J a).tprod ((spTwistRep J b).tprod (spTwistRep J c))) g =
      evalRep (twT K ![a, b, c]) (spG J) g ∘ₗ (evalCubeInv N).toLinearMap := by
  refine (cubeBasis N).ext fun ⟨i, j, k⟩ => ?_
  funext y
  have hB : ∀ (q : Fin N × (Fin N × Fin N)) (x : Fin 3 → Fin N),
      evalCubeInv N (cubeBasis N q) x = if idx3 N x = q then (1 : K) else 0 := by
    intro q x
    rw [evalCubeInv_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : idx3 N x = q
    · simp only [h, ite_true]
    · simp only [Ne.symm h, h, ite_false]
  show evalCubeInv N (((spTwistRep J a).tprod ((spTwistRep J b).tprod (spTwistRep J c))) g
      (cubeBasis N (i, j, k))) y =
    ∑ x : Fin 3 → Fin N, twEnt K ![a, b, c] (((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)) y x *
      evalCubeInv N (cubeBasis N (i, j, k)) x
  simp only [hB, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ((idx3 N).symm (i, j, k))]
  · rw [ite_eq_left_iff.2 (fun h => absurd (by simp) h)]
    simp only [cubeBasis, Module.Basis.tensorProduct_apply, Pi.basisFun_apply,
      Representation.tprod_apply, TensorProduct.map_tmul, evalCubeInv_tmul, twist_mulVec_single,
      twEnt, Matrix.of_apply, Fin.prod_univ_three]
    simp
    ring
  · intro x _ hx
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [← h, Equiv.symm_apply_apply]) hx
  · simp

/-- `dim H^1(Sp(J), V^{[a]}) = dim Ext¹_𝓕(K[Λ²], I_a)` ([DV10, Cor 3.33]). -/
theorem finrank_h1_twist [Fintype K] {m : ℕ} (hm : 9 ≤ m)
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid) (a : ℕ) :
    Module.finrank K (groupCohomology (Rep.of (spTwistRep J a)) 1) =
      Module.finrank K (Ext1 (altA K) (twT K ![a])) := by
  obtain ⟨e⟩ := djamentVespa10_sp_h1_ext (r := 1) (by omega) J hJ ![a]
  rw [← e.finrank_eq]
  exact (finrank_H_eq_of_equiv _ _ (evalOneEquiv (K := K) (2 * m)) (fun g =>
    evalOne_equivariant J a g) 1).symm

/-- `dim H^1(Sp(J), V^{[a]} ⊗ V^{[b]} ⊗ V^{[c]}) = dim Ext¹_𝓕(K[Λ²], I_a ⊗ I_b ⊗ I_c)`
([DV10, Cor 3.33]). -/
theorem finrank_h1_cube [Fintype K] {m : ℕ} (hm : 11 ≤ m)
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid) (a b c : ℕ) :
    Module.finrank K (groupCohomology (Rep.of
        ((spTwistRep J a).tprod ((spTwistRep J b).tprod (spTwistRep J c)))) 1) =
      Module.finrank K (Ext1 (altA K) (twT K ![a, b, c])) := by
  obtain ⟨e⟩ := djamentVespa10_sp_h1_ext (r := 3) (by omega) J hJ ![a, b, c]
  rw [← e.finrank_eq]
  exact finrank_H_eq_of_equiv _ _ (evalCubeInv (K := K) (2 * m)) (fun g =>
    evalCube_equivariant J a b c g) 1

end GroupIso.W23DV
