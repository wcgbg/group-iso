import GroupIso.Classical.P6bPrCubA.SpCoordA

/-!
# The symplectic coordinate argument: hyperbolic scalings and the eligible twists

`tensor:binary-insertion-support`, in the namespace `GroupIso.Classical.P6bPrCubA`. For a hyperbolic basis
`bs` of `J`, a plane `j` and `t ≠ 0`, `sclGL bs j t` scales `e_j` by `t` and `f_j` by `t⁻¹`; it
lies in `Sp(J)` (`sclGL_mem`). `twist_core`: if the pairing coefficient of a form in a plane is
multiplied by `ψ₂(t⁻¹) ψ₃(t)` under the scaling while the coefficient in another plane is
unchanged, and it is nonzero, then `ψ₂(t⁻¹) ψ₃(t) = 1`.
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped TensorProduct

section Scaling

variable {K : Type} [Field K] [CharP K 2] {n m : ℕ}

/-- The scalars of the hyperbolic scaling: `t` on `e_j`, `t⁻¹` on `f_j`, `1` elsewhere. -/
def scl (j : Fin m) (t : K) (a : Fin m × Bool) : K :=
  if a.1 = j then (if a.2 then t⁻¹ else t) else 1

omit [CharP K 2] in
theorem scl_mul_inv {j : Fin m} {t : K} (ht : t ≠ 0) (a : Fin m × Bool) :
    scl j t a * scl j t⁻¹ a = 1 := by
  unfold scl
  split_ifs <;> simp [ht]

omit [CharP K 2] in
theorem scl_ne (j : Fin m) (t : K) {a : Fin m × Bool} (h : a.1 ≠ j) : scl j t a = 1 := by
  simp [scl, h]

/-- The scaling as a linear map. -/
noncomputable def sclMap (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (j : Fin m) (t : K) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  bs.constr K fun a => scl j t a • bs a

omit [CharP K 2] in
theorem sclMap_basis (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (j : Fin m) (t : K)
    (a : Fin m × Bool) : sclMap bs j t (bs a) = scl j t a • bs a :=
  bs.constr_basis K _ a

omit [CharP K 2] in
theorem sclMap_comp (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (j : Fin m) {t : K}
    (ht : t ≠ 0) : sclMap bs j t ∘ₗ sclMap bs j t⁻¹ = LinearMap.id := by
  refine bs.ext fun a => ?_
  rw [LinearMap.comp_apply, sclMap_basis, map_smul, sclMap_basis, smul_smul, mul_comm,
    scl_mul_inv ht, one_smul, LinearMap.id_apply]

/-- The hyperbolic scaling as an element of `GL`. -/
noncomputable def sclGL (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (j : Fin m) {t : K}
    (ht : t ≠ 0) : GL (Fin n) K :=
  ⟨LinearMap.toMatrix' (sclMap bs j t), LinearMap.toMatrix' (sclMap bs j t⁻¹),
    by rw [← LinearMap.toMatrix'_comp, sclMap_comp bs j ht, LinearMap.toMatrix'_id],
    by
      have h := sclMap_comp bs j (inv_ne_zero ht)
      rw [inv_inv] at h
      rw [← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id]⟩

omit [CharP K 2] in
theorem sclGL_mulVec (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (j : Fin m) {t : K}
    (ht : t ≠ 0) (x : Fin n → K) :
    (sclGL bs j ht : Matrix (Fin n) (Fin n) K) *ᵥ x = sclMap bs j t x :=
  LinearMap.toMatrix'_mulVec _ x

omit [CharP K 2] in
theorem sclGL_inv_mulVec (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (j : Fin m) {t : K}
    (ht : t ≠ 0) (x : Fin n → K) :
    (((sclGL bs j ht)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x = sclMap bs j t⁻¹ x :=
  LinearMap.toMatrix'_mulVec _ x

/-- The hyperbolic scaling lies in `Sp(J)`. -/
theorem sclGL_mem (J : Matrix (Fin n) (Fin n) K) (bs : Module.Basis (Fin m × Bool) K (Fin n → K))
    (hgram : ∀ p q, bs p ⬝ᵥ J *ᵥ bs q = hypGram p q) (j : Fin m) {t : K} (ht : t ≠ 0) :
    sclGL bs j ht ∈ spG J := by
  refine mem_formStab_of _ J _ fun x y => ?_
  simp only [RingHom.id_apply, sclGL_mulVec]
  have key : (bJ J).compl₁₂ (sclMap bs j t) (sclMap bs j t) = bJ J := by
    refine LinearMap.ext_basis bs bs fun a b => ?_
    rw [LinearMap.compl₁₂_apply, sclMap_basis, sclMap_basis, map_smul, map_smul,
      LinearMap.smul_apply, bJ_apply, hgram, smul_eq_mul, smul_eq_mul, hypGram_two]
    by_cases h : a.1 = b.1 ∧ a.2 ≠ b.2
    · obtain ⟨h1, h2⟩ := h
      simp only [h1, ne_eq, h2, not_false_eq_true, and_self, ↓reduceIte, mul_one]
      unfold scl
      by_cases hb : b.1 = j
      · simp only [h1, hb, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true a.2 with ha | ha <;>
          rcases Bool.eq_false_or_eq_true b.2 with hb2 | hb2 <;>
          simp_all
      · simp [h1, hb]
    · simp [h]
  have := congrArg (fun B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K => B x y) key
  simpa [LinearMap.compl₁₂_apply, bJ_apply] using this

end Scaling

section TwistCore

variable {K : Type} [Field K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] {m : ℕ}
  {B : V →ₗ[K] V →ₗ[K] K} {e : Fin m × Bool → V}

/-- **The eligible-twist computation** (`tensor:binary-insertion-support`): a nonzero pairing coefficient
multiplied by `c` under a scaling of its plane, while unchanged in another plane, forces
`c = 1`. -/
theorem twist_core (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {G H : V → V → V → K}
    (hG : PTForm B G) (hH : PTForm B H) (c : K) {a : Fin m × Bool} {j l : Fin m}
    (haj : a.1 ≠ j) (hla : l ≠ a.1) (hlj : l ≠ j)
    (hj : H (e a) (e (j, false)) (e (j, true)) = c * G (e a) (e (j, false)) (e (j, true)))
    (hl : H (e a) (e (l, false)) (e (l, true)) = G (e a) (e (l, false)) (e (l, true)))
    (hne : G (e a) (e (j, false)) (e (j, true)) ≠ 0) : c = 1 := by
  have h1 := ptF_rel hgram hH (p := a) (q := (j, false)) (q' := (l, false)) haj (Ne.symm hla)
    (Ne.symm hlj)
  have h2 := ptF_rel hgram hG (p := a) (q := (j, false)) (q' := (l, false)) haj (Ne.symm hla)
    (Ne.symm hlj)
  simp only [hypPt, Bool.not_false] at h1 h2
  rw [hj, hl, ← h2] at h1
  have : (c - 1) * G (e a) (e (j, false)) (e (j, true)) = 0 := by rw [sub_mul, h1, one_mul,
    sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)

end TwistCore

end GroupIso.Classical.P6bPrCubA
