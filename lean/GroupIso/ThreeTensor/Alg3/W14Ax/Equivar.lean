import GroupIso.ThreeTensor.Alg3.W14Ax.Contract

/-!
# Equivariance of the contractions and insertions

The contractions `c₁₂, c₁₃, c₂₃ : V^{⊗3} → V` and the insertions `ins₁₂, ins₁₃, ins₂₃ : V → V^{⊗3}`
of the symplectic cube commute with `Sp` (`c12_kr`, …, `ins12_kr`, …), and the contractions
intertwine the derivations of the Lie algebra (`c12_dv`, …). The proofs reduce to pure tensors,
where the contraction is the symplectic form `om` of two factors, which is `Sp`-invariant
(`om_kr`) and killed by the Lie algebra (`om_dv`).

These are the equivariant contraction and insertion maps of the position summands of `cubic:detection` in the symplectic case. All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## The symplectic form -/

/-- The standard symplectic form `ω(f, h) = Σ_y sg y f(y) h(y')`. -/
def om (f h : Lt m → K) : K := ∑ y, sg y * (f y * h (pt y))

theorem Jm_mulVec (h : Lt m → K) (y : Lt m) :
    ((Jm : Matrix (Lt m) (Lt m) K) *ᵥ h) y = sg y * h (pt y) := by
  simp only [Matrix.mulVec, dotProduct, Jm_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem om_eq (f h : Lt m → K) : om f h = f ⬝ᵥ ((Jm : Matrix (Lt m) (Lt m) K) *ᵥ h) := by
  simp only [om, dotProduct, Jm_mulVec]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem dot_mulVec_mulVec (g J : Matrix (Lt m) (Lt m) K) (f h : Lt m → K) :
    (g *ᵥ f) ⬝ᵥ (J *ᵥ (g *ᵥ h)) = f ⬝ᵥ ((gᵀ * J * g) *ᵥ h) := by
  rw [Matrix.dotProduct_mulVec (g *ᵥ f) J, Matrix.dotProduct_mulVec _ g h,
    Matrix.dotProduct_mulVec f _ h, ← Matrix.vecMul_transpose g f, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]

theorem om_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (f h : Lt m → K) :
    om (g *ᵥ f) (g *ᵥ h) = om f h := by
  rw [om_eq, om_eq, dot_mulVec_mulVec, hg]

theorem om_dv {X : Matrix (Lt m) (Lt m) K} (hX : IsLie X) (f h : Lt m → K) :
    om (X *ᵥ f) h + om f (X *ᵥ h) = 0 := by
  rw [om_eq, om_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (X *ᵥ f),
    ← Matrix.vecMul_transpose X f, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
    ← dotProduct_add, ← Matrix.add_mulVec, hX, Matrix.zero_mulVec, dotProduct_zero]

theorem Jm_mul_Jm : (Jm : Matrix (Lt m) (Lt m) K) * Jm = -1 := by
  ext x y
  simp only [Matrix.mul_apply, Jm_apply, ite_mul, zero_mul, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, pt_pt, eq_comm (a := y)]
  by_cases h : x = y
  · subst h; simp [sg_pt, sg_mul_self]
  · simp [h]

theorem isSp_mul_transpose {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) : g * Jm * gᵀ = Jm := by
  have hM : -(Jm * gᵀ * Jm) * g = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg, Jm_mul_Jm,
      neg_neg]
  have hM' := mul_eq_one_comm.1 hM
  have e : g * Jm * gᵀ * (Jm * Jm) = -Jm := by
    calc g * Jm * gᵀ * (Jm * Jm) = -(g * -(Jm * gᵀ * Jm)) * Jm := by
          simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -Jm := by rw [hM']; simp
  rw [Jm_mul_Jm, Matrix.mul_neg, Matrix.mul_one] at e
  exact neg_inj.1 e

theorem sum_sg_mul (g : Matrix (Lt m) (Lt m) K) (hg : IsSp g) (a b : Lt m) :
    ∑ y, sg y * (g a y * g b (pt y)) = (Jm : Matrix (Lt m) (Lt m) K) a b := by
  rw [← isSp_mul_transpose hg, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (pt y)]
  · simp [Jm_apply]; ring
  · intro z _ hz; simp [Jm_apply, hz]
  · simp

/-! ## Contractions of pure tensors -/

theorem c23_t3 (f g h : Lt m → K) : c23 (t3 f g h) = om g h • f := by
  funext x; simp only [c23_apply, t3_apply, om, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_; ring

theorem c13_t3 (f g h : Lt m → K) : c13 (t3 f g h) = om f h • g := by
  funext x; simp only [c13_apply, t3_apply, om, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_; ring

theorem c12_t3 (f g h : Lt m → K) : c12 (t3 f g h) = om f g • h := by
  funext x; simp only [c12_apply, t3_apply, om, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_; ring

/-- Two linear maps on the cube agreeing on pure tensors of basis vectors agree. -/
theorem lin_ext_t3 {M : Type*} [AddCommGroup M] [Module K M]
    {F G : (I3 (Lt m) → K) →ₗ[K] M}
    (h : ∀ x y z : Lt m, F (t3 (ev x) (ev y) (ev z)) = G (t3 (ev x) (ev y) (ev z))) : F = G := by
  refine LinearMap.pi_ext fun ι c => ?_
  have e : (Pi.single ι c : I3 (Lt m) → K) = c • bv ι := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨x, y, z⟩ := ι
  rw [e, map_smul, map_smul, bv_eq_t3, h]

/-! ## Equivariance -/

theorem c23_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (f : I3 (Lt m) → K) :
    c23 (kr g g g *ᵥ f) = g *ᵥ c23 f := by
  have := lin_ext_t3 (F := c23 ∘ₗ Matrix.mulVecLin (kr g g g)) (G := Matrix.mulVecLin g ∘ₗ c23)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, c23_t3, om_kr hg,
        Matrix.mulVec_smul])
  exact LinearMap.congr_fun this f

theorem c13_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (f : I3 (Lt m) → K) :
    c13 (kr g g g *ᵥ f) = g *ᵥ c13 f := by
  have := lin_ext_t3 (F := c13 ∘ₗ Matrix.mulVecLin (kr g g g)) (G := Matrix.mulVecLin g ∘ₗ c13)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, c13_t3, om_kr hg,
        Matrix.mulVec_smul])
  exact LinearMap.congr_fun this f

theorem c12_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (f : I3 (Lt m) → K) :
    c12 (kr g g g *ᵥ f) = g *ᵥ c12 f := by
  have := lin_ext_t3 (F := c12 ∘ₗ Matrix.mulVecLin (kr g g g)) (G := Matrix.mulVecLin g ∘ₗ c12)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, c12_t3, om_kr hg,
        Matrix.mulVec_smul])
  exact LinearMap.congr_fun this f

theorem c23_dv {X : Matrix (Lt m) (Lt m) K} (hX : IsLie X) (f : I3 (Lt m) → K) :
    c23 (dv X *ᵥ f) = X *ᵥ c23 f := by
  have := lin_ext_t3 (F := c23 ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin X ∘ₗ c23)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, dv_t3, map_add, c23_t3,
        Matrix.mulVec_smul]
      rw [add_assoc, ← add_smul, om_dv hX, zero_smul, add_zero])
  exact LinearMap.congr_fun this f

theorem c13_dv {X : Matrix (Lt m) (Lt m) K} (hX : IsLie X) (f : I3 (Lt m) → K) :
    c13 (dv X *ᵥ f) = X *ᵥ c13 f := by
  have := lin_ext_t3 (F := c13 ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin X ∘ₗ c13)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, dv_t3, map_add, c13_t3,
        Matrix.mulVec_smul]
      rw [add_comm (om (X *ᵥ ev x) (ev z) • ev y), add_assoc, ← add_smul, om_dv hX, zero_smul,
        add_zero])
  exact LinearMap.congr_fun this f

theorem c12_dv {X : Matrix (Lt m) (Lt m) K} (hX : IsLie X) (f : I3 (Lt m) → K) :
    c12 (dv X *ᵥ f) = X *ᵥ c12 f := by
  have := lin_ext_t3 (F := c12 ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin X ∘ₗ c12)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, dv_t3, map_add, c12_t3,
        Matrix.mulVec_smul]
      rw [← add_smul, om_dv hX, zero_smul, zero_add])
  exact LinearMap.congr_fun this f

theorem kr_apply3 (g : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) (x y z : Lt m) :
    (kr g g g *ᵥ w) (x, y, z) = ∑ u, ∑ v, ∑ t, g x u * (g y v * g z t) * w (u, v, t) := by
  simp only [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type]

theorem ins23_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (v : Lt m → K) :
    ins23 (g *ᵥ v) = kr g g g *ᵥ ins23 v := by
  funext ⟨x, a, b⟩
  rw [kr_apply3, ins23_apply, ← Jm_apply, ← sum_sg_mul g hg]
  have inner : ∀ u, ∑ v', ∑ t, g x u * (g a v' * g b t) * ins23 v (u, v', t) =
      g x u * v u * ∑ y, sg y * (g a y * g b (pt y)) := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (pt y)]
    · simp [ins23_apply]; ring
    · intro t _ ht; simp [ins23_apply, ht]
    · simp
  rw [Finset.sum_congr rfl fun u _ => inner u, ← Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]
  ring

theorem ins13_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (v : Lt m → K) :
    ins13 (g *ᵥ v) = kr g g g *ᵥ ins13 v := by
  funext ⟨x, a, b⟩
  rw [kr_apply3, ins13_apply, ← Jm_apply, ← sum_sg_mul g hg]
  have inner : ∀ u, ∑ v', ∑ t, g x u * (g a v' * g b t) * ins13 v (u, v', t) =
      sg u * (g x u * g b (pt u)) * ∑ v', g a v' * v v' := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (pt u)]
    · simp [ins13_apply]; ring
    · intro t _ ht; simp [ins13_apply, ht]
    · simp
  rw [Finset.sum_congr rfl fun u _ => inner u, ← Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]

theorem ins12_kr {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (v : Lt m → K) :
    ins12 (g *ᵥ v) = kr g g g *ᵥ ins12 v := by
  funext ⟨x, a, b⟩
  rw [kr_apply3, ins12_apply, ← Jm_apply, ← sum_sg_mul g hg]
  have inner : ∀ u, ∑ v', ∑ t, g x u * (g a v' * g b t) * ins12 v (u, v', t) =
      sg u * (g x u * g a (pt u)) * ∑ t, g b t * v t := by
    intro u
    rw [Finset.sum_eq_single (pt u), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp [ins12_apply]; ring
    · intro y _ hy
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [ins12_apply, hy]
    · simp
  rw [Finset.sum_congr rfl fun u _ => inner u, ← Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]

end GroupIso.W14Ax
