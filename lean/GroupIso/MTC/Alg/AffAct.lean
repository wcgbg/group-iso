import GroupIso.MTC.Alg.Arith

/-!
# Affine actions by matrices, and the fibre step

The affine actions `α_g(x) = L_g x + c_g` of `def:affine-transporter`, with `c`
a 1-cocycle (`prelim:affine-cocycles`), and the step of `prop:affine-transporter-flag` (`subsec:lifting`) that applies Luks's quotient–fibre reduction `transport:fiber` to
one layer of an invariant flag.

* `AffAct G K D`: a linear part `L : G →* GL(K^D)` (as matrices) and a 1-cocycle `c`.
* `AffAct.act`: the affine action, and `AffAct.mat`: the homomorphism `g ↦ [[L_g, c_g], [0, 1]]`
  into `(D+1) × (D+1)` matrices, with `mat_mulVec_ext`.
* `AffAct.shift u`: the action conjugated by the translation by `u`,
  `x ↦ α_g(x + u) - u`, so that transporters from `u` become transporters from `0`.
* `AffAct.stab U`: for an invariant subspace `U`, the subgroup `{g : α_g(0) ∈ U}` of elements
  fixing `0 + U`; it acts on `U` (`act_mem`).
* `AffAct.fiber_iff`, `AffAct.fiber_mem_stab`: the fibre step. If `a` sends `0` into `t + U` and
  `W ≤ U` is invariant, then `a k` sends `0` into `t + W` exactly when `k` sends `0` into
  `α_{a⁻¹}(t) + W`, and every element sending `0` into `t + W` is `a k` with `k` in `stab U`.
-/

namespace GroupIso.MTC.Alg

open Matrix

/-- An affine action `x ↦ L_g x + c_g` of `G` on `K^D`: a linear part and a 1-cocycle. -/
structure AffAct (G K : Type*) [Group G] [CommRing K] (D : ℕ) where
  /-- The linear part. -/
  L : G →* Matrix (Fin D) (Fin D) K
  /-- The translation part. -/
  c : G → Fin D → K
  /-- The 1-cocycle identity `c_{gh} = c_g + L_g c_h`. -/
  coc : ∀ g h, c (g * h) = c g + L g *ᵥ c h

namespace AffAct

variable {G K : Type*} [Group G] [CommRing K] {D : ℕ} (A : AffAct G K D)

/-- The affine map `α_g`. -/
def act (g : G) (x : Fin D → K) : Fin D → K := A.L g *ᵥ x + A.c g

theorem c_one : A.c 1 = 0 := by
  have h := A.coc 1 1
  rw [mul_one, map_one, one_mulVec] at h
  simpa using h

theorem act_mul (g h : G) (x : Fin D → K) : A.act (g * h) x = A.act g (A.act h x) := by
  simp only [act, map_mul, ← mulVec_mulVec, mulVec_add, A.coc]
  abel

theorem act_one (x : Fin D → K) : A.act 1 x = x := by
  simp [act, A.c_one]

theorem act_inv_act (g : G) (x : Fin D → K) : A.act g⁻¹ (A.act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : G) (x : Fin D → K) : A.act g (A.act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_sub (g : G) (x y : Fin D → K) : A.act g x - A.act g y = A.L g *ᵥ (x - y) := by
  simp only [act, mulVec_sub]
  abel

theorem act_zero (g : G) : A.act g 0 = A.c g := by simp [act]

/-- The matrices `[[L_g, c_g], [0, 1]]`. -/
def mat : G →* Matrix (Fin (D + 1)) (Fin (D + 1)) K where
  toFun g := affMat (A.L g) (A.c g)
  map_one' := by rw [map_one, A.c_one, affMat_one_zero]
  map_mul' g h := by rw [affMat_mul, map_mul, A.coc, add_comm (A.c g)]

theorem mat_apply (g : G) : A.mat g = affMat (A.L g) (A.c g) := rfl

theorem mat_mulVec_ext (g : G) (x : Fin D → K) : A.mat g *ᵥ ext x = ext (A.act g x) := by
  rw [mat_apply, affMat_mulVec_ext]
  rfl

/-- The action conjugated by the translation by `u`: `x ↦ α_g(x + u) - u`. -/
def shift (u : Fin D → K) : AffAct G K D where
  L := A.L
  c g := A.L g *ᵥ u + A.c g - u
  coc g h := by
    simp only [map_mul, ← mulVec_mulVec, mulVec_add, mulVec_sub, A.coc]
    abel

theorem shift_act (u : Fin D → K) (g : G) (x : Fin D → K) :
    (A.shift u).act g x = A.act g (x + u) - u := by
  simp only [shift, act, mulVec_add]
  abel

theorem shift_mat (u : Fin D → K) (g : G) :
    (A.shift u).mat g = affMat 1 (-u) * A.mat g * affMat 1 u := by
  rw [mat_apply, mat_apply, affMat_mul, affMat_mul, one_mul, mul_one, one_mulVec]
  simp only [shift]
  congr 1
  abel

theorem affMat_neg_mul (u : Fin D → K) : affMat (1 : Matrix (Fin D) (Fin D) K) (-u) * affMat 1 u = 1 := by
  rw [affMat_mul, one_mul, one_mulVec, add_neg_cancel, affMat_one_zero]

theorem affMat_mulVec_neg (u x : Fin D → K) :
    affMat (1 : Matrix (Fin D) (Fin D) K) (-u) *ᵥ ext x = ext (x - u) := by
  rw [affMat_mulVec_ext, one_mulVec, sub_eq_add_neg]

/-! ### Invariant subspaces and the fibre step -/

/-- `U` is invariant under the linear part. -/
def Invariant (U : Submodule K (Fin D → K)) : Prop := ∀ g, ∀ x ∈ U, A.L g *ᵥ x ∈ U

variable {A}

theorem Invariant.mem_iff {U : Submodule K (Fin D → K)} (hU : A.Invariant U) (g : G)
    (x : Fin D → K) : A.L g *ᵥ x ∈ U ↔ x ∈ U := by
  refine ⟨fun h => ?_, hU g x⟩
  have := hU g⁻¹ _ h
  rwa [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec] at this

/-- The elements fixing `0 + U`. -/
def stab {U : Submodule K (Fin D → K)} (hU : A.Invariant U) : Subgroup G where
  carrier := {g | A.c g ∈ U}
  one_mem' := by simp [A.c_one]
  mul_mem' {g h} hg hh := by
    show A.c (g * h) ∈ U
    rw [A.coc]
    exact U.add_mem hg (hU g _ hh)
  inv_mem' {g} hg := by
    show A.c g⁻¹ ∈ U
    have h := A.coc g⁻¹ g
    rw [inv_mul_cancel, A.c_one] at h
    have : A.c g⁻¹ = -(A.L g⁻¹ *ᵥ A.c g) := eq_neg_of_add_eq_zero_left h.symm
    rw [this]
    exact U.neg_mem (hU _ _ hg)

theorem mem_stab {U : Submodule K (Fin D → K)} (hU : A.Invariant U) (g : G) :
    g ∈ stab hU ↔ A.act g 0 ∈ U := by
  rw [act_zero]; rfl

/-- An element of `stab U` maps `U` into `U`. -/
theorem act_mem {U : Submodule K (Fin D → K)} (hU : A.Invariant U) {g : G} (hg : g ∈ stab hU)
    {x : Fin D → K} (hx : x ∈ U) : A.act g x ∈ U :=
  U.add_mem (hU g x hx) hg

theorem act_sub_mem_iff {W : Submodule K (Fin D → K)} (hW : A.Invariant W) (g : G)
    (x y : Fin D → K) : A.act g x - A.act g y ∈ W ↔ x - y ∈ W := by
  rw [act_sub, hW.mem_iff]

/-- **The fibre step** (`transport:fiber`). With `ta = α_{a⁻¹}(t)`, the element
`a k` sends `0` into `t + W` exactly when `k` sends `0` into `ta + W`. -/
theorem fiber_iff {W : Submodule K (Fin D → K)} (hW : A.Invariant W) (a k : G)
    (t : Fin D → K) : A.act (a * k) 0 - t ∈ W ↔ A.act k 0 - A.act a⁻¹ t ∈ W := by
  have h := act_sub_mem_iff hW a (A.act k 0) (A.act a⁻¹ t)
  rwa [act_act_inv, ← act_mul] at h

/-- The target of the fibre lies in `U` when `a` sends `0` into `t + U`. -/
theorem fiber_target_mem {U : Submodule K (Fin D → K)} (hU : A.Invariant U) {a : G}
    {t : Fin D → K} (ha : A.act a 0 - t ∈ U) : A.act a⁻¹ t ∈ U := by
  have h := (act_sub_mem_iff hU a⁻¹ t (A.act a 0)).2 (by rw [← neg_sub]; exact U.neg_mem ha)
  rw [act_inv_act] at h
  simpa using h

/-- Every element sending `0` into `t + U` is `a k` with `k ∈ stab U`. -/
theorem fiber_mem_stab {U : Submodule K (Fin D → K)} (hU : A.Invariant U) {a h : G}
    {t : Fin D → K} (ha : A.act a 0 - t ∈ U) (hh : A.act h 0 - t ∈ U) : a⁻¹ * h ∈ stab hU := by
  rw [mem_stab, act_mul]
  have h1 := (act_sub_mem_iff hU a⁻¹ (A.act h 0) (A.act a 0)).2
    (by rw [show A.act h 0 - A.act a 0 = (A.act h 0 - t) - (A.act a 0 - t) by abel]
        exact U.sub_mem hh ha)
  rwa [act_inv_act, sub_zero] at h1

end AffAct

end GroupIso.MTC.Alg
