import GroupIso.Classical.OddWhole.Basic

/-!
# Orthogonal factors of `family:odd-whole-hom`: cocycle glue, duals and change of basis

Helpers for `GroupIso.Classical.odd_whole_hom_orthogonal` (`family:odd-whole-hom`).

* `cocycle_glue`: the order of normalizations in the proof of `family:odd-whole-hom`. A cocycle that
  is a coboundary on a subgroup `L` (the Levi), normalized also at an involution `w` normalizing
  `L` (the isometry interchanging `E` and `E^∨`), and a coboundary of an `⟨L, w⟩`-fixed vector on a
  set `U` (the radical) vanishes, after subtraction, on `L`, `w`, `U` and `w U w⁻¹` (the opposite
  radical, `family:odd-whole-hom`: "The isometry interchanging those summands handles the opposite
  radical"); if these generate the group, it is a coboundary. Proved.
* `orth_dual_reduce`: duals follow by the form identification (`family:odd-whole-hom`: "Duals follow by
  the form identifications"): for `g ∈ O(Q)`, `g^{-t} = B g B⁻¹` with `B` the polar Gram matrix, so
  a dual factor is conjugate to the factor itself. Proved.
* `orth_basis_change`: the statement is invariant under a change of basis `Q ↦ Q ∘ g₀`. Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

/-! ## Transport of `H¹ = 0` -/

/-- Transport of `H^1 = 0` along a group isomorphism and an equivariant additive isomorphism. -/
theorem h1Zero_of_mulEquiv {k k' G G' W W' : Type*} [CommRing k] [CommRing k'] [Group G]
    [Group G'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k' W']
    (ρ : Representation k G W) (ρ' : Representation k' G' W') (φ : G ≃* G') (e : W ≃+ W')
    (he : ∀ g x, e (ρ g x) = ρ' (φ g) (e x)) (h : H1Zero ρ') : H1Zero ρ := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  obtain ⟨b, hb⟩ := h (fun g' => e (c (φ.symm g'))) fun g' h' => by
    show e (c (φ.symm (g' * h'))) = e (c (φ.symm g')) + ρ' g' (e (c (φ.symm h')))
    rw [map_mul, hc, map_add, he, MulEquiv.apply_symm_apply]
  refine ⟨e.symm b, fun g => e.injective ?_⟩
  have := hb (φ g)
  simp only [MulEquiv.symm_apply_apply] at this
  rw [this, map_sub, he, e.apply_symm_apply]

/-! ## The order of normalizations -/

section Glue

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

/-- A cocycle vanishes at `1`. -/
theorem cocycle_one {ρ : Representation k G W} {c : G → W} (hc : AffCocycle ρ c) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, map_one] at h
  change c 1 = c 1 + c 1 at h
  have : c 1 + c 1 = c 1 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

/-- The elements at which a cocycle vanishes form a subgroup. -/
def zeroSub (ρ : Representation k G W) (c : G → W) (hc : AffCocycle ρ c) : Subgroup G where
  carrier := {g | c g = 0}
  one_mem' := cocycle_one hc
  mul_mem' {g h} hg hh := by
    change c (g * h) = 0
    change c g = 0 at hg
    change c h = 0 at hh
    rw [hc, hg, hh, map_zero, add_zero]
  inv_mem' {g} hg := by
    change c g⁻¹ = 0
    change c g = 0 at hg
    have h1 := hc g⁻¹ g
    have h0 : c 1 = 0 := cocycle_one hc
    rw [inv_mul_cancel, h0, hg, map_zero, add_zero] at h1
    exact h1.symm

/-- Coboundaries are cocycles, and cocycles form an additive group. -/
theorem affCocycle_sub_coboundary {ρ : Representation k G W} {c : G → W} (hc : AffCocycle ρ c)
    (b : W) : AffCocycle ρ fun g => c g - (ρ g b - b) := by
  intro g h
  show c (g * h) - (ρ (g * h) b - b) = c g - (ρ g b - b) + ρ g (c h - (ρ h b - b))
  rw [hc, map_mul]
  change c g + ρ g (c h) - (ρ g (ρ h b) - b) = _
  rw [map_sub, map_sub]
  abel

/-- **The order of normalizations** of `family:odd-whole-hom`. Let `L ≤ G`, let `w ∈ G` normalize `L`
with `w² ∈ L`, and let `U ⊆ G` be such that `L`, `U` and `w U w⁻¹` generate `G`.
Assume that every cocycle is a coboundary on `L`, and that every cocycle vanishing on `L` and at
`w` is, on `U`, the coboundary of a vector fixed by `L` and `w`. Then `H^1(G, W) = 0` (in
characteristic not two). -/
theorem cocycle_glue (h2 : (2 : k) ≠ 0) (ρ : Representation k G W) (L : Subgroup G) (w : G)
    (hw : w * w ∈ L) (hwL : ∀ l ∈ L, w * l * w⁻¹ ∈ L) (U : Set G)
    (hgen : ∀ g : G, g ∈ Subgroup.closure ((L : Set G) ∪ U ∪ (fun u => w * u * w⁻¹) '' U))
    (hL : ∀ c, AffCocycle ρ c → ∃ b, ∀ l ∈ L, c l = ρ l b - b)
    (hU : ∀ c, AffCocycle ρ c → (∀ l ∈ L, c l = 0) → c w = 0 →
      ∃ D, (∀ l ∈ L, ρ l D = D) ∧ ρ w D = D ∧ ∀ u ∈ U, c u = ρ u D - D) :
    H1Zero ρ := by
  have hwL' : ∀ l ∈ L, w⁻¹ * l * w ∈ L := fun l hl => by
    have h := L.mul_mem (L.mul_mem (L.inv_mem hw) (hwL l hl)) hw
    simpa [mul_assoc] using h
  rw [h1Zero_iff]
  intro c hc
  obtain ⟨b, hb⟩ := hL c hc
  set c₁ : G → W := fun g => c g - (ρ g b - b) with hc₁def
  have hc₁ : AffCocycle ρ c₁ := affCocycle_sub_coboundary hc b
  have hc₁L : ∀ l ∈ L, c₁ l = 0 := fun l hl => by simp [hc₁def, hb l hl]
  set η := c₁ w with hηdef
  have hηL : ∀ l ∈ L, ρ l η = η := by
    intro l hl
    have hl₀ : w⁻¹ * l * w ∈ L := hwL' l hl
    have hcomm : l * w = w * (w⁻¹ * l * w) := by group
    have e1 := hc₁ l w
    have e2 := hc₁ w (w⁻¹ * l * w)
    rw [← hcomm, e1, hc₁L l hl, zero_add, hc₁L _ hl₀, map_zero, add_zero] at e2
    exact e2
  have hηw : ρ w η = -η := by
    have e := hc₁ w w
    rw [hc₁L _ hw] at e
    exact (neg_eq_of_add_eq_zero_right e.symm).symm
  set b' : W := -((2 : k)⁻¹ • η) with hb'def
  set c₂ : G → W := fun g => c₁ g - (ρ g b' - b') with hc₂def
  have hc₂ : AffCocycle ρ c₂ := affCocycle_sub_coboundary hc₁ b'
  have hc₂L : ∀ l ∈ L, c₂ l = 0 := fun l hl => by
    simp [hc₂def, hc₁L l hl, hb'def, map_neg, map_smul, hηL l hl]
  have hc₂w : c₂ w = 0 := by
    simp only [hc₂def, hb'def, map_neg, map_smul, hηw, ← hηdef]
    have : (2 : k)⁻¹ • η + (2 : k)⁻¹ • η = η := by
      rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
    rw [smul_neg]
    calc η - (-(-((2 : k)⁻¹ • η)) - -((2 : k)⁻¹ • η)) = η - ((2 : k)⁻¹ • η + (2 : k)⁻¹ • η) := by
          abel
      _ = 0 := by rw [this, sub_self]
  obtain ⟨D, hDL, hDw, hDU⟩ := hU c₂ hc₂ hc₂L hc₂w
  set c₃ : G → W := fun g => c₂ g - (ρ g D - D) with hc₃def
  have hc₃ : AffCocycle ρ c₃ := affCocycle_sub_coboundary hc₂ D
  have hc₃L : ∀ l ∈ L, c₃ l = 0 := fun l hl => by simp [hc₃def, hc₂L l hl, hDL l hl]
  have hc₃w : c₃ w = 0 := by simp [hc₃def, hc₂w, hDw]
  have hc₃U : ∀ u ∈ U, c₃ u = 0 := fun u hu => by simp [hc₃def, hDU u hu]
  have hall : ∀ g, c₃ g = 0 := by
    intro g
    have hle : Subgroup.closure ((L : Set G) ∪ U ∪ (fun u => w * u * w⁻¹) '' U) ≤
        zeroSub ρ c₃ hc₃ := by
      rw [Subgroup.closure_le]
      rintro x ((hx | hx) | ⟨u, hu, rfl⟩)
      · exact hc₃L x hx
      · exact hc₃U x hx
      · change c₃ (w * u * w⁻¹) = 0
        have hinv : c₃ w⁻¹ = 0 := (zeroSub ρ c₃ hc₃).inv_mem hc₃w
        rw [hc₃, hc₃, hc₃w, hc₃U u hu, hinv]
        simp
    exact hle (hgen g)
  refine ⟨b + b' + D, fun g => ?_⟩
  have := hall g
  simp only [hc₃def, hc₂def, hc₁def] at this
  rw [map_add, map_add]
  rw [← sub_eq_zero, ← this]
  abel

end Glue

/-! ## Conjugate factors -/

section Conj

variable {K : Type} [Field K] {G : Type*} [Group G] {n : ℕ}

/-- Two-sided modules with conjugate factors have the same first cohomology. -/
theorem h1Zero_matPairRep_conj (A₁ A₂ a₁ a₂ : G →* GL (Fin n) K) (C₁ C₂ : GL (Fin n) K)
    (h₁ : ∀ g, (A₁ g : Matrix (Fin n) (Fin n) K) =
      (C₁ : Matrix (Fin n) (Fin n) K) * (a₁ g : Matrix (Fin n) (Fin n) K) *
        ((C₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (h₂ : ∀ g, (A₂ g : Matrix (Fin n) (Fin n) K) =
      (C₂ : Matrix (Fin n) (Fin n) K) * (a₂ g : Matrix (Fin n) (Fin n) K) *
        ((C₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (h : H1Zero (Cited.matPairRep a₁ a₂)) : H1Zero (Cited.matPairRep A₁ A₂) := by
  set c₁ : Matrix (Fin n) (Fin n) K := ((C₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set c₂ : Matrix (Fin n) (Fin n) K := ((C₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have i₁ : c₁ * (C₁ : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have i₁' : (C₁ : Matrix (Fin n) (Fin n) K) * c₁ = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have i₂ : c₂ * (C₂ : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have i₂' : (C₂ : Matrix (Fin n) (Fin n) K) * c₂ = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let e : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => c₁ * X * c₂ᵀ
      invFun := fun Y => (C₁ : Matrix (Fin n) (Fin n) K) * Y * (C₂ : Matrix (Fin n) (Fin n) K)ᵀ
      left_inv := fun X => by
        change (C₁ : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) * (C₂ : Matrix (Fin n) (Fin n) K)ᵀ = X
        rw [show (C₁ : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
            (C₂ : Matrix (Fin n) (Fin n) K)ᵀ = ((C₁ : Matrix (Fin n) (Fin n) K) * c₁) * X *
              ((C₂ : Matrix (Fin n) (Fin n) K) * c₂)ᵀ by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc],
          i₁', i₂', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y => by
        change c₁ * ((C₁ : Matrix (Fin n) (Fin n) K) * Y * (C₂ : Matrix (Fin n) (Fin n) K)ᵀ) * c₂ᵀ = Y
        rw [show c₁ * ((C₁ : Matrix (Fin n) (Fin n) K) * Y * (C₂ : Matrix (Fin n) (Fin n) K)ᵀ) *
            c₂ᵀ = (c₁ * (C₁ : Matrix (Fin n) (Fin n) K)) * Y *
              (c₂ * (C₂ : Matrix (Fin n) (Fin n) K))ᵀ by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc],
          i₁, i₂, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine h1Zero_of_addEquiv _ _ e (fun g X => ?_) h
  change c₁ * ((A₁ g : Matrix (Fin n) (Fin n) K) * X * (A₂ g : Matrix (Fin n) (Fin n) K)ᵀ) * c₂ᵀ =
    (a₁ g : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) * (a₂ g : Matrix (Fin n) (Fin n) K)ᵀ
  rw [h₁, h₂]
  rw [show c₁ * ((C₁ : Matrix (Fin n) (Fin n) K) * (a₁ g : Matrix (Fin n) (Fin n) K) * c₁ * X *
      ((C₂ : Matrix (Fin n) (Fin n) K) * (a₂ g : Matrix (Fin n) (Fin n) K) * c₂)ᵀ) * c₂ᵀ =
      (c₁ * (C₁ : Matrix (Fin n) (Fin n) K)) * (a₁ g : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
        (a₂ g : Matrix (Fin n) (Fin n) K)ᵀ * (c₂ * (C₂ : Matrix (Fin n) (Fin n) K))ᵀ by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc],
    i₁, i₂, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Natural modules with conjugate actions have the same first cohomology. -/
theorem h1Zero_matRep_conj (A a : G →* GL (Fin n) K) (C : GL (Fin n) K)
    (hA : ∀ g, (A g : Matrix (Fin n) (Fin n) K) =
      (C : Matrix (Fin n) (Fin n) K) * (a g : Matrix (Fin n) (Fin n) K) *
        ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (h : H1Zero (matRep a)) : H1Zero (matRep A) := by
  set c : Matrix (Fin n) (Fin n) K := ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have i₁ : c * (C : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have i₁' : (C : Matrix (Fin n) (Fin n) K) * c = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let e : (Fin n → K) ≃+ (Fin n → K) :=
    { toFun := fun v => c *ᵥ v
      invFun := fun v => (C : Matrix (Fin n) (Fin n) K) *ᵥ v
      left_inv := fun v => by
        change (C : Matrix (Fin n) (Fin n) K) *ᵥ (c *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, i₁', Matrix.one_mulVec]
      right_inv := fun v => by
        change c *ᵥ ((C : Matrix (Fin n) (Fin n) K) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, i₁, Matrix.one_mulVec]
      map_add' := fun v w => Matrix.mulVec_add _ _ _ }
  refine h1Zero_of_addEquiv _ _ e (fun g v => ?_) h
  change c *ᵥ ((A g : Matrix (Fin n) (Fin n) K) *ᵥ v) = (a g : Matrix (Fin n) (Fin n) K) *ᵥ (c *ᵥ v)
  rw [hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i₁,
    Matrix.one_mul]

end Conj

/-! ## Duals -/

section Dual

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

/-- The polar Gram matrix of a nondegenerate quadratic form, as an invertible matrix. -/
noncomputable def polarGL (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid) :
    GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (polarMat Q) (isUnit_polarMat_det Q hV)

@[simp] theorem polarGL_coe (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid) :
    (polarGL Q hV : Matrix (Fin n) (Fin n) K) = polarMat Q := rfl

/-- For `g ∈ O(Q)`, the twisted contragredient is conjugate to the twist by the twisted polar Gram
matrix: `(g^{[r]})^{-t} = B^{[r]} g^{[r]} (B^{[r]})⁻¹`. -/
theorem twistDual_eq_conj (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (r : ℕ) (g : GL (Fin n) K) (hg : g ∈ oG Q) :
    ((twistDualHom p n r true g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((twistHom p n r (polarGL Q hV) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((twistDualHom p n r false g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (((twistHom p n r (polarGL Q hV))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  set t := twistHom p n r g
  set C := twistHom p n r (polarGL Q hV)
  -- `tᵀ C t = C`
  have hiso : ((t : Matrix (Fin n) (Fin n) K))ᵀ * (C : Matrix (Fin n) (Fin n) K) *
      (t : Matrix (Fin n) (Fin n) K) = C := by
    have h := polarMat_isometry Q g hg
    have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) K => M.map (iterateFrobenius K p r)) h
    simp only [Matrix.map_mul, Matrix.transpose_map] at hmap
    simpa [t, C, twistHom] using hmap
  have hdual : ((twistDualHom p n r true g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (((t⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)ᵀ := by
    simp [twistDualHom, dualHom, t]
  have hnd : ((twistDualHom p n r false g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (t : Matrix (Fin n) (Fin n) K) := by simp [twistDualHom, t]
  rw [hdual, hnd]
  -- `t^{-t} = C t C⁻¹` from `tᵀ C t = C`
  have e1 : (((t⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)ᵀ *
      (t : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have e2 : (C : Matrix (Fin n) (Fin n) K) * ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc (((t⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)ᵀ
      = (((t⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)ᵀ * ((C : Matrix (Fin n) (Fin n) K) *
          ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by rw [e2, Matrix.mul_one]
    _ = (((t⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)ᵀ *
          ((t : Matrix (Fin n) (Fin n) K)ᵀ * (C : Matrix (Fin n) (Fin n) K) *
            (t : Matrix (Fin n) (Fin n) K)) *
          ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
        rw [hiso, Matrix.mul_assoc]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [e1, Matrix.one_mul]

/-- **Duals follow by the form identification** (`family:odd-whole-hom`). For a nondegenerate quadratic form,
`H^1` of every two-sided module and every basic module of `Ω(Q)` vanishes once it vanishes for the
modules without duals. -/
theorem orth_dual_reduce (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hpair : ∀ r₁ r₂, H1Zero (Cited.clPairRep p (ClForm.orthogonal Q) r₁ false r₂ false))
    (hnat : ∀ r, H1Zero (matRep (Cited.clBasicHom p (ClForm.orthogonal Q) r false))) :
    (∀ r₁ d₁ r₂ d₂, H1Zero (Cited.clPairRep p (ClForm.orthogonal Q) r₁ d₁ r₂ d₂)) ∧
      ∀ r d, H1Zero (matRep (Cited.clBasicHom p (ClForm.orthogonal Q) r d)) := by
  have hO : ∀ g : (ClForm.orthogonal Q).derived, (g : GL (Fin n) K) ∈ oG Q := fun g =>
    ClForm.derived_le_full _ g.2
  -- each basic module is conjugate to the one without dual
  have hconj : ∀ r d, ∃ C : GL (Fin n) K, ∀ g : (ClForm.orthogonal Q).derived,
      ((Cited.clBasicHom p (ClForm.orthogonal Q) r d g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = (C : Matrix (Fin n) (Fin n) K) *
          ((Cited.clBasicHom p (ClForm.orthogonal Q) r false g : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) * ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    intro r d
    cases d
    · exact ⟨1, fun g => by simp⟩
    · exact ⟨twistHom p n r (polarGL Q hV), fun g => twistDual_eq_conj Q hV r g (hO g)⟩
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => ?_⟩
  · obtain ⟨C₁, h₁⟩ := hconj r₁ d₁
    obtain ⟨C₂, h₂⟩ := hconj r₂ d₂
    exact h1Zero_matPairRep_conj _ _ _ _ C₁ C₂ h₁ h₂ (hpair r₁ r₂)
  · obtain ⟨C, hC⟩ := hconj r d
    exact h1Zero_matRep_conj _ _ C hC (hnat r)

end Dual

/-! ## Change of basis -/

section BasisChange

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

/-- `Q ∘ g₀`. -/
noncomputable def compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K) :
    QuadraticForm K (Fin n → K) :=
  Q.comp (Matrix.toLin' (g₀ : Matrix (Fin n) (Fin n) K))

@[simp] theorem compGL_apply (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K)
    (v : Fin n → K) : compGL Q g₀ v = Q ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v) := rfl

/-- `h ∈ O(Q ∘ g₀)` iff `g₀ h g₀⁻¹ ∈ O(Q)`. -/
theorem mem_oG_compGL_iff (Q : QuadraticForm K (Fin n → K)) (g₀ h : GL (Fin n) K) :
    h ∈ oG (compGL Q g₀) ↔ g₀ * h * g₀⁻¹ ∈ oG Q := by
  have e1 : ∀ v, (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ
      ((((g₀⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have e2 : ∀ v, (((g₀⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) *ᵥ
      ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  constructor
  · intro hh v
    have := hh ((((g₀⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) *ᵥ v)
    simp only [compGL_apply] at this
    rw [e1] at this
    change Q (((g₀ * h * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) = Q v
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, this]
  · intro hh v
    have := hh ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v)
    change Q (((g₀ * h * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ _) = _ at this
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e2] at this
    exact this

/-- `O(Q) = g₀ O(Q ∘ g₀) g₀⁻¹`. -/
theorem oG_compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K) :
    (oG (compGL Q g₀)).map (MulAut.conj g₀).toMonoidHom = oG Q := by
  ext h
  constructor
  · rintro ⟨h', hh', rfl⟩
    exact (mem_oG_compGL_iff Q g₀ h').1 hh'
  · intro hh
    refine ⟨g₀⁻¹ * h * g₀, (mem_oG_compGL_iff Q g₀ _).2 ?_, ?_⟩
    · simpa [mul_assoc] using hh
    · simp [MulAut.conj_apply, mul_assoc]

/-- `Ω(Q) = g₀ Ω(Q ∘ g₀) g₀⁻¹`. -/
theorem omegaG_compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K) :
    (omegaG (compGL Q g₀)).map (MulAut.conj g₀).toMonoidHom = omegaG Q := by
  rw [omegaG, omegaG, Subgroup.map_commutator, oG_compGL]

theorem conj_mem_omegaG_compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K)
    {g : GL (Fin n) K} (hg : g ∈ omegaG Q) : g₀⁻¹ * g * g₀ ∈ omegaG (compGL Q g₀) := by
  rw [← omegaG_compGL Q g₀] at hg
  obtain ⟨h, hh, rfl⟩ := hg
  simpa [MulAut.conj_apply, mul_assoc] using hh

theorem conj_mem_omegaG_of_compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K)
    {h : GL (Fin n) K} (hh : h ∈ omegaG (compGL Q g₀)) : g₀ * h * g₀⁻¹ ∈ omegaG Q := by
  rw [← omegaG_compGL Q g₀]
  exact ⟨h, hh, by simp [MulAut.conj_apply]⟩

/-- The conjugation isomorphism `Ω(Q) ≃ Ω(Q ∘ g₀)`, `g ↦ g₀⁻¹ g g₀`. -/
noncomputable def omegaConj (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K) :
    (ClForm.orthogonal Q).derived ≃* (ClForm.orthogonal (compGL Q g₀)).derived where
  toFun g := ⟨g₀⁻¹ * g * g₀, conj_mem_omegaG_compGL Q g₀ g.2⟩
  invFun h := ⟨g₀ * h * g₀⁻¹, conj_mem_omegaG_of_compGL Q g₀ h.2⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv h := Subtype.ext (by simp [mul_assoc])
  map_mul' g h := Subtype.ext (by simp [mul_assoc])

theorem omegaConj_coe (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K)
    (g : (ClForm.orthogonal Q).derived) :
    ((omegaConj Q g₀ g : (ClForm.orthogonal (compGL Q g₀)).derived) : GL (Fin n) K) =
      g₀⁻¹ * g * g₀ := rfl

/-- `c (A X Bᵀ) c'ᵀ = (c A T) (c X c'ᵀ) (c' B T')ᵀ` when `T c = 1` and `T' c' = 1`. -/
theorem conj_sandwich {c c' T T' A B X : Matrix (Fin n) (Fin n) K} (h : T * c = 1)
    (h' : T' * c' = 1) :
    c * (A * X * Bᵀ) * c'ᵀ = c * A * T * (c * X * c'ᵀ) * (c' * B * T')ᵀ := by
  rw [show c * A * T * (c * X * c'ᵀ) * (c' * B * T')ᵀ =
      c * A * (T * c) * X * (T' * c')ᵀ * Bᵀ * c'ᵀ by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc], h, h', Matrix.transpose_one,
    Matrix.mul_one, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- **Change of basis.** `H^1` of the two-sided and basic modules (without duals) of `Ω(Q)` vanishes
when it vanishes for `Ω(Q ∘ g₀)`. -/
theorem orth_basis_change (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K)
    (hpair : ∀ r₁ r₂, H1Zero (Cited.clPairRep p (ClForm.orthogonal (compGL Q g₀)) r₁ false r₂ false))
    (hnat : ∀ r, H1Zero (matRep (Cited.clBasicHom p (ClForm.orthogonal (compGL Q g₀)) r false))) :
    (∀ r₁ r₂, H1Zero (Cited.clPairRep p (ClForm.orthogonal Q) r₁ false r₂ false)) ∧
      ∀ r, H1Zero (matRep (Cited.clBasicHom p (ClForm.orthogonal Q) r false)) := by
  have htw : ∀ r (g : (ClForm.orthogonal Q).derived),
      ((twistHom p n r ((omegaConj Q g₀ g : (ClForm.orthogonal (compGL Q g₀)).derived) :
        GL (Fin n) K) :
        GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (((twistHom p n r g₀)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((twistHom p n r g₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    intro r g
    rw [omegaConj_coe, map_mul, map_mul, map_inv]
    simp
  refine ⟨fun r₁ r₂ => ?_, fun r => ?_⟩
  · set T₁ := twistHom p n r₁ g₀
    set T₂ := twistHom p n r₂ g₀
    set c₁ : Matrix (Fin n) (Fin n) K := ((T₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set c₂ : Matrix (Fin n) (Fin n) K := ((T₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have i₁ : c₁ * (T₁ : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have i₁' : (T₁ : Matrix (Fin n) (Fin n) K) * c₁ = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have i₂ : c₂ * (T₂ : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have i₂' : (T₂ : Matrix (Fin n) (Fin n) K) * c₂ = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    let e : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => c₁ * X * c₂ᵀ
        invFun := fun Y => (T₁ : Matrix (Fin n) (Fin n) K) * Y * (T₂ : Matrix (Fin n) (Fin n) K)ᵀ
        left_inv := fun X => by
          change (T₁ : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
            (T₂ : Matrix (Fin n) (Fin n) K)ᵀ = X
          rw [show (T₁ : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
              (T₂ : Matrix (Fin n) (Fin n) K)ᵀ = ((T₁ : Matrix (Fin n) (Fin n) K) * c₁) * X *
                ((T₂ : Matrix (Fin n) (Fin n) K) * c₂)ᵀ by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc],
            i₁', i₂', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        right_inv := fun Y => by
          change c₁ * ((T₁ : Matrix (Fin n) (Fin n) K) * Y * (T₂ : Matrix (Fin n) (Fin n) K)ᵀ) *
            c₂ᵀ = Y
          rw [show c₁ * ((T₁ : Matrix (Fin n) (Fin n) K) * Y * (T₂ : Matrix (Fin n) (Fin n) K)ᵀ) *
              c₂ᵀ = (c₁ * (T₁ : Matrix (Fin n) (Fin n) K)) * Y *
                (c₂ * (T₂ : Matrix (Fin n) (Fin n) K))ᵀ by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc],
            i₁, i₂, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
    refine h1Zero_of_mulEquiv _ _ (omegaConj Q g₀) e (fun g X => ?_) (hpair r₁ r₂)
    change c₁ * (((twistHom p n r₁ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((twistHom p n r₂ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) * c₂ᵀ =
      ((twistHom p n r₁ ((omegaConj Q g₀ g : (ClForm.orthogonal (compGL Q g₀)).derived) :
        GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (c₁ * X * c₂ᵀ) *
      ((twistHom p n r₂ ((omegaConj Q g₀ g : (ClForm.orthogonal (compGL Q g₀)).derived) :
        GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
    rw [htw, htw]
    exact conj_sandwich i₁' i₂'
  · set T := twistHom p n r g₀
    set c : Matrix (Fin n) (Fin n) K := ((T⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have i₁ : c * (T : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have i₁' : (T : Matrix (Fin n) (Fin n) K) * c = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    let e : (Fin n → K) ≃+ (Fin n → K) :=
      { toFun := fun v => c *ᵥ v
        invFun := fun v => (T : Matrix (Fin n) (Fin n) K) *ᵥ v
        left_inv := fun v => by
          change (T : Matrix (Fin n) (Fin n) K) *ᵥ (c *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, i₁', Matrix.one_mulVec]
        right_inv := fun v => by
          change c *ᵥ ((T : Matrix (Fin n) (Fin n) K) *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, i₁, Matrix.one_mulVec]
        map_add' := fun v w => Matrix.mulVec_add _ _ _ }
    refine h1Zero_of_mulEquiv _ _ (omegaConj Q g₀) e (fun g v => ?_) (hnat r)
    change c *ᵥ (((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      ((twistHom p n r ((omegaConj Q g₀ g : (ClForm.orthogonal (compGL Q g₀)).derived) :
        GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ (c *ᵥ v)
    rw [htw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, i₁',
      Matrix.mul_one]

end BasisChange

end GroupIso.Classical.P6Orth
