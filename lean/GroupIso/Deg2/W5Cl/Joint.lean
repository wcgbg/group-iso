import GroupIso.Deg2.W5Cl.Rhat

/-!
# The summands of the target model embed into the bilinear forms on `W⁺`

"Encode matrix tensors on the corresponding blocks of `W`" (`family:projected-equation-construction`): for every summand
`S` of the target model and every nonzero `v` in the coordinates of its first copy, there is an
additive map `Φ` from these coordinates to the matrices on `W⁺`, equivariant for `D`
(`Φ (Rhat g · u) = gamM g · Φ u · (gamM g)ᵀ`), with `Φ v ≠ 0` (`exists_equivariant`). Hence the
images of a point under all `D`-equivariant maps determine it (used in `W5Cl/FixedSpec.lean`).

The map is supported on the blocks of the two basic modules: on `V_{i₁} × V_{i₂}` (or duals) it is
the form `B(Coord u)` of `tau_embed` (`family:projected-equation-construction`); for a trivial basic module it reads
one row or column of `Coord u` through the inverse coordinate map, or one coordinate of one entry.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical

noncomputable section

variable {R : ReprRedInst}

theorem natGL_of_lt {i : ℕ} (h : i < R.t) (g : R.grp) :
    R.natGL i g = (g : R.Amb) ⟨i, h⟩ := by
  simp [ReprRedInst.natGL, h]

theorem blkL_some {i : ℕ} (h : i < R.t) (δ : Bool) (g : R.grp) :
    blkL R (g : R.Amb) (some (⟨i, h⟩, δ)) =
      (((if δ then dualHomR (R.d i) (R.natGL i g) else R.natGL i g :
        GL (Fin (R.d i)) (ZMod R.p))) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) := by
  rcases δ with _ | _ <;> simp [blkL, natGL_of_lt h]

theorem single_add (s₁ s₂ : Option (Fin R.t × Bool))
    (M N : Matrix (Fin (dimL R s₁)) (Fin (dimL R s₂)) (ZMod R.p)) :
    single R s₁ s₂ (M + N) = single R s₁ s₂ M + single R s₁ s₂ N := by
  simp [single, Matrix.mul_add, Matrix.add_mul]

theorem row_mul_transpose {m n : Type*} [Fintype n] {K : Type*} [CommRing K] (M : Matrix m n K)
    (A : Matrix n n K) (x : m) : (fun y => (M * Aᵀ) x y) = A *ᵥ fun y => M x y := by
  funext y
  simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem col_mul {m n : Type*} [Fintype m] {K : Type*} [CommRing K] (A : Matrix m m K)
    (M : Matrix m n K) (y : n) : (fun x => (A * M) x y) = A *ᵥ fun x => M x y := by
  funext x
  simp only [Matrix.mul_apply, mulVec, dotProduct]

/-- `presCoord` over a field presented with characteristic `P`, as a linear map. -/
def presLin (P : ℕ) [Fact P.Prime] (poly : List ℕ) (n d : ℕ) (E : FMat) :
    (Fin d → ZMod P) →ₗ[ZMod P] (Fin n → (FieldPres.mk P poly).K) where
  toFun := presCoord ⟨P, poly⟩ n E
  map_add' v w := by
    funext x
    simp [presCoord, mulVec_add, Finset.sum_add_distrib, add_mul]
  map_smul' c v := by
    funext x
    show presCoord _ n E (c • v) x = (c • presCoord _ n E v) x
    simp only [presCoord, mulVec_smul, Pi.smul_apply, smul_eq_mul, ZMod.natCast_zmod_val,
      map_mul, Finset.smul_sum]
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_assoc]

theorem Coord_add {P : ℕ} [NeZero P] {S : SumPres} (hp : S.field.p = P)
    (u u' : Fin (S.a * S.b * S.field.deg) → ZMod P) :
    Coord P S (u + u') = Coord P S u + Coord P S u' := by
  ext x y
  simp only [Coord, of_apply, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cast_val_add hp, map_add, add_mul]

theorem Coord_zero {P : ℕ} [NeZero P] {S : SumPres} (hp : S.field.p = P) :
    Coord P S 0 = 0 := by
  have := Coord_add hp (0 : Fin (S.a * S.b * S.field.deg) → ZMod P) 0
  rw [add_zero] at this
  exact left_eq_add.mp this

/-- **Equivariant maps separate the points of a summand** (`family:projected-equation-construction`). -/
theorem exists_equivariant [hR : Fact R.p.Prime] {S : SumPres} (hV : S.field.Valid)
    (hp : S.field.p = R.p) {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    {v : Fin (S.a * S.b * S.field.deg) → ZMod R.p} (hv : v ≠ 0) :
    ∃ Φ : (Fin (S.a * S.b * S.field.deg) → ZMod R.p) →+ Matrix (WIdx R) (WIdx R) (ZMod R.p),
      (∀ (g : R.grp) (u), Φ (Rhat R S g *ᵥ u) = gamM R g * Φ u * (gamM R g)ᵀ) ∧ Φ v ≠ 0 := by
  have hC := fun g u => Coord_Rhat hV hp h₁ h₂ g u
  have hCv : Coord R.p S v ≠ 0 := fun h => hv (Coord_injective hV hp (h.trans (Coord_zero hp).symm))
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x₀ y₀, Coord R.p S v x₀ y₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hCv (Matrix.ext h)
  have hCadd : ∀ u u', Coord R.p S (u + u') = Coord R.p S u + Coord R.p S u' := Coord_add hp
  -- make the characteristic of the summand field literally `R.p`
  rcases S with ⟨⟨q, poly⟩, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hp
  subst hp
  have : Fact (Irreducible (FieldPres.toPoly ⟨R.p, poly⟩)) := ⟨hV.irreducible⟩
  have : Module.Finite (ZMod R.p) (AdjoinRoot (FieldPres.toPoly ⟨R.p, poly⟩)) :=
    Module.Finite.of_basis (FqLA.powBasis hV)
  rcases src₁ with _ | ⟨i, δ₁⟩ <;> rcases src₂ with _ | ⟨k, δ₂⟩
  · -- both basic modules trivial: one coordinate of one entry
    obtain ⟨τ, hτ⟩ : ∃ τ : Module.Dual (ZMod R.p) (AdjoinRoot (FieldPres.toPoly ⟨R.p, poly⟩)),
        τ (Coord R.p _ v x₀ y₀) ≠ 0 := by
      by_contra h
      push Not at h
      exact hxy ((Module.forall_dual_apply_eq_zero_iff _ _).1 h)
    refine ⟨AddMonoidHom.mk' (fun u => single R none none (Matrix.of fun _ _ =>
      τ (Coord R.p _ u x₀ y₀))) fun u u' => ?_, fun g u => ?_, ?_⟩
    · rw [← single_add]
      congr 1
      ext
      simp [hCadd]
    · simp only [AddMonoidHom.mk'_apply, gamM_single, blkL, Matrix.one_mul, transpose_one,
        Matrix.mul_one, hC, h₁ g, h₂ g, Units.val_one]
    · simp only [AddMonoidHom.mk'_apply]
      refine single_ne_zero R fun h => hτ ?_
      have := congrFun (congrFun h 0) 0
      simpa using this
  · -- trivial left module: one row
    obtain ⟨hk, hbij₂, hint₂⟩ := h₂
    set P₂ := LinearEquiv.ofBijective (presLin R.p poly b (R.d k) coord₂) hbij₂
    have hP : ∀ (g : R.grp) r, P₂.symm (((ρ₂ g : GL _ _) : Matrix _ _ _) *ᵥ r) =
        blkL R (g : R.Amb) (some (⟨k, hk⟩, δ₂)) *ᵥ P₂.symm r := by
      intro g r
      rw [blkL_some]
      apply P₂.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (congrArg _ (P₂.apply_symm_apply r)).symm.trans (hint₂ g (P₂.symm r)).symm
    refine ⟨AddMonoidHom.mk' (fun u => single R none (some (⟨k, hk⟩, δ₂))
      (Matrix.of fun _ c => P₂.symm (fun y => Coord R.p _ u x₀ y) c)) fun u u' => ?_,
      fun g u => ?_, ?_⟩
    · rw [← single_add]
      congr 1
      ext r c
      simp only [hCadd, of_apply, Matrix.add_apply]
      rw [show (fun y => Coord R.p _ u x₀ y + Coord R.p _ u' x₀ y) =
        (fun y => Coord R.p _ u x₀ y) + (fun y => Coord R.p _ u' x₀ y) from rfl, map_add]
      rfl
    · simp only [AddMonoidHom.mk'_apply, gamM_single]
      congr 1
      ext r c
      simp only [of_apply]
      rw [hC, h₁ g, Units.val_one, Matrix.one_mul, row_mul_transpose, hP]
      simp only [blkL, Matrix.one_mul, Matrix.mul_apply, transpose_apply, mulVec, dotProduct,
        of_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [AddMonoidHom.mk'_apply]
      refine single_ne_zero R fun h => hxy ?_
      have h0 : P₂.symm (fun y => Coord R.p _ v x₀ y) = 0 := by
        funext c
        have := congrFun (congrFun h 0) c
        simpa using this
      have := congrFun ((LinearEquiv.map_eq_zero_iff P₂.symm).1 h0) y₀
      simpa using this
  · -- trivial right module: one column
    obtain ⟨hi, hbij₁, hint₁⟩ := h₁
    set P₁ := LinearEquiv.ofBijective (presLin R.p poly a (R.d i) coord₁) hbij₁
    have hP : ∀ (g : R.grp) r, P₁.symm (((ρ₁ g : GL _ _) : Matrix _ _ _) *ᵥ r) =
        blkL R (g : R.Amb) (some (⟨i, hi⟩, δ₁)) *ᵥ P₁.symm r := by
      intro g r
      rw [blkL_some]
      apply P₁.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (congrArg _ (P₁.apply_symm_apply r)).symm.trans (hint₁ g (P₁.symm r)).symm
    refine ⟨AddMonoidHom.mk' (fun u => single R (some (⟨i, hi⟩, δ₁)) none
      (Matrix.of fun r _ => P₁.symm (fun x => Coord R.p _ u x y₀) r)) fun u u' => ?_,
      fun g u => ?_, ?_⟩
    · rw [← single_add]
      congr 1
      ext r c
      simp only [hCadd, of_apply, Matrix.add_apply]
      rw [show (fun x => Coord R.p _ u x y₀ + Coord R.p _ u' x y₀) =
        (fun x => Coord R.p _ u x y₀) + (fun x => Coord R.p _ u' x y₀) from rfl, map_add]
      rfl
    · simp only [AddMonoidHom.mk'_apply, gamM_single]
      congr 1
      ext r c
      simp only [of_apply]
      rw [hC, h₂ g, Units.val_one, transpose_one, Matrix.mul_one, col_mul, hP,
        show blkL R (g : R.Amb) none = 1 from rfl, transpose_one, Matrix.mul_one]
      simp only [Matrix.mul_apply, mulVec, dotProduct, of_apply]
    · simp only [AddMonoidHom.mk'_apply]
      refine single_ne_zero R fun h => hxy ?_
      have h0 : P₁.symm (fun x => Coord R.p _ v x y₀) = 0 := by
        funext r
        have := congrFun (congrFun h r) 0
        simpa using this
      have := congrFun ((LinearEquiv.map_eq_zero_iff P₁.symm).1 h0) x₀
      simpa using this
  · -- two argument spaces: `tau_embed`
    obtain ⟨hi, hbij₁, hint₁⟩ := h₁
    obtain ⟨hk, hbij₂, hint₂⟩ := h₂
    set P₁ := LinearEquiv.ofBijective (presLin R.p poly a (R.d i) coord₁) hbij₁
    set P₂ := LinearEquiv.ofBijective (presLin R.p poly b (R.d k) coord₂) hbij₂
    obtain ⟨B, hBinj, hBeq⟩ := tau_embed P₁ P₂
    refine ⟨AddMonoidHom.mk' (fun u => single R (some (⟨i, hi⟩, δ₁)) (some (⟨k, hk⟩, δ₂))
      (B (Coord R.p _ u))) fun u u' => ?_, fun g u => ?_, ?_⟩
    · rw [hCadd, map_add, single_add]
    · simp only [AddMonoidHom.mk'_apply]
      rw [hC, hBeq _ _ _ _ (fun w => hint₁ g w) (fun w => hint₂ g w), gamM_single, blkL_some,
        blkL_some]
    · simp only [AddMonoidHom.mk'_apply]
      refine single_ne_zero R fun h => hCv ?_
      exact hBinj (h.trans (map_zero B).symm)

end

end GroupIso.W5Cl
