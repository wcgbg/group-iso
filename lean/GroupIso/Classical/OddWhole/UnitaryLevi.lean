import GroupIso.Classical.OddWhole.UnitaryLeviAux

/-!
# `family:odd-whole-hom`, special unitary factors: the Levi

`unitary_levi_h1` (`family:odd-whole-hom`): the Levi `{ℓ(A) = diag(A, I, (Aᴴ)⁻¹) : det A ∈ K₀}` of the
parabolic of `UnitaryStd.lean` has no first cohomology on the modules of `FactorH1`, by
`family:finite-gl` (i) (`FiniteGLH1`), since it contains `SL_m(K)` and every block of the modules
is a tensor product of at most two twisted natural or dual modules of `GL_m(K)`, or trivial.
Namespace `GroupIso.Classical.P6Unit`.
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Step of `family:odd-whole-hom`: Levi normalization for unitary factors** (`family:odd-whole-hom`, "Both Levi groups contain `SL_m(K)`, so Lemmas family:finite-gl and
family:parabolic-hom apply. ... Normalize a cocycle on the Levi"; for unitary factors `family:odd-whole-hom`). The Levi `{ℓ(A) : det A ∈ K₀}` of `SU(σ, stdJ HZ)` (`m ≥ 8`) has no first cohomology
on `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}` and on `V^{[r]}_d`: restricted to it, `V = E ⊕ Z ⊕ E^∨` with
`E` natural, `Z` trivial and `E^∨ ≅ (E^{[f]})^*` (`σ = Frob^f`), so every block of the module is a
sum of copies of tensor products of at most two twisted natural or dual modules of
`SL_m(K) ≤ {A : det A ∈ K₀} ≤ GL_m(K)`, which `family:finite-gl` (i) (`hgl`) covers.

Proved from `family:finite-gl` (i) (`hgl`): `exists_frob_eq` (`σ = Frob^f`), the block form
`tdI p r d ℓ(A) = diag(V^{[r]}_d(A), I, V^{[r+f]}_{¬d}(A))`, and the splitting lemmas of
`UnitaryLeviAux.lean`. -/
theorem unitary_levi_h1 {m k : ℕ} (hm : 8 ≤ m) (σ : K ≃+* K) (hgl : FiniteGLH1 p K) :
    AllH1 p (leviSub m k σ) := by
  obtain ⟨f, hf⟩ := exists_frob_eq (p := p) σ
  have hfr : ∀ (r : ℕ) (z : K), iterateFrobenius K p r (σ z) = iterateFrobenius K p (r + f) z := by
    intro r z
    rw [hf, iterateFrobenius_def, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm]
  set G := detK0 m σ with hGdef
  have hG : slG K m ≤ G := fun A hA => by
    have h1 : (A : Matrix (Fin m) (Fin m) K).det = 1 := by
      have := congrArg Units.val (MonoidHom.mem_ker.1 hA)
      simpa using this
    show σ (A : Matrix (Fin m) (Fin m) K).det = (A : Matrix (Fin m) (Fin m) K).det
    rw [h1, map_one]
  have hinj : Function.Injective (leviHom (m := m) (k := k) σ) := by
    intro A B hAB
    ext i j
    have := congrArg (fun g : GL (Idx m k) K =>
      (g : Matrix (Idx m k) (Idx m k) K) (.inl (.inl i)) (.inl (.inl j))) hAB
    simpa [leviMat] using this
  let φ : leviSub m k σ ≃* G := (G.equivMapOfInjective (leviHom σ) hinj).symm
  have hφ : ∀ g : leviSub m k σ, (g : GL (Idx m k) K) = leviHom σ ((φ g : G) : GL (Fin m) K) := by
    intro g
    have := (G.equivMapOfInjective (leviHom σ) hinj).apply_symm_apply g
    conv_lhs => rw [← this]
    rfl
  let P : ℕ → Bool → (G →* GL (Fin m) K) := fun r d => (twistDualHom p m r d).comp G.subtype
  let Q : ℕ → Bool → (G →* GL (Fin m) K) := fun r d =>
    (twistDualHom p m (r + f) (!d)).comp G.subtype
  let T : ℕ → Bool → (G →* GL (Idx m k) K) := fun r d =>
    blkDiagHom (blkDiagHom (P r d) (1 : G →* GL (Fin k) K)) (Q r d)
  have hdual : ∀ (r : ℕ) (B : GL (Fin m) K),
      ((twistDualHom p m r true B : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        (((B⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r))ᵀ := by
    intro r B
    show (((twistHom p m r B)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ = _
    rw [← map_inv]
    rfl
  have hnat : ∀ (r : ℕ) (B : GL (Fin m) K),
      ((twistDualHom p m r false B : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        (B : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r) := fun _ _ => rfl
  have hT : ∀ (r : ℕ) (d : Bool) (A : G),
      ((tdI p r d (leviHom σ (A : GL (Fin m) K)) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) =
        ((T r d A : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) := by
    intro r d A
    have hinv : ((leviHom (k := k) σ (A : GL (Fin m) K))⁻¹ : GL (Idx m k) K) =
        leviHom σ ((A : GL (Fin m) K)⁻¹) := (map_inv _ _).symm
    have hTA : ((T r d A : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) =
        blk3 ((P r d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) 0 0 0 1 0 0 0
          ((Q r d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
      ext x y
      rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl
    rw [hTA]
    cases d
    · rw [tdI_false_val, leviHom_val, leviMat]
      ext x y
      rcases x with (x | x) | x <;> rcases y with (y | y) | y
      · rfl
      · simp
      · simp
      · simp
      · simp [Matrix.one_apply, apply_ite]
      · simp
      · simp
      · simp
      · show iterateFrobenius K p r (σ _) = _
        rw [hfr]
        show _ = ((((Q r false A : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)) x y
        simp only [Q, MonoidHom.comp_apply, Subgroup.coe_subtype, Bool.not_false, hdual]
        rfl
    · rw [tdI_true_val, hinv, leviHom_val, leviMat]
      ext x y
      rcases x with (x | x) | x <;> rcases y with (y | y) | y
      · simp only [P, MonoidHom.comp_apply, Subgroup.coe_subtype, hdual]
        rfl
      · simp
      · simp
      · simp
      · simp [Matrix.one_apply, apply_ite, eq_comm]
      · simp
      · simp
      · simp
      · show iterateFrobenius K p r (σ _) = _
        rw [hfr]
        show _ = ((((Q r true A : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)) x y
        simp only [Q, MonoidHom.comp_apply, Subgroup.coe_subtype, Bool.not_true, hnat, inv_inv]
        rfl
  -- the leaves
  have hpair : ∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool),
      H1Zero (tsRep ((twistDualHom p m r₁ d₁).comp G.subtype)
        ((twistDualHom p m r₂ d₂).comp G.subtype)) :=
    h1Zero_gl_pair hm hgl G hG
  have hvec : ∀ (r : ℕ) (d : Bool), H1Zero (vRep ((twistDualHom p m r d).comp G.subtype)) :=
    h1Zero_gl_vec hm hgl G hG
  have htriv : ∀ {α : Type} [Fintype α] [DecidableEq α], H1Zero (vRep (1 : G →* GL α K)) :=
    fun {_} _ _ => h1Zero_vRep_one (h1Zero_gl_triv hm hgl G hG)
  have hcols : ∀ {α : Type} [Fintype α] [DecidableEq α] (X : G →* GL α K) (r₂ : ℕ) (d₂ : Bool),
      H1Zero (tsRep X (P r₂ d₂)) → H1Zero (tsRep X (1 : G →* GL (Fin k) K)) →
        H1Zero (tsRep X (Q r₂ d₂)) → H1Zero (tsRep X (T r₂ d₂)) :=
    fun X _ _ h₁ h₂ h₃ => h1Zero_tsRep_cols _ _ _ (h1Zero_tsRep_cols _ _ _ h₁ h₂) h₃
  have hrow : ∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool), H1Zero (tsRep (T r₁ d₁) (T r₂ d₂)) := by
    intro r₁ d₁ r₂ d₂
    refine h1Zero_tsRep_rows _ _ _ (h1Zero_tsRep_rows _ _ _ ?_ ?_) ?_
    · exact hcols _ r₂ d₂ (hpair _ _ _ _) (h1Zero_tsRep_one_right _ (hvec _ _)) (hpair _ _ _ _)
    · exact hcols _ r₂ d₂ (h1Zero_tsRep_one_left _ (hvec _ _))
        (h1Zero_tsRep_one_right _ htriv) (h1Zero_tsRep_one_left _ (hvec _ _))
    · exact hcols _ r₂ d₂ (hpair _ _ _ _) (h1Zero_tsRep_one_right _ (hvec _ _)) (hpair _ _ _ _)
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => ?_⟩
  · refine h1Zero_of_equiv _ (tsRep (T r₁ d₁) (T r₂ d₂)) φ (AddEquiv.refl _) (fun g Y => ?_)
      (hrow r₁ d₁ r₂ d₂)
    show ((tdI p r₁ d₁ (g : GL (Idx m k) K) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) * Y *
        ((tdI p r₂ d₂ (g : GL (Idx m k) K) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ =
      ((T r₁ d₁ (φ g) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) * Y *
        ((T r₂ d₂ (φ g) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ
    rw [hφ g, hT, hT]
  · refine h1Zero_of_equiv _ (vRep (T r d)) φ (AddEquiv.refl _) (fun g v => ?_)
      (h1Zero_vec_split _ _ (h1Zero_vec_split _ _ (hvec _ _) htriv) (hvec _ _))
    show ((tdI p r d (g : GL (Idx m k) K) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ v =
      ((T r d (φ g) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ v
    rw [hφ g, hT]

end GroupIso.Classical.P6Unit
