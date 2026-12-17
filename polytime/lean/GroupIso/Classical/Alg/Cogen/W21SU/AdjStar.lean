import GroupIso.Classical.Alg.Cogen.W21SU.TwBlock
import GroupIso.Classical.Alg.Cogen.W21SU.AdjGen
import GroupIso.Classical.P6bOddImg.Centralizer

/-!
# The adjoint slot as the conjugation module, and the Hermitian splitting

A helper for `W21CogenSU.su_std_models` (`family:binary-images`: "difference `f` gives an adjoint";
`family:adjoint-modules`, `family:binary-adjoint`: over `K₀` the adjoint module of `SU` is two copies of
the Hermitian matrices), namespace `GroupIso.W21CogenSU`.

* `ustar`: the `H`-adjoint `X* = H⁻¹ (X^σ)ᵀ H`, a `σ`-semilinear involution whose fixed points
  are the matrices `M = adjM` of `family:binary-adjoint` (`mem_adjM_iff`); every matrix is
  `A + θ B` with `A, B ∈ M` for any `θ` with `σ θ ≠ θ` (`exists_herm_split`), uniquely modulo
  scalars (`scalar_split`).
* `conjG`: the conjugation `X ↦ g X g⁻¹` of `G` through `ρ` (the adjoint
  `V ⊗ V^*` of `Cited.clPairRep`); the adjoint slot `V ⊗ V^{[f]}` of the standard model is
  conjugation after `X ↦ X H⁻¹` (`slotRep_conj`).

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K} {G : Type} [Group G]

local notation "UF" => ClForm.unitary σ H

variable (σ H) in
/-- The `H`-adjoint `X* = H⁻¹ (X^σ)ᵀ H`. -/
noncomputable def ustar (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  H⁻¹ * (X.map σ)ᵀ * H

omit [Fintype K] [CharP K 2] in
theorem mem_adjM_iff {X : Matrix (Fin n) (Fin n) K} : X ∈ adjM (UF) ↔ ustar σ H X = X := by
  unfold adjM fixedOf
  rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, sub_eq_zero]
  rfl

omit [Fintype K] [CharP K 2] in
theorem mem_scalM_iff {X : Matrix (Fin n) (Fin n) K} :
    X ∈ scalM (UF) ↔ ustar σ H X = X ∧ ∃ c : K, X = c • 1 := by
  change X ∈ adjM (UF) ⊓ _ ↔ _
  rw [AddSubgroup.mem_inf, mem_adjM_iff]
  have hsc : ∀ c : K, (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toAddMonoidHom c =
      c • 1 := fun c => by
    change Matrix.scalar (Fin n) c = c • 1
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  refine and_congr Iff.rfl ⟨fun ⟨c, hc⟩ => ⟨c, by rw [← hc, hsc]⟩,
    fun ⟨c, hc⟩ => ⟨c, by rw [hc, hsc]⟩⟩

omit [Fintype K] [CharP K 2] in
theorem ustar_spec (hHu : IsUnit H.det) (X : Matrix (Fin n) (Fin n) K) :
    H * ustar σ H X = (X.map σ)ᵀ * H := by
  rw [ustar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHu,
    Matrix.one_mul]

omit [Fintype K] [CharP K 2] in
theorem ustar_add (X Y : Matrix (Fin n) (Fin n) K) :
    ustar σ H (X + Y) = ustar σ H X + ustar σ H Y := by
  simp [ustar, Matrix.map_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

omit [Fintype K] [CharP K 2] in
theorem ustar_sub (X Y : Matrix (Fin n) (Fin n) K) :
    ustar σ H (X - Y) = ustar σ H X - ustar σ H Y := by
  simp [ustar, Matrix.map_sub, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

omit [Fintype K] [CharP K 2] in
theorem ustar_smul (c : K) (X : Matrix (Fin n) (Fin n) K) :
    ustar σ H (c • X) = σ c • ustar σ H X := by
  have : (c • X).map σ = σ c • X.map σ := by ext i j; simp
  rw [ustar, this, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← ustar]

omit [Fintype K] [CharP K 2] in
theorem ustar_one (hHu : IsUnit H.det) : ustar σ H (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [ustar, Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ hHu]

omit [Fintype K] [CharP K 2] in
theorem ustar_ustar (hV : (UF).Valid) (X : Matrix (Fin n) (Fin n) K) :
    ustar σ H (ustar σ H X) = X := by
  have hHu : IsUnit H.det := hV.2.2.2
  have hσσ : ∀ x, σ (σ x) = x := hV.2.1
  have hHh : (H.map σ)ᵀ = H := hV.2.2.1
  have hmm : ∀ A B : Matrix (Fin n) (Fin n) K, (A * B).map σ = A.map σ * B.map σ := fun A B =>
    Matrix.map_mul (f := (σ : K →+* K))
  have hmap1 : (H⁻¹.map σ)ᵀ * H = 1 := by
    calc (H⁻¹.map σ)ᵀ * H = (H⁻¹.map σ)ᵀ * (H.map σ)ᵀ := by rw [hHh]
      _ = ((H.map σ) * (H⁻¹.map σ))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by
        rw [← hmm, Matrix.mul_nonsing_inv _ hHu, Matrix.map_one _ (map_zero σ) (map_one σ),
          Matrix.transpose_one]
  have hXσσ : (X.map σ).map σ = X := by
    rw [Matrix.map_map]
    ext i j
    simp [hσσ]
  have h3 : H * ustar σ H (ustar σ H X) = H * X := by
    rw [ustar_spec (σ := σ) hHu, ustar, hmm, hmm, Matrix.transpose_mul, Matrix.transpose_mul,
      hHh, ← Matrix.transpose_map, Matrix.transpose_transpose, hXσσ, Matrix.mul_assoc,
      Matrix.mul_assoc, hmap1, Matrix.mul_one]
  have := congrArg (H⁻¹ * ·) h3
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu, Matrix.one_mul] using this

omit [Fintype K] [CharP K 2] in
/-- **The Hermitian splitting**: every matrix is `A + θ B` with `A, B ∈ M`. -/
theorem exists_herm_split (hV : (UF).Valid) {θ : K} (hθ : σ θ ≠ θ)
    (X : Matrix (Fin n) (Fin n) K) :
    ∃ A B, A ∈ adjM (UF) ∧ B ∈ adjM (UF) ∧ A + θ • B = X := by
  have hδ : θ - σ θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  have hσσ : ∀ x, σ (σ x) = x := hV.2.1
  set B := (θ - σ θ)⁻¹ • (X - ustar σ H X) with hB
  have hBB : ustar σ H B = B := by
    rw [hB, ustar_smul, ustar_sub, ustar_ustar hV, map_inv₀, map_sub, hσσ]
    rw [show σ θ - θ = -(θ - σ θ) by ring, inv_neg, neg_smul, ← smul_neg, neg_sub]
  refine ⟨X - θ • B, B, ?_, mem_adjM_iff.2 hBB, sub_add_cancel X _⟩
  rw [mem_adjM_iff, ustar_sub, ustar_smul, hBB]
  have key : (θ - σ θ) • B = X - ustar σ H X := by
    rw [hB, smul_smul, mul_inv_cancel₀ hδ, one_smul]
  have h' : θ • B - σ θ • B = X - ustar σ H X := by rw [← sub_smul]; exact key
  calc ustar σ H X - σ θ • B = ustar σ H X + (θ • B - σ θ • B) - θ • B := by abel
    _ = ustar σ H X + (X - ustar σ H X) - θ • B := by rw [h']
    _ = X - θ • B := by abel

omit [Fintype K] [CharP K 2] in
/-- **Uniqueness modulo scalars**: `A + θ B` scalar with `A, B ∈ M` forces `A, B` scalar. -/
theorem scalar_split (hV : (UF).Valid) {θ : K} (hθ : σ θ ≠ θ) {A B : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ adjM (UF)) (hB : B ∈ adjM (UF)) {c : K} (h : A + θ • B = c • 1) :
    A ∈ scalM (UF) ∧ B ∈ scalM (UF) := by
  have hHu : IsUnit H.det := hV.2.2.2
  have hδ : θ - σ θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  rw [mem_adjM_iff] at hA hB
  have h2 := congrArg (ustar σ H) h
  rw [ustar_add, ustar_smul, ustar_smul, hA, hB, ustar_one hHu] at h2
  have hBs : B = ((θ - σ θ)⁻¹ * (c - σ c)) • (1 : Matrix (Fin n) (Fin n) K) := by
    have : (θ - σ θ) • B = (c - σ c) • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [sub_smul, sub_smul, ← h, ← h2]; abel
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  refine ⟨mem_scalM_iff.2 ⟨hA, c - θ * ((θ - σ θ)⁻¹ * (c - σ c)), ?_⟩,
    mem_scalM_iff.2 ⟨hB, _, hBs⟩⟩
  rw [sub_smul, mul_smul, ← hBs, ← h]
  abel

variable (ρ : G →* GL (Fin n) K) (hρ : ∀ g, ρ g ∈ suG σ H)

/-- `ρ` into the derived group. -/
noncomputable abbrev toD : G →* (UF).derived := ρ.codRestrict _ hρ

omit [Fintype K] [CharP K 2] in
theorem toD_surj (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) : Function.Surjective (toD ρ hρ) := by
  rintro ⟨h, hh⟩
  obtain ⟨g, hg⟩ := hρs h hh
  exact ⟨g, Subtype.ext hg⟩

/-- The conjugation `X ↦ g X g⁻¹` (the adjoint `V ⊗ V^*`), over `K`. -/
noncomputable abbrev conjK : Representation K G (Matrix (Fin n) (Fin n) K) :=
  (Cited.clPairRep 2 (UF) 0 false 0 true).comp (toD ρ hρ)

/-- The conjugation over `ℤ`. -/
noncomputable abbrev conjG : Representation ℤ G (Matrix (Fin n) (Fin n) K) :=
  toIntRep (conjK ρ hρ)

omit [Fintype K] in
theorem conjG_apply (g : G) (X : Matrix (Fin n) (Fin n) K) :
    conjG ρ hρ g X = (ρ g : Matrix (Fin n) (Fin n) K) * X *
      (((ρ g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  change ((twistHom 2 n 0 (ρ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      (((twistHom 2 n 0 (ρ g))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀᵀ = _
  rw [W20CogenSL.twistHom_zero, Matrix.transpose_transpose]

omit [Fintype K] in
/-- **The adjoint slot is the conjugation module**: `(g X g⁻¹) H⁻¹ = g (X H⁻¹) (g^{[f]})ᵀ`. -/
theorem slotRep_conj (hV : (UF).Valid) {e f : ℕ} (hef : e = 2 * f)
    (hσf : ∀ x : K, σ x = x ^ 2 ^ f) (g : G) (X : Matrix (Fin n) (Fin n) K) :
    slotRep ρ (e / 2) g (X * H⁻¹) = conjG ρ hρ g X * H⁻¹ := by
  have hHu : IsUnit H.det := hV.2.2.2
  have hfe : e / 2 = f := by omega
  have h1 := P6bC2BA.uG_inv_mul_inv σ H hHu (hρ g).1
  have htw : ((twistHom 2 n (e / 2) (ρ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (ρ g : Matrix (Fin n) (Fin n) K).map σ := by
    rw [twistHom_val, hfe]
    ext i j
    simp [hσf]
  change (ρ g : Matrix (Fin n) (Fin n) K) * (X * H⁻¹) *
      ((twistHom 2 n (e / 2) (ρ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
  rw [htw, conjG_apply]
  calc (ρ g : Matrix (Fin n) (Fin n) K) * (X * H⁻¹) * ((ρ g : Matrix (Fin n) (Fin n) K).map σ)ᵀ
      = (ρ g : Matrix (Fin n) (Fin n) K) * X * (H⁻¹ * ((ρ g : Matrix (Fin n) (Fin n) K).map σ)ᵀ) :=
        by simp only [Matrix.mul_assoc]
    _ = (ρ g : Matrix (Fin n) (Fin n) K) * X *
        ((((ρ g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * H⁻¹) := by rw [h1]
    _ = _ := by simp only [Matrix.mul_assoc]

end GroupIso.W21CogenSU
