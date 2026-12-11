import GroupIso.Classical.OddWhole.OrthSteps

/-!
# Orthogonal factors: normalization on the Levi

Helpers for the steps `std_levi_pair`, `std_levi_nat` (`family:odd-whole-hom`): the Levi
`ℓ(g) = diag(g, g^{-t}, 1)` acts blockwise, so a cocycle on the Levi splits into its blocks, which
are cocycles of the tensor modules of `SL_m(K)` treated by `family:finite-gl` (i)
(`linear_factorH1_aux`, and the trivial module, the empty component). Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

/-! ## Cocycles with values in matrices -/

section MatCocycles

variable {G : Type*} [Group G] {K : Type} [Field K] {m k : ℕ}

/-- Columns: `H^1(G, K^m) = 0` gives the vanishing for `g · X = a(g) X` on `m × k` matrices. -/
theorem cols_coboundary (a : G →* GL (Fin m) K) (h : H1Zero (matRep a))
    (c : G → Matrix (Fin m) (Fin k) K)
    (hc : ∀ g h, c (g * h) = c g + (a g : Matrix (Fin m) (Fin m) K) * c h) :
    ∃ b : Matrix (Fin m) (Fin k) K, ∀ g, c g = (a g : Matrix (Fin m) (Fin m) K) * b - b := by
  rw [h1Zero_iff] at h
  have hj : ∀ j, ∃ bj : Fin m → K, ∀ g,
      (fun i => c g i j) = (a g : Matrix (Fin m) (Fin m) K) *ᵥ bj - bj := fun j => by
    obtain ⟨bj, hbj⟩ := h (fun g i => c g i j) (fun g h => by
      funext i
      have := congrFun (congrFun (hc g h) i) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    exact ⟨bj, fun g => by simpa using hbj g⟩
  choose b hb using hj
  refine ⟨Matrix.of fun i j => b j i, fun g => ?_⟩
  ext i j
  have := congrFun (hb j g) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- Rows: `H^1(G, K^m) = 0` gives the vanishing for `g · X = X a(g)ᵀ` on `k × m` matrices. -/
theorem rows_coboundary (a : G →* GL (Fin m) K) (h : H1Zero (matRep a))
    (c : G → Matrix (Fin k) (Fin m) K)
    (hc : ∀ g h, c (g * h) = c g + c h * ((a g : Matrix (Fin m) (Fin m) K))ᵀ) :
    ∃ b : Matrix (Fin k) (Fin m) K, ∀ g, c g = b * ((a g : Matrix (Fin m) (Fin m) K))ᵀ - b := by
  obtain ⟨b, hb⟩ := cols_coboundary a h (fun g => (c g)ᵀ) fun g h => by
    rw [hc, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨bᵀ, fun g => ?_⟩
  have := congrArg Matrix.transpose (hb g)
  rw [Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_mul] at this
  exact this

/-- Two-sided: `g · X = a(g) X a'(g)ᵀ`. -/
theorem pair_coboundary (a a' : G →* GL (Fin m) K)
    (h : H1Zero (Cited.matPairRep a a')) (c : G → Matrix (Fin m) (Fin m) K)
    (hc : ∀ g h, c (g * h) = c g +
      (a g : Matrix (Fin m) (Fin m) K) * c h * ((a' g : Matrix (Fin m) (Fin m) K))ᵀ) :
    ∃ b : Matrix (Fin m) (Fin m) K, ∀ g, c g = (a g : Matrix (Fin m) (Fin m) K) * b *
      ((a' g : Matrix (Fin m) (Fin m) K))ᵀ - b := by
  rw [h1Zero_iff] at h
  obtain ⟨b, hb⟩ := h c fun g h => by rw [hc]; rfl
  exact ⟨b, hb⟩

/-- Trivial coefficients: a homomorphism to `Mat(k × k')` vanishes when every homomorphism `G → K`
does. -/
theorem triv_coboundary {k' : ℕ} (htriv : ∀ φ : G → K, (∀ g h, φ (g * h) = φ g + φ h) → ∀ g, φ g = 0)
    (c : G → Matrix (Fin k) (Fin k') K) (hc : ∀ g h, c (g * h) = c g + c h) : ∀ g, c g = 0 := by
  intro g
  ext i j
  exact htriv (fun g => c g i j) (fun g h => by rw [hc]; rfl) g

end MatCocycles

/-! ## The Levi acts blockwise -/

section LeviAction

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- Every homomorphism `SL_m(K) → K` vanishes: `family:finite-gl` (i) for the empty component. -/
theorem sl_hom_zero {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p] (hm : 8 ≤ m)
    (hgl : FiniteGLH1 p K) (φ : slG K m → K) (hφ : ∀ g h, φ (g * h) = φ g + φ h) :
    ∀ g, φ g = 0 := by
  have h := (hgl m hm (slG K m) le_rfl).1 [] (by simp)
  have htriv : ∀ (g : slG K m) v, (glTensorRep (K := K) (F := K) p m [[]])
      (g : GL (Fin m) K) v = v := fun g v => by
    change (blockSum (1 : Matrix (Fin 1) (Fin 1) K) (1 : Matrix (Fin 0) (Fin 0) K)) *ᵥ v = v
    rw [blockSum_one]
    exact Matrix.one_mulVec _
  rw [h1Zero_iff] at h
  obtain ⟨b, hb⟩ := h (fun g _ => φ g) fun g h => by
    funext i
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, htriv, hφ, Pi.add_apply]
  intro g
  have := congrFun (hb g) ⟨0, by simp [shapeDim, compDim]⟩
  simpa [htriv] using this

/-- The twist of a Levi element is the Levi element of the twist. -/
theorem twist_leviGL {p : ℕ} [Fact p.Prime] [CharP K p] (r : ℕ) (g : GL (Fin m) K) :
    twistHom p n r (leviGL σ g) = leviGL σ (twistHom p m r g) := by
  apply Units.ext
  change (leviM σ g).map (iterateFrobenius K p r) = leviM σ (twistHom p m r g)
  rw [leviM, leviM, mk9_map, ← map_inv]
  congr 1
  all_goals first
    | exact Matrix.map_zero _ (map_zero _)
    | exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The two-sided action of Levi elements, blockwise. -/
theorem levi_sandwich (h₁ h₂ : GL (Fin m) K) (X : Matrix (Fin n) (Fin n) K) :
    leviM σ h₁ * X * (leviM σ h₂)ᵀ =
      mk9 σ ((h₁ : Matrix (Fin m) (Fin m) K) * blk σ .E .E X * (h₂ : Matrix (Fin m) (Fin m) K)ᵀ)
        ((h₁ : Matrix (Fin m) (Fin m) K) * blk σ .E .F X *
          (((h₂⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀᵀ)
        ((h₁ : Matrix (Fin m) (Fin m) K) * blk σ .E .Z X)
        ((((h₁⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ * blk σ .F .E X *
          (h₂ : Matrix (Fin m) (Fin m) K)ᵀ)
        ((((h₁⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ * blk σ .F .F X *
          (((h₂⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀᵀ)
        ((((h₁⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ * blk σ .F .Z X)
        (blk σ .Z .E X * (h₂ : Matrix (Fin m) (Fin m) K)ᵀ)
        (blk σ .Z .F X * (((h₂⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀᵀ)
        (blk σ .Z .Z X) := by
  conv_lhs => rw [eq_mk9 σ X]
  rw [leviM, leviM, mk9_transpose, mk9_mul, mk9_mul]
  simp

/-- The action of Levi elements on vectors, blockwise. -/
theorem levi_mulVec (h : GL (Fin m) K) (v : Fin n → K) :
    leviM σ h *ᵥ v = mk3 σ ((h : Matrix (Fin m) (Fin m) K) *ᵥ vblk σ .E v)
      ((((h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ *ᵥ vblk σ .F v) (vblk σ .Z v) := by
  conv_lhs => rw [eq_mk3 σ v]
  rw [leviM, mk9_mulVec]
  simp

end LeviAction

/-! ## Step L -/

section StepL

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {m k n : ℕ}
  {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n} {H : Matrix (Fin k) (Fin k) K}
  {Q : QuadraticForm K (Fin n → K)}

omit [Fintype K] in
theorem pairRep_apply (r₁ r₂ : ℕ) (g : (ClForm.orthogonal Q).derived)
    (X : Matrix (Fin n) (Fin n) K) :
    pairRep Q p r₁ r₂ g X = ((twistHom p n r₁ (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * X *
        ((twistHom p n r₂ (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := by
  simp [pairRep, Cited.clPairRep, Cited.clBasicHom, twistDualHom]

omit [Fintype K] in
theorem natRep_apply (r : ℕ) (g : (ClForm.orthogonal Q).derived) (v : Fin n → K) :
    natRep Q p r g v = ((twistHom p n r (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v := by
  simp [natRep, Cited.clBasicHom, twistDualHom]

/-- The basic actions of `SL_m(K)` (`clBasicHom` of the special linear form). -/
noncomputable abbrev slA (p : ℕ) [Fact p.Prime] [CharP K p] (m r : ℕ) (d : Bool) :
    slG K m →* GL (Fin m) K :=
  Cited.clBasicHom p (ClForm.linear : ClForm K m) r d

omit [Fintype K] in
theorem slA_false (r : ℕ) (g : slG K m) :
    ((slA p m r false g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      ((twistHom p m r (g : GL (Fin m) K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  simp [slA, Cited.clBasicHom, twistDualHom]; rfl

omit [Fintype K] in
theorem slA_true (r : ℕ) (g : slG K m) :
    ((slA p m r true g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      ((((twistHom p m r (g : GL (Fin m) K))⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)ᵀ := by
  simp [slA, Cited.clBasicHom, twistDualHom, dualHom]; rfl

/-- **Step L (normalization on the Levi)**, `family:odd-whole-hom` ("Both Levi groups contain
`SL_m(K)`, so Lemmas family:finite-gl and family:parabolic-hom apply ... Normalize a cocycle on the
Levi") and `family:odd-whole-hom`: restricted to the Levi `ℓ(SL_m(K)) = {diag(g, g^{-t}, 1)}`, the module
`V^{[r₁]} ⊗ V^{[r₂]}` is the direct sum of its nine blocks, which are tensor modules of
`SL_m(K)` of degree at most two (`E^{[r₁]} ⊗ E^{[r₂]}`, `E^{[r₁]} ⊗ (E^{[r₂]})^*`, …, copies of
natural modules and their duals, and the trivial module), so every cocycle is a coboundary on the
Levi by `family:finite-gl` (i) (`hgl`, through `linear_factorH1_aux` and the empty component). -/
theorem std_levi_pair (hm : 8 ≤ m) (h2 : (2 : K) ≠ 0) (hQ : polarMat Q = stdB σ H)
    (hgl : FiniteGLH1 p K) (r₁ r₂ : ℕ)
    (c : (ClForm.orthogonal Q).derived → Matrix (Fin n) (Fin n) K)
    (hc : AffCocycle (pairRep Q p r₁ r₂) c) :
    ∃ b, ∀ l ∈ leviSub σ Q, c l = pairRep Q p r₁ r₂ l b - b := by
  have hmem : ∀ g : slG K m, leviGL σ (g : GL (Fin m) K) ∈ (ClForm.orthogonal Q).derived :=
    fun g => leviGL_mem_omegaG h2 hQ (by omega) g.2
  set c' : slG K m → Matrix (Fin n) (Fin n) K := fun g => c ⟨leviGL σ g, hmem g⟩ with hc'def
  have hlin := linear_factorH1_aux p m hm hgl
  -- the cocycle identity on `SL_m(K)`, blockwise
  have hc' : ∀ g h : slG K m, c' (g * h) = c' g +
      leviM σ (twistHom p m r₁ (g : GL (Fin m) K)) * c' h *
        (leviM σ (twistHom p m r₂ (g : GL (Fin m) K)))ᵀ := by
    intro g h
    have e := hc ⟨leviGL σ g, hmem g⟩ ⟨leviGL σ h, hmem h⟩
    have hmul : (⟨leviGL σ g, hmem g⟩ * ⟨leviGL σ h, hmem h⟩ : (ClForm.orthogonal Q).derived) =
        ⟨leviGL σ (g * h : slG K m), hmem (g * h)⟩ := Subtype.ext (by simp)
    rw [hmul, pairRep_apply, twist_leviGL, twist_leviGL] at e
    exact e
  have hb : ∀ (A B : Blk) (g h : slG K m), blk σ A B (c' (g * h)) = blk σ A B (c' g) +
      blk σ A B (leviM σ (twistHom p m r₁ (g : GL (Fin m) K)) * c' h *
        (leviM σ (twistHom p m r₂ (g : GL (Fin m) K)))ᵀ) := fun A B g h => by
    rw [hc', blk_add]
  simp only [levi_sandwich] at hb
  obtain ⟨bEE, hEE⟩ := pair_coboundary (slA p m r₁ false) (slA p m r₂ false)
    (hlin.1 r₁ false r₂ false) (fun g => blk σ .E .E (c' g))
    fun g h => by rw [hb, blk_mk9_EE, slA_false, slA_false]
  obtain ⟨bEF, hEF⟩ := pair_coboundary (slA p m r₁ false) (slA p m r₂ true)
    (hlin.1 r₁ false r₂ true) (fun g => blk σ .E .F (c' g))
    fun g h => by rw [hb, blk_mk9_EF, slA_false, slA_true]
  obtain ⟨bFE, hFE⟩ := pair_coboundary (slA p m r₁ true) (slA p m r₂ false)
    (hlin.1 r₁ true r₂ false) (fun g => blk σ .F .E (c' g))
    fun g h => by rw [hb, blk_mk9_FE, slA_true, slA_false]
  obtain ⟨bFF, hFF⟩ := pair_coboundary (slA p m r₁ true) (slA p m r₂ true)
    (hlin.1 r₁ true r₂ true) (fun g => blk σ .F .F (c' g))
    fun g h => by rw [hb, blk_mk9_FF, slA_true, slA_true]
  obtain ⟨bEZ, hEZ⟩ := cols_coboundary (slA p m r₁ false) (hlin.2 r₁ false)
    (fun g => blk σ .E .Z (c' g)) fun g h => by rw [hb, blk_mk9_EZ, slA_false]
  obtain ⟨bFZ, hFZ⟩ := cols_coboundary (slA p m r₁ true) (hlin.2 r₁ true)
    (fun g => blk σ .F .Z (c' g)) fun g h => by rw [hb, blk_mk9_FZ, slA_true]
  obtain ⟨bZE, hZE⟩ := rows_coboundary (slA p m r₂ false) (hlin.2 r₂ false)
    (fun g => blk σ .Z .E (c' g)) fun g h => by rw [hb, blk_mk9_ZE, slA_false]
  obtain ⟨bZF, hZF⟩ := rows_coboundary (slA p m r₂ true) (hlin.2 r₂ true)
    (fun g => blk σ .Z .F (c' g)) fun g h => by rw [hb, blk_mk9_ZF, slA_true]
  have hZZ := triv_coboundary (sl_hom_zero hm hgl) (fun g => blk σ .Z .Z (c' g))
    fun g h => by rw [hb, blk_mk9_ZZ]
  refine ⟨mk9 σ bEE bEF bEZ bFE bFF bFZ bZE bZF 0, ?_⟩
  rintro l ⟨g, hg, hgeq⟩
  have hl : l = ⟨leviGL σ g, hmem ⟨g, hg⟩⟩ := Subtype.ext hgeq.symm
  subst hl
  change c' ⟨g, hg⟩ = _
  rw [pairRep_apply, twist_leviGL, twist_leviGL, leviGL_coe, leviGL_coe, levi_sandwich]
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp only [blk_sub, blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ, blk_mk9_FE,
    blk_mk9_FF, blk_mk9_FZ, blk_mk9_ZE, blk_mk9_ZF, blk_mk9_ZZ]
  · rw [hEE, slA_false, slA_false]
  · rw [hEF, slA_false, slA_true]
  · rw [hEZ, slA_false]
  · rw [hFE, slA_true, slA_false]
  · rw [hFF, slA_true, slA_true]
  · rw [hFZ, slA_true]
  · rw [hZE, slA_false]
  · rw [hZF, slA_true]
  · rw [hZZ]; simp

/-- **Step L for the basic modules** (`family:odd-whole-hom`): restricted to the Levi, `V^{[r]}` is
`E^{[r]} ⊕ (E^{[r]})^* ⊕ K^k`, and `family:finite-gl` (i) (`hgl`) applies to each summand. -/
theorem std_levi_nat (hm : 8 ≤ m) (h2 : (2 : K) ≠ 0) (hQ : polarMat Q = stdB σ H)
    (hgl : FiniteGLH1 p K) (r : ℕ)
    (c : (ClForm.orthogonal Q).derived → (Fin n → K)) (hc : AffCocycle (natRep Q p r) c) :
    ∃ b, ∀ l ∈ leviSub σ Q, c l = natRep Q p r l b - b := by
  have hmem : ∀ g : slG K m, leviGL σ (g : GL (Fin m) K) ∈ (ClForm.orthogonal Q).derived :=
    fun g => leviGL_mem_omegaG h2 hQ (by omega) g.2
  set c' : slG K m → (Fin n → K) := fun g => c ⟨leviGL σ g, hmem g⟩ with hc'def
  have hlin := linear_factorH1_aux p m hm hgl
  have hc' : ∀ g h : slG K m, c' (g * h) = c' g +
      leviM σ (twistHom p m r (g : GL (Fin m) K)) *ᵥ c' h := by
    intro g h
    have e := hc ⟨leviGL σ g, hmem g⟩ ⟨leviGL σ h, hmem h⟩
    have hmul : (⟨leviGL σ g, hmem g⟩ * ⟨leviGL σ h, hmem h⟩ : (ClForm.orthogonal Q).derived) =
        ⟨leviGL σ (g * h : slG K m), hmem (g * h)⟩ := Subtype.ext (by simp)
    rw [hmul, natRep_apply, twist_leviGL] at e
    exact e
  have hb : ∀ (A : Blk) (g h : slG K m), vblk σ A (c' (g * h)) = vblk σ A (c' g) +
      vblk σ A (leviM σ (twistHom p m r (g : GL (Fin m) K)) *ᵥ c' h) := fun A g h => by
    rw [hc', vblk_add]
  simp only [levi_mulVec] at hb
  have hE := (h1Zero_iff _).1 (hlin.2 r false) (fun (g : slG K m) => vblk σ .E (c' g))
    fun (g h : slG K m) => by
      show vblk σ .E (c' (g * h)) = vblk σ .E (c' g) +
        ((slA p m r false g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ vblk σ .E (c' h)
      rw [hb, vblk_mk3_E, slA_false]
  have hF := (h1Zero_iff _).1 (hlin.2 r true) (fun (g : slG K m) => vblk σ .F (c' g))
    fun (g h : slG K m) => by
      show vblk σ .F (c' (g * h)) = vblk σ .F (c' g) +
        ((slA p m r true g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ vblk σ .F (c' h)
      rw [hb, vblk_mk3_F, slA_true]
  obtain ⟨bE, hbE⟩ := hE
  obtain ⟨bF, hbF⟩ := hF
  have hZ : ∀ g j, vblk σ .Z (c' g) j = 0 := fun g j =>
    sl_hom_zero hm hgl (fun g => vblk σ .Z (c' g) j) (fun g h => by
      have := congrFun (hb .Z g h) j
      rw [vblk_mk3_Z] at this
      exact this) g
  refine ⟨mk3 σ bE bF 0, ?_⟩
  rintro l ⟨g, hg, hgeq⟩
  have hl : l = ⟨leviGL σ g, hmem ⟨g, hg⟩⟩ := Subtype.ext hgeq.symm
  subst hl
  change c' ⟨g, hg⟩ = _
  rw [natRep_apply, twist_leviGL, leviGL_coe, levi_mulVec]
  refine vec_ext σ fun A => ?_
  cases A <;> simp only [vblk_sub, vblk_mk3_E, vblk_mk3_F, vblk_mk3_Z]
  · exact hbE ⟨g, hg⟩
  · exact hbF ⟨g, hg⟩
  · funext j
    have := hZ ⟨g, hg⟩ j
    simp only [vblk_apply] at this
    simp [this]


end StepL

end GroupIso.Classical.P6Orth
