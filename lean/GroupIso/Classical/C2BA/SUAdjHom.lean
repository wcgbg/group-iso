import GroupIso.Classical.C2BA.SUAdjBase
import GroupIso.Classical.OddWhole.UnitaryRadHom

/-!
# The special unitary group of even dimension in characteristic two: additive maps from the
Hermitian matrices

Helpers for `GroupIso.Classical.su_adjoint_h1` (`family:binary-acyclic`, "At its first nonzero grade
the cocycle is an additive `L`-map from the Hermitian parameter space. Over a splitting field that
parameter has types `E^{[s]} ⊗_K E^{[s+f]}`, `0 ≤ s < f`. The four-factor matching in
Lemma family:finite-gl excludes the opposite and diagonal blocks and leaves only the top block
`Z ↦ aZ`"), namespace `GroupIso.Classical.P6bC2BA`. These are the characteristic-two versions of
`P6Unit.antiherm_components`, `P6Unit.antiherm_dual_zero` and `P6Unit.antiherm_nat` (odd
characteristic, where the parameter is antihermitian); in characteristic `2` the Hermitian and the
antihermitian matrices agree, and `Mat_m(K) = Herm ⊕ θ Herm` with `θ + σ(θ) = 1`
(`exists_add_inv_eq_one₂`), through `Y ↦ σ(θ) Y + θ Yᴴ` and `Y ↦ Y + Yᴴ`.
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero
  cT_sandwich map_sandwich sandLin sandLin_apply mat_dual_hom_zero mat_hom_classify2)

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

omit [Fintype K] [CharP K 2] in
/-- A field with a nontrivial involution `σ` in characteristic 2 has `θ` with `θ + σ(θ) = 1`. -/
theorem exists_add_inv_eq_one₂ [CharP K 2] (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) : ∃ θ : K, θ + σ θ = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  have ht : y + σ y ≠ 0 := by
    intro h0
    apply hy
    have := eq_neg_of_add_eq_zero_right h0
    rwa [CharTwo.neg_eq] at this
  refine ⟨y / (y + σ y), ?_⟩
  have hσt : σ (y + σ y) = y + σ y := by
    rw [map_add, hσσ, add_comm]
  rw [map_div₀, hσt, ← add_div, div_self ht]

/-- **The prime-field components of the Hermitian parameter** in characteristic `2` (`family:binary-acyclic`). Let `σ = Frob^f` be an involution of `K`, `σ ≠ 1`, and let `φ` be an additive
function of the Hermitian matrices with `φ(A B Aᴴ) = L(A) φ(B)` for `A ∈ G`, `L(A)` linear.
Then `φ(B) = Σ_{s < e} χ_s(B^{[s]})` with `χ_s` linear and
`χ_s(A^{[s]} Y (A^{[s+f]})ᵀ) = L(A) χ_s(Y)`. As `P6Unit.antiherm_components`, with the
decomposition `Y = (σ(θ) Y + θ Yᴴ) + θ (Y + Yᴴ)` into Hermitian parts. -/
theorem herm_components₂ (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x)
    {W : Type*} [AddCommGroup W] [Module K W] (G : Set (GL (Fin m) K))
    (L : GL (Fin m) K → W →ₗ[K] W) (φ : Matrix (Fin m) (Fin m) K → W)
    (hadd : ∀ B B', cT σ B = B → cT σ B' = B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ G, ∀ B, cT σ B = B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        L A (φ B)) :
    ∃ χ : ℕ → Matrix (Fin m) (Fin m) K →ₗ[K] W,
      (∀ B, cT σ B = B → φ B = ∑ s ∈ Finset.range (Nat.log 2 (Fintype.card K)),
        χ s (B.map (iterateFrobenius K 2 s))) ∧
      ∀ s, s < Nat.log 2 (Fintype.card K) → ∀ A ∈ G, ∀ Y,
        χ s ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 s) * Y *
          ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 (s + f)))ᵀ) =
          L A (χ s Y) := by
  classical
  obtain ⟨θ, hθ⟩ := exists_add_inv_eq_one₂ σ hσ1 hσ
  set e := Nat.log 2 (Fintype.card K) with he
  have h0 : φ 0 = 0 := by
    have := hadd 0 0 (by simp) (by simp)
    rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  let aP : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun Y => σ θ • Y + θ • cT σ Y
  let hP : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K := fun Y => Y + cT σ Y
  have haP : ∀ Y, cT σ (aP Y) = aP Y := fun Y => by
    simp only [aP, cT_add, cT_smul, cT_cT hσ, hσ]
    abel
  have hhP : ∀ Y, cT σ (hP Y) = hP Y := fun Y => by
    simp only [hP, cT_add, cT_cT hσ]
    abel
  have haP_add : ∀ Y Y', aP (Y + Y') = aP Y + aP Y' := fun Y Y' => by
    simp only [aP, cT_add, smul_add]
    abel
  have hhP_add : ∀ Y Y', hP (Y + Y') = hP Y + hP Y' := fun Y Y' => by
    simp only [hP, cT_add]
    abel
  let Φ : Matrix (Fin m) (Fin m) K →+ W :=
    { toFun := fun Y => φ (aP Y) + θ • φ (hP Y)
      map_zero' := by simp [aP, hP, h0]
      map_add' := fun Y Y' => by
        show φ (aP (Y + Y')) + θ • φ (hP (Y + Y')) =
          (φ (aP Y) + θ • φ (hP Y)) + (φ (aP Y') + θ • φ (hP Y'))
        rw [haP_add, hhP_add, hadd _ _ (haP Y) (haP Y'), hadd _ _ (hhP Y) (hhP Y'), smul_add]
        abel }
  have hΦ : ∀ B, cT σ B = B → Φ B = φ B := fun B hB => by
    show φ (aP B) + θ • φ (hP B) = φ B
    have e1 : aP B = B := by
      simp only [aP, hB, ← add_smul, add_comm (σ θ), hθ, one_smul]
    have e2 : hP B = 0 := by
      simp only [hP, hB]
      rw [← two_smul K B, CharTwo.two_eq_zero, zero_smul]
    rw [e1, e2, h0, smul_zero, add_zero]
  -- equivariance of the extension
  let T : GL (Fin m) K → Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K := fun A =>
    { toFun := fun Y => (A : Matrix (Fin m) (Fin m) K) * Y * cT σ (A : Matrix (Fin m) (Fin m) K)
      map_add' := fun Y Y' => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y => by simp }
  have hT : ∀ A Y, T A Y = (A : Matrix (Fin m) (Fin m) K) * Y * cT σ (A : Matrix (Fin m) (Fin m) K) :=
    fun _ _ => rfl
  have hΦeq : ∀ A ∈ G, ∀ Y, Φ (T A Y) = L A (Φ Y) := by
    intro A hA Y
    have e1 : aP (T A Y) = T A (aP Y) := by
      simp only [aP, hT, cT_sandwich σ hσ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
        Matrix.add_mul]
    have e2 : hP (T A Y) = T A (hP Y) := by
      simp only [hP, hT, cT_sandwich σ hσ, Matrix.mul_add, Matrix.add_mul]
    show φ (aP (T A Y)) + θ • φ (hP (T A Y)) = L A (φ (aP Y) + θ • φ (hP Y))
    rw [e1, e2, hT, hT, heq A hA _ (haP Y), heq A hA _ (hhP Y), map_add, map_smul]
  obtain ⟨ψ, hsum, hsemi, heqv⟩ := P6Unit.exists_semilinear_decomp (K := K) (p := 2) Φ
  have hlin : ∀ s, s ≤ e → ∀ (c : K) (Y : Matrix (Fin m) (Fin m) K),
      ψ s ((c • Y).map (iterateFrobenius K 2 (e - s))) =
        c • ψ s (Y.map (iterateFrobenius K 2 (e - s))) := by
    intro s hs c Y
    have : (c • Y).map (iterateFrobenius K 2 (e - s)) =
        iterateFrobenius K 2 (e - s) c • Y.map (iterateFrobenius K 2 (e - s)) := by
      ext i j
      simp
    rw [this, hsemi, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs,
      P6Unit.pow_pow_log]
  let χ : ℕ → Matrix (Fin m) (Fin m) K →ₗ[K] W := fun s =>
    if hs : s ≤ e then
      { toFun := fun Y => ψ s (Y.map (iterateFrobenius K 2 (e - s)))
        map_add' := fun Y Y' => by
          rw [Matrix.map_add _ (map_add _), map_add]
        map_smul' := fun c Y => hlin s hs c Y }
    else 0
  have hχ : ∀ s, s ≤ e → ∀ Y, χ s Y = ψ s (Y.map (iterateFrobenius K 2 (e - s))) := by
    intro s hs Y
    simp only [χ, hs, ↓reduceDIte]
    rfl
  have hid : ∀ (s : ℕ), s ≤ e → ∀ x : K,
      iterateFrobenius K 2 (s + (e - s)) x = x := by
    intro s hs x
    rw [Nat.add_sub_cancel' hs]
    exact P6Unit.iterateFrobenius_log x
  refine ⟨χ, fun B hB => ?_, fun s hs A hA Y => ?_⟩
  · rw [← hΦ B hB, hsum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ e := (Finset.mem_range.1 hs).le
    rw [hχ s hs', Matrix.map_map]
    congr 1
    ext i j
    simp only [Function.comp_apply, Matrix.map_apply]
    rw [P6Unit.iterateFrobenius_comp_apply, hid s hs']
  · have hs' : s ≤ e := hs.le
    rw [hχ s hs', hχ s hs', map_sandwich]
    have e1 : (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 (s + (e - s))) = A := by
      ext i j
      exact hid s hs' _
    have e2 : ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 (s + f + (e - s))))ᵀ =
        cT σ (A : Matrix (Fin m) (Fin m) K) := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.map_apply, cT_apply, hf]
      rw [show s + f + (e - s) = (s + (e - s)) + f by omega,
        ← P6Unit.iterateFrobenius_comp_apply, hid s hs']
    rw [e1, e2, ← hT, heqv (T A) (L A) (hΦeq A hA)]

/-- **Dual targets** for the Hermitian parameter in characteristic `2` (`family:binary-acyclic`, "the
four-factor matching ... excludes the opposite and diagonal blocks"): an additive map `φ` of the
Hermitian matrices with `φ(A B Aᴴ) = L(A) φ(B) R(A)ᵀ` for `A ∈ SL_m(K)`, where one or both of
`L, R` are contragredient twists, vanishes (`m ≥ 6`). As `P6Unit.antiherm_dual_zero`. -/
theorem herm_dual_zero₂ (hm : 6 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (a b : ℕ)
    (L R : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hLR : (L = (fun g => ((glTwistF (K := K) (F := K) 2 m a g)⁻¹)ᵀ) ∧
        R = fun g => glTwistF (K := K) (F := K) 2 m b g) ∨
      (L = (fun g => glTwistF (K := K) (F := K) 2 m a g) ∧
        R = fun g => ((glTwistF (K := K) (F := K) 2 m b g)⁻¹)ᵀ) ∨
      (L = (fun g => ((glTwistF (K := K) (F := K) 2 m a g)⁻¹)ᵀ) ∧
        R = fun g => ((glTwistF (K := K) (F := K) 2 m b g)⁻¹)ᵀ))
    (φ : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ B B', cT σ B = B → cT σ B' = B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ slG K m, ∀ B, cT σ B = B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        L A * φ B * (R A)ᵀ) :
    ∀ B, cT σ B = B → φ B = 0 := by
  obtain ⟨χ, hsum, hχ⟩ := herm_components₂ σ hσ hσ1 hf
    (slG K m : Set (GL (Fin m) K)) (fun A => sandLin (L A) (R A)) φ hadd
    (fun A hA B hB => heq A hA B hB)
  intro B hB
  rw [hsum B hB]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [mat_dual_hom_zero hm (slG K m) le_rfl s (s + f) a b (χ s) L R hLR fun g hg Y => by
    rw [P6Unit.glTwistF_self, P6Unit.glTwistF_self]
    exact hχ s hs' g hg Y]
  rfl

/-- **The matching calculation for the Hermitian parameter** in characteristic `2` (`family:binary-acyclic`, "leaves only the top block `Z ↦ aZ`"). An additive map `φ` of the Hermitian
matrices with `φ(A B Aᴴ) = A^{[a]} φ(B) (A^{[b]})ᵀ` for `A ∈ SL_m(K)` (`m ≥ 6`, `σ = Frob^f` an
involution) is `B ↦ κ B^{[a]}`. As `P6Unit.antiherm_nat`. -/
theorem herm_nat₂ (hm : 6 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (a b : ℕ)
    (φ : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ B B', cT σ B = B → cT σ B' = B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ slG K m, ∀ B, cT σ B = B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 a) * φ B *
          ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 b))ᵀ) :
    ∃ κ : K, ∀ B, cT σ B = B → φ B = κ • B.map (iterateFrobenius K 2 a) := by
  classical
  set e := Nat.log 2 (Fintype.card K) with he
  obtain ⟨χ, hsum, hχ⟩ := herm_components₂ σ hσ hσ1 hf
    (slG K m : Set (GL (Fin m) K))
    (fun A => sandLin ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 a))
      ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 b))) φ hadd
    (fun A hA B hB => heq A hA B hB)
  have hcl : ∀ s ∈ Finset.range e, ∃ c₁ c₂ : K, (∀ X, χ s X = c₁ • X + c₂ • Xᵀ) ∧
      (c₁ ≠ 0 → a % e = s % e ∧ b % e = (s + f) % e) ∧
      (c₂ ≠ 0 → a % e = (s + f) % e ∧ b % e = s % e) := by
    intro s hs
    exact mat_hom_classify2 hm (slG K m) le_rfl s (s + f) a b (χ s) fun g hg Y => by
      rw [P6Unit.glTwistF_self, P6Unit.glTwistF_self, P6Unit.glTwistF_self,
        P6Unit.glTwistF_self]
      exact hχ s (Finset.mem_range.1 hs) g hg Y
  choose! c₁ c₂ hc hc₁ hc₂ using hcl
  -- `Bᵀ = B^σ` for Hermitian `B`
  have htr : ∀ B : Matrix (Fin m) (Fin m) K, cT σ B = B → ∀ s,
      (B.map (iterateFrobenius K 2 s))ᵀ = B.map (iterateFrobenius K 2 (s + f)) := by
    intro B hB s
    ext i j
    have := congrFun (congrFun hB j) i
    simp only [cT_apply, hf] at this
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    rw [show s + f = f + s from add_comm s f, ← P6Unit.iterateFrobenius_comp_apply, this]
  have hmap : ∀ (B : Matrix (Fin m) (Fin m) K) (u v : ℕ), u % e = v % e →
      B.map (iterateFrobenius K 2 u) = B.map (iterateFrobenius K 2 v) := by
    intro B u v h
    ext i j
    exact P6Unit.iterateFrobenius_eq_of_mod h _
  refine ⟨∑ s ∈ Finset.range e, (c₁ s + c₂ s), fun B hB => ?_⟩
  rw [hsum B hB, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hc s hs, htr B hB, add_smul]
  congr 1
  · by_cases h : c₁ s = 0
    · simp [h]
    · rw [hmap B s a ((hc₁ s hs h).1.symm)]
  · by_cases h : c₂ s = 0
    · simp [h]
    · rw [hmap B (s + f) a ((hc₂ s hs h).1.symm)]

end GroupIso.Classical.P6bC2BA
