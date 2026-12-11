import GroupIso.Classical.W6CubH1.SUOddChar
import GroupIso.Classical.W6CubH1.SUEven

/-!
# The odd unitary parabolic: Levi, center and quotient parameters (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`, inside `W4AdjR.suO`:

* `parO_of_preserves`: an element of `suO` preserving `E` together with its inverse lies in the
  parabolic `parO` (it then preserves `E^⊥ = E ⊕ K t`);
* `levF_mem_parO`, `uOG_mem_parO`;
* `zq X`: a solution of `Z + Z^† = X X^†` (the quotient parameter `u(X, zq X)`), `uOG_congr`;
* `levF_mul_cO`: `levF A · u(0, Z) · levF A⁻¹ = u(0, A Z A^†)`;
* `uOG_split`: `u(X, Z) = u(X, zq X) · u(0, Y + Y^†)` for some `Y`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W4AdjR GroupIso.Classical.P6bC2BA Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0)

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

/-- The vectors with coordinates only in `E`. -/
def Emem (y : Io m → K) : Prop := (∀ j, y (Sum.inl (Sum.inr j)) = 0) ∧ y (Sum.inr 0) = 0

omit [CharP K 2] in
theorem parO_of_preserves {σ : K ≃+* K} {x : suO m σ}
    (h₁ : ∀ y, Emem y → Emem (((x : GL (Io m) K) : Matrix (Io m) (Io m) K) *ᵥ y))
    (h₂ : ∀ y, Emem y → Emem ((((x⁻¹ : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) *ᵥ y)) :
    x ∈ parO m σ := by
  classical
  obtain ⟨a, b, c, d, e, f, g, h, k, hX⟩ := exists_B3 ((x : GL (Io m) K) : Matrix (Io m) (Io m) K)
  have hE : ∀ i, Emem (ioE.symm (Pi.single i (1 : K), ((0 : K), (0 : Fin m → K))) : Io m → K) :=
    fun i => ⟨fun j => rfl, rfl⟩
  have hc : c = 0 := by
    ext j i
    have := (h₁ _ (hE i)).1 j
    rw [hX] at this
    have e2 := congrArg (fun p => p.2.2 j) (ioE_B3 a b c d e f g h k
      (Pi.single i (1 : K), ((0 : K), (0 : Fin m → K))))
    simp only [ioE_apply] at e2
    rw [this] at e2
    simpa [Matrix.mulVec_single_one] using e2.symm
  have hg : g = 0 := by
    ext j i
    fin_cases j
    have := (h₁ _ (hE i)).2
    rw [hX] at this
    have e2 := congrArg (fun p => p.2.1) (ioE_B3 a b c d e f g h k
      (Pi.single i (1 : K), ((0 : K), (0 : Fin m → K))))
    simp only [ioE_apply] at e2
    rw [this] at e2
    simpa [dotProduct, Pi.single_apply] using e2.symm
  have hf : f = 0 := by
    have hinv := suO_inv_coe x
    rw [hX, hyp_conj_B3] at hinv
    ext j i
    fin_cases i
    have := (h₂ _ (hE j)).2
    rw [hinv] at this
    have e2 := congrArg (fun p => p.2.1) (ioE_B3 (cT σ d) (cT σ b) (cT σ c) (cT σ a) (cT σ h)
      (cT σ g) (cT σ f) (cT σ e) (cT σ k) (Pi.single j (1 : K), ((0 : K), (0 : Fin m → K))))
    simp only [ioE_apply] at e2
    rw [this] at e2
    have e3 : σ (f j 0) = 0 := by simpa [dotProduct, Pi.single_apply, cT_apply] using e2.symm
    simpa using e3
  rw [mem_parO_iff, hX, blkC_B3, blkF_B3, blkG_B3]
  exact ⟨hc, hf, hg⟩

section Par

variable (σ : K ≃+* K) (χ : GL (Fin m) K →* Kˣ) (hσσ : ∀ x, σ (σ x) = x)
  (hχ1 : ∀ A, ((χ A : Kˣ) : K) * σ (χ A : K) = 1)
  (hχ2 : ∀ A : GL (Fin m) K, (A : Matrix (Fin m) (Fin m) K).det *
    (σ (A : Matrix (Fin m) (Fin m) K).det)⁻¹ * (χ A : K) = 1)

include hχ1 hχ2 in
omit [CharP K 2] in
theorem levF_mem_parO (A : GL (Fin m) K) : levF σ χ hσσ hχ1 hχ2 A ∈ parO m σ := by
  rw [mem_parO_iff, levF_coe, levFMat, blkC_B3, blkF_B3, blkG_B3]
  exact ⟨rfl, rfl, rfl⟩

omit [CharP K 2] in
theorem uOG_mem_parO' (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K)
    (h : RadOK σ X Z) [CharP K 2] : uOG hσσ X Z h ∈ parO m σ := by
  rw [mem_parO_iff, uOG_coe, uOMat, blkC_B3, blkF_B3, blkG_B3]
  exact ⟨rfl, rfl, rfl⟩

theorem uOG_congr {X X' : Matrix (Fin m) (Fin 1) K} {Z Z' : Matrix (Fin m) (Fin m) K}
    (h : RadOK σ X Z) (h' : RadOK σ X' Z') (hX : X = X') (hZ : Z = Z') :
    uOG hσσ X Z h = uOG hσσ X' Z' h' := by
  subst hX hZ
  rfl

/-- A column matrix. -/
abbrev colm (X : Fin m → K) : Matrix (Fin m) (Fin 1) K := Matrix.of fun i _ => X i

include hσσ in
omit [CharP K 2] in
/-- `X X^†` is Hermitian. -/
theorem xx_herm (X : Matrix (Fin m) (Fin 1) K) : cT σ (X * cT σ X) = X * cT σ X := by
  rw [cT_mul, cT_cT hσσ]

variable {θ : K} (hθ : θ + σ θ = 1)

/-- A solution `Z` of `Z + Z^† = X X^†`. -/
noncomputable def zq (X : Matrix (Fin m) (Fin 1) K) : Matrix (Fin m) (Fin m) K :=
  (herm_eq_add_cT σ hθ (xx_herm σ hσσ X)).choose

include hσσ in
theorem zq_rad (X : Matrix (Fin m) (Fin 1) K) : RadOK σ X (zq σ hσσ hθ X) :=
  (herm_eq_add_cT σ hθ (xx_herm σ hσσ X)).choose_spec.symm

omit [CharP K 2] in
theorem radOK_diff_herm {X : Matrix (Fin m) (Fin 1) K} {Z Z' : Matrix (Fin m) (Fin m) K}
    [CharP K 2] (h : RadOK σ X Z) (h' : RadOK σ X Z') : cT σ (Z - Z') = Z - Z' := by
  unfold RadOK at h h'
  have e : (Z - Z') + cT σ (Z - Z') = 0 := by
    rw [sub_eq_add_neg Z Z', cT_add, cT_neg, show Z + -Z' + (cT σ Z + -cT σ Z') =
      (Z + cT σ Z) - (Z' + cT σ Z') by abel, h, h', sub_self]
  rw [← sub_eq_zero, sub_eq_add₂ (K := K), add_comm]
  exact e

include hσσ in
/-- **`u(X, Z) = u(X, zq X) u(0, Y + Y^†)`** (`tensor:su-cubic-cohomology`: "write `u(X)` for any lift
of its class in `U/C`"). -/
theorem uOG_split {X : Matrix (Fin m) (Fin 1) K} {Z : Matrix (Fin m) (Fin m) K}
    (h : RadOK σ X Z) : ∃ Y : Matrix (Fin m) (Fin m) K,
      ∃ hY : cT σ (Y + cT σ Y) = Y + cT σ Y,
        uOG hσσ X Z h = uOG hσσ X (zq σ hσσ hθ X) (zq_rad σ hσσ hθ X) *
          cO σ (Multiplicative.ofAdd ⟨Y + cT σ Y, hY⟩) := by
  have hW := radOK_diff_herm σ (zq_rad σ hσσ hθ X) h
  obtain ⟨Y, hY⟩ := herm_eq_add_cT σ hθ hW
  have hY' : cT σ (Y + cT σ Y) = Y + cT σ Y := by rw [← hY]; exact hW
  refine ⟨Y, hY', ?_⟩
  rw [uOG_mul_cO]
  refine uOG_congr σ hσσ _ _ rfl ?_
  change Z = zq σ hσσ hθ X + (Y + cT σ Y)
  rw [← hY, sub_eq_add₂ (K := K), ← add_assoc, add_self₂ (K := K), zero_add]

include hχ1 hχ2 in
/-- **The Levi on the center**: `levF A · u(0, Z) = u(0, A Z A^†) · levF A`. -/
theorem levF_mul_cO (A : GL (Fin m) K) (W : hermS m σ) (hW : cT σ ((A : Matrix (Fin m) (Fin m) K) *
    (W : Matrix (Fin m) (Fin m) K) * cT σ (A : Matrix (Fin m) (Fin m) K)) =
      (A : Matrix (Fin m) (Fin m) K) * W * cT σ (A : Matrix (Fin m) (Fin m) K)) :
    levF σ χ hσσ hχ1 hχ2 A * cO σ (Multiplicative.ofAdd W) =
      cO σ (Multiplicative.ofAdd ⟨_, hW⟩) * levF σ χ hσσ hχ1 hχ2 A := by
  rw [cO_eq_uOG hσσ W, cO_eq_uOG hσσ ⟨_, hW⟩, levF_mul_uOG]
  congr 1
  exact uOG_congr σ hσσ _ _ (by simp) rfl

end Par

end GroupIso.W6CubH1
