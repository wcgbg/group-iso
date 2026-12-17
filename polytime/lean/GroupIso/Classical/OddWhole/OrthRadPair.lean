import GroupIso.Classical.OddWhole.OrthChi

/-!
# Orthogonal factors: the radical step for the two-sided modules

`std_radical_pair` (`family:odd-whole-hom`), moved unchanged from `OrthSteps.lean` and
proved here; with it `w`-conjugation of the radical (`wGL_conj_rad`, `wconj_valid`, moved unchanged
from `OrthCore.lean`). The proof:

1. **The centre** `u(0, A)` (`centre_form`): the cocycle is `A ↦ κ A^{[r₁]}` in the block `E ⊗ E`
   (`family:odd-whole-hom`: "Lemma family:parabolic-hom leaves only the top map `Z ↦ a Z^{[i]}` when the
   two twists match, and none otherwise"); this is the coboundary of `-κ` times the first-half
   projector (`family:odd-whole-hom`: "This value is the coboundary of the first-half projector"), which is
   not fixed by `w`. Since `w = u(0, J) v(0, J) u(0, J)` and the cocycle vanishes at `w`, the
   `(E, E^∨)` block of `c(w)` is `-κ I`, so `κ = 0` (in the paper `w` lies in the normalized even
   group, `family:odd-whole-hom`).
2. **The rest of the radical** (`chi_form`, `family:odd-whole-hom`): `u(Y, C) = u(Y, -½YᵀHY) u(0, A)`;
   the commuting identities with the centre kill the blocks `(F, F)`, `(F, Z)`, `(Z, F)` (`family:odd-whole-hom`; in the paper's `End_K(V)` coordinates these are the blocks `(2, 1)`, `(2, 3)`,
   `(3, 1)`), and `chi_form` gives the coboundary of a matrix supported on `Z ⊗ Z`, which is fixed
   by the Levi and by `w`.

Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

section WConj

variable {K : Type} [Field K] {m k n : ℕ} {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n}
  {H : Matrix (Fin k) (Fin k) K}

/-- `w u(YJ, -JCJ) w⁻¹ = v(Y, C)`. -/
theorem wGL_conj_rad (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J) (hJ2 : J * J = -1)
    (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    wGL σ J hJ2 * radGL σ H (Y * J) (-(J * C * J)) * (wGL σ J hJ2)⁻¹ = oradGL σ H Y C := by
  apply Units.ext
  change wM σ J * radM σ H (Y * J) (-(J * C * J)) * wM σ (-J) = oradM σ H Y C
  rw [wM, wM, radM, oradM, mk9_mul, mk9_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add, neg_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  congr 1
  · rw [hJ2, neg_neg]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hJ2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ2]
    simp
  · rw [hJ2, neg_neg]
  · rw [Matrix.transpose_mul, hJt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_neg, hJ2]
    simp
  · rw [Matrix.mul_assoc, hJ2]; simp

theorem wconj_valid (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J)
    {Y : Matrix (Fin k) (Fin m) K} {C : Matrix (Fin m) (Fin m) K}
    (hC : Cᵀ + C + Yᵀ * H * Y = 0) :
    (-(J * C * J))ᵀ + -(J * C * J) + (Y * J)ᵀ * H * (Y * J) = 0 := by
  have : (-(J * C * J))ᵀ + -(J * C * J) + (Y * J)ᵀ * H * (Y * J) =
      -(J * (Cᵀ + C + Yᵀ * H * Y) * J) := by
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, hJt, Matrix.mul_add, Matrix.add_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, neg_add_rev]
    abel
  rw [this, hC]
  simp

end WConj

section TwistOrad

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m k n : ℕ}
  (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n) (H : Matrix (Fin k) (Fin k) K)

theorem twist_oradGL (r : ℕ) (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    ((twistHom p n r (oradGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      oradM σ (H.map (iterateFrobenius K p r)) (Y.map (iterateFrobenius K p r))
        (C.map (iterateFrobenius K p r)) := by
  change (oradM σ H Y C).map (iterateFrobenius K p r) = _
  rw [oradM, oradM, mk9_map]
  congr 1
  all_goals first
    | exact Matrix.map_zero _ (map_zero _)
    | exact Matrix.map_one _ (map_zero _) (map_one _)
    | (rw [Matrix.map_mul, Matrix.transpose_map])
    | (exact Matrix.map_neg _ (fun a => map_neg _ a) _)

end TwistOrad

section Pair

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m k n : ℕ}
  {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n} {H : Matrix (Fin k) (Fin k) K}
  {Q : QuadraticForm K (Fin n → K)}

/-- **Step R (the radical) for the two-sided modules**, `family:odd-whole-hom` (split even part: "Its
first radical grade is an additive equivariant map from the parameter module; Lemma
family:parabolic-hom leaves only the top map `Z ↦ a Z^{[i]}` when the two twists match ... This
value is the coboundary of the first-half projector") and `family:odd-whole-hom` (the blocks joining `Z`). In
standard coordinates (`polarMat Q = stdB σ H`, `m` even), a cocycle of `V^{[r₁]} ⊗ V^{[r₂]}`
(`Mat(n, K)`, `g · X = g^{[r₁]} X (g^{[r₂]})ᵀ`) vanishing on the Levi `ℓ(SL_m(K))` and at the
isometry `w` interchanging `E` and `E^∨` is, on the radical `{u(Y, C)}`, the coboundary of a matrix
`D` fixed by the Levi and by `w`. The hypotheses `64 ≤ n`, `32 ≤ m` put `Q` in the stable range
(`E` is totally singular of dimension `m`).

Proved (see the module docstring): on the centre `u(0, B)` by `centre_form` and the vanishing at
`w = u(0, J) v(0, J) u(0, J)`; on `u(Y, C)` by the commuting identities with the centre and
`chi_form`; `D` is supported on `Z ⊗ Z`. -/
theorem std_radical_pair [Fintype K] [CharP K p] (hn : 64 ≤ n) (hm : 32 ≤ m) (hme : Even m)
    (h2 : (2 : K) ≠ 0)
    (hQ : polarMat Q = stdB σ H) (hH : Hᵀ = H) (hHu : IsUnit H.det)
    (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J) (hJ2 : J * J = -1) (r₁ r₂ : ℕ)
    (c : (ClForm.orthogonal Q).derived → Matrix (Fin n) (Fin n) K)
    (hc : AffCocycle (pairRep Q p r₁ r₂) c) (hcL : ∀ l ∈ leviSub σ Q, c l = 0)
    (hcw : c (wΩ h2 hQ hH J hJt hJ2) = 0) :
    ∃ D, (∀ l ∈ leviSub σ Q, pairRep Q p r₁ r₂ l D = D) ∧
      pairRep Q p r₁ r₂ (wΩ h2 hQ hH J hJt hJ2) D = D ∧
      ∀ u ∈ radSet σ H Q, c u = pairRep Q p r₁ r₂ u D - D := by
  -- `64 ≤ n` follows from `32 ≤ m` (`n = 2m + k`) and is not needed
  let _ := hn
  classical
  set φ₁ := iterateFrobenius K p r₁ with hφ₁
  set φ₂ := iterateFrobenius K p r₂ with hφ₂
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hm5 : 5 ≤ m := by omega
  -- the elements
  let ru : (Y : Matrix (Fin k) (Fin m) K) → (C : Matrix (Fin m) (Fin m) K) →
      Cᵀ + C + Yᵀ * H * Y = 0 → (ClForm.orthogonal Q).derived :=
    fun Y C hC => ⟨radGL σ H Y C, radGL_mem_omegaG h2 hQ hH hC⟩
  let ou : (Y : Matrix (Fin k) (Fin m) K) → (C : Matrix (Fin m) (Fin m) K) →
      Cᵀ + C + Yᵀ * H * Y = 0 → (ClForm.orthogonal Q).derived :=
    fun Y C hC => ⟨oradGL σ H Y C, oradGL_mem_omegaG h2 hQ hH hC⟩
  let lv : (g : GL (Fin m) K) → g ∈ slG K m → (ClForm.orthogonal Q).derived :=
    fun g hg => ⟨leviGL σ g, leviGL_mem_omegaG h2 hQ hm2 hg⟩
  have hclv : ∀ g hg, c (lv g hg) = 0 := fun g hg => hcL _ ⟨g, hg, rfl⟩
  have hρlv : ∀ g hg X, pairRep Q p r₁ r₂ (lv g hg) X =
      leviM σ (twistHom p m r₁ g) * X * (leviM σ (twistHom p m r₂ g))ᵀ := by
    intro g hg X
    rw [pairRep_apply]
    change ((twistHom p n r₁ (leviGL σ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((twistHom p n r₂ (leviGL σ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [twist_leviGL, twist_leviGL, leviGL_coe, leviGL_coe]
  have hρru : ∀ Y C hC X, pairRep Q p r₁ r₂ (ru Y C hC) X =
      radM σ (H.map φ₁) (Y.map φ₁) (C.map φ₁) * X *
        (radM σ (H.map φ₂) (Y.map φ₂) (C.map φ₂))ᵀ := by
    intro Y C hC X
    rw [pairRep_apply]
    change ((twistHom p n r₁ (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((twistHom p n r₂ (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [twist_radGL, twist_radGL]
  have hρou : ∀ Y C hC X, pairRep Q p r₁ r₂ (ou Y C hC) X =
      oradM σ (H.map φ₁) (Y.map φ₁) (C.map φ₁) * X *
        (oradM σ (H.map φ₂) (Y.map φ₂) (C.map φ₂))ᵀ := by
    intro Y C hC X
    rw [pairRep_apply]
    change ((twistHom p n r₁ (oradGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((twistHom p n r₂ (oradGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [twist_oradGL, twist_oradGL]
  have hρw : ∀ X, pairRep Q p r₁ r₂ (wΩ h2 hQ hH J hJt hJ2) X =
      wM σ (J.map φ₁) * X * (wM σ (J.map φ₂))ᵀ := by
    intro X
    rw [pairRep_apply]
    change ((twistHom p n r₁ (wGL σ J hJ2) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((twistHom p n r₂ (wGL σ J hJ2) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [twist_wGL, twist_wGL]
  have hmap0 : ∀ φ : K →+* K, (0 : Matrix (Fin k) (Fin m) K).map φ = 0 :=
    fun φ => Matrix.map_zero _ (map_zero φ)
  -- conjugation by the Levi
  have hconj : ∀ (g : GL (Fin m) K) (hg : g ∈ slG K m) (Y : Matrix (Fin k) (Fin m) K)
      (C : Matrix (Fin m) (Fin m) K) (hC : Cᵀ + C + Yᵀ * H * Y = 0),
      c (ru (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ)
        ((g : Matrix (Fin m) (Fin m) K) * C * (g : Matrix (Fin m) (Fin m) K)ᵀ)
        (conj_valid _ hC)) = pairRep Q p r₁ r₂ (lv g hg) (c (ru Y C hC)) := by
    intro g hg Y C hC
    rw [← cocycle_conj hc (hclv g hg)]
    congr 1
    exact Subtype.ext (levi_conj_rad σ H g Y C).symm
  -- products
  have hmul : ∀ (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K)
      (hC : Cᵀ + C + Yᵀ * H * Y = 0) (Y' : Matrix (Fin k) (Fin m) K)
      (C' : Matrix (Fin m) (Fin m) K) (hC' : C'ᵀ + C' + Y'ᵀ * H * Y' = 0)
      (hC'' : (C + C' - Yᵀ * H * Y')ᵀ + (C + C' - Yᵀ * H * Y') + (Y + Y')ᵀ * H * (Y + Y') = 0),
      c (ru (Y + Y') (C + C' - Yᵀ * H * Y') hC'') =
        c (ru Y C hC) + pairRep Q p r₁ r₂ (ru Y C hC) (c (ru Y' C' hC')) := by
    intro Y C hC Y' C' hC' hC''
    rw [← hc]
    congr 1
    exact Subtype.ext (radGL_mul σ H Y Y' C C').symm
  /- (1) The centre. -/
  set F : Matrix (Fin m) (Fin m) K → Matrix (Fin n) (Fin n) K :=
    fun A => if h : Aᵀ = -A then c (ru 0 A (alt_valid h)) else 0 with hFdef
  have hFv : ∀ A (hA : Aᵀ = -A), F A = c (ru 0 A (alt_valid hA)) := fun A hA => by
    simp only [hFdef]
    split_ifs
    rfl
  have hFadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → F (A + A') =
      F A + radM σ (H.map φ₁) 0 (A.map φ₁) * F A' * (radM σ (H.map φ₂) 0 (A.map φ₂))ᵀ := by
    intro A A' hA hA'
    have hAA' : (A + A')ᵀ = -(A + A') := by rw [Matrix.transpose_add, hA, hA', neg_add]
    have hv := mul_valid hH (alt_valid (H := H) hA) (alt_valid (H := H) hA')
    have h := hmul 0 A (alt_valid hA) 0 A' (alt_valid hA') hv
    have he : ru (0 + 0) (A + A' - (0 : Matrix (Fin k) (Fin m) K)ᵀ * H *
        (0 : Matrix (Fin k) (Fin m) K)) hv = ru 0 (A + A') (alt_valid hAA') :=
      Subtype.ext (by simp [ru])
    rw [he, hρru 0 A (alt_valid hA), hmap0, hmap0] at h
    rw [hFv _ hAA', hFv _ hA, hFv _ hA', h]
  have hFlevi : ∀ g ∈ slG K m, ∀ A, Aᵀ = -A →
      F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
        leviM σ (twistHom p m r₁ g) * F A * (leviM σ (twistHom p m r₂ g))ᵀ := by
    intro g hg A hA
    have hgA : ((g : Matrix (Fin m) (Fin m) K) * A * ((g : Matrix (Fin m) (Fin m) K))ᵀ)ᵀ =
        -((g : Matrix (Fin m) (Fin m) K) * A * ((g : Matrix (Fin m) (Fin m) K))ᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have h := hconj g hg 0 A (alt_valid hA)
    have he : ru (0 * ((g : Matrix (Fin m) (Fin m) K))ᵀ)
        ((g : Matrix (Fin m) (Fin m) K) * A * ((g : Matrix (Fin m) (Fin m) K))ᵀ)
        (conj_valid _ (alt_valid (H := H) hA)) = ru 0 _ (alt_valid hgA) :=
      Subtype.ext (by simp [ru])
    rw [he, hρlv g hg] at h
    rw [hFv _ hgA, hFv _ hA, h]
  obtain ⟨κ, hκφ, hκ⟩ := centre_form σ hm5 hme h2 r₁ r₂ (H.map φ₁) (H.map φ₂) F hFadd hFlevi
  -- `κ = 0`, from `c(w) = 0` and `w = u(0, J) v(0, J) u(0, J)`
  have hκ0 : κ = 0 := by
    by_contra hκne
    have hφ : φ₂ = φ₁ := RingHom.ext fun s => (hκφ hκne s).symm
    set J₁ := J.map φ₁ with hJ₁
    have hJ₁t : J₁ᵀ = -J₁ := by
      rw [hJ₁, ← Matrix.transpose_map, hJt, Matrix.map_neg _ (map_neg φ₁)]
    have hJ₁2 : J₁ * J₁ = -1 := by
      rw [hJ₁, ← Matrix.map_mul, hJ2, Matrix.map_neg _ (map_neg φ₁),
        Matrix.map_one _ (map_zero φ₁) (map_one φ₁)]
    have hJv : Jᵀ + J + (0 : Matrix (Fin k) (Fin m) K)ᵀ * H * (0 : Matrix (Fin k) (Fin m) K) = 0 :=
      alt_valid hJt
    set x := ru 0 J hJv
    set y := ou 0 J hJv
    have hw : wΩ h2 hQ hH J hJt hJ2 = x * y * x := by
      apply Subtype.ext
      apply Units.ext
      change wM σ J = radM σ H 0 J * oradM σ H 0 J * radM σ H 0 J
      simp only [wM, radM, oradM, mk9_mul]
      simp [hJ2]
    -- `c(v(0, J)) = w · c(u(0, J))`
    have hJJJ : -(J * J * J) = J := by rw [hJ2, Matrix.neg_mul, Matrix.one_mul, neg_neg]
    have hy : y = wΩ h2 hQ hH J hJt hJ2 * ru 0 J hJv * (wΩ h2 hQ hH J hJt hJ2)⁻¹ := by
      apply Subtype.ext
      change oradGL σ H 0 J = wGL σ J hJ2 * radGL σ H 0 J * (wGL σ J hJ2)⁻¹
      rw [← wGL_conj_rad (H := H) J hJt hJ2 0 J, Matrix.zero_mul, hJJJ]
    have hcy : c y = pairRep Q p r₁ r₂ (wΩ h2 hQ hH J hJt hJ2) (c x) := by
      rw [hy, cocycle_conj hc hcw]
    have hcx : c x = mk9 σ (κ • J₁) 0 0 0 0 0 0 0 0 := by
      rw [← hFv J hJt, hκ J hJt]
    have e := hc (x * y) x
    have hρx : ∀ X, pairRep Q p r₁ r₂ x X = radM σ (H.map φ₁) (0 : Matrix (Fin k) (Fin m) K)
        (J.map φ₁) * X * (radM σ (H.map φ₂) 0 (J.map φ₂))ᵀ := fun X => by
      rw [hρru 0 J hJv, hmap0, hmap0]
    have hρy : ∀ X, pairRep Q p r₁ r₂ y X = oradM σ (H.map φ₁) (0 : Matrix (Fin k) (Fin m) K)
        (J.map φ₁) * X * (oradM σ (H.map φ₂) 0 (J.map φ₂))ᵀ := fun X => by
      rw [hρou 0 J hJv, hmap0, hmap0]
    rw [hc x y, ← hw, hcw, map_mul, mul_apply_eq_comp, hcy, hcx] at e
    simp only [hρw, hρx, hρy] at e
    simp only [hφ, ← hJ₁] at e
    have eEF := congrArg (blk σ .E .F) e
    simp only [blk_zero, blk_add, zsand, osand, wsand, blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ,
      blk_mk9_FE, blk_mk9_FF, blk_mk9_FZ, blk_mk9_ZE, blk_mk9_ZF, blk_mk9_ZZ, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add] at eEF
    simp only [hJ₁t, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      hJ₁2, Matrix.one_mul, neg_neg, smul_neg] at eEF
    have h00 := congrFun (congrFun eEF (⟨0, by omega⟩ : Fin m)) (⟨0, by omega⟩ : Fin m)
    simp at h00
    exact hκne h00
  have hcentre : ∀ A (hA : Aᵀ = -A), c (ru 0 A (alt_valid hA)) = 0 := by
    intro A hA
    rw [← hFv A hA, hκ A hA, hκ0, zero_smul, ← mk9_zero]
  /- (2) The rest of the radical. -/
  set C₀ : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun Y => -((2 : K)⁻¹ • (Yᵀ * H * Y)) with hC₀def
  have hC₀ : ∀ Y, (C₀ Y)ᵀ + C₀ Y + Yᵀ * H * Y = 0 := fun Y => half_valid h2 hH Y
  set χ : Matrix (Fin k) (Fin m) K → Matrix (Fin n) (Fin n) K :=
    fun Y => c (ru Y (C₀ Y) (hC₀ Y)) with hχdef
  have hred : ∀ Y C (hC : Cᵀ + C + Yᵀ * H * Y = 0), c (ru Y C hC) = χ Y := by
    intro Y C hC
    have hA : (C - C₀ Y)ᵀ = -(C - C₀ Y) := by
      rw [Matrix.transpose_sub, ← sub_eq_zero]
      have e : Cᵀ - (C₀ Y)ᵀ - -(C - C₀ Y) =
          (Cᵀ + C + Yᵀ * H * Y) - ((C₀ Y)ᵀ + C₀ Y + Yᵀ * H * Y) := by abel
      rw [e, hC, hC₀ Y, sub_zero]
    have hv := mul_valid hH (hC₀ Y) (alt_valid (H := H) hA)
    have h := hmul Y (C₀ Y) (hC₀ Y) 0 (C - C₀ Y) (alt_valid hA) hv
    have he : ru (Y + 0) (C₀ Y + (C - C₀ Y) - Yᵀ * H * (0 : Matrix (Fin k) (Fin m) K)) hv =
        ru Y C hC := Subtype.ext (by simp [ru])
    rw [he, hcentre _ hA, map_zero, add_zero] at h
    exact h
  have hχadd : ∀ Y Y', χ (Y + Y') = χ Y + radM σ (H.map φ₁) (Y.map φ₁) ((C₀ Y).map φ₁) *
      χ Y' * (radM σ (H.map φ₂) (Y.map φ₂) ((C₀ Y).map φ₂))ᵀ := by
    intro Y Y'
    have hv := mul_valid hH (hC₀ Y) (hC₀ Y')
    rw [← hρru Y (C₀ Y) (hC₀ Y)]
    exact (hred _ _ hv).symm.trans (hmul Y (C₀ Y) (hC₀ Y) Y' (C₀ Y') (hC₀ Y') hv)
  have hχlevi : ∀ g ∈ slG K m, ∀ Y, χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
      leviM σ (twistHom p m r₁ g) * χ Y * (leviM σ (twistHom p m r₂ g))ᵀ := by
    intro g hg Y
    rw [← hred _ _ (conj_valid (g : Matrix (Fin m) (Fin m) K) (hC₀ Y)),
      hconj g hg Y (C₀ Y) (hC₀ Y), hρlv g hg]
  have hχneg : ∀ Y, χ (-Y) =
      leviM σ (-1 : GL (Fin m) K) * χ Y * (leviM σ (-1 : GL (Fin m) K))ᵀ := by
    intro Y
    have e : χ (-Y) = χ (Y * ((-1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) := by
      congr 1
      simp [Units.val_neg]
    rw [e, hχlevi _ (neg_one_mem_slG hme), twist_neg_one, twist_neg_one]
  -- the commuting identities with the centre
  have hcomm : ∀ Y A (hA : Aᵀ = -A), χ Y =
      radM σ (H.map φ₁) 0 (A.map φ₁) * χ Y * (radM σ (H.map φ₂) 0 (A.map φ₂))ᵀ := by
    intro Y A hA
    have e1 := hc (ru Y (C₀ Y) (hC₀ Y)) (ru 0 A (alt_valid hA))
    have e2 := hc (ru 0 A (alt_valid hA)) (ru Y (C₀ Y) (hC₀ Y))
    have hzc : ru Y (C₀ Y) (hC₀ Y) * ru 0 A (alt_valid hA) =
        ru 0 A (alt_valid hA) * ru Y (C₀ Y) (hC₀ Y) := by
      apply Subtype.ext
      change radGL σ H Y (C₀ Y) * radGL σ H 0 A = radGL σ H 0 A * radGL σ H Y (C₀ Y)
      rw [radGL_mul, radGL_mul]
      congr 1 <;> simp [add_comm]
    rw [hzc, e2, hcentre A hA, map_zero, add_zero, zero_add, hρru 0 A (alt_valid hA), hmap0,
      hmap0] at e1
    exact e1.symm
  have hshape : ∀ Y, blk σ .F .F (χ Y) = 0 ∧ blk σ .F .Z (χ Y) = 0 ∧ blk σ .Z .F (χ Y) = 0 := by
    intro Y
    have hz : ∀ a b : Fin m, ∀ B₁ B₂ : Blk, blk σ B₁ B₂ (χ Y) = blk σ B₁ B₂
        (radM σ (H.map φ₁) 0 (altE a b) * χ Y * (radM σ (H.map φ₂) 0 (altE a b))ᵀ) := by
      intro a b B₁ B₂
      have := hcomm Y (altE a b) (altE_transpose a b)
      rw [altE_map, altE_map] at this
      rw [← this]
    simp only [zsand] at hz
    refine ⟨altE_mul_eq_zero hm2 _ fun a b _ => ?_, altE_mul_eq_zero hm2 _ fun a b _ => ?_, ?_⟩
    · have := hz a b .E .F
      rw [blk_mk9_EF] at this
      exact left_eq_add.mp this
    · have := hz a b .E .Z
      rw [blk_mk9_EZ] at this
      exact left_eq_add.mp this
    · have h0 : (blk σ .Z .F (χ Y))ᵀ = 0 := altE_mul_eq_zero hm2 _ fun a b _ => by
        have := hz a b .Z .E
        rw [blk_mk9_ZE] at this
        have h1 := congrArg Matrix.transpose (left_eq_add.mp this)
        rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h1
      rw [← Matrix.transpose_transpose (blk σ .Z .F (χ Y)), h0, Matrix.transpose_zero]
  have hHφ : IsUnit (H.map φ₁).det := by
    have := RingHom.map_det φ₁ H
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]; exact hHu.map φ₁
  obtain ⟨DZ, hDZ⟩ := chi_form σ hm3 h2 r₁ r₂ (H.map φ₁) (H.map φ₂) hHφ
    (fun Y => (C₀ Y).map φ₁) (fun Y => (C₀ Y).map φ₂) χ hshape hχadd hχneg hχlevi
  refine ⟨mk9 σ 0 0 0 0 0 0 0 0 DZ, ?_, ?_, ?_⟩
  · rintro l ⟨g, hg, hgl⟩
    have hl : l = lv g hg := Subtype.ext hgl.symm
    rw [hl, hρlv g hg, levi_sandwich]
    simp
  · rw [hρw, wsand]
    simp
  · rintro u ⟨Y, C, hC, hu⟩
    have hu' : u = ru Y C hC := Subtype.ext hu
    rw [hu', hred Y C hC, hρru Y C hC, hDZ Y (C.map φ₁) (C.map φ₂)]

end Pair

end GroupIso.Classical.P6Orth
