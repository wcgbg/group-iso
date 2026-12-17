import GroupIso.Classical.OddWhole.OrthHom
import GroupIso.Classical.OddWhole.OrthGen

/-!
# Orthogonal factors: the radical step for the basic modules

`std_radical_nat` (`family:odd-whole-hom`: "For a natural coefficient the same equations leave
`X^{[i]} v₀`, the coboundary of a vector `v₀ ∈ Z^{[i]}`"), following `family:odd-whole-hom`: the central
element `t = diag(-1, -1, 1)` of the Levi fixes the centre `u(0, B)` of the radical and sends
`u(Y, C)` to `u(-Y, C)`; so the cocycle on the centre takes values in `Z`, where it is an additive
Levi-invariant function of the alternating matrix, hence zero (`alt_invariant_zero`); on
`u(Y, -½YᵀHY)` its `E^∨`-part is an additive equivariant map to the dual, hence zero (`hom_dual`),
the `Z`-part is then zero by the central sign, and the `E`-part is `Yᵀ κ` by natural intertwiner
matching (`hom_nat`), the coboundary of the vector `(0, 0, H⁻¹ κ)` supported on `Z`. Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

/-- A cocycle vanishing at `l` is equivariant under conjugation by `l`. -/
theorem cocycle_conj {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
    {ρ : Representation k G W} {c : G → W} (hc : AffCocycle ρ c) {l : G} (hl : c l = 0) (x : G) :
    c (l * x * l⁻¹) = ρ l (c x) := by
  have hinv : c l⁻¹ = 0 := by
    have h := hc l⁻¹ l
    rw [inv_mul_cancel, hl, map_zero, add_zero] at h
    have h1 : c 1 = 0 := by
      have h' := hc 1 1
      rw [mul_one, map_one] at h'
      change c 1 = c 1 + c 1 at h'
      have : c 1 + c 1 = c 1 + 0 := by rw [← h', add_zero]
      exact add_left_cancel this
    rw [h1] at h
    exact h.symm
  rw [hc, hinv, map_zero, add_zero, hc, hl, zero_add]

section Twist

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m k n : ℕ}
  (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n) (H : Matrix (Fin k) (Fin k) K)

theorem twist_radGL (r : ℕ) (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K) :
    ((twistHom p n r (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      radM σ (H.map (iterateFrobenius K p r)) (Y.map (iterateFrobenius K p r))
        (C.map (iterateFrobenius K p r)) := by
  change (radM σ H Y C).map (iterateFrobenius K p r) = _
  rw [radM, radM, mk9_map]
  congr 1
  all_goals first
    | exact Matrix.map_zero _ (map_zero _)
    | exact Matrix.map_one _ (map_zero _) (map_one _)
    | (rw [Matrix.map_mul, Matrix.transpose_map])
    | (exact Matrix.map_neg _ (fun a => map_neg _ a) _)

theorem twist_wGL (r : ℕ) (J : Matrix (Fin m) (Fin m) K) (hJ2 : J * J = -1) :
    ((twistHom p n r (wGL σ J hJ2) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      wM σ (J.map (iterateFrobenius K p r)) := by
  change (wM σ J).map (iterateFrobenius K p r) = _
  rw [wM, wM, mk9_map]
  congr 1
  all_goals first
    | exact Matrix.map_zero _ (map_zero _)
    | exact Matrix.map_one _ (map_zero _) (map_one _)

theorem twist_neg_one (r : ℕ) : twistHom p m r (-1 : GL (Fin m) K) = -1 := by
  apply Units.ext
  change (-(1 : Matrix (Fin m) (Fin m) K)).map (iterateFrobenius K p r) = -(1 : Matrix (Fin m) (Fin m) K)
  rw [Matrix.map_neg _ (fun a => map_neg _ a), Matrix.map_one _ (map_zero _) (map_one _)]

end Twist

section Rad

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {m k n : ℕ}
  {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n} {H : Matrix (Fin k) (Fin k) K}
  {Q : QuadraticForm K (Fin n → K)}

omit [Fintype K] in
theorem conj_valid (g : Matrix (Fin m) (Fin m) K) {Y : Matrix (Fin k) (Fin m) K}
    {C : Matrix (Fin m) (Fin m) K} (hC : Cᵀ + C + Yᵀ * H * Y = 0) :
    (g * C * gᵀ)ᵀ + g * C * gᵀ + (Y * gᵀ)ᵀ * H * (Y * gᵀ) = 0 := by
  have : (g * C * gᵀ)ᵀ + g * C * gᵀ + (Y * gᵀ)ᵀ * H * (Y * gᵀ) = g * (Cᵀ + C + Yᵀ * H * Y) * gᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  rw [this, hC, Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype K] in
theorem half_valid (h2 : (2 : K) ≠ 0) (hH : Hᵀ = H) (Y : Matrix (Fin k) (Fin m) K) :
    (-((2 : K)⁻¹ • (Yᵀ * H * Y)))ᵀ + -((2 : K)⁻¹ • (Yᵀ * H * Y)) + Yᵀ * H * Y = 0 := by
  have hYt : (Yᵀ * H * Y)ᵀ = Yᵀ * H * Y := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH,
      Matrix.mul_assoc]
  rw [Matrix.transpose_neg, Matrix.transpose_smul, hYt, ← neg_add, ← add_smul, ← two_mul,
    mul_inv_cancel₀ h2, one_smul, neg_add_cancel]

omit [Fintype K] in
theorem mul_valid (hH : Hᵀ = H) {Y Y' : Matrix (Fin k) (Fin m) K} {C C' : Matrix (Fin m) (Fin m) K}
    (hC : Cᵀ + C + Yᵀ * H * Y = 0) (hC' : C'ᵀ + C' + Y'ᵀ * H * Y' = 0) :
    (C + C' - Yᵀ * H * Y')ᵀ + (C + C' - Yᵀ * H * Y') + (Y + Y')ᵀ * H * (Y + Y') = 0 := by
  have e : (C + C' - Yᵀ * H * Y')ᵀ + (C + C' - Yᵀ * H * Y') + (Y + Y')ᵀ * H * (Y + Y') =
      (Cᵀ + C + Yᵀ * H * Y) + (C'ᵀ + C' + Y'ᵀ * H * Y') := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul, hH,
      Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [e, hC, hC', add_zero]

omit [Fintype K] in
theorem vecMulVec_mulVec_right (x : Fin k → K) (g : Matrix (Fin m) (Fin m) K) (y : Fin m → K) :
    vecMulVec x (g *ᵥ y) = vecMulVec x y * gᵀ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

omit [Fintype K] in
theorem eq_sum_rows (Y : Matrix (Fin k) (Fin m) K) :
    Y = ∑ l, vecMulVec (Pi.single l 1) (Y l) := by
  ext i j
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

omit [Fintype K] in
theorem alt_valid {A : Matrix (Fin m) (Fin m) K} (hA : Aᵀ = -A) :
    Aᵀ + A + (0 : Matrix (Fin k) (Fin m) K)ᵀ * H * (0 : Matrix (Fin k) (Fin m) K) = 0 := by
  simp [hA]

omit [Fintype K] in
/-- **Step R for the basic modules** (`family:odd-whole-hom`: "For a natural coefficient the same
equations leave `X^{[i]} v₀`, the coboundary of a vector `v₀ ∈ Z^{[i]}`"; the equations are those
of `family:odd-whole-hom`). A cocycle of `V^{[r]}` vanishing on the Levi `ℓ(SL_m(K))` is, on the
radical, the coboundary of a vector supported on `Z`, which is fixed by the Levi and by `w`. -/
theorem std_radical_nat (hm : 32 ≤ m) (hme : Even m) (h2 : (2 : K) ≠ 0)
    (hQ : polarMat Q = stdB σ H) (hH : Hᵀ = H) (hHu : IsUnit H.det)
    (J : Matrix (Fin m) (Fin m) K) (hJt : Jᵀ = -J) (hJ2 : J * J = -1) (r : ℕ)
    (c : (ClForm.orthogonal Q).derived → (Fin n → K))
    (hc : AffCocycle (natRep Q p r) c) (hcL : ∀ l ∈ leviSub σ Q, c l = 0) :
    ∃ D, (∀ l ∈ leviSub σ Q, natRep Q p r l D = D) ∧
      natRep Q p r (wΩ h2 hQ hH J hJt hJ2) D = D ∧
      ∀ u ∈ radSet σ H Q, c u = natRep Q p r u D - D := by
  set φ := iterateFrobenius K p r
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  -- the elements
  let ru : (Y : Matrix (Fin k) (Fin m) K) → (C : Matrix (Fin m) (Fin m) K) →
      Cᵀ + C + Yᵀ * H * Y = 0 → (ClForm.orthogonal Q).derived :=
    fun Y C hC => ⟨radGL σ H Y C, radGL_mem_omegaG h2 hQ hH hC⟩
  let lv : (g : GL (Fin m) K) → g ∈ slG K m → (ClForm.orthogonal Q).derived :=
    fun g hg => ⟨leviGL σ g, leviGL_mem_omegaG h2 hQ hm2 hg⟩
  have hclv : ∀ g hg, c (lv g hg) = 0 := fun g hg => hcL _ ⟨g, hg, rfl⟩
  have hρlv : ∀ g hg v, natRep Q p r (lv g hg) v = leviM σ (twistHom p m r g) *ᵥ v := by
    intro g hg v
    rw [natRep_apply]
    change ((twistHom p n r (leviGL σ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v = _
    rw [twist_leviGL, leviGL_coe]
  have hρru : ∀ Y C hC v, natRep Q p r (ru Y C hC) v =
      radM σ (H.map φ) (Y.map φ) (C.map φ) *ᵥ v := by
    intro Y C hC v
    rw [natRep_apply]
    change ((twistHom p n r (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v = _
    rw [twist_radGL]
  -- conjugation by the Levi
  have hconj : ∀ (g : GL (Fin m) K) (hg : g ∈ slG K m) (Y : Matrix (Fin k) (Fin m) K)
      (C : Matrix (Fin m) (Fin m) K) (hC : Cᵀ + C + Yᵀ * H * Y = 0),
      c (ru (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ)
      ((g : Matrix (Fin m) (Fin m) K) * C * (g : Matrix (Fin m) (Fin m) K)ᵀ)
        (conj_valid _ hC)) = leviM σ (twistHom p m r g) *ᵥ c (ru Y C hC) := by
    intro g hg Y C hC
    rw [← hρlv g hg, ← cocycle_conj hc (hclv g hg)]
    congr 1
    exact Subtype.ext (levi_conj_rad σ H g Y C).symm
  -- products
  have hmul : ∀ (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K)
      (hC : Cᵀ + C + Yᵀ * H * Y = 0) (Y' : Matrix (Fin k) (Fin m) K)
      (C' : Matrix (Fin m) (Fin m) K) (hC' : C'ᵀ + C' + Y'ᵀ * H * Y' = 0)
      (hC'' : (C + C' - Yᵀ * H * Y')ᵀ + (C + C' - Yᵀ * H * Y') + (Y + Y')ᵀ * H * (Y + Y') = 0),
      c (ru (Y + Y') (C + C' - Yᵀ * H * Y') hC'') =
      c (ru Y C hC) + radM σ (H.map φ) (Y.map φ) (C.map φ) *ᵥ c (ru Y' C' hC') := by
    intro Y C hC Y' C' hC' hC''
    rw [← hρru Y C hC, ← hc]
    congr 1
    exact Subtype.ext (radGL_mul σ H Y Y' C C').symm
  -- the central element `t = ℓ(-1)`
  have ht : (-1 : GL (Fin m) K) ∈ slG K m := neg_one_mem_slG hme
  have htwist : twistHom p m r (-1 : GL (Fin m) K) = -1 := twist_neg_one r
  have hleviM1 : ∀ v : Fin n → K, leviM σ (-1 : GL (Fin m) K) *ᵥ v =
      mk3 σ (-vblk σ .E v) (-vblk σ .F v) (vblk σ .Z v) := by
    intro v
    rw [levi_mulVec]
    simp [Matrix.neg_mulVec]
  have hcentral : ∀ (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K)
      (hC : Cᵀ + C + Yᵀ * H * Y = 0), c (ru (-Y) C (by simpa using hC)) =
      mk3 σ (-vblk σ .E (c (ru Y C hC))) (-vblk σ .F (c (ru Y C hC))) (vblk σ .Z (c (ru Y C hC))) := by
    intro Y C hC
    have := hconj (-1) ht Y C hC
    rw [htwist, hleviM1] at this
    rw [← this]
    congr 2
    · simp [Units.val_neg]
    · simp [Units.val_neg]
    · simpa using hC
  -- Step (a): the centre `u(0, A)`
  have hEF0 : ∀ (A : Matrix (Fin m) (Fin m) K) (hA : Aᵀ = -A),
      c (ru 0 A (alt_valid hA)) = mk3 σ 0 0 (vblk σ .Z (c (ru 0 A (alt_valid hA)))) := by
    intro A hA
    have h := hcentral 0 A (alt_valid hA)
    have he : ru (-0) A (by simpa using alt_valid (H := H) hA) = ru 0 A (alt_valid hA) :=
      Subtype.ext (by simp [ru])
    rw [he] at h
    conv_lhs => rw [eq_mk3 σ (c (ru 0 A (alt_valid hA)))]
    rw [mk3_inj]
    have h' := (mk3_inj.1 ((eq_mk3 σ _).symm.trans h))
    refine ⟨?_, ?_, rfl⟩
    · have := h'.1
      have h22 : (2 : K) • vblk σ .E (c (ru 0 A (alt_valid hA))) = 0 := by
        rw [two_smul]; nth_rewrite 2 [this]; exact add_neg_cancel _
      exact (smul_eq_zero.1 h22).resolve_left h2
    · have := h'.2.1
      have h22 : (2 : K) • vblk σ .F (c (ru 0 A (alt_valid hA))) = 0 := by
        rw [two_smul]; nth_rewrite 2 [this]; exact add_neg_cancel _
      exact (smul_eq_zero.1 h22).resolve_left h2
  -- Step (a'): the centre acts by zero
  have hcentre : ∀ (A : Matrix (Fin m) (Fin m) K) (hA : Aᵀ = -A), c (ru 0 A (alt_valid hA)) = 0 := by
    classical
    set ζ : Matrix (Fin m) (Fin m) K → (Fin k → K) := fun A =>
      if h : Aᵀ = -A then vblk σ .Z (c (ru 0 A (alt_valid h))) else 0 with hζ
    have hζv : ∀ A (hA : Aᵀ = -A), ζ A = vblk σ .Z (c (ru 0 A (alt_valid hA))) :=
      fun A hA => by
        simp only [hζ]
        split_ifs
        rfl
    have hadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → ζ (A + A') = ζ A + ζ A' := by
      intro A A' hA hA'
      have hAA' : (A + A')ᵀ = -(A + A') := by rw [Matrix.transpose_add, hA, hA', neg_add]
      have hv := mul_valid hH (alt_valid (H := H) hA) (alt_valid (H := H) hA')
      have h := hmul 0 A (alt_valid hA) 0 A' (alt_valid hA') hv
      have he : ru (0 + 0) (A + A' - (0 : Matrix (Fin k) (Fin m) K)ᵀ * H *
          (0 : Matrix (Fin k) (Fin m) K)) hv = ru 0 (A + A') (alt_valid hAA') :=
        Subtype.ext (by simp [ru])
      rw [he, hEF0 A' hA', radM_mk3] at h
      rw [hζv _ hAA', hζv _ hA, hζv _ hA', h]
      simp
    have hinv : ∀ g ∈ slG K m, ∀ A, Aᵀ = -A →
        ζ ((g : Matrix (Fin m) (Fin m) K) * A * ((g : Matrix (Fin m) (Fin m) K))ᵀ) = ζ A := by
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
      rw [he, hEF0 A hA, levi_mulVec] at h
      rw [hζv _ hgA, hζv _ hA, h]
      simp only [vblk_mk3_Z]
    have hz := alt_invariant_zero hm3 h2 ζ hadd hinv
    intro A hA
    rw [hEF0 A hA, ← hζv A hA, hz A hA]
    refine vec_ext σ fun B => ?_
    cases B <;> simp
  -- Step (b): reduction to `C₀(Y) = -½ YᵀHY`
  set C₀ : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun Y => -((2 : K)⁻¹ • (Yᵀ * H * Y)) with hC₀def
  have hC₀ : ∀ Y, (C₀ Y)ᵀ + C₀ Y + Yᵀ * H * Y = 0 := fun Y => half_valid h2 hH Y
  set χ : Matrix (Fin k) (Fin m) K → (Fin n → K) := fun Y => c (ru Y (C₀ Y) (hC₀ Y)) with hχdef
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
    rw [he, hcentre _ hA, Matrix.mulVec_zero, add_zero] at h
    exact h
  have hχ0 : χ 0 = 0 := by
    have hA : (C₀ 0)ᵀ = -(C₀ 0) := by simp [hC₀def]
    exact (hred 0 (C₀ 0) (alt_valid hA)).symm.trans (hcentre (C₀ 0) hA)
  -- the central sign, the product rule and the Levi action on `χ`
  have hχneg : ∀ Y, χ (-Y) = mk3 σ (-vblk σ .E (χ Y)) (-vblk σ .F (χ Y)) (vblk σ .Z (χ Y)) := by
    intro Y
    exact (hred (-Y) (C₀ Y) (by simpa using hC₀ Y)).symm.trans (hcentral Y (C₀ Y) (hC₀ Y))
  have hχmul : ∀ Y Y', χ (Y + Y') = χ Y + radM σ (H.map φ) (Y.map φ) ((C₀ Y).map φ) *ᵥ χ Y' := by
    intro Y Y'
    have hv := mul_valid hH (hC₀ Y) (hC₀ Y')
    exact (hred _ _ hv).symm.trans (hmul Y (C₀ Y) (hC₀ Y) Y' (C₀ Y') (hC₀ Y') hv)
  have hχlevi : ∀ (g : GL (Fin m) K), g ∈ slG K m → ∀ Y,
      χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) = leviM σ (twistHom p m r g) *ᵥ χ Y := by
    intro g hg Y
    exact (hred _ _ (conj_valid _ (hC₀ Y))).symm.trans (hconj g hg Y (C₀ Y) (hC₀ Y))
  -- Step (c): the `E^∨`-part vanishes (dual targets)
  have hF_add : ∀ Y Y', vblk σ .F (χ (Y + Y')) = vblk σ .F (χ Y) + vblk σ .F (χ Y') := by
    intro Y Y'
    rw [hχmul, vblk_add, eq_mk3 σ (χ Y'), radM_mk3, vblk_mk3_F, vblk_mk3_F]
  have hF0 : vblk σ .F (χ 0) = 0 := by rw [hχ0]; rfl
  have hF_zero : ∀ Y, vblk σ .F (χ Y) = 0 := by
    have hrow : ∀ l : Fin k, ∀ y : Fin m → K, vblk σ .F (χ (vecMulVec (Pi.single l 1) y)) = 0 := by
      intro l
      refine hom_dual hm3 r (fun y => vblk σ .F (χ (vecMulVec (Pi.single l 1) y))) ?_ ?_
      · intro y y'
        rw [vecMulVec_add, hF_add]
      · intro g hg y
        rw [vecMulVec_mulVec_right, hχlevi g hg, levi_mulVec, vblk_mk3_F]
    intro Y
    rw [eq_sum_rows Y]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simpa using hF0
    | insert l s hl ih => rw [Finset.sum_insert hl, hF_add, hrow, ih, add_zero]
  -- Step (d): the `Z`-part vanishes (central sign)
  have hZ_zero : ∀ Y, vblk σ .Z (χ Y) = 0 := by
    intro Y
    have h := hχmul Y (-Y)
    rw [add_neg_cancel, hχ0, hχneg, radM_mk3, hF_zero] at h
    have hz := congrArg (vblk σ .Z) h
    rw [vblk_zero, vblk_add, vblk_mk3_Z] at hz
    simp only [neg_zero, Matrix.mulVec_zero, zero_add] at hz
    have h22 : (2 : K) • vblk σ .Z (χ Y) = 0 := by rw [two_smul]; exact hz.symm
    exact (smul_eq_zero.1 h22).resolve_left h2
  have hχE : ∀ Y, χ Y = mk3 σ (vblk σ .E (χ Y)) 0 0 := by
    intro Y
    conv_lhs => rw [eq_mk3 σ (χ Y)]
    rw [hF_zero, hZ_zero]
  -- Step (e): natural intertwiner matching for the `E`-part
  have hE_add : ∀ Y Y', vblk σ .E (χ (Y + Y')) = vblk σ .E (χ Y) + vblk σ .E (χ Y') := by
    intro Y Y'
    rw [hχmul, vblk_add, hχE Y', radM_mk3, vblk_mk3_E, vblk_mk3_E]
    simp
  have hE0 : vblk σ .E (χ 0) = 0 := by rw [hχ0]; rfl
  have hrowE : ∀ l : Fin k, ∃ κ : K, ∀ y : Fin m → K,
      vblk σ .E (χ (vecMulVec (Pi.single l 1) y)) = κ • fun j => φ (y j) := by
    intro l
    refine hom_nat hm3 r (fun y => vblk σ .E (χ (vecMulVec (Pi.single l 1) y))) ?_ ?_
    · intro y y'
      rw [vecMulVec_add, hE_add]
    · intro g hg y
      rw [vecMulVec_mulVec_right, hχlevi g hg, levi_mulVec, vblk_mk3_E]
  choose κ hκ using hrowE
  have hE_formula : ∀ Y, vblk σ .E (χ Y) = (Y.map φ)ᵀ *ᵥ κ := by
    intro Y
    have hsum : ∀ s : Finset (Fin k), vblk σ .E (χ (∑ l ∈ s, vecMulVec (Pi.single l 1) (Y l))) =
        ∑ l ∈ s, κ l • fun j => φ (Y l j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hE0
      | insert l s hl ih => rw [Finset.sum_insert hl, hE_add, hκ, ih, Finset.sum_insert hl]
    conv_lhs => rw [eq_sum_rows Y]
    rw [hsum]
    funext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  -- Step (f): the coboundary of `(0, 0, (H^{[r]})⁻¹ κ)`
  have hHφ : IsUnit (H.map φ).det := by
    have := RingHom.map_det φ H
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]; exact hHu.map φ
  set d : Fin k → K := (H.map φ)⁻¹ *ᵥ κ with hd
  refine ⟨mk3 σ 0 0 d, ?_, ?_, ?_⟩
  · rintro l ⟨g, hg, hgl⟩
    have hl : l = lv g hg := Subtype.ext hgl.symm
    rw [hl, hρlv g hg, levi_mulVec]
    simp
  · rw [natRep_apply]
    change ((twistHom p n r (wGL σ J hJ2) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ _ = _
    rw [twist_wGL, wM, mk9_mulVec]
    simp
  · rintro u ⟨Y, C, hC, hu⟩
    have hu' : u = ru Y C hC := Subtype.ext hu
    rw [hu', hred Y C hC, hχE, hE_formula, hρru Y C hC, radM_mk3, mk3_sub, mk3_inj]
    refine ⟨?_, by simp, by simp⟩
    simp only [Matrix.mulVec_zero, add_zero, zero_add, sub_zero, hd]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHφ, Matrix.mul_one]

end Rad

end GroupIso.Classical.P6Orth
