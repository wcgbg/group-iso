import GroupIso.Classical.CharTwo.OrthH1.Radical

/-!
# `family:orthogonal-h1` in characteristic two: vanishing on the parabolic

The cohomological core of `GroupIso.Classical.omegaStab_h1_split` and `omegaStab_h1_nonsplit`
(`family:orthogonal-h1`), for an abstract subgroup `P ≤ GL(n, K)` in block coordinates
`V = E ⊕ E^* ⊕ Z` with the structure of the parabolic (`ParabolicData`): it contains the radical
elements `u(Y, C)` (`RadOK`), its Levi part `{g : ℓ(g) ∈ P}` contains `SL_m(K)`, and every element
is `ℓ(g) u(Y, C)`. Then `H^1(P, V^{[r₁]} ⊗ V^{[r₂]}) = 0` (`core_pair`) and `H^1(P, V^{[r]}) = 0`
(`core_nat`), given `family:finite-gl` (i) for the Levi part.

The order of normalizations is the paper's: normalize on the Levi (`levi_pair_coboundary`), then on
the centre `{u(0, B)}` of the radical by the first-half projector (`centre_form2`; `family:first-cohomology-characteristic-two`, `family:orthogonal-h1`), then on the rest of the radical by a matrix supported on `Z ⊗ Z`
(`chi_form2`; `family:orthogonal-h1`); the normalized cocycle vanishes on the Levi part and on the
radical, hence on `P`. In the nonsplit type the paper also uses the torus `T₀` (`family:orthogonal-h1`); here `P` is the kernel of the action on `Z`, of odd index in the parabolic, so the
torus is not needed (see `OrthH1/Index.lean`). Characteristic-free; all proved.
-/

namespace GroupIso.Classical.P6bC2OrthH1

open Matrix GroupIso.Classical GroupIso.Classical.P6Orth

section Core

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)
  (qZ : QuadraticForm K (Fin k → K)) (H : Matrix (Fin k) (Fin k) K)

/-- The structure of the parabolic in block coordinates: `q_Z` has polar Gram matrix `H`
(symmetric, invertible); `P` contains the radical elements `u(Y, C)`; the Levi part
`{g : ℓ(g) ∈ P}` contains `SL_m(K)`; and every element of `P` is `ℓ(g) u(Y, C)`. -/
structure ParabolicData (P : Subgroup (GL (Fin n) K)) : Prop where
  hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y
  hHt : Hᵀ = H
  hHu : IsUnit H.det
  rad : ∀ Y C, RadOK qZ Y C → radGL σ H Y C ∈ P
  dec : ∀ g ∈ P, ∃ A Y C, leviGL σ A ∈ P ∧ RadOK qZ Y C ∧ g = leviGL σ A * radGL σ H Y C
  sl : slG K m ≤ P.comap (leviGL σ)

end Core

section CorePair

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {m k n : ℕ}
  {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n} {qZ : QuadraticForm K (Fin k → K)}
  {H : Matrix (Fin k) (Fin k) K}

omit [Fintype K] in
theorem twist_eq_of_frob {r₁ r₂ : ℕ}
    (h : ∀ s, iterateFrobenius K p r₁ s = iterateFrobenius K p r₂ s) (g : GL (Fin m) K) :
    twistHom p m r₁ g = twistHom p m r₂ g := by
  apply Units.ext
  change (g : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r₁) =
    (g : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r₂)
  ext i j
  exact h _

/-- **Vanishing on the parabolic, two-sided modules** (`family:orthogonal-h1`, `family:first-cohomology-characteristic-two`). -/
theorem core_pair (hm : 5 ≤ m) {P : Subgroup (GL (Fin n) K)} (hP : ParabolicData σ qZ H P)
    (hgl : ∀ c : Component, c.length ≤ 2 →
      H1Zero ((glTensorRep (K := K) (F := K) p m [c]).comp (P.comap (leviGL σ)).subtype))
    (r₁ r₂ : ℕ) :
    H1Zero ((Cited.matPairRep (twistHom p n r₁) (twistHom p n r₂)).comp P.subtype) := by
  classical
  set G := P.comap (leviGL σ) with hG
  obtain ⟨hpairG, hnatG, htrivG⟩ := gl_tensor_h1 G hgl
  set ρ := (Cited.matPairRep (twistHom p n r₁) (twistHom p n r₂)).comp P.subtype with hρdef
  set φ₁ := iterateFrobenius K p r₁ with hφ₁
  set φ₂ := iterateFrobenius K p r₂ with hφ₂
  have hm2 : 2 ≤ m := by omega
  have hρ : ∀ (g : P) X, ρ g X = ((twistHom p n r₁ (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * X *
        ((twistHom p n r₂ (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ :=
    fun _ _ => rfl
  -- the elements
  let lv : G → P := fun A => ⟨leviGL σ A, A.2⟩
  let ru : (Y : Matrix (Fin k) (Fin m) K) → (C : Matrix (Fin m) (Fin m) K) → RadOK qZ Y C → P :=
    fun Y C h => ⟨radGL σ H Y C, hP.rad Y C h⟩
  have hρlv : ∀ (A : G) X, ρ (lv A) X = leviM σ (twistHom p m r₁ (A : GL (Fin m) K)) * X *
      (leviM σ (twistHom p m r₂ (A : GL (Fin m) K)))ᵀ := by
    intro A X
    rw [hρ]
    change ((twistHom p n r₁ (leviGL σ (A : GL (Fin m) K)) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * X * ((twistHom p n r₂ (leviGL σ (A : GL (Fin m) K)) :
        GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [twist_leviGL, twist_leviGL, leviGL_coe, leviGL_coe]
  have hρru : ∀ Y C h X, ρ (ru Y C h) X =
      radM σ (H.map φ₁) (Y.map φ₁) (C.map φ₁) * X *
        (radM σ (H.map φ₂) (Y.map φ₂) (C.map φ₂))ᵀ := by
    intro Y C h X
    rw [hρ]
    change ((twistHom p n r₁ (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((twistHom p n r₂ (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [twist_radGL, twist_radGL]
  have hmap0 : ∀ φ : K →+* K, (0 : Matrix (Fin k) (Fin m) K).map φ = 0 :=
    fun φ => Matrix.map_zero _ (map_zero φ)
  rw [h1Zero_iff]
  intro c hc
  /- Step L: the Levi. -/
  have hcL : ∀ A B : G, c (lv (A * B)) = c (lv A) +
      leviM σ (twistHom p m r₁ (A : GL (Fin m) K)) * c (lv B) *
        (leviM σ (twistHom p m r₂ (A : GL (Fin m) K)))ᵀ := by
    intro A B
    have h := hc (lv A) (lv B)
    have hmul : lv A * lv B = lv (A * B) := Subtype.ext (by simp [lv])
    rw [hmul, hρlv] at h
    exact h
  obtain ⟨b₀, hb₀⟩ := levi_pair_coboundary σ G hpairG hnatG htrivG r₁ r₂ (fun A => c (lv A)) hcL
  set c₁ : P → Matrix (Fin n) (Fin n) K := fun g => c g - (ρ g b₀ - b₀) with hc₁def
  have hc₁ : AffCocycle ρ c₁ := affCocycle_sub_coboundary hc b₀
  have hc₁L : ∀ A, c₁ (lv A) = 0 := by
    intro A
    simp only [hc₁def, hρlv]
    rw [hb₀ A, sub_self]
  /- conjugation by the Levi and products of radical elements -/
  have hconj : ∀ (A : G) Y C (h : RadOK qZ Y C),
      c₁ (ru (Y * ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ)
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * C *
          ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) (radOK_conj h _)) =
        ρ (lv A) (c₁ (ru Y C h)) := by
    intro A Y C h
    rw [← cocycle_conj hc₁ (hc₁L A)]
    congr 1
    exact Subtype.ext (levi_conj_rad σ H _ Y C).symm
  have hmul : ∀ Y C (h : RadOK qZ Y C) Y' C' (h' : RadOK qZ Y' C'),
      c₁ (ru (Y + Y') (C + C' - Yᵀ * H * Y') (radOK_mul hP.hqZ h h')) =
        c₁ (ru Y C h) + ρ (ru Y C h) (c₁ (ru Y' C' h')) := by
    intro Y C h Y' C' h'
    rw [← hc₁]
    congr 1
    exact Subtype.ext (radGL_mul σ H Y Y' C C').symm
  /- Step C: the centre. -/
  have hz : ∀ B, IsAlt B → RadOK qZ (0 : Matrix (Fin k) (Fin m) K) B :=
    fun B hB => (radOK_zero_iff qZ B).2 hB
  set F : Matrix (Fin m) (Fin m) K → Matrix (Fin n) (Fin n) K :=
    fun B => if hB : IsAlt B then c₁ (ru 0 B (hz B hB)) else 0 with hFdef
  have hFv : ∀ B (hB : IsAlt B), F B = c₁ (ru 0 B (hz B hB)) := fun B hB => by
    simp only [hFdef, dite_eq_left hB]
  have hFadd : ∀ A A', IsAlt A → IsAlt A' → F (A + A') =
      F A + radM σ (H.map φ₁) 0 (A.map φ₁) * F A' * (radM σ (H.map φ₂) 0 (A.map φ₂))ᵀ := by
    intro A A' hA hA'
    have h := hmul 0 A (hz A hA) 0 A' (hz A' hA')
    have he : ru (0 + 0) (A + A' - (0 : Matrix (Fin k) (Fin m) K)ᵀ * H *
        (0 : Matrix (Fin k) (Fin m) K)) (radOK_mul hP.hqZ (hz A hA) (hz A' hA')) =
          ru 0 (A + A') (hz _ (hA.add hA')) := Subtype.ext (by simp [ru])
    rw [he, hρru 0 A (hz A hA), hmap0, hmap0] at h
    rw [hFv _ (hA.add hA'), hFv _ hA, hFv _ hA', h]
  have hFlevi : ∀ g ∈ slG K m, ∀ A, IsAlt A →
      F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
        leviM σ (twistHom p m r₁ g) * F A * (leviM σ (twistHom p m r₂ g))ᵀ := by
    intro g hg A hA
    have h := hconj ⟨g, hP.sl hg⟩ 0 A (hz A hA)
    rw [hρlv] at h
    rw [hFv _ (hA.congr _), hFv _ hA, ← h]
    congr 1
    exact Subtype.ext (by simp [ru])
  obtain ⟨κ, hκφ, hκ⟩ := centre_form2 σ hm r₁ r₂ (H.map φ₁) (H.map φ₂) F hFadd hFlevi
  set X₀ : Matrix (Fin n) (Fin n) K := mk9 σ 0 1 0 0 0 0 0 0 0 with hX₀
  set b₁ : Matrix (Fin n) (Fin n) K := -(κ • X₀) with hb₁
  set c₂ : P → Matrix (Fin n) (Fin n) K := fun g => c₁ g - (ρ g b₁ - b₁) with hc₂def
  have hc₂ : AffCocycle ρ c₂ := affCocycle_sub_coboundary hc₁ b₁
  have hX₀L : ∀ A : G, κ • ρ (lv A) X₀ = κ • X₀ := by
    intro A
    by_cases hκ0 : κ = 0
    · simp [hκ0]
    · have htw := twist_eq_of_frob (m := m) (hκφ hκ0) (A : GL (Fin m) K)
      rw [hρlv, htw, levi_sandwich]
      congr 1
      rw [hX₀]
      congr 1 <;> simp
  have hc₂L : ∀ A, c₂ (lv A) = 0 := by
    intro A
    simp only [hc₂def, hb₁, hc₁L A, map_neg, map_smul, hX₀L A]
    abel
  have hcentre : ∀ B (hB : IsAlt B), c₂ (ru 0 B (hz B hB)) = 0 := by
    intro B hB
    simp only [hc₂def, hb₁, map_neg, map_smul]
    rw [← hFv B hB, hκ B hB, hρru 0 B (hz B hB), hmap0, hmap0, zsand]
    by_cases hκ0 : κ = 0
    · simp only [hκ0, zero_smul, neg_zero, sub_zero]
      exact (mk9_zero (σ := σ)).symm
    · have hφ : ∀ s, φ₂ s = φ₁ s := fun s => (hκφ hκ0 s).symm
      have hB2 : (B.map φ₂)ᵀ = -B.map φ₁ := by
        rw [← Matrix.transpose_map, hB.1, Matrix.map_neg _ (map_neg φ₂)]
        congr 1
        ext i j
        exact hφ _
      rw [hX₀]
      simp only [blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ, blk_mk9_FE, blk_mk9_FF, blk_mk9_FZ,
        blk_mk9_ZE, blk_mk9_ZF, blk_mk9_ZZ, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.one_mul, hB2]
      refine mat_ext σ fun B₁ B₂ => ?_
      cases B₁ <;> cases B₂ <;> simp
      exact sub_self _
  /- Step R: the rest of the radical. -/
  choose C₀ hC₀ using exists_radOK (m := m) qZ
  set χ : Matrix (Fin k) (Fin m) K → Matrix (Fin n) (Fin n) K :=
    fun Y => c₂ (ru Y (C₀ Y) (hC₀ Y)) with hχdef
  have hmul₂ : ∀ Y C (h : RadOK qZ Y C) Y' C' (h' : RadOK qZ Y' C'),
      c₂ (ru (Y + Y') (C + C' - Yᵀ * H * Y') (radOK_mul hP.hqZ h h')) =
        c₂ (ru Y C h) + ρ (ru Y C h) (c₂ (ru Y' C' h')) := by
    intro Y C h Y' C' h'
    rw [← hc₂]
    congr 1
    exact Subtype.ext (radGL_mul σ H Y Y' C C').symm
  have hred : ∀ Y C (h : RadOK qZ Y C), c₂ (ru Y C h) = χ Y := by
    intro Y C h
    have hA : IsAlt (C - C₀ Y) := radOK_sub (hC₀ Y) h
    have e := hmul₂ Y (C₀ Y) (hC₀ Y) 0 (C - C₀ Y) (hz _ hA)
    have he : ru (Y + 0) (C₀ Y + (C - C₀ Y) - Yᵀ * H * (0 : Matrix (Fin k) (Fin m) K))
        (radOK_mul hP.hqZ (hC₀ Y) (hz _ hA)) = ru Y C h := Subtype.ext (by simp [ru])
    rw [he, hcentre _ hA, map_zero, add_zero] at e
    exact e
  have hχadd : ∀ Y Y', χ (Y + Y') = χ Y + radM σ (H.map φ₁) (Y.map φ₁) ((C₀ Y).map φ₁) *
      χ Y' * (radM σ (H.map φ₂) (Y.map φ₂) ((C₀ Y).map φ₂))ᵀ := by
    intro Y Y'
    rw [← hρru Y (C₀ Y) (hC₀ Y)]
    exact (hred _ _ (radOK_mul hP.hqZ (hC₀ Y) (hC₀ Y'))).symm.trans
      (hmul₂ Y (C₀ Y) (hC₀ Y) Y' (C₀ Y') (hC₀ Y'))
  have hconj₂ : ∀ (A : G) Y C (h : RadOK qZ Y C),
      c₂ (ru (Y * ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ)
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * C *
          ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) (radOK_conj h _)) =
        ρ (lv A) (c₂ (ru Y C h)) := by
    intro A Y C h
    rw [← cocycle_conj hc₂ (hc₂L A)]
    congr 1
    exact Subtype.ext (levi_conj_rad σ H _ Y C).symm
  have hχlevi : ∀ g ∈ slG K m, ∀ Y, χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
      leviM σ (twistHom p m r₁ g) * χ Y * (leviM σ (twistHom p m r₂ g))ᵀ := by
    intro g hg Y
    have h := hconj₂ ⟨g, hP.sl hg⟩ Y (C₀ Y) (hC₀ Y)
    rw [hρlv] at h
    exact (hred _ _ (radOK_conj (hC₀ Y) _)).symm.trans h
  have hcomm : ∀ Y B (hB : IsAlt B), χ Y =
      radM σ (H.map φ₁) 0 (B.map φ₁) * χ Y * (radM σ (H.map φ₂) 0 (B.map φ₂))ᵀ := by
    intro Y B hB
    have e1 := hc₂ (ru Y (C₀ Y) (hC₀ Y)) (ru 0 B (hz B hB))
    have e2 := hc₂ (ru 0 B (hz B hB)) (ru Y (C₀ Y) (hC₀ Y))
    have hzc : ru Y (C₀ Y) (hC₀ Y) * ru 0 B (hz B hB) = ru 0 B (hz B hB) * ru Y (C₀ Y) (hC₀ Y) := by
      apply Subtype.ext
      change radGL σ H Y (C₀ Y) * radGL σ H 0 B = radGL σ H 0 B * radGL σ H Y (C₀ Y)
      rw [radGL_mul, radGL_mul]
      congr 1 <;> simp [add_comm]
    rw [hzc, e2, hcentre B hB, map_zero, add_zero, zero_add, hρru 0 B (hz B hB), hmap0,
      hmap0] at e1
    exact e1.symm
  have hshape : ∀ Y, blk σ .F .F (χ Y) = 0 ∧ blk σ .F .Z (χ Y) = 0 ∧ blk σ .Z .F (χ Y) = 0 := by
    intro Y
    have hzb : ∀ a b : Fin m, ∀ B₁ B₂ : Blk, blk σ B₁ B₂ (χ Y) = blk σ B₁ B₂
        (radM σ (H.map φ₁) 0 (altE a b) * χ Y * (radM σ (H.map φ₂) 0 (altE a b))ᵀ) := by
      intro a b B₁ B₂
      have := hcomm Y (altE a b) (isAlt_altE a b)
      rw [altE_map, altE_map] at this
      rw [← this]
    simp only [zsand] at hzb
    refine ⟨altE_mul_eq_zero hm2 _ fun a b _ => ?_, altE_mul_eq_zero hm2 _ fun a b _ => ?_, ?_⟩
    · have := hzb a b .E .F
      rw [blk_mk9_EF] at this
      exact left_eq_add.mp this
    · have := hzb a b .E .Z
      rw [blk_mk9_EZ] at this
      exact left_eq_add.mp this
    · have h0 : (blk σ .Z .F (χ Y))ᵀ = 0 := altE_mul_eq_zero hm2 _ fun a b _ => by
        have := hzb a b .Z .E
        rw [blk_mk9_ZE] at this
        have h1 := congrArg Matrix.transpose (left_eq_add.mp this)
        rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h1
      rw [← Matrix.transpose_transpose (blk σ .Z .F (χ Y)), h0, Matrix.transpose_zero]
  obtain ⟨DZ, hDZ⟩ := chi_form2 σ hm r₁ r₂ H hP.hHt hP.hHu (fun Y => (C₀ Y).map φ₁)
    (fun Y => (C₀ Y).map φ₂) χ hshape hχadd hχlevi
  set D : Matrix (Fin n) (Fin n) K := mk9 σ 0 0 0 0 0 0 0 0 DZ with hD
  set c₃ : P → Matrix (Fin n) (Fin n) K := fun g => c₂ g - (ρ g D - D) with hc₃def
  have hc₃ : AffCocycle ρ c₃ := affCocycle_sub_coboundary hc₂ D
  have hc₃L : ∀ A, c₃ (lv A) = 0 := by
    intro A
    have hDA : ρ (lv A) D = D := by
      rw [hρlv, levi_sandwich, hD]
      simp
    simp only [hc₃def, hc₂L A, hDA, sub_self]
  have hc₃R : ∀ Y C (h : RadOK qZ Y C), c₃ (ru Y C h) = 0 := by
    intro Y C h
    simp only [hc₃def]
    rw [hred Y C h, hDZ Y (C.map φ₁) (C.map φ₂), hρru Y C h, sub_self]
  /- Step G: `P` is the Levi part times the radical. -/
  have hall : ∀ g, c₃ g = 0 := by
    intro g
    obtain ⟨A, Y, C, hA, hYC, hg⟩ := hP.dec g g.2
    have : g = lv ⟨A, hA⟩ * ru Y C hYC := Subtype.ext hg
    rw [this, hc₃, hc₃L, hc₃R Y C hYC, map_zero, add_zero]
  refine ⟨b₀ + b₁ + D, fun g => ?_⟩
  have := hall g
  simp only [hc₃def, hc₂def, hc₁def] at this
  rw [map_add, map_add]
  rw [← sub_eq_zero, ← this]
  abel

end CorePair

/-! ## The basic modules -/

section NatLemmas

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

theorem rad_mulVec (H : Matrix (Fin k) (Fin k) K) (Y : Matrix (Fin k) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) (v : Fin n → K) :
    radM σ H Y C *ᵥ v = mk3 σ (vblk σ .E v + C *ᵥ vblk σ .F v + (Yᵀ * H) *ᵥ vblk σ .Z v)
      (vblk σ .F v) (-Y *ᵥ vblk σ .F v + vblk σ .Z v) := by
  conv_lhs => rw [eq_mk3 σ v]
  rw [radM, mk9_mulVec]
  simp

theorem alt_hom_Evec (hm : 2 ≤ m) (f : Matrix (Fin m) (Fin m) K → (Fin m → K))
    (hadd : ∀ A A', IsAlt A → IsAlt A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        transvection i j (1 : K) *ᵥ f A) :
    ∀ A, IsAlt A → f A = 0 := by
  have h := alt_hom_Ecols (l := 1) hm (fun A => Matrix.of fun i (_ : Fin 1) => f A i)
    (fun A A' hA hA' => by ext i j; simp [hadd A A' hA hA'])
    (fun i j hij A hA => by
      ext a b
      simp [heq i j hij A hA, Matrix.mul_apply, Matrix.mulVec, dotProduct])
  intro A hA
  funext i
  have := congrFun (congrFun (h A hA) i) 0
  simpa using this

theorem alt_hom_Fvec (hm : 5 ≤ m) (f : Matrix (Fin m) (Fin m) K → (Fin m → K))
    (hadd : ∀ A A', IsAlt A → IsAlt A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        (transvection i j (-1 : K))ᵀ *ᵥ f A) :
    ∀ A, IsAlt A → f A = 0 := by
  have h := alt_hom_Fcols (l := 1) hm (fun A => Matrix.of fun i (_ : Fin 1) => f A i)
    (fun A A' hA hA' => by ext i j; simp [hadd A A' hA hA'])
    (fun i j hij A hA => by
      ext a b
      simp only [heq i j hij A hA, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct])
  intro A hA
  funext i
  have := congrFun (congrFun (h A hA) i) 0
  simpa using this

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **The cocycle of a basic module on the centre** (`family:orthogonal-h1`: "Lemma
family:parabolic-hom permits no radical map to a natural coefficient"): a Levi-equivariant cocycle
function of the alternating matrices with values in `V^{[r]}` vanishes. -/
theorem centre_nat2 (hm : 5 ≤ m) (r : ℕ) (H₁ : Matrix (Fin k) (Fin k) K)
    (F : Matrix (Fin m) (Fin m) K → (Fin n → K))
    (hFadd : ∀ A A', IsAlt A → IsAlt A' → F (A + A') =
      F A + radM σ H₁ 0 (A.map (iterateFrobenius K p r)) *ᵥ F A')
    (hFlevi : ∀ g ∈ slG K m, ∀ A, IsAlt A →
      F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
        leviM σ (twistHom p m r g) *ᵥ F A) :
    ∀ A, IsAlt A → F A = 0 := by
  have hm3 : 3 ≤ m := by omega
  have hadd3 : ∀ A A', IsAlt A → IsAlt A' → ∀ B : Blk, vblk σ B (F (A + A')) =
      vblk σ B (F A) + vblk σ B (radM σ H₁ 0 (A.map (iterateFrobenius K p r)) *ᵥ F A') :=
    fun A A' hA hA' B => by rw [hFadd A A' hA hA', vblk_add]
  simp only [rad_mulVec] at hadd3
  have hlevi3 : ∀ g ∈ slG K m, ∀ A, IsAlt A → ∀ B : Blk,
      vblk σ B (F ((g : Matrix (Fin m) (Fin m) K) * A * (g : Matrix (Fin m) (Fin m) K)ᵀ)) =
        vblk σ B (leviM σ (twistHom p m r g) *ᵥ F A) :=
    fun g hg A hA B => by rw [hFlevi g hg A hA]
  simp only [levi_mulVec] at hlevi3
  have hT3 : ∀ (i j : Fin m) (hij : i ≠ j) A, IsAlt A → ∀ B : Blk,
      vblk σ B (F (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ)) =
        vblk σ B (F ((tGL hij (1 : K) : Matrix (Fin m) (Fin m) K) * A *
          (tGL hij (1 : K) : Matrix (Fin m) (Fin m) K)ᵀ)) := fun _ _ _ _ _ _ => rfl
  have hF : ∀ A, IsAlt A → vblk σ .F (F A) = 0 := by
    refine alt_hom_Fvec hm (fun A => vblk σ .F (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · simpa using hadd3 A A' hA hA' .F
    · rw [hT3 i j hij A hA, hlevi3 _ (tGL_mem_slG hij 1) A hA, vblk_mk3_F, twist_tGL_inv]
  have hZ : ∀ A, IsAlt A → vblk σ .Z (F A) = 0 := by
    refine alt_inv_zero hm3 (fun A => vblk σ .Z (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · have := hadd3 A A' hA hA' .Z
      simpa [hF A' hA'] using this
    · rw [hT3 i j hij A hA, hlevi3 _ (tGL_mem_slG hij 1) A hA, vblk_mk3_Z]
  have hE : ∀ A, IsAlt A → vblk σ .E (F A) = 0 := by
    refine alt_hom_Evec (m := m) (by omega) (fun A => vblk σ .E (F A)) (fun A A' hA hA' => ?_)
      fun i j hij A hA => ?_
    · have := hadd3 A A' hA hA' .E
      simpa [hF A' hA', hZ A' hA'] using this
    · rw [hT3 i j hij A hA, hlevi3 _ (tGL_mem_slG hij 1) A hA, vblk_mk3_E, twist_tGL]
  intro A hA
  refine vec_ext σ fun B => ?_
  cases B
  · rw [hE A hA]; rfl
  · rw [hF A hA]; rfl
  · rw [hZ A hA]; rfl

/-- **The cocycle of a basic module outside the centre** (`family:orthogonal-h1`: "For a
natural coefficient no matching `T₀`-character is available"): a Levi-equivariant cocycle function
of `Y` with values in `V^{[r]}`, whose `E^*`-part vanishes, is the coboundary of a vector supported
on `Z`. -/
theorem chi_nat2 (hm : 3 ≤ m) (r : ℕ) (H : Matrix (Fin k) (Fin k) K) (hHu : IsUnit H.det)
    (C₁ : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (χ : Matrix (Fin k) (Fin m) K → (Fin n → K))
    (hshape : ∀ Y, vblk σ .F (χ Y) = 0)
    (hadd : ∀ Y Y', χ (Y + Y') = χ Y + radM σ (H.map (iterateFrobenius K p r))
      (Y.map (iterateFrobenius K p r)) (C₁ Y) *ᵥ χ Y')
    (hlevi : ∀ g ∈ slG K m, ∀ Y, χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
      leviM σ (twistHom p m r g) *ᵥ χ Y) :
    ∃ v : Fin k → K, ∀ Y (C' : Matrix (Fin m) (Fin m) K),
      χ Y = radM σ (H.map (iterateFrobenius K p r)) (Y.map (iterateFrobenius K p r)) C' *ᵥ
        mk3 σ 0 0 v - mk3 σ 0 0 v := by
  set φ := iterateFrobenius K p r with hφ
  set H₁ := H.map φ with hH₁
  have hH₁u : IsUnit H₁.det := by
    have := RingHom.map_det φ H
    rw [RingHom.mapMatrix_apply] at this
    rw [hH₁, ← this]; exact hHu.map φ
  have hadd3 : ∀ Y Y' (B : Blk), vblk σ B (χ (Y + Y')) = vblk σ B (χ Y) +
      vblk σ B (radM σ H₁ (Y.map φ) (C₁ Y) *ᵥ χ Y') :=
    fun Y Y' B => by rw [hadd Y Y', vblk_add]
  simp only [rad_mulVec, hshape, Matrix.mulVec_zero, add_zero] at hadd3
  have hlevi3 : ∀ g ∈ slG K m, ∀ Y (B : Blk),
      vblk σ B (χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ)) =
        vblk σ B (leviM σ (twistHom p m r g) *ᵥ χ Y) :=
    fun g hg Y B => by rw [hlevi g hg Y]
  simp only [levi_mulVec] at hlevi3
  have hZ : ∀ Y, vblk σ .Z (χ Y) = 0 := by
    refine y_inv_zero (by omega) (fun Y => vblk σ .Z (χ Y)) (fun Y Y' => ?_)
      fun i j hij Y => ?_
    · simpa using hadd3 Y Y' .Z
    · have := hlevi3 _ (tGL_mem_slG hij (1 : K)) Y .Z
      rw [vblk_mk3_Z] at this
      exact this
  obtain ⟨K', hK'⟩ := hom_cols (k' := 1) hm r
    (fun Y => Matrix.of fun i (_ : Fin 1) => vblk σ .E (χ Y) i) (fun Y Y' => by
      ext i j
      simp only [Matrix.of_apply, Matrix.add_apply]
      have := congrFun (hadd3 Y Y' .E) i
      simp only [vblk_mk3_E, hZ, Matrix.mulVec_zero, add_zero, Pi.add_apply] at this
      exact this) fun g hg Y => by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have := congrFun (hlevi3 g hg Y .E) i
    rw [vblk_mk3_E] at this
    rw [this]
    rfl
  set κ : Fin k → K := fun l => K' l 0 with hκ
  have hE : ∀ Y, vblk σ .E (χ Y) = (Y.map φ)ᵀ *ᵥ κ := by
    intro Y
    funext i
    have := congrFun (congrFun (hK' Y) i) 0
    simp only [Matrix.of_apply] at this
    rw [this]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hκ, Matrix.transpose_apply,
      Matrix.map_apply]
    rfl
  refine ⟨H₁⁻¹ *ᵥ κ, fun Y C' => ?_⟩
  rw [rad_mulVec]
  refine vec_ext σ fun B => ?_
  cases B
  · simp only [vblk_sub, vblk_mk3_E, vblk_mk3_F, vblk_mk3_Z, Matrix.mulVec_zero, add_zero,
      zero_add, sub_zero]
    rw [hE, ← Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH₁u, Matrix.one_mulVec]
  · simp only [vblk_sub, vblk_mk3_F, sub_zero]
    exact hshape Y
  · simp only [vblk_sub, vblk_mk3_F, vblk_mk3_Z, Matrix.mulVec_zero, add_zero, zero_add,
      sub_self]
    exact hZ Y

end NatLemmas

section CoreNat

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {m k n : ℕ}
  {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n} {qZ : QuadraticForm K (Fin k → K)}
  {H : Matrix (Fin k) (Fin k) K}

/-- **Vanishing on the parabolic, basic modules** (`family:orthogonal-h1`). -/
theorem core_nat (hm : 5 ≤ m) {P : Subgroup (GL (Fin n) K)} (hP : ParabolicData σ qZ H P)
    (hgl : ∀ c : Component, c.length ≤ 2 →
      H1Zero ((glTensorRep (K := K) (F := K) p m [c]).comp (P.comap (leviGL σ)).subtype))
    (r : ℕ) : H1Zero ((matRep (twistHom p n r)).comp P.subtype) := by
  classical
  set G := P.comap (leviGL σ) with hG
  obtain ⟨-, hnatG, htrivG⟩ := gl_tensor_h1 G hgl
  set ρ := (matRep (twistHom p n r)).comp P.subtype with hρdef
  set φ := iterateFrobenius K p r with hφ
  have hm2 : 2 ≤ m := by omega
  have hρ : ∀ (g : P) v, ρ g v = ((twistHom p n r (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v := fun _ _ => rfl
  let lv : G → P := fun A => ⟨leviGL σ A, A.2⟩
  let ru : (Y : Matrix (Fin k) (Fin m) K) → (C : Matrix (Fin m) (Fin m) K) → RadOK qZ Y C → P :=
    fun Y C h => ⟨radGL σ H Y C, hP.rad Y C h⟩
  have hρlv : ∀ (A : G) v, ρ (lv A) v = leviM σ (twistHom p m r (A : GL (Fin m) K)) *ᵥ v := by
    intro A v
    rw [hρ]
    change ((twistHom p n r (leviGL σ (A : GL (Fin m) K)) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v = _
    rw [twist_leviGL, leviGL_coe]
  have hρru : ∀ Y C h v, ρ (ru Y C h) v = radM σ (H.map φ) (Y.map φ) (C.map φ) *ᵥ v := by
    intro Y C h v
    rw [hρ]
    change ((twistHom p n r (radGL σ H Y C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v = _
    rw [twist_radGL]
  have hmap0 : (0 : Matrix (Fin k) (Fin m) K).map φ = 0 := Matrix.map_zero _ (map_zero φ)
  rw [h1Zero_iff]
  intro c hc
  /- Step L -/
  have hcL : ∀ A B : G, c (lv (A * B)) = c (lv A) +
      leviM σ (twistHom p m r (A : GL (Fin m) K)) *ᵥ c (lv B) := by
    intro A B
    have h := hc (lv A) (lv B)
    have hmul : lv A * lv B = lv (A * B) := Subtype.ext (by simp [lv])
    rw [hmul, hρlv] at h
    exact h
  obtain ⟨b₀, hb₀⟩ := levi_nat_coboundary σ G hnatG htrivG r (fun A => c (lv A)) hcL
  set c₁ : P → (Fin n → K) := fun g => c g - (ρ g b₀ - b₀) with hc₁def
  have hc₁ : AffCocycle ρ c₁ := affCocycle_sub_coboundary hc b₀
  have hc₁L : ∀ A, c₁ (lv A) = 0 := by
    intro A
    simp only [hc₁def, hρlv]
    rw [hb₀ A, sub_self]
  have hconj : ∀ (A : G) Y C (h : RadOK qZ Y C),
      c₁ (ru (Y * ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ)
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * C *
          ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) (radOK_conj h _)) =
        ρ (lv A) (c₁ (ru Y C h)) := by
    intro A Y C h
    rw [← cocycle_conj hc₁ (hc₁L A)]
    congr 1
    exact Subtype.ext (levi_conj_rad σ H _ Y C).symm
  have hmul : ∀ Y C (h : RadOK qZ Y C) Y' C' (h' : RadOK qZ Y' C'),
      c₁ (ru (Y + Y') (C + C' - Yᵀ * H * Y') (radOK_mul hP.hqZ h h')) =
        c₁ (ru Y C h) + ρ (ru Y C h) (c₁ (ru Y' C' h')) := by
    intro Y C h Y' C' h'
    rw [← hc₁]
    congr 1
    exact Subtype.ext (radGL_mul σ H Y Y' C C').symm
  /- Step C -/
  have hz : ∀ B, IsAlt B → RadOK qZ (0 : Matrix (Fin k) (Fin m) K) B :=
    fun B hB => (radOK_zero_iff qZ B).2 hB
  set F : Matrix (Fin m) (Fin m) K → (Fin n → K) :=
    fun B => if hB : IsAlt B then c₁ (ru 0 B (hz B hB)) else 0 with hFdef
  have hFv : ∀ B (hB : IsAlt B), F B = c₁ (ru 0 B (hz B hB)) := fun B hB => by
    simp only [hFdef, dite_eq_left hB]
  have hcentre : ∀ B (hB : IsAlt B), c₁ (ru 0 B (hz B hB)) = 0 := by
    intro B hB
    rw [← hFv B hB]
    refine centre_nat2 σ hm r (H.map φ) F (fun A A' hA hA' => ?_) (fun g hg A hA => ?_) B hB
    · have h := hmul 0 A (hz A hA) 0 A' (hz A' hA')
      have he : ru (0 + 0) (A + A' - (0 : Matrix (Fin k) (Fin m) K)ᵀ * H *
          (0 : Matrix (Fin k) (Fin m) K)) (radOK_mul hP.hqZ (hz A hA) (hz A' hA')) =
            ru 0 (A + A') (hz _ (hA.add hA')) := Subtype.ext (by simp [ru])
      rw [he, hρru 0 A (hz A hA), hmap0] at h
      rw [hFv _ (hA.add hA'), hFv _ hA, hFv _ hA', h]
    · have h := hconj ⟨g, hP.sl hg⟩ 0 A (hz A hA)
      rw [hρlv] at h
      rw [hFv _ (hA.congr _), hFv _ hA, ← h]
      congr 1
      exact Subtype.ext (by simp [ru])
  /- Step R -/
  choose C₀ hC₀ using exists_radOK (m := m) qZ
  set χ : Matrix (Fin k) (Fin m) K → (Fin n → K) := fun Y => c₁ (ru Y (C₀ Y) (hC₀ Y)) with hχdef
  have hred : ∀ Y C (h : RadOK qZ Y C), c₁ (ru Y C h) = χ Y := by
    intro Y C h
    have hA : IsAlt (C - C₀ Y) := radOK_sub (hC₀ Y) h
    have e := hmul Y (C₀ Y) (hC₀ Y) 0 (C - C₀ Y) (hz _ hA)
    have he : ru (Y + 0) (C₀ Y + (C - C₀ Y) - Yᵀ * H * (0 : Matrix (Fin k) (Fin m) K))
        (radOK_mul hP.hqZ (hC₀ Y) (hz _ hA)) = ru Y C h := Subtype.ext (by simp [ru])
    rw [he, hcentre _ hA, map_zero, add_zero] at e
    exact e
  have hχadd : ∀ Y Y', χ (Y + Y') = χ Y + radM σ (H.map φ) (Y.map φ) ((C₀ Y).map φ) *ᵥ χ Y' := by
    intro Y Y'
    rw [← hρru Y (C₀ Y) (hC₀ Y)]
    exact (hred _ _ (radOK_mul hP.hqZ (hC₀ Y) (hC₀ Y'))).symm.trans
      (hmul Y (C₀ Y) (hC₀ Y) Y' (C₀ Y') (hC₀ Y'))
  have hχlevi : ∀ g ∈ slG K m, ∀ Y, χ (Y * (g : Matrix (Fin m) (Fin m) K)ᵀ) =
      leviM σ (twistHom p m r g) *ᵥ χ Y := by
    intro g hg Y
    have h := hconj ⟨g, hP.sl hg⟩ Y (C₀ Y) (hC₀ Y)
    rw [hρlv] at h
    exact (hred _ _ (radOK_conj (hC₀ Y) _)).symm.trans h
  have hshape : ∀ Y, vblk σ .F (χ Y) = 0 := by
    intro Y
    have hcomm : ∀ B (hB : IsAlt B), χ Y = radM σ (H.map φ) 0 (B.map φ) *ᵥ χ Y := by
      intro B hB
      have e1 := hc₁ (ru Y (C₀ Y) (hC₀ Y)) (ru 0 B (hz B hB))
      have e2 := hc₁ (ru 0 B (hz B hB)) (ru Y (C₀ Y) (hC₀ Y))
      have hzc : ru Y (C₀ Y) (hC₀ Y) * ru 0 B (hz B hB) =
          ru 0 B (hz B hB) * ru Y (C₀ Y) (hC₀ Y) := by
        apply Subtype.ext
        change radGL σ H Y (C₀ Y) * radGL σ H 0 B = radGL σ H 0 B * radGL σ H Y (C₀ Y)
        rw [radGL_mul, radGL_mul]
        congr 1 <;> simp [add_comm]
      rw [hzc, e2, hcentre B hB, map_zero, add_zero, zero_add, hρru 0 B (hz B hB), hmap0] at e1
      exact e1.symm
    funext b
    obtain ⟨a, hab⟩ := exists_ne_fin hm2 b
    have h := congrArg (vblk σ .E) (hcomm (altE a b) (isAlt_altE a b))
    rw [rad_mulVec, vblk_mk3_E, altE_map] at h
    have h' := congrFun h a
    simp only [Pi.add_apply, Matrix.zero_mulVec, Matrix.transpose_zero, Matrix.zero_mul,
      Pi.zero_apply, add_zero] at h'
    have : (altE a b *ᵥ vblk σ .F (χ Y)) a = vblk σ .F (χ Y) b := by
      simp [altE, Matrix.sub_mulVec, Matrix.single_mulVec, hab]
    simp only [Pi.zero_apply]
    linear_combination -h' - this
  obtain ⟨v, hv⟩ := chi_nat2 σ (by omega) r H hP.hHu (fun Y => (C₀ Y).map φ) χ hshape hχadd hχlevi
  set D : Fin n → K := mk3 σ 0 0 v with hD
  set c₂ : P → (Fin n → K) := fun g => c₁ g - (ρ g D - D) with hc₂def
  have hc₂ : AffCocycle ρ c₂ := affCocycle_sub_coboundary hc₁ D
  have hc₂L : ∀ A, c₂ (lv A) = 0 := by
    intro A
    have hDA : ρ (lv A) D = D := by
      rw [hρlv, levi_mulVec, hD]
      simp
    simp only [hc₂def, hc₁L A, hDA, sub_self]
  have hc₂R : ∀ Y C (h : RadOK qZ Y C), c₂ (ru Y C h) = 0 := by
    intro Y C h
    simp only [hc₂def]
    rw [hred Y C h, hv Y (C.map φ), hρru Y C h, sub_self]
  have hall : ∀ g, c₂ g = 0 := by
    intro g
    obtain ⟨A, Y, C, hA, hYC, hg⟩ := hP.dec g g.2
    have : g = lv ⟨A, hA⟩ * ru Y C hYC := Subtype.ext hg
    rw [this, hc₂, hc₂L, hc₂R Y C hYC, map_zero, add_zero]
  refine ⟨b₀ + D, fun g => ?_⟩
  have := hall g
  simp only [hc₂def, hc₁def] at this
  rw [map_add]
  rw [← sub_eq_zero, ← this]
  abel

end CoreNat

end GroupIso.Classical.P6bC2OrthH1
