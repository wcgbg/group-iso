import GroupIso.Classical.W6CubH1.SUOddFac

/-!
# The odd-dimensional unitary parabolic (wave 6, key `CubH1`)

The odd-dimensional case of `GroupIso.Classical.su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`), namespace `GroupIso.W6CubH1`: in coordinates adapted to `W`
(`exists_odd_coords`, Gram matrix `hypO`), the stabilizer of `W` in `SU(σ, H)` is conjugate to
the parabolic `W4AdjR.parO = levF(GL_m) · u(X, Z)` (`parO_decomp_full`); the central parameters
are `Y ↦ u(0, Y + Y^†)`, the quotient parameters `X ↦ u(X, zq X)`, and each factor `V^{[r]}`
(`V^{[r]*}`) splits into `A^{[r]} ⊕ K_{χ^{2^r}} ⊕ (A^{[r+f]})^*`
(`A^{[r+f]} ⊕ K_{χ^{-2^r}} ⊕ (A^{[r]})^*`). The abstract core `odd_core` applies
(`su_odd_core`).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` and the injectivity of the pairing
map are hypotheses, supplied in `Pairing/CubicB.lean`).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W5CubH1 GroupIso.W4AdjR GroupIso.Classical.P6bC2BA Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0 conjGL conjGL_val conjGL_mem cT_inv_conj suI_eq_suG)
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Elements of the parabolic preserve `E`. -/
theorem parO_Emem {m : ℕ} {σ : K ≃+* K} {g : suO m σ} (hg : g ∈ parO m σ) (y : Io m → K)
    (hy : Emem y) : Emem (((g : GL (Io m) K) : Matrix (Io m) (Io m) K) *ᵥ y) := by
  obtain ⟨hc, hf, hgg⟩ := (mem_parO_iff g).1 hg
  obtain ⟨a, b, c, d, e, f, g', h, k, hX⟩ := exists_B3 ((g : GL (Io m) K) : Matrix (Io m) (Io m) K)
  rw [hX, blkC_B3] at hc
  rw [hX, blkF_B3] at hf
  rw [hX, blkG_B3] at hgg
  subst hc hf hgg
  have hy' : y = ioE.symm ((ioE y).1, ((0 : K), (0 : Fin m → K))) := by
    rw [LinearEquiv.eq_symm_apply]
    exact Prod.ext rfl (Prod.ext hy.2 (funext hy.1))
  rw [hX, hy']
  have := ioE_B3 a b 0 d e 0 0 h k ((ioE y).1, ((0 : K), (0 : Fin m → K)))
  refine ⟨fun j => ?_, ?_⟩
  · rw [show (B3 a b 0 d e 0 0 h k *ᵥ ioE.symm ((ioE y).1, ((0 : K), (0 : Fin m → K))))
        (Sum.inl (Sum.inr j)) = (ioE (B3 a b 0 d e 0 0 h k *ᵥ
          ioE.symm ((ioE y).1, ((0 : K), (0 : Fin m → K))))).2.2 j from rfl, this]
    simp
  · rw [show (B3 a b 0 d e 0 0 h k *ᵥ ioE.symm ((ioE y).1, ((0 : K), (0 : Fin m → K))))
        (Sum.inr 0) = (ioE (B3 a b 0 d e 0 0 h k *ᵥ
          ioE.symm ((ioE y).1, ((0 : K), (0 : Fin m → K))))).2.1 from rfl, this]
    simp

/-- **The odd-dimensional unitary parabolic** (`tensor:su-cubic-cohomology`): for a maximal totally
isotropic subspace `W` of a nondegenerate Hermitian space of dimension `n = 2m + 1`, in the case
where every norm-one scalar acts trivially on `T`, `H^1(P, T/J(T)) = 0` for the stabilizer `P` of
`W` in `SU(σ, H)`, given `tensor:gl-cohomology` for `GL(m, K)` and the injectivity of the pairing
map. -/
theorem su_odd_core {f n : ℕ} (hf : 1 ≤ f) (hK : Fintype.card K = 2 ^ (2 * f)) (σ : K ≃+* K)
    (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid) {m : ℕ}
    (hn : n = 2 * m + 1) (hm : 12 ≤ m) (hGL : GLInputs (K := K) (⊤ : Subgroup (GL (Fin m) K)))
    (sl : Fin 3 → ℕ × Bool)
    (hμ : ∀ c : K, c * σ c = 1 →
      (if (sl 0).2 then (c ^ 2 ^ (sl 0).1)⁻¹ else c ^ 2 ^ (sl 0).1) *
        (if (sl 1).2 then (c ^ 2 ^ (sl 1).1)⁻¹ else c ^ 2 ^ (sl 1).1) *
        (if (sl 2).2 then (c ^ 2 ^ (sl 2).1)⁻¹ else c ^ 2 ^ (sl 2).1) = 1)
    (W : Submodule K (Fin n → K)) (hW : IsMaxTotIso σ H W)
    (hinj : Function.Injective
      (pairingMap (suRep σ H (sl 0)) (suRep σ H (sl 1)) (suRep σ H (sl 2)))) :
    H1QuotZero ((cubeRep (suRep σ H (sl 0)) (suRep σ H (sl 1)) (suRep σ H (sl 2))).comp
        (suStab σ H W).subtype) ⊤
      (pairingSub (suRep σ H (sl 0)) (suRep σ H (sl 1)) (suRep σ H (sl 2))).toAddSubgroup := by
  classical
  obtain ⟨Q, Q', h1, h2, hG, hmemW⟩ := exists_odd_coords σ H hV hK hf hn hW
  have hV' := hV
  obtain ⟨hσ1, hσσ, hH, hHu⟩ := hV'
  obtain ⟨θ, hθ⟩ := exists_add_inv_eq_one₂ σ hσ1 hσσ
  have hσp : ∀ x, σ x = x ^ 2 ^ f := sigma_eq_pow σ hσ1 hσσ hK
  have hσf : ∀ x, σ x = iterateFrobenius K 2 f x := fun x => by rw [hσp, iterateFrobenius_def]
  have hG' : cT σ Q' * hypO m * Q' = H := cT_inv_conj h2 hG
  -- the conjugation `g ↦ Q g Q'` from `SU(σ, hypO)` to `SU(σ, H)`
  set Ψ : GL (Io m) K →* GL (Fin n) K := conjGL Q' Q h2 h1 with hΨdef
  have hΨv : ∀ g, ((Ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Q * (g : Matrix (Io m) (Io m) K) * Q' := fun _ => rfl
  have hΨmem : ∀ g ∈ suO m σ, Ψ g ∈ suG σ H := fun g hg => by
    rw [← suI_eq_suG]
    exact conjGL_mem h2 h1 hG' hg
  have hQ'Ψ : ∀ (g : GL (Io m) K) v,
      Q' *ᵥ (((Ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      (g : Matrix (Io m) (Io m) K) *ᵥ (Q' *ᵥ v) := by
    intro g v
    rw [hΨv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h1, Matrix.one_mul]
  have hmemE : ∀ v, v ∈ W ↔ Emem (Q' *ᵥ v) := hmemW
  have hkey : ∀ g : suO m σ, g ∈ parO m σ → ∀ v, v ∈ W →
      ((Ψ (g : GL (Io m) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W := by
    intro g hg v hv
    rw [hmemE] at hv ⊢
    rw [hQ'Ψ]
    exact parO_Emem hg _ hv
  have hstab : ∀ g : suO m σ, g ∈ parO m σ → ∀ v, v ∈ W ↔
      ((Ψ (g : GL (Io m) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W := by
    intro g hg v
    refine ⟨hkey g hg v, fun hv => ?_⟩
    have := hkey g⁻¹ ((parO m σ).inv_mem hg) _ hv
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, Subgroup.coe_inv, map_inv, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec] at this
  let Φ : parO m σ →* suStab σ H W :=
    { toFun := fun h => ⟨⟨Ψ ((h : suO m σ) : GL (Io m) K), hΨmem _ (h : suO m σ).2⟩,
        hstab h h.2⟩
      map_one' := Subtype.ext (Subtype.ext (map_one Ψ))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul Ψ _ _)) }
  have hΦv : ∀ h : parO m σ, (((Φ h : suStab σ H W) : suG σ H) : GL (Fin n) K) =
      Ψ ((h : suO m σ) : GL (Io m) K) := fun _ => rfl
  -- the Levi (`tensor:su-cubic-cohomology`)
  set χ : GL (Fin m) K →* Kˣ := chiG σ with hχdef
  have hχ1 := chiG_norm (m := m) σ hσσ
  have hχ2 := chiG_det (m := m) σ
  set Lv := levF σ χ hσσ hχ1 hχ2 with hLv
  have hLvP : ∀ A, Lv A ∈ parO m σ := levF_mem_parO σ χ hσσ hχ1 hχ2
  set ℓ : (⊤ : Subgroup (GL (Fin m) K)) →* suStab σ H W :=
    Φ.comp ((Lv.comp (⊤ : Subgroup (GL (Fin m) K)).subtype).codRestrict (parO m σ)
      (fun A => hLvP _)) with hℓ
  -- the center (`tensor:su-cubic-cohomology`)
  have hZmem : ∀ X : Matrix (Fin m) (Fin m) K, cT σ (X + cT σ X) = X + cT σ X := fun X => by
    rw [cT_add, cT_cT hσσ, add_comm]
  set υC : Matrix (Fin m) (Fin m) K → suStab σ H W :=
    fun X => Φ ⟨cO σ (Multiplicative.ofAdd ⟨X + cT σ X, hZmem X⟩), cO_mem_parO σ _⟩ with hυCdef
  have hυC : ∀ X Y, υC (X + Y) = υC X * υC Y := by
    intro X Y
    simp only [hυCdef, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, ← ofAdd_add]
    congr 2
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, cT_add]
    abel
  have hcTA : ∀ A : GL (Fin m) K, cT σ (A : Matrix (Fin m) (Fin m) K) = (tw f A)ᵀ := by
    intro A
    ext i j
    simp [cT_apply, tw, twistHom, hσf]
  have hconjC : ∀ A X, ℓ A * υC X * (ℓ A)⁻¹ = υC ((A : GL (Fin m) K) * X *
      (tw f (A : GL (Fin m) K))ᵀ) := by
    intro A X
    simp only [hℓ, hυCdef, MonoidHom.coe_comp, Function.comp_apply, ← map_mul, ← map_inv]
    congr 1
    apply Subtype.ext
    change Lv (A : GL (Fin m) K) * cO σ (Multiplicative.ofAdd ⟨X + cT σ X, hZmem X⟩) *
      (Lv (A : GL (Fin m) K))⁻¹ = _
    have hW' : cT σ (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (X + cT σ X) *
        cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) =
          ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (X + cT σ X) *
            cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
      rw [cT_mul, cT_mul, cT_cT hσσ, hZmem, Matrix.mul_assoc]
    rw [mul_inv_eq_iff_eq_mul, levF_mul_cO σ χ hσσ hχ1 hχ2 (A : GL (Fin m) K)
      ⟨X + cT σ X, hZmem X⟩ hW']
    congr 3
    apply Subtype.ext
    change ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (X + cT σ X) *
        cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X * (tw f (A : GL (Fin m) K))ᵀ +
        cT σ (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X * (tw f (A : GL (Fin m) K))ᵀ)
    rw [← hcTA, cT_mul, cT_mul, cT_cT hσσ, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  -- the quotient parameters (`tensor:su-cubic-cohomology`)
  set υQ : (Fin m → K) → suStab σ H W := fun X =>
    Φ ⟨uOG hσσ (colm X) (zq σ hσσ hθ (colm X)) (zq_rad σ hσσ hθ (colm X)),
      uOG_mem_parO' σ hσσ _ _ _⟩ with hυQdef
  -- `Φ(u(X, Z)) = υQ(X') υC(Y)`
  have hsplitQ : ∀ (X : Matrix (Fin m) (Fin 1) K) (Z : Matrix (Fin m) (Fin m) K)
      (h : RadOK σ X Z), ∃ Y, Φ ⟨uOG hσσ X Z h, uOG_mem_parO' σ hσσ _ _ _⟩ =
        υQ (colv X) * υC Y := by
    intro X Z h
    obtain ⟨Y, hY, hYe⟩ := uOG_split σ hσσ hθ h
    refine ⟨Y, ?_⟩
    simp only [hυQdef, hυCdef, ← map_mul]
    congr 1
    apply Subtype.ext
    change uOG hσσ X Z h = uOG hσσ (colm (colv X)) (zq σ hσσ hθ (colm (colv X)))
      (zq_rad σ hσσ hθ (colm (colv X))) * cO σ (Multiplicative.ofAdd ⟨Y + cT σ Y, hZmem Y⟩)
    have hc : colm (colv X) = X := by
      ext i j
      fin_cases j
      rfl
    rw [hYe]
    congr 1
    exact uOG_congr σ hσσ _ _ hc.symm (by rw [hc])
  have hQadd : ∀ X Y, ∃ Z, υQ X * υQ Y = υQ (X + Y) * υC Z := by
    intro X Y
    have h := hsplitQ (colm X + colm Y) _ (radOK_add hσσ (zq_rad σ hσσ hθ (colm X))
      (zq_rad σ hσσ hθ (colm Y)))
    obtain ⟨Z, hZ⟩ := h
    refine ⟨Z, ?_⟩
    refine Eq.trans ?_ hZ
    simp only [hυQdef, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subgroup.coe_mul]
    exact uOG_mul hσσ (zq_rad σ hσσ hθ (colm X)) (zq_rad σ hσσ hθ (colm Y))
  have hQconj : ∀ A X, ∃ Z, ℓ A * υQ X * (ℓ A)⁻¹ =
      υQ ((((dch K m ((2 : ℤ) ^ f - 1) A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X)) * υC Z := by
    intro A X
    have hlev := levF_mul_uOG σ χ hσσ hχ1 hχ2 (A : GL (Fin m) K) (zq_rad σ hσσ hθ (colm X))
    obtain ⟨Y, hY⟩ := hsplitQ _ _ (radOK_smul σ _ (chi_inv_norm σ χ hχ1 (A : GL (Fin m) K))
      (radOK_levi hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (zq_rad σ hσσ hθ (colm X))))
    refine ⟨Y, ?_⟩
    have e1 : ℓ A * υQ X * (ℓ A)⁻¹ = Φ ⟨uOG hσσ ((((χ (A : GL (Fin m) K))⁻¹ : Kˣ) : K) •
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * colm X))
        (((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * zq σ hσσ hθ (colm X) *
          cT σ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (radOK_smul σ _ (chi_inv_norm σ χ hχ1 (A : GL (Fin m) K)) (radOK_levi hσσ _
          (zq_rad σ hσσ hθ (colm X)))), uOG_mem_parO' σ hσσ _ _ _⟩ := by
      simp only [hℓ, hυQdef, MonoidHom.coe_comp, Function.comp_apply, ← map_mul, ← map_inv]
      congr 1
      apply Subtype.ext
      change Lv (A : GL (Fin m) K) * uOG hσσ (colm X) (zq σ hσσ hθ (colm X))
        (zq_rad σ hσσ hθ (colm X)) * (Lv (A : GL (Fin m) K))⁻¹ = _
      rw [mul_inv_eq_iff_eq_mul, hlev]
      congr 1
      apply Subtype.ext
      apply Units.ext
      simp only [uOG_coe, map_inv]
    rw [e1, hY]
    congr 2
    funext i
    rw [← chiG_eq_dch σ hσp A]
    simp [colv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, hχdef]
  have hdec : ∀ g, ∃ A X Z, g = ℓ A * υQ X * υC Z := by
    intro g
    have hmemg : ∀ (g' : suStab σ H W) (y : Io m → K), Emem y →
        Emem (((conjGL Q Q' h1 h2 (((g' : suG σ H) : GL (Fin n) K)) : GL (Io m) K) :
          Matrix (Io m) (Io m) K) *ᵥ y) := by
      intro g' y hy
      have hQy : Q *ᵥ y ∈ W := by
        rw [hmemE, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
        exact hy
      have := (g'.2 _).1 hQy
      rw [hmemE] at this
      rw [conjGL_val]
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
    set h₀ := conjGL Q Q' h1 h2 (((g : suG σ H) : GL (Fin n) K))
    have hh₀ : h₀ ∈ suO m σ := conjGL_mem h1 h2 hG (by rw [suI_eq_suG]; exact (g : suG σ H).2)
    have hpar : (⟨h₀, hh₀⟩ : suO m σ) ∈ parO m σ := by
      refine parO_of_preserves (fun y hy => hmemg g y hy) (fun y hy => ?_)
      have := hmemg g⁻¹ y hy
      have e : (((⟨h₀, hh₀⟩ : suO m σ)⁻¹ : suO m σ) : GL (Io m) K) =
          conjGL Q Q' h1 h2 ((((g⁻¹ : suStab σ H W) : suG σ H)) : GL (Fin n) K) := by
        simp only [Subgroup.coe_inv, map_inv]
        rfl
      rw [e]
      exact this
    obtain ⟨A, X, Z, hrad, hAZ⟩ := parO_decomp_full σ χ hσσ hχ1 hχ2 hpar
    obtain ⟨Y, hY⟩ := hsplitQ X Z hrad
    refine ⟨⟨A, trivial⟩, colv X, Y, ?_⟩
    rw [mul_assoc, ← hY]
    simp only [hℓ, MonoidHom.coe_comp, Function.comp_apply, ← map_mul]
    apply Subtype.ext
    apply Subtype.ext
    rw [hΦv]
    change ((g : suG σ H) : GL (Fin n) K) = Ψ ((Lv A * uOG hσσ X Z hrad : suO m σ) : GL (Io m) K)
    rw [← hAZ]
    apply Units.ext
    rw [hΨv]
    change _ = Q * (Q' * _ * Q) * Q'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  -- the factors (`tensor:su-cubic-cohomology`)
  have hchi : ∀ (r : ℕ) (A : (⊤ : Subgroup (GL (Fin m) K))),
      iterateFrobenius K 2 r (χ (A : GL (Fin m) K) : K) = (dch K m (Nof f (r, false)) A : K) := by
    intro r A
    rw [dch_Nof, chiG_eq_dch σ hσp A, iterateFrobenius_def]
    rfl
  have hchiD : ∀ (r : ℕ) (A : (⊤ : Subgroup (GL (Fin m) K))),
      iterateFrobenius K 2 r (χ (A : GL (Fin m) K)⁻¹ : K) = (dch K m (Nof f (r, true)) A : K) := by
    intro r A
    rw [dch_Nof, map_inv, Units.val_inv_eq_inv_val, map_inv₀, chiG_eq_dch σ hσp A,
      iterateFrobenius_def]
    rfl
  have hfacN : ∀ r : ℕ, ∃ (e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))),
      IsBlock3 ((suRep σ H (r, false)).comp ((suStab σ H W).subtype.comp ℓ)) e r
        (Nof f (r, false)) (r + f) ∧
      (∀ Z, IsRC e (suRep σ H (r, false) ((suStab σ H W).subtype (υC Z)))) ∧
      (∀ X, IsRQ e (suRep σ H (r, false) ((suStab σ H W).subtype (υQ X))) (vtw r X)) := by
    intro r
    have hQf : Q'.map (iterateFrobenius K 2 r) * Q.map (iterateFrobenius K 2 r) = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    have hQf' : Q.map (iterateFrobenius K 2 r) * Q'.map (iterateFrobenius K 2 r) = 1 := by
      rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    let e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)) :=
      { toFun := fun v => ioE (Q'.map (iterateFrobenius K 2 r) *ᵥ v)
        invFun := fun x => Q.map (iterateFrobenius K 2 r) *ᵥ ioE.symm x
        map_add' := fun v w => by rw [Matrix.mulVec_add, map_add]
        map_smul' := fun c v => by rw [Matrix.mulVec_smul, map_smul]; rfl
        left_inv := fun v => by
          simp only [LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, hQf', Matrix.one_mulVec]
        right_inv := fun x => by
          simp only [Matrix.mulVec_mulVec, hQf, Matrix.one_mulVec, LinearEquiv.apply_symm_apply] }
    have he : ∀ (h : GL (Io m) K) v, e (((twistDualHom 2 n r false (Ψ h) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ v) =
        ioE ((h : Matrix (Io m) (Io m) K).map (iterateFrobenius K 2 r) *ᵥ ioE.symm (e v)) := by
      intro h v
      have hT : ((twistDualHom 2 n r false (Ψ h) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          Q.map (iterateFrobenius K 2 r) *
            (h : Matrix (Io m) (Io m) K).map (iterateFrobenius K 2 r) *
              Q'.map (iterateFrobenius K 2 r) := by
        change ((Ψ h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
          (iterateFrobenius K 2 r) = _
        rw [hΨv, Matrix.map_mul, Matrix.map_mul]
      change ioE (Q'.map (iterateFrobenius K 2 r) *ᵥ (((twistDualHom 2 n r false (Ψ h) :
        GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v)) =
        ioE ((h : Matrix (Io m) (Io m) K).map (iterateFrobenius K 2 r) *ᵥ
          ioE.symm (ioE (Q'.map (iterateFrobenius K 2 r) *ᵥ v)))
      rw [hT, LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQf, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    refine ⟨e, fun A v => ?_, fun Z => ?_, fun X => ?_⟩
    · show e (((twistDualHom 2 n r false (Ψ ((Lv (A : GL (Fin m) K) : suO m σ) :
        GL (Io m) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) = _
      rw [he]
      change ioE ((levFMat σ χ (A : GL (Fin m) K)).map (iterateFrobenius K 2 r) *ᵥ
        ioE.symm (e v)) = _
      rw [levN_act σ hσf r χ, hchi r A]
      rfl
    · refine ⟨Matrix.toLin' (((Z + cT σ Z)).map (iterateFrobenius K 2 r)), fun v => ?_⟩
      show e (((twistDualHom 2 n r false (Ψ ((cO σ (Multiplicative.ofAdd
        ⟨Z + cT σ Z, hZmem Z⟩) : suO m σ) : GL (Io m) K)) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) = _
      rw [he, cO_coe, cN_act]
      rfl
    · refine ⟨Matrix.toLin' ((zq σ hσσ hθ (colm X)).map (iterateFrobenius K 2 r)),
        { toFun := fun x => rowv ((cT σ (colm X)).map (iterateFrobenius K 2 r)) ⬝ᵥ x
          map_add' := fun x y => dotProduct_add _ _ _
          map_smul' := fun c x => dotProduct_smul _ _ _ }, fun v => ?_⟩
      show e (((twistDualHom 2 n r false (Ψ ((uOG hσσ (colm X) (zq σ hσσ hθ (colm X))
        (zq_rad σ hσσ hθ (colm X)) : suO m σ) : GL (Io m) K)) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) = _
      rw [he, uOG_coe, uN_act]
      rfl
  have hfacD : ∀ r : ℕ, ∃ (e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))),
      IsBlock3 ((suRep σ H (r, true)).comp ((suStab σ H W).subtype.comp ℓ)) e (r + f)
        (Nof f (r, true)) r ∧
      (∀ Z, IsRC e (suRep σ H (r, true) ((suStab σ H W).subtype (υC Z)))) ∧
      (∀ X, IsRQ e (suRep σ H (r, true) ((suStab σ H W).subtype (υQ X))) (vtw (r + f) X)) := by
    intro r
    have hQf : Q'.map (iterateFrobenius K 2 r) * Q.map (iterateFrobenius K 2 r) = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    have hQf' : Q.map (iterateFrobenius K 2 r) * Q'.map (iterateFrobenius K 2 r) = 1 := by
      rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    let e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)) :=
      { toFun := fun v => ioD ((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ v)
        invFun := fun x => (Q'.map (iterateFrobenius K 2 r))ᵀ *ᵥ ioD.symm x
        map_add' := fun v w => by rw [Matrix.mulVec_add, map_add]
        map_smul' := fun c v => by rw [Matrix.mulVec_smul, map_smul]; rfl
        left_inv := fun v => by
          simp only [LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            hQf', Matrix.transpose_one, Matrix.one_mulVec]
        right_inv := fun x => by
          simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQf, Matrix.transpose_one,
            Matrix.one_mulVec, LinearEquiv.apply_symm_apply] }
    have he : ∀ (h : GL (Io m) K) v, e (((twistDualHom 2 n r true (Ψ h) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) *ᵥ v) =
        ioD ((((h⁻¹ : GL (Io m) K) : Matrix (Io m) (Io m) K).map (iterateFrobenius K 2 r))ᵀ *ᵥ
          ioD.symm (e v)) := by
      intro h v
      have hT : ((twistDualHom 2 n r true (Ψ h) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (Q'.map (iterateFrobenius K 2 r))ᵀ *
            ((((h⁻¹ : GL (Io m) K)) : Matrix (Io m) (Io m) K).map (iterateFrobenius K 2 r))ᵀ *
              (Q.map (iterateFrobenius K 2 r))ᵀ := by
        change ((((twistHom 2 n r (Ψ h))⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)ᵀ = _
        rw [← map_inv, ← map_inv]
        change ((((Ψ h⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K).map
          (iterateFrobenius K 2 r))ᵀ = _
        rw [hΨv, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.mul_assoc]
      change ioD ((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ (((twistDualHom 2 n r true (Ψ h) :
        GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v)) =
        ioD ((((h⁻¹ : GL (Io m) K) : Matrix (Io m) (Io m) K).map (iterateFrobenius K 2 r))ᵀ *ᵥ
          ioD.symm (ioD ((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ v)))
      rw [hT, LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQf,
        Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    refine ⟨e, fun A v => ?_, fun Z => ?_, fun X => ?_⟩
    · show e (((twistDualHom 2 n r true (Ψ ((Lv (A : GL (Fin m) K) : suO m σ) :
        GL (Io m) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) = _
      rw [he]
      change ioD (((levFMat σ χ (A : GL (Fin m) K)⁻¹).map (iterateFrobenius K 2 r))ᵀ *ᵥ
        ioD.symm (e v)) = _
      rw [levD_act σ hσf r χ, hchiD r A]
      rfl
    · refine ⟨Matrix.toLin' (((-(Z + cT σ Z))).map (iterateFrobenius K 2 r))ᵀ, fun v => ?_⟩
      show e (((twistDualHom 2 n r true (Ψ ((cO σ (Multiplicative.ofAdd
        ⟨Z + cT σ Z, hZmem Z⟩) : suO m σ) : GL (Io m) K)) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) = _
      rw [he, ← Subgroup.coe_inv, ← map_inv, ← ofAdd_neg, cO_coe, cD_act]
      rfl
    · refine ⟨Matrix.toLin' ((cT σ (zq σ hσσ hθ (colm X))).map (iterateFrobenius K 2 r))ᵀ,
        { toFun := fun x => rowv (((colm X).map (iterateFrobenius K 2 r))ᵀ) ⬝ᵥ x
          map_add' := fun x y => dotProduct_add _ _ _
          map_smul' := fun c x => dotProduct_smul _ _ _ }, fun v => ?_⟩
      show e (((twistDualHom 2 n r true (Ψ ((uOG hσσ (colm X) (zq σ hσσ hθ (colm X))
        (zq_rad σ hσσ hθ (colm X)) : suO m σ) : GL (Io m) K)) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) = _
      rw [he]
      change ioD (((uOMat σ (colm X) (cT σ (zq σ hσσ hθ (colm X)))).map
        (iterateFrobenius K 2 r))ᵀ *ᵥ ioD.symm (e v)) = _
      rw [uD_act σ hσf r]
      rfl
  have hfac : ∀ s : ℕ × Bool, ∃ (e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (K × (Fin m → K)))
      (a b : ℕ), IsBlock3 ((suRep σ H s).comp ((suStab σ H W).subtype.comp ℓ)) e a (Nof f s) b ∧
      (∀ Z, IsRC e (suRep σ H s ((suStab σ H W).subtype (υC Z)))) ∧
      (∀ X, IsRQ e (suRep σ H s ((suStab σ H W).subtype (υQ X))) (vtw a X)) := by
    rintro ⟨r, d⟩
    cases d
    · obtain ⟨e, h⟩ := hfacN r
      exact ⟨e, r, r + f, h⟩
    · obtain ⟨e, h⟩ := hfacD r
      exact ⟨e, r + f, r, h⟩
  -- the characters (`tensor:su-cubic-cohomology`)
  have hcard : ((Fintype.card K : ℕ) : ℤ) - 1 = (2 : ℤ) ^ (2 * f) - 1 := by rw [hK]; push_cast; rfl
  have hN : ∀ s : ℕ × Bool, dch K m (Nof f s) ≠ 1 := by
    rintro ⟨r, d⟩
    refine dch_ne_one (by omega) _ ?_
    rw [hcard]
    exact not_dvd_twist f r hf _ (by cases d <;> simp)
  have hχa : ∀ a, dch K m (2 ^ a * ((2 : ℤ) ^ f - 1)) ≠ 1 := by
    intro a
    refine dch_ne_one (by omega) _ ?_
    rw [hcard, show (2 : ℤ) ^ a * ((2 : ℤ) ^ f - 1) = 1 * (((2 : ℤ) ^ f - 1) * 2 ^ a) by ring]
    exact not_dvd_twist f a hf 1 (Or.inl rfl)
  have hNsum := dch_sum_trivial (m := m) σ hσσ hσp sl hμ
  obtain ⟨e₁, a₁, b₁, hb₁, hrC₁, hrQ₁⟩ := hfac (sl 0)
  obtain ⟨e₂, a₂, b₂, hb₂, hrC₂, hrQ₂⟩ := hfac (sl 1)
  obtain ⟨e₃, a₃, b₃, hb₃, hrC₃, hrQ₃⟩ := hfac (sl 2)
  exact odd_core hm hGL (suRep σ H (sl 0)) (suRep σ H (sl 1)) (suRep σ H (sl 2)) hinj
    (suStab σ H W).subtype ℓ υC f hυC hconjC υQ ((2 : ℤ) ^ f - 1) hQadd hQconj hdec e₁ e₂ e₃
    hb₁ hb₂ hb₃ (hN _) (hN _) (hN _) hNsum hχa hrC₁ hrC₂ hrC₃ hrQ₁ hrQ₂ hrQ₃

end GroupIso.W6CubH1
