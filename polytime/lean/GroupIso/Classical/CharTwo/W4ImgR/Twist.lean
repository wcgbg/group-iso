import GroupIso.Classical.CharTwo.W4ImgR.Chain
import GroupIso.Classical.CharTwo.Squares

/-!
# Frobenius twists of the rank-one rich chain, and the twist separation over `F`

Helpers for `GroupIso.Classical.P6bC2Img.orthogonal_sqTwistNoCommon` (`family:orthogonal-image`).

* `richChain_twist`: a rank-one rich chain of `σ` is carried by the entrywise field automorphism
  `τ` to one of the twisted representation `σ' = τ ∘ σ ∘ τ⁻¹`.
* `orth_sqTwistNoCommon`: given that the enveloping algebra of `Ω(Q)` on `T` is `𝓑`, the
  twists `T^{[i]}`, `T^{[j]}` (`0 ≤ i < j < e`) share no nontrivial simple subquotient over
  `F = AlgebraicClosure K`. The rank-one rich chain of `T` (`richChain_sqRep`) is twisted to
  chains of `T^{[i]}`, `T^{[j]}` over `K`; their nontrivial steps are not isomorphic over `K` by
  `Cited.steinberg_eqTwist_disjoint` (the products at `r = i`, `r' = j` are not linked, since
  `i ≢ j (mod e)`); and `noCommon_of_richChains` passes to `F` (base change of absolutely simple
  factors, Jordan–Hölder, descent of isomorphisms).
-/

namespace GroupIso.W4ImgR

open GroupIso.Classical Matrix

variable {K : Type} [Field K] {n : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) K

section Twist

variable (τ : K ≃+* K)

/-- The image `{Y : τ⁻¹(Y) ∈ M}` of a subspace under the entrywise automorphism `τ`. -/
def twSub (M : Submodule K Mt) : Submodule K Mt where
  carrier := {Y | Y.map τ.symm ∈ M}
  add_mem' {Y Z} hY hZ := by
    simp only [Set.mem_ofPred_eq, Matrix.map_add _ (map_add τ.symm)] at *; exact M.add_mem hY hZ
  zero_mem' := by simp
  smul_mem' c Y hY := by
    have : (c • Y).map τ.symm = τ.symm c • Y.map τ.symm := by ext; simp
    simp only [Set.mem_ofPred_eq, this] at *; exact M.smul_mem _ hY

theorem mem_twSub {M : Submodule K Mt} {Y : Mt} : Y ∈ twSub τ M ↔ Y.map τ.symm ∈ M := Iff.rfl

theorem map_symm_map (Y : Mt) : (Y.map τ).map τ.symm = Y := by
  ext; simp

theorem map_map_symm (Y : Mt) : (Y.map τ.symm).map τ = Y := by
  ext; simp

/-- `a ↦ τ ∘ a ∘ τ⁻¹` on `End_K(Mat(n, K))`. -/
def conjE (a : Module.End K Mt) : Module.End K Mt where
  toFun Y := (a (Y.map τ.symm)).map τ
  map_add' Y Z := by
    simp only [Matrix.map_add _ (map_add τ.symm), map_add, Matrix.map_add _ (map_add τ)]
  map_smul' c Y := by
    have : (c • Y).map τ.symm = τ.symm c • Y.map τ.symm := by ext; simp
    rw [this, map_smul]; ext; simp

theorem conjE_apply (a : Module.End K Mt) (Y : Mt) :
    conjE τ a Y = (a (Y.map τ.symm)).map τ := rfl

variable {G : Type*} [Group G]

theorem conjE_mem {σ σ' : Representation K G Mt}
    (hσ' : ∀ g Y, σ' g Y = (σ g (Y.map τ.symm)).map τ) {a : Module.End K Mt}
    (ha : a ∈ envAlg σ) : conjE τ a ∈ envAlg σ' := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨g, rfl⟩ := h
    have : conjE τ (σ g) = σ' g := LinearMap.ext fun Y => (hσ' g Y).symm
    rw [this]; exact Submodule.subset_span ⟨g, rfl⟩
  | zero =>
    have : conjE τ (0 : Module.End K Mt) = 0 := LinearMap.ext fun Y => by
      ext; simp [conjE_apply]
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have : conjE τ (a + b) = conjE τ a + conjE τ b := LinearMap.ext fun Y => by
      simp only [conjE_apply, LinearMap.add_apply, Matrix.map_add _ (map_add τ)]
    rw [this]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : conjE τ (c • a) = τ c • conjE τ a := LinearMap.ext fun Y => by
      ext; simp [conjE_apply]
    rw [this]; exact Submodule.smul_mem _ _ ha

/-- **Twisting a rank-one rich chain** along the entrywise field automorphism `τ`. -/
theorem richChain_twist {σ σ' : Representation K G Mt}
    (hσ' : ∀ g Y, σ' g Y = (σ g (Y.map τ.symm)).map τ) {c : ℕ → Submodule K Mt} {L : ℕ}
    (hc : RichChain σ c L) : RichChain σ' (fun t => twSub τ (c t)) L := by
  obtain ⟨h0, hL, hmono, hinv, hrich⟩ := hc
  refine ⟨?_, ?_, fun t Y hY => hmono t hY, fun t g Y hY => ?_, fun t ht => ?_⟩
  · ext Y
    simp only [mem_twSub, h0, Submodule.mem_bot]
    constructor
    · intro h; rw [← map_map_symm τ Y, h]; ext; simp
    · rintro rfl; ext; simp
  · simp only [hL]; ext Y; simp [mem_twSub]
  · rw [mem_twSub, hσ', map_symm_map]; exact hinv t g _ hY
  · intro μ hμ y hy
    let μ' : Mt →ₗ[K] K :=
      { toFun := fun Y => τ.symm (μ (Y.map τ))
        map_add' := fun Y Z => by
          simp only [Matrix.map_add _ (map_add τ), map_add]
        map_smul' := fun c Y => by
          have : (c • Y).map τ = τ c • Y.map τ := by ext; simp
          simp only [this, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply,
            RingHom.id_apply] }
    have hμ' : ∀ x ∈ c t, μ' x = 0 := fun x hx => by
      change τ.symm (μ (x.map τ)) = 0
      rw [hμ _ (show (x.map τ).map τ.symm ∈ c t by rw [map_symm_map]; exact hx), map_zero]
    obtain ⟨a, ha, hax⟩ := hrich t ht μ' hμ' _ hy
    refine ⟨conjE τ a, conjE_mem τ hσ' ha, fun x hx => ?_⟩
    rw [mem_twSub]
    have e1 : μ' (x.map τ.symm) = τ.symm (μ x) := by
      change τ.symm (μ ((x.map τ.symm).map τ)) = _
      rw [map_map_symm]
    have e : (conjE τ a x - μ x • y).map τ.symm =
        a (x.map τ.symm) - μ' (x.map τ.symm) • y.map τ.symm := by
      rw [e1]; ext i j; simp [conjE_apply]
    rw [e]; exact hax _ hx

end Twist

variable [Fintype K] [CharP K 2]

/-- The tensor square of `V^{[r]}` (`Cited.clPairRep`) is the twist of `T` by the entrywise
automorphism `x ↦ x^{2^r}`. -/
theorem clPairRep_eq_twist (Q : QuadraticForm K (Fin n → K)) (r : ℕ) (g : omegaG Q) (Y : Mt) :
    (Cited.clPairRep 2 (ClForm.orthogonal Q) r false r false : Representation K (omegaG Q) Mt) g Y =
      (sqRep (omegaG Q) g (Y.map (iterateFrobeniusEquiv K 2 r).symm)).map
        (iterateFrobeniusEquiv K 2 r) := by
  set τ := iterateFrobeniusEquiv K 2 r
  change ((g : GL (Fin n) K) : Mt).map (iterateFrobenius K 2 r) * Y *
      (((g : GL (Fin n) K) : Mt).map (iterateFrobenius K 2 r))ᵀ = _
  change _ = (((g : GL (Fin n) K) : Mt) * Y.map τ.symm * ((g : GL (Fin n) K) : Mt)ᵀ).map τ
  rw [Matrix.map_mul, Matrix.map_mul, map_map_symm, Matrix.transpose_map]
  congr 2

omit [Fintype K] in
/-- The base change of `T^{[r]}` to `F` is `X ↦ A_r(g) X A_r(g)ᵀ` (the representation in
`SqTwistNoCommon`). -/
theorem matPairRep_ιm (F : Type) [Field F] [Algebra K F] (Q : QuadraticForm K (Fin n → K)) (r : ℕ)
    (g : omegaG Q) (Y : Mt) :
    let A : omegaG Q →* GL (Fin n) F :=
      (Matrix.GeneralLinearGroup.map (algebraMap K F)).comp ((twistHom 2 n r).comp
        (omegaG Q).subtype)
    Cited.matPairRep A A g (ιm F Y) =
      ιm F ((Cited.clPairRep 2 (ClForm.orthogonal Q) r false r false :
        Representation K (omegaG Q) Mt) g Y) := by
  intro A
  change ((((g : GL (Fin n) K) : Mt).map (iterateFrobenius K 2 r)).map (algebraMap K F)) *
      Y.map (algebraMap K F) *
      ((((g : GL (Fin n) K) : Mt).map (iterateFrobenius K 2 r)).map (algebraMap K F))ᵀ =
    (((g : GL (Fin n) K) : Mt).map (iterateFrobenius K 2 r) * Y *
      (((g : GL (Fin n) K) : Mt).map (iterateFrobenius K 2 r))ᵀ).map (algebraMap K F)
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

/-- **The twist hypothesis for the orthogonal tensor square** (`family:orthogonal-image`), given that
the enveloping algebra of `Ω(Q)` on `T` is `𝓑`. -/
theorem orth_sqTwistNoCommon (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    (hB : (envAlg (sqRep (omegaG Q)) : Set (Module.End K Mt)) = orthAlg Q)
    {e : ℕ} (hK : Fintype.card K = 2 ^ e) (i j : ℕ) (hij : i < j) (hje : j < e) :
    SqTwistNoCommon (AlgebraicClosure K) (omegaG Q) i j := by
  obtain ⟨c, L, hc⟩ := richChain_sqRep Q hV hS hB
  have hl : ¬Cited.eqTwistLinked 2 (ClForm.orthogonal Q) i false false j false false := by
    change ¬i ≡ j [MOD Nat.log 2 (Fintype.card K)]
    rw [hK, Nat.log_pow (by norm_num), Nat.ModEq, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hje]
    omega
  intro N P N' P'
  exact noCommon_of_richChains (matPairRep_ιm _ Q i) (matPairRep_ιm _ Q j)
    (richChain_twist _ (clPairRep_eq_twist Q i) hc) (richChain_twist _ (clPairRep_eq_twist Q j) hc)
    (fun t s hs hnt hs' hiso => Cited.steinberg_eqTwist_disjoint (ClForm.orthogonal Q) hV hS
      i false false j false false hl _ _ _ _ hs hnt hs' hiso) N P N' P'

end GroupIso.W4ImgR
