import GroupIso.Classical.W6CubH1.Core
import GroupIso.Classical.W6CubH1.SUCoords
import GroupIso.Classical.C2BA.SUAdjBase
import GroupIso.Classical.OddWhole.UnitaryTransport

/-!
# The even-dimensional unitary parabolic (wave 6, key `CubH1`)

The even-dimensional case of `GroupIso.Classical.su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`),
namespace `GroupIso.W6CubH1`: "For `n = 2m` put `A = K^m` and write `V = A ⊕ A^{σ,*}` ... The
Levi subgroup of `P` is `L' = {g ∈ GL(m, K) : det(g) ∈ F_{2^f}^*}`, and its abelian radical
`U ⊴ P` consists of `u(Z)`, `Z + Z^† = 0` ... A first nonzero weight of `c|_U` is an additive
`L'`-equivariant map from one of the whole quadratic products `S = A^{[a]} ⊗ A^{[a+f]}` to
`(T/J(T))_d`. But `Hom_{L'}(S, T_d) = 0`, `Ext^1_{L'}(S, J_d) = 0`." In hyperbolic coordinates
adapted to `W` (`exists_hyp_coords`) the stabilizer of `W` in `SU(σ, H)` is conjugate to the Siegel
parabolic `P6bC2BA.parU` = `levU(L') uU(Herm)` (`P6bC2BA.parU_decomp`), the radical is
parametrized by `X ↦ u(X + X^†)` with `A (X + X^†) A^† = A X (A^{[f]})ᵀ + (…)^†`, and each factor
`V^{[r]}` (`V^{[r]*}`) splits into the blocks `A^{[r]} ⊕ A^{[r+f]*}` (`A^{[r+f]} ⊕ A^{[r]*}`).
`block_core` applies (`su_even_core`).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` and the injectivity of the pairing
map are hypotheses, supplied in `Pairing/CubicB.lean`).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W5CubH1 GroupIso.Classical.P6Sym GroupIso.Classical.P6bC2BA Matrix
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_one cT_zero suI mem_suI detK0 conjGL
  conjGL_val conjGL_mem cT_inv_conj suI_eq_suG)
open scoped TensorProduct

variable {K : Type} [Field K]

/-- A Hermitian matrix is `X + X^†` in characteristic two. -/
theorem herm_eq_add_cT [CharP K 2] {m : ℕ} (σ : K ≃+* K) {θ : K}
    (hθ : θ + σ θ = 1) {Z : Matrix (Fin m) (Fin m) K} (hZ : cT σ Z = Z) :
    ∃ X : Matrix (Fin m) (Fin m) K, Z = X + cT σ X := by
  classical
  refine ⟨Matrix.of fun i j => if i < j then Z i j else if i = j then θ * Z i i else 0, ?_⟩
  ext i j
  have hZij : ∀ i j, σ (Z j i) = Z i j := fun i j => by
    have := congrFun (congrFun hZ i) j
    rwa [cT_apply] at this
  simp only [Matrix.add_apply, cT_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le, h.ne']
  · simp only [lt_irrefl, ite_false, ite_true, map_mul]
    rw [hZij i i]
    have : θ * Z i i + σ θ * Z i i = (θ + σ θ) * Z i i := by ring
    rw [this, hθ, one_mul]
  · simp [h, not_lt.2 h.le, h.ne', hZij]

/-- The representation of `SU(σ, H)` on `V^{[r]}` or `V^{[r]*}`. -/
noncomputable abbrev suRep [CharP K 2] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (s : ℕ × Bool) :
    Representation K (suG σ H) (Fin n → K) :=
  (matRep (twistDualHom 2 n s.1 s.2)).comp (suG σ H).subtype

/-- Block upper triangular matrices preserve the first half. -/
theorem parU_mulVec_inr {m : ℕ} {h : Matrix (Ix m) (Ix m) K} (hh : h.toBlocks₂₁ = 0)
    {y : Ix m → K} (hy : ∀ j, y (Sum.inr j) = 0) (j : Fin m) : (h *ᵥ y) (Sum.inr j) = 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hy, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun (congrFun hh j) i
  simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this
  rw [this, zero_mul]

variable [Fintype K] [CharP K 2]

section Blk

variable {m f : ℕ} (σ : K ≃+* K) (hσf : ∀ x, σ x = iterateFrobenius K 2 f x) (r : ℕ)
include hσf

omit [Fintype K] in
theorem frob_sigma (x : K) :
    iterateFrobenius K 2 r (σ x) = iterateFrobenius K 2 (r + f) x := by
  rw [hσf, P6Sym.iterateFrobenius_comp_apply, add_comm]

omit [Fintype K] in
theorem blk_levU_nd (A : GL (Fin m) K) (y : Ix m → K) :
    (levUMat σ A).map (iterateFrobenius K 2 r) *ᵥ y =
      Sum.elim (tw r A *ᵥ (y ∘ Sum.inl))
        ((((twistHom 2 m (r + f) A)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ
          (y ∘ Sum.inr)) := by
  rw [levUMat, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec]
  simp only [Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec, add_zero, zero_add]
  congr 2
  rw [← map_inv]
  ext i j
  rw [Matrix.transpose_apply]
  change iterateFrobenius K 2 r (σ (((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) j i)) =
    iterateFrobenius K 2 (r + f) (((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) j i)
  exact frob_sigma σ hσf r _

omit [Fintype K] in
theorem blk_levU_d (A : GL (Fin m) K) (y : Ix m → K) :
    ((levUMat σ A⁻¹).map (iterateFrobenius K 2 r))ᵀ *ᵥ y =
      Sum.elim ((((twistHom 2 m r A)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ
          (y ∘ Sum.inl)) (tw (r + f) A *ᵥ (y ∘ Sum.inr)) := by
  rw [levUMat, Matrix.fromBlocks_map, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.map_zero _ (map_zero _), Matrix.transpose_zero, Matrix.zero_mulVec, add_zero,
    zero_add, inv_inv]
  congr 2
  ext i j
  rw [Matrix.transpose_apply, Matrix.map_apply, cT_apply, frob_sigma σ hσf]
  rfl

omit hσf [Fintype K] in
theorem blk_u_nd (Z : Matrix (Fin m) (Fin m) K) (y : Ix m → K) :
    (uMat m Z).map (iterateFrobenius K 2 r) *ᵥ y =
      Sum.elim (y ∘ Sum.inl + Z.map (iterateFrobenius K 2 r) *ᵥ (y ∘ Sum.inr)) (y ∘ Sum.inr) := by
  rw [uMat, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec]
  simp [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]

omit hσf [Fintype K] in
theorem blk_u_d (Z : Matrix (Fin m) (Fin m) K) (y : Ix m → K) :
    ((uMat m (-Z)).map (iterateFrobenius K 2 r))ᵀ *ᵥ y =
      Sum.elim (y ∘ Sum.inl) (((-Z).map (iterateFrobenius K 2 r))ᵀ *ᵥ (y ∘ Sum.inl) +
        y ∘ Sum.inr) := by
  rw [uMat, Matrix.fromBlocks_map, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]

end Blk

/-- **The even-dimensional unitary parabolic** (`tensor:su-cubic-cohomology`): for a maximal totally
isotropic subspace `W` of a nondegenerate Hermitian space of dimension `n = m + m`,
`H^1(P, T/J(T)) = 0` for the stabilizer `P` of `W` in `SU(σ, H)`, given `tensor:gl-cohomology` for
the Levi subgroups and the injectivity of the pairing map. -/
theorem su_even_core {f n : ℕ} (hf : 1 ≤ f) (hK : Fintype.card K = 2 ^ (2 * f)) (σ : K ≃+* K)
    (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid) {m : ℕ} (hn : n = m + m)
    (hm : 12 ≤ m) (hGL : ∀ L0 : Subgroup (GL (Fin m) K), slG K m ≤ L0 → GLInputs L0)
    (sl : Fin 3 → ℕ × Bool) (W : Submodule K (Fin n → K)) (hW : IsMaxTotIso σ H W)
    (hinj : Function.Injective
      (pairingMap (suRep σ H (sl 0)) (suRep σ H (sl 1)) (suRep σ H (sl 2)))) :
    H1QuotZero ((cubeRep (suRep σ H (sl 0)) (suRep σ H (sl 1)) (suRep σ H (sl 2))).comp
        (suStab σ H W).subtype) ⊤
      (pairingSub (suRep σ H (sl 0)) (suRep σ H (sl 1)) (suRep σ H (sl 2))).toAddSubgroup := by
  obtain ⟨Q, Q', h1, h2, hG, hmemW⟩ := exists_hyp_coords σ H hV hK hf hn hW
  have hV' := hV
  obtain ⟨hσ1, hσσ, hH, hHu⟩ := hV'
  obtain ⟨θ, hθ⟩ := exists_add_inv_eq_one₂ σ hσ1 hσσ
  have hσf : ∀ x, σ x = iterateFrobenius K 2 f x := fun x => by
    rw [sigma_eq_pow σ hσ1 hσσ hK, iterateFrobenius_def]
  have hG' : cT σ Q' * hypH m * Q' = H := cT_inv_conj h2 hG
  -- the conjugation `g ↦ Q g Q'` from `SU(σ, hypH)` to `SU(σ, H)`
  set Ψ : GL (Ix m) K →* GL (Fin n) K := conjGL Q' Q h2 h1 with hΨdef
  have hΨv : ∀ g, ((Ψ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Q * (g : Matrix (Ix m) (Ix m) K) * Q' := fun _ => rfl
  have hΨmem : ∀ g ∈ su0 m σ, Ψ g ∈ suG σ H := fun g hg => by
    rw [← suI_eq_suG]
    exact conjGL_mem h2 h1 hG' hg
  have hkey : ∀ g : su0 m σ, g ∈ parU m σ → ∀ v, v ∈ W →
      ((Ψ (g : GL (Ix m) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W := by
    intro g hg v hv
    rw [hmemW] at hv ⊢
    intro j
    rw [hΨv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      ← Matrix.mulVec_mulVec]
    exact parU_mulVec_inr hg hv j
  have hstab : ∀ g : su0 m σ, g ∈ parU m σ → ∀ v, v ∈ W ↔
      ((Ψ (g : GL (Ix m) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W := by
    intro g hg v
    refine ⟨hkey g hg v, fun hv => ?_⟩
    have := hkey g⁻¹ ((parU m σ).inv_mem hg) _ hv
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, Subgroup.coe_inv, map_inv, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec] at this
  let Φ : parU m σ →* suStab σ H W :=
    { toFun := fun h => ⟨⟨Ψ ((h : su0 m σ) : GL (Ix m) K), hΨmem _ (h : su0 m σ).2⟩,
        hstab h h.2⟩
      map_one' := Subtype.ext (Subtype.ext (map_one Ψ))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul Ψ _ _)) }
  have hΦv : ∀ h : parU m σ, (((Φ h : suStab σ H W) : suG σ H) : GL (Fin n) K) =
      Ψ ((h : su0 m σ) : GL (Ix m) K) := fun _ => rfl
  -- the Levi and the radical
  set L0 := detK0 m σ
  have hSL : slG K m ≤ L0 := fun A hA => by
    have h1' : (A : Matrix (Fin m) (Fin m) K).det = 1 := by
      have := congrArg (fun u : Kˣ => (u : K)) (MonoidHom.mem_ker.1 hA)
      simpa using this
    change σ (A : Matrix (Fin m) (Fin m) K).det = (A : Matrix (Fin m) (Fin m) K).det
    rw [h1', map_one]
  set ℓ : L0 →* suStab σ H W :=
    Φ.comp ((levU hσσ).codRestrict (parU m σ) (levU_mem_parU hσσ)) with hℓ
  have hZmem : ∀ X : Matrix (Fin m) (Fin m) K, X + cT σ X ∈ hermS m σ := fun X => by
    change cT σ (X + cT σ X) = X + cT σ X
    rw [cT_add, P6Unit.cT_cT hσσ, add_comm]
  set υ : Matrix (Fin m) (Fin m) K → suStab σ H W :=
    fun X => Φ ⟨uU σ (Multiplicative.ofAdd ⟨X + cT σ X, hZmem X⟩), uU_mem_parU _⟩ with hυdef
  have hυ : ∀ X Y, υ (X + Y) = υ X * υ Y := by
    intro X Y
    simp only [hυdef, ← map_mul]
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
  have hconj : ∀ A X, ℓ A * υ X * (ℓ A)⁻¹ = υ ((A : GL (Fin m) K) * X *
      (tw f (A : GL (Fin m) K))ᵀ) := by
    intro A X
    simp only [hℓ, hυdef, MonoidHom.coe_comp, Function.comp_apply, ← map_mul, ← map_inv]
    congr 1
    apply Subtype.ext
    change levU hσσ A * uU σ (Multiplicative.ofAdd ⟨X + cT σ X, hZmem X⟩) * (levU hσσ A)⁻¹ = _
    rw [mul_inv_eq_iff_eq_mul, levU_mul_uU]
    congr 3
    apply Subtype.ext
    simp only [hermConj]
    rw [← hcTA, cT_mul, cT_mul, P6Unit.cT_cT hσσ, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  have hdec : ∀ g, ∃ A X, g = ℓ A * υ X := by
    intro g
    set h₀ := conjGL Q Q' h1 h2 (((g : suG σ H) : GL (Fin n) K))
    have hh₀ : h₀ ∈ su0 m σ := conjGL_mem h1 h2 hG (by rw [suI_eq_suG]; exact (g : suG σ H).2)
    have hpar : (⟨h₀, hh₀⟩ : su0 m σ) ∈ parU m σ := by
      change ((h₀ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).toBlocks₂₁ = 0
      ext j i
      have hw : Q *ᵥ Pi.single (Sum.inl i) 1 ∈ W := by
        rw [hmemW, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
        intro k
        simp
      have hgw := (g.2 _).1 hw
      rw [hmemW] at hgw
      have := hgw j
      simp only [Matrix.mulVec_mulVec] at this
      simpa [Matrix.toBlocks₂₁, h₀, Matrix.mulVec_single_one, Matrix.mul_assoc] using this
    obtain ⟨A, Z, hAZ⟩ := parU_decomp hσσ hpar
    obtain ⟨X, hX⟩ := herm_eq_add_cT σ hθ Z.2
    have hZ' : Z = ⟨X + cT σ X, hZmem X⟩ := Subtype.ext hX
    rw [hZ'] at hAZ
    refine ⟨A, X, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    simp only [hℓ, hυdef, MonoidHom.coe_comp, Function.comp_apply, hΦv,
      MonoidHom.codRestrict_apply]
    rw [← map_mul, show (levU hσσ A : GL (Ix m) K) *
        (uU σ (Multiplicative.ofAdd ⟨X + cT σ X, hZmem X⟩) : GL (Ix m) K) = h₀ by
      have := congrArg (fun x : su0 m σ => (x : GL (Ix m) K)) hAZ
      simp only [Subgroup.coe_mul] at this
      exact this.symm]
    apply Units.ext
    rw [hΨv]
    change _ = Q * (Q' * _ * Q) * Q'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  -- block coordinates of the three factors
  have hℓv : ∀ A : L0, ((((suStab σ H W).subtype.comp ℓ) A : suG σ H) : GL (Fin n) K) =
      Ψ (levUGL σ (A : GL (Fin m) K)) := fun _ => rfl
  have hυv : ∀ X, (((suStab σ H W).subtype (υ X) : suG σ H) : GL (Fin n) K) =
      Ψ ((uU σ (Multiplicative.ofAdd ⟨X + cT σ X, hZmem X⟩) : su0 m σ) : GL (Ix m) K) :=
    fun _ => rfl
  have hblk : ∀ s : ℕ × Bool, ∃ (e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (Fin m → K)) (a b : ℕ),
      IsBlock L0 ((suRep σ H s).comp ((suStab σ H W).subtype.comp ℓ)) e a b ∧
      ∀ X, ∃ Nm : (Fin m → K) →ₗ[K] (Fin m → K),
        ∀ v, e (suRep σ H s ((suStab σ H W).subtype (υ X)) v) = ((e v).1 + Nm (e v).2, (e v).2) := by
    rintro ⟨r, d⟩
    have hQf : Q'.map (iterateFrobenius K 2 r) * Q.map (iterateFrobenius K 2 r) = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    have hQf' : Q.map (iterateFrobenius K 2 r) * Q'.map (iterateFrobenius K 2 r) = 1 := by
      rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    have hsplit : ∀ y : Ix m → K, Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := fun y => by
      funext c; cases c <;> rfl
    cases d
    · -- the natural module: upper block `E^{[r]}`, lower block `E^{[r+f]*}`
      let e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (Fin m → K) :=
        { toFun := fun v => ((Q'.map (iterateFrobenius K 2 r) *ᵥ v) ∘ Sum.inl,
            (Q'.map (iterateFrobenius K 2 r) *ᵥ v) ∘ Sum.inr)
          invFun := fun x => Q.map (iterateFrobenius K 2 r) *ᵥ Sum.elim x.1 x.2
          map_add' := fun v w => by ext i <;> simp [Matrix.mulVec_add]
          map_smul' := fun c v => by ext i <;> simp [Matrix.mulVec_smul]
          left_inv := fun v => by
            simp only [hsplit, Matrix.mulVec_mulVec, hQf', Matrix.one_mulVec]
          right_inv := fun x => by
            simp only [Matrix.mulVec_mulVec, hQf, Matrix.one_mulVec]
            rfl }
      have he : ∀ (h : GL (Ix m) K) v, e (((twistDualHom 2 n r false (Ψ h) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) =
          (((h : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K 2 r) *ᵥ
            (Q'.map (iterateFrobenius K 2 r) *ᵥ v)) ∘ Sum.inl,
          ((h : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K 2 r) *ᵥ
            (Q'.map (iterateFrobenius K 2 r) *ᵥ v)) ∘ Sum.inr) := by
        intro h v
        have hT : ((twistDualHom 2 n r false (Ψ h) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
            Q.map (iterateFrobenius K 2 r) *
              (h : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K 2 r) *
                Q'.map (iterateFrobenius K 2 r) := by
          change ((Ψ h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
            (iterateFrobenius K 2 r) = _
          rw [hΨv, Matrix.map_mul, Matrix.map_mul]
        have hc : ∀ y, Q'.map (iterateFrobenius K 2 r) *ᵥ (Q.map (iterateFrobenius K 2 r) *ᵥ
            y) = y := fun y => by
          rw [Matrix.mulVec_mulVec, hQf, Matrix.one_mulVec]
        change ((Q'.map (iterateFrobenius K 2 r) *ᵥ (((twistDualHom 2 n r false (Ψ h) :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v)) ∘ Sum.inl, _) = _
        rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc]
      refine ⟨e, r, r + f, fun A v => ?_, fun X => ?_⟩
      · show e (((twistDualHom 2 n r false (Ψ (levUGL σ (A : GL (Fin m) K))) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) = _
        rw [he]
        change (((levUMat σ (A : GL (Fin m) K)).map (iterateFrobenius K 2 r) *ᵥ _) ∘ Sum.inl,
          ((levUMat σ (A : GL (Fin m) K)).map (iterateFrobenius K 2 r) *ᵥ _) ∘ Sum.inr) = _
        rw [blk_levU_nd σ hσf]
        rfl
      · refine ⟨Matrix.toLin' ((X + cT σ X).map (iterateFrobenius K 2 r)), fun v => ?_⟩
        show e (((twistDualHom 2 n r false (Ψ ((uU σ (Multiplicative.ofAdd
          ⟨X + cT σ X, hZmem X⟩) : su0 m σ) : GL (Ix m) K)) : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ v) = _
        rw [he]
        change (((uMat m (X + cT σ X)).map (iterateFrobenius K 2 r) *ᵥ _) ∘ Sum.inl,
          ((uMat m (X + cT σ X)).map (iterateFrobenius K 2 r) *ᵥ _) ∘ Sum.inr) = _
        rw [blk_u_nd]
        rfl
    · -- the dual module: upper block `E^{[r+f]}`, lower block `E^{[r]*}`
      let e : (Fin n → K) ≃ₗ[K] (Fin m → K) × (Fin m → K) :=
        { toFun := fun v => (((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ v) ∘ Sum.inr,
            ((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ v) ∘ Sum.inl)
          invFun := fun x => (Q'.map (iterateFrobenius K 2 r))ᵀ *ᵥ Sum.elim x.2 x.1
          map_add' := fun v w => by ext i <;> simp [Matrix.mulVec_add]
          map_smul' := fun c v => by ext i <;> simp [Matrix.mulVec_smul]
          left_inv := fun v => by
            simp only [hsplit, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQf',
              Matrix.transpose_one, Matrix.one_mulVec]
          right_inv := fun x => by
            simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQf, Matrix.transpose_one,
              Matrix.one_mulVec]
            rfl }
      have he : ∀ (h : GL (Ix m) K) v, e (((twistDualHom 2 n r true (Ψ h) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) =
          (((((h⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K 2 r))ᵀ *ᵥ
            ((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ v)) ∘ Sum.inr,
          ((((h⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K).map (iterateFrobenius K 2 r))ᵀ *ᵥ
            ((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ v)) ∘ Sum.inl) := by
        intro h v
        have hT : ((twistDualHom 2 n r true (Ψ h) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
            (Q'.map (iterateFrobenius K 2 r))ᵀ *
              ((((h⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)).map (iterateFrobenius K 2 r))ᵀ *
                (Q.map (iterateFrobenius K 2 r))ᵀ := by
          change ((((twistHom 2 n r (Ψ h))⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)ᵀ = _
          rw [← map_inv, ← map_inv]
          change ((((Ψ h⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K).map
            (iterateFrobenius K 2 r))ᵀ = _
          rw [hΨv, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.mul_assoc]
        have hc : ∀ y, (Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ ((Q'.map (iterateFrobenius K 2 r))ᵀ *ᵥ
            y) = y := fun y => by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQf, Matrix.transpose_one,
            Matrix.one_mulVec]
        change (((Q.map (iterateFrobenius K 2 r))ᵀ *ᵥ (((twistDualHom 2 n r true (Ψ h) :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v)) ∘ Sum.inr, _) = _
        rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc]
      refine ⟨e, r + f, r, fun A v => ?_, fun X => ?_⟩
      · show e (((twistDualHom 2 n r true (Ψ (levUGL σ (A : GL (Fin m) K))) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) *ᵥ v) = _
        rw [he, ← map_inv]
        change ((((levUMat σ (A : GL (Fin m) K)⁻¹).map (iterateFrobenius K 2 r))ᵀ *ᵥ _) ∘ Sum.inr,
          (((levUMat σ (A : GL (Fin m) K)⁻¹).map (iterateFrobenius K 2 r))ᵀ *ᵥ _) ∘ Sum.inl) = _
        rw [blk_levU_d σ hσf]
        rfl
      · refine ⟨Matrix.toLin' ((-(X + cT σ X)).map (iterateFrobenius K 2 r))ᵀ, fun v => ?_⟩
        show e (((twistDualHom 2 n r true (Ψ ((uU σ (Multiplicative.ofAdd
          ⟨X + cT σ X, hZmem X⟩) : su0 m σ) : GL (Ix m) K)) : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K) *ᵥ v) = _
        rw [he, ← Subgroup.coe_inv, ← map_inv, ← ofAdd_neg]
        change ((((uMat m (-(X + cT σ X))).map (iterateFrobenius K 2 r))ᵀ *ᵥ _) ∘ Sum.inr,
          (((uMat m (-(X + cT σ X))).map (iterateFrobenius K 2 r))ᵀ *ᵥ _) ∘ Sum.inl) = _
        rw [blk_u_d]
        simp only [Sum.elim_comp_inr, Sum.elim_comp_inl, Matrix.toLin'_apply]
        exact Prod.ext (add_comm _ _) rfl
  obtain ⟨e₁, a₁, b₁, hb₁, hr₁⟩ := hblk (sl 0)
  obtain ⟨e₂, a₂, b₂, hb₂, hr₂⟩ := hblk (sl 1)
  obtain ⟨e₃, a₃, b₃, hb₃, hr₃⟩ := hblk (sl 2)
  exact block_core (by omega) hSL (hGL L0 hSL) (suRep σ H (sl 0)) (suRep σ H (sl 1))
    (suRep σ H (sl 2)) hinj (suStab σ H W).subtype ℓ υ f hυ hconj hdec e₁ e₂ e₃ hb₁ hb₂ hb₃ hr₁
    hr₂ hr₃

end GroupIso.W6CubH1
