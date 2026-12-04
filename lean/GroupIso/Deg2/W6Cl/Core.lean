import GroupIso.Deg2.W6Cl.Semilin

/-!
# The scalar-shift equations over the defining field

The core of the count of the scalar-shift tuples in odd characteristic (`family:projected-equation-construction`;
`family:scalar-shifts`). A summand `Hom_L(X, X)` of a target model over a subfield
`e : L → K` of the defining field `K` of a classical factor, with `X` a natural, dual or twisted
module up to restriction of scalars (`family:odd-target-models`), gives, after
the identification `Q` of `X` with `K^n` (intertwining the action `G` of the factor with its twist
`twD`), an equation for an element `Z` of the double commutant of `G`:
`Q Z Q⁻¹ X = (Y + e(λ)) Q Z Q⁻¹`, with `X`, `Y` only `L`-linear. `kcore` turns it into an equation
`Z A = (B + κ(λ)) Z` over `K`, with `A`, `B`, `κ` independent of `Z` and `λ` and `κ` injective: by
`exists_semilinear`, `Q Z Q⁻¹ = S Z S⁻¹` for a `σ`-semilinear bijection `S`; conjugating by `S`
and taking the `K`-linear parts (`semiPart` for `K / σ⁻¹(e(L))`) gives the equation, with
`κ = σ⁻¹ ∘ e`. The same holds for the transposed equation of dual summands.
-/

namespace GroupIso.W6Cl

open Module Matrix

section Core

variable {K : Type} [Field K] {n : ℕ} {ι : Type*}

/-- A `K`-linear additive map of `K^n`, as a matrix. -/
noncomputable def addMatK (X : (Fin n → K) →+ (Fin n → K)) : Matrix (Fin n) (Fin n) K :=
  of fun r c => X (Pi.single c 1) r

theorem addMatK_mulVec {X : (Fin n → K) →+ (Fin n → K)} (hX : ∀ (κ : K) v, X (κ • v) = κ • X v)
    (v : Fin n → K) : addMatK X *ᵥ v = X v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  funext r
  simp only [mulVec, dotProduct, addMatK, of_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : Pi.single c (v c) = v c • (Pi.single c (1 : K) : Fin n → K) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, hX, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem matrix_eq_of_mulVec {A B : Matrix (Fin n) (Fin n) K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext r c
  have := congrFun (h (Pi.single c 1)) r
  simpa [mulVec_single] using this

/-- **The scalar-shift equation over the defining field** (`family:projected-equation-construction`, `family:scalar-shifts`). For a bijection `Q` of `K^n` intertwining an irreducible family `G` with `twD`, and
additive maps `X`, `Y` commuting with the scalars of a subfield `e(L)`, there are matrices `A`, `B`
and an injective `κ : L → K` such that every matrix `Z` commuting with all additive maps that
commute with `G` satisfies: `Q Z Q⁻¹ X = (Y + e(λ)) Q Z Q⁻¹` implies `Z A = (B + κ(λ)) Z`, and
`X Q Z Q⁻¹ = Q Z Q⁻¹ (Y + e(λ))` implies `A Z = Z (B + κ(λ))`. -/
theorem kcore [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p] {L : Type} [Field L] (e : L →+* K)
    (G twD : ι → Matrix (Fin n) (Fin n) K) (hirr : GroupIso.Classical.P6Ext.IrredFam G)
    (Q : (Fin n → K) ≃+ (Fin n → K)) (hQ : ∀ i v, Q (G i *ᵥ v) = twD i *ᵥ Q v)
    (X Y : (Fin n → K) →+ (Fin n → K)) (hX : ∀ c v, X (e c • v) = e c • X v)
    (hY : ∀ c v, Y (e c • v) = e c • Y v) :
    ∃ (A B : Matrix (Fin n) (Fin n) K) (κ : L → K), Function.Injective κ ∧
      ∀ Z : Matrix (Fin n) (Fin n) K,
        (∀ R : (Fin n → K) →+ (Fin n → K), (∀ i v, R (G i *ᵥ v) = G i *ᵥ R v) →
          ∀ v, R (Z *ᵥ v) = Z *ᵥ R v) → ∀ l : L,
        ((∀ v, Q (Z *ᵥ Q.symm (X v)) = Y (Q (Z *ᵥ Q.symm v)) + e l • Q (Z *ᵥ Q.symm v)) →
          Z * A = (B + κ l • 1) * Z) ∧
        ((∀ v, X (Q (Z *ᵥ Q.symm v)) = Q (Z *ᵥ Q.symm (Y v + e l • v))) →
          A * Z = Z * (B + κ l • 1)) := by
  obtain ⟨σ, S, R, hS, hR, hSQR⟩ := exists_semilinear p G twD hirr Q hQ
  -- the twisted embedding `e' = σ⁻¹ ∘ e`
  set e' : L →+* K := σ.symm.toRingHom.comp e with he'
  let : Algebra L K := e'.toAlgebra
  have : Finite L := Finite.of_injective e e.injective
  set b := Module.finBasis L K
  have hSinv : ∀ (κ : K) v, S.symm (κ • v) = σ.symm κ • S.symm v := by
    intro κ v
    apply S.injective
    rw [hS, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  -- conjugated maps
  set X' : (Fin n → K) →+ (Fin n → K) :=
    S.symm.toAddMonoidHom.comp (X.comp S.toAddMonoidHom) with hX'
  set Y' : (Fin n → K) →+ (Fin n → K) :=
    S.symm.toAddMonoidHom.comp (Y.comp S.toAddMonoidHom) with hY'
  have hlin : ∀ {W : (Fin n → K) →+ (Fin n → K)}, (∀ c v, W (e c • v) = e c • W v) →
      KLin L K (S.symm.toAddMonoidHom.comp (W.comp S.toAddMonoidHom)) := by
    intro W hW c v
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    have h1 : algebraMap L K c = σ.symm (e c) := rfl
    rw [h1, hS, RingEquiv.apply_symm_apply, hW, hSinv]
  have hlinX := hlin hX
  have hlinY := hlin hY
  have hKX : ∀ (κ : K) v, semiHom b (RingHom.id K) X' (κ • v) = κ • semiHom b (RingHom.id K) X' v :=
    fun κ v => semiPart_smul b (σ := RingHom.id K) (fun _ => rfl) hlinX κ v
  have hKY : ∀ (κ : K) v, semiHom b (RingHom.id K) Y' (κ • v) = κ • semiHom b (RingHom.id K) Y' v :=
    fun κ v => semiPart_smul b (σ := RingHom.id K) (fun _ => rfl) hlinY κ v
  refine ⟨addMatK (semiHom b (RingHom.id K) X'), addMatK (semiHom b (RingHom.id K) Y'), e',
    e'.injective, fun Z hZ l => ?_⟩
  have hZK : ∀ (κ : K) v, Z *ᵥ (κ • v) = κ • (Z *ᵥ v) := fun κ v => mulVec_smul Z κ v
  set ZL : (Fin n → K) →+ (Fin n → K) := (Matrix.mulVecLin Z).toAddMonoidHom
  have hZL : ∀ (κ : K) v, ZL (κ • v) = κ • ZL v := hZK
  have hsc : ∀ c : K, ∀ v, semiPart b (RingHom.id K) (c • ZL) v = c • ZL v := fun c v =>
    semiPart_id_of_linear b (fun κ w => by
      simp only [AddMonoidHom.smul_apply]; rw [hZL, smul_comm]) v
  -- `Q Z Q⁻¹ = S Z S⁻¹`
  have hRinv : ∀ i v, R.symm (G i *ᵥ v) = G i *ᵥ R.symm v := by
    intro i v
    apply R.injective
    rw [hR, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hQS : ∀ w, Q (Z *ᵥ Q.symm w) = S (Z *ᵥ S.symm w) := by
    intro w
    have h1 : Q.symm w = R (S.symm w) := by
      apply Q.injective
      rw [AddEquiv.apply_symm_apply, ← hSQR, AddEquiv.apply_symm_apply]
    have h2 := hZ R.toAddMonoidHom hR (S.symm w)
    simp only [AddEquiv.coe_toAddMonoidHom] at h2
    rw [h1, ← h2, hSQR]
  constructor
  · intro H
    -- the equation after conjugation by `S`
    have h2 : ∀ u, Z *ᵥ X' u = Y' (Z *ᵥ u) + e' l • (Z *ᵥ u) := by
      intro u
      have := congrArg S.symm (H (S u))
      simp only [hQS, AddEquiv.symm_apply_apply, map_add, hSinv] at this
      exact this
    have h3 : (ZL.comp X') = Y'.comp ZL + e' l • ZL := AddMonoidHom.ext fun u => h2 u
    refine matrix_eq_of_mulVec fun u => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, addMatK_mulVec hKX, add_mulVec, addMatK_mulVec hKY,
      smul_mulVec, one_mulVec]
    have h4 := congrArg (fun F => semiPart b (RingHom.id K) F u) h3
    rw [semiPart_add_map, semiPart_comp_left b _ X' (Y := ZL) hZL,
      semiPart_comp_right b _ Y' (Y' := ZL) hZL, hsc] at h4
    exact h4
  · intro H
    have h2 : ∀ u, X' (Z *ᵥ u) = Z *ᵥ (Y' u + e' l • u) := by
      intro u
      have h5 : S.symm (Y (S u) + e l • S u) = Y' u + e' l • u := by
        rw [map_add, hSinv, AddEquiv.symm_apply_apply]; rfl
      have := congrArg S.symm (H (S u))
      rw [hQS, hQS, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, h5] at this
      exact this
    have h3 : (X'.comp ZL) = ZL.comp Y' + e' l • ZL := AddMonoidHom.ext fun u => by
      show X' (Z *ᵥ u) = Z *ᵥ Y' u + e' l • (Z *ᵥ u)
      rw [h2, mulVec_add, mulVec_smul]
    refine matrix_eq_of_mulVec fun u => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, addMatK_mulVec hKX, add_mulVec, addMatK_mulVec hKY,
      smul_mulVec, one_mulVec, mulVec_add, mulVec_smul]
    have h4 := congrArg (fun F => semiPart b (RingHom.id K) F u) h3
    rw [semiPart_add_map, semiPart_comp_right b _ X' (Y' := ZL) hZL,
      semiPart_comp_left b _ Y' (Y := ZL) hZL, hsc] at h4
    exact h4

end Core

/-! ### The dual of a restriction of scalars -/

section TraceDualMap

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n d : ℕ}

/-- **The trace-dual identification** (`family:projected-equation-construction`, "use its `F_p`-coordinates obtained
from a trace-dual basis"): for an additive bijection `ψ : K^n → F_p^d`, an additive bijection
`Γ : K^n → F_p^d` with `Γ(w) · ψ(v) = Tr(w · v)`; it carries transposes over `K` to transposes over
`F_p`: if `N ψ = ψ Y`, then `Nᵀ Γ = Γ Yᵀ`. -/
theorem exists_traceDual (ψ : (Fin n → K) ≃+ (Fin d → ZMod p)) :
    ∃ Γ : (Fin n → K) ≃+ (Fin d → ZMod p), ∀ (Y : Matrix (Fin n) (Fin n) K)
      (N : Matrix (Fin d) (Fin d) (ZMod p)), (∀ v, N *ᵥ ψ v = ψ (Y *ᵥ v)) →
        ∀ w, Nᵀ *ᵥ Γ w = Γ (Yᵀ *ᵥ w) := by
  let := ZMod.algebra K p
  set tr : K →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) K
  set Γf : (Fin n → K) → (Fin d → ZMod p) := fun w k => tr (w ⬝ᵥ ψ.symm (Pi.single k 1))
  have hΓadd : ∀ w w', Γf (w + w') = Γf w + Γf w' := by
    intro w w'; funext k; simp [Γf, add_dotProduct]
  -- the defining property
  have hψs : ∀ (c : ZMod p) (z : Fin d → ZMod p), ψ.symm (c • z) = c.val • ψ.symm z := by
    intro c z
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have htrn : ∀ (m : ℕ) (x : K), tr (m • x) = m • tr x := fun m x => map_nsmul tr m x
  have hprop : ∀ w z, Γf w ⬝ᵥ z = tr (w ⬝ᵥ ψ.symm z) := by
    intro w z
    have hz : z = ∑ k, z k • (Pi.single k 1 : Fin d → ZMod p) := by
      conv_lhs => rw [← Finset.univ_sum_single z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    calc Γf w ⬝ᵥ z = ∑ k, z k * tr (w ⬝ᵥ ψ.symm (Pi.single k 1)) := by
          simp only [dotProduct, Γf, mul_comm]
      _ = ∑ k, tr (w ⬝ᵥ ψ.symm (z k • Pi.single k 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hψs, dotProduct_smul, htrn, nsmul_eq_mul, ZMod.natCast_zmod_val]
      _ = tr (w ⬝ᵥ ψ.symm z) := by
          conv_rhs => rw [hz]
          rw [map_sum, dotProduct_sum, map_sum]
  -- injectivity
  have hinj : Function.Injective Γf := by
    intro w w' h
    have h0 : ∀ v, tr ((w - w') ⬝ᵥ v) = 0 := by
      intro v
      have e1 := hprop w (ψ v)
      have e2 := hprop w' (ψ v)
      rw [AddEquiv.symm_apply_apply] at e1 e2
      rw [sub_dotProduct, map_sub, ← e1, ← e2, h, sub_self]
    funext i
    rw [← sub_eq_zero]
    refine (traceForm_nondegenerate (ZMod p) K).1 _ fun c => ?_
    have := h0 (Pi.single i c)
    rwa [dotProduct_single, Pi.sub_apply] at this
  have hbij : Function.Bijective Γf := by
    refine (Fintype.bijective_iff_injective_and_card Γf).2 ⟨hinj, ?_⟩
    exact Fintype.card_congr ψ.toEquiv
  set Γ : (Fin n → K) ≃+ (Fin d → ZMod p) :=
    AddEquiv.ofBijective (({ toFun := Γf, map_zero' := by funext k; simp [Γf], map_add' := hΓadd } :
      (Fin n → K) →+ (Fin d → ZMod p))) hbij
  refine ⟨Γ, fun Y N hN w => ?_⟩
  have hdot : ∀ z, (Nᵀ *ᵥ Γ w) ⬝ᵥ z = Γ (Yᵀ *ᵥ w) ⬝ᵥ z := by
    intro z
    obtain ⟨v, rfl⟩ := ψ.surjective z
    show (Nᵀ *ᵥ Γf w) ⬝ᵥ ψ v = Γf (Yᵀ *ᵥ w) ⬝ᵥ ψ v
    rw [mulVec_transpose, ← dotProduct_mulVec, hN, hprop, hprop, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, dotProduct_mulVec, mulVec_transpose]
  funext k
  have := hdot (Pi.single k 1)
  simpa [dotProduct_single] using this

end TraceDualMap

end GroupIso.W6Cl
