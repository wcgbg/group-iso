import GroupIso.ThreeTensor.Alg3.W12Ax.MSimpleM
import GroupIso.ThreeTensor.Alg3.W12Ax.MSub
import GroupIso.ThreeTensor.Alg3.W11Ax.Witness

/-!
# Actual submodules for the mixed product of `SL_n(K)` in characteristic `p > 3`

`cubic_witness_linear_mixed`: for `D = SL_n(K)` (`n ≥ 64`) over a finite field `K` of
characteristic `p > 3`, and a cubic product `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of twisted natural and
dual modules with congruent exponents, not all three natural and not all three dual, every simple
subquotient `N/P` of `T` that does not occur in degree at most two has an actual submodule
`Q ≤ T` as required by the socle argument of `cubic:socle-witness`. This is the case `p > 3` of the
mixed type-`A` product of `cubic:mixed-powers` ("split the two natural positions by
`(1 ± (12))/2`. In the symmetric summand, the top simple uses the one-dimensional weight
`ε₁ + ε₂ - ε_n`, excluding the other listed type. The alternating summand has only that other
type"), with "applying the same position constructions with `V^*` in place of `V`" (`cubic:highest-weight-setup`) for two dual positions. Proof:

* in suitable coordinates (the tensor basis, with the odd position moved last) `T` is the mixed
  product `V ⊗ V ⊗ V^*` of `SL_n(K)` (`MAct.lean`), with `h` running over `SL_n(K)`;
* `T = Tp ⊕ Tm` (symmetric and alternating in the two equal positions), with the contraction
  `con : T → V`, the insertions `insP`, `insM` of `V`, and simple layers `Kp / Ap`, `Km / Am`
  (`MSimpleP.lean`, `MSimpleM.lean`);
* every simple subquotient of `T` is a simple subquotient of `V` (hence occurs in degree one), or
  is isomorphic to `Kp / Ap` or to `Km / Am`; in the last two cases `Kp` or `Km` is the actual
  submodule (`witness_two`, `MSub.lean`).
-/

namespace GroupIso.W12Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax Matrix
open scoped TensorProduct Kronecker

/-! ## Transfer from the coordinates -/

section Transfer

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} {G W : Type*} [Group G]
  [AddCommGroup W] [Module K W]

omit [Fintype K] [DecidableEq K] in
theorem inv_comap {ρ : Representation K G W} (e : W ≃ₗ[K] (Idx n → K))
    {H : G → Matrix (Fin n) (Fin n) K} (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    (hdet : ∀ g, (H g).det = 1) {M : Submodule K (Idx n → K)} (hM : SLInvM M) :
    Inv ρ (M.comap (e : W →ₗ[K] Idx n → K)) := fun g x hx => by
  change e (ρ g x) ∈ M
  rw [he]
  exact hM _ (hdet g) _ hx

omit [Fintype K] [DecidableEq K] in
theorem simple_comap {ρ : Representation K G W} (e : W ≃ₗ[K] (Idx n → K))
    {H : G → Matrix (Fin n) (Fin n) K} (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    (hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, H g = h)
    {A B : Submodule K (Idx n → K)}
    (hsimp : ∀ Y : Submodule K (Idx n → K), SLInvM Y → A ≤ Y → Y ≤ B → Y = A ∨ Y = B)
    (X : Submodule K W) (hA : A.comap (e : W →ₗ[K] Idx n → K) ≤ X)
    (hB : X ≤ B.comap (e : W →ₗ[K] Idx n → K)) (hX : Inv ρ X) :
    X = A.comap (e : W →ₗ[K] Idx n → K) ∨ X = B.comap (e : W →ₗ[K] Idx n → K) := by
  set Y := X.map (e : W →ₗ[K] Idx n → K) with hY
  have hYinv : SLInvM Y := by
    intro h hh y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hsurj h hh
    exact ⟨ρ g x, hX g x hx, he g x⟩
  have hAY : A ≤ Y := fun y hy => ⟨e.symm y, hA (by simpa using hy), by simp⟩
  have hYB : Y ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hB hx
  have hXY : X = Y.comap (e : W →ₗ[K] Idx n → K) :=
    (Submodule.comap_map_eq_of_injective e.injective X).symm
  rcases hsimp Y hYinv hAY hYB with h | h
  · left; rw [hXY, h]
  · right; rw [hXY, h]

/-- **The mixed product in coordinates gives the witness.** If a representation `ρ` of `G` is, in
coordinates `e`, the mixed product `V ⊗ V ⊗ V^*` of `SL_n(K)` through a map `H` onto `SL_n(K)`,
and `σ` is the natural module through `H`, then every simple subquotient of `ρ` that is not of
degree type (`Deg`, implied by an isomorphism with a simple subquotient of `σ`) has an actual
submodule witness. -/
theorem witness_coords (hn : 8 ≤ n) (hq : 5 ≤ Fintype.card K) (h2 : (2 : K) ≠ 0)
    (ρ : Representation K G W) (σ : Representation K G (Fin n → K)) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    (hdet : ∀ g, (H g).det = 1) (hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, H g = h)
    (hσ : ∀ g v, σ g v = H g *ᵥ v) (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have he' : ∀ g y, ρ g (e.symm y) = e.symm (actM (H g) y) := fun g y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let c : W →ₗ[K] (Fin n → K) := con ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hc : ∀ g x, c (ρ g x) = σ g (c x) := fun g x => by
    simp only [c, LinearMap.comp_apply, LinearEquiv.coe_coe, he, con_actM (hdet g), hσ]
  let π : W →ₗ[K] W := (e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ pm ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hπ : ∀ g x, π (ρ g x) = ρ g (π x) := fun g x => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, he, pm_actM, he']
  have hπker : ∀ x, π x = 0 → x ∈ Tp.comap (e : W →ₗ[K] Idx n → K) := fun x h0 => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h0
    exact mem_Tp_of_pm h2 h0
  have hπT : ∀ x, π x ∈ Tm.comap (e : W →ₗ[K] Idx n → K) := fun x => by
    change e (e.symm (pm (e x))) ∈ Tm
    rw [LinearEquiv.apply_symm_apply]
    exact pm_mem_Tm _
  have hins : ∀ s : K, ∀ g v, (e.symm : (Idx n → K) →ₗ[K] W) (insS s (σ g v)) =
      ρ g ((e.symm : (Idx n → K) →ₗ[K] W) (insS s v)) := fun s g v => by
    simp only [LinearEquiv.coe_coe, he', hσ, insS_actM (hdet g)]
  have hinj : ∀ s : K, Function.Injective
      ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insS s) := fun s =>
    e.symm.injective.comp (insS_injective (by omega) s)
  have hrange : ∀ (s : K) (A : Submodule K (Idx n → K)), A ≤ LinearMap.range (insS s) →
      A.comap (e : W →ₗ[K] Idx n → K) ≤ LinearMap.range ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insS s) := by
    intro s A hA x hx
    obtain ⟨v, hv⟩ := hA hx
    refine ⟨v, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, LinearEquiv.symm_apply_apply]
  have Hp : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insP) (Tp.comap (e : W →ₗ[K] Idx n → K)) (Kp.comap (e : W →ₗ[K] Idx n → K))
      (Ap.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Kp, inv_comap e he hdet slInv_Ap,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj 1, hins 1, hrange 1 Ap inf_le_right, ?_⟩
    exact simple_comap e he hsurj (fun Y hY h1 h3 => simple_P hn hq h2 hY h1 h3)
  have Hm : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insM) (Tm.comap (e : W →ₗ[K] Idx n → K)) (Km.comap (e : W →ₗ[K] Idx n → K))
      (Am.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Km, inv_comap e he hdet slInv_Am,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj (-1), hins (-1), hrange (-1) Am inf_le_right, ?_⟩
    exact simple_comap e he hsurj (fun Y hY h1 h3 => simple_M hn hq h2 hY h1 h3)
  exact witness_two Deg hDeg hc (inv_comap e he hdet slInv_Tp) π hπ hπker hπT Hp Hm hs hnd

end Transfer

/-! ## Degree one -/

section DegOne

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)} {W : Type} [AddCommGroup W] [Module K W]

/-- `V ⊗ K^1 ≅ V`. -/
noncomputable def ridOne (m : ℕ) : ((Fin m → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin m → K) :=
  (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K)).trans
    (TensorProduct.rid K _)

theorem ridOne_tmul (m : ℕ) (v : Fin m → K) (w : Fin 1 → K) :
    ridOne m (v ⊗ₜ w) = w 0 • v := by
  simp [ridOne]

/-- **A simple subquotient of a natural or dual module occurs in degree at most two** (as
`V ⊗ K`, `family:classical-groups-over-finite-fields`). -/
theorem occursDeg2_of_slot (ρ : Representation K (KProd K ns Fm) W) (s : Slot t)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P)
    (h : ∃ N' P', IsSimpleSubquot (sRep (Fm := Fm) p s) N' P' ∧
      SubquotIso ρ N P (sRep (Fm := Fm) p s) N' P') :
    OccursDeg2 (p := p) ρ N P := by
  obtain ⟨N', P', hs', hi⟩ := h
  obtain ⟨i, r, d⟩ := s
  let τ : Representation K (KProd K ns Fm) ((Fin (ns i) → K) ⊗[K] (Fin 1 → K)) :=
    (sRep (Fm := Fm) p (i, r, d)).tprod 1
  have hE : ∀ g (y : (Fin (ns i) → K) ⊗[K] (Fin 1 → K)),
      ridOne (K := K) (ns i) (τ g y) = sRep (Fm := Fm) p (i, r, d) g (ridOne (K := K) (ns i) y) := by
    intro g
    have : ((ridOne (K := K) (ns i) : _ →ₗ[K] (Fin (ns i) → K)) ∘ₗ (τ g)) =
        (sRep (Fm := Fm) p (i, r, d) g) ∘ₗ (ridOne (K := K) (ns i) : _ →ₗ[K] (Fin (ns i) → K)) := by
      refine TensorProduct.ext' fun v w => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, τ, Representation.tprod_apply,
        TensorProduct.map_tmul]
      rw [ridOne_tmul, ridOne_tmul, map_smul]
      rfl
    exact fun y => LinearMap.congr_fun this y
  have hj : ∀ g, ∀ v ∈ N', (ridOne (K := K) (ns i)).symm (sRep (Fm := Fm) p (i, r, d) g v) =
      τ g ((ridOne (K := K) (ns i)).symm v) := fun g v _ => by
    apply (ridOne (K := K) (ns i)).injective
    rw [LinearEquiv.apply_symm_apply, hE, LinearEquiv.apply_symm_apply]
  obtain ⟨hs₂, hi₂⟩ := sq_map (σ := τ)
    ((ridOne (K := K) (ns i)).symm : (Fin (ns i) → K) →ₗ[K] _) hs'
    (fun g v hv => hj g v hv)
    (fun v _ h0 => by
      have h0' : (ridOne (K := K) (ns i)).symm v = 0 := h0
      rw [LinearEquiv.map_eq_zero_iff] at h0'
      rw [h0']; exact P'.zero_mem)
  exact ⟨some (i, r, d), none, _, _, hs₂, subquotIso_trans hs.invN hs'.invN hi hi₂⟩

end DegOne

/-! ## Coordinates of the cubic product -/

section Coords

variable {K : Type} [Field K] {n : ℕ}

theorem basisT_equivariant3 (A B C : Matrix (Fin n) (Fin n) K)
    (x : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :
    (basisT n K).equivFun (TensorProduct.map (Matrix.mulVecLin A)
      (TensorProduct.map (Matrix.mulVecLin B) (Matrix.mulVecLin C)) x) =
      act3 A B C ((basisT n K).equivFun x) := by
  have hm : ∀ M : Matrix (Fin n) (Fin n) K, LinearMap.toMatrix (Pi.basisFun K (Fin n))
      (Pi.basisFun K (Fin n)) (Matrix.mulVecLin M) = M := fun M => by
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_toLin' M
  have hT : LinearMap.toMatrix (basisT n K) (basisT n K) (TensorProduct.map (Matrix.mulVecLin A)
      (TensorProduct.map (Matrix.mulVecLin B) (Matrix.mulVecLin C))) = A ⊗ₖ (B ⊗ₖ C) := by
    rw [basisT, TensorProduct.toMatrix_map, TensorProduct.toMatrix_map, hm, hm, hm]
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr (basisT n K) (basisT n K), hT]
  rfl

/-- Swap of the last two positions. -/
def r23 (n : ℕ) : Idx n ≃ Idx n := Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

/-- Rotation `(i, j, k) ↦ (k, i, j)` of the positions. -/
def r1 (n : ℕ) : Idx n ≃ Idx n where
  toFun ι := (ι.2.2, ι.1, ι.2.1)
  invFun ι := (ι.2.1, ι.2.2, ι.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem act3_r23 (A B C : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    act3 A B C f ∘ r23 n = act3 A C B (f ∘ r23 n) := by
  funext ⟨i, j, k⟩
  simp only [Function.comp_apply, r23, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id_eq, Equiv.prodComm_apply, Prod.swap_prod_mk, act3_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem act3_r1 (A B C : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    act3 A B C f ∘ r1 n = act3 B C A (f ∘ r1 n) := by
  funext ⟨i, j, k⟩
  simp only [Function.comp_apply, r1, Equiv.coe_fn_mk, act3_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end Coords

end GroupIso.W12Ax
