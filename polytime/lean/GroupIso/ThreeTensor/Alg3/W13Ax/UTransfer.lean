import GroupIso.ThreeTensor.Alg3.W12Ax.MWitness
import GroupIso.ThreeTensor.Alg3.W13Ax.Lie

/-!
# Witnesses from coordinates, for groups with the invariant subspaces of `SL_n(K)`

`witness_of_coords`: let `ρ` be a representation of a group `G` that is, in coordinates `e`, the
pure cube (`d = false`) or the mixed product `V ⊗ V ⊗ V^*` (`d = true`) of matrices `φ(g)` of
determinant one, and suppose that every subspace invariant under the `φ(g)` is invariant under
`SL_n(K)` (`hspan`). Then the conclusion of the socle argument (`cubic:socle-witness`) holds for
`ρ`, as for `SL_n(K)` itself: every simple subquotient that is not of degree type has an actual
submodule witness, in characteristic `p > 3` (`|K| ≥ 5`, `2, 3 ≠ 0`).

This generalizes `GroupIso.W11Ax.cubic_witness_linear` (pure cube, `cubic:detection` for
`p > 3`) and `GroupIso.W12Ax.witness_coords` (mixed product, `cubic:mixed-powers`), where `φ` maps
onto `SL_n(K)`: the proofs use the surjectivity only through the invariant subspaces. It is applied
to the special unitary groups (`UCube.lean`), whose invariant subspaces on these products are
those of `SL_n(K)` (`USpan.lean`). All proved.
-/

namespace GroupIso.W13Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax GroupIso.W12Ax Matrix
open scoped TensorProduct Kronecker

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} {G W : Type*} [Group G]
  [AddCommGroup W] [Module K W]

omit [Fintype K] [DecidableEq K] in
/-- `simple_comap` with the invariant subspaces of `SL_n(K)` in place of a surjection onto it. -/
theorem simple_comap' {ρ : Representation K G W} (e : W ≃ₗ[K] (Idx n → K))
    {H : G → Matrix (Fin n) (Fin n) K} (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    (hspan : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (H g) y ∈ Y) → SLInvM Y)
    {A B : Submodule K (Idx n → K)}
    (hsimp : ∀ Y : Submodule K (Idx n → K), SLInvM Y → A ≤ Y → Y ≤ B → Y = A ∨ Y = B)
    (X : Submodule K W) (hA : A.comap (e : W →ₗ[K] Idx n → K) ≤ X)
    (hB : X ≤ B.comap (e : W →ₗ[K] Idx n → K)) (hX : Inv ρ X) :
    X = A.comap (e : W →ₗ[K] Idx n → K) ∨ X = B.comap (e : W →ₗ[K] Idx n → K) := by
  set Y := X.map (e : W →ₗ[K] Idx n → K) with hY
  have hYinv : SLInvM Y := by
    refine hspan Y fun g y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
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

/-- **The mixed product in coordinates gives the witness** (`W12Ax.witness_coords` with the
invariant subspaces of `SL_n(K)` in place of a surjection onto `SL_n(K)`). -/
theorem witness_coords' (hn : 8 ≤ n) (hq : 5 ≤ Fintype.card K) (h2 : (2 : K) ≠ 0)
    (ρ : Representation K G W) (σ : Representation K G (Fin n → K)) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    (hdet : ∀ g, (H g).det = 1)
    (hspan : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, actM (H g) y ∈ Y) → SLInvM Y)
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
      A.comap (e : W →ₗ[K] Idx n → K) ≤
        LinearMap.range ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insS s) := by
    intro s A hA x hx
    obtain ⟨v, hv⟩ := hA hx
    refine ⟨v, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, LinearEquiv.symm_apply_apply]
  have Hp : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insP)
      (Tp.comap (e : W →ₗ[K] Idx n → K)) (Kp.comap (e : W →ₗ[K] Idx n → K))
      (Ap.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Kp, inv_comap e he hdet slInv_Ap,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj 1, hins 1, hrange 1 Ap inf_le_right, ?_⟩
    exact simple_comap' e he hspan (fun Y hY h1 h3 => simple_P hn hq h2 hY h1 h3)
  have Hm : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insM)
      (Tm.comap (e : W →ₗ[K] Idx n → K)) (Km.comap (e : W →ₗ[K] Idx n → K))
      (Am.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Km, inv_comap e he hdet slInv_Am,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj (-1), hins (-1), hrange (-1) Am inf_le_right, ?_⟩
    exact simple_comap' e he hspan (fun Y hY h1 h3 => simple_M hn hq h2 hY h1 h3)
  exact witness_two Deg hDeg hc (inv_comap e he hdet slInv_Tp) π hπ hπker hπT Hp Hm hs hnd

/-- **The pure cube in coordinates gives the witness**: every simple subquotient is isomorphic to
an actual submodule all of whose simple subquotients are isomorphic to it (the cube is
semisimple, `W11Ax.cube_isCompl`). -/
theorem witness_pure (hn : 8 ≤ n) (hq : 5 ≤ Fintype.card K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (ρ : Representation K G W) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = act (H g) (e x))
    (hdet : ∀ g, (H g).det = 1)
    (hspan : ∀ Y : Submodule K (Idx n → K), (∀ g, ∀ y ∈ Y, act (H g) y ∈ Y) → SLInv Y)
    (N P : Submodule K W) (hs : IsSimpleSubquot ρ N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → SubquotIso ρ N' P' ρ N P := by
  refine witness_of_compl ρ ?_ N P hs
  intro M hM
  have hM1 : SLInv (M.map (e : W →ₗ[K] Idx n → K)) := by
    refine hspan _ fun g y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨ρ g x, hM g x hx, he g x⟩
  obtain ⟨M1', hM1', hc⟩ := cube_isCompl hn hq h2 h3 hM1
  refine ⟨M1'.comap (e : W →ₗ[K] Idx n → K), fun g x hx => ?_, ?_⟩
  · change e (ρ g x) ∈ M1'
    rw [he]
    exact hM1' _ (hdet g) _ hx
  · have := (Submodule.orderIsoMapComap e).symm.isCompl hc
    rwa [Submodule.orderIsoMapComap_symm_apply, Submodule.orderIsoMapComap_symm_apply,
      Submodule.comap_map_eq_of_injective e.injective] at this

/-- **Witnesses from coordinates** (`cubic:socle-witness`, `cubic:detection`, `cubic:mixed-powers` for
`p > 3`): for the pure cube (`d = false`) or the mixed product (`d = true`) of matrices `φ(g)` of
determinant one whose invariant subspaces are those of `SL_n(K)`, every simple subquotient that is
not of degree type has an actual submodule witness. -/
theorem witness_of_coords (hn : 8 ≤ n) (hq : 5 ≤ Fintype.card K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (d : Bool) (ρ : Representation K G W) (σ : Representation K G (Fin n → K))
    (e : W ≃ₗ[K] (Idx n → K)) (φ : G → Matrix (Fin n) (Fin n) K)
    (he : ∀ g x, e (ρ g x) = actG d (φ g) *ᵥ e x) (hdet : ∀ g, (φ g).det = 1)
    (hspan : ∀ Y : Submodule K (Idx n → K), (∀ g, Pres Y (actG d (φ g))) →
      ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → Pres Y (actG d h))
    (hσ : ∀ g v, σ g v = φ g *ᵥ v) (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  cases d with
  | false =>
    obtain ⟨Q, hQ, hex, hall⟩ := witness_pure hn hq h2 h3 ρ e φ (fun g x => he g x) hdet
      (fun Y hY h hh f hf => hspan Y (fun g y hy => hY g y hy) h hh f hf) N P hs
    exact ⟨Q, hQ, hex, fun N' P' h₁ h₂ => Or.inr (hall N' P' h₁ h₂)⟩
  | true =>
    exact witness_coords' hn hq h2 ρ σ e φ (fun g x => he g x) hdet
      (fun Y hY h hh f hf => hspan Y (fun g y hy => hY g y hy) h hh f hf) hσ Deg hDeg hs hnd

end GroupIso.W13Ax
