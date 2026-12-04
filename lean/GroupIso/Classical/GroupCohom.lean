import GroupIso.Classical.Basic
import GroupIso.Classical.GroupCohom.Dual
import GroupIso.Classical.GroupCohom.Inner
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Conjugation actions on group (co)homology

Support for `family:normal-restriction` and `family:determinant-transfer` (`family:general-linear-cohomology-intertwining-maps`),
in Mathlib's `groupCohomology` and `groupHomology`:

* `conjNormal`, `conjCoh` and `DetTransfer` (moved unchanged from `Comparison.lean`): the action of
  `g ∈ G` on `H^i(N, V)` for a normal subgroup `N`, and the conclusions of
  `family:determinant-transfer`.
* `conjHom`: the action of `g ∈ G` on `H_i(N, V)`, `(s̄, v) ↦ (g s̄ g⁻¹, ρ(g) v)`.
* `h1Zero_iff_subsingleton` (proved): the elementary predicate `H1Zero` agrees with the vanishing
  of Mathlib's `H^1`.
* `conjCoh_eq_id_of_equiv` (proved): triviality of the conjugation action transports along an
  equivariant isomorphism of coefficients.
* `conjHom_eq_id_of_stab` (proved): the stabilization step of `family:determinant-transfer`: if `j_*` is
  injective and `j ∘ g = h ∘ j` with `h` in the larger normal subgroup, then `g` acts trivially on
  `H_i`.
* Two standard facts of group (co)homology that Mathlib lacks, both proved, from the general
  statements in `GroupCohom/Inner.lean` and `GroupCohom/Dual.lean`: `conjHom_eq_id_of_mem`
  (inner automorphisms act trivially on homology, `family:determinant-transfer`) and `conjCoh_dual_eq_id`
  (the duality between `H_i(N, V)` and `H^i(N, V^*)`, which carries the conjugation actions to each
  other, `family:determinant-transfer`).
-/

namespace GroupIso.Classical

open CategoryTheory

/-! ## `H^1` -/

section H1

variable {k G W : Type} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- The elementary predicate `H1Zero` is the vanishing of Mathlib's `H^1(G, W)`. -/
theorem h1Zero_iff_subsingleton (ρ : Representation k G W) :
    H1Zero ρ ↔ Subsingleton (groupCohomology (Rep.of ρ) 1) := by
  rw [h1Zero_iff]
  constructor
  · intro H
    suffices h : ∀ x : groupCohomology (Rep.of ρ) 1, x = 0 from
      ⟨fun x y => (h x).trans (h y).symm⟩
    intro x
    induction x using groupCohomology.H1_induction_on with
    | h c =>
      rw [groupCohomology.H1π_eq_zero_iff]
      have hc := (groupCohomology.mem_cocycles₁_iff (A := Rep.of ρ) c).1 c.2
      obtain ⟨b, hb⟩ := H c (fun g h => by rw [hc g h, add_comm])
      exact ⟨b, funext fun g => (hb g).symm⟩
  · intro H c hc
    have hmem : c ∈ groupCohomology.cocycles₁ (Rep.of ρ) :=
      (groupCohomology.mem_cocycles₁_iff (A := Rep.of ρ) c).2 fun g h => by
        rw [hc g h, add_comm]
    have h0 : groupCohomology.H1π (Rep.of ρ) ⟨c, hmem⟩ = 0 := Subsingleton.elim _ _
    rw [groupCohomology.H1π_eq_zero_iff] at h0
    obtain ⟨b, hb⟩ := h0
    exact ⟨b, fun g => (congrFun hb g).symm⟩

/-- `H^1` vanishes on the target of an isomorphism from a vanishing `H^1`. -/
theorem subsingleton_of_isIso {X Y : ModuleCat k} (f : X ⟶ Y) [IsIso f] [Subsingleton X] :
    Subsingleton Y :=
  ⟨fun a b => by
    rw [← IsIso.inv_hom_id_apply f a, ← IsIso.inv_hom_id_apply f b,
      Subsingleton.elim ((inv f) a) ((inv f) b)]⟩

end H1

/-! ## Conjugation on `H^i` and `H_i` of a normal subgroup -/

section Conj

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]

/-- Conjugation by `g` on a normal subgroup: `s ↦ g⁻¹ s g`. -/
def conjNormal (N : Subgroup G) [N.Normal] (g : G) : N →* N where
  toFun s := ⟨g⁻¹ * s * g, by
    have := (‹N.Normal›).conj_mem s.1 s.2 g⁻¹
    simpa using this⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

/-- The action of `g ∈ G` on `H^i(N, V)` for a normal subgroup `N`, induced by conjugation and by
`ρ(g)` on coefficients (`family:determinant-transfer`). -/
noncomputable def conjCoh (ρ : Representation F G V) (N : Subgroup G) [N.Normal] (g : G) (i : ℕ) :
    groupCohomology (Rep.of (ρ.comp N.subtype)) i ⟶ groupCohomology (Rep.of (ρ.comp N.subtype)) i :=
  groupCohomology.map (conjNormal N g)
    (Rep.ofHom (ρ := (ρ.comp N.subtype).comp (conjNormal N g)) (σ := ρ.comp N.subtype)
      ⟨ρ g, fun s => by
        ext v
        simp [conjNormal, ← mul_apply_eq_comp, ← map_mul, mul_assoc]⟩) i

/-- The restriction maps `H^i(G, V) → H^i(G', V) → H^i(N, V)` for `N ≤ G' ≤ G`, and the action of
`G/N` on `H^i(N, V)`: the conclusions of `family:determinant-transfer`. -/
def DetTransfer (ρ : Representation F G V) (N : Subgroup G) [N.Normal] (i : ℕ) : Prop :=
  (∀ g : G, conjCoh ρ N g i = 𝟙 _) ∧
  ∀ (G' : Subgroup G) (hNG : N ≤ G'),
    IsIso ((groupCohomology.resNatTrans F G'.subtype i).app (Rep.of ρ)) ∧
    IsIso ((groupCohomology.resNatTrans F (Subgroup.inclusion hNG) i).app
      (Rep.of (ρ.comp G'.subtype)))

/-- The action of `g ∈ G` on `H_i(N, V)` for a normal subgroup `N`: on chains,
`(s̄, v) ↦ (g s̄ g⁻¹, ρ(g) v)` (`family:determinant-transfer`, the homology side). -/
noncomputable def conjHom (ρ : Representation F G V) (N : Subgroup G) [N.Normal] (g : G) (i : ℕ) :
    groupHomology (Rep.of (ρ.comp N.subtype)) i ⟶ groupHomology (Rep.of (ρ.comp N.subtype)) i :=
  groupHomology.map (conjNormal N g⁻¹)
    (Rep.ofHom (ρ := ρ.comp N.subtype) (σ := (ρ.comp N.subtype).comp (conjNormal N g⁻¹))
      ⟨ρ g, fun s => by
        ext v
        simp [conjNormal, ← mul_apply_eq_comp, ← map_mul, mul_assoc]⟩) i

/-- **Inner automorphisms act trivially on homology** (`family:determinant-transfer`): for `g ∈ N`, the
conjugation action of `g` on `H_i(N, V)` is the identity.

This is the standard fact that an inner automorphism of a group, together with the action of the
same element on the coefficients, induces the identity on group (co)homology (Brown, *Cohomology
of Groups*, Prop. II.6.2). `family:determinant-transfer` proves it on homogeneous cochains, with the homotopy
of `family:normal-restriction` between right multiplication by `h` and the identity, and then
dualizes. Here it is proved directly on homology (`P6Dual.groupHomology_map_inner`): on the bar
resolution, conjugation by `g` is right multiplication by `g⁻¹` in homogeneous coordinates, a map
of representations lifting the identity of the trivial module, hence homotopic to the identity
by the comparison theorem for projective resolutions. -/
theorem conjHom_eq_id_of_mem (ρ : Representation F G V) (N : Subgroup G) [N.Normal] {g : G}
    (hg : g ∈ N) (i : ℕ) : conjHom ρ N g i = 𝟙 _ :=
  P6Dual.groupHomology_map_inner (Rep.of (ρ.comp N.subtype)) ⟨g, hg⟩ (conjNormal N g⁻¹)
    (fun s => by ext; simp [conjNormal]) _ (fun _ => rfl) i

/-- **Duality between homology and cohomology** (`family:determinant-transfer`: "Dualizing the
finite-dimensional complexes", "finite-dimensional duality"): if `g` acts trivially on
`H_i(N, V)`, it acts trivially on `H^i(N, V^*)`.

Over the field `F`, the inhomogeneous cochains of `V^* = Hom_F(V, F)` are the `F`-dual of the
inhomogeneous chains of `V` (`x ↦ (s̄ ⊗ v ↦ x(s̄)(v))`), compatibly with the differentials, and
`conjCoh ρ.dual N g i` is the transpose of `conjHom ρ N g⁻¹ i`, which is the identity when
`conjHom ρ N g i` is (its inverse). The proof (`P6Dual.cohomology_map_dual_eq_id`) uses only the
part of universal coefficients over a field that is needed: for a cocycle `z` of `V^*`, the cochain
`g z - z` vanishes on all cycles of `V`, so it factors through the chain differential (linear
forms extend from subspaces) and is a coboundary. No finiteness of `V` is used. -/
theorem conjCoh_dual_eq_id (ρ : Representation F G V) (N : Subgroup G) [N.Normal] (g : G)
    (i : ℕ) (h : conjHom ρ N g i = 𝟙 _) : conjCoh ρ.dual N g i = 𝟙 _ := by
  have hinv : conjHom ρ N g⁻¹ i = 𝟙 _ := by
    have hc : conjHom ρ N g i ≫ conjHom ρ N g⁻¹ i = 𝟙 _ := by
      simp only [conjHom]
      rw [← groupHomology.map_comp, ← groupHomology.map_id]
      refine groupHomology.map_congr (MonoidHom.ext fun s => ?_) ?_ i
      · ext; simp [conjNormal, mul_assoc]
      · ext v
        simp [← mul_apply_eq_comp, ← map_mul]
    rwa [h, Category.id_comp] at hc
  refine P6Dual.cohomology_map_dual_eq_id (ρ.comp N.subtype) (conjNormal N g)
    (Rep.ofHom ⟨ρ g⁻¹, fun s => by
      ext v
      simp [conjNormal, ← mul_apply_eq_comp, ← map_mul, mul_assoc]⟩) _
    (fun _ _ => rfl) i ?_
  rw [← hinv]
  exact groupHomology.map_congr (f := conjNormal N g) (g := conjNormal N g⁻¹⁻¹)
    (by rw [inv_inv]) rfl i

/-- Triviality of the conjugation action on `H^i(N, -)` transports along a `G`-equivariant linear
isomorphism of coefficients. -/
theorem conjCoh_eq_id_of_equiv {V' : Type} [AddCommGroup V'] [Module F V']
    (ρ : Representation F G V) (ρ' : Representation F G V') (e : V ≃ₗ[F] V')
    (he : ∀ g, e.toLinearMap ∘ₗ ρ g = ρ' g ∘ₗ e.toLinearMap) (N : Subgroup G) [N.Normal] (g : G)
    (i : ℕ) (h : conjCoh ρ N g i = 𝟙 _) : conjCoh ρ' N g i = 𝟙 _ := by
  let φ : Rep.of (ρ.comp N.subtype) ⟶ Rep.of (ρ'.comp N.subtype) :=
    Rep.ofHom ⟨e.toLinearMap, fun s => he s⟩
  let Φ := groupCohomology.map (A := Rep.of (ρ.comp N.subtype)) (B := Rep.of (ρ'.comp N.subtype))
    (MonoidHom.id N) φ i
  have hΦ : IsIso Φ := by
    have := (groupCohomology.mapIso (MulEquiv.refl N) e (A := Rep.of (ρ'.comp N.subtype))
      (B := Rep.of (ρ.comp N.subtype)) (fun s => he s) i).isIso_hom
    convert this using 1
    exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl i
  have hcomm : Φ ≫ conjCoh ρ' N g i = conjCoh ρ N g i ≫ Φ := by
    simp only [Φ, conjCoh]
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) (he g).symm i
  rw [h, Category.id_comp] at hcomm
  exact (cancel_epi Φ).1 (hcomm.trans (Category.comp_id Φ).symm)

/-- **The stabilization step** (`family:determinant-transfer`). Let `N₁ ⊴ G₁` and `N₂ ⊴ G₂`, `σ : N₁ → N₂` a
homomorphism and `j : V₁ → V₂` a `σ`-equivariant map such that the induced
`j_* : H_i(N₁, V₁) → H_i(N₂, V₂)` is injective. If `g ∈ G₁` and `h ∈ N₂` satisfy
`σ(g s g⁻¹) = h σ(s) h⁻¹` and `j ∘ ρ₁(g) = ρ₂(h) ∘ j`, then `g` acts trivially on `H_i(N₁, V₁)`:
`j_*(g z) = h j_*(z) = j_*(z)`. -/
theorem conjHom_eq_id_of_stab {G₂ V₂ : Type} [Group G₂] [AddCommGroup V₂] [Module F V₂]
    (ρ₁ : Representation F G V) (N₁ : Subgroup G) [N₁.Normal]
    (ρ₂ : Representation F G₂ V₂) (N₂ : Subgroup G₂) [N₂.Normal] (σ : N₁ →* N₂)
    (j : Representation.IntertwiningMap (ρ₁.comp N₁.subtype) ((ρ₂.comp N₂.subtype).comp σ))
    (i : ℕ)
    (hinj : Function.Injective (groupHomology.map (A := Rep.of (ρ₁.comp N₁.subtype))
      (B := Rep.of (ρ₂.comp N₂.subtype)) σ (Rep.ofHom j) i).hom)
    (g : G) (h : G₂) (hh : h ∈ N₂)
    (hσ : ∀ s : N₁, ((σ (conjNormal N₁ g⁻¹ s) : N₂) : G₂) = h * σ s * h⁻¹)
    (hj : j.toLinearMap ∘ₗ ρ₁ g = ρ₂ h ∘ₗ j.toLinearMap) :
    conjHom ρ₁ N₁ g i = 𝟙 _ := by
  set M := groupHomology.map (A := Rep.of (ρ₁.comp N₁.subtype))
    (B := Rep.of (ρ₂.comp N₂.subtype)) σ (Rep.ofHom j) i
  have hM : Mono M := (ModuleCat.mono_iff_injective M).2 hinj
  have hcomm : conjHom ρ₁ N₁ g i ≫ M = M ≫ conjHom ρ₂ N₂ h i := by
    simp only [M, conjHom]
    rw [← groupHomology.map_comp, ← groupHomology.map_comp]
    refine groupHomology.map_congr ?_ ?_ i
    · ext s
      simp only [MonoidHom.coe_comp, Function.comp_apply]
      rw [hσ s]
      simp [conjNormal]
    · exact hj
  rw [conjHom_eq_id_of_mem ρ₂ N₂ hh i, Category.comp_id] at hcomm
  exact (cancel_mono M).1 (hcomm.trans (Category.id_comp M).symm)

end Conj

end GroupIso.Classical
