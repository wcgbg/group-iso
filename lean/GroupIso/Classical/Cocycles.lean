import GroupIso.Classical.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.Index

/-!
# Elementary cocycle lemmas

Appendix C.2, `family:general-linear-cohomology-intertwining-maps`, with the cocycle conventions of `family:cohomology-conventions`:

* **`family:normal-restriction`** in degree one: `family_normal_restriction_one`. The
  statement in every degree, on Mathlib's `groupCohomology`, is `family_normal_restriction`
  (`Comparison.lean`).
* **`family:quotient-cocycles`**: `family_quotient_cocycles`, for `G`-modules `J ≤ T` and
  `Q = T/J`, stated on cocycles. The hypotheses on the coefficient maps
  `i_j : H^j(G, J) → H^j(G, T)` are `H1MapInj`, `H2MapInj` and `H1MapSurj`. The special case
  `h1QuotZero_of_h2_fixed` (`Basic.lean`) is the quotient test of `family:cohomology-conventions` when
  `H^1(G, T) = H^2(G, J) = 0`.
* **`family:product-cocycles`**: `family_product_cocycles`, for the action
  `(g, h)(x ⊗ y) = g x ⊗ h y` of `G₁ × G₂` on `X ⊗ Y` (`prodTensorRep`).

As in `Basic.lean`, a quotient `N/P` is represented by additive subgroups `P ≤ N` of an ambient
module, and cocycles in `N/P` by `N`-valued maps that are cocycles modulo `P`.
-/

namespace GroupIso.Classical

open TensorProduct

/-! ## `family:quotient-cocycles` -/

section QuotientCocycles

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- `i_1 : H^1(G, J) → H^1(G, T)` is injective: a `J`-valued `1`-cocycle that is the coboundary of
an element of `T` is the coboundary of an element of `J`. -/
def H1MapInj (ρ : Representation k G W) (J T : AddSubgroup W) : Prop :=
  ∀ c : G → W, (∀ g, c g ∈ J) → AffCocycle ρ c → (∃ b ∈ T, ∀ g, c g = ρ g b - b) →
    ∃ b ∈ J, ∀ g, c g = ρ g b - b

/-- `i_1 : H^1(G, J) → H^1(G, T)` is surjective: every `T`-valued `1`-cocycle differs from a
`J`-valued `1`-cocycle by the coboundary of an element of `T`. -/
def H1MapSurj (ρ : Representation k G W) (J T : AddSubgroup W) : Prop :=
  ∀ c : G → W, (∀ g, c g ∈ T) → AffCocycle ρ c →
    ∃ c' : G → W, (∀ g, c' g ∈ J) ∧ AffCocycle ρ c' ∧ ∃ b ∈ T, ∀ g, c g - c' g = ρ g b - b

/-- `i_2 : H^2(G, J) → H^2(G, T)` is injective: a `J`-valued `2`-cocycle that is the coboundary
`(g, h) ↦ g b(h) - b(gh) + b(g)` of a `T`-valued function is the coboundary of a `J`-valued
function. -/
def H2MapInj (ρ : Representation k G W) (J T : AddSubgroup W) : Prop :=
  ∀ f : G → G → W, (∀ g h, f g h ∈ J) →
    (∀ g h l, ρ g (f h l) - f (g * h) l + f g (h * l) - f g h = 0) →
    (∃ b : G → W, (∀ g, b g ∈ T) ∧ ∀ g h, f g h = ρ g (b h) - b (g * h) + b g) →
    ∃ b : G → W, (∀ g, b g ∈ J) ∧ ∀ g h, f g h = ρ g (b h) - b (g * h) + b g

/-- **`family:quotient-cocycles`**. Let `J ≤ T` be `G`-modules and `Q = T/J`, and
write `i_j : H^j(G, J) → H^j(G, T)` for inclusion on coefficients.

1. If `i_1` is injective, every fixed vector of `Q` lifts to a fixed vector of `T`.
2. If `i_2` is injective, every `1`-cocycle in `Q` lifts to a `1`-cocycle in `T`.
3. If moreover `i_1` is surjective, then `H^1(G, Q) = 0`.

The proof does not use that `J` and `T` are `G`-invariant, so this is not assumed. -/
theorem family_quotient_cocycles (ρ : Representation k G W) (J T : AddSubgroup W) (hJT : J ≤ T) :
    (H1MapInj ρ J T → ∀ t ∈ T, (∀ g, ρ g t - t ∈ J) →
      ∃ t' ∈ T, t - t' ∈ J ∧ ∀ g, ρ g t' = t') ∧
    (H2MapInj ρ J T → ∀ c : G → W, (∀ g, c g ∈ T) → (∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J) →
      ∃ c' : G → W, (∀ g, c' g ∈ T) ∧ (∀ g, c g - c' g ∈ J) ∧ AffCocycle ρ c') ∧
    (H2MapInj ρ J T → H1MapSurj ρ J T → H1QuotZero ρ T J) := by
  -- (2), used again in (3)
  have lift : H2MapInj ρ J T → ∀ c : G → W, (∀ g, c g ∈ T) →
      (∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J) →
      ∃ c' : G → W, (∀ g, c' g ∈ T) ∧ (∀ g, c g - c' g ∈ J) ∧ AffCocycle ρ c' := by
    intro h2 c hcT hc
    -- the defect `d(g, h) = g c(h) - c(gh) + c(g)` is a `J`-valued `2`-cocycle, a coboundary in `T`
    have hdJ : ∀ g h, ρ g (c h) - c (g * h) + c g ∈ J := fun g h => by
      have e : ρ g (c h) - c (g * h) + c g = -(c (g * h) - (c g + ρ g (c h))) := by abel
      rw [e]
      exact J.neg_mem (hc g h)
    have hdcoc : ∀ g h l, ρ g (ρ h (c l) - c (h * l) + c h) -
        (ρ (g * h) (c l) - c (g * h * l) + c (g * h)) +
        (ρ g (c (h * l)) - c (g * (h * l)) + c g) - (ρ g (c h) - c (g * h) + c g) = 0 := by
      intro g h l
      rw [map_add, map_sub, map_mul, mul_apply_eq_comp, mul_assoc]
      abel
    obtain ⟨u, huJ, hu⟩ := h2 (fun g h => ρ g (c h) - c (g * h) + c g) hdJ hdcoc
      ⟨c, hcT, fun g h => rfl⟩
    refine ⟨fun g => c g - u g, fun g => T.sub_mem (hcT g) (hJT (huJ g)), fun g => ?_, ?_⟩
    · show c g - (c g - u g) ∈ J
      rw [sub_sub_cancel]
      exact huJ g
    · intro g h
      show c (g * h) - u (g * h) = c g - u g + ρ g (c h - u h)
      have e := hu g h
      rw [map_sub]
      calc c (g * h) - u (g * h)
          = c (g * h) - u (g * h) + (ρ g (c h) - c (g * h) + c g) -
              (ρ g (u h) - u (g * h) + u g) := by rw [e]; abel
        _ = c g - u g + (ρ g (c h) - ρ g (u h)) := by abel
  refine ⟨?_, lift, ?_⟩
  · intro h1 t ht htJ
    obtain ⟨j, hj, hjt⟩ := h1 (fun g => ρ g t - t) htJ
      (fun g h => by
        show ρ (g * h) t - t = (ρ g t - t) + ρ g (ρ h t - t)
        rw [map_sub, map_mul, mul_apply_eq_comp]
        abel)
      ⟨t, ht, fun g => rfl⟩
    refine ⟨t - j, T.sub_mem ht (hJT hj), by rw [sub_sub_cancel]; exact hj, fun g => ?_⟩
    have e := hjt g
    rw [map_sub]
    calc ρ g t - ρ g j = ρ g t - ρ g j - (ρ g t - t) + (ρ g j - j) := by rw [e]; abel
      _ = t - j := by abel
  · intro h2 hs c hcT hc
    obtain ⟨c', hc'T, hcc', hc'⟩ := lift h2 c hcT hc
    obtain ⟨c'', hc''J, -, b, hbT, hb⟩ := hs c' hc'T hc'
    refine ⟨b, hbT, fun g => ?_⟩
    have e : c g - (ρ g b - b) = (c g - c' g) + c'' g := by rw [← hb g]; abel
    rw [e]
    exact J.add_mem (hcc' g) (hc''J g)

end QuotientCocycles

/-! ## `family:product-cocycles` -/

section ProductCocycles

variable {k G₁ G₂ X Y : Type*} [Field k] [Group G₁] [Group G₂] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]

/-- The action `(g, h)(x ⊗ y) = g x ⊗ h y` of `G₁ × G₂` on `X ⊗ Y` (`family:product-cocycles`). -/
noncomputable def prodTensorRep (ρ₁ : Representation k G₁ X) (ρ₂ : Representation k G₂ Y) :
    Representation k (G₁ × G₂) (X ⊗[k] Y) :=
  Representation.tprod (ρ₁.comp (MonoidHom.fst G₁ G₂)) (ρ₂.comp (MonoidHom.snd G₁ G₂))

theorem prodTensorRep_apply (ρ₁ : Representation k G₁ X) (ρ₂ : Representation k G₂ Y)
    (g : G₁ × G₂) : prodTensorRep ρ₁ ρ₂ g = TensorProduct.map (ρ₁ g.1) (ρ₂ g.2) := rfl

theorem prodTensorRep_apply_mk (ρ₁ : Representation k G₁ X) (ρ₂ : Representation k G₂ Y)
    (g₁ : G₁) (g₂ : G₂) : prodTensorRep ρ₁ ρ₂ (g₁, g₂) = TensorProduct.map (ρ₁ g₁) (ρ₂ g₂) := rfl

/-- The coordinate `X ⊗ Y → X` of a functional `φ` on `Y`: `x ⊗ y ↦ φ(y) x`. -/
noncomputable def tensorCoord (φ : Module.Dual k Y) : X ⊗[k] Y →ₗ[k] X :=
  (TensorProduct.rid k X).toLinearMap ∘ₗ φ.lTensor X

@[simp] theorem tensorCoord_tmul (φ : Module.Dual k Y) (x : X) (y : Y) :
    tensorCoord φ (x ⊗ₜ y) = φ y • x := by
  simp [tensorCoord]

/-- The coordinate maps commute with the first factor and move the second to the functional. -/
theorem tensorCoord_map (φ : Module.Dual k Y) (A : X →ₗ[k] X) (B : Y →ₗ[k] Y) (t : X ⊗[k] Y) :
    tensorCoord φ (TensorProduct.map A B t) = A (tensorCoord (φ ∘ₗ B) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Expansion in a basis of `Y`: `t = Σ_i (1 ⊗ b_i^*)(t) ⊗ b_i`. -/
theorem tensor_eq_sum_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι k Y) (t : X ⊗[k] Y) :
    t = ∑ i, tensorCoord (b.coord i) t ⊗ₜ b i := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have e : (∑ i, tensorCoord (b.coord i) (x ⊗ₜ[k] y) ⊗ₜ[k] b i) =
        x ⊗ₜ[k] (∑ i, b.repr y i • b i) := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tensorCoord_tmul, Module.Basis.coord_apply, TensorProduct.smul_tmul]
    rw [e, b.sum_repr]
  | add s t hs ht =>
    conv_lhs => rw [hs, ht]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, TensorProduct.add_tmul]

/-- A tensor all of whose coordinates vanish is zero. -/
theorem tensor_eq_zero_of_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι k Y) (t : X ⊗[k] Y)
    (h : ∀ i, tensorCoord (b.coord i) t = 0) : t = 0 := by
  rw [tensor_eq_sum_coord b t]
  exact Finset.sum_eq_zero fun i _ => by rw [h i, TensorProduct.zero_tmul]

/-- **`family:product-cocycles`**. Let `G₁, G₂` act on finite-dimensional spaces
`X, Y` over a common field, with `X^{G₁} = Y^{G₂} = 0`, and give `X ⊗ Y` the action
`(g, h)(x ⊗ y) = g x ⊗ h y`. Then `H^1(G₁ × G₂, X ⊗ Y) = 0`. -/
theorem family_product_cocycles [FiniteDimensional k X] [FiniteDimensional k Y]
    (ρ₁ : Representation k G₁ X) (ρ₂ : Representation k G₂ Y)
    (hX : H0Zero ρ₁) (hY : H0Zero ρ₂) : H1Zero (prodTensorRep ρ₁ ρ₂) := by
  classical
  rw [h1Zero_iff]
  intro z hz
  have hfix₁ : ∀ x : X, (∀ g, ρ₁ g x = x) → x = 0 := fun x hx =>
    AddSubgroup.mem_bot.1 (hX x (AddSubgroup.mem_top x) fun g => by
      rw [hx g, sub_self]; exact AddSubgroup.zero_mem _)
  have hfix₂ : ∀ y : Y, (∀ h, ρ₂ h y = y) → y = 0 := fun y hy =>
    AddSubgroup.mem_bot.1 (hY y (AddSubgroup.mem_top y) fun h => by
      rw [hy h, sub_self]; exact AddSubgroup.zero_mem _)
  let b := Module.finBasis k Y
  -- the actions of `(g, 1)` and `(1, h)` on coordinates
  have hcoord₁ : ∀ (φ : Module.Dual k Y) (g : G₁) (t : X ⊗[k] Y),
      tensorCoord φ (prodTensorRep ρ₁ ρ₂ (g, 1) t) = ρ₁ g (tensorCoord φ t) := by
    intro φ g t
    rw [prodTensorRep_apply_mk, tensorCoord_map, map_one, Module.End.one_eq_id, LinearMap.comp_id]
  have hcoord₂ : ∀ (φ : Module.Dual k Y) (h : G₂) (t : X ⊗[k] Y),
      tensorCoord φ (prodTensorRep ρ₁ ρ₂ (1, h) t) = tensorCoord (φ ∘ₗ ρ₂ h) t := by
    intro φ h t
    rw [prodTensorRep_apply_mk, tensorCoord_map, map_one, one_apply_eq_self]
  have hmul : ∀ (g : G₁) (h : G₂), ((g, 1) : G₁ × G₂) * (1, h) = (g, h) := fun g h => by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  have hmul' : ∀ (g : G₁) (h : G₂), ((1, h) : G₁ × G₂) * (g, 1) = (g, h) := fun g h => by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  -- the commutation identity `(1, h) u(g) - u(g) = (g, 1) v(h) - v(h)`
  have hcomm : ∀ (g : G₁) (h : G₂),
      prodTensorRep ρ₁ ρ₂ (1, h) (z (g, 1)) - z (g, 1) =
        prodTensorRep ρ₁ ρ₂ (g, 1) (z (1, h)) - z (1, h) := by
    intro g h
    have e1 := hz (g, 1) (1, h)
    have e2 := hz (1, h) (g, 1)
    rw [hmul] at e1
    rw [hmul'] at e2
    calc prodTensorRep ρ₁ ρ₂ (1, h) (z (g, 1)) - z (g, 1)
        = (z (1, h) + prodTensorRep ρ₁ ρ₂ (1, h) (z (g, 1))) - z (1, h) - z (g, 1) := by abel
      _ = (z (g, 1) + prodTensorRep ρ₁ ρ₂ (g, 1) (z (1, h))) - z (1, h) - z (g, 1) := by
          rw [← e2, ← e1]
      _ = prodTensorRep ρ₁ ρ₂ (g, 1) (z (1, h)) - z (1, h) := by abel
  -- the coordinates `u_φ(g) = (1 ⊗ φ)(z(g, 1))` that are `G₁`-coboundaries form a subspace
  -- containing every `φ ∘ h - φ`
  let S : Submodule k (Module.Dual k Y) :=
    { carrier := {φ | ∃ a : X, ∀ g, tensorCoord φ (z (g, 1)) = ρ₁ g a - a}
      add_mem' := by
        rintro φ ψ ⟨a, ha⟩ ⟨a', ha'⟩
        refine ⟨a + a', fun g => ?_⟩
        have e : tensorCoord (φ + ψ) (z (g, 1)) =
            tensorCoord φ (z (g, 1)) + tensorCoord ψ (z (g, 1)) := by
          simp [tensorCoord]
        rw [e, ha g, ha' g, map_add]
        abel
      zero_mem' := ⟨0, fun g => by simp [tensorCoord]⟩
      smul_mem' := by
        rintro c φ ⟨a, ha⟩
        refine ⟨c • a, fun g => ?_⟩
        have e : tensorCoord (c • φ) (z (g, 1)) = c • tensorCoord φ (z (g, 1)) := by
          simp [tensorCoord]
        rw [e, ha g, map_smul, smul_sub] }
  have hS : ∀ (φ : Module.Dual k Y) (h : G₂), φ ∘ₗ ρ₂ h - φ ∈ S := by
    intro φ h
    refine ⟨tensorCoord φ (z (1, h)), fun g => ?_⟩
    have e := congrArg (tensorCoord φ) (hcomm g h)
    rw [map_sub, map_sub, hcoord₂, hcoord₁] at e
    have e' : tensorCoord (φ ∘ₗ ρ₂ h - φ) (z (g, 1)) =
        tensorCoord (φ ∘ₗ ρ₂ h) (z (g, 1)) - tensorCoord φ (z (g, 1)) := by
      simp [tensorCoord]
    rw [e', e]
  have hStop : S = ⊤ := by
    have hco : S.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_dualCoannihilator] at hy
      rw [Submodule.mem_bot]
      refine hfix₂ y fun h => ?_
      have hφ : ∀ φ : Module.Dual k Y, φ (ρ₂ h y - y) = 0 := fun φ => by
        have := hy _ (hS φ h)
        rw [LinearMap.sub_apply, LinearMap.comp_apply] at this
        rw [map_sub]
        exact this
      exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 hφ)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), hco,
      Submodule.dualAnnihilator_bot]
  -- choose primitives for the basis coordinates and assemble them
  have hprim : ∀ i, ∃ a : X, ∀ g, tensorCoord (b.coord i) (z (g, 1)) = ρ₁ g a - a := fun i => by
    have : b.coord i ∈ S := by rw [hStop]; exact Submodule.mem_top
    exact this
  choose a ha using hprim
  set A : X ⊗[k] Y := ∑ i, a i ⊗ₜ b i with hA
  have hcoordA : ∀ i, tensorCoord (b.coord i) A = a i := by
    intro i
    rw [hA, map_sum]
    simp_rw [tensorCoord_tmul, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  -- `z' = z - δA` vanishes on `G₁ × 1`
  set z' : G₁ × G₂ → X ⊗[k] Y := fun x => z x - (prodTensorRep ρ₁ ρ₂ x A - A) with hz'
  have hz'coc : AffCocycle (prodTensorRep ρ₁ ρ₂) z' := by
    intro x y
    show z (x * y) - (prodTensorRep ρ₁ ρ₂ (x * y) A - A) =
      z x - (prodTensorRep ρ₁ ρ₂ x A - A) + prodTensorRep ρ₁ ρ₂ x (z y - (prodTensorRep ρ₁ ρ₂ y A - A))
    rw [hz x y, map_mul, mul_apply_eq_comp, map_sub, map_sub]
    abel
  have hz'1 : ∀ g : G₁, z' (g, 1) = 0 := by
    intro g
    refine tensor_eq_zero_of_coord b _ fun i => ?_
    show tensorCoord (b.coord i) (z (g, 1) - (prodTensorRep ρ₁ ρ₂ (g, 1) A - A)) = 0
    rw [map_sub, map_sub, ha i g, hcoord₁, hcoordA, sub_self]
  -- then every `z'(1, h)` is `G₁`-fixed, hence zero
  have hz'2 : ∀ h : G₂, z' (1, h) = 0 := by
    intro h
    refine tensor_eq_zero_of_coord b _ fun i => hfix₁ _ fun g => ?_
    have e1 := hz'coc (g, 1) (1, h)
    have e2 := hz'coc (1, h) (g, 1)
    rw [hmul] at e1
    rw [hmul', hz'1, map_zero, add_zero] at e2
    rw [hz'1, zero_add, e2] at e1
    have := congrArg (tensorCoord (b.coord i)) e1
    rw [hcoord₁] at this
    exact this.symm
  refine ⟨A, fun x => ?_⟩
  have hx : x = (x.1, 1) * (1, x.2) := by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  have h0 : z' x = 0 := by rw [hx, hz'coc (x.1, 1) (1, x.2), hz'1, hz'2, map_zero, add_zero]
  have : z x - (prodTensorRep ρ₁ ρ₂ x A - A) = 0 := h0
  exact sub_eq_zero.1 this

end ProductCocycles

/-! ## `family:normal-restriction` in degree one -/

section NormalRestriction

variable {k K V : Type*} [Field k] [Group K] [AddCommGroup V] [Module k V]

/-- The action of `g ∈ K` on `L`-cochains for a normal subgroup `L`, by conjugation on `L` and by
`ρ(g)` on values: `(g · d)(ℓ) = g d(g⁻¹ ℓ g)` (`family:normal-restriction`). -/
def conjCochain (ρ : Representation k K V) (L : Subgroup K) [hL : L.Normal] (g : K) (d : L → V) :
    L → V :=
  fun ℓ => ρ g (d ⟨g⁻¹ * ℓ * g, by simpa using hL.conj_mem ℓ ℓ.2 g⁻¹⟩)

/-- The coset representative `(x L).out` of `x`. -/
private noncomputable def cosetRep (L : Subgroup K) (x : K) : K :=
  (QuotientGroup.mk x : K ⧸ L).out

/-- The `L`-part of `x`, `x = cosetRep x * cosetPart x`. -/
private noncomputable def cosetPart (L : Subgroup K) (x : K) : L :=
  ⟨(cosetRep L x)⁻¹ * x, QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk x : K ⧸ L))⟩

private theorem cosetRep_mul_part (L : Subgroup K) (x : K) :
    cosetRep L x * (cosetPart L x : K) = x := by
  show cosetRep L x * ((cosetRep L x)⁻¹ * x) = x
  rw [mul_inv_cancel_left]

private theorem cosetRep_mul_mem (L : Subgroup K) (x : K) {ℓ : K} (hℓ : ℓ ∈ L) :
    cosetRep L (x * ℓ) = cosetRep L x := by
  unfold cosetRep
  rw [QuotientGroup.mk_mul_of_mem x hℓ]

private theorem cosetRep_rep (L : Subgroup K) (x : K) : cosetRep L (cosetRep L x) = cosetRep L x := by
  unfold cosetRep
  rw [QuotientGroup.out_eq']

/-- Translating the coset representatives by `h` permutes the cosets. -/
private theorem sum_cosetRep_mul (L : Subgroup K) [Fintype (K ⧸ L)] (h : K) (F : K → V) :
    ∑ q : K ⧸ L, F (cosetRep L (h * q.out)) = ∑ q : K ⧸ L, F q.out := by
  have e : ∀ q : K ⧸ L, cosetRep L (h * q.out) = Quotient.out (h • q : K ⧸ L) := by
    intro q
    show (QuotientGroup.mk (h * q.out) : K ⧸ L).out = (h • q).out
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  simp_rw [e]
  exact Equiv.sum_comp (MulAction.toPerm h : Equiv.Perm (K ⧸ L)) (fun q => F q.out)

/-- **`family:normal-restriction`** **in degree one**, the case used in
`family:unitary-h1-transfer` and `family:odd-whole-hom`. Let `L ⊴ K` be finite groups and `ρ` a
`K`-module over a field in which `[K : L]` is invertible. Then restriction identifies
`H^1(K, M)` with `H^1(L, M)^{K/L}`, `K` acting by conjugation on `L` and by `ρ` on `M`
(`conjCochain`):

1. restriction is injective: a `K`-cocycle whose restriction to `L` is a coboundary is a
   coboundary;
2. restrictions are invariant: `g · c|_L - c|_L` is an `L`-coboundary;
3. every invariant class is a restriction.

The proof averages over the cosets of `L` (`family:normal-restriction`): an average of the conjugates of an
invariant class transfers it to `K`. The statement in every degree is
`family_normal_restriction`. -/
theorem family_normal_restriction_one [Finite K] (ρ : Representation k K V) (L : Subgroup K)
    [L.Normal] (hL : (L.index : k) ≠ 0) :
    (∀ c : K → V, AffCocycle ρ c → AffCoboundary (ρ.comp L.subtype) (fun ℓ => c ℓ) →
      AffCoboundary ρ c) ∧
    (∀ c : K → V, AffCocycle ρ c → ∀ g : K,
      AffCoboundary (ρ.comp L.subtype) (fun ℓ => conjCochain ρ L g (fun ℓ => c ℓ) ℓ - c ℓ)) ∧
    (∀ d : L → V, AffCocycle (ρ.comp L.subtype) d →
      (∀ g : K, AffCoboundary (ρ.comp L.subtype) (fun ℓ => conjCochain ρ L g d ℓ - d ℓ)) →
      ∃ c : K → V, AffCocycle ρ c ∧ AffCoboundary (ρ.comp L.subtype) (fun ℓ => d ℓ - c ℓ)) := by
  classical
  have : Fintype (K ⧸ L) := Fintype.ofFinite _
  set n : k := (Fintype.card (K ⧸ L) : k) with hn
  have hcard : n ≠ 0 := by
    rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hL
  -- a cocycle vanishes at `1`
  have hc1 : ∀ c : K → V, AffCocycle ρ c → c 1 = 0 := fun c hc => by
    have e := hc 1 1
    rw [mul_one, map_one, one_apply_eq_self, left_eq_add] at e
    exact e
  refine ⟨?_, ?_, ?_⟩
  · -- (1) injectivity, by averaging over the cosets
    rintro c hc ⟨b, hb⟩
    set c' : K → V := fun g => c g - (ρ g b - b) with hc'
    have hc'coc : AffCocycle ρ c' := by
      intro g h
      show c (g * h) - (ρ (g * h) b - b) = c g - (ρ g b - b) + ρ g (c h - (ρ h b - b))
      rw [hc g h, map_mul, mul_apply_eq_comp, map_sub, map_sub]
      abel
    have hc'L : ∀ ℓ ∈ L, c' ℓ = 0 := fun ℓ hℓ => by
      have e : c ℓ = ρ ℓ b - b := hb ⟨ℓ, hℓ⟩
      show c ℓ - (ρ ℓ b - b) = 0
      rw [e, sub_self]
    have hc'coset : ∀ x : K, c' (cosetRep L x) = c' x := by
      intro x
      conv_rhs => rw [← cosetRep_mul_part L x]
      rw [hc'coc (cosetRep L x) (cosetPart L x), hc'L _ (cosetPart L x).2, map_zero, add_zero]
    set a : V := ∑ q : K ⧸ L, c' q.out with ha
    have hga : ∀ g, ρ g a = a - n • c' g := by
      intro g
      have e1 : ∀ q : K ⧸ L, ρ g (c' q.out) = c' (cosetRep L (g * q.out)) - c' g := by
        intro q
        rw [hc'coset, hc'coc g q.out]
        abel
      calc ρ g a = ∑ q : K ⧸ L, (c' (cosetRep L (g * q.out)) - c' g) := by
            rw [ha, map_sum]; exact Finset.sum_congr rfl fun q _ => e1 q
        _ = a - n • c' g := by
            rw [Finset.sum_sub_distrib, sum_cosetRep_mul L g c', Finset.sum_const,
              Finset.card_univ, hn, Nat.cast_smul_eq_nsmul]
    refine ⟨b - n⁻¹ • a, fun g => ?_⟩
    have e2 : c' g = n⁻¹ • (a - ρ g a) := by
      rw [hga g, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hcard, one_smul]
    have e3 : c g = c' g + (ρ g b - b) := by rw [hc', sub_add_cancel]
    rw [e3, e2, map_sub, map_smul, smul_sub]
    abel
  · -- (2) restrictions are invariant
    intro c hc g
    refine ⟨c g, fun ℓ => ?_⟩
    show ρ g (c (g⁻¹ * ℓ * g)) - c ℓ = ρ ℓ (c g) - c g
    have hginv : ρ g (c g⁻¹) = -c g := by
      have e := hc g g⁻¹
      rw [mul_inv_cancel, hc1 c hc] at e
      exact (eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact e.symm))
    have e : c (g⁻¹ * ℓ * g) = c g⁻¹ + ρ g⁻¹ (c ℓ + ρ ℓ (c g)) := by
      rw [mul_assoc, hc, hc]
    rw [e, map_add, hginv, ← mul_apply_eq_comp (ρ g), ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
    abel
  · -- (3) an invariant class is the restriction of the averaged transfer
    intro d hd hinv
    choose bg hbg using hinv
    -- the transfer `cor(d)(g) = Σ_q rep(g q) d(part(g q))`
    set cor : K → V := fun g => ∑ q : K ⧸ L,
      ρ (cosetRep L (g * q.out)) (d (cosetPart L (g * q.out))) with hcor
    have hcorcoc : AffCocycle ρ cor := by
      intro g h
      have term : ∀ q : K ⧸ L,
          ρ (cosetRep L (g * h * q.out)) (d (cosetPart L (g * h * q.out))) =
            ρ (cosetRep L (g * cosetRep L (h * q.out)))
                (d (cosetPart L (g * cosetRep L (h * q.out)))) +
              ρ g (ρ (cosetRep L (h * q.out)) (d (cosetPart L (h * q.out)))) := by
        intro q
        set y := g * cosetRep L (h * q.out) with hy
        have hx : g * h * q.out =
            cosetRep L y * ((cosetPart L y : K) * cosetPart L (h * q.out)) := by
          calc g * h * q.out = g * (cosetRep L (h * q.out) * cosetPart L (h * q.out)) := by
                rw [cosetRep_mul_part, mul_assoc]
            _ = y * cosetPart L (h * q.out) := by rw [hy, mul_assoc]
            _ = cosetRep L y * cosetPart L y * cosetPart L (h * q.out) := by
                rw [cosetRep_mul_part]
            _ = cosetRep L y * ((cosetPart L y : K) * cosetPart L (h * q.out)) := mul_assoc _ _ _
        have hrep : cosetRep L (g * h * q.out) = cosetRep L y := by
          rw [hx, cosetRep_mul_mem L _ (L.mul_mem (cosetPart L y).2 (cosetPart L (h * q.out)).2),
            cosetRep_rep]
        have hpart : cosetPart L (g * h * q.out) = cosetPart L y * cosetPart L (h * q.out) := by
          apply Subtype.ext
          have e := cosetRep_mul_part L (g * h * q.out)
          have e2 : cosetRep L y * (cosetPart L (g * h * q.out) : K) =
              cosetRep L y * ((cosetPart L y : K) * cosetPart L (h * q.out)) := by
            calc cosetRep L y * (cosetPart L (g * h * q.out) : K) = g * h * q.out := by
                  rw [← hrep]; exact e
              _ = _ := hx
          rw [Subgroup.coe_mul]
          exact mul_left_cancel e2
        rw [hrep, hpart, hd, map_add]
        congr 1
        show ρ (cosetRep L y) (ρ (cosetPart L y : K) (d (cosetPart L (h * q.out)))) =
          ρ g (ρ (cosetRep L (h * q.out)) (d (cosetPart L (h * q.out))))
        rw [← mul_apply_eq_comp, ← map_mul, cosetRep_mul_part, hy, map_mul,
          mul_apply_eq_comp]
      show (∑ q : K ⧸ L, ρ (cosetRep L (g * h * q.out)) (d (cosetPart L (g * h * q.out)))) =
        (∑ q : K ⧸ L, ρ (cosetRep L (g * q.out)) (d (cosetPart L (g * q.out)))) +
          ρ g (∑ q : K ⧸ L, ρ (cosetRep L (h * q.out)) (d (cosetPart L (h * q.out))))
      rw [Finset.sum_congr rfl fun q _ => term q, Finset.sum_add_distrib, map_sum]
      congr 1
      exact sum_cosetRep_mul L h (fun x => ρ (cosetRep L (g * x)) (d (cosetPart L (g * x))))
    -- restricted to `L`, the transfer is the sum of the conjugates of `d`
    have hcorL : ∀ ℓ : L, cor ℓ = ∑ q : K ⧸ L, conjCochain ρ L q.out d ℓ := by
      intro ℓ
      refine Finset.sum_congr rfl fun q _ => ?_
      have hmem : q.out⁻¹ * ℓ * q.out ∈ L := by
        simpa using (inferInstance : L.Normal).conj_mem ℓ ℓ.2 q.out⁻¹
      have e : (ℓ : K) * q.out = q.out * (q.out⁻¹ * ℓ * q.out) := by group
      have hrep : cosetRep L (ℓ * q.out) = q.out := by
        rw [e, cosetRep_mul_mem L _ hmem]
        unfold cosetRep
        rw [QuotientGroup.out_eq']
      have hpart : cosetPart L (ℓ * q.out) = ⟨q.out⁻¹ * ℓ * q.out, hmem⟩ := by
        apply Subtype.ext
        show (cosetRep L (ℓ * q.out))⁻¹ * (ℓ * q.out) = q.out⁻¹ * ℓ * q.out
        rw [hrep, mul_assoc]
      rw [hrep, hpart]
      rfl
    set B : V := ∑ q : K ⧸ L, bg q.out with hB
    refine ⟨n⁻¹ • cor, ?_, ⟨-(n⁻¹ • B), fun ℓ => ?_⟩⟩
    · intro g h
      show n⁻¹ • cor (g * h) = n⁻¹ • cor g + ρ g (n⁻¹ • cor h)
      rw [hcorcoc g h, smul_add, map_smul]
    · have hconj : ∀ q : K ⧸ L, conjCochain ρ L q.out d ℓ = d ℓ + (ρ ℓ (bg q.out) - bg q.out) := by
        intro q
        have e : conjCochain ρ L q.out d ℓ - d ℓ = ρ ℓ (bg q.out) - bg q.out := hbg q.out ℓ
        rw [← e, add_sub_cancel]
      have hsum : cor ℓ = n • d ℓ + (ρ ℓ B - B) := by
        rw [hcorL, Finset.sum_congr rfl fun q _ => hconj q, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, hn, Nat.cast_smul_eq_nsmul, Finset.sum_sub_distrib,
          hB, map_sum]
      show d ℓ - n⁻¹ • cor ℓ = ρ ℓ (-(n⁻¹ • B)) - -(n⁻¹ • B)
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hcard, one_smul, map_neg, map_smul, smul_sub]
      abel

end NormalRestriction

end GroupIso.Classical
