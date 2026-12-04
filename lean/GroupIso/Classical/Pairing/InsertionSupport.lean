import GroupIso.Classical.Pairing.CubicA
import GroupIso.Classical.P6bPrSteps.HomRange
import GroupIso.Classical.W5HomRange.SLFinal
import GroupIso.Classical.W5HomRange.SpFinal
import GroupIso.Classical.W5HomRange.UFinal
import GroupIso.Classical.W5HomRange.OFinal

/-!
# Pairing submodules and the cubic cohomology (Appendix C.5): part InsertionSupport

Split verbatim from `GroupIso/Classical/Pairing.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

/-! ## `tensor:insertion-support` (proof of `tensor:insertion-support`)

Stated here, after `tensor:binary-insertion-support`, which supplies its characteristic-two
containment. -/

section InsertionSupport

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-- **Step: odd characteristic, the constituents** (`tensor:insertion-support`). In odd characteristic,
a simple subquotient of the cubic module `T` that occurs in degree at most two is isomorphic to a
natural, dual or twisted-natural module.

Proof, from `family:derived-transfer` (Lean `family_derived_transfer`): the central sign `-I`
of the full classical group of a factor `i` acts on the joint sum of `T` and the degree-two module
`S₁ ⊗ S₂` as an element `c` of `K[D]`, namely as `(-1)^{a_i}` on `T` and `(-1)^{b_i}` on
`S₁ ⊗ S₂`, where `a_i`, `b_i` count the positions in the factor `i`
(`P6bPrSteps.slot_sign_separation`). An isomorphism of subquotients commutes with `c`, so
`(-1)^{a_i} = (-1)^{b_i}` for every `i` (`P6bPrSteps.false_of_sign_ne`; `2` is invertible). Since
`Σ_i a_i = 3` is odd, `S₁ ⊗ S₂` has exactly one basic factor (`P6bPrSteps.exists_sign_ne`), so it
is `S_u ⊗ K` or `K ⊗ S_u`, which is irreducible, and the simple subquotient is all of it
(`P6bPrSteps.slot_none_iso`, `none_slot_iso`). -/
theorem odd_constituent_basic (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t)
    (N Q : Submodule K ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))
    (hNQ : IsSimpleSubquot
      (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)) N Q)
    (hocc : OccursDeg2 (p := p)
      (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)) N Q) :
    ∃ u : Slot t, SubquotIso
      (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)) N Q
      (sRep (Fm := Fm) p u) ⊤ ⊥ := by
  obtain ⟨o₁, o₂, N', P', hsimp, hiso⟩ := hocc
  -- a module of degree zero or two contradicts the central signs
  have hsign : ∀ b : Fin t → ℕ, Even (∑ i, b i) →
      (∀ i, (Finset.univ.filter fun j : Fin 2 =>
        (![o₁, o₂] j).map Prod.fst = some i).card = b i) → False := by
    intro b hb hbi
    obtain ⟨i, hi⟩ := P6bPrSteps.exists_sign_ne (K := K) hp s₁ s₂ s₃ b hb
    obtain ⟨c, hcT, hcM⟩ := P6bPrSteps.slot_sign_separation hp hF i s₁ s₂ s₃ o₁ o₂
    rw [hbi i] at hcM
    exact P6bPrSteps.false_of_sign_ne hNQ hiso c hcT hcM hi
  rcases o₁ with _ | u <;> rcases o₂ with _ | v
  · exact (hsign 0 (by simp) fun i => P6bPrSteps.sum_card_none i).elim
  · exact ⟨v, subquotIso_trans hsimp.le.le hiso (P6bPrSteps.none_slot_iso hF v hsimp)⟩
  · exact ⟨u, subquotIso_trans hsimp.le.le hiso (P6bPrSteps.slot_none_iso hF u hsimp)⟩
  · refine (hsign (fun i => (Finset.univ.filter fun j : Fin 2 =>
      (![some u, some v] j).map Prod.fst = some i).card) ?_ fun i => rfl).elim
    rw [P6bPrSteps.sum_card_two]
    exact even_two

/-- A natural, dual or Frobenius-twisted natural module of a factor, in the standard basis, is a
basic module in the sense of `IsBasicRep` (with the identity field embedding). -/
theorem isBasicRep_twistDual {p : ℕ} [Fact p.Prime] {t : ℕ} (F : Fin t → ClFactor p) (i : Fin t)
    (r : ℕ) (dual : Bool) :
    IsBasicRep F ((twistDualHom p (F i).n r dual).comp (ClProd.nat F i)) := by
  refine Or.inr ⟨i, RingHom.id _, r, dual, Pi.basisFun _ _, fun g c => ?_⟩
  have h : ∀ x : Fin (F i).n → (F i).K, (∑ k, x k • Pi.basisFun (F i).K (Fin (F i).n) k) = x :=
    fun x => (Pi.basisFun (F i).K (Fin (F i).n)).sum_repr x
  rw [h, h]
  rfl

/-- **Step: odd characteristic, extensions between basic modules split** (`tensor:insertion-support`:
"`Ext_D^1(S, S') = H^1(D, Hom_K(S, S')) = 0`"). In odd characteristic, in the stable range,
`H^1(D, Hom_K(S, S')) = 0` for basic modules `S, S'`.

Proof: this is the case of `family:odd-whole-hom` (its full-space part
`family_odd_whole_hom_full`) for the one-summand space `B = Hom_K(S, S') ≅ Mat(n' × n, K)`, a
`HomSum` of the product `ClProd Fs`, `Fs i = ⟨K, ns i, Fm i⟩`, which is `KProd K ns Fm`; a cocycle
condition over `K` is the one over `F_p`, transported by `LinearMap.toMatrix'`. -/
theorem odd_basic_ext_vanish (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32) (u u' : Slot t) :
    H1Zero ((sRep (Fm := Fm) p u).linHom (sRep (Fm := Fm) p u')) := by
  let Fs : Fin t → ClFactor p := fun i => ⟨K, ns i, Fm i⟩
  have hFs : ClProd.Stable Fs := fun i => ⟨(hF i).1, (hF i).2.1, (hF i).2.2⟩
  let ρX : ClProd Fs →* GL (Fin (ns u.1)) K :=
    (twistDualHom p (ns u.1) u.2.1 u.2.2).comp (ClProd.nat Fs u.1)
  let ρY : ClProd Fs →* GL (Fin (ns u'.1)) K :=
    (twistDualHom p (ns u'.1) u'.2.1 u'.2.2).comp (ClProd.nat Fs u'.1)
  let Hs : HomSum Fs :=
    { s := 1, L := fun _ => K, a := fun _ => ns u'.1, b := fun _ => ns u.1,
      ρX := fun _ => ρX, ρY := fun _ => ρY,
      basicX := fun _ => isBasicRep_twistDual Fs u.1 u.2.1 u.2.2,
      basicY := fun _ => isBasicRep_twistDual Fs u'.1 u'.2.1 u'.2.2 }
  have h1 : H1Zero Hs.rep := family_odd_whole_hom_full hp Fs hFs Hs
  have hX : ∀ g, LinearMap.toMatrix' (sRep (Fm := Fm) p u g) = (ρX g : Matrix _ _ K) := by
    intro g; ext i j
    rw [LinearMap.toMatrix'_apply]
    change ((ρX g : Matrix _ _ K).mulVec (Pi.single j 1)) i = _
    rw [Matrix.mulVec_single_one]; rfl
  have hY : ∀ g, LinearMap.toMatrix' (sRep (Fm := Fm) p u' g) = (ρY g : Matrix _ _ K) := by
    intro g; ext i j
    rw [LinearMap.toMatrix'_apply]
    change ((ρY g : Matrix _ _ K).mulVec (Pi.single j 1)) i = _
    rw [Matrix.mulVec_single_one]; rfl
  have hrep : ∀ g (f : (Fin (ns u.1) → K) →ₗ[K] (Fin (ns u'.1) → K)),
      LinearMap.toMatrix' ((sRep (Fm := Fm) p u).linHom (sRep (Fm := Fm) p u') g f) =
        Hs.rep g (fun _ => LinearMap.toMatrix' f) 0 := by
    intro g f
    rw [Representation.linHom_apply, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hY,
      hX]
    have hd : ((dualHom (ns u.1) (ρX g) : GL (Fin (ns u.1)) K) :
        Matrix (Fin (ns u.1)) (Fin (ns u.1)) K) =
        Matrix.transpose (((ρX g)⁻¹ : GL (Fin (ns u.1)) K) :
          Matrix (Fin (ns u.1)) (Fin (ns u.1)) K) := rfl
    change _ = (ρY g : Matrix (Fin (ns u'.1)) (Fin (ns u'.1)) K) * LinearMap.toMatrix' f *
      Matrix.transpose ((dualHom (ns u.1) (ρX g) : GL (Fin (ns u.1)) K) :
        Matrix (Fin (ns u.1)) (Fin (ns u.1)) K)
    rw [hd, Matrix.transpose_transpose, Matrix.mul_assoc, map_inv]
  intro c _ hc
  let c' : ClProd Fs → (Fin 1 → Matrix (Fin (ns u'.1)) (Fin (ns u.1)) K) :=
    fun g _ => LinearMap.toMatrix' (c g)
  have hc' : ∀ g h, c' (g * h) - (c' g + Hs.rep g (c' h)) ∈ (⊥ : AddSubgroup Hs.B) := by
    intro g h
    have := hc g h
    rw [AddSubgroup.mem_bot, sub_eq_zero] at this ⊢
    funext j
    fin_cases j
    simp only [c', Pi.add_apply]
    rw [this, map_add, hrep]
    rfl
  obtain ⟨b', -, hb'⟩ := h1 c' (fun _ => AddSubgroup.mem_top _) hc'
  refine ⟨Matrix.toLin' (b' 0), AddSubgroup.mem_top _, fun g => ?_⟩
  have := hb' g
  rw [AddSubgroup.mem_bot, sub_eq_zero] at this ⊢
  apply LinearMap.toMatrix'.injective
  have h0 := congrFun this 0
  simp only [c', Pi.sub_apply] at h0
  have hb1 : (fun _ : Fin Hs.s => LinearMap.toMatrix' (Matrix.toLin' (b' 0))) = b' := by
    funext j
    fin_cases j
    exact LinearMap.toMatrix'_toLin' _
  rw [map_sub, hrep, LinearMap.toMatrix'_toLin', h0, hb1]

omit [Fintype K] in
/-- **Step: odd characteristic, semisimplicity** (`tensor:insertion-support`: "Hence `P` is semisimple").
If every simple subquotient of an invariant `P ≤ T` is isomorphic to a basic module and
`H^1(D, Hom_K(S, S')) = 0` for all basic modules, then `P` is the sum of the images of the
equivariant maps from basic modules (`le_iSup_range_of_basic`: by induction on a composition
series, the obstruction cocycle `g ↦ g·s - s` of a linear section lies in `H^1(D, Hom(S, M)) = 0`). -/
theorem odd_semisimple_span (s₁ s₂ s₃ : Slot t)
    (hExt : ∀ u u' : Slot t, H1Zero ((sRep (Fm := Fm) p u).linHom (sRep (Fm := Fm) p u')))
    (P : Submodule K ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) g x ∈ P)
    (hbasic : ∀ N Q, N ≤ P →
      IsSimpleSubquot (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
        (sRep (Fm := Fm) p s₃)) N Q →
      ∃ u : Slot t, SubquotIso
        (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃)) N Q
        (sRep (Fm := Fm) p u) ⊤ ⊥) :
    P ≤ ⨆ (u : Slot t) (φ : (Fin (ns u.1) → K) →ₗ[K]
        ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))
      (_ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g =
        cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) g ∘ₗ φ),
      LinearMap.range φ := by
  exact le_iSup_range_of_basic (fun u : Slot t => sRep (Fm := Fm) p u) _ hExt P hP hbasic

/-- **Step: odd characteristic, maps from a basic module, one special unitary factor** (`tensor:insertion-support`). In odd characteristic, if the factor `k` of `D` is `SU(σ, H)` and the basic module
`S = V_{d₀}^{[r₀]}` and the three positions of the cubic module `T` all belong to it, the image of
every equivariant map `S → T` lies in `J(T)`.

Proved (wave 5, no citation): `W5HomRange.same_factor_hom_range_unitary`. In an orthonormal frame
of `H` (`P6bDerTr.unit_frame`) the special unitary group is `{(M^σ)ᵀ M = 1, det M = 1}`; it
contains the sign elements and signed swaps, so the coordinates of `φ` have the special linear
closed form, and the blocks `[[a, b], [-σ b, σ a]]` (`a σ(a) + b σ(b) = 1`) force the twist
conditions of the three insertion terms (`τ₃ = τ₂ ∘ σ`, where `V^* ≅ V^{[σ]}`) and kill the
diagonal term. This replaces the paper's currying argument (`tensor:insertion-support`), which needs
the degree-two Hom spaces. -/
theorem odd_same_factor_hom_range_unitary (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32)
    (k : Fin t) (σ : K ≃+* K) (H : Matrix (Fin (ns k)) (Fin (ns k)) K)
    (hk : Fm k = .unitary σ H) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  have hV := (hF k).1
  rw [hk] at hV
  exact W5HomRange.same_factor_hom_range_unitary hp k (by have := (hF k).2.1; omega) σ H hk hV
    r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ

/-- **Step: odd characteristic, maps from a basic module, one orthogonal factor** (`tensor:insertion-support`). In odd characteristic, if the factor `k` of `D` is `Ω(Q)` and the basic module
`S = V_{d₀}^{[r₀]}` and the three positions of the cubic module `T` all belong to it, the image of
every equivariant map `S → T` lies in `J(T)`.

Proved (wave 5, no citation): `W5HomRange.same_factor_hom_range_orthogonal`. In an orthogonal
frame of `Q` with an orthonormal block `R` (`W5HomRange.orth_frame_R`), a product of two
reflections in vectors of equal value is a commutator in `O(Q)`, hence lies in `Ω(Q)`; the
correcting reflection is placed on two fresh coordinates of `R`. Signs, swaps and the reflections
in `e_x + c e_y` and `e_x + e_y + e_s + e_t` give the closed form on `R`, the twist conditions and
the vanishing of the diagonal term, and the reflections in `e_z - s e_x - t e_y` show that
`φ - α φ_A - β φ_B - γ φ_C` (insertions of the twisted inverse Gram tensors) vanishes. This
replaces the paper's currying argument (`tensor:insertion-support`). -/
theorem odd_same_factor_hom_range_orthogonal (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32)
    (k : Fin t) (Q : QuadraticForm K (Fin (ns k) → K)) (hk : Fm k = .orthogonal Q)
    (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  have hV := (hF k).1
  rw [hk] at hV
  exact W5HomRange.same_factor_hom_range_orthogonal hp k (hF k).2.1 Q hk hV
    r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ

/-- **Step: odd characteristic, maps from a basic module, one symplectic, unitary or orthogonal
factor** (`tensor:insertion-support`). In odd characteristic, if the factor `k` of `D` is not special
linear and the basic module `S = V_{d₀}^{[r₀]}` and the three positions of the cubic module `T` all
belong to it, the image of every equivariant map `S → T` lies in `J(T)`.

Proved (wave 5) by cases: the symplectic case is `W5HomRange.same_factor_hom_range_symplectic`
(the form of `φ(s)` vanishes on triples in mutually orthogonal hyperbolic planes by the plane
involutions, and the coordinate argument of `tensor:binary-insertion-support` applies in every
characteristic); the unitary and orthogonal cases are `odd_same_factor_hom_range_unitary` and
`odd_same_factor_hom_range_orthogonal`. No citation. -/
theorem odd_same_factor_hom_range_nonlinear (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32)
    (k : Fin t) (hk : Fm k ≠ .linear) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  have hV := (hF k).1
  have hn : 64 ≤ ns k := (hF k).2.1
  cases hc : Fm k with
  | linear => exact absurd hc hk
  | symplectic J =>
    rw [hc] at hV
    exact W5HomRange.same_factor_hom_range_symplectic hp k (by omega) J hc hV r₀ r₁ r₂ r₃
      d₀ d₁ d₂ d₃ φ hφ
  | unitary σ H =>
    exact odd_same_factor_hom_range_unitary hp hF k σ H hc r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ
  | orthogonal Q =>
    exact odd_same_factor_hom_range_orthogonal hp hF k Q hc r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ

/-- **Step: odd characteristic, maps from a basic module, one factor** (`tensor:insertion-support`). In
odd characteristic, if the basic module `S = S_u` and the three positions of the cubic module `T`
all belong to one factor of `D`, the image of every equivariant map `S → T` lies in `J(T)`.

The paper curries the map to a `D`-map `T₃^* ⊗ S → T₁ ⊗ T₂`, computes the degree-two Hom spaces
(the three Brauer pairing diagrams, with no isolated simple-block map on the nonsplit components)
and uncurries to the three insertions (`tensor:insertion-support`; it divides only by two).

Proved (wave 5): a special linear factor is `W5HomRange.same_factor_hom_range_linear` (proved,
no citation): the coordinates `F a i j l` of `φ(e_a)` are supported on paired indices (sign
elements, `p` odd), constant on each pairing pattern (signed swaps), and a transvection
`1 + c E_{xy}` moving a single index shows that a nonzero coefficient of the pattern
`(a; a, b, b)` (resp. `(a; b, a, b)`, `(a; b, b, a)`) forces a natural and a dual module with the
same twist at the other two positions, and that the diagonal term `Σ_a e_a^{⊗3}` vanishes; so
`φ = α ι_A + β ι_B + γ ι_C` with the three insertions of the invariant tensor `Σ_b e_b ⊗ e_b`.
The other types are `odd_same_factor_hom_range_nonlinear` (symplectic: plane involutions and the
coordinate argument of `tensor:binary-insertion-support`; special unitary: the special linear argument in an
orthonormal frame with unitary `2 × 2` blocks; orthogonal: reflection pairs in an orthogonal
frame). All cases are proved with no citation. -/
theorem odd_same_factor_hom_range (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32)
    (s₁ s₂ s₃ u : Slot t) (h₁ : s₁.1 = u.1) (h₂ : s₂.1 = u.1) (h₃ : s₃.1 = u.1)
    (φ : (Fin (ns u.1) → K) →ₗ[K]
      ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g =
      cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) := by
  obtain ⟨k, r₀, d₀⟩ := u
  obtain ⟨k₁, r₁, d₁⟩ := s₁
  obtain ⟨k₂, r₂, d₂⟩ := s₂
  obtain ⟨k₃, r₃, d₃⟩ := s₃
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  by_cases hL : Fm k₃ = .linear
  · exact W5HomRange.same_factor_hom_range_linear hp k₃ (by have := (hF k₃).2.1; omega) hL
      r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ
  · exact odd_same_factor_hom_range_nonlinear hp hF k₃ hL r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ

/-- **Step: odd characteristic, maps from a basic module** (`tensor:insertion-support`). In odd
characteristic, the image of every equivariant map from a basic module `S` into `T` lies in
`J(T)`.

Proof: a factor `i'` other than the factor `u.1` of `S = S_u` acts trivially on `S`, so it fixes
the image of `φ`. If exactly one position of `T` belongs to `i'`, the fixed space `T^{D_{i'}}` is
zero (the slot module has no fixed vector); if exactly two positions belong to `i'`, then
`T^{D_{i'}} = κ_j(B_j ⊗ T_j) ≤ J(T)` for the remaining position `j`; if no position belongs to
`u.1`, then `φ = 0` because `S` is irreducible and not trivial
(`P6bPrSteps.hom_range_le_of_not_same`). The remaining configuration, in which the four modules
belong to one factor, is `odd_same_factor_hom_range` (the paper's currying argument; in Lean a
coordinate computation for each classical type, proved with no citation). -/
theorem odd_basic_hom_range (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ u : Slot t)
    (φ : (Fin (ns u.1) → K) →ₗ[K]
      ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p u g =
      cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
      (sRep (Fm := Fm) p s₃) := by
  by_cases h : s₁.1 = u.1 ∧ s₂.1 = u.1 ∧ s₃.1 = u.1
  · exact odd_same_factor_hom_range hp hF s₁ s₂ s₃ u h.1 h.2.1 h.2.2 φ hφ
  · exact P6bPrSteps.hom_range_le_of_not_same φ hF hφ h

/-- The odd-characteristic containment of `tensor:insertion-support` (ii) (`tensor:insertion-support`):
the constituents are basic (`odd_constituent_basic`), `P` is semisimple (`odd_semisimple_span`,
with `odd_basic_ext_vanish`), and the image of every map from a basic module lies in `J(T)`
(`odd_basic_hom_range`). -/
theorem odd_containment (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t)
    (P : Submodule K ((Fin (ns s₁.1) → K) ⊗[K] ((Fin (ns s₂.1) → K) ⊗[K] (Fin (ns s₃.1) → K))))
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) g x ∈ P)
    (hocc : ∀ N Q, N ≤ P →
      IsSimpleSubquot (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
        (sRep (Fm := Fm) p s₃)) N Q →
      OccursDeg2 (p := p) (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
        (sRep (Fm := Fm) p s₃)) N Q) :
    P ≤ pairingSub (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂) (sRep (Fm := Fm) p s₃) := by
  refine (odd_semisimple_span s₁ s₂ s₃ (odd_basic_ext_vanish hp hF) P hP
    fun N Q hNP hNQ => odd_constituent_basic hp hF s₁ s₂ s₃ N Q hNQ (hocc N Q hNP hNQ)).trans ?_
  exact iSup_le fun u => iSup_le fun φ => iSup_le fun hφ =>
    odd_basic_hom_range hp hF s₁ s₂ s₃ u φ hφ

/-- **`tensor:insertion-support`**, in every characteristic, for a product of
stable derived classical groups with common field `K` and `T = T₁ ⊗ T₂ ⊗ T₃` of basic modules:

1. `𝒥_T` is injective, so `J(T) ≅ ⊕_i T_i ⊗ B_i`;
2. if every composition factor of a `D`-submodule `P ≤ T` occurs in degree at most two, then
   `P ≤ J(T)`, and no simple submodule of `T/J(T)` occurs in degree at most two;
(The prime-field descent of `tensor:insertion-support` is `tensor_insertion_support_descent`
(`F1ClCoh/InsertionDescent.lean`, positions of one natural dimension) and
`tensor_insertion_support_descent_gen` (`F2ClCoh/InsertionDescentGen.lean`, positions of any
natural dimensions): the twisted decomposition carries the prime-field `J(T)` onto the product of
the pairing submodules of the defining-field components. Clause (iii),
computing these bases, maps, images and kernels by linear equations in time
`p^{O(d)} poly(ℓ, log p)`, is `tensor_insertion_support_alg` and `tensor_insertion_support_alg_full`
(`F2ClCoh/InsMain.lean`; polynomial time with `p` in unary).)

Proof (`tensor:insertion-support`): (i) is `pairingMap_injective`; the containment in (ii) is
`tensor_binary_insertion_support` in characteristic 2 and `odd_containment` otherwise; the socle
assertion follows from it and `pairingSub_occursDeg2` (`not_occursDeg2_of_containment`). -/
theorem tensor_insertion_support (hF : KProd.InRange Fm 64 32) (s₁ s₂ s₃ : Slot t) :
    let ρ₁ := sRep (Fm := Fm) p s₁
    let ρ₂ := sRep (Fm := Fm) p s₂
    let ρ₃ := sRep (Fm := Fm) p s₃
    let ρT := cubeRep ρ₁ ρ₂ ρ₃
    Function.Injective (pairingMap ρ₁ ρ₂ ρ₃) ∧
    (∀ P : Submodule K _, (∀ g, ∀ x ∈ P, ρT g x ∈ P) →
      (∀ N Q, N ≤ P → IsSimpleSubquot ρT N Q → OccursDeg2 (p := p) ρT N Q) →
      P ≤ pairingSub ρ₁ ρ₂ ρ₃) ∧
    ∀ S : Submodule K _, IsSimpleSubquot ρT S (pairingSub ρ₁ ρ₂ ρ₃) →
      ¬OccursDeg2 (p := p) ρT S (pairingSub ρ₁ ρ₂ ρ₃) := by
  intro ρ₁ ρ₂ ρ₃ ρT
  have hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃) :=
    pairingMap_injective (hF.mono (by norm_num) (by norm_num)) s₁ s₂ s₃
  have hcont : ∀ P : Submodule K _, (∀ g, ∀ x ∈ P, ρT g x ∈ P) →
      (∀ N Q, N ≤ P → IsSimpleSubquot ρT N Q → OccursDeg2 (p := p) ρT N Q) →
      P ≤ pairingSub ρ₁ ρ₂ ρ₃ := by
    intro P hP hocc
    by_cases hp2 : p = 2
    · subst hp2
      exact tensor_binary_insertion_support (hF.mono (by norm_num) (by norm_num))
        (kprod_types_of_valid fun i => (hF i).1) s₁ s₂ s₃ P hP hocc
    · exact odd_containment hp2 hF s₁ s₂ s₃ P hP hocc
  exact ⟨hinj, hcont, not_occursDeg2_of_containment ρT _ (pairingSub_occursDeg2 s₁ s₂ s₃) hcont⟩

end InsertionSupport

end GroupIso.Classical
