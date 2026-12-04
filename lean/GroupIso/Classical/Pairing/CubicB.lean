import GroupIso.Classical.Pairing.InsertionSupport
import GroupIso.Classical.PrCubB.Witt
import GroupIso.Classical.PrCubB.GLDet
import GroupIso.Classical.PrCubB.PairInj
import GroupIso.Classical.PrCubB.SpPair
import GroupIso.Classical.W23DV.Main
import GroupIso.Classical.W4PrB.OmegaNat
import GroupIso.Classical.W4PrB.SUCubic
import GroupIso.Classical.W5CubH1.Restrict
import GroupIso.Classical.W5CubH1.SUStab
import GroupIso.Classical.W6CubH1.OmegaSplit
import GroupIso.Classical.W6CubH1.SUEven
import GroupIso.Classical.W6CubH1.SUOdd
import GroupIso.Classical.W6CubH1.OnsInst

/-!
# Pairing submodules and the cubic cohomology (Appendix C.5): part CubicB

Split verbatim from `GroupIso/Classical/Pairing.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

Step P6 (second wave, key `PrCubB`, helpers in `Classical/PrCubB/`, namespace
`GroupIso.Classical.P6bPrCubB`): `binary_pairingMap_injective`, `tensor_gl_cohomology_det`,
`unitary_wittGE`, `sp_pairing_coh_injective` and `sp_pairing_h1_surj` are proved without cited
axioms. `su_natural_h1`, `su_cubic_h1_quot`, `omega_natural_h1` and `omega_cubic_h1_quot` (the
parabolic calculations of `family:cohomology-cubic-pairing-quotients`) were stated with `sorry`
(their later status is given below).

Wave 4 (key `PrB`, helpers in `Classical/W4PrB/`, namespace `GroupIso.W4PrB`): `omega_natural_h1`
is proved (odd-index parabolic, `OmegaNat.lean`), `su_natural_h1` is proved (central scalars and
`family:unitary-h1-transfer`, `SUNat.lean`, no cited axiom), and `su_cubic_h1_quot` is reduced to
its trivial-central-character case `su_cubic_h1_quot_trivChar` (`SUCubic.lean`).

Wave 5 (key `CubH1`, helpers in `Classical/W5CubH1/`, namespace `GroupIso.W5CubH1`):
`omega_cubic_h1_quot` and `su_cubic_h1_quot_trivChar` are reduced, by odd-index restriction
(`group:restriction-average` for quotient modules, `W5CubH1.h1QuotZero_of_subgroup_index`), to the
calculations on the parabolic `omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar`. The odd index
of the unitary parabolic is proved without citation (`W5CubH1.suStab_index_odd`).

Wave 6 (key `CubH1`, helpers in `Classical/W6CubH1/`, namespace `GroupIso.W6CubH1`): the paper's
radical calculation on a parabolic with abelian radical is proved in an abstract form
(`W6CubH1.block_core`: Levi normalization, the weight grading, homogeneity of `J(T)` and the
vanishing of additive Levi maps from the radical parameters, `tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`). Hence the split type of `omega_cubic_h1_stab` (`W6CubH1.omega_split_core`) and the
even dimension of `su_cubic_h1_stab_trivChar` (`W6CubH1.su_even_core`) are proved, without cited
axioms beyond those of `tensor:gl-cohomology`. The odd dimension of `su_cubic_h1_stab_trivChar`
(`su_cubic_h1_stab_trivChar_odd`, `tensor:su-cubic-cohomology`, radical not abelian) is proved through
`W6CubH1.odd_core` / `W6CubH1.su_odd_core` (Levi, center and quotient steps; the Levi `H^2` of the
one-dimensional characters comes from the proof of `tensor:gl-cohomology`,
through `family:trivial-h2`, i.e. `steinberg81`), so
`su_cubic_h1_stab_trivChar` is proved. The nonsplit type of `omega_cubic_h1_stab`
(`omega_cubic_h1_stab_nonsplit`, `tensor:omega-cubic-cohomology`, radical not abelian, Levi
`GL(m, K) × SO(Z)`) is proved through `W6CubH1.ons_core` / `W6CubH1.omega_nonsplit_core`, so
`omega_cubic_h1_stab` and `tensor_omega_cubic_cohomology` are proved.
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

section CharTwoCubic

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-! ## Tools for the cubic cohomology calculations (`app:classical`)

Shared by `tensor:gl-cohomology`, the symplectic, unitary and orthogonal cubic lemmas and the
assembly of `tensor:cubic-cohomology`. -/

section CubicTools

variable {k G : Type} [Field k] [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]

/-- `(T/J(T))^G = 0` and `H^1(G, T/J(T)) = 0` for the cubic module `T = T₁ ⊗ T₂ ⊗ T₃` and its
pairing submodule `J(T)`: the conclusion of `tensor:cubic-cohomology` and of the
lemmas `tensor:sp/su/omega-cubic-cohomology`. -/
def CubicVanish (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (ρ₃ : Representation k G V₃) : Prop :=
  H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ∧
    H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup

/-- `J(T)` is a `G`-submodule of `T` (the insertion map is equivariant). -/
theorem pairingSub_invariant (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (ρ₃ : Representation k G V₃) (g : G) {x : V₁ ⊗[k] (V₂ ⊗[k] V₃)}
    (hx : x ∈ pairingSub ρ₁ ρ₂ ρ₃) : cubeRep ρ₁ ρ₂ ρ₃ g x ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨paramRep ρ₁ ρ₂ ρ₃ g y, LinearMap.congr_fun (pairingMap_equivariant ρ₁ ρ₂ ρ₃ g) y⟩

/-- `H^1(G, J) = 0` makes `i_1 : H^1(G, J) → H^1(G, T)` injective (`H1MapInj`). -/
theorem h1MapInj_of_h1QuotZero {W : Type} [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) (J T : AddSubgroup W) (hJ : H1QuotZero ρ J ⊥) :
    H1MapInj ρ J T := by
  intro c hcJ hc _
  obtain ⟨b, hbJ, hb⟩ := hJ c hcJ fun g h => by
    rw [hc g h, AddSubgroup.mem_bot]; abel
  exact ⟨b, hbJ, fun g => by simpa [sub_eq_zero] using hb g⟩

/-- `H^2(G, J) = 0` makes `i_2 : H^2(G, J) → H^2(G, T)` injective (`H2MapInj`). -/
theorem h2MapInj_of_h2QuotZero {W : Type} [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) (J T : AddSubgroup W) (hJ : H2QuotZero ρ J ⊥) :
    H2MapInj ρ J T := by
  intro f hfJ hf _
  obtain ⟨b, hbJ, hb⟩ := hJ f hfJ fun g h l => by rw [hf g h l]; exact AddSubgroup.zero_mem _
  exact ⟨b, hbJ, fun g h => by simpa [sub_eq_zero] using hb g h⟩

/-- `H^1(G, T) = 0` makes `i_1 : H^1(G, J) → H^1(G, T)` surjective (`H1MapSurj`). -/
theorem h1MapSurj_of_h1Zero {W : Type} [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) (J : AddSubgroup W) (h1 : H1Zero ρ) : H1MapSurj ρ J ⊤ := by
  intro c _ hc
  obtain ⟨b, -, hb⟩ := h1 c (fun _ => AddSubgroup.mem_top _) fun g h => by
    rw [hc g h, AddSubgroup.mem_bot]; abel
  refine ⟨0, fun _ => J.zero_mem, fun g h => by simp, b, AddSubgroup.mem_top _, fun g => ?_⟩
  simpa [sub_eq_zero] using hb g

/-- **Fixed vectors of `T/J(T)`** (`family:quotient-cocycles` (1); `tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`, `tensor:cubic-cohomology`): if `T^G = 0` and `H^1(G, J(T)) = 0`, then `(T/J(T))^G = 0`. -/
theorem cubic_h0_of_pairing_h1 (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (ρ₃ : Representation k G V₃) (h0 : (cubeRep ρ₁ ρ₂ ρ₃).invariants = ⊥)
    (hJ : H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ⊥) :
    H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  intro x _ hx
  obtain ⟨x', -, hxx', hfix⟩ := (family_quotient_cocycles (cubeRep ρ₁ ρ₂ ρ₃) _ ⊤ le_top).1
    (h1MapInj_of_h1QuotZero _ _ _ hJ) x (AddSubgroup.mem_top _) hx
  have hx' : x' ∈ (cubeRep ρ₁ ρ₂ ρ₃).invariants := hfix
  rw [h0, Submodule.mem_bot] at hx'
  rwa [hx', sub_zero] at hxx'

/-- **The quotient test for `J(T) ≤ T`** (`family:quotient-cocycles`; `tensor:cubic-cohomology`): if
`T^G = 0`, `H^1(G, T) = 0` and `H^1(G, J(T)) = H^2(G, J(T)) = 0`, then `T/J(T)` has no fixed
vectors and no first cohomology. -/
theorem cubicVanish_of_cohomology (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (ρ₃ : Representation k G V₃) (h0 : (cubeRep ρ₁ ρ₂ ρ₃).invariants = ⊥)
    (h1 : H1Zero (cubeRep ρ₁ ρ₂ ρ₃))
    (hJ1 : H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ⊥)
    (hJ2 : H2QuotZero (cubeRep ρ₁ ρ₂ ρ₃) (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ⊥) :
    CubicVanish ρ₁ ρ₂ ρ₃ :=
  ⟨cubic_h0_of_pairing_h1 ρ₁ ρ₂ ρ₃ h0 hJ1,
    (family_quotient_cocycles (cubeRep ρ₁ ρ₂ ρ₃) _ ⊤ le_top).2.2
      (h2MapInj_of_h2QuotZero _ _ _ hJ2) (h1MapSurj_of_h1Zero _ _ h1)⟩

/-- **`J(T)` is a direct sum of natural modules** (`tensor:insertion-support`, `tensor:binary-cubic-invariants`, `tensor:cubic-cohomology`): if
`𝒥_T` is injective, then `J(T) ≅ ⊕_i T_i ⊗ B_i` with trivial action on each `B_i`, so
`H^j(G, J(T)) ≅ ⊕_i H^j(G, T_i) ⊗ B_i` vanishes when every `H^j(G, T_i)` does (`j = 1, 2`): the
cocycles are transported through `𝒫(T) ≅ J(T)` and split into coordinates along bases of the
finite-dimensional trivial modules `B_i`. -/
theorem pairingSub_cohomology_of_injective [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    [FiniteDimensional k V₃] (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (ρ₃ : Representation k G V₃) (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃)) :
    ((H1Zero ρ₁ ∧ H1Zero ρ₂ ∧ H1Zero ρ₃) →
      H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ⊥) ∧
    ((H2Zero ρ₁ ∧ H2Zero ρ₂ ∧ H2Zero ρ₃) →
      H2QuotZero (cubeRep ρ₁ ρ₂ ρ₃) (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ⊥) := by
  classical
  -- coordinates along bases of the invariant pairing spaces `B_i`
  let b₁ := Module.finBasis k (pB₁ ρ₂ ρ₃)
  let b₂ := Module.finBasis k (pB₂ ρ₁ ρ₃)
  let b₃ := Module.finBasis k (pB₃ ρ₁ ρ₂)
  let d₁ := Module.finrank k (pB₁ ρ₂ ρ₃)
  let d₂ := Module.finrank k (pB₂ ρ₁ ρ₃)
  let d₃ := Module.finrank k (pB₃ ρ₁ ρ₂)
  let Φ₁ : (Fin d₁ → V₁) →ₗ[k] V₁ ⊗[k] (V₂ ⊗[k] V₃) :=
    ∑ i, (TensorProduct.mk k V₁ (V₂ ⊗[k] V₃)).flip (b₁ i : V₂ ⊗[k] V₃) ∘ₗ LinearMap.proj i
  let Φ₂ : (Fin d₂ → V₂) →ₗ[k] V₁ ⊗[k] (V₂ ⊗[k] V₃) :=
    ∑ i, kappa₂ ∘ₗ TensorProduct.mk k (V₁ ⊗[k] V₃) V₂ (b₂ i : V₁ ⊗[k] V₃) ∘ₗ LinearMap.proj i
  let Φ₃ : (Fin d₃ → V₃) →ₗ[k] V₁ ⊗[k] (V₂ ⊗[k] V₃) :=
    ∑ i, kappa₃ ∘ₗ TensorProduct.mk k (V₁ ⊗[k] V₂) V₃ (b₃ i : V₁ ⊗[k] V₂) ∘ₗ LinearMap.proj i
  let Φ := Φ₁.coprod (Φ₂.coprod Φ₃)
  let π := (piRep d₁ ρ₁).prod ((piRep d₂ ρ₂).prod (piRep d₃ ρ₃))
  have hΦ₁ : ∀ x, Φ₁ x = ∑ i, x i ⊗ₜ[k] (b₁ i : V₂ ⊗[k] V₃) := fun x => by
    simp [Φ₁, LinearMap.sum_apply]
    rfl
  have hΦ₂ : ∀ y, Φ₂ y = ∑ i, kappa₂ ((b₂ i : V₁ ⊗[k] V₃) ⊗ₜ[k] y i) := fun y => by
    simp [Φ₂, LinearMap.sum_apply]
  have hΦ₃ : ∀ z, Φ₃ z = ∑ i, kappa₃ ((b₃ i : V₁ ⊗[k] V₂) ⊗ₜ[k] z i) := fun z => by
    simp [Φ₃, LinearMap.sum_apply]
  have hΦ : ∀ x : (Fin d₁ → V₁) × ((Fin d₂ → V₂) × (Fin d₃ → V₃)),
      Φ x = pairingMap ρ₁ ρ₂ ρ₃ (∑ i, x.1 i ⊗ₜ b₁ i,
        (∑ i, b₂ i ⊗ₜ x.2.1 i, ∑ i, b₃ i ⊗ₜ x.2.2 i)) := by
    rintro ⟨x, y, z⟩
    show Φ₁ x + (Φ₂ y + Φ₃ z) = _
    rw [hΦ₁, hΦ₂, hΦ₃]
    simp [pairingMap, map_sum]
  -- `Φ` is injective
  have hcoord : ∀ {X : Type} [AddCommGroup X] [Module k X] {d : ℕ} {Y : Type}
      [AddCommGroup Y] [Module k Y] (b : Module.Basis (Fin d) k Y) (x : Fin d → X),
      ∑ i, x i ⊗ₜ[k] b i = 0 → x = 0 := by
    intro X _ _ d Y _ _ b x hx
    funext j
    have := congrArg (tensorCoord (b.coord j)) hx
    simp only [map_sum, tensorCoord_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
      map_zero] at this
    simpa [Finsupp.single_apply] using this
  have hcoord' : ∀ {X : Type} [AddCommGroup X] [Module k X] {d : ℕ} {Y : Type}
      [AddCommGroup Y] [Module k Y] (b : Module.Basis (Fin d) k Y) (x : Fin d → X),
      ∑ i, b i ⊗ₜ[k] x i = 0 → x = 0 := by
    intro X _ _ d Y _ _ b x hx
    refine hcoord b x ?_
    have := congrArg (TensorProduct.comm k Y X) hx
    simpa [map_sum] using this
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, y, z⟩ hx
    rw [LinearMap.mem_ker, hΦ] at hx
    have h0 := hinj (hx.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero] at h0
    obtain ⟨h1, h2, h3⟩ := h0
    rw [Submodule.mem_bot, Prod.mk_eq_zero, Prod.mk_eq_zero]
    exact ⟨hcoord b₁ x h1, hcoord' b₂ y h2, hcoord' b₃ z h3⟩
  -- the range of `Φ` is `J(T)`
  have hrange : LinearMap.range Φ = pairingSub ρ₁ ρ₂ ρ₃ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hΦ]
      exact LinearMap.mem_range_self _ _
    · rintro _ ⟨⟨a, b, c⟩, rfl⟩
      refine ⟨(fun i => tensorCoord (b₁.coord i) a,
        (fun i => tensorCoord (b₂.coord i) (TensorProduct.comm k _ _ b),
          fun i => tensorCoord (b₃.coord i) (TensorProduct.comm k _ _ c))), ?_⟩
      rw [hΦ]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (tensor_eq_sum_coord b₁ a).symm
      · apply (TensorProduct.comm k _ _).injective
        rw [map_sum]
        simp only [TensorProduct.comm_tmul]
        exact (tensor_eq_sum_coord b₂ _).symm
      · apply (TensorProduct.comm k _ _).injective
        rw [map_sum]
        simp only [TensorProduct.comm_tmul]
        exact (tensor_eq_sum_coord b₃ _).symm
  -- `Φ` is equivariant
  have hfe : ∀ g x, Φ (π g x) = cubeRep ρ₁ ρ₂ ρ₃ g (Φ x) := by
    rintro g ⟨x, y, z⟩
    show Φ₁ (piRep d₁ ρ₁ g x) + (Φ₂ (piRep d₂ ρ₂ g y) + Φ₃ (piRep d₃ ρ₃ g z)) =
      cubeRep ρ₁ ρ₂ ρ₃ g (Φ₁ x + (Φ₂ y + Φ₃ z))
    rw [hΦ₁, hΦ₂, hΦ₃, hΦ₁, hΦ₂, hΦ₃, map_add, map_add, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hb := (b₁ i).2 g
      rw [Representation.tprod_apply] at hb
      simp [cubeRep, Representation.tprod_apply, hb]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [piRep_apply, ← kappa₂_equivariant, (b₂ i).2 g]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [piRep_apply, ← kappa₃_equivariant, (b₃ i).2 g]
  rw [← hrange]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  · exact h1QuotZero_range_of_injective π _ Φ hΦinj hfe
      (h1Zero_prod _ _ π (fun _ => rfl) (h1Zero_pi d₁ ρ₁ h₁)
        (h1Zero_prod _ _ _ (fun _ => rfl) (h1Zero_pi d₂ ρ₂ h₂) (h1Zero_pi d₃ ρ₃ h₃)))
  · exact h2QuotZero_range_of_injective π _ Φ hΦinj hfe
      (h2Zero_prod _ _ π (fun _ => rfl) (h2Zero_pi d₁ ρ₁ h₁)
        (h2Zero_prod _ _ _ (fun _ => rfl) (h2Zero_pi d₂ ρ₂ h₂) (h2Zero_pi d₃ ρ₃ h₃)))

/-- `J(T)` as the sum of the three insertion images. -/
theorem pairingSub_eq_sup {k G V₁ V₂ V₃ : Type} [Field k] [Group G] [AddCommGroup V₁]
    [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃) :
    pairingSub ρ₁ ρ₂ ρ₃ = LinearMap.range (LinearMap.lTensor V₁ (pB₁ ρ₂ ρ₃).subtype) ⊔
      (LinearMap.range (kappa₂ ∘ₗ LinearMap.rTensor V₂ (pB₂ ρ₁ ρ₃).subtype) ⊔
        LinearMap.range (kappa₃ ∘ₗ LinearMap.rTensor V₃ (pB₃ ρ₁ ρ₂).subtype)) := by
  simp only [pairingSub, pairingMap, LinearMap.range_coprod]

/-- Invariants correspond under an equivariant linear isomorphism. -/
theorem invariants_map_equiv {W W' : Type} [AddCommGroup W] [Module k W] [AddCommGroup W']
    [Module k W'] (ρ : Representation k G W) (ρ' : Representation k G W') (f : W ≃ₗ[k] W')
    (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) :
    ρ.invariants.map f.toLinearMap = ρ'.invariants := by
  ext y
  simp only [Submodule.mem_map, Representation.mem_invariants, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩ g
    rw [← hf, hx]
  · intro hy
    refine ⟨f.symm y, fun g => f.injective ?_, f.apply_symm_apply y⟩
    rw [hf, f.apply_symm_apply, hy]

/-- **Transport of the cubic quotient statement** along isomorphisms of the three tensor factors
(used to identify dual occurrences through an invariant form, `tensor:omega-cubic-cohomology`): if
`e_i : T_i ≅ T_i'` are `G`-isomorphisms, then `e₁ ⊗ e₂ ⊗ e₃` maps `J(T)` onto `J(T')` (it carries
each `B_i` onto `B_i'` and commutes with the insertions), so `CubicVanish` passes from `T'` to
`T`. -/
theorem cubicVanish_of_equiv {V₁' V₂' V₃' : Type} [AddCommGroup V₁'] [Module k V₁']
    [AddCommGroup V₂'] [Module k V₂'] [AddCommGroup V₃'] [Module k V₃']
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    (ρ₁' : Representation k G V₁') (ρ₂' : Representation k G V₂') (ρ₃' : Representation k G V₃')
    (e₁ : V₁ ≃ₗ[k] V₁') (e₂ : V₂ ≃ₗ[k] V₂') (e₃ : V₃ ≃ₗ[k] V₃')
    (he₁ : ∀ g x, e₁ (ρ₁ g x) = ρ₁' g (e₁ x)) (he₂ : ∀ g x, e₂ (ρ₂ g x) = ρ₂' g (e₂ x))
    (he₃ : ∀ g x, e₃ (ρ₃ g x) = ρ₃' g (e₃ x)) (h : CubicVanish ρ₁' ρ₂' ρ₃') :
    CubicVanish ρ₁ ρ₂ ρ₃ := by
  set f₁ := TensorProduct.congr e₂ e₃
  set f₂ := TensorProduct.congr e₁ e₃
  set f₃ := TensorProduct.congr e₁ e₂
  set E := TensorProduct.congr e₁ f₁
  have hE : ∀ g t, E (cubeRep ρ₁ ρ₂ ρ₃ g t) = cubeRep ρ₁' ρ₂' ρ₃' g (E t) := by
    intro g t
    suffices H : E.toLinearMap ∘ₗ cubeRep ρ₁ ρ₂ ρ₃ g = cubeRep ρ₁' ρ₂' ρ₃' g ∘ₗ E.toLinearMap from
      LinearMap.congr_fun H t
    refine TensorProduct.ext_threefold' fun a b c => ?_
    simp [E, f₁, cubeRep, Representation.tprod_apply, he₁, he₂, he₃]
  have hf : ∀ {X Y X' Y' : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
      (σ : Representation k G X) (τ : Representation k G Y) (σ' : Representation k G X')
      (τ' : Representation k G Y') (a : X ≃ₗ[k] X') (b : Y ≃ₗ[k] Y'),
      (∀ g x, a (σ g x) = σ' g (a x)) → (∀ g y, b (τ g y) = τ' g (b y)) →
      ∀ g z, TensorProduct.congr a b ((σ.tprod τ) g z) = (σ'.tprod τ') g (TensorProduct.congr a b z) := by
    intro X Y X' Y' _ _ _ _ _ _ _ _ σ τ σ' τ' a b ha hb g z
    suffices H : (TensorProduct.congr a b).toLinearMap ∘ₗ (σ.tprod τ) g =
        (σ'.tprod τ') g ∘ₗ (TensorProduct.congr a b).toLinearMap from LinearMap.congr_fun H z
    refine TensorProduct.ext' fun x y => ?_
    simp [Representation.tprod_apply, ha, hb]
  have hB₁ : (pB₁ ρ₂ ρ₃).map f₁.toLinearMap = pB₁ ρ₂' ρ₃' :=
    invariants_map_equiv _ _ f₁ (hf ρ₂ ρ₃ ρ₂' ρ₃' e₂ e₃ he₂ he₃)
  have hB₂ : (pB₂ ρ₁ ρ₃).map f₂.toLinearMap = pB₂ ρ₁' ρ₃' :=
    invariants_map_equiv _ _ f₂ (hf ρ₁ ρ₃ ρ₁' ρ₃' e₁ e₃ he₁ he₃)
  have hB₃ : (pB₃ ρ₁ ρ₂).map f₃.toLinearMap = pB₃ ρ₁' ρ₂' :=
    invariants_map_equiv _ _ f₃ (hf ρ₁ ρ₂ ρ₁' ρ₂' e₁ e₂ he₁ he₂)
  have hJ : (pairingSub ρ₁ ρ₂ ρ₃).map E.toLinearMap = pairingSub ρ₁' ρ₂' ρ₃' := by
    rw [pairingSub_eq_sup, pairingSub_eq_sup, Submodule.map_sup, Submodule.map_sup, ← hB₁, ← hB₂,
      ← hB₃]
    congr 1
    · rw [← LinearMap.range_comp]
      have : E.toLinearMap ∘ₗ LinearMap.lTensor V₁ (pB₁ ρ₂ ρ₃).subtype =
          LinearMap.lTensor V₁' ((pB₁ ρ₂ ρ₃).map f₁.toLinearMap).subtype ∘ₗ
            (TensorProduct.congr e₁ (f₁.submoduleMap (pB₁ ρ₂ ρ₃))).toLinearMap :=
        TensorProduct.ext' fun v b => by simp [E]
      rw [this, LinearEquiv.range_comp]
    congr 1
    · rw [← LinearMap.range_comp]
      have h1 : E.toLinearMap ∘ₗ kappa₂ = kappa₂ ∘ₗ (TensorProduct.congr f₂ e₂).toLinearMap :=
        TensorProduct.ext_threefold fun a b c => by simp [E, f₁, f₂, kappa₂]
      have h2 : (TensorProduct.congr f₂ e₂).toLinearMap ∘ₗ
            LinearMap.rTensor V₂ (pB₂ ρ₁ ρ₃).subtype =
          LinearMap.rTensor V₂' ((pB₂ ρ₁ ρ₃).map f₂.toLinearMap).subtype ∘ₗ
            (TensorProduct.congr (f₂.submoduleMap (pB₂ ρ₁ ρ₃)) e₂).toLinearMap :=
        TensorProduct.ext' fun b v => by simp
      rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, h2, ← LinearMap.comp_assoc,
        LinearEquiv.range_comp]
    · rw [← LinearMap.range_comp]
      have h1 : E.toLinearMap ∘ₗ kappa₃ = kappa₃ ∘ₗ (TensorProduct.congr f₃ e₃).toLinearMap :=
        TensorProduct.ext_threefold fun a b c => by simp [E, f₁, f₃, kappa₃]
      have h2 : (TensorProduct.congr f₃ e₃).toLinearMap ∘ₗ
            LinearMap.rTensor V₃ (pB₃ ρ₁ ρ₂).subtype =
          LinearMap.rTensor V₃' ((pB₃ ρ₁ ρ₂).map f₃.toLinearMap).subtype ∘ₗ
            (TensorProduct.congr (f₃.submoduleMap (pB₃ ρ₁ ρ₂)) e₃).toLinearMap :=
        TensorProduct.ext' fun b v => by simp
      rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, h2, ← LinearMap.comp_assoc,
        LinearEquiv.range_comp]
  have hmem : ∀ x, x ∈ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup ↔
      E x ∈ (pairingSub ρ₁' ρ₂' ρ₃').toAddSubgroup := by
    intro x
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup, ← hJ,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact ⟨h0QuotZero_of_equiv _ _ E hE (fun _ => by simp) hmem h.1,
    h1QuotZero_of_equiv _ _ E hE (fun _ => by simp) hmem h.2⟩

/-- Invariants do not change under pulling back along a surjective homomorphism. -/
theorem invariants_comp_surj {H W : Type} [Group H] [AddCommGroup W] [Module k W]
    (ρ : Representation k H W) (π : G →* H) (hπ : Function.Surjective π) :
    Representation.invariants (ρ.comp π) = ρ.invariants := by
  ext x
  simp only [Representation.mem_invariants]
  constructor
  · intro h g
    obtain ⟨g', rfl⟩ := hπ g
    exact h g'
  · intro h g
    exact h (π g)

/-- `J(T)` does not change under pulling back along a surjective homomorphism. -/
theorem pairingSub_comp_surj {H : Type} [Group H] (π : G →* H) (hπ : Function.Surjective π)
    (ρ₁ : Representation k H V₁) (ρ₂ : Representation k H V₂) (ρ₃ : Representation k H V₃) :
    pairingSub (ρ₁.comp π) (ρ₂.comp π) (ρ₃.comp π) = pairingSub ρ₁ ρ₂ ρ₃ := by
  have h1 : pB₁ (ρ₂.comp π) (ρ₃.comp π) = pB₁ ρ₂ ρ₃ := invariants_comp_surj (ρ₂.tprod ρ₃) π hπ
  have h2 : pB₂ (ρ₁.comp π) (ρ₃.comp π) = pB₂ ρ₁ ρ₃ := invariants_comp_surj (ρ₁.tprod ρ₃) π hπ
  have h3 : pB₃ (ρ₁.comp π) (ρ₂.comp π) = pB₃ ρ₁ ρ₂ := invariants_comp_surj (ρ₁.tprod ρ₂) π hπ
  simp only [pairingSub, pairingMap, LinearMap.range_coprod]
  rw [h1, h2, h3]

/-- **Inflation of the cubic quotient statement** from one factor of a product (`tensor:cubic-cohomology`, "apply these arguments to each recognized factor"): when the three positions belong to
the factor `H i`, the statement for `H i` gives the statement for `∏_j H j`. -/
theorem cubicVanish_comp_eval {ι : Type} [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)]
    (i : ι) (ρ₁ : Representation k (H i) V₁) (ρ₂ : Representation k (H i) V₂)
    (ρ₃ : Representation k (H i) V₃) (h : CubicVanish ρ₁ ρ₂ ρ₃) :
    CubicVanish (ρ₁.comp (Pi.evalMonoidHom H i)) (ρ₂.comp (Pi.evalMonoidHom H i))
      (ρ₃.comp (Pi.evalMonoidHom H i)) := by
  have hπ : Function.Surjective (Pi.evalMonoidHom H i) := fun a =>
    ⟨Pi.mulSingle i a, by simp⟩
  unfold CubicVanish
  rw [pairingSub_comp_surj _ hπ]
  exact ⟨h0QuotZero_comp_of_surj (cubeRep ρ₁ ρ₂ ρ₃) _ hπ h.1,
    h1QuotZero_comp_eval i (cubeRep ρ₁ ρ₂ ρ₃) _ h.1 h.2⟩

end CubicTools

/-- The basic module `V^{[r]}` or its dual (`s = (r, dual)`) of one derived classical group. -/
noncomputable abbrev oneRep {k : Type} [Field k] {n : ℕ} (p : ℕ) [Fact p.Prime] [CharP k p]
    (F : ClForm k n) (s : ℕ × Bool) : Representation k F.derived (Fin n → k) :=
  (matRep (twistDualHom p n s.1 s.2)).comp F.derived.subtype

/-- **The pairing maps are injective** for one derived classical group in characteristic 2 with
natural dimension at least 36 (`tensor:binary-cubic-invariants`, in the proof of
`tensor:binary-cubic-invariants`; this is `tensor:insertion-support` (i), `tensor:insertion-support`, in the
range of `tensor:binary-insertion-support`). Over a finite field the Witt index of a nondegenerate
alternating, Hermitian or (even-dimensional) quadratic form is at least `n/2 - 1`, so the Witt
hypothesis of `tensor:binary-insertion-support` holds automatically.

Proved (no cited axiom): the basic modules `V^{[r]}` and `V^{[r]*}` of a valid derived classical
group of dimension `≥ 10` are irreducible with scalar commutant
(`P6bPrCubB.clForm_twistDual_irr_cent`, from the root-element arguments of
`Deg2.R2bIndex` and `MatrixGroup.LCCent`), so each `B_i` is zero or spanned by one invariant
tensor, whose matrix is invertible (`P6bPrCubB.finrank_invariants_le_one`,
`P6bPrCubB.det_ne_zero_of_invariant`); then "put the free basis coordinate in one block and a
nonzero pairing coefficient in another. This isolates each pairing position" (`tensor:binary-cubic-invariants`): fixing the coordinate of one position leaves a sum of at most two rank-one
matrices equal to a multiple of an invertible one (`P6bPrCubB.pairingMap_injective_of_irred`). -/
theorem binary_pairingMap_injective {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hn : 36 ≤ n)
    (s₁ s₂ s₃ : ℕ × Bool) :
    Function.Injective (pairingMap (oneRep 2 F s₁) (oneRep 2 F s₂) (oneRep 2 F s₃)) := by
  have h₁ := P6bPrCubB.clForm_twistDual_irr_cent (p := 2) F hV (by omega) s₁.1 s₁.2
  have h₂ := P6bPrCubB.clForm_twistDual_irr_cent (p := 2) F hV (by omega) s₂.1 s₂.2
  exact P6bPrCubB.pairingMap_injective_of_irred (by omega)
    ((twistDualHom 2 n s₁.1 s₁.2).comp F.derived.subtype)
    ((twistDualHom 2 n s₂.1 s₂.2).comp F.derived.subtype)
    ((twistDualHom 2 n s₃.1 s₃.2).comp F.derived.subtype) h₁.1 h₁.2 h₂.1 h₂.2

/-- **`tensor:gl-cohomology`**, the cohomology assertions (ii) and (iii). Let `K`
have characteristic 2, `n ≥ 12`, and `SL_n(K) ≤ G ≤ GL(n, K)`. For tensor products of natural
modules, duals or Frobenius twists:

1. (ii) every tensor product of length three has zero `H^1`;
2. (iii) every natural factor (length one) has zero `H^1` and `H^2`.

The proof (`tensor:gl-cohomology`) works in the ordinary functor category with
[FFSS99, Thm 1.7, Cor 1.8] and compares with the finite groups by [FFSS99, Thm A.1] and
`family:determinant-transfer` ([PutmanTwisted, Thm 12.1]). Cited inputs: the axioms
`Cited.ffss99_gl_h1_cubic_char2`, `Cited.ffss99_gl_h1_short` and `Cited.ffss99_gl_h2_natural_char2`
(the case `G = GL(n, K)`) and `Cited.putman23_sl_stabilization_injective`. The invariant
assertion (i) is `tensor_gl_cohomology_invariants` and the determinant-character assertion is
`tensor_gl_cohomology_det`. For quotient modules the paper uses `family:quotient-cocycles`. -/
theorem tensor_gl_cohomology {n : ℕ} (hn : 12 ≤ n) (G : Subgroup (GL (Fin n) K))
    (hG : slG K n ≤ G) :
    (∀ c : Component, c.length = 3 →
      H1Zero ((glTensorRep (K := K) (F := K) 2 n [c]).comp G.subtype)) ∧
    ∀ c : Component, c.length = 1 →
      H1Zero ((glTensorRep (K := K) (F := K) 2 n [c]).comp G.subtype) ∧
        H2Zero ((glTensorRep (K := K) (F := K) 2 n [c]).comp G.subtype) := by
  -- `family:determinant-transfer` moves the vanishing from `GL(n, K)` to `G`
  have tr : ∀ (e i : ℕ) (c : Component), 1 ≤ e → 2 * i + 2 * e + 2 ≤ n → 1 ≤ c.length →
      c.length ≤ e →
      (∀ x : groupCohomology (Rep.of (glTensorRep (K := K) (F := K) 2 n [c])) i, x = 0) →
      ∀ x : groupCohomology (Rep.of ((glTensorRep (K := K) (F := K) 2 n [c]).comp G.subtype)) i,
        x = 0 := by
    intro e i c he hen hc1 hce h x
    have hT := ((family_determinant_transfer (K := K) (F := K) (p := 2) n e i he hen).1 [c]
      (List.cons_ne_nil _ _) (by simp [hc1, hce])).2 G hG
    have := hT.1
    set φ := (groupCohomology.resNatTrans K G.subtype i).app
      (Rep.of (glTensorRep (K := K) (F := K) 2 n [c]))
    have : x = φ.hom ((CategoryTheory.inv φ).hom x) := by
      rw [← ModuleCat.comp_apply, CategoryTheory.IsIso.inv_hom_id]; rfl
    rw [this, h ((CategoryTheory.inv φ).hom x), map_zero]
  refine ⟨fun c hc => ?_, fun c hc => ⟨?_, ?_⟩⟩
  · rw [h1Zero_iff_groupCohomology]
    exact tr 3 1 c (by norm_num) (by omega) (by omega) (by omega)
      ((h1Zero_iff_groupCohomology _).1 (Cited.ffss99_gl_h1_cubic_char2 n (by omega) c hc))
  · rw [h1Zero_iff_groupCohomology]
    exact tr 1 1 c le_rfl (by omega) (by omega) (by omega)
      ((h1Zero_iff_groupCohomology _).1
        ((Cited.ffss99_gl_h1_short (K := K) (p := 2) n (by omega)).1 c (by omega) (by omega)))
  · rw [h2Zero_iff_groupCohomology]
    exact tr 1 2 c le_rfl (by omega) (by omega) (by omega)
      ((h2Zero_iff_groupCohomology _).1 (Cited.ffss99_gl_h2_natural_char2 n (by omega) c hc))

/-- **`tensor:gl-cohomology`**, assertion (i). Let `K` have characteristic 2,
`n ≥ 12`, and `SL_n(K) ≤ G ≤ GL(n, K)`. Every tensor product of natural modules, duals or
Frobenius twists of odd length at most five has no nonzero `G`-invariants.

Following `tensor:gl-cohomology`, moving the dual positions across Hom
(`glTensor_H0Zero_of_hom_zero`) leaves `G`-maps between covariant tensor products of
unequal lengths (the total length is odd), which vanish by `family:finite-tensor-maps`
(`tensor_hom_zero_of_ne`, proved) already for `SL_n(K)` once `n ≥ r + 2`, `r` the total length. -/
theorem tensor_gl_cohomology_invariants {n : ℕ} (hn : 12 ≤ n) (G : Subgroup (GL (Fin n) K))
    (hG : slG K n ≤ G) :
    ∀ c : Component, Odd c.length → c.length ≤ 5 →
      H0Zero ((glTensorRep (K := K) (F := K) 2 n [c]).comp G.subtype) := by
  intro c hodd hlen
  have hsum : (c.filter (·.dual)).length + (c.filter (fun x => !x.dual)).length = c.length :=
    (List.length_eq_length_filter_add (fun x : Factor => x.dual)).symm
  refine glTensor_H0Zero_of_hom_zero G c fun φ hφ => tensor_hom_zero_of_ne ?_ (by omega) _ _ G hG
    φ hφ
  intro heq
  rw [heq] at hsum
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **`tensor:gl-cohomology`**, the determinant-character assertion. Let `K` have
characteristic 2 and `n ≥ 12`. For `G = GL(n, K)` and a nontrivial character `θ` of `K^×`,
`θ ∘ det` times a tensor product of length `r` has zero `H^0` if `n > r` and zero `H^1` if
`n > r + 2`.

The proof (`tensor:gl-cohomology`) is a weight argument for the odd-order diagonal torus, carried
out in `P6bPrCubB.det_twist_h0_h1`: normalize a cocycle on the torus (of odd order `(q - 1)^n`);
a coordinate of the tensor product is moved only by the torus coordinates in its support (at most
`r` indices), so a torus element `diag(1, …, s, …, 1)` at an index outside the support and outside
the two root indices of a transvection commutes with the transvection and multiplies the coordinate
by `θ(s)`; hence the normalized cocycle vanishes on diagonal matrices and transvections, which
generate `GL(n, K)`. The bound `n ≥ 12` is not needed. -/
theorem tensor_gl_cohomology_det {n : ℕ} (_hn : 12 ≤ n) :
    ∀ (θ : Kˣ →* Kˣ), θ ≠ 1 → ∀ c : Component,
      let ρθ : Representation K (GL (Fin n) K) _ :=
        { toFun := fun g => ((θ (Matrix.GeneralLinearGroup.det g) : Kˣ) : K) •
            glTensorRep (K := K) (F := K) 2 n [c] g
          map_one' := by simp
          map_mul' := fun g h => by
            simp only [map_mul, Units.val_mul]
            rw [smul_mul_smul_comm] }
      (c.length < n → H0Zero ρθ) ∧ (c.length + 2 < n → H1Zero ρθ) := by
  intro θ hθ c ρθ
  exact P6bPrCubB.det_twist_h0_h1 θ hθ c ρθ fun _ _ => rfl

/-- **`tensor:binary-cubic-invariants` for one factor**: the product with a single derived
classical group `F.derived` in the range of `tensor:binary-insertion-support`, pulled back along
the evaluation. -/
theorem binary_cubic_invariants_one {N : ℕ} (F : ClForm K N) (hV : F.Valid) (hN : 36 ≤ N)
    (hW : F.WittGE 12) (hT : Even N ∨ ¬F.IsOrthogonal) (s₁ s₂ s₃ : ℕ × Bool) :
    (cubeRep (oneRep 2 F s₁) (oneRep 2 F s₂) (oneRep 2 F s₃)).invariants = ⊥ := by
  have h := (tensor_binary_cubic_invariants (t := 1) (ns := fun _ => N) (Fm := fun _ => F)
    (fun _ => ⟨hV, hN, hW⟩) (fun _ => hT)).1 (0, s₁.1, s₁.2) (0, s₂.1, s₂.2) (0, s₃.1, s₃.2)
  have hπ : Function.Surjective (Pi.evalMonoidHom (fun _ : Fin 1 => F.derived) 0) :=
    fun a => ⟨fun _ => a, rfl⟩
  rw [← invariants_comp_surj _ _ hπ]
  exact h

omit [Fintype K] [CharP K 2] in
/-- A nondegenerate alternating form on `K^N` has Witt index `N/2`: the span of `w ≤ N/2` vectors
`e_i` of a hyperbolic basis is totally isotropic. -/
theorem symplectic_wittGE {N : ℕ} (J : Matrix (Fin N) (Fin N) K)
    (hJ : (ClForm.symplectic J).Valid) {w : ℕ} (hw : 2 * w ≤ N) :
    (ClForm.symplectic J).WittGE w := by
  obtain ⟨m, bs, hmN, hgram⟩ := exists_hyp_basis J hJ.1 hJ.2.1 hJ.2.2
  have hwm : w ≤ m := by omega
  let v : Fin w → (Fin N → K) := fun i => bs (Fin.castLE hwm i, false)
  have hv : LinearIndependent K v := bs.linearIndependent.comp _ fun i j h => by
    simpa [Fin.castLE_inj] using congrArg Prod.fst h
  refine ⟨Submodule.span K (Set.range v), by rw [finrank_span_eq_card hv, Fintype.card_fin], ?_⟩
  have hgen : ∀ i j, v i ⬝ᵥ J *ᵥ v j = 0 := fun i j => by simp [v, hgram, hypGram]
  let B : (Fin N → K) →ₗ[K] (Fin N → K) →ₗ[K] K := Matrix.toLinearMap₂' K J
  have hB : ∀ x y, B x y = x ⬝ᵥ J *ᵥ y := fun x y => Matrix.toLinearMap₂'_apply' _ _ _
  intro u hu u' hu'
  rw [← hB]
  have h1 : ∀ i, Submodule.span K (Set.range v) ≤ LinearMap.ker (B (v i)) := fun i => by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp [hB, hgen]
  have h2 : Submodule.span K (Set.range v) ≤ LinearMap.ker (B.flip u') := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using h1 i hu'
  simpa using h2 hu

/-- **Step of `tensor:sp-cubic-cohomology`: no invariant cubic tensors** (`tensor:sp-cubic-cohomology`):
`T^G = 0` for `G = Sp_{2m}(K)`, `m ≥ 18`. This is `tensor:binary-cubic-invariants` for the product with the single symplectic factor `Sp_{2m}(K)` (natural dimension
`2m ≥ 36`, Witt index `m ≥ 12` by `symplectic_wittGE`), through
`binary_cubic_invariants_one`. -/
theorem sp_cubic_invariants {m : ℕ} (hm : 18 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) (a b c : ℕ) :
    (cubeRep (Cited.spTwistRep J a) (Cited.spTwistRep J b) (Cited.spTwistRep J c)).invariants
      = ⊥ :=
  binary_cubic_invariants_one (ClForm.symplectic J) hJ (by omega)
    (symplectic_wittGE J hJ (by omega)) (Or.inr (by simp [ClForm.IsOrthogonal])) (a, false)
    (b, false) (c, false)

/-- **Step of `tensor:sp-cubic-cohomology`: injectivity in degrees one and two** (`tensor:sp-cubic-cohomology`). Write `V = W ⊥ U` with `U = ⟨u, u'⟩` a hyperbolic plane and restrict to
`Sp(W)`, the pointwise stabilizer of `U`. For each eligible position `i`, the `Sp(W)`-equivariant
map `D_i : T → W^{[a_i]}` (project position `i` to `W`, the other two positions to `U`, and apply a
functional taking the invariant tensor of `U` to one) satisfies `D_i κ_j = δ_{ij} pr_W`. So the
composite `H^d(G, J(T)) → H^d(G, T) → ⊕_i H^d(Sp(W), W^{[a_i]})` is diagonal with the
restriction/projection stabilization maps `H^d(G, V^{[a_i]}) → H^d(Sp(W), V^{[a_i]}/U^{[a_i]})`,
which are bijective by `hstab` (the conclusion of [DV10, Cor 3.32–3.33],
`Cited.djamentVespa10_sp_stabilization`). Hence `H^d(G, J(T)) → H^d(G, T)` is injective,
`d = 1, 2`.

Proved from `hstab` (no cited axiom), in `P6bPrCubB.sp_coh_injective_aux`: each `B_i` lies in the
line of one invariant `η_i`, and `J(T)` is the image of the injective map
`⊕_{η_i ≠ 0} V^{[a_i]} → T` (`P6bPrCubB.sp_setup`, `P6bPrCubB.pairingSub_eq_range`,
`P6bPrCubB.fsum_insF_injective`). `D_i` projects the other two positions with functionals
`λ_p, λ_q` vanishing on `W` (`P6bPrCubB.lam`), normalized by `(λ_p ⊗ λ_q)(η_i) = 1`
(`P6bPrCubB.exists_norm_pair`); `D_i κ_j` takes values in `U^{[a_i]}` for `j ≠ i` because the
coordinates of invariant tensors along such functionals are `Sp(W)`-fixed, and the `Sp(W)`-fixed
vectors of `V^{[r]}` lie in `U^{[r]}` (`P6bPrCubB.twFixed_mem`, symplectic transvections). The
cochain calculation is `P6bPrCubB.glue_h1MapInj` and `P6bPrCubB.glue_h2MapInj`. -/
theorem sp_pairing_coh_injective {m : ℕ} (hm : 18 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) (a b c : ℕ)
    (hstab : ∀ u u' : Fin (2 * m) → K, u ⬝ᵥ J *ᵥ u' = 1 → ∀ r i : ℕ, (i = 1 ∨ i = 2) →
      Function.Bijective (groupCohomology.map (A := Rep.of (Cited.spTwistRep J r))
        (B := Rep.of (Cited.spQuotRep J r u u')) (Cited.spPairStab J u u').subtype
        (Rep.ofHom (Cited.spQuotProj J r u u')) i).hom) :
    H1MapInj (cubeRep (Cited.spTwistRep J a) (Cited.spTwistRep J b) (Cited.spTwistRep J c))
        (pairingSub (Cited.spTwistRep J a) (Cited.spTwistRep J b)
          (Cited.spTwistRep J c)).toAddSubgroup ⊤ ∧
      H2MapInj (cubeRep (Cited.spTwistRep J a) (Cited.spTwistRep J b) (Cited.spTwistRep J c))
        (pairingSub (Cited.spTwistRep J a) (Cited.spTwistRep J b)
          (Cited.spTwistRep J c)).toAddSubgroup ⊤ :=
  P6bPrCubB.sp_coh_injective_aux J hJ (by omega) a b c hstab

open _root_.Classical in
/-- **Step of `tensor:sp-cubic-cohomology`: surjectivity in degree one** (`tensor:sp-cubic-cohomology`). The pairing maps embed `⊕_{eligible i} V^{[a_i]}` as `J(T)`
(`binary_pairingMap_injective`; position `i` is eligible when the other two twists agree on `K`,
and then `B_i` is spanned by the twisted symplectic form), so `dim H^1(G, J(T))` is the sum
`hdim` gives for `dim H^1(G, T)` (by [DV10, Cor 3.33] and the functor computation). An injective
linear map between finite-dimensional spaces of equal dimension is onto.

*Superseded since wave 23*: no longer used on the headline path. `tensor_sp_cubic_cohomology` uses
`W23DV.sp_pairing_h1_surj_le`, the same statement with `hdim` weakened to `≤` (all its proof
needs).

Proved from `hinj` and `hdim` (no cited axiom), in `P6bPrCubB.sp_h1_surj_aux`: when two twists
agree on `K`, the twisted form gives a nonzero invariant (`P6bPrCubB.sp_inv_exists`), so every
position counted in `hdim` is eligible; the cocycles of `⊕_{eligible i} V^{[a_i]}` map to
`H^1(G, T)` with kernel inside the coboundaries (by `hinj` and the injectivity of the pairing
maps), so by rank–nullity the image has dimension at least `dim H^1(G, T)`
(`P6bPrCubB.glue_h1MapSurj`). -/
theorem sp_pairing_h1_surj {m : ℕ} (hm : 18 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) (a b c : ℕ)
    (hinj : H1MapInj (cubeRep (Cited.spTwistRep J a) (Cited.spTwistRep J b) (Cited.spTwistRep J c))
      (pairingSub (Cited.spTwistRep J a) (Cited.spTwistRep J b)
        (Cited.spTwistRep J c)).toAddSubgroup ⊤)
    (hdim : Module.finrank K (groupCohomology (Rep.of
        ((Cited.spTwistRep J a).tprod ((Cited.spTwistRep J b).tprod (Cited.spTwistRep J c)))) 1) =
      (if ∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (Cited.spTwistRep J a)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (Cited.spTwistRep J b)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b then
        Module.finrank K (groupCohomology (Rep.of (Cited.spTwistRep J c)) 1) else 0)) :
    H1MapSurj (cubeRep (Cited.spTwistRep J a) (Cited.spTwistRep J b) (Cited.spTwistRep J c))
      (pairingSub (Cited.spTwistRep J a) (Cited.spTwistRep J b)
        (Cited.spTwistRep J c)).toAddSubgroup ⊤ :=
  P6bPrCubB.sp_h1_surj_aux J hJ (by omega) a b c hinj hdim

/-- **`tensor:sp-cubic-cohomology`**. Let `K` have characteristic 2,
`V = K^{2m}`, `m ≥ 18`, `G = Sp_{2m}(K)`, and `T = T₁ ⊗ T₂ ⊗ T₃` a tensor product of three
field-twisted natural modules. Then `(T/J(T))^G = 0` and `H^1(G, T/J(T)) = 0`.

The proof (`tensor:sp-cubic-cohomology`) uses [DjamentVespa2010, Cors 3.32–3.33], through the axioms
`Cited.djamentVespa10_sp_h1_ext` (Cor 3.33; with the functor computation of `tensor:sp-cubic-cohomology`, proved as `W23DV.tensor_sp_functor_le`, it gives the dimension count
`W23DV.sp_cubic_h1_finrank_le`) and `Cited.djamentVespa10_sp_stabilization`. -/
theorem tensor_sp_cubic_cohomology {m : ℕ} (hm : 18 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) (a b c : ℕ) :
    let ρ := fun r => (matRep (twistHom 2 (2 * m) r)).comp (spG J).subtype
    H0QuotZero (cubeRep (ρ a) (ρ b) (ρ c)) ⊤ (pairingSub (ρ a) (ρ b) (ρ c)).toAddSubgroup ∧
      H1QuotZero (cubeRep (ρ a) (ρ b) (ρ c)) ⊤ (pairingSub (ρ a) (ρ b) (ρ c)).toAddSubgroup := by
  intro ρ
  have hinj := sp_pairing_coh_injective hm J hJ a b c
    fun u u' h r i hi => Cited.djamentVespa10_sp_stabilization hm J hJ u u' h r i hi
  have hsurj := W23DV.sp_pairing_h1_surj_le hm J hJ a b c hinj.1
  refine ⟨?_, (family_quotient_cocycles _ _ ⊤ le_top).2.2 hinj.2 hsurj⟩
  intro x _ hx
  obtain ⟨x', -, hxx', hfix⟩ :=
    (family_quotient_cocycles _ _ ⊤ le_top).1 hinj.1 x (AddSubgroup.mem_top _) hx
  have hx' : x' ∈ (cubeRep (ρ a) (ρ b) (ρ c)).invariants := hfix
  rw [sp_cubic_invariants hm J hJ a b c, Submodule.mem_bot] at hx'
  rwa [hx', sub_zero] at hxx'

/-- **Step of `tensor:su-cubic-cohomology`: natural coefficients** (`tensor:su-cubic-cohomology`):
`H^1(SU_n(2^f), V^{[a]}) = 0` for the natural module, its dual and their twists, `n ≥ 36`.

Proved (`W4PrB.su_vec_h1`, no cited axiom). Deviation (equivalent): instead of "the same argument
on natural coefficients" (the parabolic calculation, `tensor:su-cubic-cohomology`), the paper's own
method for the square modules (`family:binary-acyclic`) applies: a norm-one scalar `c ≠ 1` is
central in `U(σ, H)` and acts on `V^{[a]}` and `V^{[a]*}` by `c^{±2^a} ≠ 1`, so
`H^1(U(σ, H), V^{[a]}) = 0` (`W4PrB.u_vec_h1`); in an orthonormal basis (`unitary_frame`) the
torus weights of these modules are supported on one coordinate (`W4PrB.vec_weights`), so
`family:unitary-h1-transfer` (`P6bC2BA.h1Zero_su_of_u`) gives the vanishing for
`SU(σ, H)`. The hypotheses on `f` are not needed. -/
theorem su_natural_h1 {f n : ℕ} (_hf : 1 ≤ f) (_hK : Fintype.card K = 2 ^ (2 * f))
    (hn : 36 ≤ n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (s : ℕ × Bool) : H1Zero (oneRep 2 (ClForm.unitary σ H) s) :=
  W4PrB.su_vec_h1 σ H hV (by omega) s.1 s.2

/-- **The Witt index of a finite Hermitian space** (`family:classical-groups-over-finite-fields`, `tensor:su-cubic-cohomology`): a nondegenerate
Hermitian form on `K^n` over a finite field, for a nontrivial involution `σ`, has a totally
isotropic subspace of every dimension `w ≤ n/2`.

Proved (no cited axiom): the norm `K → K^σ` is onto for finite fields, so every two-dimensional
subspace contains an isotropic vector, and a maximal totally isotropic subspace `W` has
`n < 2 dim W + 2` (`P6bPrCubB.unitary_ts_large`); take a subspace of `W` of dimension `w`. -/
theorem unitary_wittGE {k : Type} [Field k] [Fintype k] {n : ℕ} (σ : k ≃+* k)
    (H : Matrix (Fin n) (Fin n) k) (hV : (ClForm.unitary σ H).Valid) {w : ℕ} (hw : 2 * w ≤ n) :
    (ClForm.unitary σ H).WittGE w := by
  obtain ⟨W, hW, hWa⟩ := P6bPrCubB.unitary_ts_large σ H hV
  obtain ⟨U, hle, hU⟩ := exists_le_finrank_eq W (w := w) (by omega)
  exact ⟨U, hU, fun u hu v hv => hW u (hle hu) v (hle hv)⟩

/-- **Step of `tensor:su-cubic-cohomology`: no invariant cubic tensors** (`tensor:su-cubic-cohomology`):
`T^G = 0` for `G = SU_n(2^f)`, `n ≥ 36`. This is `tensor:binary-cubic-invariants`
for the product with the single unitary factor, through `binary_cubic_invariants_one`; its
Witt-index hypothesis is `unitary_wittGE`. -/
theorem su_cubic_invariants {f n : ℕ} (_hf : 1 ≤ f) (_hK : Fintype.card K = 2 ^ (2 * f))
    (hn : 36 ≤ n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (sl : Fin 3 → ℕ × Bool) :
    (cubeRep (oneRep 2 (ClForm.unitary σ H) (sl 0)) (oneRep 2 (ClForm.unitary σ H) (sl 1))
      (oneRep 2 (ClForm.unitary σ H) (sl 2))).invariants = ⊥ :=
  binary_cubic_invariants_one (ClForm.unitary σ H) hV hn (unitary_wittGE σ H hV (by omega))
    (Or.inr (by simp [ClForm.IsOrthogonal])) (sl 0) (sl 1) (sl 2)

/-- **Step of `tensor:su-cubic-cohomology`: the parabolic in odd dimension, trivial central
character** (`tensor:su-cubic-cohomology`). Let `n = 2m + 1` and let `P` be the stabilizer in
`G = SU(σ, H)` of a maximal totally isotropic subspace `W` (`W5CubH1.suStab`). In the case of
`su_cubic_h1_quot` in which every norm-one scalar `c` (`c σ(c) = 1`) acts trivially on `T`, i.e.
`c^{±2^{r₁} ± 2^{r₂} ± 2^{r₃}} = 1` (sign `-` for a dual factor), `H^1(P, T/J(T)) = 0`.

Proved (`W6CubH1.su_odd_core`, through the abstract core `W6CubH1.odd_core`), following the paper:
in coordinates `V = A ⊕ K t ⊕ A^{σ,*}` adapted to `W` (`W6CubH1.exists_odd_coords`) the stabilizer
is conjugate to `diag(g, χ(g), g^{-†}) · u(X, Z)`, `χ = det^{2^f - 1}`, `Z + Z^† = X X^†`
(`tensor:su-cubic-cohomology`), and each factor splits into `A^{[r]}`, `K_{χ^{2^r}}`, `(A^{[r+f]})^*`
(`tensor:su-cubic-cohomology`):

* Levi step (`tensor:su-cubic-cohomology`): `tensor:gl-cohomology` (ii), (iii), its determinant-character
  assertion and `family:quotient-cocycles` give `H^1(L, T/J(T)) = 0`. `H^2(L, J(T)) = 0` for the
  one-dimensional characters (`tensor:su-cubic-cohomology`) comes from the proof of `tensor:gl-cohomology`
  (`tensor:gl-cohomology`: restriction to `SL(m, K)`, of odd index, and `family:trivial-h2`), not
  from its statement (`W6CubH1.chr_h2`).
* Center step (`tensor:su-cubic-cohomology`): with weights `2, 1, 0` on `A, K t, A^{σ,*}`, `c(C)` is
  killed weight by weight.
* Quotient step (`tensor:su-cubic-cohomology`): on `U/C ≅ A ⊗ K_{χ⁻¹}` the only possible first weight is
  `γ₁ X ⊗ t ⊗ t + γ₂ t ⊗ X ⊗ t + γ₃ t ⊗ t ⊗ X` in weight four, the commutation identity in weight
  five forces `γ₁ = γ₂ = γ₃`, and the coboundary of `γ t ⊗ t ⊗ t` (Levi-fixed by the character
  condition) removes it. -/
theorem su_cubic_h1_stab_trivChar_odd {f n : ℕ} (hf : 1 ≤ f) (hK : Fintype.card K = 2 ^ (2 * f))
    (hn : 36 ≤ n) (hodd : Odd n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (sl : Fin 3 → ℕ × Bool)
    (hμ : ∀ c : K, c * σ c = 1 →
      (if (sl 0).2 then (c ^ 2 ^ (sl 0).1)⁻¹ else c ^ 2 ^ (sl 0).1) *
        (if (sl 1).2 then (c ^ 2 ^ (sl 1).1)⁻¹ else c ^ 2 ^ (sl 1).1) *
        (if (sl 2).2 then (c ^ 2 ^ (sl 2).1)⁻¹ else c ^ 2 ^ (sl 2).1) = 1)
    (W : Submodule K (Fin n → K)) (hW : W5CubH1.IsMaxTotIso σ H W) :
    H1QuotZero ((cubeRep (oneRep 2 (ClForm.unitary σ H) (sl 0))
        (oneRep 2 (ClForm.unitary σ H) (sl 1)) (oneRep 2 (ClForm.unitary σ H) (sl 2))).comp
          (W5CubH1.suStab σ H W).subtype) ⊤
      (pairingSub (oneRep 2 (ClForm.unitary σ H) (sl 0)) (oneRep 2 (ClForm.unitary σ H) (sl 1))
        (oneRep 2 (ClForm.unitary σ H) (sl 2))).toAddSubgroup := by
  obtain ⟨m, hm⟩ := hodd
  exact W6CubH1.su_odd_core hf hK σ H hV hm (by omega)
    ⟨fun c hc hc5 => tensor_gl_cohomology_invariants (by omega) ⊤ le_top c hc hc5,
      fun c hc => (tensor_gl_cohomology (by omega) ⊤ le_top).1 c hc,
      fun c hc => ((tensor_gl_cohomology (by omega) ⊤ le_top).2 c hc).2⟩ sl hμ W hW
    (binary_pairingMap_injective (ClForm.unitary σ H) hV hn (sl 0) (sl 1) (sl 2))

/-- **Step of `tensor:su-cubic-cohomology`: the first cohomology of `T/J(T)` on the parabolic,
trivial central character** (`tensor:su-cubic-cohomology`). Let `P` be the stabilizer in `G = SU(σ, H)` of
a maximal totally isotropic subspace `W` (`W5CubH1.suStab`). In the case of `su_cubic_h1_quot`
in which every norm-one scalar `c` (`c σ(c) = 1`) acts trivially on `T`, i.e.
`c^{±2^{r₁} ± 2^{r₂} ± 2^{r₃}} = 1` (sign `-` for a dual factor), `H^1(P, T/J(T)) = 0`.

The odd dimension is `su_cubic_h1_stab_trivChar_odd` (proved, `tensor:su-cubic-cohomology`). The even
dimension is proved (`W6CubH1.su_even_core`, `tensor:su-cubic-cohomology`; the central-character
hypothesis is not needed there), as in the paper: in hyperbolic coordinates adapted to `W`
(`W6CubH1.exists_hyp_coords`; `dim W = n/2` by `W6CubH1.finrank_maxTotIso`) the stabilizer is
conjugate to the Siegel parabolic `levU(L') uU(Herm)` with `L' = {g : det g ∈ F_{2^f}}`
(`P6bC2BA.parU_decomp`), the radical is parametrized by `X ↦ u(X + X^†)`, and each factor splits
into the blocks `A^{[r]}` (weight one) and `A^{[r+f]*}` (weight zero). The Levi cohomology vanishes
by `tensor:gl-cohomology` (ii), (iii) and `family:quotient-cocycles`, `J(T)` is homogeneous, and a
first nonzero weight of the radical cocycle is an additive Levi map from the parameters to
`T/J(T)`, whose `2^a`-semilinear components lift to `T` (`Ext^1_{L'}(A^{[a]} ⊗ A^{[a+f]}, J(T)) = 0`
by cubic `H^1`) and vanish there (odd-length-five invariants), all through the common core
`W6CubH1.block_core`. Deviation (equivalent): the vanishing of the additive maps holds on all of
`T/J(T)` at once rather than on each `T_d/J_d`. -/
theorem su_cubic_h1_stab_trivChar {f n : ℕ} (hf : 1 ≤ f) (hK : Fintype.card K = 2 ^ (2 * f))
    (hn : 36 ≤ n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (sl : Fin 3 → ℕ × Bool)
    (hμ : ∀ c : K, c * σ c = 1 →
      (if (sl 0).2 then (c ^ 2 ^ (sl 0).1)⁻¹ else c ^ 2 ^ (sl 0).1) *
        (if (sl 1).2 then (c ^ 2 ^ (sl 1).1)⁻¹ else c ^ 2 ^ (sl 1).1) *
        (if (sl 2).2 then (c ^ 2 ^ (sl 2).1)⁻¹ else c ^ 2 ^ (sl 2).1) = 1)
    (W : Submodule K (Fin n → K)) (hW : W5CubH1.IsMaxTotIso σ H W) :
    H1QuotZero ((cubeRep (oneRep 2 (ClForm.unitary σ H) (sl 0))
        (oneRep 2 (ClForm.unitary σ H) (sl 1)) (oneRep 2 (ClForm.unitary σ H) (sl 2))).comp
          (W5CubH1.suStab σ H W).subtype) ⊤
      (pairingSub (oneRep 2 (ClForm.unitary σ H) (sl 0)) (oneRep 2 (ClForm.unitary σ H) (sl 1))
        (oneRep 2 (ClForm.unitary σ H) (sl 2))).toAddSubgroup := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · exact W6CubH1.su_even_core hf hK σ H hV hm (by omega)
      (fun L0 hL0 => ⟨fun c hc hc5 => tensor_gl_cohomology_invariants (by omega) L0 hL0 c hc hc5,
        fun c hc => (tensor_gl_cohomology (by omega) L0 hL0).1 c hc,
        fun c hc => ((tensor_gl_cohomology (by omega) L0 hL0).2 c hc).2⟩) sl W hW
      (binary_pairingMap_injective (ClForm.unitary σ H) hV hn (sl 0) (sl 1) (sl 2))
  · exact su_cubic_h1_stab_trivChar_odd hf hK hn hodd σ H hV sl hμ W hW

/-- **Step of `tensor:su-cubic-cohomology`: the first cohomology of `T/J(T)`, trivial central
character** (`tensor:su-cubic-cohomology`). The case of `su_cubic_h1_quot` in which every norm-one
scalar `c` (`c σ(c) = 1`) acts trivially on `T`, i.e. `c^{±2^{r₁} ± 2^{r₂} ± 2^{r₃}} = 1` (sign
`-` for a dual factor); the other cases are proved (`W4PrB.su_cubic_h1_quot_of_scalar`).

Reduced to the radical calculation on the parabolic, `su_cubic_h1_stab_trivChar`: the stabilizer
`P` of a maximal totally isotropic subspace `W` has odd index (`W5CubH1.suStab_index_odd`), so
restriction to `P` is injective on `H^1(-, T/J(T))` (`group:restriction-average`,
`W5CubH1.h1QuotZero_of_subgroup_index`), as at `tensor:su-cubic-cohomology`. Deviation
(equivalent): the paper proves the odd index by Witt's extension theorem [Taylor92, Thm 7.4] and
the number of maximal isotropic subspaces; here the center `R` of the unipotent radical of `P` is
a `2`-group whose only fixed point on `G/P` is `P` (a coset fixed by the unitary transvections
`x ↦ x + h(a, x) a`, `a ∈ W`, belongs to a totally isotropic subspace equal to `W`), so no
citation is needed. -/
theorem su_cubic_h1_quot_trivChar {f n : ℕ} (hf : 1 ≤ f) (hK : Fintype.card K = 2 ^ (2 * f))
    (hn : 36 ≤ n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (sl : Fin 3 → ℕ × Bool)
    (hμ : ∀ c : K, c * σ c = 1 →
      (if (sl 0).2 then (c ^ 2 ^ (sl 0).1)⁻¹ else c ^ 2 ^ (sl 0).1) *
        (if (sl 1).2 then (c ^ 2 ^ (sl 1).1)⁻¹ else c ^ 2 ^ (sl 1).1) *
        (if (sl 2).2 then (c ^ 2 ^ (sl 2).1)⁻¹ else c ^ 2 ^ (sl 2).1) = 1) :
    H1QuotZero (cubeRep (oneRep 2 (ClForm.unitary σ H) (sl 0))
        (oneRep 2 (ClForm.unitary σ H) (sl 1)) (oneRep 2 (ClForm.unitary σ H) (sl 2))) ⊤
      (pairingSub (oneRep 2 (ClForm.unitary σ H) (sl 0)) (oneRep 2 (ClForm.unitary σ H) (sl 1))
        (oneRep 2 (ClForm.unitary σ H) (sl 2))).toAddSubgroup := by
  obtain ⟨W, hW⟩ := W5CubH1.exists_maxTotIso σ H
  exact W5CubH1.h1QuotZero_of_subgroup_index _ _
    (fun g x hx => pairingSub_invariant _ _ _ g hx) (W5CubH1.suStab σ H W)
    (W5CubH1.suStab_index_ne_zero hV.2.1 hV.2.2.1 hW)
    (su_cubic_h1_stab_trivChar hf hK hn σ H hV sl hμ W hW)

/-- **Step of `tensor:su-cubic-cohomology`: the first cohomology of `T/J(T)`** (`tensor:su-cubic-cohomology`): `H^1(SU_n(2^f), T/J(T)) = 0`.

Reduced to `su_cubic_h1_quot_trivChar`. Deviation (equivalent, for the cases it covers): when
some norm-one scalar `c` acts on `T` by `μ(c) ≠ 1`, the paper's method for the square modules
(`family:binary-acyclic`) applies instead of the parabolic calculation
(`W4PrB.su_cubic_h1_quot_of_scalar`, no cited axiom): `J(T)` is stable under `U(σ, H)`, central
scalars give `H^1(U(σ, H), T/J(T)) = 0`, and `family:unitary-h1-transfer` passes
this to `SU(σ, H)`, since the torus weights of `T/J(T)` in an orthonormal basis are supported on
at most three coordinates and `n > 6`. The remaining case (trivial central character) is the
paper's parabolic argument, `su_cubic_h1_quot_trivChar`. -/
theorem su_cubic_h1_quot {f n : ℕ} (hf : 1 ≤ f) (hK : Fintype.card K = 2 ^ (2 * f))
    (hn : 36 ≤ n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (sl : Fin 3 → ℕ × Bool) :
    H1QuotZero (cubeRep (oneRep 2 (ClForm.unitary σ H) (sl 0))
        (oneRep 2 (ClForm.unitary σ H) (sl 1)) (oneRep 2 (ClForm.unitary σ H) (sl 2))) ⊤
      (pairingSub (oneRep 2 (ClForm.unitary σ H) (sl 0)) (oneRep 2 (ClForm.unitary σ H) (sl 1))
        (oneRep 2 (ClForm.unitary σ H) (sl 2))).toAddSubgroup := by
  by_cases h : ∃ c : K, c * σ c = 1 ∧ W4PrB.scal (sl 0).1 (sl 0).2 c *
      W4PrB.scal (sl 1).1 (sl 1).2 c * W4PrB.scal (sl 2).1 (sl 2).2 c ≠ 1
  · obtain ⟨c, hc, hμ⟩ := h
    exact W4PrB.su_cubic_h1_quot_of_scalar σ H hV (by omega) sl c hc hμ
  · push Not at h
    exact su_cubic_h1_quot_trivChar hf hK hn σ H hV sl h

/-- **`tensor:su-cubic-cohomology`**. Let `K = F_{2^{2f}}`, `V = K^n`, `n ≥ 36`,
`G = SU_n(2^f)` (a nondegenerate Hermitian form for the involution of `K/F_{2^f}`), and `T` a
tensor product of three natural modules, duals or twists. Then `(T/J(T))^G = 0` and
`H^1(G, T/J(T)) = 0`. -/
theorem tensor_su_cubic_cohomology {f n : ℕ} (hf : 1 ≤ f) (hK : Fintype.card K = 2 ^ (2 * f))
    (hn : 36 ≤ n) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (sl : Fin 3 → ℕ × Bool) :
    let ρ := fun i => (matRep (twistDualHom 2 n (sl i).1 (sl i).2)).comp (suG σ H).subtype
    H0QuotZero (cubeRep (ρ 0) (ρ 1) (ρ 2)) ⊤ (pairingSub (ρ 0) (ρ 1) (ρ 2)).toAddSubgroup ∧
      H1QuotZero (cubeRep (ρ 0) (ρ 1) (ρ 2)) ⊤ (pairingSub (ρ 0) (ρ 1) (ρ 2)).toAddSubgroup := by
  intro ρ
  have hinj := binary_pairingMap_injective (ClForm.unitary σ H) hV hn (sl 0) (sl 1) (sl 2)
  have hn1 : ∀ i, H1Zero (ρ i) := fun i => su_natural_h1 hf hK hn σ H hV (sl i)
  exact ⟨cubic_h0_of_pairing_h1 _ _ _ (su_cubic_invariants hf hK hn σ H hV sl)
      ((pairingSub_cohomology_of_injective _ _ _ hinj).1 ⟨hn1 0, hn1 1, hn1 2⟩),
    su_cubic_h1_quot hf hK hn σ H hV sl⟩

/-- **Step of `tensor:omega-cubic-cohomology`: natural coefficients** (`tensor:omega-cubic-cohomology`):
`H^1(Ω(V), V^{[a]}) = 0` for the natural module, its dual and their twists, `dim V = 2n ≥ 36`,
Witt index at least `12`: "neither the exterior-square center nor `A ⊗ Z` has an equivariant map
to an `A`, `A^*` or `Z` constituent", by odd-length invariants (`tensor:gl-cohomology` (i)) and the
nontrivial characters of the `Z` constituents, after normalizing on the Levi subgroup.

Proved (`W4PrB.omega_twist_h1`, `W4PrB.omega_dual_h1`), as in the paper: restriction to the
stabilizer `P` in `Ω(Q) = [O(Q), O(Q)]` of a maximal totally singular subspace is injective since
`[Ω : P]` is odd (`W4PrB.omegaStab_index_odd'`: the Sylow argument of `omegaStab_index_odd`, which
needs only `2n ≥ 8`, with Witt's theorem `Cited.taylor92_witt_extension`; the paper compares
2-parts of orders, `tensor:omega-cubic-cohomology`); `P` has no first cohomology on `V^{[a]}`
(`omegaStab_h1_of_dim`, the Levi and radical calculation of `family:orthogonal-h1`, from
`family:finite-gl` (i)), since maximal totally singular subspaces have dimension at least `17`.
Dual modules are identified with the twisted modules through the polar Gram matrix ("Use the polar
form to identify dual occurrences", `tensor:omega-cubic-cohomology`). The Witt-index hypothesis is not needed. -/
theorem omega_natural_h1 {n : ℕ} (hn : 36 ≤ 2 * n) (Q : QuadraticForm K (Fin (2 * n) → K))
    (hV : (ClForm.orthogonal Q).Valid) (_hW : (ClForm.orthogonal Q).WittGE 12) (s : ℕ × Bool) :
    H1Zero (oneRep 2 (ClForm.orthogonal Q) s) := by
  obtain ⟨a, d⟩ := s
  have h := W4PrB.omega_twist_h1 Q hV (by omega) a
  cases d
  · exact h
  · exact W4PrB.omega_dual_h1 Q hV a h

/-- **Step of `tensor:omega-cubic-cohomology`: no invariant cubic tensors** (`tensor:omega-cubic-cohomology`):
`T^G = 0` for `G = Ω(V)`. This is `tensor:binary-cubic-invariants` for the
product with the single even orthogonal factor, through `binary_cubic_invariants_one`. -/
theorem omega_cubic_invariants {n : ℕ} (hn : 36 ≤ 2 * n) (Q : QuadraticForm K (Fin (2 * n) → K))
    (hV : (ClForm.orthogonal Q).Valid) (hW : (ClForm.orthogonal Q).WittGE 12)
    (sl : Fin 3 → ℕ × Bool) :
    (cubeRep (oneRep 2 (ClForm.orthogonal Q) (sl 0)) (oneRep 2 (ClForm.orthogonal Q) (sl 1))
      (oneRep 2 (ClForm.orthogonal Q) (sl 2))).invariants = ⊥ :=
  binary_cubic_invariants_one (ClForm.orthogonal Q) hV hn hW (Or.inl (even_two_mul n)) (sl 0)
    (sl 1) (sl 2)

/-- **Step of `tensor:omega-cubic-cohomology`: the parabolic in nonsplit type** (`tensor:omega-cubic-cohomology`). Write `V = A ⊕ Z ⊕ A^*` with `Z` an anisotropic plane
(`2 dim U + 2 = 2n`) and let `P = omegaStab Q U` be the stabilizer in `Ω(V)` of a maximal totally
singular subspace `U`. Then `H^1(P, T/J(T)) = 0`.

Proved (`W6CubH1.omega_nonsplit_core`, through the abstract core `W6CubH1.ons_core`), following
the paper: in coordinates adapted to `U` (`q_Z` anisotropic by maximality, `W6CubH1.aniso_qZ`),

* Levi step (`tensor:omega-cubic-cohomology`): the Levi is `L₀ × S`; `tensor:gl-cohomology` (ii), (iii),
  `family:finite-gl` and `family:quotient-cocycles` give `H^1(L, T/J(T)) = 0`
  (`W6CubH1.levi_h1_ons`, `W6CubH1.levi_h2_ons`);
* center step (`tensor:omega-cubic-cohomology`): with weights `2, 1, 0` on `A, Z, A^*`, `c(C)` (`C ≅ Λ²A`)
  is killed weight by weight by precomposition with `A ⊗ A` (`W6CubH1.cen_h0_ons`,
  `W6CubH1.cen_h1_ons`, `W6CubH1.add_rect_van`);
* quotient step (`tensor:omega-cubic-cohomology`): on `U/C ≅ Hom(Z, A)` the only possible first weight is
  `F(X) = X₁(b₁) + X₂(b₂) + X₃(b₃)` in weight four (`W6CubH1.quo_wt4_ons`), the commutator
  identity forces `b₁ = b₂ = b₃` (`W6CubH1.bs_eq`), and the coboundary of this `S`-fixed tensor
  removes it (`W6CubH1.piW3_act_tbZ_four`).

Deviation (equivalent): instead of the whole torus `S = SO(Z)` and its characters after extending
scalars, the proof restricts (odd index, `group:restriction-average`) to the subgroup acting on `Z`
through the cyclic group generated by a commutator `T₀` of two reflections of `Z`
(`W6CubH1.exists_torus_elt`), which lies in `Ω` without the Dickson invariant; the nontrivial
`S`-characters are replaced by the central element `T₀` (`T₀ - 1` invertible on every twist of `Z`
and its dual, `W6CubH1.torus_bij`) and by the odd order of `⟨T₀⟩`. The Witt-index hypothesis is
not needed. -/
theorem omega_cubic_h1_stab_nonsplit {n : ℕ} (hn : 36 ≤ 2 * n)
    (Q : QuadraticForm K (Fin (2 * n) → K)) (hV : (ClForm.orthogonal Q).Valid)
    (_hW : (ClForm.orthogonal Q).WittGE 12) (sl : Fin 3 → ℕ × Bool)
    (U : Submodule K (Fin (2 * n) → K)) (hU : IsMaxTotSing Q U)
    (hns : 2 * Module.finrank K U + 2 = 2 * n) :
    H1QuotZero ((cubeRep (oneRep 2 (ClForm.orthogonal Q) (sl 0))
        (oneRep 2 (ClForm.orthogonal Q) (sl 1)) (oneRep 2 (ClForm.orthogonal Q) (sl 2))).comp
          (omegaStab Q U).subtype) ⊤
      (pairingSub (oneRep 2 (ClForm.orthogonal Q) (sl 0)) (oneRep 2 (ClForm.orthogonal Q) (sl 1))
        (oneRep 2 (ClForm.orthogonal Q) (sl 2))).toAddSubgroup :=
  W6CubH1.omega_nonsplit_core Q hV U hU (by omega) hns
    (fun L0 hL0 => ⟨fun c hc hc5 => tensor_gl_cohomology_invariants (by omega) L0 hL0 c hc hc5,
      fun c hc => (tensor_gl_cohomology (by omega) L0 hL0).1 c hc,
      fun c hc => ((tensor_gl_cohomology (by omega) L0 hL0).2 c hc).2⟩) sl
    (binary_pairingMap_injective (ClForm.orthogonal Q) hV hn (sl 0) (sl 1) (sl 2))

/-- **Step of `tensor:omega-cubic-cohomology`: the first cohomology of `T/J(T)` on the parabolic**
(`tensor:omega-cubic-cohomology`). Write `V = A ⊕ Z ⊕ A^*` (`Z = 0` in split type, an anisotropic plane
otherwise) and let `P = omegaStab Q U` be the stabilizer in `Ω(V)` of a maximal totally singular
subspace `U`. Then `H^1(P, T/J(T)) = 0`.

Proved by cases on the type (`maxTotSing_finrank`): the nonsplit type is
`omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`). The split type is proved
(`W6CubH1.omega_split_core`, `tensor:omega-cubic-cohomology`), as in the paper: in coordinates adapted to
`U` the stabilizer is `ℓ(L) u(Λ²A)` with `SL_m(K) ≤ L = {A : ℓ(A) ∈ Ω}`, and every factor splits into the blocks `A^{[r]}` (weight one)
and `A^{[r]*}` (weight zero). The Levi cohomology vanishes by `tensor:gl-cohomology` (ii), (iii)
and `family:quotient-cocycles` (the block decomposition, `W6CubH1.cube_h1`, and
`J(T) ≅ ⊕ T_i ⊗ B_i`, `W6CubH1.pairing_h2`). `J(T)` is homogeneous (`W6CubH1.pair_homog`: an
invariant pair tensor has no `A ⊗ A` or `A^* ⊗ A^*` component, by `family:finite-tensor-maps`).
A first nonzero weight of the radical cocycle is an additive Levi map from the alternating
radical parameters `X + Xᵀ` to `T/J(T)`; its `2^a`-semilinear components lift to `T`
(`Ext^1_L(A^{[a]} ⊗ A^{[a]}, J(T)) = 0` by cubic `H^1`) and vanish there (odd-length-five
invariants), `W6CubH1.add_hom_mem`. Deviation (equivalent): the paper restricts these maps to each
weight space `T_d/J_d`; the vanishing holds on all of `T/J(T)` at once. -/
theorem omega_cubic_h1_stab {n : ℕ} (hn : 36 ≤ 2 * n) (Q : QuadraticForm K (Fin (2 * n) → K))
    (hV : (ClForm.orthogonal Q).Valid) (hW : (ClForm.orthogonal Q).WittGE 12)
    (sl : Fin 3 → ℕ × Bool) (U : Submodule K (Fin (2 * n) → K)) (hU : IsMaxTotSing Q U) :
    H1QuotZero ((cubeRep (oneRep 2 (ClForm.orthogonal Q) (sl 0))
        (oneRep 2 (ClForm.orthogonal Q) (sl 1)) (oneRep 2 (ClForm.orthogonal Q) (sl 2))).comp
          (omegaStab Q U).subtype) ⊤
      (pairingSub (oneRep 2 (ClForm.orthogonal Q) (sl 0)) (oneRep 2 (ClForm.orthogonal Q) (sl 1))
        (oneRep 2 (ClForm.orthogonal Q) (sl 2))).toAddSubgroup := by
  rcases maxTotSing_finrank Q hV U hU with h | h
  · exact W6CubH1.omega_split_core Q hV U hU (by omega) h
      (fun L0 hL0 => ⟨fun c hc hc5 => tensor_gl_cohomology_invariants (by omega) L0 hL0 c hc hc5,
        fun c hc => (tensor_gl_cohomology (by omega) L0 hL0).1 c hc,
        fun c hc => ((tensor_gl_cohomology (by omega) L0 hL0).2 c hc).2⟩) sl
      (binary_pairingMap_injective (ClForm.orthogonal Q) hV hn (sl 0) (sl 1) (sl 2))
  · exact omega_cubic_h1_stab_nonsplit hn Q hV hW sl U hU h

/-- **Step of `tensor:omega-cubic-cohomology`: the first cohomology of `T/J(T)`** (`tensor:omega-cubic-cohomology`): `H^1(Ω(V), T/J(T)) = 0`.

Reduced to the calculation on the parabolic, `omega_cubic_h1_stab`: the stabilizer `P` in `Ω(V)`
of a maximal totally singular subspace has odd index (`W4PrB.omegaStab_index_odd'`), so
restriction to `P` is injective on `H^1(-, T/J(T))` (`group:restriction-average`,
`W5CubH1.h1QuotZero_of_subgroup_index`), as at `tensor:omega-cubic-cohomology`. The paper
proves the odd index by comparing 2-parts with the orders of [Taylor92, Ch. 11] (`tensor:omega-cubic-cohomology`); `W4PrB.omegaStab_index_odd'` uses a Sylow two-subgroup and Witt's theorem
`Cited.taylor92_witt_extension` instead. -/
theorem omega_cubic_h1_quot {n : ℕ} (hn : 36 ≤ 2 * n) (Q : QuadraticForm K (Fin (2 * n) → K))
    (hV : (ClForm.orthogonal Q).Valid) (hW : (ClForm.orthogonal Q).WittGE 12)
    (sl : Fin 3 → ℕ × Bool) :
    H1QuotZero (cubeRep (oneRep 2 (ClForm.orthogonal Q) (sl 0))
        (oneRep 2 (ClForm.orthogonal Q) (sl 1)) (oneRep 2 (ClForm.orthogonal Q) (sl 2))) ⊤
      (pairingSub (oneRep 2 (ClForm.orthogonal Q) (sl 0)) (oneRep 2 (ClForm.orthogonal Q) (sl 1))
        (oneRep 2 (ClForm.orthogonal Q) (sl 2))).toAddSubgroup := by
  obtain ⟨U, hU⟩ := exists_maxTotSing Q
  exact W5CubH1.h1QuotZero_of_subgroup_index _ _
    (fun g x hx => pairingSub_invariant _ _ _ g hx) (omegaStab Q U)
    (W4PrB.omegaStab_index_ne_zero Q hV (by omega) U hU) (omega_cubic_h1_stab hn Q hV hW sl U hU)

/-- **`tensor:omega-cubic-cohomology`**. Let `K` have characteristic 2,
`V = K^{2n}`, `2n ≥ 36`, with a nondegenerate quadratic form of Witt index at least `12`, and
`G = Ω(V)` (either even orthogonal derived group). For every tensor product `T` of three natural
modules, duals or twists, `T/J(T)` has zero invariants and zero first cohomology. -/
theorem tensor_omega_cubic_cohomology {n : ℕ} (hn : 36 ≤ 2 * n)
    (Q : QuadraticForm K (Fin (2 * n) → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hW : (ClForm.orthogonal Q).WittGE 12) (sl : Fin 3 → ℕ × Bool) :
    let ρ := fun i => (matRep (twistDualHom 2 (2 * n) (sl i).1 (sl i).2)).comp (omegaG Q).subtype
    H0QuotZero (cubeRep (ρ 0) (ρ 1) (ρ 2)) ⊤ (pairingSub (ρ 0) (ρ 1) (ρ 2)).toAddSubgroup ∧
      H1QuotZero (cubeRep (ρ 0) (ρ 1) (ρ 2)) ⊤ (pairingSub (ρ 0) (ρ 1) (ρ 2)).toAddSubgroup := by
  intro ρ
  have hinj := binary_pairingMap_injective (ClForm.orthogonal Q) hV hn (sl 0) (sl 1) (sl 2)
  have hn1 : ∀ i, H1Zero (ρ i) := fun i => omega_natural_h1 hn Q hV hW (sl i)
  exact ⟨cubic_h0_of_pairing_h1 _ _ _ (omega_cubic_invariants hn Q hV hW sl)
      ((pairingSub_cohomology_of_injective _ _ _ hinj).1 ⟨hn1 0, hn1 1, hn1 2⟩),
    omega_cubic_h1_quot hn Q hV hW sl⟩

end CharTwoCubic

end GroupIso.Classical
