import GroupIso.ThreeTensor.Alg4.LowMain

/-!
# `cubic:low-presentation`, the construction: the full statement

`tensor:cubic-targets-semisimple-comparison` (`cubic:low-presentation`), in the setting of the head (`Alg3.HeadInst`) where
the construction is used (proof of `thm:deg3`, `tensor:completing-equation-m`). The algorithm
`Alg4.lowAlg` is the one of `Alg3.cubic_low_presentation_alg`; its output satisfies `Alg3.PresOK`
(an equivariant embedding `N₂/P ↪ N'/P'`). This file proves the remaining clauses of the lemma for
the same output (`PresFullOK`):

* **onto** (`cubic:low-presentation`: "The map `ι(a) + P₂ ↦ ψ(a)` is the required equivariant
  isomorphism"): every vector of `N' = ι(A^r)` is `Θ v` modulo `P'` for some `v ∈ N₂`. Proof: for
  `β ∈ A^r`, `ψ β ∈ N₂` since `A` acts on `Z` through `Span ρ_Z(Ĥ)` (`lowψ_mem`), and
  `β - σ(ψ β) ∈ A^r ∩ ker ψ`, so `ι β - Θ(ψ β) ∈ P'` (`lowPres_onto`);
* **copies** (`cubic:low-presentation`: "`k` is polynomial in `dim W₂ + dim M` and the copy labels are
  fixed by `D`"): `W'` is the direct sum of `k = dim N₂ · dim W₂` copies of the same tensor shape
  `W₂`, acted on diagonally (`shapeMat` of a concatenated shape is block diagonal), and
  `k ≤ dim Z · dim W₂`;
* **transfer** (`cubic:low-presentation`: "transfers any given quotient-valued affine
  action on `M` to the displayed quotient"): a cocycle modulo `P` with values in `N₂` is carried by
  `Θ` to a cocycle modulo `P'` (`PresOK.transfer`).

`PresOK.quotEquiv` turns `PresOK` and **onto** into an `F_p`-linear isomorphism
`N₂/P ≃ N'/P'` sending `v + P` to `Θ v + P'` and intertwining the actions of `Ĥ`.

The main statement is `GroupIso.ThreeTensor.cubic_low_presentation_alg_full`.
-/

namespace GroupIso.ThreeTensor.F2Tens

open Turing.MultiTapeTM GroupIso GroupIso.ThreeTensor.Alg2 GroupIso.ThreeTensor.Alg3
  GroupIso.ThreeTensor.Alg4 Matrix

/-! ### A linear isomorphism of subquotients from an injective and surjective map -/

section QuotEquiv

variable {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The map `N → N'/P'` induced by `θ`. -/
noncomputable def quotMap (N : Submodule K V) (N' P' : Submodule K W) (θ : V →ₗ[K] W)
    (hmaps : ∀ v ∈ N, θ v ∈ N') : N →ₗ[K] (N' ⧸ P'.comap N'.subtype) :=
  (P'.comap N'.subtype).mkQ ∘ₗ θ.restrict hmaps

theorem quotMap_surjective {N : Submodule K V} {N' P' : Submodule K W} {θ : V →ₗ[K] W}
    (hmaps : ∀ v ∈ N, θ v ∈ N') (honto : ∀ w ∈ N', ∃ v ∈ N, w - θ v ∈ P') :
    Function.Surjective (quotMap N N' P' θ hmaps) := by
  intro q
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨v, hv, hwv⟩ := honto w hw
  refine ⟨⟨v, hv⟩, ?_⟩
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  have : θ v - w = -(w - θ v) := by abel
  show θ v - w ∈ P'
  rw [this]
  exact P'.neg_mem hwv

theorem quotMap_ker {N P : Submodule K V} {N' P' : Submodule K W} {θ : V →ₗ[K] W}
    (hmaps : ∀ v ∈ N, θ v ∈ N') (hker : ∀ v ∈ N, θ v ∈ P' ↔ v ∈ P) :
    LinearMap.ker (quotMap N N' P' θ hmaps) = P.comap N.subtype := by
  ext ⟨v, hv⟩
  simp only [quotMap, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply, LinearMap.restrict_apply]
  exact hker v hv

/-- **The isomorphism of subquotients `N/P ≃ N'/P'` induced by `θ`**, when `θ` maps `N` into `N'`,
`θ⁻¹(P') ∩ N = P ∩ N`, and `θ(N) + P' ⊇ N'`. -/
noncomputable def quotEquivOf {N P : Submodule K V} {N' P' : Submodule K W} {θ : V →ₗ[K] W}
    (hmaps : ∀ v ∈ N, θ v ∈ N') (hker : ∀ v ∈ N, θ v ∈ P' ↔ v ∈ P)
    (honto : ∀ w ∈ N', ∃ v ∈ N, w - θ v ∈ P') :
    (N ⧸ P.comap N.subtype) ≃ₗ[K] (N' ⧸ P'.comap N'.subtype) :=
  (Submodule.quotEquivOfEq _ _ (quotMap_ker hmaps hker).symm).trans
    ((quotMap N N' P' θ hmaps).quotKerEquivOfSurjective (quotMap_surjective hmaps honto))

theorem quotEquivOf_mk {N P : Submodule K V} {N' P' : Submodule K W} {θ : V →ₗ[K] W}
    (hmaps : ∀ v ∈ N, θ v ∈ N') (hker : ∀ v ∈ N, θ v ∈ P' ↔ v ∈ P)
    (honto : ∀ w ∈ N', ∃ v ∈ N, w - θ v ∈ P') (v : V) (hv : v ∈ N) :
    quotEquivOf hmaps hker honto (Submodule.Quotient.mk ⟨v, hv⟩) =
      Submodule.Quotient.mk ⟨θ v, hmaps v hv⟩ := rfl

end QuotEquiv

/-! ### The output of `lowPres` -/

section Low

variable {y : HeadInst} (hy : y.Valid) {N₂ : List FVec}

include hy in
/-- **The algebra `A` maps `N₂` into itself**: every element of `A` is `Σ_g c_g diag(ρ_{W₂}(g),
L_g)`, and `N₂` is invariant. -/
theorem botM_mem_NUsp (hpre : Alg.FibPre y.base N₂)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ)
    {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}
    (hρN : y.NatRepOK ρN)
    {b : Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)} (hb : b ∈ algSp y)
    {u : Fin y.base.D → ZMod y.p} (hu : u ∈ Alg.NUsp y.base N₂) :
    botM b *ᵥ u ∈ Alg.NUsp y.base N₂ := by
  obtain ⟨c, rfl⟩ := exists_gsum_of_mem_algSp hy hρ hρN hb
  rw [botM_gsum, gsum_mulVec]
  simp only [phi_apply, botM_blockSum]
  exact Submodule.finsuppSum_mem _ _ _ _ fun g _ =>
    Submodule.smul_mem _ _ (hpre.invariant ρ hρ g ⟨u, hu, rfl⟩)

include hy in
/-- **`ψ(A^r) ≤ N₂`.** -/
theorem lowψ_mem (hpre : Alg.FibPre y.base N₂)
    {β : Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)}
    (hβ : β ∈ lowAr y N₂) : lowψ y N₂ β ∈ Alg.NUsp y.base N₂ := by
  obtain ⟨ρ₀, hρ₀⟩ := hy.base.2.2.rep
  obtain ⟨ρN₀, hρN₀⟩ := hy.natRep
  rw [lowψ, psiL_apply]
  exact Submodule.sum_mem _ fun j _ =>
    botM_mem_NUsp hy hpre hρ₀ hρN₀ (hβ j (Set.mem_univ _)) (uN_mem hy j)

include hy in
/-- **`N' = Θ(N₂) + P'`** for the output of `lowPres` (`cubic:low-presentation`): for `β ∈ A^r`,
`ι β - Θ(ψ β) = ι(β - σ(ψ β))` with `β - σ(ψ β) ∈ A^r ∩ ker ψ`. -/
theorem lowPres_onto (hpre : Alg.FibPre y.base N₂) :
    ∀ w ∈ spanVecs (decFp y.p) (lowN y N₂) (lowPres y N₂ (sW y) y.base.D).2.1,
      ∃ v ∈ Alg.NUsp y.base N₂,
        w - decMat (decFp y.p) (lowN y N₂) y.base.D (lowPres y N₂ (sW y) y.base.D).2.2.2 *ᵥ v ∈
          spanVecs (decFp y.p) (lowN y N₂) (lowPres y N₂ (sW y) y.base.D).2.2.1 := by
  intro w hw
  rw [spanVecs_lowN hy] at hw
  obtain ⟨β, hβ, rfl⟩ := hw
  have hψ := lowψ_mem hy hpre hβ
  refine ⟨lowψ y N₂ β, hψ, ?_⟩
  rw [theta_lowPres hy, ← map_sub, spanVecs_lowP hy]
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨sub_mem hβ (lowσ_mem hy _), ?_⟩)
  rw [Submodule.mem_comap, map_sub, lowψ_lowσ hy hψ, sub_self]
  exact zero_mem _

theorem finrank_NUsp_lowU (hy : y.Valid) :
    Module.finrank (ZMod y.p) (Alg.NUsp y.base N₂) = (lowU y N₂).length := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have h := FpLA.spanBasis_linearIndependent (p := y.p) y.base.D N₂
  have e : {v | ∃ u ∈ FpLA.spanBasis y.p y.base.D N₂, decVec (decFp y.p) y.base.D u = v} =
      Set.range fun i : Fin (lowU y N₂).length =>
        decVec (decFp y.p) y.base.D (FpLA.spanBasis y.p y.base.D N₂)[i] := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.getElem_mem i.2, rfl⟩
  have e2 : Submodule.span (ZMod y.p) (Set.range fun i : Fin (lowU y N₂).length =>
      decVec (decFp y.p) y.base.D (FpLA.spanBasis y.p y.base.D N₂)[i]) = Alg.NUsp y.base N₂ := by
    rw [← e, Alg.NUsp, ← FpLA.spanBasis_span]
    rfl
  rw [← e2, finrank_span_eq_card h, Fintype.card_fin]

end Low

end GroupIso.ThreeTensor.F2Tens

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM GroupIso Matrix

/-- **The full output specification of `cubic:low-presentation`** (`tensor:cubic-targets-semisimple-comparison`) for a
presentation `pr = (W', N', P', Θ)` of `M₂ = N₂/P`: the clauses of `PresOK` (an equivariant
embedding), together with

* `copies`: `W'` is the direct sum of `k` copies of the degree-≤2 tensor module `W₂ = W2 y` (all
  tensor products of at most two natural or dual modules), acted on diagonally, where
  `k = dim N₂ · dim W₂ ≤ dim Z · dim W₂` (`cubic:low-presentation`; the copy labels are fixed by `Ĥ`
  since the action of `shapeMat` on a concatenated shape is block diagonal);
* `onto`: every vector of `N'` is `Θ v` modulo `P'` for some `v ∈ N₂`, so `Θ` induces an
  isomorphism `N₂/P ≅ N'/P'` (`cubic:low-presentation`; `PresOK.quotEquiv`). -/
structure PresFullOK (y : HeadInst) (N₂ : List FVec) (pr : PresOut) : Prop
    extends PresOK y N₂ pr where
  copies : ∃ k, k = Module.finrank (ZMod y.p) (Alg.NUsp y.base N₂) * Alg4.sW y ∧
    k ≤ y.base.D * Alg4.sW y ∧ shapeOfT pr.1 = (List.replicate k (Alg4.W2 y)).flatten
  onto : ∀ w ∈ spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1,
    ∃ v ∈ Alg.NUsp y.base N₂,
      w - (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec v ∈
        spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1

section Pres

variable {y : HeadInst} {N₂ : List FVec} {pr : PresOut}

/-- `N'`. -/
noncomputable abbrev presN (y : HeadInst) (pr : PresOut) :
    Submodule (ZMod y.p) (Fin (shapeDim y.nd (shapeOfT pr.1)) → ZMod y.p) :=
  spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1

/-- `P'`. -/
noncomputable abbrev presP (y : HeadInst) (pr : PresOut) :
    Submodule (ZMod y.p) (Fin (shapeDim y.nd (shapeOfT pr.1)) → ZMod y.p) :=
  spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1

/-- `Θ`, as a linear map `Z → W'`. -/
noncomputable abbrev presΘ (y : HeadInst) (pr : PresOut) :
    (Fin y.base.D → ZMod y.p) →ₗ[ZMod y.p] (Fin (shapeDim y.nd (shapeOfT pr.1)) → ZMod y.p) :=
  Matrix.toLin' (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2)

/-- **The isomorphism `N₂/P ≅ N'/P'`** induced by `Θ`, for a presentation satisfying `PresOK`
and `onto`. -/
noncomputable def PresFullOK.quotEquiv (h : PresFullOK y N₂ pr) :
    (Alg.NUsp y.base N₂ ⧸ (y.base.Psp (decFp y.p)).comap (Alg.NUsp y.base N₂).subtype) ≃ₗ[ZMod y.p]
      (presN y pr ⧸ (presP y pr).comap (presN y pr).subtype) :=
  F2Tens.quotEquivOf (K := ZMod y.p) (N := Alg.NUsp y.base N₂) (P := y.base.Psp (decFp y.p))
    (N' := presN y pr) (P' := presP y pr) (θ := presΘ y pr) h.maps h.ker h.onto

theorem PresFullOK.quotEquiv_mk (h : PresFullOK y N₂ pr) (v : Fin y.base.D → ZMod y.p)
    (hv : v ∈ Alg.NUsp y.base N₂) :
    h.quotEquiv (Submodule.Quotient.mk ⟨v, hv⟩) =
      Submodule.Quotient.mk ⟨presΘ y pr v, h.maps v hv⟩ := rfl

/-- **The isomorphism `N₂/P ≅ N'/P'` is `Ĥ`-equivariant**: it sends `L_g v + P` to
`g · Θ(v) + P'`, where `g` acts on `W'` by `shapeMat`. -/
theorem PresFullOK.quotEquiv_equivariant (h : PresFullOK y N₂ pr) (hpre : Alg.FibPre y.base N₂)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ)
    {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}
    (hρN : y.NatRepOK ρN) (g : y.base.H) (v : Fin y.base.D → ZMod y.p)
    (hv : v ∈ Alg.NUsp y.base N₂) :
    h.quotEquiv (Submodule.Quotient.mk ⟨y.base.L ρ g *ᵥ v, hpre.invariant ρ hρ g ⟨v, hv, rfl⟩⟩) =
      Submodule.Quotient.mk ⟨shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1) *ᵥ
        presΘ y pr v, (h.invariant ρN hρN g).1 ⟨_, h.maps v hv, rfl⟩⟩ := by
  rw [PresFullOK.quotEquiv_mk, Submodule.Quotient.eq, Submodule.mem_comap]
  exact h.equivariant ρ hρ ρN hρN g v hv

/-- **Transfer of quotient-valued affine actions** (`cubic:low-presentation`): a map
`c : Ĥ → N₂` that is a cocycle modulo `P` (`c(gh) ≡ c(g) + L_g c(h)`) is carried by `Θ` to a
cocycle modulo `P'` for the action of `Ĥ` on `W'`. -/
theorem PresOK.transfer (h : PresOK y N₂ pr) (hpre : Alg.FibPre y.base N₂)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ)
    {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}
    (hρN : y.NatRepOK ρN) (c : y.base.H → Fin y.base.D → ZMod y.p)
    (hc : ∀ g, c g ∈ Alg.NUsp y.base N₂)
    (hcoc : ∀ g h, c (g * h) - (c g + y.base.L ρ g *ᵥ c h) ∈ y.base.Psp (decFp y.p))
    (g g' : y.base.H) :
    presΘ y pr (c (g * g')) - (presΘ y pr (c g) +
      shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1) *ᵥ presΘ y pr (c g')) ∈ presP y pr := by
  have hLc : y.base.L ρ g *ᵥ c g' ∈ Alg.NUsp y.base N₂ := hpre.invariant ρ hρ g ⟨_, hc g', rfl⟩
  have hd : c (g * g') - (c g + y.base.L ρ g *ᵥ c g') ∈ Alg.NUsp y.base N₂ :=
    sub_mem (hc _) (add_mem (hc g) hLc)
  have h1 := (h.ker _ hd).2 (hcoc g g')
  have h2 := h.equivariant ρ hρ ρN hρN g (c g') (hc g')
  have e : presΘ y pr (c (g * g')) - (presΘ y pr (c g) +
      shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1) *ᵥ presΘ y pr (c g')) =
      (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
          (c (g * g') - (c g + y.base.L ρ g *ᵥ c g')) +
        ((decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
            (y.base.L ρ g *ᵥ c g') -
          shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1) *ᵥ
            (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
              (c g')) := by
    simp only [presΘ, Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel
  rw [e]
  exact add_mem h1 h2

end Pres

end GroupIso.ThreeTensor.Alg3

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM GroupIso Matrix GroupIso.ThreeTensor.Alg2 GroupIso.ThreeTensor.Alg3
  GroupIso.ThreeTensor.Alg4

/-- **The output of `lowPres` satisfies the full specification.** -/
theorem F2Tens.lowPres_full {y : HeadInst} (hy : y.Valid) {N₂ : List FVec}
    (hpre : Alg.FibPre y.base N₂) (hlow : LowOK y N₂) :
    PresFullOK y N₂ (lowPres y N₂ (sW y) y.base.D) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  refine ⟨lowPres_spec hy hpre hlow, ⟨(lowU y N₂).length * sW y, ?_, ?_, shape_lowPres y N₂⟩,
    F2Tens.lowPres_onto hy hpre⟩
  · rw [F2Tens.finrank_NUsp_lowU hy]
  · refine Nat.mul_le_mul_right _ ?_
    rw [← F2Tens.finrank_NUsp_lowU hy]
    exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])

/-- **`cubic:low-presentation`, the construction, full statement** (`tensor:cubic-targets-semisimple-comparison`; proof of `cubic:low-presentation`), in the setting of the head where it is used (`tensor:completing-equation-m`). There is a
polynomial-time algorithm (`Alg4.lowAlg`, the algorithm of `Alg3.cubic_low_presentation_alg`) that,
from a valid `HeadInst` `y` and the vectors of an `Ĥ`-invariant `N₂` with `P ≤ N₂ ≤ N` such that
the group algebra acts on `M₂ = N₂/P` through the enveloping algebra of the degree-≤2 module
(`LowOK`; this is how the proof uses the hypothesis that `M₂` is semisimple with all simple types
among the composition factors of `W₂`, `cubic:low-presentation`, see
`ThreeTensor.cubic_low_presentation_full` for that implication), computes a presentation
`(W', N', P', Θ)` with (`PresFullOK`):

* `P' ≤ N' ≤ W'` invariant under `Ĥ`, `W' = W₂^{⊕k}` (`k` copies of the full degree-≤2 tensor
  module on the natural modules, acted on diagonally) with `k = dim N₂ · dim W₂ ≤ dim Z · dim W₂`;
* `Θ` maps `N₂` into `N'`, `Θ v ∈ P' ↔ v ∈ P` on `N₂`, `Θ` is `Ĥ`-equivariant modulo `P'`, and
  `N' = Θ(N₂) + P'`: `Θ` induces an `Ĥ`-equivariant isomorphism `N₂/P ≅ N'/P'`
  (`PresFullOK.quotEquiv`, `PresFullOK.quotEquiv_equivariant`); it transfers quotient-valued affine
  actions (`PresOK.transfer`) and is equivariant for every subgroup of `Ĥ`.

Deviation from the wording: the module `M` is given as the subquotient `N₂/P` of the explicit
module `Z`, and the construction uses a basis of `N₂` in place of a basis of `M` (`cubic:low-presentation`), so `k = dim N₂ · dim W₂` rather than `dim M · dim W₂`; both are polynomial in the
explicit dimensions. -/
theorem cubic_low_presentation_alg_full : ∃ alg : HeadInst × List FVec → PresOut,
    ComputableInPolyTime alg (encPair HeadInst.enc (encList QTMTInst.encFVec)) encPresOut ∧
      ∀ (y : HeadInst) (N₂ : List FVec), y.Valid → Alg.FibPre y.base N₂ → LowOK y N₂ →
        PresFullOK y N₂ (alg (y, N₂)) := by
  refine ⟨lowAlg, lowAlg_polyTime, fun y N₂ hy hpre hlow => ?_⟩
  have h := F2Tens.lowPres_full hy hpre hlow
  rwa [sW_eq, ← aparOf_D hy.base] at h

end GroupIso.ThreeTensor
