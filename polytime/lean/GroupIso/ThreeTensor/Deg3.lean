import GroupIso.ThreeTensor.Alg.Main
import GroupIso.ThreeTensor.Alg.Pairing
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# The degree-3 quotient tensor module transporter

* `def:QTMT-deg3`: `def_QTMT_deg3`, instances `QTMTInst` with `ValidFp 3`.
* `thm:deg3`: `thm_deg3`, reduced (`thm:deg3`) in
  `ThreeTensor/Alg/` to `cubic_pairing_transport`, `GroupIso.Deg2.thm_deg2` and the named steps
  `Alg.deg3_recursion` (`transport:tree-general` with three positions) and
  `W3Cubic.cubic_detection` (`cubic:detection`, the cubic targets of the comparison on the
  semisimple head `M` in the cover when `D ≠ 1`).
  The steps `Alg.deg3_dim_zero`, `Alg.deg3_head`, `Alg.cover_image` and `Alg.qtmt_fibre` are
  proved in `ThreeTensor/Alg2/`, and `Alg.deg3_cover_solve` is reduced in `ThreeTensor/Alg3/`,
  through `Alg3.head_cubic` (the detected equations and their successive solution by
  `cubic:pairing-transport`), to `W3Cubic.cubic_detection` (all but the last stated in
  `ThreeTensor/Alg2/Steps.lean`). The construction of
  `cubic:low-presentation` used by the quadratic fibre, `Alg3.cubic_low_presentation_alg`, is
  proved in `ThreeTensor/Alg4/`.
* `cubic:pairing-transport`: `cubic_pairing_transport`, over the instance type
  `PairingInst` (`ThreeTensor/Alg/PairingInst.lean`), reduced (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`) to
  `tensor_three_tensor` and `Alg.pairing_reduction`, which is proved in `ThreeTensor/Alg3/`.
* `cubic:head-detection`: `cubic_head_detection` (proved).
* `cubic:low-presentation`: `cubic_low_presentation`, mathematical part.

## Internal steps

`cubic:detection` constructs the family of cubic targets `C_j = T_j / J(T_j)` used in
the local step of the proof of `thm:deg3`; its assertions depend on the classical representation
theory of §6 (`tensor:insertion-support`, `tensor:cubic-cohomology`) and on [GuralnickTiep2005,
§3.2]. It is recorded as an internal proof step of `thm:deg3`.
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM GroupIso Matrix

/-- **`def:QTMT-deg3`**. An instance of the degree-3 quotient tensor module
transporter over `F_p`: a `QTMTInst` (`GroupIso/Prelim/QTMT.lean`) whose field is `F_p` and whose
tensor module has degree at most 3, with all promises of the definition (invariance of
`P ≤ N`, translations extending to an affine action on `Q = N/P`, cocycle identity only in `Q`).
The task is `QTMTInst.SpecFp`; the original dimension `d = ∑ dim V_i` enters through the unary
budget `p^d ≤ budget`. -/
def def_QTMT_deg3 (I : QTMTInst) : Prop := I.ValidFp 3

section Pairing

/-- **`cubic:pairing-transport`**. Given `H` in the original group encoding
acting on `X₁, X₂, X₃`, `T = Hom(X₁ ⊗ X₂ ⊗ X₃, F_p)`, invariant spaces `B_i` of bilinear forms,
an invariant `N ≤ im φ` for the insertion map `φ`, and `t, t' ∈ T`, with all dimensions `O(d)`,
the complete transporter `{h ∈ H : h·t - t' ∈ N}` is computable in time
`p^{O(d)}·poly(ℓ, log p)`, with witness and full source stabilizer in `H`.

Proof (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`): `Alg.pairing_alg_exists` (`ThreeTensor/Alg/Pairing.lean`), one call
of `tensor_three_tensor` on the augmented tensor, between the construction and the recovery of
`Alg.pairing_reduction` (proved in `ThreeTensor/Alg3/`). -/
theorem cubic_pairing_transport : ∃ alg : PairingInst → TransOut,
    ComputableInPolyTime alg PairingInst.enc QTMTInst.encOut ∧
      ∀ I : PairingInst, I.Valid → I.base.SpecFp (alg I) :=
  Alg.pairing_alg_exists tensor_three_tensor

end Pairing

/-- **`thm:deg3`**. The complete transporter of a degree-3 quotient tensor module
transporter instance over `F_p` is computable deterministically in time
`p^{O(d)}·poly(ℓ, log p)`, as emptiness or a witness and generators of the source stabilizer,
in the original group encoding.

Proof (`thm:deg3`): `Alg.deg3_alg_exists` (`ThreeTensor/Alg/Main.lean`), the case
`d = 0` and the recursive template with three positions run with the local step, which consumes
`cubic_pairing_transport` and `GroupIso.Deg2.thm_deg2` through their statements. -/
theorem thm_deg3 : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ I : QTMTInst, def_QTMT_deg3 I → I.SpecFp (alg I) :=
  Alg.deg3_alg_exists cubic_pairing_transport Deg2.thm_deg2

section Modules

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The sum of the simple submodules of `M` whose types lie in `𝓛 = {S i}`. -/
def typePart {ι : Type*} (S : ι → Type*) [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] :
    Submodule R M :=
  ⨆ (N : Submodule R M) (_ : IsSimpleModule R N) (_ : ∃ i, Nonempty (N ≃ₗ[R] S i)), N

/-- **`cubic:head-detection`**. Let `M` be a semisimple module (over
`R = F_p D`; any ring here) and `𝓛 = {S i}` a class of simple types. Suppose every simple submodule of `M` of type outside `𝓛` embeds
in some `C_j`. Then the kernel of `F : M → ⊕_j C_j^{⊕ |𝓕_j|}` — the intersection of the kernels
of all `f ∈ Hom_D(M, C_j)`, equivalently of a basis `𝓕_j` — is contained in the sum of the simple
summands of `M` with types in `𝓛`. (The polynomial-time computation is
`cubic_head_detection_alg`, and the combined statement for explicit `F_p D`-modules is
`cubic_head_detection_full`, `ThreeTensor/F1Tens/HeadDetMain.lean`.) -/
theorem cubic_head_detection [IsSemisimpleModule R M] {ι J : Type*} (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] (C : J → Type*) [∀ j, AddCommGroup (C j)]
    [∀ j, Module R (C j)]
    (hM : ∀ N : Submodule R M, IsSimpleModule R N → (∀ i, IsEmpty (N ≃ₗ[R] S i)) →
      ∃ j, ∃ f : N →ₗ[R] C j, Function.Injective f) :
    (⨅ j, ⨅ f : M →ₗ[R] C j, LinearMap.ker f) ≤ typePart (R := R) (M := M) S := by
  intro v hv
  have hv' : ∀ j (f : M →ₗ[R] C j), f v = 0 := fun j f => by
    have := Submodule.mem_iInf _ |>.1 hv j
    exact LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 this f)
  set X := typePart (R := R) (M := M) S
  obtain ⟨Y, hXY⟩ := exists_isCompl X
  have hvXY : v ∈ X ⊔ Y := hXY.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hvXY
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  exfalso
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (Submodule.span R {y}) with h | ⟨N, hNle, hN⟩
  · exact hy0 ((Submodule.span_singleton_eq_bot).1 h)
  have hNY : N ≤ Y := hNle.trans (Submodule.span_le.2 (Set.singleton_subset_iff.2 hy))
  have hNbot : N ≠ ⊥ := ((isSimpleModule_iff_isAtom).1 hN).1
  have hnotL : ∀ i, IsEmpty (N ≃ₗ[R] S i) := by
    intro i
    refine ⟨fun e => hNbot ?_⟩
    have hNX : N ≤ X := le_iSup₂_of_le N hN (le_iSup_of_le ⟨i, ⟨e⟩⟩ le_rfl)
    exact eq_bot_iff.2 fun n hn =>
      (Submodule.mem_bot R).2 (Submodule.disjoint_def.1 hXY.disjoint n (hNX hn) (hNY hn))
  obtain ⟨j, f, hf⟩ := hM N hN hnotL
  obtain ⟨Z, hZ⟩ := exists_isCompl (X ⊔ N)
  have hc : IsCompl N (X ⊔ Z) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro n ⟨hnN, hnXZ⟩
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hnXZ
      have hz' : z ∈ X ⊔ N := by
        have : a + z - a = z := by abel
        rw [← this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right hnN) (Submodule.mem_sup_left ha)
      have hz0 : z = 0 := (Submodule.disjoint_def.1 hZ.disjoint) z hz' hz
      subst hz0
      rw [add_zero] at hnN ⊢
      exact (Submodule.mem_bot R).2 ((Submodule.disjoint_def.1 hXY.disjoint) a ha (hNY hnN))
    · rw [codisjoint_iff, ← sup_assoc, sup_comm N X, hZ.sup_eq_top]
  let π := Submodule.projectionOnto N (X ⊔ Z) hc
  have hπx : π x = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff hc).2 (Submodule.mem_sup_left hx)
  have hπy : π y ≠ 0 := by
    intro h0
    have hyN' : y ∈ X ⊔ Z := (Submodule.projectionOnto_apply_eq_zero_iff hc).1 h0
    have : N ≤ X ⊔ Z := hNle.trans (Submodule.span_le.2 (Set.singleton_subset_iff.2 hyN'))
    exact hNbot (eq_bot_iff.2 fun n hn =>
      (Submodule.mem_bot R).2 ((Submodule.disjoint_def.1 hc.disjoint) n hn (this hn)))
  have := hv' j (f ∘ₗ π)
  rw [LinearMap.comp_apply, map_add, hπx, zero_add] at this
  exact hπy (hf (by rw [this, map_zero]))

/-- A product of subquotients is a subquotient of the product. -/
theorem pi_subquotient_equiv {k : ℕ} {W : Type*} [AddCommGroup W] [Module R W]
    (P' N' : Fin k → Submodule R W) :
    Nonempty (((Submodule.pi Set.univ N') ⧸ (Submodule.pi Set.univ P').comap
        (Submodule.pi Set.univ N').subtype) ≃ₗ[R]
          ((i : Fin k) → (N' i ⧸ (P' i).comap (N' i).subtype))) := by
  classical
  let N₂ := Submodule.pi Set.univ N'
  let P₂ := Submodule.pi Set.univ P'
  let G : N₂ →ₗ[R] ((i : Fin k) → (N' i ⧸ (P' i).comap (N' i).subtype)) :=
    LinearMap.pi fun i => ((P' i).comap (N' i).subtype).mkQ ∘ₗ
      ((LinearMap.proj i).restrict (fun x hx => hx i (Set.mem_univ i)))
  have hG : Function.Surjective G := by
    intro y
    choose z hz using fun i => Submodule.mkQ_surjective _ (y i)
    exact ⟨⟨fun i => (z i : W), fun i _ => (z i).2⟩, funext fun i => hz i⟩
  have hker : LinearMap.ker G = P₂.comap N₂.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, P₂,
      Submodule.mem_pi, Set.mem_univ, true_implies]
    rw [funext_iff]
    simp [G, Submodule.Quotient.mk_eq_zero]
    rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (G.quotKerEquivOfSurjective hG)⟩

/-- **`cubic:low-presentation`**, mathematical part. Let `M` be a finitely
generated semisimple module and `W` a module (the degree-≤2 tensor module `W₂`) such that every
simple type of `M` occurs as a composition factor of `W`, i.e. as a subquotient `N'/P'`. Then
`M ≅ N₂/P₂` for some `P₂ ≤ N₂ ≤ W^{⊕k}`. Proof: `M ≅ ⊕_{t<k} S_t` with `S_t` simple, each
`S_t ≅ N'_t/P'_t`, and `∏_t N'_t / ∏_t P'_t ≅ ∏_t N'_t/P'_t` (`pi_subquotient_equiv`). The
paper's construction with `k = dim M · dim W` over a field, the fixed copy labels and the transfer
of affine actions are `ThreeTensor.cubic_low_presentation_full` and
`F2Tens.low_presentation_transfer` (`ThreeTensor/F2Tens/LowAbs.lean`); the polynomial-time
construction is `ThreeTensor.cubic_low_presentation_alg_full` (`ThreeTensor/F2Tens/LowFull.lean`). -/
theorem cubic_low_presentation [IsSemisimpleModule R M] [Module.Finite R M] {W : Type*}
    [AddCommGroup W] [Module R W]
    (hfac : ∀ N : Submodule R M, IsSimpleModule R N →
      ∃ (P' N' : Submodule R W), P' ≤ N' ∧ Nonempty (N ≃ₗ[R] (N' ⧸ P'.comap N'.subtype))) :
    ∃ (k : ℕ) (P₂ N₂ : Submodule R (Fin k → W)), P₂ ≤ N₂ ∧
      Nonempty (M ≃ₗ[R] (N₂ ⧸ P₂.comap N₂.subtype)) := by
  classical
  obtain ⟨k, S, eS, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R M
  choose P' N' hPN e using fun i => hfac (S i) (hS i)
  obtain ⟨E⟩ := pi_subquotient_equiv P' N'
  refine ⟨k, Submodule.pi Set.univ P', Submodule.pi Set.univ N',
    fun x hx i hi => hPN i (hx i hi), ⟨?_⟩⟩
  let e1 : (Π₀ i : Fin k, S i) ≃ₗ[R] ((i : Fin k) → S i) := DFinsupp.linearEquivFunOnFintype
  let e2 : ((i : Fin k) → S i) ≃ₗ[R] ((i : Fin k) → (N' i ⧸ (P' i).comap (N' i).subtype)) :=
    LinearEquiv.piCongrRight fun i => (e i).some
  exact eS.trans (e1.trans (e2.trans E.symm))

end Modules

end GroupIso.ThreeTensor
