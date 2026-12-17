import GroupIso.ThreeTensor.Basic
import GroupIso.Cited.Algorithmic.IQS18
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.FieldTheory.Finite.Basic

/-!
# Canonical common zero blocks

* `tensor:g7-canonical-boundary`: `tensor_g7_canonical_boundary`, over any
  finite field `F_q`; its dimension bound is `tensor_g7_canonical_boundary_bound`.

For a space `𝓛 ≤ Hom(V, W)` and `U ≤ V`, put `𝓛(U) = Σ_{A ∈ 𝓛} A(U)` (`img`) and
`b_𝓛(U) = dim V - dim U + dim 𝓛(U)` (`bnum`). Thus `b_𝓛(U) = dim V - d(U)` for the function
`d(U) = dim U - dim 𝓛(U)` of `tensor:g7-canonical-boundary`, and the paper's smallest maximizer of `d` is
the smallest minimizer of `b_𝓛` (`IsSmallestMin`). The function `b_𝓛` is submodular
(`bnum_inf_add_bnum_sup_le`), so there is a unique smallest minimizer (`exists_isSmallestMin`); it
is covariant under `𝓛 ↦ t 𝓛 s⁻¹` (`isSmallestMin_map`, `img_map`).

The bound `min_U b_𝓛(U) ≤ 4R` (`tensor:g7-canonical-boundary`) is proved by strong induction on a rank
bound `n` (`bnum_le_of_rank_le`): if no map has rank `n`, the bound `n - 1` applies; otherwise
take `A ∈ 𝓛` of rank `r = n`. Every member of the residual space
`𝓛' = {ker A → W → W/im A}` (`residual`) has rank `s` with `q s ≤ r`
(`card_mul_finrank_residual_le`), so `s ≤ ⌊r/2⌋`, and the cost is at most
`2r + 4⌊r/2⌋ ≤ 4r` (the manuscript writes `4⌊r/q⌋`; `q ≥ 2` gives the same final bound). The
manuscript proves `q s ≤ r` by counting the roots of a minor of `uA + vB`; the Lean proof
counts eigenvalues instead: on a complement `V₁` of `ker A`, every `t ∈ F_q` is an eigenvalue of
one operator with eigenspace of dimension at least `s`, and eigenspaces for distinct eigenvalues
are independent (`card_mul_le_finrank`).

The deterministic computation (`tensor:g7-canonical-boundary`: one call to the maximum-deficiency
subspace algorithm of [IQS18, Thm 1.5, Cor 1.7(2)] on an amplified space) is
`tensor_g7_canonical_boundary_alg` (`ThreeTensor/F1Tens/CanonMain.lean`).
The cited algorithm is the axiom `GroupIso.Cited.iqs18_maxDeficiency` (`MatSpaceInst`), whose
deficiency `dim U - dim 𝓑(U)` is `dim V - bnum 𝓑 U`.
-/

namespace GroupIso.ThreeTensor

open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- `𝓛(U) = Σ_{A ∈ 𝓛} A(U)`. -/
def img (𝓛 : Submodule K (V →ₗ[K] W)) (U : Submodule K V) : Submodule K W :=
  ⨆ A : 𝓛, U.map (A : V →ₗ[K] W)

/-- `b_𝓛(U) = codim_V U + dim 𝓛(U)`. -/
noncomputable def bnum (𝓛 : Submodule K (V →ₗ[K] W)) (U : Submodule K V) : ℕ :=
  finrank K V - finrank K U + finrank K (img 𝓛 U)

/-- `U` is the smallest minimizer of `b_𝓛`. -/
def IsSmallestMin (𝓛 : Submodule K (V →ₗ[K] W)) (U : Submodule K V) : Prop :=
  (∀ U', bnum 𝓛 U ≤ bnum 𝓛 U') ∧ ∀ U', (∀ U'', bnum 𝓛 U' ≤ bnum 𝓛 U'') → U ≤ U'

variable (𝓛 : Submodule K (V →ₗ[K] W))

theorem img_mono {U U' : Submodule K V} (h : U ≤ U') : img 𝓛 U ≤ img 𝓛 U' :=
  iSup_mono fun _ => Submodule.map_mono h

theorem img_sup (U U' : Submodule K V) : img 𝓛 (U ⊔ U') = img 𝓛 U ⊔ img 𝓛 U' := by
  simp only [img, Submodule.map_sup, iSup_sup_eq]

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- `b_𝓛` is submodular. -/
theorem bnum_inf_add_bnum_sup_le (U U' : Submodule K V) :
    bnum 𝓛 (U ⊓ U') + bnum 𝓛 (U ⊔ U') ≤ bnum 𝓛 U + bnum 𝓛 U' := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (img 𝓛 U) (img 𝓛 U')
  have h3 : finrank K (img 𝓛 (U ⊓ U')) ≤ finrank K ↥(img 𝓛 U ⊓ img 𝓛 U') :=
    Submodule.finrank_mono (le_inf (img_mono 𝓛 inf_le_left) (img_mono 𝓛 inf_le_right))
  have h4 := Submodule.finrank_le U
  have h5 := Submodule.finrank_le U'
  have h6 := Submodule.finrank_le (U ⊓ U')
  have h7 := Submodule.finrank_le (U ⊔ U')
  unfold bnum
  rw [img_sup]
  omega

/-- There is a smallest minimizer of `b_𝓛`, and it lies below every minimizer. -/
theorem exists_isSmallestMin : ∃ U, IsSmallestMin 𝓛 U := by
  classical
  set m := sInf (Set.range (bnum 𝓛)) with hm
  have hmem : m ∈ Set.range (bnum 𝓛) := Nat.sInf_mem ⟨_, ⊥, rfl⟩
  have hmin : ∀ U', m ≤ bnum 𝓛 U' := fun U' => Nat.sInf_le ⟨U', rfl⟩
  set D := {d | ∃ U, bnum 𝓛 U = m ∧ finrank K U = d}
  obtain ⟨U₀, hU₀⟩ := hmem
  have hDne : D.Nonempty := ⟨_, U₀, hU₀, rfl⟩
  obtain ⟨U, hUm, hUd⟩ := Nat.sInf_mem hDne
  have hsmall : ∀ U', bnum 𝓛 U' = m → U ≤ U' := by
    intro U' hU'
    have hs := bnum_inf_add_bnum_sup_le 𝓛 U U'
    have hi : bnum 𝓛 (U ⊓ U') = m := by
      have := hmin (U ⊔ U'); have := hmin (U ⊓ U'); omega
    have hd : finrank K U ≤ finrank K ↥(U ⊓ U') := hUd ▸ Nat.sInf_le ⟨_, hi, rfl⟩
    have := Submodule.eq_of_le_of_finrank_le inf_le_left hd
    rw [← this]; exact inf_le_right
  refine ⟨U, fun U' => hUm ▸ hmin U', fun U' hU' => hsmall U' ?_⟩
  exact le_antisymm (hUm ▸ hU' U) (hmin U')

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem IsSmallestMin.unique {U U' : Submodule K V} (hU : IsSmallestMin 𝓛 U)
    (hU' : IsSmallestMin 𝓛 U') : U = U' :=
  le_antisymm (hU.2 U' hU'.1) (hU'.2 U hU.1)

/-- The conjugation `A ↦ t A s⁻¹`. -/
def conjMap {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    (s : V ≃ₗ[K] V') (t : W ≃ₗ[K] W') : (V →ₗ[K] W) →ₗ[K] (V' →ₗ[K] W') :=
  (LinearEquiv.arrowCongr s t : (V →ₗ[K] W) ≃ₗ[K] (V' →ₗ[K] W')).toLinearMap

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem conjMap_apply {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] (s : V ≃ₗ[K] V') (t : W ≃ₗ[K] W') (A : V →ₗ[K] W) (v : V') :
    conjMap s t A v = t (A (s.symm v)) := rfl

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- Covariance: for linear bijections `s : V ≅ V'` and `t : W ≅ W'`, the smallest minimizer for
`𝓛' = t 𝓛 s⁻¹` is `s U`, with `𝓛'(s U) = t 𝓛(U)`. -/
theorem img_map {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    (s : V ≃ₗ[K] V') (t : W ≃ₗ[K] W') (U : Submodule K V) :
    img (𝓛.map (conjMap s t)) (U.map (s : V →ₗ[K] V')) =
      (img 𝓛 U).map (t : W →ₗ[K] W') := by
  have key : ∀ A : V →ₗ[K] W, (U.map (s : V →ₗ[K] V')).map (conjMap s t A) =
      (U.map A).map (t : W →ₗ[K] W') := by
    intro A
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext v
    simp [conjMap_apply]
  apply le_antisymm
  · refine iSup_le fun ⟨B, hB⟩ => ?_
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hB
    rw [key]
    exact Submodule.map_mono (le_iSup (fun A : 𝓛 => U.map (A : V →ₗ[K] W)) ⟨A, hA⟩)
  · rw [img, Submodule.map_iSup]
    refine iSup_le fun ⟨A, hA⟩ => ?_
    rw [← key]
    exact le_iSup (fun B : (𝓛.map (conjMap s t)) =>
      (U.map (s : V →ₗ[K] V')).map (B : V' →ₗ[K] W'))
      ⟨conjMap s t A, Submodule.mem_map_of_mem hA⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem bnum_map {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    [FiniteDimensional K V'] [FiniteDimensional K W']
    (s : V ≃ₗ[K] V') (t : W ≃ₗ[K] W') (U : Submodule K V) :
    bnum (𝓛.map (conjMap s t)) (U.map (s : V →ₗ[K] V')) =
      bnum 𝓛 U := by
  unfold bnum
  rw [img_map, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, s.finrank_eq]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem isSmallestMin_map {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] [FiniteDimensional K V'] [FiniteDimensional K W']
    (s : V ≃ₗ[K] V') (t : W ≃ₗ[K] W') {U : Submodule K V} (hU : IsSmallestMin 𝓛 U) :
    IsSmallestMin (𝓛.map (conjMap s t))
      (U.map (s : V →ₗ[K] V')) := by
  have hback : ∀ U' : Submodule K V', (U'.map (s.symm : V' →ₗ[K] V)).map (s : V →ₗ[K] V') = U' :=
    fun U' => by
      rw [← Submodule.map_comp]
      convert Submodule.map_id U'
      ext v; simp
  refine ⟨fun U' => ?_, fun U' hU' => ?_⟩
  · rw [← hback U', bnum_map, bnum_map]; exact hU.1 _
  · rw [← hback U']
    refine Submodule.map_mono (hU.2 _ fun U'' => ?_)
    have := hU' (U''.map (s : V →ₗ[K] V'))
    rwa [← hback U', bnum_map, bnum_map] at this

/-! ### The bound `min_U b_𝓛(U) ≤ 4R` (`tensor:g7-canonical-boundary`) -/

/-- If every `t` in the finite field `K` is an eigenvalue of `C` with eigenspace of dimension at
least `s`, then `|K| s ≤ dim V`, since eigenspaces for distinct eigenvalues are independent. -/
theorem card_mul_le_finrank [Fintype K] (C : Module.End K V) (s : ℕ)
    (h : ∀ t : K, s ≤ finrank K (C.eigenspace t)) : Fintype.card K * s ≤ finrank K V := by
  classical
  calc Fintype.card K * s = ∑ _t : K, s := by simp [Finset.card_univ]
    _ ≤ ∑ t : K, finrank K (C.eigenspace t) := Finset.sum_le_sum fun t _ => h t
    _ = finrank K ↥(⨆ t ∈ (Finset.univ : Finset K), C.eigenspace t) :=
        (finrank_biSup_eq_sum (Module.End.eigenspaces_iSupIndep C) _).symm
    _ ≤ finrank K V := Submodule.finrank_le _

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- The residual map `ker A → W → W/im A` of `B`. -/
def residual (A : V →ₗ[K] W) : (V →ₗ[K] W) →ₗ[K] (ker A →ₗ[K] W ⧸ range A) where
  toFun B := (range A).mkQ ∘ₗ B ∘ₗ (ker A).subtype
  map_add' B B' := by ext; simp
  map_smul' t B := by ext; simp

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem residual_apply (A B : V →ₗ[K] W) (w : ker A) :
    residual A B w = (range A).mkQ (B w) := rfl

omit [FiniteDimensional K W] in
/-- The residual rank bound of `tensor:g7-canonical-boundary`: if `rank (tA + B) ≤ rank A` for every
`t ∈ F_q`, then the residual map `ker A → W/im A` of `B` has rank `s` with `q s ≤ rank A`. -/
theorem card_mul_finrank_residual_le [Fintype K] (A B : V →ₗ[K] W)
    (h : ∀ t : K, finrank K (range (t • A + B)) ≤ finrank K (range A)) :
    Fintype.card K * finrank K (range (residual A B)) ≤ finrank K (range A) := by
  classical
  set B' := residual A B with hB'
  obtain ⟨V₁, hV₁⟩ := Submodule.exists_isCompl (ker A)
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (ker B')
  have hdimV₁ : finrank K V₁ = finrank K (range A) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hV₁
    have h2 := LinearMap.finrank_range_add_finrank_ker A
    omega
  have hdimS : finrank K S = finrank K (range B') := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hS
    have h2 := LinearMap.finrank_range_add_finrank_ker B'
    omega
  -- `B'` is injective on `S`, and `A` is injective on `V₁`.
  have hSinj : ∀ w ∈ S, B' w = 0 → w = 0 := fun w hw h0 =>
    Submodule.disjoint_def.1 hS.disjoint w h0 hw
  have hAinj : ∀ v ∈ V₁, A v = 0 → v = 0 := fun v hv h0 =>
    Submodule.disjoint_def.1 hV₁.disjoint v h0 hv
  -- `Y = B(S)` meets `im A` trivially, so `W → W/Y` is injective on `A(V₁)`.
  set Y : Submodule K W := range (B ∘ₗ (ker A).subtype ∘ₗ S.subtype) with hY
  have hBY : ∀ w : S, B ((w : ker A) : V) ∈ Y := fun w => ⟨w, rfl⟩
  set f : V₁ →ₗ[K] W ⧸ Y := Y.mkQ ∘ₗ A ∘ₗ V₁.subtype with hf
  have hfinj : ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hAv : A v ∈ Y := (Submodule.Quotient.mk_eq_zero Y).1 hv
    obtain ⟨w, hw⟩ := hAv
    have hw' : B ((w : ker A) : V) = A v := hw
    have hB'w : B' (w : ker A) = 0 := by
      rw [hB', residual_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hw']
      exact LinearMap.mem_range_self A _
    have hw0 : (w : ker A) = 0 := hSinj _ w.2 hB'w
    have hAv0 : A v = 0 := by rw [← hw', hw0]; simp
    exact Subtype.ext (hAinj v v.2 hAv0)
  obtain ⟨β, hβ⟩ := LinearMap.exists_leftInverse_of_injective f hfinj
  have hβv : ∀ v : V₁, β (Y.mkQ (A v)) = v := fun v => LinearMap.congr_fun hβ v
  -- The operator `C = -β ∘ (W → W/Y) ∘ B` on `V₁`.
  set C : Module.End K V₁ := -(β ∘ₗ Y.mkQ ∘ₗ B ∘ₗ V₁.subtype) with hC
  have hkey : ∀ t : K, finrank K (range B') ≤ finrank K (C.eigenspace t) := by
    intro t
    set Ψ : (V₁ × S) →ₗ[K] W :=
      (t • A + B) ∘ₗ (V₁.subtype.coprod ((ker A).subtype ∘ₗ S.subtype)) with hΨ
    have hΨr : finrank K (range Ψ) ≤ finrank K (range A) :=
      (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans (h t)
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [Module.finrank_prod, hdimV₁, hdimS] at hrn
    have hΨ0 : ∀ x : V₁ × S, Ψ x = 0 →
        t • A (x.1 : V) + B (x.1 : V) + B (((x.2 : ker A)) : V) = 0 := by
      rintro ⟨v, w⟩ hx
      have hAw : A (((w : ker A)) : V) = 0 := (w : ker A).2
      simp only [hΨ, LinearMap.comp_apply, LinearMap.coprod_apply, Submodule.subtype_apply,
        LinearMap.add_apply, LinearMap.smul_apply, map_add, hAw, smul_zero] at hx
      rw [← hx]; abel
    set π : ker Ψ →ₗ[K] V₁ := LinearMap.fst K V₁ S ∘ₗ (ker Ψ).subtype with hπ
    have hπker : LinearMap.ker π = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 ?_
      rintro ⟨⟨v, w⟩, hx⟩ hv
      have hv0 : v = 0 := hv
      subst hv0
      have h0 := hΨ0 _ hx
      simp only [ZeroMemClass.coe_zero, map_zero, smul_zero, zero_add] at h0
      have hB'w : B' (w : ker A) = 0 := by
        rw [hB', residual_apply, Submodule.mkQ_apply, h0]; rfl
      have hw0 : w = 0 := Subtype.ext (hSinj _ w.2 hB'w)
      subst hw0
      rfl
    have hπinj : Function.Injective π := LinearMap.ker_eq_bot.1 hπker
    have hπle : range π ≤ C.eigenspace t := by
      rintro _ ⟨⟨⟨v, w⟩, hx⟩, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      have h0 := hΨ0 _ hx
      have h1 : Y.mkQ (t • A (v : V) + B (v : V) + B (((w : ker A)) : V)) = 0 := by rw [h0]; simp
      have hq : Y.mkQ (B (((w : ker A)) : V)) = 0 := (Submodule.Quotient.mk_eq_zero Y).2 (hBY w)
      rw [map_add, map_add, hq, add_zero, map_smul] at h1
      have h2 := congrArg β h1
      rw [map_add, map_smul, hβv, map_zero] at h2
      have hπv : π ⟨⟨v, w⟩, hx⟩ = v := rfl
      rw [hπv, hC, LinearMap.neg_apply]
      exact neg_eq_of_add_eq_zero_left h2
    calc finrank K (range B') ≤ finrank K (ker Ψ) := by omega
      _ = finrank K (range π) := (LinearMap.finrank_range_of_inj hπinj).symm
      _ ≤ _ := Submodule.finrank_mono hπle
  exact (card_mul_le_finrank C _ hkey).trans hdimV₁.le

/-- `dim X ≤ dim f(X) + dim ker f`. -/
theorem finrank_le_finrank_map_add {W' : Type*} [AddCommGroup W'] [Module K W']
    (f : W →ₗ[K] W') (X : Submodule K W) :
    finrank K X ≤ finrank K (X.map f) + finrank K (ker f) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ X.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at hrn
  have hk : finrank K (ker (f ∘ₗ X.subtype)) ≤ finrank K (ker f) := by
    rw [← Submodule.finrank_map_subtype_eq X (ker (f ∘ₗ X.subtype))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  omega

universe uV uW in
/-- The induction of `tensor:g7-canonical-boundary`: if every map in `𝓑` has rank at most `n`, some `U`
has `b_𝓑(U) ≤ 4n`. -/
theorem bnum_le_of_rank_le [Fintype K] (n : ℕ) :
    ∀ {V : Type uV} {W : Type uW} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W] (𝓑 : Submodule K (V →ₗ[K] W)),
      (∀ B ∈ 𝓑, finrank K (range B) ≤ n) → ∃ U, bnum 𝓑 U ≤ 4 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V W _ _ _ _ _ _ 𝓑 hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- every map is zero: take `U = V`
    refine ⟨⊤, ?_⟩
    have himg : img 𝓑 ⊤ = ⊥ := by
      refine iSup_eq_bot.2 fun B => ?_
      rw [Submodule.map_top]
      exact Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (hn B B.2))
    simp [bnum, himg]
  by_cases hex : ∃ A ∈ 𝓑, finrank K (range A) = n
  swap
  · push Not at hex
    obtain ⟨U, hU⟩ := ih (n - 1) (by omega) 𝓑 fun B hB =>
      Nat.le_sub_one_of_lt (lt_of_le_of_ne (hn B hB) (hex B hB))
    exact ⟨U, hU.trans (by omega)⟩
  obtain ⟨A, hA, hAn⟩ := hex
  -- the residual space and its ranks
  set 𝓑' := 𝓑.map (residual A) with h𝓑'
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hres : ∀ C ∈ 𝓑', finrank K (range C) ≤ n / 2 := by
    rintro _ ⟨B, hB, rfl⟩
    have := card_mul_finrank_residual_le A B fun t => hAn ▸
      hn _ (𝓑.add_mem (𝓑.smul_mem t hA) hB)
    rw [hAn] at this
    have : 2 * finrank K (range (residual A B)) ≤ n :=
      (Nat.mul_le_mul_right _ hq).trans this
    omega
  obtain ⟨U', hU'⟩ := ih (n / 2) (by omega) 𝓑' hres
  refine ⟨U'.map (ker A).subtype, ?_⟩
  -- `𝓑(U)` maps into `𝓑'(U')` modulo `im A`
  have hmap : (img 𝓑 (U'.map (ker A).subtype)).map (range A).mkQ ≤ img 𝓑' U' := by
    rw [img, Submodule.map_iSup]
    refine iSup_le fun B => ?_
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact le_iSup (fun C : 𝓑' => U'.map (C : ker A →ₗ[K] W ⧸ range A))
      ⟨residual A B, Submodule.mem_map_of_mem B.2⟩
  have h1 := finrank_le_finrank_map_add (range A).mkQ (img 𝓑 (U'.map (ker A).subtype))
  rw [Submodule.ker_mkQ, hAn] at h1
  have h2 := Submodule.finrank_mono hmap
  have h3 := Submodule.finrank_map_subtype_eq (ker A) U'
  have h4 := LinearMap.finrank_range_add_finrank_ker A
  have h5 := Submodule.finrank_le U'
  unfold bnum at hU' ⊢
  omega

/-- **`tensor:g7-canonical-boundary`**, the dimension bound (`tensor:g7-canonical-boundary`). Over a finite field `F_q` (every `q`, including `q = 2`), if every map in
`𝓑 ≤ Hom(V, W)` has rank at most `R`, some `U ≤ V` has `codim_V U + dim 𝓑(U) ≤ 4R`, where
`𝓑(U) = Σ_{B ∈ 𝓑} B(U)`. This was cited as [HS10] in the form of [BCLSZ25, Lemma 6.6] in an
earlier version; it is now proved as in the manuscript. -/
theorem tensor_g7_canonical_boundary_bound {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (𝓑 : Submodule K (V →ₗ[K] W)) (R : ℕ)
    (hR : ∀ B ∈ 𝓑, Module.finrank K (LinearMap.range B) ≤ R) :
    ∃ U : Submodule K V, Module.finrank K V - Module.finrank K U +
      Module.finrank K ↥(⨆ B : 𝓑, U.map (B : V →ₗ[K] W) : Submodule K W) ≤ 4 * R :=
  bnum_le_of_rank_le R 𝓑 hR

/-- **`tensor:g7-canonical-boundary`**. Over a finite field `F_q`, with no
lower bound on `q`, suppose every map in `𝓑 ≤ Hom(V, W)` has rank at most `R`. There is a
uniquely specified pair `(U, 𝓑(U))`, namely `U` the smallest minimizer of
`codim U + dim 𝓑(U)` (the smallest maximizer of `d(U) = dim U - dim 𝓑(U)`), such that
`codim_V U + dim 𝓑(U) ≤ 4R`. The pair is covariant under invertible changes `s`, `t` of the
domain and codomain: for `𝓑' = t 𝓑 s⁻¹` it is `(s U, t 𝓑(U))`. The bound is
`tensor_g7_canonical_boundary_bound`; the deterministic computation in
`q^{O(1)} poly(dim V, dim W, dim 𝓑, log q)` time via [IQS18] (the axiom
`GroupIso.Cited.iqs18_maxDeficiency`) is `tensor_g7_canonical_boundary_alg`, and the combined
statement is `tensor_g7_canonical_boundary_full` (`ThreeTensor/F1Tens/CanonMain.lean`). -/
theorem tensor_g7_canonical_boundary [Fintype K] (𝓑 : Submodule K (V →ₗ[K] W)) (R : ℕ)
    (hR : ∀ B ∈ 𝓑, finrank K (LinearMap.range B) ≤ R) :
    ∃ U, IsSmallestMin 𝓑 U ∧ bnum 𝓑 U ≤ 4 * R ∧ (∀ U', IsSmallestMin 𝓑 U' → U' = U) ∧
      ∀ {V' W' : Type _} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
        [FiniteDimensional K V'] [FiniteDimensional K W'] (s : V ≃ₗ[K] V') (t : W ≃ₗ[K] W'),
        IsSmallestMin (𝓑.map (conjMap s t)) (U.map (s : V →ₗ[K] V')) ∧
        img (𝓑.map (conjMap s t)) (U.map (s : V →ₗ[K] V')) =
          (img 𝓑 U).map (t : W →ₗ[K] W') := by
  obtain ⟨U, hU⟩ := exists_isSmallestMin 𝓑
  obtain ⟨U₁, hU₁⟩ := bnum_le_of_rank_le R 𝓑 hR
  exact ⟨U, hU, (hU.1 U₁).trans hU₁, fun U' hU' => hU'.unique 𝓑 hU,
    fun s t => ⟨isSmallestMin_map 𝓑 s t hU, img_map 𝓑 s t U⟩⟩

end GroupIso.ThreeTensor
