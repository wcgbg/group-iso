import GroupIso.Classical.Models
import GroupIso.Classical.GLTensor
import GroupIso.Classical.CentralExt
import GroupIso.Classical.StabConj
import GroupIso.Classical.AugDescent
import GroupIso.Classical.DerivedTransfer
import GroupIso.Classical.NormRes.Main
import GroupIso.Cited.Structural.FFSS99
import GroupIso.Cited.Structural.PutmanTwisted
import GroupIso.Cited.Structural.SteinbergCoverings
import GroupIso.Prelim.TensorModule
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RepresentationTheory.Basic

/-!
# Finite-field comparison and descent

Appendix C.2, `family:finite-field-tools`, except the Hom calculations (`TensorMaps.lean`):

* **`family:derived-transfer`**: `family_derived_transfer`, proved (steps in
  `DerivedTransfer.lean`).
* **`family:normal-restriction`**: `family_normal_restriction`, in every degree on Mathlib's
  `groupCohomology`, proved (steps in `NormRes/`); degree one is also proved on cocycles as
  `family_normal_restriction_one` (`Cocycles.lean`).
* **`family:determinant-transfer`**: `family_determinant_transfer`, reduced (steps in
  `GroupCohom.lean` and `StabConj.lean`, and `detTransfer_of_conjCoh` here).
* **`family:finite-gl`**: `family_finite_gl`, the first-cohomology assertions (i) and (iii),
  reduced to `family:determinant-transfer`; the trivial coefficient is `h1Zero_glTensor_nil`
  (proved). The Hom assertions (ii) and (iii) are `family_finite_gl_hom` (`TensorMaps.lean`).
* **`family:quotient-cocycles`** and **`family:product-cocycles`**: proved in
  `Cocycles.lean`.
* **`family:trivial-h2`**: `family_trivial_h2`, proved (steps in `CentralExt.lean`).
* **`family:augmentation-descent`**: `family_augmentation_descent`, proved (steps in
  `AugDescent.lean`).

The external inputs of these proofs are twisted homological stability [PutmanTwisted, Thm 12.1]
(`family:determinant-transfer`; axiom `Cited.putman23_sl_stabilization_injective`); the
comparison of finite general-linear cohomology with functor cohomology [FFSS99, Thm A.1], with
Putman's stability [PutmanTwisted, Thm B and Thm 12.1] (`family:finite-gl` (i); axiom
`Cited.ffss99_gl_h1_short`); and Steinberg's theorem on central extensions [SteinbergCoveringsII,
Thm 1.1] (`family:trivial-h2` and the trivial coefficient of `family:finite-gl`; axiom
`Cited.steinberg81_derived_perfect_centralExt_split`). The elementary steps in `AugDescent.lean`
and `DerivedTransfer.lean` are proved (helpers in `P6bDerTr/`).

Tensor modules over the natural module of `GL(n, K)` are `TensorShape`s (`Prelim/TensorModule`,
all factors on one natural module): `glTensorRep p n Z` (`GLTensor.lean`) is the representation
of `GL(n, K)` over a field `F ⊇ K` on the tensor module of shape `Z` over `F ⊗_K K^n`, its dual
and its Frobenius twists. Degrees `0, 1, 2` of cohomology use the elementary predicates of
`Basic.lean`; arbitrary degree (in `family:normal-restriction` and `family:determinant-transfer`)
uses Mathlib's `groupCohomology`.
-/

namespace GroupIso.Classical

open Matrix CategoryTheory
open scoped TensorProduct

/-! ## `family:derived-transfer` -/

/-- **`family:derived-transfer`**. Let `K` be a finite field of characteristic
`p`. On a joint sum `Z` of tensor products of degree at most `r` (all occurrences, including
trivial coordinates, included jointly), the prime-field enveloping algebras of `SL_n(K)` and
`GL(n, K)` coincide if `n > 2r`, and so do those of `SU_n(K/K₀)` and `U_n(K/K₀)`; in odd
characteristic those of `Ω_n(K)` and `O_n(K)` coincide if `n ≥ 4r + 3`. -/
theorem family_derived_transfer {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (n r : ℕ) (Z : TensorShape) (hZ : Z.degree ≤ r) :
    (2 * r < n → envFp ((glTensorRep (K := K) (F := K) p n Z).comp (slG K n).subtype) =
      envFp (glTensorRep (K := K) (F := K) p n Z)) ∧
    (∀ (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K), (ClForm.unitary σ H).Valid → 2 * r < n →
      envFp ((glTensorRep (K := K) (F := K) p n Z).comp (suG σ H).subtype) =
        envFp ((glTensorRep (K := K) (F := K) p n Z).comp (uG σ H).subtype)) ∧
    (p ≠ 2 → ∀ Q : QuadraticForm K (Fin n → K), (ClForm.orthogonal Q).Valid → 4 * r + 3 ≤ n →
      envFp ((glTensorRep (K := K) (F := K) p n Z).comp (omegaG Q).subtype) =
        envFp ((glTensorRep (K := K) (F := K) p n Z).comp (oG Q).subtype)) := by
  classical
  refine ⟨fun hr => ?_, fun σ H hV hr => ?_, fun hp Q hQ hn => ?_⟩
  · -- the diagonal torus of `GL(n, K)`
    rw [← envFp_comp_top (glTensorRep (K := K) (F := K) p n Z)]
    refine envFp_eq_of_gen _ (slG K n) ⊤ _ le_top (gl_le_sl_sup_torus (by omega)) ?_
    rintro _ ⟨l, hl, rfl⟩
    exact torus_mem_envFp Z hZ 1 ⊤ (slG K n) (fun l _ B hB => sl_free hr l B hB) l hl
  · -- the norm-one torus of `U_n` in an orthonormal basis
    obtain ⟨P, hP⟩ := unitary_frame σ H hV
    refine envFp_eq_of_gen _ (suG σ H) (uG σ H) _ inf_le_left
      (uG_le_suG_sup_torus (by omega) σ H hV.2.2.2 P hP) ?_
    rintro _ ⟨l, hl, rfl⟩
    exact torus_mem_envFp Z hZ P (normTorus σ n) (suG σ H)
      (fun l hl B hB => su_free hr σ H P hP l hl B hB) l hl
  · -- the sign group of an orthogonal basis with both square classes occurring `> 2r` times
    obtain ⟨P, hP, hsq, hns⟩ := orthogonal_frame (r := r) hp Q hQ hn
    have hsq' : ∃ i, IsSquare (Q (colv P i)) := by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hsq)
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    have hns' : ∃ i, ¬IsSquare (Q (colv P i)) := by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hns)
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    refine envFp_eq_of_gen _ (omegaG Q) (oG Q) _
      (ClForm.derived_le_full (ClForm.orthogonal Q))
      (oG_le_omega_sup_signTorus hp Q hQ P hP hsq' hns') ?_
    rintro _ ⟨l, hl, rfl⟩
    exact torus_mem_envFp Z hZ P (signTorus n) (omegaG Q)
      (fun l hl B hB => omega_free hp Q hQ P hP hsq hns l hl B hB) l hl


/-! ## `family:normal-restriction` -/

/-- **`family:normal-restriction`**. Let `L ⊴ K` be finite groups and `V` a
`K`-module over a field `F` in which `[K : L]` is invertible. For every `j ≥ 0`, restriction
identifies `H^j(K, V)` with `H^j(L, V)^{K/L}`, where `K` acts by conjugation on `L` and by its given
action on `V` (`conjCoh`): restriction is injective, and its image is the subspace fixed by every
`conjCoh g j`. Degree one is also proved, on cocycles, as `family_normal_restriction_one`
(`Cocycles.lean`).

The proof (`P6NormRes.normal_restriction`, `NormRes/Main.lean`) follows `family:normal-restriction` with
homogeneous cochains: the prism homotopy of `family:normal-restriction` (`NormRes/Homog.lean`), its
translation to Mathlib's inhomogeneous cochains (`NormRes/Dict.lean`), and averaging over `K/L`. -/
theorem family_normal_restriction {F K V : Type} [Field F] [Group K] [Finite K] [AddCommGroup V]
    [Module F V] (ρ : Representation F K V) (L : Subgroup K) [L.Normal] (hL : (L.index : F) ≠ 0)
    (j : ℕ) :
    Function.Injective ((groupCohomology.resNatTrans F L.subtype j).app (Rep.of ρ)).hom ∧
      ∀ x : groupCohomology (Rep.of (ρ.comp L.subtype)) j,
        x ∈ Set.range ((groupCohomology.resNatTrans F L.subtype j).app (Rep.of ρ)).hom ↔
          ∀ g : K, (conjCoh ρ L g j).hom x = x :=
  P6NormRes.normal_restriction ρ L hL j

/-- **The last step of `family:determinant-transfer`**: if `G/N` acts
trivially on `H^i(N, V)` and `[G : N]` is invertible in `F`, then for every `N ≤ G' ≤ G`
restriction gives isomorphisms `H^i(G, V) ≅ H^i(G', V) ≅ H^i(N, V)`. Apply
`family:normal-restriction` to `N ⊴ G` (bijectivity of `G → N`) and to `N ⊴ G'` (injectivity of
`G' → N`), and factor `G → N` through `G'`. -/
theorem detTransfer_of_conjCoh {F G V : Type} [Field F] [Group G] [Finite G] [AddCommGroup V]
    [Module F V] (ρ : Representation F G V) (N : Subgroup G) [N.Normal] (hN : (N.index : F) ≠ 0)
    (i : ℕ) (h : ∀ g, conjCoh ρ N g i = 𝟙 _) : DetTransfer ρ N i := by
  refine ⟨h, fun G' hNG => ?_⟩
  -- restriction `G → N` is bijective
  have hGN := family_normal_restriction ρ N hN i
  have bijGN : Function.Bijective
      ((groupCohomology.resNatTrans F N.subtype i).app (Rep.of ρ)).hom :=
    ⟨hGN.1, fun x => (hGN.2 x).2 fun g => by rw [h g]; rfl⟩
  -- restriction `G' → N` is injective
  let N' : Subgroup G' := N.subgroupOf G'
  have hN'n : N'.Normal := Subgroup.normal_subgroupOf
  have hN' : (N'.index : F) ≠ 0 := by
    have hm : N'.index * G'.index = N.index := Subgroup.relIndex_mul_index hNG
    intro h0
    apply hN
    rw [← hm, Nat.cast_mul, h0, zero_mul]
  have hG'N := (family_normal_restriction (ρ.comp G'.subtype) N' hN' i).1
  set A := (groupCohomology.resNatTrans F G'.subtype i).app (Rep.of ρ)
  set B := (groupCohomology.resNatTrans F (Subgroup.inclusion hNG) i).app
    (Rep.of (ρ.comp G'.subtype))
  have hAB : A ≫ B = (groupCohomology.resNatTrans F N.subtype i).app (Rep.of ρ) := by
    simp only [A, B, groupCohomology.resNatTrans_app]
    rw [← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl i
  let e : N' →* N := (Subgroup.subgroupOfEquivOfLe hNG).toMonoidHom
  have hBC : B ≫ groupCohomology.map e (𝟙 _) i =
      (groupCohomology.resNatTrans F N'.subtype i).app (Rep.of (ρ.comp G'.subtype)) := by
    simp only [B, groupCohomology.resNatTrans_app]
    rw [← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl i
  have injB : Function.Injective B.hom := fun x y hxy => hG'N (by
    rw [← hBC]
    exact congrArg (groupCohomology.map e (𝟙 _) i).hom hxy)
  have bijAB : Function.Bijective fun x => B.hom (A.hom x) := by
    rw [← hAB] at bijGN
    exact bijGN
  have surjB : Function.Surjective B.hom := fun y => by
    obtain ⟨x, hx⟩ := bijAB.2 y
    exact ⟨A.hom x, hx⟩
  have bijA : Function.Bijective A.hom := by
    refine ⟨fun x y hxy => bijAB.1 (by simp only [hxy]), fun y => ?_⟩
    obtain ⟨x, hx⟩ := bijAB.2 (B.hom y)
    exact ⟨x, injB hx⟩
  exact ⟨(ConcreteCategory.isIso_iff_bijective A).2 bijA,
    (ConcreteCategory.isIso_iff_bijective B).2 ⟨injB, surjB⟩⟩

/-- `[GL(n, K) : SL_n(K)]` divides `|K| - 1`, so it is invertible in any field of characteristic
`p` (`family:determinant-transfer`). -/
theorem slG_index_cast_ne_zero {K F : Type} [Field K] [Fintype K] [Field F] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] [CharP F p] (n : ℕ) : ((slG K n).index : F) ≠ 0 := by
  classical
  intro h0
  rw [CharP.cast_eq_zero_iff F p] at h0
  have h1 : (slG K n).index ∣ Fintype.card K - 1 := by
    rw [slG, Subgroup.index_ker, ← Fintype.card_units, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨m, -, hq⟩ := FiniteField.card K p
  have h2 : p ∣ Fintype.card K := by rw [hq]; exact dvd_pow_self p m.ne_zero
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have h3 : p ∣ 1 := by
    have := Nat.dvd_sub h2 (h0.trans h1)
    rwa [Nat.sub_sub_self hq1] at this
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h3)

/-- **`family:determinant-transfer`**. Let `K` be a finite field of characteristic
`p`, `F ⊇ K` a field, and `W_n` a tensor product over `F` of `e ≥ 1` natural modules
`F ⊗_K K^n`, their duals and Frobenius twists (or a finite direct sum of such, each with between
one and `e` factors). For `i ≥ 0` and `n ≥ 2i + 2e + 2`, `GL(n, K)/SL_n(K)` acts trivially on
`H^i(SL_n(K), W_n)`, and for every `SL_n(K) ≤ G' ≤ GL(n, K)` restriction gives isomorphisms
`H^i(GL, W_n) ≅ H^i(G', W_n) ≅ H^i(SL_n, W_n)`. The same holds for the symmetric square of a
twisted natural module and its dual, with `e = 2`.

The proof (`family:general-linear-cohomology-intertwining-maps`) uses twisted homological stability [PutmanTwisted, Thm 12.1]
(axiom `Cited.putman23_sl_stabilization_injective`) and `family:normal-restriction`. The paper
applies the lemma only with `i ∈ {1, 2}` (`family:finite-gl`, `tensor:gl-cohomology`). Finite direct sums mixing
tensor products and symmetric squares (`family:determinant-transfer`) are `family_determinant_transfer_full`
(`F1ClCoh/DetSum.lean`). -/
theorem family_determinant_transfer {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] (n e i : ℕ) (he : 1 ≤ e)
    (hn : 2 * i + 2 * e + 2 ≤ n) :
    (∀ Z : TensorShape, Z ≠ [] → (∀ c ∈ Z, 1 ≤ c.length ∧ c.length ≤ e) →
      DetTransfer (glTensorRep (K := K) (F := F) p n Z) (slG K n) i) ∧
    (2 ≤ e → ∀ r : ℕ, DetTransfer (symSqRep (K := K) (F := F) p n r) (slG K n) i ∧
      DetTransfer (symSqRep (K := K) (F := F) p n r).dual (slG K n) i) := by
  have hidx := slG_index_cast_ne_zero (K := K) (F := F) (p := p) n
  refine ⟨fun Z _ hZ => ?_, fun he2 r => ⟨?_, ?_⟩⟩
  · -- `M_n = W_n^*` is the tensor module of the flipped shape (`family:determinant-transfer`)
    refine detTransfer_of_conjCoh _ _ hidx i fun g => ?_
    obtain ⟨eq, heq⟩ := glTensorRep_flip_dual (K := K) (F := F) p n Z
    refine conjCoh_eq_id_of_equiv _ _ eq heq _ g i ?_
    refine conjCoh_dual_eq_id _ _ g i ?_
    refine conjHom_glTensor_eq_id p n e i he hn (flipShape Z) (fun c hc => ?_) g
    obtain ⟨c', hc', hlen⟩ := flipShape_length hc
    rw [hlen]
    exact hZ c' hc'
  · -- `Sym²` is the dual of `(Sym²)^*` (finite dimension)
    refine detTransfer_of_conjCoh _ _ hidx i fun g => ?_
    refine conjCoh_eq_id_of_equiv _ _ (Module.evalEquiv F _).symm
      (dual_dual_equiv (symSqRep (K := K) (F := F) p n r)) _ g i ?_
    exact conjCoh_dual_eq_id _ _ g i (conjHom_symSqDual_eq_id p n e i he2 hn r g)
  · refine detTransfer_of_conjCoh _ _ hidx i fun g => ?_
    exact conjCoh_dual_eq_id _ _ g i (conjHom_symSq_eq_id p n e i he2 hn r g)

/-! ## `family:finite-gl` -/

/-- **The trivial coefficient of `family:finite-gl` (iii)** (`family:finite-gl`): for
`SL_n(K) ≤ G ≤ GL(n, K)` and `n ≥ 8`, `H^1(G, K) = 0`. A 1-cocycle with trivial coefficients is a
homomorphism to `(K, +)`; it kills the perfect group `SL_n(K)`
([SteinbergCoveringsII, Thm 1.1], `Cited.steinberg81_derived_perfect_centralExt_split`) and hence
`g^{|K| - 1} ∈ SL_n(K)`, while `|K| - 1` is invertible in `K`. -/
theorem h1Zero_glTensor_nil {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 8 ≤ n) (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G) :
    H1Zero ((glTensorRep (K := K) (F := K) p n [[]]).comp G.subtype) := by
  have hρ : ∀ g, glTensorRep (K := K) (F := K) p n [[]] g = 1 := fun g => by
    show Matrix.toLinAlgEquiv' (shapeMat p (fun _ => n) (fun _ => glToF (F := K) n g) [[]]) = 1
    rw [show shapeMat p (fun _ => n) (fun _ => glToF (F := K) n g) [[]] = 1 from blockSum_one]
    exact map_one _
  have hperf : IsPerfect (slG K n) :=
    (Cited.steinberg81_derived_perfect_centralExt_split (ClForm.linear (K := K) (n := n)) trivial
      (Or.inr ⟨rfl, hn⟩)).1
  intro c _ hc
  have hc' : ∀ g h, c (g * h) = c g + c h := fun g h => by
    have := hc g h
    simp only [AddSubgroup.mem_bot, sub_eq_zero, MonoidHom.coe_comp, Function.comp_apply,
      hρ] at this
    simpa using this
  have hc1 : c 1 = 0 := by
    have := hc' 1 1
    simpa using this
  have hpow : ∀ (g : G) (k : ℕ), c (g ^ k) = k • c g := fun g k => by
    induction k with
    | zero => simpa using hc1
    | succ k ih => rw [pow_succ, hc', ih, succ_nsmul]
  -- `c` vanishes on `SL_n(K)`
  let φ : slG K n →* Multiplicative (Fin (shapeDim (fun _ => n) [[]]) → K) :=
    { toFun := fun s => Multiplicative.ofAdd (c (Subgroup.inclusion hG s))
      map_one' := by simp [hc1]
      map_mul' := fun s t => by simp [hc'] }
  have hφ := hperf.hom_eq_one φ
  have hSL : ∀ s : slG K n, c (Subgroup.inclusion hG s) = 0 := fun s => by
    have := DFunLike.congr_fun hφ s
    simpa [φ] using this
  refine ⟨0, AddSubgroup.mem_top _, fun g => ?_⟩
  -- `g^{q-1} ∈ SL_n(K)`
  set q := Fintype.card K
  have hmem : ((g : GL (Fin n) K) ^ (q - 1)) ∈ slG K n := by
    refine MonoidHom.mem_ker.2 (Units.ext ?_)
    rw [map_pow, Units.val_pow_eq_pow_val, Units.val_one]
    exact FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero _)
  have hq : (q - 1) • c g = 0 := by
    rw [← hpow]
    have := hSL ⟨_, hmem⟩
    rwa [show Subgroup.inclusion hG ⟨_, hmem⟩ = g ^ (q - 1) from Subtype.ext (by simp)] at this
  have hq' : ((q - 1 : ℕ) : K) = -1 := by
    rw [Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  have : c g = 0 := by
    rw [← Nat.cast_smul_eq_nsmul K, hq', neg_one_smul, neg_eq_zero] at hq
    exact hq
  simp [this]


/-- **`family:finite-gl`**, first-cohomology assertions (i) and (iii), for every
intermediate group `SL_n(K) ≤ G ≤ GL(n, K)`, over any finite field `K`: if `n ≥ 8`,
`H^1(G, M) = 0` for every tensor product `M` of length at most two (natural, dual or twisted
factors; length zero is the trivial coefficient of (iii)), and for `Sym² V^{[r]}` and its dual.

The proof (`family:finite-gl`) compares with ordinary functor cohomology [FFSS99, Thm A.1] in the
stable range of Putman's general-linear stability theorem [PutmanTwisted, Thm B] (with the
coefficient systems of [PutmanTwisted, Thm 12.1]), shows the functor Ext groups vanish by the
cross-effect argument of `family:finite-gl`, and passes to `G` by `family:determinant-transfer` with
`i = 1`. The Hom assertions (ii), (iii) are `family_finite_gl_hom` (`TensorMaps.lean`), and their
analogues with dual factors `family_finite_gl_hom_dual` (`F1ClCoh/FiniteGlDual.lean`). Cited
inputs: `Cited.ffss99_gl_h1_short` (the case `G = GL(n, K)`),
`Cited.putman23_sl_stabilization_injective` (through `family:determinant-transfer`) and, for the
trivial coefficient,
`Cited.steinberg81_derived_perfect_centralExt_split` (perfectness of `SL_n(K)`). -/
theorem family_finite_gl {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 8 ≤ n) (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G) :
    (∀ c : Component, c.length ≤ 2 →
      H1Zero ((glTensorRep (K := K) (F := K) p n [c]).comp G.subtype)) ∧
    ∀ r : ℕ, H1Zero ((symSqRep (K := K) (F := K) p n r).comp G.subtype) ∧
      H1Zero ((symSqRep (K := K) (F := K) p n r).dual.comp G.subtype) := by
  have hdt := family_determinant_transfer (K := K) (F := K) (p := p) n 2 1 (by norm_num)
    (by omega)
  have hax := Cited.ffss99_gl_h1_short (K := K) (p := p) n hn
  -- `family:determinant-transfer` with `i = 1` moves `H^1 = 0` from `GL(n, K)` to `G`
  have transfer : ∀ {V : Type} [AddCommGroup V] [Module K V]
      (ρ : Representation K (GL (Fin n) K) V), DetTransfer ρ (slG K n) 1 → H1Zero ρ →
        H1Zero (ρ.comp G.subtype) := by
    intro V _ _ ρ hρ h1
    rw [h1Zero_iff_subsingleton] at h1 ⊢
    have := (hρ.2 G hG).1
    exact subsingleton_of_isIso (X := groupCohomology (Rep.of ρ) 1)
      ((groupCohomology.resNatTrans K G.subtype 1).app (Rep.of ρ))
  refine ⟨fun c hc => ?_, fun r => ⟨transfer _ (hdt.2 le_rfl r).1 (hax.2 r).1,
    transfer _ (hdt.2 le_rfl r).2 (hax.2 r).2⟩⟩
  rcases Nat.eq_zero_or_pos c.length with h0 | hpos
  · -- the trivial coefficient: perfectness of `SL_n(K)` and the prime-to-`p` determinant quotient
    rw [List.length_eq_zero_iff] at h0
    subst h0
    exact h1Zero_glTensor_nil n hn G hG
  · refine transfer _ (hdt.1 [c] (List.cons_ne_nil _ _) fun c' hc' => ?_) (hax.1 c hpos hc)
    rw [List.mem_singleton] at hc'
    subst hc'
    exact ⟨hpos, hc⟩

/-! ## `family:trivial-h2` -/

/-- **`family:trivial-h2`**. For a product `D` of stable natural derived classical
groups (`SL`, `SU`, `Sp`, `Ω`) in defining characteristic `p`, `H^1(D, T) = H^2(D, T) = 0` for every
finite trivial `F_p`-module `T` (here: a finite `p`-torsion subgroup of any `D`-module, fixed
pointwise). The same holds for a group `G'` containing (an injective image of) `D` as a normal
subgroup of index prime to `p`.

The proof (`family:general-linear-cohomology-intertwining-maps`) is elementary apart from [SteinbergCoveringsII, Thm 1.1]: the
simply connected cover is perfect and its central extensions split (axiom
`Cited.steinberg81_derived_perfect_centralExt_split`, for each factor). Sections on distinct perfect
factors commute, and the prime-to-`p` overgroup uses `group:restriction-average`. -/
theorem family_trivial_h2 {p t : ℕ} [Fact p.Prime] (F : Fin t → ClFactor p)
    (hF : ClProd.Stable F) :
    (∀ (W : Type) [AddCommGroup W] (ρ : Representation ℤ (ClProd F) W) (T : AddSubgroup W),
      Finite T → (∀ x ∈ T, p • x = 0) → (∀ g, ∀ x ∈ T, ρ g x = x) →
        H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥) ∧
    ∀ (G' : Type) [Group G'] [Finite G'] (ι : ClProd F →* G'), Function.Injective ι →
      ι.range.Normal → Nat.Coprime ι.range.index p →
      ∀ (W : Type) [AddCommGroup W] (ρ : Representation ℤ G' W) (T : AddSubgroup W),
        Finite T → (∀ x ∈ T, p • x = 0) → (∀ g, ∀ x ∈ T, ρ g x = x) →
          H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥ := by
  -- [SteinbergCoveringsII, Thm 1.1], for each factor: perfect, central extensions split
  have hP : ∀ i, IsPerfect (F i).form.derived := fun i =>
    (Cited.steinberg81_derived_perfect_centralExt_split (F i).form (hF i).1 (Or.inl (hF i).2)).1
  have hS : ∀ i, CentralSplitP p (F i).form.derived := fun i =>
    (Cited.steinberg81_derived_perfect_centralExt_split (F i).form (hF i).1 (Or.inl (hF i).2)).2
  -- the product (`family:trivial-h2`) and the cocycle translation (`family:trivial-h2`)
  have hD : ∀ (W : Type) [AddCommGroup W] (ρ : Representation ℤ (ClProd F) W) (T : AddSubgroup W),
      Finite T → (∀ x ∈ T, p • x = 0) → (∀ g, ∀ x ∈ T, ρ g x = x) →
        H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥ := fun W _ ρ T hfin htor hfix =>
    h1_h2_trivial_of_split (isPerfect_pi hP) (centralSplitP_pi hP hS) ρ T hfin htor hfix
  -- the prime-to-`p` overgroup (`family:trivial-h2`, `group:restriction-average`)
  refine ⟨hD, fun G' _ _ ι hι hn hidx W _ ρ T hfin htor hfix => ?_⟩
  exact h1_h2_trivial_overgroup hD ι hι hidx ρ T hfin htor hfix

/-! ## `family:augmentation-descent` -/

/-- **`family:augmentation-descent`**. Let `K = F_{p^e}`, `G` perfect, and
`ρ : G → GL(W)` with a nonzero fixed vector `v`. Suppose the matrix-Frobenius twists `W^{[i]}` and
`W^{[j]}`, `0 ≤ i < j < e`, have no common nontrivial absolutely simple composition factor (tested
after scalar extension to an algebraically closed field `F ⊇ K`). Let `A_K = Span_K ρ(G)` and
`α : A_K → K` the character with `a v = α(a) v`, so `ker α = {a ∈ A_K : a v = 0}`. Then
`Span_{F_p} ρ(G) = F_p I ⊕ ker α` and `ker α = Span_{F_p}{ρ(g) - I : g ∈ G}`. -/
theorem family_augmentation_descent {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    [IsAlgClosed F] {p e : ℕ} [Fact p.Prime] [CharP K p] [CharP F p]
    (hK : Fintype.card K = p ^ e) {G : Type} [Group G] (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G))
    {d : ℕ} (ρ : G →* GL (Fin d) K)
    (htw : ∀ i j, i < j → j < e →
      NoCommonNontrivial (matRep ((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp
          ((twistHom p d i).comp ρ)))
        (matRep ((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp ((twistHom p d j).comp ρ))))
    (v : Fin d → K) (hv : v ≠ 0) (hfix : ∀ g, matRep ρ g v = v) :
    let kerα : AddSubgroup (Module.End K (Fin d → K)) :=
      (envAlg (matRep ρ) ⊓ LinearMap.ker (LinearMap.applyₗ (R := K) v)).toAddSubgroup
    envFp (matRep ρ) = AddSubgroup.zmultiples 1 ⊔ kerα ∧
      AddSubgroup.zmultiples 1 ⊓ kerα = ⊥ ∧
      kerα = AddSubgroup.closure (Set.range fun g => matRep ρ g - 1) := by
  intro kerα
  classical
  set ρ0 := Representation.asAlgebraHom (matRep ρ)
  have htw0 : twistHom p d 0 = MonoidHom.id (GL (Fin d) K) := by
    simp only [twistHom, iterateFrobenius_zero, Matrix.GeneralLinearGroup.map_id]
  -- the fixed vector: `x v = ε(x) v`
  have hfixx : ∀ x, ρ0 x v = augmentation K G x • v := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
    | single g c =>
      simp [ρ0, augmentation, Representation.asAlgebraHom_single, MonoidAlgebra.lift_single,
        hfix g]
  -- `J₀ ⊆ Δ` (`family:augmentation-descent`)
  have hJ0 : annIdeal (matRep ρ) ≤ augIdeal K G := fun x hx => by
    have h1 : ρ0 x = 0 := hx
    have h2 : augmentation K G x • v = 0 := by rw [← hfixx, h1]; rfl
    exact (smul_eq_zero.1 h2).resolve_right hv
  -- `Δ = J₀ + J` and the trace descent (`family:augmentation-descent`)
  have hdesc : ∀ x ∈ augIdeal K G,
      ρ0 x ∈ AddSubgroup.closure (Set.range fun g => matRep ρ g - 1) := by
    intro x hx
    have hS := le_sup_iInf_of_le_sq (augIdeal K G) (annIdeal (matRep ρ))
      (fun i => annIdeal (matRep ((twistHom p d i).comp ρ))) (twoSided_annIdeal _)
      (fun i => twoSided_annIdeal _) (augIdeal_le_sq hG) (Finset.Ioo 0 e) (fun i hi => by
        have := augIdeal_le_ann_sup (F := F) hG ρ 0 i
          (htw 0 i (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2)
        rwa [htw0, MonoidHom.id_comp] at this) hx
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hS
    have hyρ : ρ0 y = 0 := hy
    have hwΔ : w ∈ augIdeal K G := by
      have := (augIdeal K G).sub_mem hx (hJ0 hy)
      simpa using this
    have hw' : ∀ i, 0 < i → i < e → w ∈ annIdeal (matRep ((twistHom p d i).comp ρ)) :=
      fun i h0 h1 => by
        simp only [Submodule.mem_iInf] at hw
        exact hw i (Finset.mem_Ioo.2 ⟨h0, h1⟩)
    rw [map_add, hyρ, zero_add]
    exact trace_descent hK ρ w hwΔ hw'
  -- `ker α = Span_{F_p}{ρ(g) - I}`
  have hone : (1 : Module.End K (Fin d → K)) = matRep ρ 1 := (map_one _).symm
  have hker : kerα = AddSubgroup.closure (Set.range fun g => matRep ρ g - 1) := by
    refine le_antisymm (fun a ha => ?_) ((AddSubgroup.closure_le _).2 ?_)
    · obtain ⟨haA, hav⟩ := ha
      have hrange : envAlg (matRep ρ) ≤ LinearMap.range ρ0.toLinearMap :=
        Submodule.span_le.2 fun _ ⟨g, hg⟩ =>
          ⟨MonoidAlgebra.single g 1, by
            rw [← hg]; exact Representation.asAlgebraHom_single_one _ g⟩
      obtain ⟨x, rfl⟩ := hrange haA
      have hxv : augmentation K G x • v = 0 := by
        rw [← hfixx]; exact hav
      exact hdesc x ((smul_eq_zero.1 hxv).resolve_right hv)
    · rintro _ ⟨g, rfl⟩
      refine ⟨(envAlg (matRep ρ)).sub_mem (Submodule.subset_span ⟨g, rfl⟩)
        (hone ▸ Submodule.subset_span ⟨1, rfl⟩), ?_⟩
      show (matRep ρ g - 1) v = 0
      rw [LinearMap.sub_apply, hfix g, one_apply_eq_self, sub_self]
  refine ⟨le_antisymm ((AddSubgroup.closure_le _).2 ?_) (sup_le ?_ ?_), ?_, hker⟩
  · rintro _ ⟨g, rfl⟩
    have : matRep ρ g = 1 + (matRep ρ g - 1) := by abel
    rw [this]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples 1))
      (AddSubgroup.mem_sup_right (hker ▸ AddSubgroup.subset_closure ⟨g, rfl⟩))
  · rw [AddSubgroup.zmultiples_le]
    rw [hone]
    exact AddSubgroup.subset_closure ⟨1, rfl⟩
  · rw [hker]
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, rfl⟩
    refine AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨g, rfl⟩) ?_
    rw [hone]
    exact AddSubgroup.subset_closure ⟨1, rfl⟩
  · rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx1
    have hmv : (m : K) • v = 0 := by
      have : (m • (1 : Module.End K (Fin d → K))) v = 0 := hx2.2
      rwa [LinearMap.smul_apply, one_apply_eq_self, ← Int.cast_smul_eq_zsmul K] at this
    have hm : (m : K) = 0 := (smul_eq_zero.1 hmv).resolve_right hv
    rw [AddSubgroup.mem_bot, ← Int.cast_smul_eq_zsmul K, hm, zero_smul]

end GroupIso.Classical
