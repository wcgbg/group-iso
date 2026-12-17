import GroupIso.ThreeTensor.Alg3.W9Cubic.TwoOne
import GroupIso.ThreeTensor.Alg3.W19KerR.One

/-!
# The prime-field containment of `tensor:insertion-support` (ii) for the cover of a central product

`tensor:insertion-support` (ii) (`tensor:insertion-support`: "If every composition factor of a
`D`-submodule `P ≤ T` occurs in degree at most two, then `P ≤ J(T)`. The socle of `T/J(T)` has no
simple constituent occurring in degree at most two"), in the prime-field form asserted at `tensor:insertion-support` ("For a prime-field tensor module, apply them to its defining-field components after
scalar extension and descend the resulting maps"), for a cubic tensor product
`T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` of natural or dual modules of the factors of an explicit central
product in the stable range, acting through its cover `∏ G_i` (the setting of
`W5Cubic.fp_cubic_h1`). It is used in "The restriction of `c` to `R`" of the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`).

* `le_of_socle`: the containment follows from the socle assertion (a simple submodule of
  `(P + J)/J` is a composition factor of `P`).
* `fp_socle_distinct`: three distinct factors; `J(T) = 0` and a type of degree at most two is
  trivial on one of the three factors, which has no fixed vectors in `T`.
* `fp_socle_two_one`: two positions on one factor, the third on another; this is
  `W9Cubic.soc_not_deg2` in the three arrangements (as in `W9Cubic.detect_one`, `_two`,
  `_three`).
* `fp_socle_one`: the three positions on one factor (prime-field descent of the defining-field
  socle assertion `Classical.tensor_insertion_support`).
* `fp_socle`, `fp_insertion`: the assembly.
-/

namespace GroupIso.W19KerR

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W5Cubic GroupIso.W9Cubic
  GroupIso.Deg2 Matrix
open scoped TensorProduct

/-! ### The containment from the socle assertion -/

section Generic

variable {F G V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {A : G → V →ₗ[F] V}

/-- **The containment of `tensor:insertion-support` (ii) from its socle assertion** (`tensor:insertion-support`). Let `Deg` be a property of simple subquotients invariant under isomorphism, `J`
invariant, and suppose that no simple submodule `S/J` of `V/J` has `Deg`. Then every invariant `P`
all of whose nonzero simple subquotients have `Deg` lies in `J`: otherwise a simple submodule
`S/J` of `(P + J)/J` is isomorphic to the simple subquotient `(S ∩ P)/(J ∩ P)` of `P`. -/
theorem le_of_socle (Deg : Submodule F V → Submodule F V → Prop)
    (hDeg : ∀ N P N' P', SQ A N P → SQ A N' P' → SQIso A N P A N' P' → Deg N' P' → Deg N P)
    {J : Submodule F V} (hJ : Inv A J) (hsoc : ∀ S, SQ A S J → S ≠ J → ¬Deg S J)
    {P : Submodule F V} (hP : Inv A P) (hocc : ∀ N Q, N ≤ P → SQ A N Q → N ≠ Q → Deg N Q) :
    P ≤ J := by
  by_contra hPJ
  have hlt : J < P ⊔ J := lt_of_le_of_ne le_sup_right fun h => hPJ (h ▸ le_sup_left)
  obtain ⟨S, hJS, hSPJ, hsS⟩ := exists_sq_above hJ (hP.sup hJ) hlt
  have hSne : S ≠ J := ne_of_gt hJS
  obtain ⟨hs₁, hiso₁⟩ := sq_inf hsS hP hSPJ
  have hne₁ : S ⊓ P ≠ J ⊓ P := ne_of_sqIso hsS hSne hiso₁
  exact hsoc S hsS hSne (hDeg _ _ _ _ hsS hs₁ hiso₁ (hocc _ _ inf_le_right hs₁ hne₁))

end Generic

/-! ### Fixed vectors of one factor in a cubic module -/

section Fix

variable {k G H X Y : Type*} [Field k] [Group G] [Group H] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]

theorem invariants_eq_bot_iff (ρ : Representation k H X) : ρ.invariants = ⊥ ↔ H0Zero ρ := by
  constructor
  · intro h x _ hx
    have : x ∈ ρ.invariants := fun g => by
      have := hx g
      rw [AddSubgroup.mem_bot, sub_eq_zero] at this
      exact this
    rw [h, Submodule.mem_bot] at this
    rw [this]; exact AddSubgroup.zero_mem _
  · intro h
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact AddSubgroup.mem_bot.1 (h x (AddSubgroup.mem_top _) fun g => by
      rw [hx g, sub_self]; exact AddSubgroup.zero_mem _)

/-- `H⁰ = 0` for `X ⊗ Y` along `s` when `X` has none and `s` acts trivially on `Y`. -/
theorem h0Zero_tprod_left [FiniteDimensional k Y] (ρ₁ : Representation k G X)
    (ρ₂ : Representation k G Y) (s : H →* G) (h₁ : H0Zero (ρ₁.comp s))
    (h₂ : ∀ h, ρ₂ (s h) = 1) : H0Zero ((ρ₁.tprod ρ₂).comp s) := by
  rw [← invariants_eq_bot_iff]
  have := tprod_invariants_eq_bot_left (ρ₁.comp s) (ρ₂.comp s) (MonoidHom.id H) h₁ h₂
  exact this

/-- `H⁰ = 0` for `X ⊗ Y` along `s` when `Y` has none and `s` acts trivially on `X`. -/
theorem h0Zero_tprod_right [FiniteDimensional k X] (ρ₁ : Representation k G X)
    (ρ₂ : Representation k G Y) (s : H →* G) (h₁ : ∀ h, ρ₁ (s h) = 1)
    (h₂ : H0Zero (ρ₂.comp s)) : H0Zero ((ρ₁.tprod ρ₂).comp s) := by
  rw [← invariants_eq_bot_iff]
  exact tprod_invariants_eq_bot_right (ρ₁.comp s) (ρ₂.comp s) (MonoidHom.id H) h₁ h₂

end Fix

/-! ### The socle assertion, case by case -/

section Cover

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} {V₁ V₂ V₃ : Type}
  [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
  [AddCommGroup V₃] [Module (ZMod p) V₃]
  {ρ₁ : Representation (ZMod p) cp.Cover V₁} {ρ₂ : Representation (ZMod p) cp.Cover V₂}
  {ρ₃ : Representation (ZMod p) cp.Cover V₃}

/-- A type of degree at most two over the factors `js` is trivial on every factor outside `js`
occurring in neither of its two positions: given a factor `k`, if every factor in `js` that
could be used is different from `k`, the factor `k` acts trivially on the subquotient. -/
theorem fix_of_deg {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    {ρ : Representation (ZMod p) cp.Cover W} {js : List cp.ι} {S J : Submodule (ZMod p) W}
    (hS : Inv (fun g => ρ g) S) (hd : Cited.OccursDeg2Fp cp js ρ S J) :
    ∃ l : List cp.ι, l.length ≤ 2 ∧ (∀ i ∈ l, i ∈ js) ∧
      ∀ k, k ∉ l → ∀ a, ∀ x ∈ S, ρ (sgl cp k a) x - x ∈ J := by
  rcases hd with htriv | ⟨i, hi, b, X, iX, mX, ρX, hX, N'', P'', -, hiso⟩ |
    ⟨i, hi, i', hi', b, b', X, Y, iX, mX, iY, mY, ρX, ρY, hX, hY, N'', P'', -, hiso⟩
  · exact ⟨[], by simp, by simp, fun k _ a x hx => htriv _ x hx⟩
  · obtain ⟨eX, heX⟩ := natAct_of hX
    refine ⟨[i], by simp, by simpa using hi, fun k hk a => fix_of_sqIso hS hiso fun y _ => ?_⟩
    have hik : i ≠ k := fun h => hk (by simp [h])
    rw [(depOn_of heX).single_ne hik a, one_apply_eq_self, sub_self]
    exact Submodule.zero_mem _
  · obtain ⟨eX, heX⟩ := natAct_of hX
    obtain ⟨eY, heY⟩ := natAct_of hY
    refine ⟨[i, i'], by simp, by simp [hi, hi'], fun k hk a =>
      fix_of_sqIso hS hiso fun y _ => ?_⟩
    have hik : i ≠ k := fun h => hk (by simp [h])
    have hik' : i' ≠ k := fun h => hk (by simp [h])
    rw [Representation.tprod_apply, (depOn_of heX).single_ne hik a,
      (depOn_of heY).single_ne hik' a, Module.End.one_eq_id, Module.End.one_eq_id,
      TensorProduct.map_id, LinearMap.id_apply, sub_self]
    exact Submodule.zero_mem _

/-- **The socle assertion for three distinct factors** (`tensor:insertion-support`, partition
`1 + 1 + 1`): `J(T) = 0`, and no nonzero simple submodule of `T` occurs in degree at most two,
since such a type is trivial on one of the three factors (`fix_of_deg`), which has no fixed
vectors in `T` (`fp_h0Zero_single`). -/
theorem fp_socle_distinct (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {j₁ j₂ j₃ : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j₁ b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j₂ b₂ ρ₂) (h₃ : Cited.IsNatFp cp j₃ b₃ ρ₃)
    (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have d₁ := depOn_of he₁
  have d₂ := depOn_of he₂
  have d₃ := depOn_of he₃
  have hJ := pairingSub_eq_bot_of_distinct hcp hst he₁ he₂ he₃ h₁₂ h₁₃ h₂₃
  intro hd
  obtain ⟨l, hl, hljs, hfix⟩ := fix_of_deg hs.invN hd
  -- one of the three factors is missing from `l`
  have hex : ∃ m : Fin 3, ![j₁, j₂, j₃] m ∉ l := by
    by_contra h
    push Not at h
    have hsub : ({j₁, j₂, j₃} : Finset cp.ι) ⊆ l.toFinset := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simpa using h 0
      · simpa using h 1
      · simpa using h 2
    have h3 : ({j₁, j₂, j₃} : Finset cp.ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]),
        Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    have := List.toFinset_card_le l
    omega
  obtain ⟨m, hm⟩ := hex
  -- the factor `k` has no fixed vectors in `T`
  have hT0 : H0Zero ((cubeRep ρ₁ ρ₂ ρ₃).comp (sgl cp (![j₁, j₂, j₃] m))) := by
    fin_cases m
    · show H0Zero ((cubeRep ρ₁ ρ₂ ρ₃).comp (sgl cp j₁))
      exact h0Zero_tprod_left ρ₁ (ρ₂.tprod ρ₃) (sgl cp j₁) (fp_h0Zero_single hcp hst he₁)
        fun a => by
          rw [Representation.tprod_apply, d₂.single_ne h₁₂.symm a, d₃.single_ne h₁₃.symm a,
            Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id]; rfl
    · show H0Zero ((cubeRep ρ₁ ρ₂ ρ₃).comp (sgl cp j₂))
      exact h0Zero_tprod_right ρ₁ (ρ₂.tprod ρ₃) (sgl cp j₂) (fun a => d₁.single_ne h₁₂ a)
        (h0Zero_tprod_left ρ₂ ρ₃ (sgl cp j₂) (fp_h0Zero_single hcp hst he₂)
          fun a => d₃.single_ne h₂₃.symm a)
    · show H0Zero ((cubeRep ρ₁ ρ₂ ρ₃).comp (sgl cp j₃))
      exact h0Zero_tprod_right ρ₁ (ρ₂.tprod ρ₃) (sgl cp j₃) (fun a => d₁.single_ne h₁₃ a)
        (h0Zero_tprod_right ρ₂ ρ₃ (sgl cp j₃) (fun a => d₂.single_ne h₂₃ a)
          (fp_h0Zero_single hcp hst he₃))
  apply hne
  rw [hJ] at hs hfix ⊢
  refine le_antisymm (fun x hx => ?_) hs.le
  have h0 := hT0 x (AddSubgroup.mem_top _) fun a => by
    have := hfix _ hm a x hx
    rw [Submodule.mem_bot] at this
    rw [MonoidHom.comp_apply, this]
    exact AddSubgroup.zero_mem _
  rw [AddSubgroup.mem_bot] at h0
  rw [h0]
  exact Submodule.zero_mem _

/-- **The socle assertion, third position on its own factor**: `j₁ = j₂ = j ≠ k = j₃`,
`T = (V₁ ⊗ V₂) ⊗ V₃`, `J(T) = (V₁ ⊗ V₂)^G ⊗ V₃` (as in `W9Cubic.detect_three`); this is
`W9Cubic.soc_not_deg2`. -/
theorem socle_three (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {js : List cp.ι} (hjs : ∀ i ∈ js, i = j ∨ i = k) {b₁ b₂ b₃ : Bool}
    (h₁ : Cited.IsNatFp cp j b₁ ρ₁) (h₂ : Cited.IsNatFp cp j b₂ ρ₂)
    (h₃ : Cited.IsNatFp cp k b₃ ρ₃) (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp js (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have d₁ := depOn_of he₁
  have d₂ := depOn_of he₂
  have f₃ := fp_h0Zero_single hcp hst he₃
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (sgl cp k) (fun a => d₂.single_ne hjk a) f₃
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (sgl cp k) (fun a => d₁.single_ne hjk a) f₃
  set e := TensorProduct.assoc (ZMod p) V₁ V₂ V₃
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ = jSub (ρ₁.tprod ρ₂) e := by
    rw [pairingSub_eq_sup, hB₁, hB₂, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, bot_sup_eq]
    rw [LinearMap.range_comp]
    rfl
  have he : ∀ x t, e (TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ x) t) =
      cubeRep ρ₁ ρ₂ ρ₃ x (e t) := by
    intro x t
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]
  rw [hJ] at hs hne ⊢
  exact soc_not_deg2 e he hcp hst hjk hjs (depOn_tprod d₁ d₂) h₃ (sb_pair hcp hst h₁ h₂) hs hne

/-- **The socle assertion, second position on its own factor**: `j₁ = j₃ = j ≠ k = j₂`,
`T ≅ (V₁ ⊗ V₃) ⊗ V₂` (as in `W9Cubic.detect_two`). -/
theorem socle_two (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {js : List cp.ι} (hjs : ∀ i ∈ js, i = j ∨ i = k) {b₁ b₂ b₃ : Bool}
    (h₁ : Cited.IsNatFp cp j b₁ ρ₁) (h₂ : Cited.IsNatFp cp k b₂ ρ₂)
    (h₃ : Cited.IsNatFp cp j b₃ ρ₃) (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp js (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have d₁ := depOn_of he₁
  have d₃ := depOn_of he₃
  have f₂ := fp_h0Zero_single hcp hst he₂
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (sgl cp k) f₂ (fun a => d₃.single_ne hjk a)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (sgl cp k) (fun a => d₁.single_ne hjk a) f₂
  set e := (TensorProduct.assoc (ZMod p) V₁ V₃ V₂).trans
    (LinearEquiv.lTensor V₁ (TensorProduct.comm (ZMod p) V₃ V₂))
  have hκ : (kappa₂ : _ →ₗ[ZMod p] V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) = e.toLinearMap :=
    TensorProduct.ext_threefold fun a b c => by simp [kappa₂, e]
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ = jSub (ρ₁.tprod ρ₃) e := by
    rw [pairingSub_eq_sup, hB₁, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, sup_bot_eq, bot_sup_eq]
    rw [LinearMap.range_comp, hκ]
    rfl
  have he : ∀ x t, e (TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ x) t) =
      cubeRep ρ₁ ρ₂ ρ₃ x (e t) := by
    intro x t
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]
  rw [hJ] at hs hne ⊢
  exact soc_not_deg2 e he hcp hst hjk hjs (depOn_tprod d₁ d₃) h₂ (sb_pair hcp hst h₁ h₃) hs hne

/-- **The socle assertion, first position on its own factor**: `j₂ = j₃ = j ≠ k = j₁`,
`T ≅ (V₂ ⊗ V₃) ⊗ V₁` (as in `W9Cubic.detect_one`). -/
theorem socle_one (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {js : List cp.ι} (hjs : ∀ i ∈ js, i = j ∨ i = k) {b₁ b₂ b₃ : Bool}
    (h₁ : Cited.IsNatFp cp k b₁ ρ₁) (h₂ : Cited.IsNatFp cp j b₂ ρ₂)
    (h₃ : Cited.IsNatFp cp j b₃ ρ₃) (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp js (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have d₂ := depOn_of he₂
  have d₃ := depOn_of he₃
  have f₁ := fp_h0Zero_single hcp hst he₁
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (sgl cp k) f₁ (fun a => d₃.single_ne hjk a)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (sgl cp k) f₁ (fun a => d₂.single_ne hjk a)
  set e := TensorProduct.comm (ZMod p) (V₂ ⊗[ZMod p] V₃) V₁
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ = jSub (ρ₂.tprod ρ₃) e := by
    rw [pairingSub_eq_sup, hB₂, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.rTensor_zero, LinearMap.comp_zero, LinearMap.range_zero, sup_bot_eq]
    rw [← LinearMap.comm_comp_rTensor_comp_comm_eq, LinearMap.range_comp,
      LinearEquiv.range_comp]
    rfl
  have he : ∀ x t, e (TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ x) t) =
      cubeRep ρ₁ ρ₂ ρ₃ x (e t) := by
    intro x t
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]
  rw [hJ] at hs hne ⊢
  exact soc_not_deg2 e he hcp hst hjk hjs (depOn_tprod d₂ d₃) h₁ (sb_pair hcp hst h₂ h₃) hs hne

/-- **The socle assertion for the partition `2 + 1`** (`tensor:insertion-support`): two positions on
one factor, the third on another. -/
theorem fp_socle_two_one (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {j₁ j₂ j₃ : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j₁ b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j₂ b₂ ρ₂) (h₃ : Cited.IsNatFp cp j₃ b₃ ρ₃)
    (hj : ¬(j₂ = j₁ ∧ j₃ = j₁)) (hj₂ : j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃)
    (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  rcases hj₂ with h | h | h
  · subst h
    exact socle_three hcp hst (fun h' => hj ⟨rfl, h'.symm⟩) (by simp) h₁ h₂ h₃ S hs hne
  · subst h
    exact socle_two hcp hst (fun h' => hj ⟨h'.symm, rfl⟩) (by simp) h₁ h₂ h₃ S hs hne
  · subst h
    exact socle_one hcp hst (fun h' => hj ⟨h', h'⟩) (by simp) h₁ h₂ h₃ S hs hne

/-- **The socle assertion, three positions on one factor** (`tensor:insertion-support` with the
prime-field descent of `tensor:insertion-support`). -/
theorem fp_socle_one (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {j : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j b₂ ρ₂) (h₃ : Cited.IsNatFp cp j b₃ ρ₃)
    (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp [j, j, j] (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) :=
  socle_oneFactor hcp hst h₁ h₂ h₃ S hs hne

/-- **The socle assertion of `tensor:insertion-support` (ii) over `F_p` for the cover**
(`tensor:insertion-support`): no nonzero simple submodule `S/J(T)` of `T/J(T)` occurs in
degree at most two over the factors of the three positions. -/
theorem fp_socle (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {j₁ j₂ j₃ : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j₁ b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j₂ b₂ ρ₂) (h₃ : Cited.IsNatFp cp j₃ b₃ ρ₃)
    (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  by_cases hj : j₂ = j₁ ∧ j₃ = j₁
  · obtain ⟨rfl, rfl⟩ := hj
    exact fp_socle_one hcp hst h₁ h₂ h₃ S hs hne
  by_cases hj₂ : j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃
  · exact fp_socle_two_one hcp hst h₁ h₂ h₃ hj hj₂ S hs hne
  push Not at hj₂
  exact fp_socle_distinct hcp hst h₁ h₂ h₃ hj₂.1 hj₂.2.1 hj₂.2.2 S hs hne

/-- **`tensor:insertion-support` (ii) over `F_p` for the cover of an explicit central product**
(`tensor:insertion-support`: "If every composition factor of a `D`-submodule `P ≤ T` occurs in degree at
most two, then `P ≤ J(T)`", in the prime-field form of `tensor:insertion-support`). Let `cp` be a valid
explicit central product of classical groups in the stable range in characteristic `p`, and let
`V₁, V₂, V₃` be prime-field representations of its cover `∏ G_i`, each the natural or dual module
of a factor `j_r` through an additive isomorphism (`Cited.IsNatFp`). If every nonzero simple
subquotient of an invariant subspace `P` of `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` occurs in degree at most
two over the factors `j₁, j₂, j₃` (`Cited.OccursDeg2Fp`), then `P` lies in the prime-field pairing
submodule `J(T)` (`pairingSub`, `tensor:pairing-submodule`). Proved from the socle assertion `fp_socle`
by `le_of_socle`. -/
theorem fp_insertion (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {j₁ j₂ j₃ : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j₁ b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j₂ b₂ ρ₂) (h₃ : Cited.IsNatFp cp j₃ b₃ ρ₃)
    (P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hP : ∀ g, ∀ x ∈ P, cubeRep ρ₁ ρ₂ ρ₃ g x ∈ P)
    (hocc : ∀ N Q, N ≤ P → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N Q →
      Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) N Q) :
    P ≤ pairingSub ρ₁ ρ₂ ρ₃ := by
  obtain ⟨e₁, -⟩ := natAct_of h₁
  obtain ⟨e₂, -⟩ := natAct_of h₂
  obtain ⟨e₃, -⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  refine le_of_socle (A := fun g => cubeRep ρ₁ ρ₂ ρ₃ g)
    (fun N Q => Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) N Q)
    (fun N Q N' Q' hs hs' hiso hd => deg_of_sqIso hs hs' hiso hd)
    (fun g x hx => pairingSub_invariant ρ₁ ρ₂ ρ₃ g hx)
    (fun S hs hne => fp_socle hcp hst h₁ h₂ h₃ S hs hne) hP
    (fun N Q hN hs hne => hocc N Q hN ((isq_iff _ _ _).2 ⟨hs, hne⟩))

end Cover

end GroupIso.W19KerR
