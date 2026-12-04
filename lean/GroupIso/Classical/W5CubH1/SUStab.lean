import GroupIso.Classical.Basic
import Mathlib.GroupTheory.PGroup

/-!
# The odd-index parabolic of a special unitary group in characteristic two (wave 5, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_quot_trivChar` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W5CubH1`. For a nondegenerate `σ`-Hermitian form `h(u, v) = σ(u)ᵀ H v` on `K^n`, `K`
finite of characteristic two, and a maximal totally isotropic subspace `W`, the stabilizer
`suStab σ H W` of `W` in `SU(σ, H)` has odd index (`suStab_index_odd`).

Deviation (equivalent): the paper uses Witt's extension theorem [Taylor92, Thm 7.4] and the
number of maximal isotropic subspaces, a product of factors `2^{fj} + 1` (`tensor:su-cubic-cohomology`).
Here no citation and no count is needed. The subgroup `R = radSub σ H W` of `g ∈ SU(σ, H)` with
`(g - 1)V ⊆ W` and `(g - 1)W^⊥ = 0` (the center of the unipotent radical) has exponent two, so it
is a `2`-group; it contains the unitary transvections `t_a(x) = x + h(a, x) a`, `a ∈ W`
(`tvecGL`). A coset `g · suStab` fixed by `R` gives a totally isotropic `W' = gW` of the same
dimension stable under every `t_a`, `a ∈ W`; then each `a ∈ W` lies in `W'` or in `W'^⊥`, so
`W ≤ W'` or `W ⊥ W'`, and maximality gives `W' = W` (`eq_of_tvec_stable`). Hence `R` has exactly
one fixed coset, and the index is odd (`IsPGroup.card_modEq_card_fixedPoints`). No cited axiom.
-/

namespace GroupIso.W5CubH1

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {n : ℕ}

/-! ## The Hermitian form -/

section Herm

variable (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- The `σ`-sesquilinear form `h(u, v) = σ(u)ᵀ H v`. -/
def herm (u v : Fin n → K) : K := (fun i => σ (u i)) ⬝ᵥ H *ᵥ v

variable {σ H}

theorem herm_add_left (u u' v : Fin n → K) : herm σ H (u + u') v = herm σ H u v + herm σ H u' v := by
  unfold herm
  rw [show (fun i => σ ((u + u') i)) = (fun i => σ (u i)) + fun i => σ (u' i) from
    funext fun i => by simp, add_dotProduct]

theorem herm_smul_left (c : K) (u v : Fin n → K) : herm σ H (c • u) v = σ c * herm σ H u v := by
  unfold herm
  rw [show (fun i => σ ((c • u) i)) = σ c • fun i => σ (u i) from funext fun i => by simp,
    smul_dotProduct, smul_eq_mul]

theorem herm_add_right (u v v' : Fin n → K) : herm σ H u (v + v') = herm σ H u v + herm σ H u v' := by
  unfold herm
  rw [mulVec_add, dotProduct_add]

theorem herm_smul_right (c : K) (u v : Fin n → K) : herm σ H u (c • v) = c * herm σ H u v := by
  unfold herm
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem herm_zero_left (v : Fin n → K) : herm σ H 0 v = 0 := by simp [herm]

theorem herm_zero_right (u : Fin n → K) : herm σ H u 0 = 0 := by simp [herm]

theorem herm_neg_left (u v : Fin n → K) : herm σ H (-u) v = -herm σ H u v := by
  rw [← neg_one_smul K u, herm_smul_left, map_neg, map_one, neg_one_mul]

theorem herm_sub_left (u u' v : Fin n → K) : herm σ H (u - u') v = herm σ H u v - herm σ H u' v := by
  rw [sub_eq_add_neg, herm_add_left, herm_neg_left, ← sub_eq_add_neg]

/-- Hermitian symmetry `h(u, v) = σ(h(v, u))`. -/
theorem herm_symm (hσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H) (u v : Fin n → K) :
    herm σ H u v = σ (herm σ H v u) := by
  have hH' : ∀ i j, σ (H j i) = H i j := fun i j => by
    have := congrFun (congrFun hH i) j
    simpa using this
  simp only [herm, dotProduct, mulVec, map_sum, map_mul, hσ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hH']
  ring

/-- Elements of `U(σ, H)` preserve `h`. -/
theorem herm_mulVec_of_mem {g : GL (Fin n) K} (hg : g ∈ uG σ H) (u v : Fin n → K) :
    herm σ H ((g : Matrix (Fin n) (Fin n) K) *ᵥ u) ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      herm σ H u v := by
  have hg' : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H := hg
  have e : (fun i => σ (((g : Matrix (Fin n) (Fin n) K) *ᵥ u) i)) =
      (g : Matrix (Fin n) (Fin n) K).map σ *ᵥ fun i => σ (u i) := funext fun i =>
    RingHom.map_mulVec (σ : K →+* K) _ u i
  have e2 : ∀ (M N : Matrix (Fin n) (Fin n) K) (x y : Fin n → K),
      (M *ᵥ x) ⬝ᵥ N *ᵥ y = x ⬝ᵥ (Mᵀ * N) *ᵥ y := fun M N x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  unfold herm
  rw [e, mulVec_mulVec, e2, ← Matrix.mul_assoc, hg']

/-- A matrix preserving `h` lies in `U(σ, H)`. -/
theorem mem_uG_of_herm (g : GL (Fin n) K)
    (h : ∀ u v, herm σ H ((g : Matrix (Fin n) (Fin n) K) *ᵥ u)
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = herm σ H u v) : g ∈ uG σ H := by
  classical
  change ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simp only [herm, mulVec_single_one] at this
  rw [show (fun l => σ ((Pi.single i (1 : K) : Fin n → K) l)) = Pi.single i 1 from
    funext fun l => by by_cases h : l = i <;> simp [h]] at this
  rw [single_one_dotProduct] at this
  have e3 : H i j = H.col j i := rfl
  rw [e3, ← this]
  simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  exact Finset.sum_comm

end Herm

/-! ## Totally isotropic subspaces and their stabilizers -/

section Iso

variable (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- `W` is totally isotropic for `h`. -/
def IsTotIso (W : Submodule K (Fin n → K)) : Prop := ∀ u ∈ W, ∀ v ∈ W, herm σ H u v = 0

/-- `W` is a maximal totally isotropic subspace (`tensor:su-cubic-cohomology`: "a maximal isotropic
subspace"). -/
def IsMaxTotIso (W : Submodule K (Fin n → K)) : Prop :=
  IsTotIso σ H W ∧ ∀ W' : Submodule K (Fin n → K), W ≤ W' → IsTotIso σ H W' → W' = W

/-- The stabilizer of `W` in `SU(σ, H)`: for `W` maximal totally isotropic, the parabolic `P` of
`tensor:su-cubic-cohomology`. -/
def suStab (W : Submodule K (Fin n → K)) : Subgroup (suG σ H) where
  carrier := {g | ∀ v, v ∈ W ↔ ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W}
  one_mem' v := by simp
  mul_mem' {g h} hg hh v := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec] at *
    rw [hh v, hg]
  inv_mem' {g} hg v := by
    simp only [Set.mem_ofPred_eq] at *
    set Gi := (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have e : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ (Gi *ᵥ v) = v := by
      simp [Gi, Matrix.mulVec_mulVec]
    rw [hg (Gi *ᵥ v), e]

/-- Maximal totally isotropic subspaces exist. -/
theorem exists_maxTotIso : ∃ W, IsMaxTotIso σ H W := by
  classical
  have hP : ∃ d, ∃ U : Submodule K (Fin n → K), IsTotIso σ H U ∧ Module.finrank K U = d :=
    ⟨0, ⊥, fun u hu v _ => by rw [(Submodule.mem_bot K).1 hu, herm_zero_left], finrank_bot K _⟩
  have hb : ∀ d, (∃ U : Submodule K (Fin n → K), IsTotIso σ H U ∧ Module.finrank K U = d) →
      d ≤ n :=
    fun d ⟨U, _, hU⟩ => hU ▸ (Submodule.finrank_le U).trans (by simp)
  set d := Nat.findGreatest (fun d => ∃ U : Submodule K (Fin n → K), IsTotIso σ H U ∧
    Module.finrank K U = d) n
  obtain ⟨d₀, hd₀⟩ := hP
  have hd : ∃ U : Submodule K (Fin n → K), IsTotIso σ H U ∧ Module.finrank K U = d :=
    Nat.findGreatest_spec (P := fun d => ∃ U : Submodule K (Fin n → K), IsTotIso σ H U ∧
      Module.finrank K U = d) (hb d₀ hd₀) hd₀
  obtain ⟨U, hU, hUd⟩ := hd
  refine ⟨U, hU, fun U' hle hU' => ?_⟩
  have : Module.finrank K U' ≤ d := Nat.le_findGreatest (hb _ ⟨U', hU', rfl⟩) ⟨U', hU', rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hle (hUd ▸ this)).symm

end Iso

/-! ## Unitary transvections -/

section Tvec

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

variable (σ H) in
/-- The matrix of `t_a(x) = x + h(a, x) a`. -/
def tvec (a : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 + vecMulVec a (vecMul (fun i => σ (a i)) H)

theorem tvec_mulVec (a x : Fin n → K) : tvec σ H a *ᵥ x = x + herm σ H a x • a := by
  rw [tvec, add_mulVec, one_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec, op_smul_eq_smul]
  rfl

theorem tvec_mul_self [CharP K 2] {a : Fin n → K} (ha : herm σ H a a = 0) :
    tvec σ H a * tvec σ H a = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, tvec_mulVec, tvec_mulVec,
    herm_add_right, herm_smul_right, ha, mul_zero, add_zero, one_mulVec, add_assoc, ← add_smul,
    CharTwo.add_self_eq_zero, zero_smul, add_zero]

variable (σ H) in
/-- `t_a` as an element of `GL(n, K)` (an involution) for isotropic `a`. -/
def tvecGL [CharP K 2] (a : Fin n → K) (ha : herm σ H a a = 0) : GL (Fin n) K :=
  ⟨tvec σ H a, tvec σ H a, tvec_mul_self ha, tvec_mul_self ha⟩

theorem tvecGL_mem [CharP K 2] (hσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H) {a : Fin n → K}
    (ha : herm σ H a a = 0) : tvecGL σ H a ha ∈ suG σ H := by
  refine ⟨mem_uG_of_herm _ fun u v => ?_, ?_⟩
  · change herm σ H (tvec σ H a *ᵥ u) (tvec σ H a *ᵥ v) = _
    rw [tvec_mulVec, tvec_mulVec, herm_add_left, herm_add_right, herm_add_right,
      herm_smul_left, herm_smul_left, herm_smul_right, herm_smul_right, ha,
      herm_symm hσ hH u a]
    have : herm σ H a v * σ (herm σ H a u) + σ (herm σ H a u) * herm σ H a v = 0 := by
      rw [mul_comm, CharTwo.add_self_eq_zero]
    linear_combination this
  · change Matrix.GeneralLinearGroup.det (tvecGL σ H a ha) = 1
    have hsq : (Matrix.GeneralLinearGroup.det (tvecGL σ H a ha)) ^ 2 = 1 := by
      rw [sq, ← map_mul]
      have : tvecGL σ H a ha * tvecGL σ H a ha = 1 := Units.ext (tvec_mul_self ha)
      rw [this, map_one]
    have h2 : ((Matrix.GeneralLinearGroup.det (tvecGL σ H a ha) : K) - 1) ^ 2 = 0 := by
      have := congrArg (fun u : Kˣ => (u : K)) hsq
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
      have e : ((Matrix.GeneralLinearGroup.det (tvecGL σ H a ha) : K) - 1) ^ 2 =
          (Matrix.GeneralLinearGroup.det (tvecGL σ H a ha) : K) ^ 2 - 1 -
            2 * ((Matrix.GeneralLinearGroup.det (tvecGL σ H a ha) : K) - 1) := by ring
      rw [e, this, CharTwo.two_eq_zero]
      ring
    exact Units.ext (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))

end Tvec

/-! ## The key lemma: `W` is the only maximal totally isotropic subspace stable under its
transvections -/

section Key

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

/-- A submodule contained in the union of two submodules is contained in one of them. -/
theorem le_or_le_of_subset_union {W A B : Submodule K (Fin n → K)}
    (h : ∀ a ∈ W, a ∈ A ∨ a ∈ B) : W ≤ A ∨ W ≤ B := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, haW, haA⟩, ⟨b, hbW, hbB⟩⟩ := And.intro (Set.not_subset.1 hc.1) (Set.not_subset.1 hc.2)
  have haB : a ∈ B := (h a haW).resolve_left haA
  have hbA : b ∈ A := (h b hbW).resolve_right hbB
  rcases h (a + b) (W.add_mem haW hbW) with hab | hab
  · exact haA (by simpa using A.sub_mem hab hbA)
  · exact hbB (by simpa using B.sub_mem hab haB)

/-- **Key lemma.** Let `W` be maximal totally isotropic and `W'` totally isotropic of the same
dimension, stable under `t_a` for every `a ∈ W`. Then `W' = W`. -/
theorem eq_of_tvec_stable (hσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H)
    {W W' : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) (hW' : IsTotIso σ H W')
    (hdim : Module.finrank K W' = Module.finrank K W)
    (hst : ∀ a ∈ W, ∀ x ∈ W', x + herm σ H a x • a ∈ W') : W' = W := by
  -- the `h`-orthogonal of `W'` (on the left)
  let B : Submodule K (Fin n → K) :=
    { carrier := {a | ∀ x ∈ W', herm σ H a x = 0}
      add_mem' := fun ha hb x hx => by rw [herm_add_left, ha x hx, hb x hx, add_zero]
      zero_mem' := fun x _ => herm_zero_left x
      smul_mem' := fun c a ha x hx => by
        change herm σ H (c • a) x = 0
        rw [herm_smul_left, ha x hx, mul_zero] }
  have hsplit : ∀ a ∈ W, a ∈ W' ∨ a ∈ B := by
    intro a ha
    by_cases hB : ∀ x ∈ W', herm σ H a x = 0
    · exact Or.inr hB
    · push Not at hB
      obtain ⟨x, hx, hne⟩ := hB
      left
      have h1 : herm σ H a x • a ∈ W' := by
        simpa using W'.sub_mem (hst a ha x hx) hx
      simpa [smul_smul, inv_mul_cancel₀ hne] using W'.smul_mem (herm σ H a x)⁻¹ h1
  rcases le_or_le_of_subset_union hsplit with hle | hle
  · exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm
  · -- `W ⊔ W'` is totally isotropic
    have hiso : IsTotIso σ H (W ⊔ W') := by
      intro u hu v hv
      obtain ⟨w₁, hw₁, x₁, hx₁, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨w₂, hw₂, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hv
      rw [herm_add_left, herm_add_right, herm_add_right, hW.1 w₁ hw₁ w₂ hw₂, hle hw₁ x₂ hx₂,
        hW' x₁ hx₁ x₂ hx₂, herm_symm hσ hH x₁ w₂, hle hw₂ x₁ hx₁, map_zero]
      ring
    have := hW.2 _ le_sup_left hiso
    have hle' : W' ≤ W := this ▸ le_sup_right
    exact Submodule.eq_of_le_of_finrank_eq hle' hdim

end Key

/-! ## The odd index -/

section Index

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

variable (σ H) in
/-- The center of the unipotent radical of the stabilizer of `W`: the `g ∈ SU(σ, H)` with
`(g - 1)V ⊆ W` and `(g - 1)W^⊥ = 0`. -/
def radSub (W : Submodule K (Fin n → K)) : Subgroup (suG σ H) where
  carrier := {g | (∀ v, ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v - v ∈ W) ∧
    ∀ v, (∀ w ∈ W, herm σ H w v = 0) → ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v = v}
  one_mem' := ⟨fun v => by simp, fun v _ => by simp⟩
  mul_mem' {g h} hg hh := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
      have := W.add_mem (hg.1 (((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v)) (hh.1 v)
      rwa [sub_add_sub_cancel] at this
    · simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [hh.2 v hv, hg.2 v hv]
  inv_mem' {g} hg := by
    set Gi := (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have e : ∀ v, ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ (Gi *ᵥ v) = v := fun v => by
      simp [Gi, Matrix.mulVec_mulVec]
    have e' : ∀ v, Gi *ᵥ (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) = v := fun v => by
      simp [Gi, Matrix.mulVec_mulVec]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · have := W.neg_mem (hg.1 (Gi *ᵥ v))
      rw [e, neg_sub] at this
      exact this
    · change Gi *ᵥ v = v
      conv_lhs => rw [← hg.2 v hv]
      exact e' v

theorem radSub_le_suStab {W : Submodule K (Fin n → K)} : radSub σ H W ≤ suStab σ H W := by
  intro g hg v
  constructor
  · intro hv
    simpa using W.add_mem (hg.1 v) hv
  · intro hv
    simpa using W.sub_mem hv (hg.1 v)

/-- Elements of `R` are involutions: `(g - 1)² = 0` since `(g - 1)V ⊆ W ⊆ W^⊥`. -/
theorem radSub_mul_self [CharP K 2] {W : Submodule K (Fin n → K)} (hW : IsTotIso σ H W)
    (g : radSub σ H W) : g * g = 1 := by
  have hg := g.2
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  set M := (((g : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hw : M *ᵥ (M *ᵥ v - v) = M *ᵥ v - v :=
    hg.2 _ fun w hw => hW w hw _ (hg.1 v)
  change (M * M) *ᵥ v = (1 : Matrix (Fin n) (Fin n) K) *ᵥ v
  rw [← Matrix.mulVec_mulVec, one_mulVec]
  rw [mulVec_sub, sub_eq_iff_eq_add] at hw
  have h2 : (2 : K) • (M *ᵥ v - v) = 0 := by rw [CharTwo.two_eq_zero, zero_smul]
  rw [two_smul] at h2
  rw [hw]
  calc M *ᵥ v - v + M *ᵥ v = (M *ᵥ v - v + (M *ᵥ v - v)) + v := by abel
    _ = v := by rw [h2, zero_add]

theorem radSub_isPGroup [CharP K 2] {W : Submodule K (Fin n → K)} (hW : IsTotIso σ H W) :
    IsPGroup 2 (radSub σ H W) := fun g => ⟨1, by rw [pow_one, sq]; exact radSub_mul_self hW g⟩

theorem tvecGL_mem_radSub [CharP K 2] (hσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H)
    {W : Submodule K (Fin n → K)} (hW : IsTotIso σ H W) {a : Fin n → K} (haW : a ∈ W) :
    (⟨tvecGL σ H a (hW a haW a haW), tvecGL_mem hσ hH _⟩ : suG σ H) ∈ radSub σ H W := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · change tvec σ H a *ᵥ v - v ∈ W
    rw [tvec_mulVec, add_sub_cancel_left]
    exact W.smul_mem _ haW
  · change tvec σ H a *ᵥ v = v
    rw [tvec_mulVec, hv a haW, zero_smul, add_zero]

/-- **Odd index of the parabolic** (`tensor:su-cubic-cohomology`): the stabilizer in `SU(σ, H)` of a
maximal totally isotropic subspace has odd index. -/
theorem suStab_index_odd [Fintype K] [CharP K 2] (hσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H)
    {W : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) : Odd (suStab σ H W).index := by
  classical
  set P := suStab σ H W
  set R := radSub σ H W
  have hR := radSub_isPGroup (σ := σ) (H := H) hW.1
  have hmod := hR.card_modEq_card_fixedPoints (suG σ H ⧸ P)
  -- the only fixed coset is the trivial one
  have hfix : ∀ g : suG σ H, (∀ r : R, (r : suG σ H) • (g : suG σ H ⧸ P) = g) → g ∈ P := by
    intro g hg
    have hconj : ∀ r ∈ R, g⁻¹ * r * g ∈ P := fun r hr => by
      have := hg ⟨r⁻¹, R.inv_mem hr⟩
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at this
      simpa [mul_assoc] using this
    set G := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set Gi := (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have e : ∀ v, G *ᵥ (Gi *ᵥ v) = v := fun v => by simp [G, Gi, Matrix.mulVec_mulVec]
    have e' : ∀ v, Gi *ᵥ (G *ᵥ v) = v := fun v => by simp [G, Gi, Matrix.mulVec_mulVec]
    have hinj : Function.Injective (Matrix.toLin' G) := fun v w h => by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
      rw [← e' v, ← e' w, h]
    set W' := W.map (Matrix.toLin' G)
    have hW' : IsTotIso σ H W' := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      simp only [Matrix.toLin'_apply]
      rw [herm_mulVec_of_mem (g : suG σ H).2.1]
      exact hW.1 u hu v hv
    have hdim : Module.finrank K W' = Module.finrank K W :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj W)).symm
    have hst : ∀ a ∈ W, ∀ x ∈ W', x + herm σ H a x • a ∈ W' := by
      rintro a ha _ ⟨w, hw, rfl⟩
      have hP := hconj _ (tvecGL_mem_radSub hσ hH hW.1 ha)
      have h1 := (hP w).1 hw
      refine ⟨_, h1, ?_⟩
      simp only [Matrix.toLin'_apply, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [e]
      change tvec σ H a *ᵥ (G *ᵥ w) = _
      rw [tvec_mulVec]
    have hEq := eq_of_tvec_stable hσ hH hW hW' hdim hst
    intro v
    constructor
    · intro hv
      rw [← hEq]
      exact ⟨v, hv, rfl⟩
    · intro hv
      rw [← hEq] at hv
      obtain ⟨w, hw, hwv⟩ := hv
      rw [hinj hwv] at hw
      exact hw
  have hcard : Nat.card (MulAction.fixedPoints R (suG σ H ⧸ P)) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨((1 : suG σ H) : suG σ H ⧸ P), fun r => ?_⟩, fun y => ?_⟩
    · change (r : suG σ H) • ((1 : suG σ H) : suG σ H ⧸ P) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one]
      exact P.inv_mem (radSub_le_suStab r.2)
    · obtain ⟨y, hy⟩ := y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have hgP := hfix g fun r => hy r
      apply Subtype.ext
      change (g : suG σ H ⧸ P) = ((1 : suG σ H) : suG σ H ⧸ P)
      rw [QuotientGroup.eq, mul_one]
      exact P.inv_mem hgP
  rw [hcard] at hmod
  rw [Subgroup.index, Nat.odd_iff]
  exact hmod

/-- The index of the parabolic is a unit in `K`. -/
theorem suStab_index_ne_zero [Fintype K] [CharP K 2] (hσ : ∀ x, σ (σ x) = x)
    (hH : (H.map σ)ᵀ = H) {W : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) :
    ((suStab σ H W).index : K) ≠ 0 := by
  obtain ⟨k, hk⟩ := suStab_index_odd hσ hH hW
  rw [hk]
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  exact one_ne_zero

end Index

end GroupIso.W5CubH1
