import GroupIso.Classical.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Symplectic step of `family:odd-whole-hom`: basic tools

Helpers for `odd_whole_hom_symplectic` (`family:odd-whole-hom`).

* `h1Zero_of_equiv`: `H^1 = 0` transports along a group isomorphism and an equivariant additive
  isomorphism of modules.
* `h1Zero_of_central_neg`: a central element acting by `-1` kills `H^1` when `2` is invertible
  (used for the basic modules `V^{[r]}`, `(V^{[r]})^*` of `Sp`, on which `-1 ∈ Sp` acts by `-1`).
* `exists_sympl_change`: a nondegenerate alternating Gram matrix `J` on `K^n` is congruent to the
  standard form `J0 m = [[0, 1], [-1, 0]]` on `K^{m ⊕ m}`, `n = 2m` (a symplectic basis). The
  existence of a hyperbolic basis is `exists_hyp_family`, copied with its proof from
  `GroupIso.Classical.exists_hyp_family` (`Classical/Pairing.lean`), which cannot be imported here
  (`Pairing.lean` imports `OddChar.lean`).
-/

namespace GroupIso.Classical.P6Sym

open GroupIso.Classical Matrix

/-! ## Cohomological tools -/

/-- Transport of `H^1 = 0` along a group isomorphism `φ : G ≃* G'` and an additive isomorphism
`e : W ≃+ W'` with `e (g x) = φ(g) e(x)`. -/
theorem h1Zero_of_equiv {k k' G G' W W' : Type*} [CommRing k] [CommRing k'] [Group G] [Group G']
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k' W']
    (ρ : Representation k G W) (ρ' : Representation k' G' W') (φ : G ≃* G') (e : W ≃+ W')
    (he : ∀ g x, e (ρ g x) = ρ' (φ g) (e x)) (h : H1Zero ρ') : H1Zero ρ := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  obtain ⟨b, hb⟩ := h (fun g' => e (c (φ.symm g'))) fun g' h' => by
    simp only [map_mul, hc _ _, map_add, he, MulEquiv.apply_symm_apply]
  refine ⟨e.symm b, fun g => e.injective ?_⟩
  rw [map_sub, he, e.apply_symm_apply]
  have := hb (φ g)
  simpa using this

/-- A central element acting by `-1` kills `H^1` when `2` is invertible: comparing the cocycle
identity at `z g = g z` gives `2 c(g) = c(z) - g c(z)`, so `c` is the coboundary of
`-c(z)/2`. -/
theorem h1Zero_of_central_neg {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) (h2 : (2 : k) ≠ 0) (z : G) (hz : ∀ g, z * g = g * z)
    (hzρ : ∀ x, ρ z x = -x) : H1Zero ρ := by
  rw [h1Zero_iff]
  intro c hc
  refine ⟨-(2 : k)⁻¹ • c z, fun g => ?_⟩
  have h1 := hc z g
  rw [hz g, hc g z, hzρ] at h1
  have key : (2 : k) • c g = c z - ρ g (c z) := by
    linear_combination (norm := module) h1
  rw [map_smul]
  calc c g = (2 : k)⁻¹ • ((2 : k) • c g) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [key]; module

/-! ## The standard symplectic form -/

section Standard

variable {K : Type*} [Field K]

/-- The standard alternating Gram matrix `[[0, 1], [-1, 0]]` on `K^{m ⊕ m}`. -/
def J0 (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := fromBlocks 0 1 (-1) 0

/-- The Gram matrix of a symplectic family indexed by `Fin m × Bool` (copied from
`GroupIso.Classical.hypGram`). -/
def hypGram {m : ℕ} (p q : Fin m × Bool) : K :=
  if p.1 = q.1 ∧ p.2 ≠ q.2 then (if p.2 then -1 else 1) else 0

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Hyperbolic families exist in every nondegenerate subspace of an alternating form. Copied, with
its proof, from `GroupIso.Classical.exists_hyp_family` (`Classical/Pairing.lean`), which imports
`OddChar.lean`. -/
theorem exists_hyp_family [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x, B x x = 0) :
    ∀ (W : Submodule K V), (∀ w ∈ W, (∀ u ∈ W, B w u = 0) → w = 0) →
    ∃ (m : ℕ) (v : Fin m × Bool → V), Submodule.span K (Set.range v) = W ∧
      ∀ p q, B (v p) (v q) = hypGram p q := by
  have hskew : ∀ x y, B x y = - B y x := by
    intro x y
    have := hB (x + y)
    simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at this
    linear_combination this
  intro W
  induction h : Module.finrank K W using Nat.strong_induction_on generalizing W with
  | _ N ih =>
  intro hW
  by_cases hbot : W = ⊥
  · refine ⟨0, fun p => p.1.elim0, ?_, fun p => p.1.elim0⟩
    rw [hbot, Submodule.span_eq_bot]
    rintro _ ⟨p, rfl⟩
    exact p.1.elim0
  obtain ⟨e, heW, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have : ∃ f' ∈ W, B e f' ≠ 0 := by
    by_contra hcon
    exact he0 (hW e heW fun u hu => by
      by_contra h
      exact hcon ⟨u, hu, h⟩)
  obtain ⟨f', hf'W, hef'⟩ := this
  set f := (B e f')⁻¹ • f' with hf
  have hfW : f ∈ W := W.smul_mem _ hf'W
  have hef : B e f = 1 := by simp [hf, hef']
  have hfe : B f e = -1 := by rw [hskew, hef]
  set W' : Submodule K V := W ⊓ LinearMap.ker (B e) ⊓ LinearMap.ker (B f) with hW'
  have memW' : ∀ w, w ∈ W' ↔ w ∈ W ∧ B e w = 0 ∧ B f w = 0 := by
    intro w; simp [hW', and_assoc]
  have hlt : W' < W := by
    refine lt_of_le_of_ne (fun w hw => ((memW' w).1 hw).1) fun hEq => ?_
    have : e ∈ W' := hEq ▸ heW
    have := ((memW' e).1 this).2.2
    rw [hfe] at this
    exact one_ne_zero (neg_eq_zero.1 this)
  have hW'nd : ∀ w ∈ W', (∀ u ∈ W', B w u = 0) → w = 0 := by
    intro w hw hu
    obtain ⟨hwW, hew, hfw⟩ := (memW' w).1 hw
    refine hW w hwW fun u huW => ?_
    set u' := u - B e u • f + B f u • e with hu'
    have hu'W' : u' ∈ W' := by
      refine (memW' _).2 ⟨?_, ?_, ?_⟩
      · exact W.add_mem (W.sub_mem huW (W.smul_mem _ hfW)) (W.smul_mem _ heW)
      · simp [hu', hef, hB]
      · simp [hu', hfe, hB]
    have h1 := hu u' hu'W'
    have hwe : B w e = 0 := by rw [hskew, hew, neg_zero]
    have hwf : B w f = 0 := by rw [hskew, hfw, neg_zero]
    simp only [hu', map_add, map_sub, map_smul, hwe, hwf, smul_eq_mul, mul_zero, sub_zero,
      add_zero] at h1
    exact h1
  obtain ⟨m, v, hspan, hgram⟩ :=
    ih _ (h ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' rfl hW'nd
  have hvW' : ∀ p, v p ∈ W' := fun p => hspan ▸ Submodule.subset_span ⟨p, rfl⟩
  let v' : Fin (m + 1) × Bool → V := fun p =>
    Fin.cases (if p.2 then f else e) (fun j => v (j, p.2)) p.1
  have hv'0 : ∀ b : Bool, v' (0, b) = if b then f else e := fun b => rfl
  have hv's : ∀ (j : Fin m) (b : Bool), v' (j.succ, b) = v (j, b) := fun _ _ => rfl
  refine ⟨m + 1, v', ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, b⟩, rfl⟩
      cases i using Fin.cases with
      | zero => cases b <;> simp [hv'0, heW, hfW]
      | succ j => rw [hv's]; exact ((memW' _).1 (hvW' (j, b))).1
    · intro u huW
      have hsub : W' ≤ Submodule.span K (Set.range v') := by
        rw [← hspan, Submodule.span_le]
        rintro _ ⟨⟨j, b⟩, rfl⟩
        exact Submodule.subset_span ⟨(j.succ, b), rfl⟩
      have he' : e ∈ Submodule.span K (Set.range v') := Submodule.subset_span ⟨(0, false), rfl⟩
      have hf'' : f ∈ Submodule.span K (Set.range v') := Submodule.subset_span ⟨(0, true), rfl⟩
      set u' := u - B e u • f + B f u • e with hu'
      have hu'W' : u' ∈ W' := by
        refine (memW' _).2 ⟨?_, ?_, ?_⟩
        · exact W.add_mem (W.sub_mem huW (W.smul_mem _ hfW)) (W.smul_mem _ heW)
        · simp [hu', hef, hB]
        · simp [hu', hfe, hB]
      have : u = u' + B e u • f - B f u • e := by rw [hu']; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (hsub hu'W') (Submodule.smul_mem _ _ hf''))
        (Submodule.smul_mem _ _ he')
  · have hev : ∀ p, B e (v p) = 0 := fun p => ((memW' _).1 (hvW' p)).2.1
    have hfv : ∀ p, B f (v p) = 0 := fun p => ((memW' _).1 (hvW' p)).2.2
    have hve : ∀ p, B (v p) e = 0 := fun p => by rw [hskew, hev, neg_zero]
    have hvf : ∀ p, B (v p) f = 0 := fun p => by rw [hskew, hfv, neg_zero]
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => cases b <;> cases c <;> simp [hv'0, hypGram, hB, hef, hfe]
      | succ j => cases b <;> simp [hv'0, hv's, hypGram, hev, hfv, (Fin.succ_ne_zero j).symm]
    | succ i =>
      cases j using Fin.cases with
      | zero => cases c <;> simp [hv'0, hv's, hypGram, hve, hvf, Fin.succ_ne_zero i]
      | succ j =>
        rw [hv's, hv's, hgram]
        simp [hypGram, Fin.succ_inj]

/-- The identification `m ⊕ m ≃ m × Bool` (`inl i ↦ (i, false)`, `inr i ↦ (i, true)`). -/
def sumBool (m : ℕ) : (Fin m ⊕ Fin m) ≃ (Fin m × Bool) where
  toFun := Sum.elim (fun i => (i, false)) (fun i => (i, true))
  invFun q := if q.2 then Sum.inr q.1 else Sum.inl q.1
  left_inv a := by cases a <;> simp
  right_inv q := by obtain ⟨i, b⟩ := q; cases b <;> simp

/-- **Symplectic bases** (the Siegel parabolic of `family:odd-whole-hom` is written in a symplectic
basis). A nondegenerate alternating Gram matrix `J` on `K^n` is congruent to `J0 m`, `n = 2m`: there are
mutually inverse `Q : K^{m ⊕ m} → K^n` and `Q'` with `Qᵀ J Q = J0 m`. -/
theorem exists_sympl_change {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J)
    (hJd : ∀ i, J i i = 0) (hJu : IsUnit J.det) :
    ∃ (m : ℕ) (Q : Matrix (Fin n) (Fin m ⊕ Fin m) K) (Q' : Matrix (Fin m ⊕ Fin m) (Fin n) K),
      2 * m = n ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * J * Q = J0 m := by
  classical
  set B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K := Matrix.toLinearMap₂' K J with hBdef
  have hBapp : ∀ x y, B x y = x ⬝ᵥ J.mulVec y := fun x y => Matrix.toLinearMap₂'_apply' _ _ _
  have hJs : ∀ i j, J j i = - J i j := fun i j => by
    have := congrFun (congrFun hJ i) j
    simpa [Matrix.transpose_apply] using this
  have halt : ∀ x, B x x = 0 := by
    intro x
    rw [hBapp]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have key : ∀ i j : Fin n, x i * (J i j * x j) =
        (if i < j then x i * (J i j * x j) else 0) - (if j < i then x j * (J j i * x i) else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.2 h.le]
      · simp [hJd]
      · simp [h, not_lt.2 h.le, hJs i j]; ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then x j * (J j i * x i) else 0), sub_self]
  have hnd : ∀ w ∈ (⊤ : Submodule K (Fin n → K)), (∀ u ∈ (⊤ : Submodule K (Fin n → K)),
      B w u = 0) → w = 0 := by
    intro w _ hw
    have hv : w ᵥ* J = 0 := by
      funext i
      have := hw (Pi.single i 1) trivial
      rw [hBapp, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
      exact this
    have hinj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).2 hJu)
    exact hinj (show w ᵥ* J = 0 ᵥ* J by rw [hv, Matrix.zero_vecMul])
  obtain ⟨m, v, hspan, hgram⟩ := exists_hyp_family B halt ⊤ hnd
  have hsgpt : ∀ j i : Fin m × Bool, hypGram j (i.1, !i.2) =
      if j = i then (if i.2 then (-1 : K) else 1) else 0 := by
    rintro ⟨j, b⟩ ⟨i, c⟩
    by_cases hji : j = i
    · subst hji; cases b <;> cases c <;> simp [hypGram]
    · simp [hypGram, hji]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun w => B w (v (i.1, !i.2))) hg
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hgram, hsgpt, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, map_zero, LinearMap.zero_apply] at this
    obtain ⟨i₁, i₂⟩ := i
    cases i₂ <;> simpa using this
  let bs := Module.Basis.mk hli (by rw [hspan])
  have hbs : ⇑bs = v := Module.Basis.coe_mk _ _
  have hcard := Module.finrank_eq_card_basis bs
  rw [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  set σ := sumBool m
  refine ⟨m, Matrix.of fun r a => bs (σ a) r, Matrix.of fun a r => bs.repr (Pi.single r 1) (σ a),
    by omega, ?_, ?_, ?_⟩
  · ext r s
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    rw [σ.sum_comp (fun q => bs q r * bs.repr (Pi.single s 1) q)]
    have := congrFun (bs.sum_repr (Pi.single s 1)) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp_rw [mul_comm (bs _ r)]
    rw [this, Pi.single_apply]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    have hsum : ∑ r, bs.repr (Pi.single r 1) (σ a) * bs (σ b) r =
        bs.repr (∑ r, bs (σ b) r • Pi.single r 1) (σ a) := by
      simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    have hv : ∀ w : Fin n → K, ∑ r, w r • Pi.single r (1 : K) = w := fun w => by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, hv, bs.repr_self, Finsupp.single_apply]
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_right hab, ite_eq_right fun h => hab (σ.injective h).symm]
  · ext a b
    have : ((Matrix.of fun r a => bs (σ a) r : Matrix (Fin n) (Fin m ⊕ Fin m) K)ᵀ * J *
        (Matrix.of fun r a => bs (σ a) r : Matrix (Fin n) (Fin m ⊕ Fin m) K)) a b =
        B (bs (σ a)) (bs (σ b)) := by
      rw [hBapp, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.of_apply]
    rw [this, hbs, hgram]
    have hl : ∀ i, σ (Sum.inl i) = (i, false) := fun _ => rfl
    have hr : ∀ i, σ (Sum.inr i) = (i, true) := fun _ => rfl
    cases a with
    | inl i => cases b with
      | inl j => simp [hl, hypGram, J0]
      | inr j => simp [hl, hr, hypGram, J0, Matrix.one_apply]
    | inr i => cases b with
      | inl j =>
        simp only [hl, hr, hypGram, J0, fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
      | inr j => simp [hr, hypGram, J0]

end Standard

end GroupIso.Classical.P6Sym
