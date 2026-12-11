import GroupIso.Classical.Pairing.Base
import GroupIso.Cited.Structural.SteinbergLectures
import GroupIso.ThreeTensor.Alg3.W11Ax.Semisimple
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Actual submodules for the pure cube of `SL_n(K)` in characteristic `p > 3`

`cubic_witness_linear`: for `D = SL_n(K)` (`n ≥ 64`) over a finite field `K` of characteristic
`p > 3`, and a cubic product `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` of three twisted natural modules, or
of three twisted dual modules, whose exponents are congruent modulo `e = [K : F_p]`, every simple
subquotient `N/P` of `T` is isomorphic to an actual simple submodule `Q ≤ T`. In particular the
conclusion of `Cited.steinberg_cubic_witness_eqTwist` holds in this case without the hypothesis
`¬OccursDeg2` and without highest-weight theory.

This is the case `p > 3` of the type-`A` pure cube in `cubic:detection` ("For `p > 3`, its
symmetric, standard-isotypic, and alternating summands ...", the position idempotents; here all
three summands decompose further into simple submodules). Proof:

* the three slot representations are one representation `g ↦ φ(g)`, `φ(g) = g^{[r]}` or
  `(g^{[r]})^{-t}` (`twistDualHom_eq_of_modEq`), and `φ` maps `SL_n(K)` onto
  `SL_n(K)` (`det_phi`, `exists_phi_eq`);
* in the tensor basis the cube of `h` acts by `h ⊗ₖ h ⊗ₖ h` (`basisT_equivariant`);
* the tensor cube of `SL_n(K)` is semisimple (`cube_isCompl`, `Semisimple.lean`);
* in a semisimple module every simple subquotient is isomorphic to a simple submodule, all of whose
  simple subquotients are isomorphic to it (`witness_of_compl`).
-/

namespace GroupIso.W11Ax

open GroupIso.Classical Matrix
open scoped TensorProduct Kronecker

/-! ## Semisimple modules -/

section Generic

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

/-- **In a semisimple representation every simple subquotient is a simple submodule** (`cubic:socle-witness`: the actual submodule used by the socle argument). If every invariant subspace has an
invariant complement, every simple subquotient `N/P` is isomorphic to an invariant subspace `Q`
(a complement of `P` in `N`) whose only simple subquotient is `Q/0`. -/
theorem witness_of_compl (ρ : Representation k G W)
    (hss : ∀ M : Submodule k W, (∀ g, ∀ x ∈ M, ρ g x ∈ M) →
      ∃ M' : Submodule k W, (∀ g, ∀ x ∈ M', ρ g x ∈ M') ∧ IsCompl M M')
    (N P : Submodule k W) (hs : IsSimpleSubquot ρ N P) :
    ∃ Q : Submodule k W, (∀ g, ∀ x ∈ Q, ρ g x ∈ Q) ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → SubquotIso ρ N' P' ρ N P := by
  obtain ⟨C, hC, hPC⟩ := hss P hs.invP
  set S := N ⊓ C with hS
  have hSinv : ∀ g, ∀ x ∈ S, ρ g x ∈ S := fun g x hx => ⟨hs.invN g x hx.1, hC g x hx.2⟩
  have hSP : ∀ x ∈ S, x ∈ P → x = 0 := fun x hx hxP => by
    have : x ∈ P ⊓ C := ⟨hxP, hx.2⟩
    rwa [hPC.inf_eq_bot, Submodule.mem_bot] at this
  have hNPS : N = P ⊔ S := by
    rw [hS, inf_comm, ← sup_inf_assoc_of_le C hs.le.le, hPC.sup_eq_top, top_inf_eq]
  have hiso : SubquotIso ρ S ⊥ ρ N P := by
    refine ⟨LinearMap.id, fun x hx => hx.1, fun x hx => ?_, fun y hy => ?_, fun g x _ => ?_⟩
    · simp only [LinearMap.id_apply, Submodule.mem_bot]
      exact ⟨fun h => hSP x hx h, fun h => h ▸ P.zero_mem⟩
    · rw [hNPS] at hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      refine ⟨b, hb, ?_⟩
      simp only [LinearMap.id_apply, sub_add_cancel_right]
      exact P.neg_mem ha
    · simp
  have hSsimple : ∀ X : Submodule k W, X ≤ S → (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X = ⊥ ∨ X = S := by
    intro X hXS hX
    have hPX : ∀ g, ∀ x ∈ P ⊔ X, ρ g x ∈ P ⊔ X := fun g x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hs.invP g a ha) (hX g b hb)
    rcases hs.simple (P ⊔ X) le_sup_left (sup_le hs.le.le (hXS.trans inf_le_left)) hPX with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot k).2 (hSP x (hXS hx) (h ▸ Submodule.mem_sup_right hx))
    · right
      refine le_antisymm hXS fun s hs' => ?_
      have : s ∈ P ⊔ X := h ▸ hs'.1
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 this
      have haS : a ∈ S := by
        have : a = s - b := by rw [← hab]; abel
        rw [this]
        exact S.sub_mem hs' (hXS hb)
      rw [← hab, hSP a haS ha, zero_add]
      exact hb
  have hSne : S ≠ ⊥ := by
    intro h
    apply ne_of_gt hs.le
    rw [hNPS, h, sup_bot_eq]
  have hSs : IsSimpleSubquot ρ S ⊥ :=
    ⟨bot_lt_iff_ne_bot.2 hSne, hSinv, fun g x hx => by
      rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero],
      fun X _ hXS hX => hSsimple X hXS hX⟩
  refine ⟨S, hSinv, ⟨S, ⊥, le_rfl, hSs, hiso⟩, fun N' P' hN' hs' => ?_⟩
  rcases hSsimple N' hN' hs'.invN with h | h
  · exact absurd (h ▸ hs'.le) (not_lt_bot)
  · subst h
    rcases hSsimple P' hs'.le.le hs'.invP with h' | h'
    · subst h'; exact hiso
    · exact absurd h' (ne_of_lt hs'.le)

end Generic

/-! ## The tensor basis -/

section Basis

variable {K : Type*} [Field K] {n : ℕ}

/-- The tensor basis `e_i ⊗ (e_j ⊗ e_k)` of the tensor cube, indexed by `Idx n`. -/
noncomputable def basisT (n : ℕ) (K : Type*) [Field K] :
    Module.Basis (Idx n) K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :=
  (Pi.basisFun K (Fin n)).tensorProduct ((Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n)))

/-- In the tensor basis the cube of `h` acts by `h ⊗ₖ (h ⊗ₖ h)` (`act`). -/
theorem basisT_equivariant (h : Matrix (Fin n) (Fin n) K)
    (x : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :
    (basisT n K).equivFun (TensorProduct.map (Matrix.mulVecLin h)
      (TensorProduct.map (Matrix.mulVecLin h) (Matrix.mulVecLin h)) x) =
      act h ((basisT n K).equivFun x) := by
  have hm : LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
      (Matrix.mulVecLin h) = h := by
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_toLin' h
  have hT : LinearMap.toMatrix (basisT n K) (basisT n K) (TensorProduct.map (Matrix.mulVecLin h)
      (TensorProduct.map (Matrix.mulVecLin h) (Matrix.mulVecLin h))) = h ⊗ₖ (h ⊗ₖ h) := by
    rw [basisT, TensorProduct.toMatrix_map, TensorProduct.toMatrix_map, hm]
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr (basisT n K) (basisT n K), hT]
  rfl

end Basis

/-! ## Frobenius twists and the range of a basic module -/

section Twist

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fact p.Prime] in
theorem frob_period (x : K) (k : ℕ) :
    x ^ p ^ (Nat.log p (Fintype.card K) * k) = x := by
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K p
  have hf : Nat.log p (Fintype.card K) = m := by rw [hcard, Nat.log_pow hp.one_lt]
  rw [hf]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcard, FiniteField.pow_card]

omit [Fact p.Prime] in
theorem frob_mod (x : K) (c : ℕ) :
    x ^ p ^ c = x ^ p ^ (c % Nat.log p (Fintype.card K)) := by
  conv_lhs => rw [← Nat.mod_add_div c (Nat.log p (Fintype.card K)), pow_add, mul_comm, pow_mul,
    frob_period]

/-- Frobenius twists with exponents congruent modulo `[K : F_p]` agree. -/
theorem iterateFrobenius_eq_of_modEq {a b : ℕ} (h : a ≡ b [MOD Nat.log p (Fintype.card K)]) :
    iterateFrobenius K p a = iterateFrobenius K p b := by
  ext x
  rw [iterateFrobenius_def, iterateFrobenius_def, frob_mod x a, frob_mod x b, h]

theorem twistDualHom_eq_of_modEq {a b : ℕ} (h : a ≡ b [MOD Nat.log p (Fintype.card K)])
    (d : Bool) : twistDualHom p n a d = twistDualHom (K := K) p n b d := by
  simp only [twistDualHom, twistHom, iterateFrobenius_eq_of_modEq h]

omit [Fintype K] in
theorem det_phi (r : ℕ) (d : Bool) {g : GL (Fin n) K} (hg : g ∈ slG K n) :
    ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
  have hg' : (g : Matrix (Fin n) (Fin n) K).det = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hg)
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
  have htw : ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    change ((iterateFrobenius K p r).mapMatrix (g : Matrix (Fin n) (Fin n) K)).det = 1
    rw [← RingHom.map_det, hg', map_one]
  cases d with
  | false => simpa [twistDualHom] using htw
  | true =>
    simp only [twistDualHom, ite_true, MonoidHom.comp_apply]
    change ((((twistHom p n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ.det = 1
    rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, htw, Ring.inverse_one]

omit [Fact p.Prime] in
theorem one_le_log : 1 ≤ Nat.log p (Fintype.card K) := by
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K p
  rw [hcard, Nat.log_pow hp.one_lt]
  exact m.pos

/-- The inverse Frobenius twist: `r' = e r - r` with `e = [K : F_p]`. -/
theorem frob_inverse (r : ℕ) (x : K) :
    iterateFrobenius K p r (iterateFrobenius K p (Nat.log p (Fintype.card K) * r - r) x) = x := by
  have he := one_le_log (p := p) (K := K)
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left r he), frob_period]

omit [Fintype K] in
theorem mem_slG_iff {g : GL (Fin n) K} :
    g ∈ slG K n ↔ (g : Matrix (Fin n) (Fin n) K).det = 1 := by
  rw [slG, MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply]
  rfl

/-- **A basic module maps `SL_n(K)` onto `SL_n(K)`.** -/
theorem exists_phi_eq (r : ℕ) (d : Bool) {h : Matrix (Fin n) (Fin n) K} (hh : h.det = 1) :
    ∃ g : GL (Fin n) K, g ∈ slG K n ∧
      ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = h := by
  set ψ := iterateFrobenius K p (Nat.log p (Fintype.card K) * r - r) with hψ
  have hmap : ∀ A : Matrix (Fin n) (Fin n) K, (A.map ψ).map (iterateFrobenius K p r) = A := by
    intro A
    ext i j
    simp only [Matrix.map_apply, hψ, frob_inverse]
  have hdetψ : ∀ A : Matrix (Fin n) (Fin n) K, A.det = 1 → (A.map ψ).det = 1 := fun A hA => by
    change (ψ.mapMatrix A).det = 1
    rw [← RingHom.map_det, hA, map_one]
  cases d with
  | false =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (h.map ψ) (by rw [hdetψ h hh]; exact one_ne_zero),
      mem_slG_iff.2 (hdetψ h hh), ?_⟩
    change ((h.map ψ).map (iterateFrobenius K p r)) = h
    exact hmap h
  | true =>
    have hu : IsUnit h.det := by rw [hh]; exact isUnit_one
    have hd : ((h⁻¹)ᵀ).det = 1 := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, hh, Ring.inverse_one]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (((h⁻¹)ᵀ).map ψ)
      (by rw [hdetψ _ hd]; exact one_ne_zero), mem_slG_iff.2 (hdetψ _ hd), ?_⟩
    simp only [twistDualHom, ite_true, MonoidHom.comp_apply]
    change ((((twistHom p n r (Matrix.GeneralLinearGroup.mkOfDetNeZero (((h⁻¹)ᵀ).map ψ) _))⁻¹ :
      GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = h
    rw [Matrix.coe_units_inv]
    change ((((h⁻¹)ᵀ).map ψ).map (iterateFrobenius K p r))⁻¹ᵀ = h
    rw [hmap, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv _ hu]

end Twist

/-! ## The pure cube of `SL_n(K)`, `p > 3` -/

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

theorem card_ge_five (hp : 3 < p) : 5 ≤ Fintype.card K := by
  obtain ⟨m, hpp, hcard⟩ := FiniteField.card K p
  have h4 : p ≠ 4 := fun h => by
    subst h
    exact absurd hpp (by decide)
  rw [hcard]
  calc 5 ≤ p := by omega
    _ ≤ p ^ (m : ℕ) := Nat.le_self_pow m.ne_zero p

omit [Fact p.Prime] [Fintype K] in
theorem natCast_ne_zero_of_lt {k : ℕ} (hk : 0 < k) (hp : k < p) : (k : K) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K p k).1 h
  exact absurd (Nat.le_of_dvd hk this) (not_le.2 hp)

/-- **The pure cube of `SL_n(K)` in characteristic `p > 3`** (`cubic:detection`, the case
`p > 3` of the type-`A` pure cube, with the socle argument of `cubic:socle-witness`). Let
`D = SL_n(K)` (`n ≥ 64`) over a finite field `K` of characteristic `p > 3`, as the one-factor
product `KProd K ns Fm`, and let `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of three twisted
natural modules, or of three twisted dual modules, whose exponents are congruent modulo
`[K : F_p]`. Every simple subquotient `N/P` of `T` is isomorphic to an actual submodule `Q ≤ T`
all of whose simple subquotients are isomorphic to `N/P`. -/
theorem cubic_witness_linear (hp : 3 < p) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (hd₁₂ : s₁.2.2 = s₂.2.2) (hd₁₃ : s₁.2.2 = s₃.2.2) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' → SubquotIso ρT N' P' ρT N P := by
  classical
  intro ρT N P hs
  refine witness_of_compl ρT ?_ N P hs
  intro M hM
  let D := KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.linear : ClForm K n))
  let φ : D →* GL (Fin n) K := (twistDualHom p n s₁.2.1 s₁.2.2).comp
    ((ClForm.linear : ClForm K n).derived.subtype.comp (Pi.evalMonoidHom _ 0))
  have hslot : ∀ s : Slot 1, s₁.2.1 ≡ s.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)] →
      s₁.2.2 = s.2.2 →
      sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s =
        fun g => Matrix.mulVecLin ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    intro s hr hd
    obtain ⟨i, r, d⟩ := s
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only at hr hd
    subst hd
    funext g
    apply LinearMap.ext
    intro v
    simp only [sRep, basicRep, matRep_apply, Matrix.mulVecLin_apply, φ, MonoidHom.comp_apply]
    rw [twistDualHom_eq_of_modEq hr.symm]
  have hρ : ∀ g, ρT g = TensorProduct.map (Matrix.mulVecLin ((φ g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K)) (TensorProduct.map (Matrix.mulVecLin ((φ g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) (Matrix.mulVecLin ((φ g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K))) := by
    intro g
    simp only [ρT, cubeRep, Representation.tprod_apply]
    rw [hslot s₁ (Nat.ModEq.refl _) rfl, hslot s₂ h₁₂ hd₁₂, hslot s₃ h₁₃ hd₁₃]
  set e := (basisT n K).equivFun with he_def
  have he : ∀ g x, e (ρT g x) = act ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (e x) :=
    fun g x => by rw [hρ]; exact basisT_equivariant _ x
  have hdet : ∀ g : D, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 :=
    fun g => det_phi _ _ (g 0).2
  have hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 →
      ∃ g : D, ((φ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = h := by
    intro h hh
    obtain ⟨g₀, hg₀, hφ⟩ := exists_phi_eq (p := p) s₁.2.1 s₁.2.2 hh
    exact ⟨fun _ => ⟨g₀, hg₀⟩, hφ⟩
  have hM1 : SLInv (M.map (e : _ →ₗ[K] Idx n → K)) := by
    intro h hh y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hsurj h hh
    exact ⟨ρT g x, hM g x hx, he g x⟩
  have h2 : (2 : K) ≠ 0 := by
    have := natCast_ne_zero_of_lt (K := K) (p := p) (k := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have h3 : (3 : K) ≠ 0 := by
    have := natCast_ne_zero_of_lt (K := K) (p := p) (k := 3) (by norm_num) hp
    exact_mod_cast this
  obtain ⟨M1', hM1', hc⟩ := cube_isCompl (by omega) (card_ge_five hp) h2 h3 hM1
  refine ⟨M1'.comap (e : _ →ₗ[K] Idx n → K), fun g x hx => ?_, ?_⟩
  · change e (ρT g x) ∈ M1'
    rw [he]
    exact hM1' _ (hdet g) _ hx
  · have := (Submodule.orderIsoMapComap e).symm.isCompl hc
    rwa [Submodule.orderIsoMapComap_symm_apply, Submodule.orderIsoMapComap_symm_apply,
      Submodule.comap_map_eq_of_injective e.injective] at this

end Main

end GroupIso.W11Ax
