import GroupIso.Classical.OddWhole.Sym.Core

/-!
# From `Sp(J0)` to `Sp(J)`: the factor statement for symplectic factors

Helpers for `odd_whole_hom_symplectic` (`family:odd-whole-hom`). The paper works in a symplectic basis
and with the module `V ⊗ V` up to duals and twists; here the Lean module `clPairRep` of `Sp(J)` on
`Mat(n, K)` is identified with `pairRep` of `Sp(J0)`:

* `twistDualHom_sp`: on `Sp(J)` the dual `(g^{[r]})^{-t}` is `J^{[a]} g^{[a]} (J^{[a]})⁻¹` with
  `a = r mod [K : F_p]`, so every basic module is a twist `V^{[a]}`, `a < [K : F_p]`, up to an
  explicit isomorphism (`V ≅ V^*` for `Sp`);
* `clPairRep_h1_of_untwisted`: hence `H^1` of `V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}` vanishes when that of
  `V^{[a]} ⊗ V^{[b]}` does;
* `spEquiv`: a symplectic basis (`exists_sympl_change`) conjugates `Sp(J)` to `Sp(J0)`, and
  `clPairRep_untwisted_h1` transports `sp0_pairRep_h1`;
* `natRep_sp_h1`: the basic modules themselves, on which `-1 ∈ Sp(J)` acts by `-1`.
-/

namespace GroupIso.Classical.P6Sym

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ}

omit [Fintype K] in
/-- `2 ≠ 0` in odd characteristic. -/
theorem two_ne_zero_of_odd (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

/-! ## The basic modules -/

omit [Fintype K] in
/-- `-1 ∈ Sp(J)`. -/
theorem neg_one_mem_spG (J : Matrix (Fin n) (Fin n) K) : (-1 : GL (Fin n) K) ∈ spG J := by
  change (((-1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J *
    ((-1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J
  simp

omit [Fintype K] in
/-- Every basic factor action sends `-1` to `-1`. -/
theorem twistDualHom_neg_one (r : ℕ) (d : Bool) :
    ((twistDualHom p n r d (-1) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = -1 := by
  have hneg : ((-1 : Matrix (Fin n) (Fin n) K)).map (iterateFrobenius K p r) = -1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.neg_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  cases d
  · rw [twistDualHom_false_coe, Units.val_neg, Units.val_one, hneg]
  · rw [twistDualHom_true_coe, inv_neg_one, Units.val_neg, Units.val_one, hneg,
      Matrix.transpose_neg, Matrix.transpose_one]

omit [Fintype K] in
/-- **The basic modules** `V^{[r]}`, `(V^{[r]})^*` of `Sp(J)` have no first cohomology in odd
characteristic: the central element `-1 ∈ Sp(J)` acts by `-1` (`h1Zero_of_central_neg`). -/
theorem natRep_sp_h1 (hp2 : p ≠ 2) (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) :
    H1Zero (matRep (Cited.clBasicHom p (ClForm.symplectic J) r d)) := by
  refine h1Zero_of_central_neg _ (two_ne_zero_of_odd (K := K) p hp2)
    ⟨-1, neg_one_mem_spG J⟩ (fun g => Subtype.ext ?_) fun v => ?_
  · change (-1 : GL (Fin n) K) * g = g * -1
    rw [neg_one_mul, mul_neg_one]
  · rw [matRep_apply]
    change ((twistDualHom p n r d (-1) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v = -v
    rw [twistDualHom_neg_one, Matrix.neg_mulVec, Matrix.one_mulVec]

/-! ## Duals and twists of the natural module of `Sp(J)` -/

omit [Fintype K] hp [CharP K p] in
theorem mem_spG_iff (J : Matrix (Fin n) (Fin n) K) (g : GL (Fin n) K) :
    g ∈ spG J ↔ (g : Matrix (Fin n) (Fin n) K)ᵀ * J * (g : Matrix (Fin n) (Fin n) K) = J := by
  change ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * _ = J ↔ _
  rw [show (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g from Matrix.map_id' _]

omit [Fintype K] in
theorem twistHom_coe (a : ℕ) (g : GL (Fin n) K) :
    ((twistHom p n a g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p a) :=
  twistDualHom_false_coe p n a g

omit [Fintype K] hp [CharP K p] in
/-- On `Sp(J)` the contragredient is conjugation by `J`: `g^{-t} = J g J⁻¹`. -/
theorem dualHom_sp {J : Matrix (Fin n) (Fin n) K} (Jg : GL (Fin n) K)
    (hJg : (Jg : Matrix (Fin n) (Fin n) K) = J) {g : GL (Fin n) K} (hg : g ∈ spG J) :
    dualHom n g = Jg * g * Jg⁻¹ := by
  rw [mem_spG_iff] at hg
  apply Units.ext
  change (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ =
    (Jg : Matrix (Fin n) (Fin n) K) * g * ((Jg⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hinv : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * (g : Matrix (Fin n) (Fin n) K)ᵀ
      = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have key : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * J =
      J * (g : Matrix (Fin n) (Fin n) K) := by
    conv_lhs => rw [← hg]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  calc ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * (Jg : Matrix (Fin n) (Fin n) K) *
          ((Jg⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    _ = _ := by rw [hJg, key, ← hJg]

omit [Fintype K] in
/-- Frobenius twists commute with the contragredient. -/
theorem dualHom_twistHom (a : ℕ) (g : GL (Fin n) K) :
    dualHom n (twistHom p n a g) = twistHom p n a (dualHom n g) := by
  apply Units.ext
  change ((((twistHom p n a g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ =
    ((twistHom p n a (dualHom n g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  rw [← map_inv, twistHom_coe, twistHom_coe]
  change _ = ((((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ).map _
  rw [Matrix.transpose_map]

/-- Twist exponents only matter modulo `[K : F_p]`. -/
theorem twistHom_mod (r : ℕ) :
    twistHom (K := K) p n (r % Nat.log p (Fintype.card K)) = twistHom p n r := by
  ext g i j
  rw [twistHom_coe, twistHom_coe]
  simp only [Matrix.map_apply, iterateFrobenius_mod]

/-- **Every basic module of `Sp(J)` is a twist, up to conjugation**: with `a = r mod [K : F_p]`,
`(g^{[r]})^{(-t)^d} = N g^{[a]} N⁻¹` for `g ∈ Sp(J)`, where `N = J^{[a]}` if `d` (the dual) and
`N = 1` otherwise. -/
theorem twistDualHom_sp {J : Matrix (Fin n) (Fin n) K} (Jg : GL (Fin n) K)
    (hJg : (Jg : Matrix (Fin n) (Fin n) K) = J) (r : ℕ) (d : Bool) {g : GL (Fin n) K}
    (hg : g ∈ spG J) :
    twistDualHom p n r d g =
      (if d then twistHom p n (r % Nat.log p (Fintype.card K)) Jg else 1) *
        twistHom p n (r % Nat.log p (Fintype.card K)) g *
        (if d then twistHom p n (r % Nat.log p (Fintype.card K)) Jg else 1)⁻¹ := by
  rw [twistHom_mod]
  cases d
  · simp [twistDualHom]
  · simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply]
    rw [dualHom_twistHom, dualHom_sp Jg hJg hg, map_mul, map_mul, map_inv]

/-- **Reduction to `V^{[a]} ⊗ V^{[b]}`** (`V ≅ V^*` for `Sp`): `H^1` of
`V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}` vanishes if that of `V^{[a]} ⊗ V^{[b]}` does, `a = r₁ mod e`,
`b = r₂ mod e`, `e = [K : F_p]`. The isomorphism is `X ↦ N₁⁻¹ X N₂^{-t}` (`twistDualHom_sp`). -/
theorem clPairRep_h1_of_untwisted {J : Matrix (Fin n) (Fin n) K} (hJu : IsUnit J.det)
    (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool)
    (h : H1Zero (Cited.clPairRep p (ClForm.symplectic J) (r₁ % Nat.log p (Fintype.card K)) false
      (r₂ % Nat.log p (Fintype.card K)) false)) :
    H1Zero (Cited.clPairRep p (ClForm.symplectic J) r₁ d₁ r₂ d₂) := by
  set e := Nat.log p (Fintype.card K)
  let Jg : GL (Fin n) K := ((Matrix.isUnit_iff_isUnit_det J).2 hJu).unit
  have hJg : (Jg : Matrix (Fin n) (Fin n) K) = J := rfl
  set N₁ : GL (Fin n) K := if d₁ then twistHom p n (r₁ % e) Jg else 1 with hN₁
  set N₂ : GL (Fin n) K := if d₂ then twistHom p n (r₂ % e) Jg else 1 with hN₂
  let E : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => ((N₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((N₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      invFun := fun Y => (N₁ : Matrix (Fin n) (Fin n) K) * Y * (N₂ : Matrix (Fin n) (Fin n) K)ᵀ
      left_inv := fun X => by
        simp only [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.transpose_one, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.transpose_one, Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine h1Zero_of_equiv _ _ (MulEquiv.refl _) E (fun g X => ?_) h
  have h₁ : twistDualHom p n r₁ d₁ g = N₁ * twistHom p n (r₁ % e) g * N₁⁻¹ :=
    twistDualHom_sp p Jg hJg r₁ d₁ g.2
  have h₂ : twistDualHom p n r₂ d₂ g = N₂ * twistHom p n (r₂ % e) g * N₂⁻¹ :=
    twistDualHom_sp p Jg hJg r₂ d₂ g.2
  have e1 : ((N₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (N₁ : Matrix (Fin n) (Fin n) K) =
      1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e2 : (N₂ : Matrix (Fin n) (Fin n) K)ᵀ * ((N₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
      1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  change ((N₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (((twistDualHom p n r₁ d₁ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((twistDualHom p n r₂ d₂ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) *
      ((N₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
    ((twistHom p n (r₁ % e) g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (((N₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        ((N₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) *
      ((twistHom p n (r₂ % e) g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
  rw [h₁, h₂]
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e2, Matrix.mul_one, ← Matrix.mul_assoc ((N₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K),
    e1, Matrix.one_mul]

/-! ## A symplectic basis -/

section Basis

variable {m : ℕ} (J : Matrix (Fin n) (Fin n) K) (Q : Matrix (Fin n) (Ix m) K)
  (Q' : Matrix (Ix m) (Fin n) K) (hQQ' : Q * Q' = 1) (hQ'Q : Q' * Q = 1) (hQJ : Qᵀ * J * Q = J0 m)

omit [Fintype K] hp [CharP K p] in
include hQQ' in
theorem conj_mul' (A B : Matrix (Fin n) (Fin n) K) :
    Q' * A * Q * (Q' * B * Q) = Q' * (A * B) * Q := by
  calc Q' * A * Q * (Q' * B * Q) = Q' * A * (Q * Q') * B * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit [Fintype K] hp [CharP K p] in
include hQ'Q in
theorem conj_mul (A B : Matrix (Ix m) (Ix m) K) :
    Q * A * Q' * (Q * B * Q') = Q * (A * B) * Q' := by
  calc Q * A * Q' * (Q * B * Q') = Q * A * (Q' * Q) * B * Q' := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ'Q, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Conjugation by a symplectic basis, `Sp(J) ≅ Sp(J0)`, `g ↦ Q⁻¹ g Q`. -/
noncomputable def spEquiv : spG J ≃* sp0 (K := K) m where
  toFun g := ⟨⟨Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q,
      Q' * (((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q,
      by rw [conj_mul' Q Q' hQQ', ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one,
        hQ'Q],
      by rw [conj_mul' Q Q' hQQ', ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
        hQ'Q]⟩, by
    change (Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q)ᵀ * J0 m * (Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q)
      = J0 m
    have hg := (mem_spG_iff J (g : GL (Fin n) K)).1 g.2
    rw [← hQJ]
    calc (Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q)ᵀ * (Qᵀ * J * Q) *
          (Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q)
        = Qᵀ * (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * ((Q * Q')ᵀ * J * (Q * Q')) *
            ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * J * Q := by
          rw [hQQ', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hg, Matrix.mul_assoc]⟩
  invFun h := ⟨⟨Q * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * Q',
      Q * (((h : GL (Ix m) K)⁻¹ : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * Q',
      by rw [conj_mul Q Q' hQ'Q, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one,
        hQQ'],
      by rw [conj_mul Q Q' hQ'Q, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
        hQQ']⟩, by
    rw [mem_spG_iff]
    change (Q * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * Q')ᵀ * J * (Q * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * Q') = J
    have hh : ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)ᵀ * J0 m * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) = J0 m := h.2
    have hJ : Q'ᵀ * J0 m * Q' = J := by
      rw [← hQJ]
      calc Q'ᵀ * (Qᵀ * J * Q) * Q' = (Q * Q')ᵀ * J * (Q * Q') := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = J := by rw [hQQ', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    calc (Q * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * Q')ᵀ * J * (Q * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * Q')
        = Q'ᵀ * (((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)ᵀ * (Qᵀ * J * Q) * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)) * Q' := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J := by rw [hQJ, hh, hJ]⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    change Q * (Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q) * Q' = ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    simp only [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
    rw [Matrix.mul_assoc, hQQ', Matrix.mul_one]
  right_inv h := by
    apply Subtype.ext
    apply Units.ext
    change Q' * (Q * ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) * Q') * Q = ((h : GL (Ix m) K) : Matrix (Ix m) (Ix m) K)
    simp only [← Matrix.mul_assoc, hQ'Q, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQ'Q, Matrix.mul_one]
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change Q' * (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) * Q =
      Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q * (Q' * ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q)
    rw [conj_mul' Q Q' hQQ']

omit [Fintype K] hp [CharP K p] in
theorem spEquiv_coe (g : spG J) :
    (((spEquiv J Q Q' hQQ' hQ'Q hQJ g : sp0 (K := K) m) : GL (Ix m) K) : Matrix (Ix m) (Ix m) K) =
      Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q := rfl

end Basis

/-- **`V^{[a]} ⊗ V^{[b]}` for `Sp(J)`**: transport `sp0_pairRep_h1` along a symplectic basis
(`exists_sympl_change`, `spEquiv`) and `X ↦ Q⁻¹^{[a]} X (Q⁻¹^{[b]})ᵀ`. -/
theorem clPairRep_untwisted_h1 (hp2 : p ≠ 2) (J : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.symplectic J).Valid) (hn : 20 ≤ n) (hgl : FiniteGLH1 p K) {a b : ℕ}
    (ha : a < Nat.log p (Fintype.card K)) (hb : b < Nat.log p (Fintype.card K)) :
    H1Zero (Cited.clPairRep p (ClForm.symplectic J) a false b false) := by
  obtain ⟨hJt, hJd, hJu⟩ := hV
  obtain ⟨m, Q, Q', hmn, hQQ', hQ'Q, hQJ⟩ := exists_sympl_change J hJt hJd hJu
  set fa := iterateFrobenius K p a
  set fb := iterateFrobenius K p b
  have hid : ∀ (f : K →+* K), Q.map f * Q'.map f = 1 := fun f => by
    rw [← Matrix.map_mul, hQQ', Matrix.map_one _ (map_zero f) (map_one f)]
  have hid' : ∀ (f : K →+* K), Q'.map f * Q.map f = 1 := fun f => by
    rw [← Matrix.map_mul, hQ'Q, Matrix.map_one _ (map_zero f) (map_one f)]
  let E : Matrix (Fin n) (Fin n) K ≃+ Matrix (Ix m) (Ix m) K :=
    { toFun := fun X => Q'.map fa * X * (Q'.map fb)ᵀ
      invFun := fun Y => Q.map fa * Y * (Q.map fb)ᵀ
      left_inv := fun X => by
        simp only [← Matrix.mul_assoc, hid, Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hid, Matrix.transpose_one, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [← Matrix.mul_assoc, hid', Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hid', Matrix.transpose_one, Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine h1Zero_of_equiv _ _ (spEquiv J Q Q' hQQ' hQ'Q hQJ) E (fun g X => ?_)
    (sp0_pairRep_h1 p m hp2 (by omega) hgl ha hb)
  change Q'.map fa * (((twistDualHom p n a false g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
      ((twistDualHom p n b false g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) * (Q'.map fb)ᵀ =
    (Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q).map fa * (Q'.map fa * X * (Q'.map fb)ᵀ) *
      ((Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q).map fb)ᵀ
  rw [twistDualHom_false_coe, twistDualHom_false_coe]
  simp only [Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q.map fa) (Q'.map fa), hid, Matrix.one_mul]
  rw [← Matrix.mul_assoc ((Q'.map fb)ᵀ) ((Q.map fb)ᵀ), ← Matrix.transpose_mul (Q.map fb), hid,
    Matrix.transpose_one, Matrix.one_mul]

end GroupIso.Classical.P6Sym
