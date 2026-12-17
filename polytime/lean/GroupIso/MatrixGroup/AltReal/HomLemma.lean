import GroupIso.MatrixGroup.AltReal.Genuine

/-!
# `app:matrix-alternating-realization`: the equivariant maps out of `U_a`

`app:matrix-alternating-realization` ("the commuting algebra is `I_{U_a} ⊗ End(M)`"). For a
presentation `ε` of `S ≅ Alt_a` on `W ≅ U_a ⊗ M` (`a ≥ 8`), every linear map `Φ : P_aug → W`
with `Φ(s y) = s Φ(y)` and `Φ(P_aug ∩ F_p 1) = 0` is `y ↦ ε(y ⊗ z)` for some `z ∈ M`
(`hom_lemma`). The proof is elementary: the cocycle of the stabiliser of the letters `0, 1` on the
constant tensors vanishes on its elements of order two (`p ≠ 2`) or three (`p ≠ 3`), so a
preimage of `Φ(e_0 - e_1)` is constant on the letters `≥ 2`; the double transposition `(0 1)(2 3)`
fixes it up to sign; and `Alt_a` is `2`-transitive.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup Matrix

variable {p : ℕ} [Fact p.Prime]

theorem permTens_const {a m : ℕ} (t : Equiv.Perm (Fin a)) {T : Tens p a m} (hT : IsConstT T) :
    permTens t 1 T = T := by
  funext j r
  simp only [permTens, one_mulVec]
  exact hT r _ _

theorem isConstT_add {a m : ℕ} {Y Z : Tens p a m} (hY : IsConstT Y) (hZ : IsConstT Z) :
    IsConstT (Y + Z) := by
  intro k j j'; simp [hY k j j', hZ k j j']

theorem isConstT_smul {a m : ℕ} (c : ℕ) {Y : Tens p a m} (hY : IsConstT Y) : IsConstT (c • Y) := by
  intro k j j'; simp [hY k j j']

section Cocycle

variable {a m : ℕ} (Y : Tens p a m)

/-- The defect `perm(t) Y - Y`. -/
def kap (t : Equiv.Perm (Fin a)) : Tens p a m := permTens t 1 Y - Y

theorem kap_mul {t t' : Equiv.Perm (Fin a)} (h' : IsConstT (kap Y t')) :
    kap Y (t * t') = kap Y t + kap Y t' := by
  have e : permTens t' 1 Y = Y + kap Y t' := by simp [kap]
  simp only [kap]
  rw [show permTens (t * t') 1 Y = permTens t 1 (permTens t' 1 Y) by rw [permTens_mul, mul_one],
    e, permTens_add, permTens_const t h']
  abel

theorem kap_pow {t : Equiv.Perm (Fin a)} (h : IsConstT (kap Y t)) (n : ℕ) :
    kap Y (t ^ n) = n • kap Y t := by
  induction n with
  | zero => simp [kap, permTens_one]
  | succ n ih =>
    rw [pow_succ, kap_mul Y h, ih, succ_nsmul]

theorem kap_eq_zero_of_pow {t : Equiv.Perm (Fin a)} (h : IsConstT (kap Y t)) {n : ℕ}
    (hn : t ^ n = 1) (hp : ((n : ℕ) : ZMod p) ≠ 0) : kap Y t = 0 := by
  have := kap_pow Y h n
  rw [hn, show kap Y 1 = 0 by simp [kap, permTens_one]] at this
  funext j r
  have h2 := congrFun (congrFun this j) r
  simp only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left hp

end Cocycle

/-- The double transposition `(i j)(k l)` squares to `1`. -/
theorem dt_sq {a : ℕ} {i j k l : Fin a} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) : (Equiv.swap i j * Equiv.swap k l) ^ 2 = 1 := by
  ext x
  simp only [pow_two, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.Perm.one_apply]
  split_ifs <;> simp_all

theorem dt_vals {a : ℕ} {i j k l : Fin a} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (_hkl : k ≠ l) :
    (Equiv.swap i j * Equiv.swap k l) i = j ∧ (Equiv.swap i j * Equiv.swap k l) j = i := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

theorem dt_vals2 {a : ℕ} {i j k l : Fin a} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    (Equiv.swap i j * Equiv.swap k l) k = l ∧ (Equiv.swap i j * Equiv.swap k l) l = k := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

theorem dt_fix {a : ℕ} {i j k l x : Fin a} (hi : x ≠ i) (hj : x ≠ j) (hk : x ≠ k) (hl : x ≠ l) :
    (Equiv.swap i j * Equiv.swap k l) x = x := by
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem cyc_vals {a : ℕ} {i j k : Fin a} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Equiv.swap i k * Equiv.swap i j) i = j ∧ (Equiv.swap i k * Equiv.swap i j) j = k ∧
    (Equiv.swap i k * Equiv.swap i j) k = i ∧
    ∀ x, x ≠ i → x ≠ j → x ≠ k → (Equiv.swap i k * Equiv.swap i j) x = x := by
  refine ⟨?_, ?_, ?_, fun x h1 h2 h3 => ?_⟩ <;>
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

theorem cyc_cube {a : ℕ} {i j k : Fin a} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Equiv.swap i k * Equiv.swap i j) ^ 3 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := cyc_vals hij hik hjk
  set c := Equiv.swap i k * Equiv.swap i j
  refine Equiv.ext fun x => ?_
  rw [pow_succ, pow_succ, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply]
  by_cases e1 : x = i
  · subst e1; rw [h1, h2, h3]
  by_cases e2 : x = j
  · subst e2; rw [h2, h3, h1]
  by_cases e3 : x = k
  · subst e3; rw [h3, h1, h2]
  rw [h4 x e1 e2 e3, h4 x e1 e2 e3, h4 x e1 e2 e3]

theorem mem_alt_swap_mul_swap {a : ℕ} {i j k l : Fin a} (hij : i ≠ j) (hkl : k ≠ l) :
    Equiv.swap i j * Equiv.swap k l ∈ alternatingGroup (Fin a) := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij,
    Equiv.Perm.sign_swap hkl]
  rfl

theorem ed_swap {a : ℕ} (j k : Fin a) : (ed k j : Fin a → ZMod p) = -ed j k := by
  funext i; simp only [ed_apply, Pi.neg_apply]; ring

/-- A sum-zero vector is a combination of the `e_k - e_L`. -/
theorem vec_decomp {a : ℕ} (ha : 0 < a) {y : Fin a → ZMod p} (hy : ∑ j, y j = 0) :
    y = ∑ k : Fin a, (if k = lastL a ha then 0 else y k) • (ed k (lastL a ha) : Fin a → ZMod p) := by
  have hY : InAug (tp y (fun _ : Fin 1 => (1 : ZMod p))) := by
    intro r; simp [tp, hy]
  have h := inAug_decomp ha hY
  funext i
  have := congrFun (congrFun h i) 0
  simp only [tp, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_one]
  simp

theorem tp_sum_left {a m : ℕ} {ι' : Type*} (s : Finset ι') (f : ι' → Fin a → ZMod p)
    (z : Fin m → ZMod p) : tp (∑ x ∈ s, f x) z = ∑ x ∈ s, tp (f x) z := by
  funext j r; simp [tp, Finset.sum_apply, Finset.sum_mul]

theorem tp_smul_left {a m : ℕ} (c : ZMod p) (y : Fin a → ZMod p) (z : Fin m → ZMod p) :
    tp (c • y) z = c • tp y z := by
  funext j r; simp [tp, mul_assoc]

section Hom

variable {d a m : ℕ} {S : Subgroup (GLin (ZMod p) (Vec p d))}
  {ι : S ≃* alternatingGroup (Fin a)} {ε : Tens p a m →ₗ[ZMod p] Vec p d}

theorem iota_symm_apply (t : Equiv.Perm (Fin a)) (ht : t ∈ alternatingGroup (Fin a)) :
    ((ι (ι.symm ⟨t, ht⟩) : alternatingGroup (Fin a)) : Equiv.Perm (Fin a)) = t := by
  simp

/-- **The equivariant maps `P_aug → W` killing `P_aug ∩ F_p 1`** are the `y ↦ ε(y ⊗ z)`
(`app:matrix-alternating-realization`). -/
theorem hom_lemma (h : GenPres S ι ε) (ha : 8 ≤ a)
    (Φ : (Fin a → ZMod p) →ₗ[ZMod p] Vec p d)
    (heqv : ∀ (s : S) (y : Fin a → ZMod p), ∑ j, y j = 0 →
      ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (Φ y) =
        Φ (fun i => y ((ι s : Equiv.Perm (Fin a)).symm i))) :
    ∃ z : Fin m → ZMod p, ∀ y : Fin a → ZMod p, ∑ j, y j = 0 → Φ y = ε (tp y z) := by
  have hε := h.kerConst
  set i0 : Fin a := ⟨0, by omega⟩
  set i1 : Fin a := ⟨1, by omega⟩
  set i2 : Fin a := ⟨2, by omega⟩
  set i3 : Fin a := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  set u : Fin a → ZMod p := ed i0 i1 with hu
  have hsum_ed : ∀ j k : Fin a, ∑ i, (ed j k : Fin a → ZMod p) i = 0 := fun j k => by
    simp [ed_apply, Finset.sum_sub_distrib]
  obtain ⟨Y₀, hY₀, hεY⟩ := h.surj (Φ u)
  -- the stabiliser of `0, 1` acts on `Y₀` by constant defects
  have hfix : ∀ t ∈ alternatingGroup (Fin a), t i0 = i0 → t i1 = i1 → IsConstT (kap Y₀ t) := by
    intro t ht ht0 ht1
    have e1 := heqv (ι.symm ⟨t, ht⟩) u (hsum_ed i0 i1)
    rw [iota_symm_apply, hu, ed_comp_symm, ht0, ht1, ← hu, ← hεY,
      h.eqv _ hY₀, iota_symm_apply] at e1
    refine (hε _ (inAug_sub (inAug_permTens _ _ hY₀) hY₀)).1 ?_
    rw [map_sub, e1, sub_self]
  have hzero : ∀ t ∈ alternatingGroup (Fin a), t i0 = i0 → t i1 = i1 → ∀ n : ℕ, t ^ n = 1 →
      ((n : ℕ) : ZMod p) ≠ 0 → ∀ x, Y₀ (t.symm x) = Y₀ x := by
    intro t ht ht0 ht1 n hn hpn x
    have hk := kap_eq_zero_of_pow Y₀ (hfix t ht ht0 ht1) hn hpn
    have := congrFun (sub_eq_zero.1 (show permTens t 1 Y₀ - Y₀ = 0 from hk)) x
    simpa [permTens] using this
  -- `Y₀` is constant on the letters `≥ 2`
  have hrows : ∀ i j : Fin a, i ≠ i0 → i ≠ i1 → j ≠ i0 → j ≠ i1 → Y₀ i = Y₀ j := by
    intro i j hi0 hi1 hj0 hj1
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨k, hk0, hk1, hki, hkj, -⟩ := exists_ne5 (by omega) i0 i1 i j i
    obtain ⟨l, hl0, hl1, hli, hlj, hlk⟩ := exists_ne5 (by omega) i0 i1 i j k
    by_cases h2 : (2 : ZMod p) = 0
    · -- characteristic two: a `3`-cycle
      have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := by
        have : ((3 : ℕ) : ZMod p) = 2 + 1 := by push_cast; ring
        rw [this, h2, zero_add]; exact one_ne_zero
      obtain ⟨c1, c2, c3, c4⟩ := cyc_vals hij (Ne.symm hki) (Ne.symm hkj)
      have hc := hzero (Equiv.swap i k * Equiv.swap i j)
        (mem_alt_swap_mul_swap (Ne.symm hki) hij) (c4 i0 (Ne.symm hi0) (Ne.symm hj0)
          (Ne.symm hk0)) (c4 i1 (Ne.symm hi1) (Ne.symm hj1) (Ne.symm hk1)) 3
        (cyc_cube hij (Ne.symm hki) (Ne.symm hkj)) h3 j
      rw [(Equiv.symm_apply_eq _).2 c1.symm] at hc
      exact hc
    · -- otherwise: a double transposition
      obtain ⟨t1, t2⟩ := dt_vals hij (Ne.symm hki) (Ne.symm hli) (Ne.symm hkj) (Ne.symm hlj)
        (Ne.symm hlk)
      have hc := hzero (Equiv.swap i j * Equiv.swap k l)
        (mem_alt_swap_mul_swap hij (Ne.symm hlk)) (dt_fix (Ne.symm hi0) (Ne.symm hj0)
          (Ne.symm hk0) (Ne.symm hl0)) (dt_fix (Ne.symm hi1) (Ne.symm hj1) (Ne.symm hk1)
          (Ne.symm hl1)) 2 (dt_sq hij (Ne.symm hki) (Ne.symm hli) (Ne.symm hkj) (Ne.symm hlj)
          (Ne.symm hlk)) (by exact_mod_cast h2) j
      rw [(Equiv.symm_apply_eq _).2 t1.symm] at hc
      exact hc
  set γ := Y₀ i2
  have hγ : ∀ i : Fin a, i ≠ i0 → i ≠ i1 → Y₀ i = γ := fun i hi0 hi1 =>
    hrows i i2 hi0 hi1 (Ne.symm h02) (Ne.symm h12)
  -- the double transposition `(0 1)(2 3)`
  have hq : ∀ r, Y₀ i1 r + Y₀ i0 r = γ r + γ r := by
    set q := Equiv.swap i0 i1 * Equiv.swap i2 i3
    have hqA : q ∈ alternatingGroup (Fin a) := mem_alt_swap_mul_swap h01 h23
    obtain ⟨q0, q1⟩ := dt_vals h01 h02 h03 h12 h13 h23
    obtain ⟨q2, q3⟩ := dt_vals2 h01 h02 h03 h12 h13 h23
    have e1 := heqv (ι.symm ⟨q, hqA⟩) u (hsum_ed i0 i1)
    have hneg : (fun i => u ((ι (ι.symm ⟨q, hqA⟩) : Equiv.Perm (Fin a)).symm i)) = -u := by
      rw [iota_symm_apply, hu, ed_comp_symm, q0, q1, ed_swap]
    rw [hneg, map_neg, ← hεY, h.eqv _ hY₀, iota_symm_apply] at e1
    have hc := (hε _ (inAug_add (inAug_permTens q 1 hY₀) hY₀)).1 (by
      rw [map_add, e1, neg_add_cancel])
    intro r
    have := hc r i0 i2
    simp only [Pi.add_apply, permTens, one_mulVec] at this
    rw [(Equiv.symm_apply_eq _).2 q1.symm, (Equiv.symm_apply_eq _).2 q3.symm,
      hγ i3 (Ne.symm h03) (Ne.symm h13)] at this
    exact this
  -- `Φ (e_0 - e_1) = ε ((e_0 - e_1) ⊗ z)`
  set z : Fin m → ZMod p := Y₀ i0 - γ with hz
  have hu_eq : Φ u = ε (tp u z) := by
    have hD : IsConstT (Y₀ - tp u z) := by
      have hrowD : ∀ (j : Fin a) (r : Fin m), (Y₀ - tp u z) j r = γ r := by
        intro j r
        simp only [Pi.sub_apply, tp, hu, hz]
        by_cases hj0 : j = i0
        · subst hj0; rw [ed_self h01]; ring
        · by_cases hj1 : j = i1
          · subst hj1; rw [ed_right h01]; linear_combination hq r
          · rw [ed_other hj0 hj1, hγ j hj0 hj1]; ring
      intro r j j'; rw [hrowD j r, hrowD j' r]
    have := (hε _ (inAug_sub hY₀ (inAug_tp_ed i0 i1 z))).2 hD
    rw [map_sub, sub_eq_zero] at this
    rw [← hεY, this]
  -- every `e_j - e_k`
  have hroot : ∀ j k : Fin a, j ≠ k → Φ (ed j k) = ε (tp (ed j k) z) := by
    intro j k hjk
    obtain ⟨t, ht, ht0, ht1⟩ := alt_two (by omega) h01 hjk
    have e1 := heqv (ι.symm ⟨t, ht⟩) u (hsum_ed i0 i1)
    rw [iota_symm_apply, hu, ed_comp_symm, ht0, ht1, ← hu, hu_eq, h.eqv _ (inAug_tp_ed _ _ _),
      iota_symm_apply, permTens_tp_ed, one_mulVec, ht0, ht1] at e1
    exact e1.symm
  refine ⟨z, fun y hy => ?_⟩
  have ha0 : 0 < a := by omega
  rw [vec_decomp ha0 hy, map_sum, tp_sum_left, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, tp_smul_left, map_smul]
  by_cases hk : k = lastL a ha0
  · simp only [hk, ↓reduceIte, zero_smul]
  · rw [hroot k _ hk]

end Hom

end GroupIso.W4AltDom
