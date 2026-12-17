import GroupIso.Classical.W4PrA.LinAssembly
import GroupIso.Classical.W4PrA.PairSp

/-!
# Two positions in one factor: special linear factors

Helpers for `GroupIso.Classical.binary_two_factors_tri` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`, characteristic 2: `pair_inv_lin`, the two-position statement `PairInvStmt` for
a factor `SL_n(K)`. The form `G(y, z)` of a tensor of two positions (a covector at a natural
position, a vector at a dual one) vanishes on distinct members of biorthogonal bases
(`LinForm2`, from the transvection pairs on two disjoint index pairs), so on the standard basis
`G(e_a, e_b) = c δ_ab`, with `c = 0` unless one position is natural and the other dual
(`lin2_coord`); a nonzero `c` forces equal twists (`lf2_twist_tf`: `y = s e_a + e_b`,
`z = e_a + s e_b`), and then `v` is a multiple of the invariant evaluation tensor.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section LinForm2

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- An additive function of two parameters vanishing on distinct members of biorthogonal bases. -/
structure LinForm2 (dA dB : Bool) (G : (Fin n → K) → (Fin n → K) → K) : Prop where
  add₁ : ∀ y y' z, G (y + y') z = G y z + G y' z
  add₂ : ∀ y z z', G y (z + z') = G y z + G y z'
  van : ∀ v w : Fin n → Fin n → K, Biorth v w → ∀ a b : Fin n, a ≠ b →
    G (sel dA (v a) (w a)) (sel dB (v b) (w b)) = 0

variable {dA dB : Bool} {G : (Fin n → K) → (Fin n → K) → K}

omit [CharP K 2] in
theorem LinForm2.flip (hG : LinForm2 dA dB G) : LinForm2 (!dA) (!dB) G where
  add₁ := hG.add₁
  add₂ := hG.add₂
  van v w h a b hab := by
    have := hG.van w v h.symm a b hab
    cases dA <;> cases dB <;> simpa [sel] using this

omit [CharP K 2] in
theorem lf2_dist (hG : LinForm2 dA dB G) {a b : Fin n} (hab : a ≠ b) :
    G (ee a) (ee b) = 0 := by
  have := hG.van _ _ biorth_std a b hab
  simpa only [sel_self] using this

theorem lf2_rep_tt (hG : LinForm2 true true G) {a s : Fin n} (has : a ≠ s) :
    G (ee a) (ee a) = 0 := by
  have h := hG.van _ _ (biorth_sh has) a s has
  have e1 : shV (K := K) a s a = ee a := by simp [shV, has]
  have e2 : shV (K := K) a s s = ee a + ee s := by simp [shV]
  simp only [sel, ite_true] at h
  rw [e1, e2, hG.add₂, lf2_dist hG has, add_zero] at h
  exact h

theorem lf2_const_tf (hG : LinForm2 true false G) {a a' : Fin n} (haa' : a ≠ a') :
    G (ee a) (ee a) = G (ee a') (ee a') := by
  have h := hG.van _ _ (biorth_sh (Ne.symm haa')) a a' haa'
  have e1 : shV (K := K) a' a a = ee a' + ee a := by simp [shV]
  have e2 : shW (K := K) a' a a' = ee a' + ee a := by simp [shW]
  simp only [sel, ite_true, Bool.false_eq_true, ite_false] at h
  rw [e1, e2, hG.add₁, hG.add₂, hG.add₂, lf2_dist hG (Ne.symm haa'), lf2_dist hG haa', add_zero,
    zero_add] at h
  exact (eq_of_add_eq_zero2 h).symm

/-- The family `v_a = s e_a + e_b`, `v_b = e_a`, `w_a = e_b`, `w_b = e_a + s e_b`. -/
def twV (a b : Fin n) (s : K) (i : Fin n) : Fin n → K :=
  if i = a then s • ee a + ee b else if i = b then ee a else ee i

/-- The dual family of `twV`. -/
def twW (a b : Fin n) (s : K) (i : Fin n) : Fin n → K :=
  if i = a then ee b else if i = b then ee a + s • ee b else ee i

theorem biorth_tw {a b : Fin n} (hab : a ≠ b) (s : K) :
    Biorth (twV (K := K) a b s) (twW a b s) := by
  intro i j
  have hba := Ne.symm hab
  unfold twV twW
  by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;>
    by_cases hjb : j = b <;>
    by_cases hij : i = j <;>
    simp_all [dotProduct_add, CharTwo.add_self_eq_zero]

/-- **The eligible twists in two positions**, natural and dual. -/
theorem lf2_twist_tf (hG : LinForm2 true false G) (ψ₁ ψ₂ : K →+* K)
    (hsm₁ : ∀ y z (s : K), G (s • y) z = ψ₁ s * G y z)
    (hsm₂ : ∀ y z (s : K), G y (s • z) = ψ₂ s * G y z) {a b : Fin n} (hab : a ≠ b)
    (hc : G (ee a) (ee a) ≠ 0) (s : K) : ψ₁ s = ψ₂ s := by
  have h := hG.van _ _ (biorth_tw hab s) a b hab
  have e1 : twV (K := K) a b s a = s • ee a + ee b := by simp [twV]
  have e2 : twW (K := K) a b s b = ee a + s • ee b := by simp [twW, Ne.symm hab]
  simp only [sel, ite_true, Bool.false_eq_true, ite_false] at h
  rw [e1, e2] at h
  simp only [hG.add₁, hG.add₂, hsm₁, hsm₂, lf2_dist hG hab, lf2_dist hG (Ne.symm hab)] at h
  rw [← lf2_const_tf hG hab] at h
  have h' : (ψ₁ s + ψ₂ s) * G (ee a) (ee a) = 0 := by linear_combination h
  exact eq_of_add_eq_zero2 ((mul_eq_zero.1 h').resolve_right hc)

/-- **The zero-one coordinate argument for `SL_n` in two positions**. -/
theorem lin2_coord (hG : LinForm2 dA dB G) (hn : 2 ≤ n) :
    ∃ c : K, (dA = dB → c = 0) ∧ ∀ a b : Fin n, G (ee a) (ee b) = c * kd a b := by
  have h0 : (0 : ℕ) < n := by omega
  have h1 : (1 : ℕ) < n := by omega
  set a₀ : Fin n := ⟨0, h0⟩
  have hother : ∀ a : Fin n, ∃ a', a' ≠ a := fun a => by
    by_cases ha : a = a₀
    · exact ⟨⟨1, h1⟩, by rw [ha]; simp [a₀, Fin.ext_iff]⟩
    · exact ⟨a₀, Ne.symm ha⟩
  have hrep : dA = dB → ∀ a, G (ee a) (ee a) = 0 := by
    intro h a
    obtain ⟨s, hs⟩ := hother a
    subst h
    cases dA
    · exact lf2_rep_tt hG.flip (Ne.symm hs)
    · exact lf2_rep_tt hG (Ne.symm hs)
  have hconst : ∀ a a' : Fin n, G (ee a) (ee a) = G (ee a') (ee a') := by
    intro a a'
    by_cases haa' : a = a'
    · rw [haa']
    cases dA <;> cases dB
    · rw [hrep rfl, hrep rfl]
    · exact lf2_const_tf hG.flip haa'
    · exact lf2_const_tf hG haa'
    · rw [hrep rfl, hrep rfl]
  refine ⟨G (ee a₀) (ee a₀), fun h => hrep h a₀, fun a b => ?_⟩
  by_cases hab : a = b
  · rw [hab, hconst b a₀]; simp [kd]
  · rw [lf2_dist hG hab]; simp [kd, hab]

end LinForm2

section PairLin

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- **The two-position statement for a special linear factor**. -/
theorem pair_inv_lin (hF : KProd.InRange Fm 36 12) (i : Fin t) (hL : Fm i = .linear) (rA : ℕ)
    (dA : Bool) (rB : ℕ) (dB : Bool) : PairInvStmt (Fm := Fm) i rA dA rB dB := by
  intro S _ hSkill v hv
  have hn : 6 ≤ ns i := by have := (hF i).2.1; omega
  set G : (Fin (ns i) → K) → (Fin (ns i) → K) → K := fun y z => ev2 (linL rA y) (linL rB z) v
  have hr : ∀ (r : ℕ) (d : Bool) (g : (Fm i).derived),
      sRep (Fm := Fm) 2 (i, r, d) (Pi.mulSingle i g) =
        Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (g : GL (Fin (ns i)) K) :
          Matrix (Fin (ns i)) (Fin (ns i)) K) := fun r d g => basicRep_mulSingle_eq i r d g
  have hLF : LinForm2 dA dB G := by
    refine ⟨fun y y' z => by simp only [G, linL_add, ev2_add_left],
      fun y z z' => by simp only [G, linL_add, ev2_add_right], ?_⟩
    intro vv ww hvw a b hab
    obtain ⟨a', b', -, h1, h2, -, h4, h5, -, h7, -, -, -, -, -⟩ := exists_spare hn a b b
    have hb : ∀ x y : Fin (ns i), x ≠ y → ww x ⬝ᵥ vv y = 0 := fun x y hxy => by
      rw [hvw x y]; simp [hxy]
    have hb1 : ∀ x : Fin (ns i), ww x ⬝ᵥ vv x = 1 := fun x => by rw [hvw x x]; simp
    have hT₀ : TQ (vv a) (vv a') (ww a') (ww a) := ⟨hb _ _ h1, hb _ _ (Ne.symm h1), hb1 _, hb1 _⟩
    have hT₁ : TQ (vv b) (vv b') (ww b') (ww b) := ⟨hb _ _ h5, hb _ _ (Ne.symm h5), hb1 _, hb1 _⟩
    have hD : ∀ {v₁ w₁ p₁ q₁ : Fin (ns i) → K} (h : TQ v₁ w₁ p₁ q₁),
        tpairGL h ∈ (Fm i).derived := fun h => by
      rw [hL]
      show tpairGL h ∈ (Matrix.GeneralLinearGroup.det).ker
      rw [MonoidHom.mem_ker]
      exact det_tpairGL h
    have hk := hSkill v hv ⟨_, hD hT₀⟩ ⟨_, hD hT₁⟩ (Subtype.ext (tpairGL_pow_three hT₀))
      (Subtype.ext (tpairGL_pow_three hT₁))
      (by
        show ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
          ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0
        rw [tpairGL_coe, tpairGL_coe]
        exact tpair_sub_mul (hb _ _ h2) (hb _ _ (Ne.symm h7)) (hb _ _ hab) (hb _ _ (Ne.symm h4)))
      (by
        show ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
          ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0
        rw [tpairGL_coe, tpairGL_coe]
        exact tpair_sub_mul (hb _ _ h4) (hb _ _ h7) (hb _ _ (Ne.symm hab)) (hb _ _ (Ne.symm h2)))
    rw [hr, hr] at hk
    have e₀ := linL_comp_eP rA dA _ _ (tpair_moved dA hT₀)
    have e₁ := linL_comp_eP rB dB _ _ (tpair_moved dB hT₁)
    show ev2 (linL rA (sel dA (vv a) (ww a))) (linL rB (sel dB (vv b) (ww b))) v = 0
    rw [← e₀, ← e₁, ← ev2_map, hk, map_zero]
  obtain ⟨c, hc0, hc⟩ := lin2_coord hLF (by omega)
  have hv_eq : v = c • pairT (Pi.basisFun K (Fin (ns i))) (Pi.basisFun K (Fin (ns i))) kd := by
    rw [← sub_eq_zero]
    apply sep_coord2 (Pi.basisFun K (Fin (ns i))) (Pi.basisFun K (Fin (ns i)))
    intro b b'
    rw [map_sub, map_smul, ev2_coord_pairT, sub_eq_zero, smul_eq_mul, coord_basisFun rA,
      coord_basisFun rB]
    exact hc b b'
  by_cases hcz : c = 0
  · rw [hv_eq, hcz, zero_smul]
    exact Submodule.zero_mem _
  have hd : dA ≠ dB := fun h => hcz (hc0 h)
  have hca : ∀ a : Fin (ns i), G (ee a) (ee a) ≠ 0 := fun a => by rw [hc]; simp [kd, hcz]
  have h01 : (⟨0, by omega⟩ : Fin (ns i)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hφ : ∀ s : K, iterateFrobenius K 2 rA s = iterateFrobenius K 2 rB s := by
    intro s
    have hsm₁ : ∀ y z (s : K), G (s • y) z = iterateFrobenius K 2 rA s * G y z := fun y z s => by
      simp only [G, linL_smul, ev2_smul_left]
    have hsm₂ : ∀ y z (s : K), G y (s • z) = iterateFrobenius K 2 rB s * G y z := fun y z s => by
      simp only [G, linL_smul, ev2_smul_right]
    cases dA <;> cases dB
    · exact absurd rfl hd
    · exact (lf2_twist_tf hLF.flip _ _ hsm₁ hsm₂ h01 (hca _) s)
    · exact lf2_twist_tf hLF _ _ hsm₁ hsm₂ h01 (hca _) s
    · exact absurd rfl hd
  refine (Representation.mem_invariants _ _).2 fun x => ?_
  rw [hv_eq, map_smul, pairT_lin_mem i rA dA rB dB hd hφ x]

end PairLin

end GroupIso.W4PrA
