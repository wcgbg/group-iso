import GroupIso.Classical.Alg.Cogen.W5.UnivNum

/-!
# The odd-characteristic cogenerator: the denominator of the universal model

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`, `family:chain-injectives`), namespace
`GroupIso.Classical.W5Cogen`. The listed denominator vectors decode to matrices `X` placed in chain
components (`mem_denVecsL`): `θ_m^s` in the component `m`, `θ_i^s - (θ_i^s)_{00} I` in the
component `t + i`, and `I` in the component `t + i + 1` together with `-I` in the component `t`.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.MatrixGroup.W3Coords GroupIso.W4Cogen

/-- A `d × d` matrix as a vector of length `n` (`n = d²`): entry `k` is `X_{k / d, k mod d}`. -/
def vecU {P : ℕ} (d n : ℕ) (X : Matrix (Fin d) (Fin d) (ZMod P)) : Fin n → ZMod P := fun k =>
  if h : (k : ℕ) / d < d ∧ (k : ℕ) % d < d then X ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

section Den

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
theorem unvecM_vecU (d n : ℕ) (hn : d * d ≤ n) (X : Matrix (Fin d) (Fin d) (ZMod I.p)) :
    unvecM I d (vecU d n X) = X := by
  ext a b
  simp only [unvecM, Matrix.of_apply]
  have hlt : (a : ℕ) * d + b < n := lt_of_lt_of_le (lt_mul_deg a.2 b.2) hn
  obtain ⟨e1, e2⟩ := div_mod_aux (A := (a : ℕ)) b.2
  rw [vget_of_lt _ hlt]
  simp only [vecU, e1, e2, a.2, b.2, and_self, dite_true]

omit [Fact I.p.Prime] in
theorem vecU_unvecM (d n : ℕ) (hn : n = d * d) (u : Fin n → ZMod I.p) :
    vecU d n (unvecM I d u) = u := by
  funext k
  have hk : (k : ℕ) < d * d := hn ▸ k.2
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have h1 : (k : ℕ) / d < d := (Nat.div_lt_iff_lt_mul hd).2 hk
  have h2 : (k : ℕ) % d < d := Nat.mod_lt _ hd
  simp only [vecU, h1, h2, and_self, dite_true, unvecM, Matrix.of_apply]
  rw [Nat.div_add_mod', vget_of_lt _ k.2]

/-- Decoding `vecPowL`. -/
theorem decode_vecPowL (d n : ℕ) (hn : n = d * d) (Θ : FMat) (s : ℕ) :
    (fun c : Fin n => decFp I.p ((vecPowL I.p d Θ s).getD c [])) =
      vecU d n (decMat (decFp I.p) d d Θ ^ s) := by
  subst hn
  funext k
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact absurd k.2 (by simp))
  have h1 : (k : ℕ) / d < d := (Nat.div_lt_iff_lt_mul hd).2 k.2
  have h2 : (k : ℕ) % d < d := Nat.mod_lt _ hd
  simp only [vecPowL, vecU, h1, h2, and_self, dite_true]
  rw [getD_map_range _ _ _ k.2, decFp_cast]
  have := congrFun (decVec_powVec (p := I.p) d Θ (unitVec d ((k : ℕ) % d)) s) ⟨_, h1⟩
  rw [decVec_unitVec' d ⟨_, h2⟩] at this
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, decVec] at this
  exact this

theorem decode_vecPowCL (d n : ℕ) (hn : n = d * d) (Θ : FMat) (s : ℕ) (hd : 0 < d) :
    (fun c : Fin n => decFp I.p ((vecPowCL I.p d Θ s).getD c [])) =
      vecU d n (decMat (decFp I.p) d d Θ ^ s -
        (decMat (decFp I.p) d d Θ ^ s) ⟨0, hd⟩ ⟨0, hd⟩ • (1 : Matrix (Fin d) (Fin d) (ZMod I.p))) := by
  subst hn
  funext k
  have h1 : (k : ℕ) / d < d := (Nat.div_lt_iff_lt_mul hd).2 k.2
  have h2 : (k : ℕ) % d < d := Nat.mod_lt _ hd
  have hpow := fun (r c : Fin d) => (congrFun (decVec_powVec (p := I.p) d Θ (unitVec d c) s) r)
  simp only [vecPowCL, vecU, h1, h2, and_self, dite_true]
  rw [getD_map_range _ _ _ k.2, decFp_cast]
  have e1 := hpow ⟨_, h1⟩ ⟨_, h2⟩
  have e2 := hpow ⟨0, hd⟩ ⟨0, hd⟩
  rw [decVec_unitVec'] at e1 e2
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, decVec] at e1 e2
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [velt, velt, ← e1]
  split_ifs with h3 h4 h4
  · rw [← e2, Nat.cast_sub (Fact.out : I.p.Prime).one_le, ZMod.natCast_self]
    simp only [Nat.cast_one, zero_sub, neg_one_mul, mul_one]
    rw [sub_eq_add_neg]
    rfl
  · exact absurd (Fin.ext h3) h4
  · exact absurd (by simpa using congrArg Fin.val h4) h3
  · simp only [mul_zero, add_zero, sub_zero]
    rfl

theorem decode_vecScalL (d n : ℕ) (hn : n = d * d) (c : ℕ) :
    (fun k : Fin n => decFp I.p ((vecScalL d c).getD k [])) =
      vecU d n ((c : ZMod I.p) • (1 : Matrix (Fin d) (Fin d) (ZMod I.p))) := by
  subst hn
  funext k
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact absurd k.2 (by simp))
  have h1 : (k : ℕ) / d < d := (Nat.div_lt_iff_lt_mul hd).2 k.2
  have h2 : (k : ℕ) % d < d := Nat.mod_lt _ hd
  simp only [vecScalL, vecU, h1, h2, and_self, dite_true]
  rw [getD_map_range _ _ _ k.2]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h3 h4 h4
  · simp [decFp]
  · exact absurd (Fin.ext h3) h4
  · exact absurd (by simpa using congrArg Fin.val h4) h3
  · simp [decFp]

end Den

end GroupIso.Classical.W5Cogen
