import GroupIso.MTC.Alg.AffAct
import GroupIso.MTC.Alg.Digits

/-!
# Coordinates on one layer of a flag

One step of the proof of `prop:affine-transporter-flag` works on one layer
`U/W` of the flag, `W = Q_{j-1} < U = Q_j`, with at most `q^d` points. Its points are given
coordinates: a basis `b_1, …, b_e` of `U` modulo `W` (vectors `b1`), completed by a basis of `W`
(vectors `b2`), identifies `U/W` with `F_q^e`.

* `comb b1 b2 a b = ∑ a_i b1_i + ∑ b_k b2_k`; `Indep b1 b2` says that the two families together
  are linearly independent.
* `lam y`: the `b1`-coordinates of `y ∈ U`, and `vec a = ∑ a_i b1_i`. They identify `U/W` with
  `F_q^e`: `lam_vec`, `sub_vec_lam_mem` and `lam_eq_iff`.
* `lact`, `lperm`: the induced action on `F_q^e` of the subgroup `AffAct.stab U` of an affine action
  for which `U` and `W` are invariant.
* List level: `cplL F D vs ws`, the vectors of `vs` kept by `FqLA.spanBasis (vs ++ ws)`
  (`spanBasis_append`), are such a basis of `span vs + span ws` modulo `span ws`; `colsToMat`
  writes vectors as the columns of a matrix, and `lamL` computes `lam` with `FqLA.solve`.
-/

namespace GroupIso.MTC.Alg

open Matrix

/-! ### Coordinates modulo a subspace -/

section Coord

variable {K : Type*} [CommRing K] {D e c : ℕ} (b1 : Fin e → Fin D → K) (b2 : Fin c → Fin D → K)

/-- `∑ a_i b1_i + ∑ b_k b2_k`. -/
def comb (a : Fin e → K) (b : Fin c → K) : Fin D → K := ∑ i, a i • b1 i + ∑ k, b k • b2 k

/-- `∑ a_i b1_i`. -/
def vec (a : Fin e → K) : Fin D → K := ∑ i, a i • b1 i

/-- The two families together are linearly independent. -/
def Indep : Prop := ∀ a b, comb b1 b2 a b = 0 → a = 0 ∧ b = 0

/-- `U = span(b1) + span(b2)`. -/
def Ulay : Submodule K (Fin D → K) :=
  Submodule.span K (Set.range b1) ⊔ Submodule.span K (Set.range b2)

/-- `W = span(b2)`. -/
def Wlay : Submodule K (Fin D → K) := Submodule.span K (Set.range b2)

/-- The `b1`-coordinates of a vector of `U` (`0` outside `U`). -/
noncomputable def lam (y : Fin D → K) : Fin e → K :=
  open Classical in if h : ∃ a b, comb b1 b2 a b = y then h.choose else 0

variable {b1 b2}

theorem comb_sub (a a' : Fin e → K) (b b' : Fin c → K) :
    comb b1 b2 a b - comb b1 b2 a' b' = comb b1 b2 (a - a') (b - b') := by
  simp only [comb, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

theorem comb_zero_right (a : Fin e → K) : comb b1 b2 a 0 = vec b1 a := by simp [comb, vec]

theorem mem_Wlay_iff {y : Fin D → K} : y ∈ Wlay b2 ↔ ∃ b, comb b1 b2 0 b = y := by
  rw [Wlay, Submodule.mem_span_range_iff_exists_fun]
  simp [comb]

theorem mem_Ulay_iff {y : Fin D → K} : y ∈ Ulay b1 b2 ↔ ∃ a b, comb b1 b2 a b = y := by
  rw [Ulay, Submodule.mem_sup]
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩

theorem Wlay_le_Ulay : Wlay b2 ≤ Ulay b1 b2 := le_sup_right

theorem comb_mem (a : Fin e → K) (b : Fin c → K) : comb b1 b2 a b ∈ Ulay b1 b2 :=
  mem_Ulay_iff.2 ⟨a, b, rfl⟩

theorem vec_mem (a : Fin e → K) : vec b1 a ∈ Ulay b1 b2 := by
  rw [← comb_zero_right (b2 := b2)]; exact comb_mem a 0

theorem exists_comb_lam {y : Fin D → K} (hy : y ∈ Ulay b1 b2) : ∃ b, comb b1 b2 (lam b1 b2 y) b = y := by
  have h := mem_Ulay_iff.1 hy
  rw [lam, dite_eq_left h]
  exact h.choose_spec

variable (hI : Indep b1 b2)
include hI

theorem comb_inj {a a' : Fin e → K} {b b' : Fin c → K} (h : comb b1 b2 a b = comb b1 b2 a' b') :
    a = a' ∧ b = b' := by
  have := hI (a - a') (b - b') (by rw [← comb_sub, h, sub_self])
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

theorem lam_comb (a : Fin e → K) (b : Fin c → K) : lam b1 b2 (comb b1 b2 a b) = a := by
  obtain ⟨b', hb'⟩ := exists_comb_lam (comb_mem (b2 := b2) a b)
  exact (comb_inj hI hb').1

theorem lam_vec (a : Fin e → K) : lam b1 b2 (vec b1 a) = a := by
  rw [← comb_zero_right (b2 := b2), lam_comb hI]

omit hI in
theorem sub_vec_lam_mem {y : Fin D → K} (hy : y ∈ Ulay b1 b2) : y - vec b1 (lam b1 b2 y) ∈ Wlay b2 := by
  obtain ⟨b, hb⟩ := exists_comb_lam hy
  refine (mem_Wlay_iff (b1 := b1)).2 ⟨b, ?_⟩
  calc comb b1 b2 0 b = comb b1 b2 (lam b1 b2 y) b - comb b1 b2 (lam b1 b2 y) 0 := by
        rw [comb_sub, sub_self, sub_zero]
    _ = y - vec b1 (lam b1 b2 y) := by rw [hb, comb_zero_right]

theorem lam_eq_iff {y y' : Fin D → K} (hy : y ∈ Ulay b1 b2) (hy' : y' ∈ Ulay b1 b2) :
    lam b1 b2 y = lam b1 b2 y' ↔ y - y' ∈ Wlay b2 := by
  obtain ⟨b, hb⟩ := exists_comb_lam hy
  obtain ⟨b', hb'⟩ := exists_comb_lam hy'
  constructor
  · intro h
    refine (mem_Wlay_iff (b1 := b1)).2 ⟨b - b', ?_⟩
    rw [← hb, ← hb', comb_sub, h, sub_self]
  · intro h
    obtain ⟨b'', hb''⟩ := (mem_Wlay_iff (b1 := b1)).1 h
    rw [← hb, ← hb', comb_sub] at hb''
    have := (comb_inj hI hb'').1
    exact (sub_eq_zero.1 this.symm)

theorem lam_eq_of_comb {y : Fin D → K} {a : Fin e → K} {b : Fin c → K}
    (h : comb b1 b2 a b = y) : lam b1 b2 y = a := by
  rw [← h, lam_comb hI]

theorem lam_zero : lam b1 b2 (0 : Fin D → K) = 0 := by
  have := lam_vec hI 0
  simpa [vec] using this

end Coord

/-! ### The action on a layer -/

section Action

variable {G K : Type*} [Group G] [CommRing K] {D e c : ℕ} {b1 : Fin e → Fin D → K}
  {b2 : Fin c → Fin D → K} (hI : Indep b1 b2) {A : AffAct G K D}
  (hU : A.Invariant (Ulay b1 b2)) (hW : A.Invariant (Wlay b2))

variable (b1 b2 A) in
/-- The action of `stab U` on `U/W ≅ F_q^e`. -/
noncomputable def lact (g : G) (a : Fin e → K) : Fin e → K := lam b1 b2 (A.act g (vec b1 a))

include hI in
theorem lact_one (a : Fin e → K) : lact b1 b2 A 1 a = a := by
  rw [lact, AffAct.act_one, lam_vec hI]

include hI hU hW

theorem lact_mul {g h : G} (hg : g ∈ AffAct.stab hU) (hh : h ∈ AffAct.stab hU) (a : Fin e → K) :
    lact b1 b2 A (g * h) a = lact b1 b2 A g (lact b1 b2 A h a) := by
  simp only [lact]
  set y := A.act h (vec b1 a)
  have hy : y ∈ Ulay b1 b2 := AffAct.act_mem hU hh (vec_mem a)
  rw [AffAct.act_mul]
  refine (lam_eq_iff hI (AffAct.act_mem hU hg hy) (AffAct.act_mem hU hg (vec_mem _))).2 ?_
  exact (AffAct.act_sub_mem_iff hW g _ _).2 (sub_vec_lam_mem hy)

/-- The action of `stab U` on `U/W ≅ F_q^e`, by permutations. -/
noncomputable def lperm : AffAct.stab hU →* Equiv.Perm (Fin e → K) where
  toFun g :=
    { toFun := lact b1 b2 A g.1
      invFun := lact b1 b2 A g.1⁻¹
      left_inv := fun a => by
        rw [← lact_mul hI hU hW (inv_mem g.2) g.2, inv_mul_cancel, lact_one hI]
      right_inv := fun a => by
        rw [← lact_mul hI hU hW g.2 (inv_mem g.2), mul_inv_cancel, lact_one hI] }
  map_one' := by
    ext a
    simp only [Equiv.coe_fn_mk, OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq]
    rw [lact_one hI]
  map_mul' g h := by
    ext a
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, Subgroup.coe_mul]
    rw [lact_mul hI hU hW g.2 h.2]

theorem lperm_apply (g : AffAct.stab hU) (a : Fin e → K) :
    lperm hI hU hW g a = lam b1 b2 (A.act g.1 (vec b1 a)) := rfl

end Action

end GroupIso.MTC.Alg
