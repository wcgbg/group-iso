import GroupIso.MTC.Alg.LayerList

/-!
# Coordinates modulo a subspace: linearity and images of subspaces

Helpers for the proof of `thm:deg1`. For independent families `b1, b2`
(`GroupIso.MTC.Alg.Indep`), the coordinates `lam b1 b2 : U → K^e` of `U = span b1 + span b2`
modulo `W = span b2` are linear on `U` (`lam_add`, `lam_smul`, `lam_sub`). A subspace `S` with
`W ≤ S ≤ U` has image `{lam v : v ∈ S} = S.comap vec` (`mem_comap_vecLin_iff`), of dimension
`dim S - dim W` (`finrank_comap_vecLin`).
-/

namespace GroupIso.W4MTC

open GroupIso.MTC.Alg

section Lin

variable {K : Type*} [CommRing K] {D e c : ℕ} {b1 : Fin e → Fin D → K} {b2 : Fin c → Fin D → K}

theorem comb_add (a a' : Fin e → K) (b b' : Fin c → K) :
    comb b1 b2 a b + comb b1 b2 a' b' = comb b1 b2 (a + a') (b + b') := by
  simp only [comb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem comb_smul (t : K) (a : Fin e → K) (b : Fin c → K) :
    t • comb b1 b2 a b = comb b1 b2 (t • a) (t • b) := by
  simp only [comb, smul_add, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

variable (b1) in
/-- `a ↦ ∑ a_i b1_i`, as a linear map. -/
def vecLin : (Fin e → K) →ₗ[K] (Fin D → K) where
  toFun := vec b1
  map_add' a a' := by simp only [vec, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [vec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

@[simp] theorem vecLin_apply (a : Fin e → K) : vecLin b1 a = vec b1 a := rfl

variable (hI : Indep b1 b2)
include hI

theorem lam_add {y y' : Fin D → K} (hy : y ∈ Ulay b1 b2) (hy' : y' ∈ Ulay b1 b2) :
    lam b1 b2 (y + y') = lam b1 b2 y + lam b1 b2 y' := by
  obtain ⟨b, hb⟩ := exists_comb_lam hy
  obtain ⟨b', hb'⟩ := exists_comb_lam hy'
  exact lam_eq_of_comb hI (by rw [← comb_add, hb, hb'])

theorem lam_smul (t : K) {y : Fin D → K} (hy : y ∈ Ulay b1 b2) :
    lam b1 b2 (t • y) = t • lam b1 b2 y := by
  obtain ⟨b, hb⟩ := exists_comb_lam hy
  exact lam_eq_of_comb hI (by rw [← comb_smul, hb])

theorem lam_neg {y : Fin D → K} (hy : y ∈ Ulay b1 b2) : lam b1 b2 (-y) = -lam b1 b2 y := by
  rw [← neg_one_smul K y, lam_smul hI _ hy, neg_one_smul]

theorem lam_sub {y y' : Fin D → K} (hy : y ∈ Ulay b1 b2) (hy' : y' ∈ Ulay b1 b2) :
    lam b1 b2 (y - y') = lam b1 b2 y - lam b1 b2 y' := by
  rw [sub_eq_add_neg, lam_add hI hy (neg_mem hy'), lam_neg hI hy', sub_eq_add_neg]

theorem lam_sum_smul {ι : Type*} (S : Finset ι) (a : ι → K) (w : ι → Fin D → K)
    (hw : ∀ l, w l ∈ Ulay b1 b2) :
    lam b1 b2 (∑ l ∈ S, a l • w l) = ∑ l ∈ S, a l • lam b1 b2 (w l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lam_zero hI
  | insert l S hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl,
      lam_add hI (Submodule.smul_mem _ _ (hw l)) (Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (hw k)), lam_smul hI _ (hw l), ih]

theorem lam_eq_zero_iff {y : Fin D → K} (hy : y ∈ Ulay b1 b2) : lam b1 b2 y = 0 ↔ y ∈ Wlay b2 := by
  rw [← lam_zero hI, lam_eq_iff hI hy (zero_mem _), sub_zero]

theorem vecLin_injective : Function.Injective (vecLin b1 : (Fin e → K) → (Fin D → K)) := by
  intro a a' h
  have := lam_vec hI a
  rw [show vec b1 a = vec b1 a' from h, lam_vec hI] at this
  exact this.symm

/-- The image of a subspace `W ≤ S ≤ U` under the coordinates is `S.comap vec`. -/
theorem mem_comap_vecLin_iff {S : Submodule K (Fin D → K)} (hW : Wlay b2 ≤ S)
    (hSU : S ≤ Ulay b1 b2) (a : Fin e → K) :
    a ∈ S.comap (vecLin b1) ↔ ∃ v ∈ S, lam b1 b2 v = a := by
  constructor
  · intro ha
    exact ⟨vec b1 a, ha, lam_vec hI a⟩
  · rintro ⟨v, hv, rfl⟩
    have h := hW (sub_vec_lam_mem (hSU hv))
    show vec b1 (lam b1 b2 v) ∈ S
    have e : vec b1 (lam b1 b2 v) = v - (v - vec b1 (lam b1 b2 v)) := by abel
    rw [e]
    exact sub_mem hv h

omit hI in
theorem comap_vecLin_Ulay : (Ulay b1 b2).comap (vecLin b1) = ⊤ :=
  eq_top_iff.2 fun a _ => vec_mem a

end Lin

section Dim

variable {K : Type*} [Field K] {D e c : ℕ} {b1 : Fin e → Fin D → K} {b2 : Fin c → Fin D → K}
  (hI : Indep b1 b2)
include hI

/-- `dim(S.comap vec) + dim W = dim S` for `W ≤ S ≤ U`. -/
theorem finrank_comap_vecLin {S : Submodule K (Fin D → K)} (hW : Wlay b2 ≤ S)
    (hSU : S ≤ Ulay b1 b2) :
    Module.finrank K ↥(S.comap (vecLin b1)) + Module.finrank K ↥(Wlay b2) =
      Module.finrank K ↥S := by
  have hinj := vecLin_injective hI
  have h1 : Module.finrank K ↥(S.comap (vecLin b1)) =
      Module.finrank K ↥(LinearMap.range (vecLin b1) ⊓ S) := by
    rw [← Submodule.map_comap_eq]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq
  have hsup : (LinearMap.range (vecLin b1) ⊓ S) ⊔ Wlay b2 = S := by
    refine le_antisymm (sup_le inf_le_right hW) fun v hv => ?_
    have hm := (mem_comap_vecLin_iff hI hW hSU (lam b1 b2 v)).2 ⟨v, hv, rfl⟩
    have e : v = vec b1 (lam b1 b2 v) + (v - vec b1 (lam b1 b2 v)) := by abel
    rw [e]
    exact Submodule.add_mem_sup ⟨⟨_, rfl⟩, hm⟩ (sub_vec_lam_mem (hSU hv))
  have hinf : (LinearMap.range (vecLin b1) ⊓ S) ⊓ Wlay b2 = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨⟨⟨a, rfl⟩, -⟩, hw⟩ := hv
    obtain ⟨b, hb⟩ := (mem_Wlay_iff (b1 := b1)).1 hw
    have h0 := (comb_inj hI (hb.trans (comb_zero_right (b2 := b2) a).symm)).1
    show vec b1 a = 0
    rw [← h0]
    simp [vec]
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (vecLin b1) ⊓ S) (Wlay b2)
  rw [hsup, hinf, finrank_bot, add_zero] at h2
  omega

end Dim

end GroupIso.W4MTC
