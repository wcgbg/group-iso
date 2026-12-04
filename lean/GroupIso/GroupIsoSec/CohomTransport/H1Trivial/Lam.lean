import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Instance

/-!
# Degree one with trivial coefficients: the map into `Z_B ⊗ V_Q^*`

`group:degree-one`. The map `lamS : f ↦ (f(s_1), …, f(s_r))` from 1-cochains to
`Z_B ⊗ V_Q^*` (coordinate `r a + l` is coordinate `a` of `f(s_l)`), computed by `lamQ`
(`decVec_lamQ`), and the subspace `pbT = P_B ⊗ V_Q^*`, spanned by `pbTensor`
(`spanVecs_pbTensor`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open GroupIso.CayleyTable Matrix

namespace H1Triv

variable {I : CohomTransInst}

theorem cochainIndex_const' {T : CayleyTable} {j : ℕ} (hj : j = 1) (x : TableGroup T) :
    cochainIndex T.length (fun _ : Fin j => x) = x.1 := by
  subst hj
  simp [cochainIndex]

theorem dimZ_eq (hI : I.Valid) (hj : I.j = 1) : dimZ I.x = I.D := by
  have h := hI.cochains_wf I.x (by simp)
  have hn : 0 < I.base.Q.length := by
    obtain ⟨e, he, -⟩ := hI.base.table.identity_inverse
    omega
  have hlen : 0 < I.x.length := by rw [h.1, hj, pow_one]; exact hn
  rw [dimZ, List.getD_eq_getElem _ _ hlen]
  exact (h.2 _ (List.getElem_mem hlen)).1

theorem inst_D (hI : I.Valid) : (inst I).D = I.D * rk I.base.p I.base.Q := by
  rw [QTMTInst.D, inst_shape, shapeDim_append I.d (inst I).d I.shape (f0 I)
    (fun c hc f hf => (inst_d_lt I (hI.factors c hc f hf).1).symm), inst_d_f0]
  rfl

section Lam

variable (hQ : IsGroupTable I.base.Q) [Fact I.base.p.Prime]

/-- The map `f ↦ (f(s_1), …, f(s_r))` into `Z_B ⊗ V_Q^*`. -/
noncomputable def lamS : I.Cochain hQ →ₗ[ZMod I.base.p] (Fin (inst I).D → ZMod I.base.p) where
  toFun f k := if h : (k : ℕ) / rk I.base.p I.base.Q < I.D ∧
      (k : ℕ) % rk I.base.p I.base.Q < rk I.base.p I.base.Q then
    f (fun _ => sElt hQ ⟨k % rk I.base.p I.base.Q, h.2⟩) ⟨k / rk I.base.p I.base.Q, h.1⟩ else 0
  map_add' f g := by funext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext k; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem div_mod_r {r a l : ℕ} (hl : l < r) : (r * a + l) / r = a ∧ (r * a + l) % r = l := by
  have hr : 0 < r := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hl, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

theorem lt_mul_of_slice {r D a l : ℕ} (ha : a < D) (hl : l < r) : r * a + l < D * r := by
  nlinarith

/-- Slice `l` of `lamS f` is `f(s_l)`. -/
theorem slice_lamS (hI : I.Valid) (f : I.Cochain hQ) (l : Fin (rk I.base.p I.base.Q)) :
    slice (rk I.base.p I.base.Q) I.D (lamS hQ f) l = at1 I hQ f (sElt hQ l) := by
  funext a
  obtain ⟨e1, e2⟩ := div_mod_r (a := a) l.2
  have hk : rk I.base.p I.base.Q * a + l < (inst I).D := by
    rw [inst_D hI]; exact lt_mul_of_slice a.2 l.2
  simp only [slice, vv, dite_eq_left hk, lamS, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_left (by rw [e1, e2]; exact ⟨a.2, l.2⟩)]
  simp only [at1]
  congr 3
  simp [e2]

/-- The algorithm computes `lamS`. -/
theorem decVec_lamQ (hI : I.Valid) (hj : I.j = 1) (fL : List FVec) :
    decVec (decFp I.base.p) (inst I).D (lamQ I.base.p I.base.Q (dimZ I.x) fL) =
      lamS hQ (I.decCochain hQ fL) := by
  funext k
  have hk : (k : ℕ) < I.D * rk I.base.p I.base.Q := (inst_D hI) ▸ k.2
  have hr : 0 < rk I.base.p I.base.Q := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have h1 : (k : ℕ) / rk I.base.p I.base.Q < I.D := (Nat.div_lt_iff_lt_mul hr).2 hk
  have h2 : (k : ℕ) % rk I.base.p I.base.Q < rk I.base.p I.base.Q := Nat.mod_lt _ hr
  simp only [lamS, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left (And.intro h1 h2)]
  simp only [decVec, lamQ, lam, dimZ_eq hI hj, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some, decFp, List.headD_cons,
    CohomTransInst.decCochain]
  rw [cast_entry, cochainIndex_const' hj]
  simp [sElt, dualElts, decFp, List.getD_eq_getElem?_getD, List.getElem?_range h2]

/-- The subspace `P_B ⊗ V_Q^*`: the vectors whose slices lie in `P_B`. -/
def pbT : Submodule (ZMod I.base.p) (Fin (inst I).D → ZMod I.base.p) where
  carrier := {v | ∀ l : Fin (rk I.base.p I.base.Q), slice (rk I.base.p I.base.Q) I.D v l ∈ I.PBsp}
  add_mem' {v w} hv hw l := by
    have : slice (rk I.base.p I.base.Q) I.D (v + w) l =
        slice (rk I.base.p I.base.Q) I.D v l + slice (rk I.base.p I.base.Q) I.D w l := by
      funext a; simp only [slice, vv, Pi.add_apply]; split_ifs <;> simp
    rw [this]; exact add_mem (hv l) (hw l)
  zero_mem' l := by
    have : slice (rk I.base.p I.base.Q) I.D (0 : Fin (inst I).D → ZMod I.base.p) l = 0 := by
      funext a; simp only [slice, vv, Pi.zero_apply]; split_ifs <;> rfl
    rw [this]; exact zero_mem _
  smul_mem' c v hv l := by
    have : slice (rk I.base.p I.base.Q) I.D (c • v) l = c • slice (rk I.base.p I.base.Q) I.D v l := by
      funext a; simp only [slice, vv, Pi.smul_apply]; split_ifs <;> simp
    rw [this]; exact Submodule.smul_mem _ c (hv l)

theorem decVec_pbTensor_apply (hI : I.Valid) (hj : I.j = 1) {t : ℕ}
    (ht : t < I.PB.length * rk I.base.p I.base.Q) (k : Fin (inst I).D) :
    decVec (decFp I.base.p) (inst I).D
        ((pbTensor I.base.p (dimZ I.x) (rk I.base.p I.base.Q) I.PB).getD t []) k =
      if (k : ℕ) % rk I.base.p I.base.Q = t % rk I.base.p I.base.Q then
        decFp I.base.p ((I.PB.getD (t / rk I.base.p I.base.Q) []).getD (k / rk I.base.p I.base.Q) [])
      else 0 := by
  have hk : (k : ℕ) < dimZ I.x * rk I.base.p I.base.Q := by
    rw [dimZ_eq hI hj, ← inst_D hI]; exact k.2
  simp only [decVec, pbTensor, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ht, List.getElem?_range hk, Option.map_some, Option.getD_some]
  split_ifs
  · simp [decFp, cast_entry, List.getD_eq_getElem?_getD]
  · simp [decFp]

theorem spanVecs_pbTensor (hI : I.Valid) (hj : I.j = 1) :
    spanVecs (decFp I.base.p) (inst I).D
      (pbTensor I.base.p (dimZ I.x) (rk I.base.p I.base.Q) I.PB) = pbT := by
  apply le_antisymm
  · rw [spanVecs, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩ l
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
    have ht' : t < I.PB.length * (rk I.base.p I.base.Q) := by simpa [pbTensor] using ht
    have hti : t / (rk I.base.p I.base.Q) < I.PB.length := (Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos (rk I.base.p I.base.Q) with h | h
      · simp [h] at ht'
      · exact h)).2 ht'
    have e : slice (rk I.base.p I.base.Q) I.D (decVec (decFp I.base.p) (inst I).D
        (pbTensor I.base.p (dimZ I.x) (rk I.base.p I.base.Q) I.PB)[t]) l =
        if (l : ℕ) = t % (rk I.base.p I.base.Q) then decVec (decFp I.base.p) I.D (I.PB.getD (t / (rk I.base.p I.base.Q)) []) else 0 := by
      funext a
      obtain ⟨e1, e2⟩ := div_mod_r (a := a) l.2
      have hk : (rk I.base.p I.base.Q) * a + l < (inst I).D := by rw [inst_D hI]; exact lt_mul_of_slice a.2 l.2
      simp only [slice, vv, dite_eq_left hk]
      rw [← List.getD_eq_getElem _ [], decVec_pbTensor_apply hI hj ht' ⟨_, hk⟩]
      simp only [e1, e2]
      split_ifs <;> rfl
    rw [e]
    split_ifs
    · rw [List.getD_eq_getElem _ _ hti]
      exact Submodule.subset_span ⟨_, List.getElem_mem hti, rfl⟩
    · exact zero_mem _
  · intro v hv
    let ι : Fin (rk I.base.p I.base.Q) → I.Vec →ₗ[ZMod I.base.p] (Fin (inst I).D → ZMod I.base.p) := fun l =>
      { toFun := fun u k => if (k : ℕ) % (rk I.base.p I.base.Q) = l then vv u (k / (rk I.base.p I.base.Q)) else 0
        map_add' := fun u w => by
          funext k; simp only [Pi.add_apply, vv]; split_ifs <;> simp
        map_smul' := fun c u => by
          funext k; simp only [Pi.smul_apply, vv, RingHom.id_apply]; split_ifs <;> simp }
    have hsum : v = ∑ l, ι l (slice (rk I.base.p I.base.Q) I.D v l) := by
      funext k
      have hk : (k : ℕ) < I.D * (rk I.base.p I.base.Q) := (inst_D hI) ▸ k.2
      have hr0 : 0 < (rk I.base.p I.base.Q) := Nat.pos_of_ne_zero fun h => by simp [h] at hk
      have hkd : (k : ℕ) / (rk I.base.p I.base.Q) < I.D := (Nat.div_lt_iff_lt_mul hr0).2 hk
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨(k : ℕ) % (rk I.base.p I.base.Q), Nat.mod_lt _ hr0⟩]
      · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, ite_true, slice, vv, dite_eq_left hkd]
        rw [dite_eq_left (by rw [Nat.div_add_mod]; exact k.2)]
        congr 1
        exact Fin.ext (Nat.div_add_mod _ _).symm
      · intro l _ hl
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ite_eq_right fun h => hl (Fin.ext h.symm)]
      · simp
    rw [hsum]
    refine Submodule.sum_mem _ fun l _ => ?_
    have hmap : (I.PBsp).map (ι l) ≤ spanVecs (decFp I.base.p) (inst I).D
        (pbTensor I.base.p (dimZ I.x) (rk I.base.p I.base.Q) I.PB) := by
      rw [CohomTransInst.PBsp, spanVecs, Submodule.map_span_le]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have ht : i * (rk I.base.p I.base.Q) + l < I.PB.length * (rk I.base.p I.base.Q) := by nlinarith [l.2]
      have e1 : (i * (rk I.base.p I.base.Q) + l) / (rk I.base.p I.base.Q) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l.2, zero_add]
      have e2 : (i * (rk I.base.p I.base.Q) + l) % (rk I.base.p I.base.Q) = l := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]
      refine Submodule.subset_span ⟨_, List.getElem_mem (by simpa [pbTensor] using ht), ?_⟩
      funext k
      rw [← List.getD_eq_getElem _ [], decVec_pbTensor_apply hI hj ht, e1, e2]
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, vv]
      split_ifs with h1 h2 <;> try rfl
      · simp [decVec, List.getElem?_eq_getElem hi]
      · exfalso; apply h2
        have hk : (k : ℕ) < I.D * (rk I.base.p I.base.Q) := (inst_D hI) ▸ k.2
        have hr0 : 0 < (rk I.base.p I.base.Q) := Nat.pos_of_ne_zero fun h => by simp [h] at hk
        exact (Nat.div_lt_iff_lt_mul hr0).2 hk
    exact hmap ⟨_, hv l, rfl⟩

end Lam

end H1Triv

end GroupIso.GroupIsoSec.CohomAlg
