import GroupIso.Deg2.W10Shifts.ShModel

/-!
# The scalar-shift tuples in characteristic two: the tracked part of a difference

The class of `g·x - y ∈ ⊕_j den_j + C` modulo `locDenA` is its tracked part (`family:projected-equation-construction`): on the copies that are not tracked, a denominator element lies in `locDenA`
(`A` for the first copies of `T/A` and `I_0`, zero elsewhere), and so does an element of `C`
(numerator vectors, whose fixed tensors in `T/A` and `I_0` lie in `A`, `fix_alt`).

* `trkPartS`, `trkPart`: the tracked part (the tracked copy of a tracked summand, zero elsewhere);
* `sub_trkPartS_mem`: summand by summand, `X - trkPartS X ∈ locDenAS` for `X = d + c`, `d` in the
  denominator part `condS` and `c` in the numerator with its first copy in `A` on `T/A` and `I_0`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl

noncomputable section

/-- **The tracked part of an element of a summand.** -/
def trkPartS (S : SumPres) (X : S.Amb) : S.Amb := if trk S then trkPut S (trkC S X) else 0

/-- **The tracked part of an element of a model.** -/
def trkPart (M : ModelPres) (v : M.Amb) : M.Amb := fun j => trkPartS (M.S j) (v j)

theorem sqC_add {S : SumPres} (h : S.a = S.b) (Y Z : S.Mat) : sqC h (Y + Z) = sqC h Y + sqC h Z := by
  ext; simp [sqC]

theorem sqC_eq_zero {S : SumPres} (h : S.a = S.b) {Y : S.Mat} : sqC h Y = 0 ↔ Y = 0 := by
  constructor
  · intro hY; ext x y
    have := congrFun (congrFun hY x) (Fin.cast h.symm y)
    simpa [sqC] using this
  · rintro rfl; ext; simp [sqC]

/-- **Summand by summand, the difference with the tracked part lies in `locDenAS`.** -/
theorem sub_trkPartS_mem (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hk : S.kind ≤ 5) (hab : 2 ≤ S.kind → S.a = S.b) {d c : S.Amb} (hd : d ∈ condS S)
    (hc : c ∈ S.num) (hA : isQ S = true → ∀ h : S.a = S.b, sqC h c.1 ∈ altSub) :
    (d + c) - trkPartS S (d + c) ∈ W8ClTwo.locDenAS S := by
  rw [mem_condS_iff S hk hab] at hd
  obtain ⟨hd1, hd2⟩ := hd
  rw [locDenAS_iff S hk hab]
  have hC0 : ∀ Y : S.Mat, CondC S 0 Y ↔ Y = 0 := fun Y => by simp [CondC]
  have hC1 : ∀ Y : S.Mat, CondC S 1 Y ↔ ∀ h : S.a = S.b, sqC h Y ∈ altSub := fun Y => by
    simp [CondC]
  have hT1 : ∀ X : S.Amb, trk S = true → S.kind ≠ 5 → trkPartS S X = (X.1, 0) := by
    intro X h1 h2; simp [trkPartS, trkPut, trkC, h1, h2]
  have hT2 : ∀ X : S.Amb, trk S = true → S.kind = 5 → trkPartS S X = (0, X.2) := by
    intro X h1 h2; simp [trkPartS, trkPut, trkC, h1, h2]
  have hT0 : ∀ X : S.Amb, trk S = false → trkPartS S X = 0 := by
    intro X h1; simp [trkPartS, h1]
  unfold SumPres.num at hc
  rcases hkind : S.kind with _ | _ | _ | _ | _ | _ | k
  · -- full matrices
    have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [e2, hC0] at hd2
    rw [hkind] at hc
    obtain ⟨-, hc2⟩ := AddSubgroup.mem_prod.1 hc
    rw [AddSubgroup.mem_bot] at hc2
    rw [hT1 _ (by simp [trk, hkind]) (by omega)]
    simp [isQ, hkind, hd2, hc2]
  · have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [e2, hC0] at hd2
    rw [hkind] at hc
    obtain ⟨-, hc2⟩ := AddSubgroup.mem_prod.1 hc
    rw [AddSubgroup.mem_bot] at hc2
    rw [hT1 _ (by simp [trk, hkind]) (by omega)]
    simp [isQ, hkind, hd2, hc2]
  · have h := hab (by omega)
    have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [e2, hC0] at hd2
    rw [hkind] at hc
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, sqNum,
      SumPres.sqKindOf] at hc
    rw [ite_eq_right (by simp)] at hc
    have hc2 : c.2 = 0 := (sqC_eq_zero h).1 (Submodule.mem_prod.1 hc).2
    rw [hT1 _ (by simp [trk, hkind]) (by omega)]
    simp [isQ, hkind, hd2, hc2]
  · have h := hab (by omega)
    have e1 : code1 S = 1 := by simp [code1, hkind, h]
    have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [e2, hC0] at hd2
    rw [e1, hC1] at hd1
    rw [hkind] at hc
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, sqNum,
      SumPres.sqKindOf] at hc
    rw [ite_eq_right (by simp)] at hc
    have hc2 : c.2 = 0 := (sqC_eq_zero h).1 (Submodule.mem_prod.1 hc).2
    have hq : isQ S = true := by simp [isQ, hkind]
    have hA' := hA hq
    rw [hT0 _ (by simp [trk, hkind]), sub_zero, hq]
    refine ⟨fun h' _ => ?_, by simp, ?_⟩
    · rw [Prod.fst_add, sqC_add]
      exact Submodule.add_mem _ (hd1 h') (hA' h')
    · rw [Prod.snd_add, hd2, hc2, add_zero]
  · have h := hab (by omega)
    have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [e2, hC0] at hd2
    rw [hkind] at hc
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, sqNum,
      SumPres.sqKindOf] at hc
    rw [ite_eq_right (by simp)] at hc
    have hc2 : c.2 = 0 := (sqC_eq_zero h).1 (Submodule.mem_prod.1 hc).2
    rw [hT1 _ (by simp [trk, hkind]) (by omega)]
    simp [isQ, hkind, hd2, hc2]
  · have h := hab (by omega)
    have e1 : code1 S = 1 := by simp [code1, hkind, h]
    rw [e1, hC1] at hd1
    have hq : isQ S = true := by simp [isQ, hkind]
    have hA' := hA hq
    by_cases he : S.a / 2 % 2 = 0
    · have he' : S.b / 2 % 2 = 0 := h ▸ he
      rw [hT2 _ (by simp [trk, hkind]; exact ⟨h, he⟩) (by omega), hq]
      refine ⟨fun h' _ => ?_, by simp, by simp⟩
      simp only [Prod.fst_sub, Prod.fst_add, sub_zero]
      rw [sqC_add]
      exact Submodule.add_mem _ (hd1 h') (hA' h')
    · have e2 : code2 S = 0 := by simp [code2, hkind, he]
      rw [e2, hC0] at hd2
      rw [hkind] at hc
      simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, sqNum,
        SumPres.sqKindOf] at hc
      have hev : ¬ Even (S.a / 2) := fun e => he (Nat.even_iff.1 e)
      rw [ite_eq_right (by simp [hev])] at hc
      have hc2 : c.2 = 0 := (sqC_eq_zero h).1 (Submodule.mem_prod.1 hc).2
      rw [hT0 _ (by simp [trk, hkind, he]), sub_zero, hq]
      refine ⟨fun h' _ => ?_, by simp, ?_⟩
      · rw [Prod.fst_add, sqC_add]
        exact Submodule.add_mem _ (hd1 h') (hA' h')
      · rw [Prod.snd_add, hd2, hc2, add_zero]
  · omega

end

end GroupIso.W10Shifts
