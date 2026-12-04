import GroupIso.Deg2.W10Shifts.USpecB
import GroupIso.Deg2.W6Cl.ShiftModel

/-!
# The affine target of the `ℓ`-values: the condition rows of a model

* `CondC S code Y`: the condition on one copy `Y` of a summand checked by `condF S code`;
* `condF_iff`: the kernel of `condF S code` is `CondC` (characteristic `2`, `J` invertible for
  `code = 2`);
* `mem_condS_iff`: membership in `condS` is `CondC` of `code1` on the first copy and of `code2` on
  the second;
* `phiRows_iff`: a flattened vector `w` is killed by the rows `phiRows` exactly when
  `unflat w ∈ condDen`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA

noncomputable section

/-- **The condition on one copy** checked by `condF S code`: `Y ∈ A` (`code = 1`), `Y ∈ Kω`
(`code = 2`), `Y = 0` otherwise. -/
def CondC (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)] (code : ℕ)
    (Y : S.Mat) : Prop :=
  if code = 1 then ∀ h : S.a = S.b, sqC h Y ∈ altSub
  else if code = 2 then ∀ h : S.a = S.b, sqC h Y ∈ (S.L ∙ omegaMat S.formMat)
  else Y = 0

theorem omega_iff {K : Type*} [Field K] {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    (hJ : IsUnit J.det) (Y : Matrix (Fin n) (Fin n) K) :
    (∃ μ : K, Y * J = μ • 1) ↔ Y ∈ (K ∙ omegaMat J) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, ?_⟩
    calc μ • omegaMat J = (Y * J) * J⁻¹ := by rw [hμ, Matrix.smul_mul, Matrix.one_mul]; rfl
      _ = Y := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ, Matrix.mul_one]
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, by rw [omegaMat, Matrix.smul_mul, Matrix.nonsing_inv_mul J hJ]⟩

/-- **The kernel of `condF`** (characteristic `2`). -/
theorem condF_iff (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hV : S.field.Valid) {p : ℕ} (hp : S.field.p = p) (hp2 : p = 2) (code : ℕ)
    (hab : code = 1 ∨ code = 2 → S.a = S.b) (hJ : code = 2 → IsUnit S.formMat.det)
    (u : Fin (S.a * S.b * S.field.deg) → ZMod p) :
    (decMat (decFp p) (S.a * S.b * S.field.deg) (S.a * S.b * S.field.deg) (condF S code)) *ᵥ u =
      0 ↔ CondC S code (Coord p S u) := by
  subst hp
  rw [condF_mulVec_eq_zero_iff S hV code u]
  unfold CondC
  have hsq : ∀ (h : S.a = S.b) (Y : S.Mat) (x y : Fin S.a),
      sqC h Y x y = Y x (Fin.cast h y) := fun _ _ _ _ => rfl
  by_cases h1 : code = 1
  · subst h1
    have h := hab (Or.inl rfl)
    rw [ite_eq_left rfl]
    rcases S with ⟨F, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
    simp only at h hp2 hV ⊢
    subst h
    have : CharP F.K 2 := by
      rw [← hp2]; exact charP_of_injective_algebraMap (algebraMap (ZMod F.p) _).injective F.p
    have hsq' : ∀ Y : Matrix (Fin a) (Fin a) F.K,
        sqC (S := (⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩ : SumPres)) rfl Y = Y :=
      fun Y => by ext; rfl
    simp only [hsq', forall_const]
    simp only [sum_code1]
    exact alt_iff _
  by_cases h2 : code = 2
  · subst h2
    have h := hab (Or.inr rfl)
    have hdet := hJ rfl
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    rcases S with ⟨F, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
    simp only at h hp2 hV hdet ⊢
    subst h
    have : CharP F.K 2 := by
      rw [← hp2]; exact charP_of_injective_algebraMap (algebraMap (ZMod F.p) _).injective F.p
    have hsq' : ∀ Y : Matrix (Fin a) (Fin a) F.K,
        sqC (S := (⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩ : SumPres)) rfl Y = Y :=
      fun Y => by ext; rfl
    simp only [hsq', forall_const]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      refine ⟨fun _ => ?_, fun _ x => x.elim0⟩
      rw [Subsingleton.elim (Coord _ _ u) 0]
      exact Submodule.zero_mem _
    simp only [sum_code2 F form ha]
    rw [scal_iff ha]
    exact omega_iff hdet _
  · rw [ite_eq_right h1, ite_eq_right h2]
    simp only [sum_code0 _ h1 h2]
    constructor
    · intro h; ext x y; exact h x y
    · intro h x y; rw [h]; rfl

/-- **Membership in `condS`**, copy by copy. -/
theorem mem_condS_iff (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hk : S.kind ≤ 5) (hab : 2 ≤ S.kind → S.a = S.b) (Y : S.Amb) :
    Y ∈ condS S ↔ CondC S (code1 S) Y.1 ∧ CondC S (code2 S) Y.2 := by
  obtain ⟨Y₁, Y₂⟩ := Y
  have hsq0 : ∀ h : S.a = S.b, ∀ Z : S.Mat, sqC h Z = 0 ↔ Z = 0 := by
    intro h Z
    constructor
    · intro hZ
      ext x y
      have := congrFun (congrFun hZ x) (Fin.cast h.symm y)
      simpa [sqC] using this
    · rintro rfl; ext; simp [sqC]
  have hview : ∀ h : S.a = S.b, S.sqView h (Y₁, Y₂) = (sqC h Y₁, sqC h Y₂) := fun _ => rfl
  have hc0 : ∀ Z : S.Mat, CondC S 0 Z ↔ Z = 0 := fun Z => by simp [CondC]
  have hc1 : ∀ Z : S.Mat, CondC S 1 Z ↔ ∀ h : S.a = S.b, sqC h Z ∈ altSub := fun Z => by
    simp [CondC]
  have hc2 : ∀ Z : S.Mat, CondC S 2 Z ↔ ∀ h : S.a = S.b,
      sqC h Z ∈ (S.L ∙ omegaMat S.formMat) := fun Z => by simp [CondC]
  have hmem : ∀ (h : S.a = S.b) (k : ℕ), S.kind = k + 2 → ((Y₁, Y₂) ∈ condS S ↔
      (sqC h Y₁, sqC h Y₂) ∈ sqCond (SumPres.sqKindOf k) (S.a / 2) S.formMat) := by
    intro h k hk'
    unfold condS
    rw [hk']
    simp only [dite_eq_left h]
    rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, hview]
  rcases hkind : S.kind with _ | _ | _ | _ | _ | _ | k
  · have e1 : code1 S = 0 := by simp [code1, hkind]
    have e2 : code2 S = 0 := by simp [code2, hkind]
    unfold condS; rw [hkind, e1, e2, hc0, hc0]; simp
  · have e1 : code1 S = 0 := by simp [code1, hkind]
    have e2 : code2 S = 0 := by simp [code2, hkind]
    unfold condS; rw [hkind, e1, e2, hc0, hc0]; simp
  · have h := hab (by omega)
    have e1 : code1 S = 0 := by simp [code1, hkind]
    have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [hmem h 0 hkind, e1, e2, hc0, hc0, ← hsq0 h Y₁, ← hsq0 h Y₂]
    simp only [sqCond, SumPres.sqKindOf, Submodule.mem_bot, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero]
  · have h := hab (by omega)
    have e1 : code1 S = 1 := by simp [code1, hkind, h]
    have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [hmem h 1 hkind, e1, e2, hc1, hc0, ← hsq0 h Y₂]
    simp only [sqCond, SumPres.sqKindOf, Submodule.mem_prod, Submodule.mem_bot]
    exact ⟨fun ⟨a, b⟩ => ⟨fun _ => a, b⟩, fun ⟨a, b⟩ => ⟨a h, b⟩⟩
  · have h := hab (by omega)
    have e1 : code1 S = 2 := by simp [code1, hkind, h]
    have e2 : code2 S = 0 := by simp [code2, hkind]
    rw [hmem h 2 hkind, e1, e2, hc2, hc0, ← hsq0 h Y₂]
    simp only [sqCond, SumPres.sqKindOf, Submodule.mem_prod, Submodule.mem_bot]
    exact ⟨fun ⟨a, b⟩ => ⟨fun _ => a, b⟩, fun ⟨a, b⟩ => ⟨a h, b⟩⟩
  · have h := hab (by omega)
    have e1 : code1 S = 1 := by simp [code1, hkind, h]
    rw [hmem h 3 hkind, e1, hc1]
    by_cases he : S.a / 2 % 2 = 0
    · have he' : S.b / 2 % 2 = 0 := h ▸ he
      have e2 : code2 S = 2 := by simp [code2, hkind, he', h]
      have hev : Even (S.a / 2) := Nat.even_iff.2 he
      rw [e2, hc2]
      simp only [sqCond, SumPres.sqKindOf, ite_eq_left hev, Submodule.mem_prod]
      exact ⟨fun ⟨a, b⟩ => ⟨fun _ => a, fun _ => b⟩, fun ⟨a, b⟩ => ⟨a h, b h⟩⟩
    · have e2 : code2 S = 0 := by simp [code2, hkind, he]
      have hev : ¬ Even (S.a / 2) := fun e => he (Nat.even_iff.1 e)
      rw [e2, hc0, ← hsq0 h Y₂]
      simp only [sqCond, SumPres.sqKindOf, ite_eq_right hev, Submodule.mem_prod,
        Submodule.mem_bot]
      exact ⟨fun ⟨a, b⟩ => ⟨fun _ => a, b⟩, fun ⟨a, b⟩ => ⟨a h, b⟩⟩
  · omega

end

end GroupIso.W10Shifts
