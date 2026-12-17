import GroupIso.Deg2.F4Transp.InterEncAlg
import GroupIso.W4DMisc.InterSpec

/-!
# `transport:intersection` for images of originally encoded groups: the group of the instance

`transport:intersection`, with `prelim:matrix-to-permutation`. For a valid instance and comparison
representations `φ₁, φ₂` with the listed matrices:

* `dispI_valid`: the displayed instance is a valid `IntersectInst`;
* `sumHom`: `Sym(Ω₁) × Sym(Ω₂) → Sym(Ω₁ ⊔ Ω₂)`; `bigPsi`: the faithful permutation action
  `Ψ(h₁, h₂)` of `H₁ × H₂` on the vectors of `W ⊕ W` (by `diag(φ₁(h₁), φ₂(h₂))`) and on
  `Ω₁ ⊔ Ω₂` (by its original permutations);
* `gen1E_rep`, `gen2E_rep`: the listed generators of `qInstE` are `Ψ(s, 1)` and `Ψ(1, t)`;
* `qHE_eq`: the group of `qInstE` is `Ψ(H₁ × H₂)`;
* `rhoE`, `rhoE_repOK`: the representations on `W₁, W₂` (`φ₁` and `φ₂` expanded);
* `qInstE_valid`: `qInstE` is an instance of `def:QTMT-deg2`.
-/

namespace GroupIso.F4Transp

open GroupIso.Deg2 GroupIso.W4DMisc GroupIso.Deg2.R4b GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg Matrix

/-! ### Sums of permutations -/

/-- `(σ, τ) ↦ σ ⊔ τ` on `Ω₁ ⊔ Ω₂ = Fin (m₁ + m₂)`. -/
noncomputable def sumHom (m₁ m₂ : ℕ) :
    Equiv.Perm (Fin m₁) × Equiv.Perm (Fin m₂) →* Equiv.Perm (Fin (m₁ + m₂)) :=
  (Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp (Equiv.Perm.sumCongrHom _ _)

theorem sumHom_injective (m₁ m₂ : ℕ) : Function.Injective (sumHom m₁ m₂) :=
  (Equiv.permCongrHom finSumFinEquiv).injective.comp Equiv.Perm.sumCongrHom_injective

theorem sumHom_left {m₁ m₂ : ℕ} (x : Equiv.Perm (Fin m₁) × Equiv.Perm (Fin m₂)) (i : Fin m₁) :
    (sumHom m₁ m₂ x (Fin.castAdd m₂ i) : ℕ) = x.1 i := by
  simp only [sumHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.Perm.sumCongrHom_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left, Fin.val_castAdd]

theorem sumHom_right {m₁ m₂ : ℕ} (x : Equiv.Perm (Fin m₁) × Equiv.Perm (Fin m₂)) (j : Fin m₂) :
    (sumHom m₁ m₂ x (Fin.natAdd m₁ j) : ℕ) = m₁ + x.2 j := by
  simp only [sumHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.Perm.sumCongrHom_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Fin.val_natAdd]

/-- The image list of a sum of permutations. -/
theorem permRep_sumHom {m₁ m₂ : ℕ} {l₁ l₂ : List ℕ} {σ : Equiv.Perm (Fin m₁)}
    {τ : Equiv.Perm (Fin m₂)} (h₁ : PermRep m₁ l₁ σ) (h₂ : PermRep m₂ l₂ τ) :
    PermRep (m₁ + m₂) (l₁ ++ l₂.map (· + m₁)) (sumHom m₁ m₂ (σ, τ)) := by
  refine ⟨by simp [h₁.1, h₂.1], fun t => ?_⟩
  by_cases ht : (t : ℕ) < m₁
  · have e : t = Fin.castAdd m₂ ⟨t, ht⟩ := Fin.ext rfl
    rw [e, sumHom_left, Fin.val_castAdd, List.getD_append _ _ _ _ (by rw [h₁.1]; exact ht),
      ← h₁.2 ⟨t, ht⟩]
  · have e : t = Fin.natAdd m₁ ⟨t - m₁, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, sumHom_right, Fin.val_natAdd, List.getD_append_right _ _ _ _ (by rw [h₁.1]; omega),
      h₁.1, List.getD_eq_getElem _ _ (by simp [h₂.1]; omega), List.getElem_map]
    have h2 := h₂.2 ⟨t - m₁, by omega⟩
    rw [List.getD_eq_getElem _ _ (by rw [h₂.1]; omega)] at h2
    simp only [Nat.add_sub_cancel_left]
    rw [h2]
    omega

theorem permRep_range (m : ℕ) : PermRep m (List.range m) 1 :=
  ⟨by simp, fun i => by simp⟩

/-- **Splitting a sum of permutations.** -/
theorem permRep_split {m₁ m₂ : ℕ} {l : List ℕ} {x : Equiv.Perm (Fin m₁) × Equiv.Perm (Fin m₂)}
    (h : PermRep (m₁ + m₂) l (sumHom m₁ m₂ x)) :
    PermRep m₁ (l.take m₁) x.1 ∧ PermRep m₂ ((l.drop m₁).map (· - m₁)) x.2 := by
  refine ⟨⟨by simp [h.1], fun i => ?_⟩, ⟨by simp [h.1], fun j => ?_⟩⟩
  · have hi := h.2 (Fin.castAdd m₂ i)
    rw [sumHom_left, Fin.val_castAdd] at hi
    rw [List.getD_eq_getElem _ _ (by simp [h.1]), List.getElem_take,
      ← List.getD_eq_getElem _ 0, hi]
  · have hj := h.2 (Fin.natAdd m₁ j)
    rw [sumHom_right, Fin.val_natAdd] at hj
    rw [List.getD_eq_getElem _ _ (by simp [h.1]), List.getElem_map, List.getElem_drop,
      ← List.getD_eq_getElem _ 0, hj]
    omega

/-! ### The displayed instance -/

variable {I : IntersectEncInst} (hv : I.Valid)

include hv in
theorem dispI_valid : (dispI I).Valid := ⟨hv.field, hv.wf, hv.budget⟩

variable [Fact I.field.p.Prime]

section Psi

variable (φ₁ : I.H1 →* GL (Fin I.n) I.field.K) (φ₂ : I.H2 →* GL (Fin I.n) I.field.K)

/-- The matrices `diag(φ₁(h₁), φ₂(h₂))` over `F_p`. -/
noncomputable def matHom : I.H1 × I.H2 →* GL (Fin (iA (dispI I) + iA (dispI I))) (ZMod I.field.p) :=
  bdGL.comp (((eGL hv.field I.n).prodMap (eGL hv.field I.n)).comp (φ₁.prodMap φ₂))

theorem matHom_val (x : I.H1 × I.H2) :
    ((matHom hv φ₁ φ₂ x : GL _ _) : Matrix _ _ (ZMod I.field.p)) =
      blockSum (eHom hv.field I.n (φ₁ x.1 : Matrix (Fin I.n) (Fin I.n) I.field.K))
        (eHom hv.field I.n (φ₂ x.2 : Matrix (Fin I.n) (Fin I.n) I.field.K)) :=
  bdGL_val _

/-- The original pairs as permutations of `Ω₁ ⊔ Ω₂`. -/
noncomputable def origHom : I.H1 × I.H2 →* Equiv.Perm (Fin (I.m1 + I.m2)) :=
  (sumHom I.m1 I.m2).comp (I.H1.subtype.prodMap I.H2.subtype)

/-- **The faithful permutation action `Ψ` of `H₁ × H₂`** on the vectors of `W ⊕ W` and on
`Ω₁ ⊔ Ω₂`. -/
noncomputable def bigPsi : I.H1 × I.H2 →* Equiv.Perm (Fin (nV I + (I.m1 + I.m2))) :=
  (pairHomK (iBudget (dispI_valid hv)) (I.m1 + I.m2)).comp
    ((matHom hv φ₁ φ₂).prod (origHom (I := I)))

omit [Fact I.field.p.Prime] in
theorem origHom_injective : Function.Injective (origHom (I := I)) := by
  intro x y h
  have h2 := sumHom_injective _ _ h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (Subtype.ext (congrArg Prod.snd h2))

theorem bigPsi_injective : Function.Injective (bigPsi hv φ₁ φ₂) := by
  intro x y h
  have h1 := pairHomK_injective (iBudget (dispI_valid hv)) _ h
  exact origHom_injective (congrArg Prod.snd h1)

end Psi

/-! ### The generators -/

section Gens

variable {φ₁ : I.H1 →* GL (Fin I.n) I.field.K} {φ₂ : I.H2 →* GL (Fin I.n) I.field.K}
  (h₁ : I.CompOK I.m1 I.gens1 I.comp1 φ₁) (h₂ : I.CompOK I.m2 I.gens2 I.comp2 φ₂)

include h₁ in
theorem gen1E_rep {j : ℕ} (hj : j < I.gens1.length) {σ : Equiv.Perm (Fin I.m1)}
    (hσ : PermRep I.m1 I.gens1[j] σ) :
    PermRep (nV I + (I.m1 + I.m2)) (gen1E I j)
      (bigPsi hv φ₁ φ₂ (⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩, 1)) := by
  refine pairPermK_rep (iBudget (dispI_valid hv)) ?_ ?_
  · show decMat (decFp I.field.p) _ _ (bdL _ _ _) = _
    rw [decMat_bdL, eMat_dec (dispI_valid hv), decMat_idMatP]
    refine Eq.trans ?_ (matHom_val hv φ₁ φ₂ (⟨σ, _⟩, 1)).symm
    rw [← h₁ j hj σ hσ, map_one, Units.val_one, map_one]
  · show PermRep _ (I.gens1.getD j [] ++ (List.range I.m2).map (· + I.m1)) (sumHom _ _ (σ, 1))
    rw [List.getD_eq_getElem _ _ hj]
    exact permRep_sumHom hσ (permRep_range _)

include h₂ in
theorem gen2E_rep {j : ℕ} (hj : j < I.gens2.length) {τ : Equiv.Perm (Fin I.m2)}
    (hτ : PermRep I.m2 I.gens2[j] τ) :
    PermRep (nV I + (I.m1 + I.m2)) (gen2E I j)
      (bigPsi hv φ₁ φ₂ (1, ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hj) hτ⟩)) := by
  refine pairPermK_rep (iBudget (dispI_valid hv)) ?_ ?_
  · show decMat (decFp I.field.p) _ _ (bdL _ _ _) = _
    rw [decMat_bdL, eMat_dec (dispI_valid hv), decMat_idMatP]
    refine Eq.trans ?_ (matHom_val hv φ₁ φ₂ (1, ⟨τ, _⟩)).symm
    rw [← h₂ j hj τ hτ, map_one, Units.val_one, map_one]
  · show PermRep _ (List.range I.m1 ++ (I.gens2.getD j []).map (· + I.m1)) (sumHom _ _ (1, τ))
    rw [List.getD_eq_getElem _ _ hj]
    exact permRep_sumHom (permRep_range _) hτ

omit [Fact I.field.p.Prime] in
theorem gensE_length : (gensE I).length = I.gens1.length + I.gens2.length := by
  simp [gensE]

omit [Fact I.field.p.Prime] in
theorem gensE_entry (j : ℕ) (hj : j < (gensE I).length) :
    (∃ _h1 : j < I.gens1.length, (gensE I)[j] = gen1E I j) ∨
      (∃ _h2 : j - I.gens1.length < I.gens2.length, I.gens1.length ≤ j ∧
        (gensE I)[j] = gen2E I (j - I.gens1.length)) := by
  by_cases h1 : j < I.gens1.length
  · left
    refine ⟨h1, ?_⟩
    simp only [gensE]
    rw [List.getElem_append_left (by simpa using h1)]
    simp
  · right
    rw [gensE_length] at hj
    refine ⟨by omega, by omega, ?_⟩
    simp only [gensE]
    rw [List.getElem_append_right (by simpa using h1)]
    simp

include hv h₁ h₂ in
/-- Every listed generator of `qInstE` is `Ψ` of a generator `(s, 1)` or `(1, t)`. -/
theorem gensE_rep (j : ℕ) (hj : j < (gensE I).length) :
    ∃ x : I.H1 × I.H2, PermRep (nV I + (I.m1 + I.m2)) (gensE I)[j] (bigPsi hv φ₁ φ₂ x) ∧
      ((∃ _h1 : j < I.gens1.length, x.2 = 1 ∧
          (φ₁ x.1 : Matrix (Fin I.n) (Fin I.n) I.field.K) =
            decMat I.field.dec I.n I.n (I.comp1.getD j [])) ∨
        (∃ _h2 : j - I.gens1.length < I.gens2.length, I.gens1.length ≤ j ∧ x.1 = 1 ∧
          (φ₂ x.2 : Matrix (Fin I.n) (Fin I.n) I.field.K) =
            decMat I.field.dec I.n I.n (I.comp2.getD (j - I.gens1.length) []))) := by
  rcases gensE_entry j hj with ⟨h1, he⟩ | ⟨h2, hle, he⟩
  · obtain ⟨σ, hσ⟩ := hv.perms1 _ (List.getElem_mem h1)
    refine ⟨_, he ▸ gen1E_rep hv h₁ h1 hσ, Or.inl ⟨h1, rfl, h₁ j h1 σ hσ⟩⟩
  · obtain ⟨τ, hτ⟩ := hv.perms2 _ (List.getElem_mem h2)
    refine ⟨_, he ▸ gen2E_rep hv h₂ h2 hτ, Or.inr ⟨h2, hle, rfl, h₂ _ h2 τ hτ⟩⟩

include hv h₁ h₂ in
theorem gensE_ok : PermsOK (nV I + (I.m1 + I.m2)) (gensE I) := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨x, hx, -⟩ := gensE_rep hv h₁ h₂ j hj
  exact ⟨_, hx⟩

/-- A subgroup containing the generators is everything. -/
theorem genGroup_sub_top {m : ℕ} {gens : List (List ℕ)} (K : Subgroup (genGroup m gens))
    (hK : ∀ (j : ℕ) (hj : j < gens.length) (σ : Equiv.Perm (Fin m)) (hσ : PermRep m gens[j] σ),
      (⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ : genGroup m gens) ∈ K) :
    K = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨σ, hσm⟩ -
  induction hσm using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨l, hl, hy⟩ := hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact hK j hj y hy
  | one => exact K.one_mem
  | mul y z hy hz ihy ihz => exact K.mul_mem ihy ihz
  | inv y hy ihy => exact K.inv_mem ihy

include hv h₁ h₂ in
/-- **The group of `qInstE` is `Ψ(H₁ × H₂)`.** -/
theorem qHE_eq : (qInstE I).H = (bigPsi hv φ₁ φ₂).range := by
  apply le_antisymm
  · show genGroup _ (gensE I) ≤ _
    refine (Subgroup.closure_le _).2 ?_
    rintro σ ⟨l, hl, hσ⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨x, hx, -⟩ := gensE_rep hv h₁ h₂ j hj
    exact ⟨x, (hσ.unique hx).symm⟩
  · rintro _ ⟨x, rfl⟩
    have hG : ∀ (j : ℕ) (hj : j < (gensE I).length) (σ : Equiv.Perm (Fin (nV I + (I.m1 + I.m2)))),
        PermRep _ (gensE I)[j] σ → σ ∈ (qInstE I).H := fun j hj σ hσ =>
      mem_genGroup_of_permRep (List.getElem_mem hj) hσ
    have hK1 : (qInstE I).H.comap ((bigPsi hv φ₁ φ₂).comp (MonoidHom.inl _ _)) = ⊤ := by
      refine genGroup_sub_top _ fun j hj σ hσ => ?_
      have hj' : j < (gensE I).length := by rw [gensE_length]; omega
      have he : (gensE I)[j] = gen1E I j := by
        rcases gensE_entry j hj' with ⟨-, he⟩ | ⟨-, hle, -⟩
        · exact he
        · omega
      exact hG j hj' _ (he ▸ gen1E_rep hv h₁ hj hσ)
    have hK2 : (qInstE I).H.comap ((bigPsi hv φ₁ φ₂).comp (MonoidHom.inr _ _)) = ⊤ := by
      refine genGroup_sub_top _ fun j hj τ hτ => ?_
      have hj' : I.gens1.length + j < (gensE I).length := by rw [gensE_length]; omega
      have he : (gensE I)[I.gens1.length + j] = gen2E I j := by
        rcases gensE_entry _ hj' with ⟨h1, -⟩ | ⟨-, -, he⟩
        · omega
        · simpa using he
      exact hG _ hj' _ (he ▸ gen2E_rep hv h₂ hj hτ)
    have e : x = (x.1, 1) * (1, x.2) := by simp
    rw [e, map_mul]
    refine Subgroup.mul_mem _ ?_ ?_
    · have : x.1 ∈ (qInstE I).H.comap ((bigPsi hv φ₁ φ₂).comp (MonoidHom.inl _ _)) := by
        rw [hK1]; trivial
      exact this
    · have : x.2 ∈ (qInstE I).H.comap ((bigPsi hv φ₁ φ₂).comp (MonoidHom.inr _ _)) := by
        rw [hK2]; trivial
      exact this

include hv h₁ h₂ in
theorem qHE_le_range : (qInstE I).H ≤ (bigPsi hv φ₁ φ₂).range := (qHE_eq hv h₁ h₂).le

/-- The inverse of `Ψ` on the group of `qInstE`. -/
noncomputable def piE : (qInstE I).H →* I.H1 × I.H2 :=
  (MonoidHom.ofInjective (bigPsi_injective hv φ₁ φ₂)).symm.toMonoidHom.comp
    (Subgroup.inclusion (qHE_le_range hv h₁ h₂))

theorem psi_piE (h : (qInstE I).H) : bigPsi hv φ₁ φ₂ (piE hv h₁ h₂ h) = h.1 := by
  have := (MonoidHom.ofInjective (bigPsi_injective hv φ₁ φ₂)).apply_symm_apply
    (Subgroup.inclusion (qHE_le_range hv h₁ h₂) h)
  exact congrArg Subtype.val this

theorem piE_eq {x : I.H1 × I.H2} {h : (qInstE I).H} (hx : h.1 = bigPsi hv φ₁ φ₂ x) :
    piE hv h₁ h₂ h = x :=
  bigPsi_injective hv φ₁ φ₂ ((psi_piE hv h₁ h₂ h).trans hx)

/-- The representations of the group of `qInstE` on `W₁` and `W₂`. -/
noncomputable def rhoE : (i : ℕ) → (qInstE I).H →*
    Matrix (Fin ((qInstE I).d i)) (Fin ((qInstE I).d i)) (ZMod I.field.p)
  | 0 => (Units.coeHom _).comp ((eGL hv.field I.n).comp
      (φ₁.comp ((MonoidHom.fst _ _).comp (piE hv h₁ h₂))))
  | 1 => (Units.coeHom _).comp ((eGL hv.field I.n).comp
      (φ₂.comp ((MonoidHom.snd _ _).comp (piE hv h₁ h₂))))
  | _ + 2 => 1

theorem rhoE_zero {x : I.H1 × I.H2} {h : (qInstE I).H} (hx : h.1 = bigPsi hv φ₁ φ₂ x) :
    (rhoE hv h₁ h₂ 0 h : Matrix (Fin (iA (dispI I))) (Fin (iA (dispI I))) (ZMod I.field.p)) =
      eHom hv.field I.n (φ₁ x.1 : Matrix (Fin I.n) (Fin I.n) I.field.K) := by
  show eHom hv.field I.n ((φ₁ (piE hv h₁ h₂ h).1 : GL _ _) : Matrix _ _ _) = _
  rw [piE_eq hv h₁ h₂ hx]

theorem rhoE_one {x : I.H1 × I.H2} {h : (qInstE I).H} (hx : h.1 = bigPsi hv φ₁ φ₂ x) :
    (rhoE hv h₁ h₂ 1 h : Matrix (Fin (iA (dispI I))) (Fin (iA (dispI I))) (ZMod I.field.p)) =
      eHom hv.field I.n (φ₂ x.2 : Matrix (Fin I.n) (Fin I.n) I.field.K) := by
  show eHom hv.field I.n ((φ₂ (piE hv h₁ h₂ h).2 : GL _ _) : Matrix _ _ _) = _
  rw [piE_eq hv h₁ h₂ hx]

/-- **The representations have the listed values.** -/
theorem rhoE_repOK : (qInstE I).RepOK (decFp (qInstE I).field.p) (rhoE hv h₁ h₂) := by
  intro i hi j hj σ hσ
  obtain ⟨x, hx, hcase⟩ := gensE_rep hv h₁ h₂ j hj
  have hσx : σ = bigPsi hv φ₁ φ₂ x := hσ.unique hx
  have hjl : j < (repsJ (dispI I)).length := by
    rw [repsJ_length]
    show j < I.comp1.length + I.comp2.length
    rw [hv.len1, hv.len2, ← gensE_length]; exact hj
  have hR : ((qInstE I).reps.map fun r => decMat (decFp (qInstE I).field.p) ((qInstE I).d i)
      ((qInstE I).d i) (r.getD i [])).getD j 1 = decMat (decFp I.field.p) ((qInstE I).d i)
      ((qInstE I).d i) (((repsJ (dispI I)).getD j []).getD i []) := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjl), List.getElem_map,
      List.getD_eq_getElem _ _ hjl]
    rfl
  rw [hR]
  have hjD : j < (dispI I).gens1.length + (dispI I).gens2.length := by
    show j < I.comp1.length + I.comp2.length
    rw [hv.len1, hv.len2, ← gensE_length]; exact hj
  have hi2 : i < 2 := hi
  rcases gen_entry (dispI_valid hv) j hjD with ⟨hd1, -, hr⟩ | ⟨hd2, hdl, -, hr⟩
  · rcases hcase with ⟨h1, hx2, hm⟩ | ⟨h2, hle, -, -⟩
    swap
    · exfalso; show False; have : I.comp1.length = I.gens1.length := hv.len1
      change j < I.comp1.length at hd1; omega
    rw [hr]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine (rhoE_zero hv h₁ h₂ hσx).trans ?_
      show _ = decMat (decFp I.field.p) (iA (dispI I)) (iA (dispI I))
        (eMat (dispI I) (dispI I).gens1[j])
      rw [eMat_dec (dispI_valid hv), hm]
      congr 2
      exact (List.getD_eq_getElem _ _ hd1)
    · refine (rhoE_one hv h₁ h₂ hσx).trans ?_
      show _ = decMat (decFp I.field.p) (iA (dispI I)) (iA (dispI I)) (idMatP I.field.p _)
      rw [decMat_idMatP, hx2, map_one, Units.val_one, map_one]
  · rcases hcase with ⟨h1, -, -⟩ | ⟨h2, hle, hx1, hm⟩
    · exfalso; have : I.comp1.length = I.gens1.length := hv.len1
      change I.comp1.length ≤ j at hdl; omega
    rw [hr]
    have hc1 : (dispI I).gens1.length = I.gens1.length := hv.len1
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine (rhoE_zero hv h₁ h₂ hσx).trans ?_
      show _ = decMat (decFp I.field.p) (iA (dispI I)) (iA (dispI I)) (idMatP I.field.p _)
      rw [decMat_idMatP, hx1, map_one, Units.val_one, map_one]
    · refine (rhoE_one hv h₁ h₂ hσx).trans ?_
      show _ = decMat (decFp I.field.p) (iA (dispI I)) (iA (dispI I))
        (eMat (dispI I) (dispI I).gens2[j - (dispI I).gens1.length])
      have hidx : (dispI I).gens2[j - (dispI I).gens1.length]'hd2 =
          I.comp2.getD (j - I.gens1.length) [] := by
        rw [List.getD_eq_getElem _ _ (by rw [hv.len2]; omega)]
        simp [hv.len1]
      rw [eMat_dec (dispI_valid hv), hm, hidx]

omit [Fact I.field.p.Prime] in
theorem qNE_top : (qInstE I).Nsp (decFp (qInstE I).field.p) = ⊤ := qN_top (I := dispI I)

omit [Fact I.field.p.Prime] in
theorem qPE_bot : (qInstE I).Psp (decFp (qInstE I).field.p) = ⊥ := qP_bot (I := dispI I)

omit [Fact I.field.p.Prime] in
theorem zeroE_cocycle (ρ : (i : ℕ) → (qInstE I).H →* Matrix (Fin ((qInstE I).d i))
    (Fin ((qInstE I).d i)) (ZMod (qInstE I).field.p)) :
    (qInstE I).CocycleOK (decFp (qInstE I).field.p) ρ (fun _ => 0) := by
  refine ⟨fun _ => Submodule.zero_mem _, fun _ _ => by simp, fun j _ _ _ => ?_⟩
  have : decVec (decFp (qInstE I).field.p) (qInstE I).D (((qInstE I).c).getD j []) = 0 := by
    funext k; simp [decVec, decFp]
  rw [this, sub_zero]
  exact Submodule.zero_mem _

end Gens

include hv in
/-- **`qInstE` is an instance of `def:QTMT-deg2`.** -/
theorem qInstE_valid : (qInstE I).ValidFp 2 := by
  obtain ⟨φ₁, h₁⟩ := hv.hom1
  obtain ⟨φ₂, h₂⟩ := hv.hom2
  obtain ⟨hp, hf, hq⟩ := qInst_valid (dispI_valid hv)
  refine ⟨hp, hf, ?_⟩
  exact
    { perms := gensE_ok hv h₁ h₂
      reps_len := by
        show (repsJ (dispI I)).length = (gensE I).length
        rw [repsJ_length, gensE_length]
        show I.comp1.length + I.comp2.length = _
        rw [hv.len1, hv.len2]
      reps_wf := hq.reps_wf
      rep := ⟨rhoE hv h₁ h₂, rhoE_repOK hv h₁ h₂⟩
      factors := hq.factors
      degree := hq.degree
      vecs_wf := hq.vecs_wf
      P_le_N := hq.P_le_N
      invariant := fun ρ _ h => ⟨by rw [qNE_top]; exact le_top, by
          rw [qPE_bot, Submodule.map_bot]⟩
      cocycle := fun ρ _ => ⟨fun _ => 0, zeroE_cocycle ρ⟩
      x_mem := hq.x_mem
      y_mem := hq.y_mem
      budget := hq.budget }

end GroupIso.F4Transp
