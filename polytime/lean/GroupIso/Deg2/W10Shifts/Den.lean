import GroupIso.Deg2.W8ClTwo.Defs
import GroupIso.Deg2.W9Forms.Ext

/-!
# The denominator of a characteristic-two target model inside a scalar-shift branch

In the extended Lean target model, the correlated relations `C` may involve the `ℓ`-lines of the `I_0`
coordinates. Inside a scalar-shift branch of Steps C3–C4 of the classical solver
(Subsubsection `family:projected-equation-construction`), an element `v` of
`W8ClTwo.locDenA` (the first copies of `T/A` and `I_0` lie in `A`, all other coordinates vanish)
lies in the denominator `⊕_j den_j + C` exactly when its tuple of `ℓ`-values lies in an
`F_p`-subspace computed from `C` (`den_iff_psi`).

* `sqCond k m J`: inside `T ⊕ T`, the sum of the denominator of the square model `k` and of
  `sqLocA k`: `A ⊕ 0` for `T/A` and for `I_0` with odd `m`, `A ⊕ Kω` for `I_0` with even `m`,
  `Kω ⊕ 0` for `T/Kω`, `0` for `T`;
* `sqPsi J (Y, Z) = ℓ(Y) - (Z J)_{00}`: on `A ⊕ Kω` it is `ℓ(Y) - b` for `Z = b ω`; it vanishes
  on the denominator of `I_0`;
* `condS`, `psiS`, `condDen`, `Psi`: the same for a summand and for a model;
* `den_iff_psi`: for `v ∈ locDenA`, `v ∈ ⊕_j den_j + C ↔ Psi v ∈ Psi (C ∩ condDen)`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W8ClTwo

noncomputable section

/-! ### Square models -/

section Square

variable {K : Type*} [Field K] {n : ℕ}

/-- **The denominator of a square model plus its part left to a branch** (`family:binary-target-models`, `family:projected-equation-construction`): `A ⊕ 0` for `T/A` and for `I_0` with odd `m`, `A ⊕ Kω` for `I_0` with even `m`,
`Kω ⊕ 0` for `T/Kω`, `0` for `T`. -/
def sqCond (k : SqKind) (m : ℕ) (J : Matrix (Fin n) (Fin n) K) :
    Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
  match k with
  | .T => ⊥
  | .TmodA => Submodule.prod altSub ⊥
  | .TmodOmega => Submodule.prod (K ∙ omegaMat J) ⊥
  | .I0 => if Even m then Submodule.prod altSub (K ∙ omegaMat J) else Submodule.prod altSub ⊥

/-- The corner entry `(Z J)_{00}` (`0` for `n = 0`): for `Z = b ω`, `ω = J⁻¹`, it is `b`. -/
def corner (J : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun Z := if h : 0 < n then (Z * J) ⟨0, h⟩ ⟨0, h⟩ else 0
  map_add' Z Z' := by
    split_ifs
    · simp [Matrix.add_mul]
    · simp
  map_smul' c Z := by
    split_ifs
    · simp
    · simp

/-- **The `ℓ`-value of an `I_0` coordinate modulo the scalar of the second copy**:
`(Y, Z) ↦ ℓ(Y) - (Z J)_{00}` (on the optional `I_0` coordinates). -/
def sqPsi (J : Matrix (Fin n) (Fin n) K) :
    (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K] K :=
  (ellMat J).comp (LinearMap.fst K _ _) - (corner J).comp (LinearMap.snd K _ _)

theorem sqPsi_apply (J : Matrix (Fin n) (Fin n) K) (Y Z : Matrix (Fin n) (Fin n) K) :
    sqPsi J (Y, Z) = ellMat J Y - corner J Z := rfl

theorem corner_omega {J : Matrix (Fin n) (Fin n) K} (hJ : IsUnit J.det) (h : 0 < n) :
    corner J (omegaMat J) = 1 := by
  simp only [corner, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h, omegaMat,
    Matrix.nonsing_inv_mul J hJ, Matrix.one_apply_eq]

theorem ellMat_zero_dim (J : Matrix (Fin 0) (Fin 0) K) (Y : Matrix (Fin 0) (Fin 0) K) :
    ellMat J Y = 0 := by
  simp [ellMat]

/-- **`ℓ` is onto from `A`** for a nondegenerate alternating Gram matrix on a nonzero space. -/
theorem exists_ell_eq {J : Matrix (Fin n) (Fin n) K} (hJ : Jᵀ = J) (hJd : ∀ x, J x x = 0)
    (hdet : IsUnit J.det) (h : 0 < n) (μ : K) : ∃ a ∈ altSub (K := K) (n := n), ellMat J a = μ := by
  set X : Matrix (Fin n) (Fin n) K := μ • (Matrix.single ⟨0, h⟩ ⟨0, h⟩ (1 : K) * J⁻¹) with hX
  refine ⟨X + Xᵀ, ⟨X, rfl⟩, ?_⟩
  rw [W9Forms.ellMat_sqX hJ hJd]
  have htr : ∑ x, ∑ y, X x y * J x y = Matrix.trace (X * Jᵀ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr, hJ, hX, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul J hdet,
    Matrix.mul_one, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one]

theorem sqDen_le_sqCond (k : SqKind) (m : ℕ) (J : Matrix (Fin n) (Fin n) K) :
    sqDen k m J ≤ sqCond k m J := by
  cases k with
  | T => exact le_rfl
  | TmodA => exact le_rfl
  | TmodOmega => exact le_rfl
  | I0 =>
    simp only [sqDen, sqCond]
    split_ifs with hm
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.mem_prod.2 ⟨ha, ?_⟩
      exact Submodule.mem_span_singleton.2 ⟨ellMat J a, rfl⟩
    · exact Submodule.prod_mono inf_le_left le_rfl

theorem sqLocA_le_sqCond (k : SqKind) (m : ℕ) (J : Matrix (Fin n) (Fin n) K) :
    sqLocA (K := K) (n := n) k ≤ sqCond k m J := by
  cases k with
  | T => exact bot_le
  | TmodA => exact le_rfl
  | TmodOmega => exact bot_le
  | I0 =>
    simp only [sqLocA, sqCond]
    split_ifs
    · exact Submodule.prod_mono le_rfl bot_le
    · exact le_rfl

/-- **Splitting `sqCond`**: every element is a denominator element plus an element of `sqLocA`. -/
theorem sqCond_decomp (k : SqKind) (m : ℕ) {J : Matrix (Fin n) (Fin n) K} (hJ : Jᵀ = J)
    (hJd : ∀ x, J x x = 0) (hdet : IsUnit J.det) {c} (hc : c ∈ sqCond k m J) :
    ∃ d ∈ sqDen k m J, c - d ∈ sqLocA (K := K) (n := n) k := by
  cases k with
  | T => exact ⟨c, hc, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | TmodA => exact ⟨c, hc, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | TmodOmega => exact ⟨c, hc, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | I0 =>
    simp only [sqCond] at hc
    split_ifs at hc with hm
    · obtain ⟨c₁, c₂⟩ := c
      obtain ⟨hc₁, hc₂⟩ := Submodule.mem_prod.1 hc
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 hc₂
      simp only at hc₁ hμ
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [sub_zero]
        refine Submodule.mem_prod.2 ⟨hc₁, ?_⟩
        rw [Submodule.mem_bot]
        exact Subsingleton.elim _ _
      obtain ⟨a, ha, hla⟩ := exists_ell_eq hJ hJd hdet hn μ
      refine ⟨(a, ellMat J a • omegaMat J), ?_, ?_⟩
      · simp only [sqDen, ite_eq_left hm, I0Den]
        exact ⟨a, ha, rfl⟩
      · refine Submodule.mem_prod.2 ⟨Submodule.sub_mem _ hc₁ ha, ?_⟩
        simp only [Prod.snd_sub, Submodule.mem_bot, hla, ← hμ, sub_self]
    · exact ⟨0, Submodule.zero_mem _, by rw [sub_zero]; exact hc⟩

/-- **`sqPsi` vanishes on the denominator of `I_0`**. -/
theorem sqPsi_den (m : ℕ) {J : Matrix (Fin n) (Fin n) K} (hdet : IsUnit J.det) {d}
    (hd : d ∈ sqDen .I0 m J) : sqPsi J d = 0 := by
  simp only [sqDen] at hd
  split_ifs at hd with hm
  · obtain ⟨a, ha, rfl⟩ := hd
    show sqPsi J (a, ellMat J a • omegaMat J) = 0
    rw [sqPsi_apply, map_smul, smul_eq_mul]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [ellMat_zero_dim, corner]
    · rw [corner_omega hdet hn, mul_one, sub_self]
  · obtain ⟨d₁, d₂⟩ := d
    obtain ⟨hd₁, hd₂⟩ := Submodule.mem_prod.1 hd
    rw [Submodule.mem_bot] at hd₂
    simp only at hd₁ hd₂
    rw [sqPsi_apply, hd₂, map_zero, sub_zero]
    exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd₁).2

/-- **An element of `sqLocA` with vanishing `sqPsi` is in the denominator of `I_0`**. -/
theorem sqPsi_loc (m : ℕ) (J : Matrix (Fin n) (Fin n) K) {w}
    (hw : w ∈ sqLocA (K := K) (n := n) .I0) (h0 : sqPsi J w = 0) : w ∈ sqDen .I0 m J := by
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨hw₁, hw₂⟩ := Submodule.mem_prod.1 hw
  rw [Submodule.mem_bot] at hw₂
  simp only at hw₁ hw₂
  subst hw₂
  rw [sqPsi_apply, map_zero, sub_zero] at h0
  simp only [sqDen]
  split_ifs
  · refine ⟨w₁, hw₁, ?_⟩
    simp [h0]
  · exact Submodule.mem_prod.2 ⟨Submodule.mem_inf.2 ⟨hw₁, h0⟩, (Submodule.mem_bot K).2 rfl⟩

end Square

/-! ### Summands -/

section Summand

variable (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]

/-- **The denominator plus the part left to a branch, for a summand**: `sqCond` of its square
model (kinds `2`–`5`), `0` for the full and Hermitian matrix summands. -/
def condS : AddSubgroup S.Amb :=
  match S.kind with
  | k + 2 => if h : S.a = S.b then
      ((sqCond (SumPres.sqKindOf k) (S.a / 2) S.formMat).toAddSubgroup).comap (S.sqView h)
    else ⊥
  | _ => ⊥

/-- **The `ℓ`-value of a summand**: `sqPsi` for an `I_0` summand, `0` otherwise. -/
def psiS : S.Amb →+ S.L :=
  if h : S.kind = 5 ∧ S.a = S.b then
    (sqPsi S.formMat).toAddMonoidHom.comp (S.sqView h.2)
  else 0

/-- The hypotheses on the Gram matrix of a summand of kind `4` or `5` (`SumPres.KindOK`). -/
def FormOK : Prop :=
  4 ≤ S.kind → S.formMatᵀ = S.formMat ∧ (∀ x, S.formMat x x = 0) ∧ IsUnit S.formMat.det

theorem den_le_condS : S.den ≤ condS S := by
  unfold SumPres.den condS
  rcases S.kind with _ | _ | k
  · exact le_rfl
  · exact le_rfl
  · simp only
    split_ifs with h
    · intro v hv
      exact sqDen_le_sqCond _ _ _ hv
    · exact le_rfl

theorem locDenAS_le_condS : locDenAS S ≤ condS S := by
  unfold locDenAS condS
  rcases S.kind with _ | _ | k
  · exact le_rfl
  · exact le_rfl
  · simp only
    split_ifs with h
    · intro v hv
      exact sqLocA_le_sqCond _ _ _ hv
    · exact le_rfl

theorem condS_decomp (hJ : FormOK S) {c : S.Amb} (hc : c ∈ condS S) :
    ∃ d ∈ S.den, c - d ∈ locDenAS S := by
  unfold FormOK at hJ
  unfold condS at hc
  unfold SumPres.den locDenAS
  rcases hk : S.kind with _ | _ | k
  · rw [hk] at hc; exact ⟨0, AddSubgroup.zero_mem _, by simpa using hc⟩
  · rw [hk] at hc; exact ⟨0, AddSubgroup.zero_mem _, by simpa using hc⟩
  · rw [hk] at hc
    simp only at hc ⊢
    split_ifs at hc ⊢ with h
    · rcases k with _ | _ | _ | k
      · exact ⟨c, hc, by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
      · exact ⟨c, hc, by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
      · exact ⟨c, hc, by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
      · obtain ⟨h1, h2, h3⟩ := hJ (by omega)
        obtain ⟨d', hd', hcd⟩ := sqCond_decomp .I0 (S.a / 2) h1 h2 h3 hc
        obtain ⟨d, rfl⟩ : ∃ d, S.sqView h d = d' := by
          refine ⟨(d'.1.submatrix id (Fin.cast h.symm), d'.2.submatrix id (Fin.cast h.symm)), ?_⟩
          ext <;> rfl
        refine ⟨d, hd', ?_⟩
        rw [AddSubgroup.mem_comap, map_sub]
        exact hcd
    · exact ⟨0, AddSubgroup.zero_mem _, by simpa using hc⟩

theorem psiS_den (hJ : FormOK S) {d : S.Amb} (hd : d ∈ S.den) : psiS S d = 0 := by
  unfold psiS
  split_ifs with h
  · obtain ⟨-, -, h3⟩ := hJ (by omega)
    unfold SumPres.den at hd
    rw [h.1] at hd
    simp only [dite_eq_left h.2] at hd
    exact sqPsi_den (S.a / 2) h3 hd
  · rfl

theorem psiS_loc (hk : S.kind ≤ 5) {w : S.Amb} (hw : w ∈ locDenAS S) (h0 : psiS S w = 0) :
    w ∈ S.den := by
  unfold locDenAS at hw
  unfold SumPres.den
  unfold psiS at h0
  rcases hkd : S.kind with _ | _ | k
  · rw [hkd] at hw; exact hw
  · rw [hkd] at hw; exact hw
  · rw [hkd] at hw
    simp only at hw ⊢
    split_ifs at hw ⊢ with h
    · rcases k with _ | _ | _ | k
      · exact hw
      · exact hw
      · exact (show sqLocA (K := S.L) (n := S.a) SqKind.TmodOmega ≤
          sqDen SqKind.TmodOmega (S.a / 2) S.formMat from bot_le) hw
      · have h5 : k = 0 := by omega
        subst h5
        rw [dite_eq_left ⟨hkd, h⟩] at h0
        exact sqPsi_loc (S.a / 2) S.formMat hw h0
    · exact hw

end Summand

/-! ### Models -/

section Model

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- **The denominator plus the part left to a branch, for a model**: `⊕_j condS_j`
(`= ⊕_j den_j + locDenA`). -/
def condDen : AddSubgroup M.Amb := AddSubgroup.pi Set.univ fun j => condS (M.S j)

/-- **The `ℓ`-values of the `I_0` coordinates**: `v ↦ (psiS_j v_j)_j`. -/
def Psi : M.Amb →+ ∀ j, (M.S j).L :=
  AddMonoidHom.pi fun j => (psiS (M.S j)).comp (Pi.evalAddMonoidHom (fun j => (M.S j).Amb) j)

theorem Psi_apply (v : M.Amb) (j : Fin M.s) : Psi M v j = psiS (M.S j) (v j) := rfl

/-- **The denominator inside a branch**: for `v ∈ locDenA`, `v` lies in
`⊕_j den_j + C` exactly when its `ℓ`-values are those of an element of `C ∩ condDen`. -/
theorem den_iff_psi (hk : ∀ j, (M.S j).kind ≤ 5) (hJ : ∀ j, FormOK (M.S j)) (P : ℕ) {v : M.Amb}
    (hv : v ∈ locDenA M) :
    v ∈ M.den P ↔ Psi M v ∈ (M.relSub P ⊓ condDen M).map (Psi M) := by
  constructor
  · intro h
    obtain ⟨d, hd, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 h
    refine ⟨c, ⟨hc, fun j _ => ?_⟩, ?_⟩
    · have e : c j = (d + c) j - d j := by simp
      rw [e]
      exact AddSubgroup.sub_mem _ (locDenAS_le_condS _ (hv j (Set.mem_univ _)))
        (den_le_condS _ (hd j (Set.mem_univ _)))
    · rw [map_add]
      refine (zero_add _).symm.trans (congrArg (· + Psi M c) ?_).symm
      funext j
      exact psiS_den _ (hJ j) (hd j (Set.mem_univ _))
  · rintro ⟨c, ⟨hc, hcd⟩, hcv⟩
    have hdec : ∀ j, ∃ d ∈ (M.S j).den, c j - d ∈ locDenAS (M.S j) :=
      fun j => condS_decomp _ (hJ j) (hcd j (Set.mem_univ _))
    choose d hd hde using hdec
    have hdD : d ∈ AddSubgroup.pi Set.univ fun j => (M.S j).den := fun j _ => hd j
    have he : c - d ∈ locDenA M := fun j _ => hde j
    have hw : v - (c - d) ∈ locDenA M := AddSubgroup.sub_mem _ hv he
    have hPd : Psi M d = 0 := funext fun j => psiS_den _ (hJ j) (hd j)
    have hPw : Psi M (v - (c - d)) = 0 := by
      simp only [map_sub, hcv, hPd, sub_zero, sub_self]
    have hwD : v - (c - d) ∈ AddSubgroup.pi Set.univ fun j => (M.S j).den := fun j _ =>
      psiS_loc _ (hk j) (hw j (Set.mem_univ _)) (congrFun hPw j)
    have e : v = (v - (c - d) - d) + c := by abel
    rw [e]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (AddSubgroup.sub_mem _ hwD hdD))
      (AddSubgroup.mem_sup_right hc)

end Model

end

end GroupIso.W10Shifts
