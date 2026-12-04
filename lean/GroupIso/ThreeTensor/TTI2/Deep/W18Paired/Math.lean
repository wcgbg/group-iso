import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Math

/-!
# The patterns with at least two pairs: compressed scalar parts of the contraction operators

The algebra behind the extraction of the scalar pairing parameters in the self-dual and mixed
general-linear patterns of `tensor:affine-reduction` (proof of `tensor:affine-reduction`), with the projected operators of `tensor:projected-pairing-contractions` (statement of `tensor:projected-pairing-contractions`, proof of `tensor:projected-pairing-contractions`) and the explicitly tested domain of
`tensor:scalar-pairing-extraction` (statement of `tensor:scalar-pairing-extraction`, proof of `tensor:G7-proof`), in
the abstract setting of `TTI2/Deep/W17Bal/Math.lean` (slices along one argument `i` whose pair
`(j, l)` is paired by `N₀`, the commutant `𝕂` of `A(D)`, the action `act`, the contractions
`con`).

When further pairs are paired, the pairing submodule also contains the insertions `Jl`, `Jj`
of the other pairs (`(i, j)` paired, inserted at `l`; `(i, l)` paired, inserted at `j`). Their
contractions `T(ξ)` with a mark `ξ` have their columns in a small subspace `U_ξ` (for `Jl`) or
vanish on a subspace `W_ξ` of small codimension (for `Jj`). The paper removes them with the
projections `P_v` of the marks (`tensor:removing-pairing-terms-from-marked-contractions`, `tensor:projected-pairing-contractions`: the added pairing terms are
killed by the projections); here the operator of a mark is measured modulo them:

* `Uof Jl ξ`: the span of the columns of the contractions of `Jl`; `Wof Jj ξ`: the common kernel
  of the contractions of `Jj`;
* `defect U W X = dim(X(W) + U) + codim W`: a bound for the rank of `X` (`rank_le_defect`) that
  does not change when `X` moves by an operator mapping `W` into `U` (`defect_add_null`), is
  invariant under the action (`defect_conj`, with `Uof_act`, `Wof_act`) and under nonzero scalars
  (`defect_smul`);
* `Good2`, `Om2`: the operator of every mark is a scalar `c ∈ 𝕂` (times `N₀`) up to defect below
  `a/3`;
* `cOf2`, `piT2`: the scalar is unique and linear in the mark, and `piT2 T` (slices
  `c_T(e_k) N₀`) is the scalar pairing parameter;
* `om2_act`, `piT2_act`, `om2_addJ`, `piT2_addJ`, `piT2_inJ`: the laws
  `(tensor:g7-constructed-extraction)` (`tensor:g7-constructed-extraction`), for the translations by the main
  pairing submodule `InJ` and by the insertions of the other pairs (`Oth`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Matrix Module GroupIso.W16Jz
open GroupIso.W17Bal (Ten con act actM Setting InJ con_add con_add_left con_smul_left ten_ext
  con_act mark_surj rank_add_le' rank_sub_le' rank_smul' rank_mul_N₀ eq_zero_of_rank exists_kappa
  conj_mem_comm con_mem_pair exists_scalar con_single)

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}

/-! ### The defect -/

/-- **The defect** `dim(X(W) + U) + codim W` of `X` relative to `U ≤ K^a` and `W ≤ K^b`. -/
noncomputable def defect (U : Submodule K (Fin a → K)) (W : Submodule K (Fin b → K))
    (X : Matrix (Fin a) (Fin b) K) : ℕ :=
  finrank K ↥(W.map X.mulVecLin ⊔ U) + (b - finrank K W)

/-- **The rank is at most the defect.** -/
theorem rank_le_defect (U : Submodule K (Fin a → K)) (W : Submodule K (Fin b → K))
    (X : Matrix (Fin a) (Fin b) K) : X.rank ≤ defect U W X := by
  obtain ⟨Cc, hC⟩ := Submodule.exists_isCompl W
  have h1 : LinearMap.range X.mulVecLin = W.map X.mulVecLin ⊔ Cc.map X.mulVecLin := by
    rw [← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  have h2 := Submodule.finrank_add_eq_of_isCompl hC
  rw [finrank_fin_fun] at h2
  unfold Matrix.rank defect
  rw [h1]
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (W.map X.mulVecLin) (Cc.map X.mulVecLin)
  have h4 := Submodule.finrank_mono (le_sup_left : W.map X.mulVecLin ≤ W.map X.mulVecLin ⊔ U)
  have h5 := Submodule.finrank_map_le X.mulVecLin Cc
  omega

/-- **An operator mapping `W` into `U` does not change the defect.** -/
theorem defect_add_null {U : Submodule K (Fin a → K)} {W : Submodule K (Fin b → K)}
    (X : Matrix (Fin a) (Fin b) K) {N : Matrix (Fin a) (Fin b) K} (hN : ∀ v ∈ W, N *ᵥ v ∈ U) :
    defect U W (X + N) = defect U W X := by
  have e : W.map (X + N).mulVecLin ⊔ U = W.map X.mulVecLin ⊔ U := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨v, hv, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hv))
        (Submodule.mem_sup_right (hN v hv))
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨v, hv, rfl⟩
      have e : X *ᵥ v = (X + N) *ᵥ v - N *ᵥ v := by rw [Matrix.add_mulVec]; abel
      rw [Matrix.mulVecLin_apply, e]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hv))
        (Submodule.mem_sup_right (hN v hv))
  unfold defect
  rw [e]

theorem mulVecLin_injective {n : ℕ} {P P' : Matrix (Fin n) (Fin n) K} (h : P' * P = 1) :
    Function.Injective P.mulVecLin := fun v w e => by
  have := congrArg (fun u => P' *ᵥ u) e
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem finrank_map_inj {n : ℕ} {P P' : Matrix (Fin n) (Fin n) K} (h : P' * P = 1)
    (S : Submodule K (Fin n → K)) : finrank K ↥(S.map P.mulVecLin) = finrank K S :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mulVecLin_injective h) S)).symm

/-- **The defect is invariant under the action**: for invertible `P` and `R` with `R Q = 1`,
`defect (P U) (Q W) (P X R) = defect U W X`. -/
theorem defect_conj {U : Submodule K (Fin a → K)} {W : Submodule K (Fin b → K)}
    (X : Matrix (Fin a) (Fin b) K) {P P' : Matrix (Fin a) (Fin a) K} (hP : P' * P = 1)
    {R Q : Matrix (Fin b) (Fin b) K} (hRQ : R * Q = 1) :
    defect (U.map P.mulVecLin) (W.map Q.mulVecLin) (P * X * R) = defect U W X := by
  have e : (W.map Q.mulVecLin).map (P * X * R).mulVecLin ⊔ U.map P.mulVecLin =
      (W.map X.mulVecLin ⊔ U).map P.mulVecLin := by
    rw [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 2
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hRQ, Matrix.mul_one]
  unfold defect
  rw [e, finrank_map_inj hP, finrank_map_inj hRQ]

/-- **The defect is invariant under nonzero scalars.** -/
theorem defect_smul (U : Submodule K (Fin a → K)) (W : Submodule K (Fin b → K))
    (X : Matrix (Fin a) (Fin b) K) {r : K} (hr : r ≠ 0) : defect U W (r • X) = defect U W X := by
  have e : W.map (r • X).mulVecLin = W.map X.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
      exact Submodule.mem_map_of_mem (W.smul_mem r hv)
    · rintro _ ⟨v, hv, rfl⟩
      have e : X *ᵥ v = (r • X) *ᵥ (r⁻¹ • v) := by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
      rw [Matrix.mulVecLin_apply, e]
      exact Submodule.mem_map_of_mem (W.smul_mem _ hv)
  unfold defect
  rw [e]

/-! ### The subspaces of the other pairs -/

/-- **The column space of the contractions of `Jl`** at the mark `ξ`. -/
def Uof (Jl : Set (Ten K m a b)) (ξ : Fin m → K) : Submodule K (Fin a → K) :=
  Submodule.span K {u | ∃ T ∈ Jl, ∃ v, u = con T ξ *ᵥ v}

/-- **The common kernel of the contractions of `Jj`** at the mark `ξ`. -/
def Wof (Jj : Set (Ten K m a b)) (ξ : Fin m → K) : Submodule K (Fin b → K) where
  carrier := {v | ∀ T ∈ Jj, con T ξ *ᵥ v = 0}
  add_mem' := fun {v w} hv hw T hT => by rw [Matrix.mulVec_add, hv T hT, hw T hT, add_zero]
  zero_mem' := fun T _ => Matrix.mulVec_zero _
  smul_mem' := fun c v hv T hT => by rw [Matrix.mulVec_smul, hv T hT, smul_zero]

theorem mem_Wof {Jj : Set (Ten K m a b)} {ξ : Fin m → K} {v : Fin b → K} :
    v ∈ Wof Jj ξ ↔ ∀ T ∈ Jj, con T ξ *ᵥ v = 0 := Iff.rfl

/-- **The insertions of the other pairs**: tensors whose contractions map `W_ξ` into `U_ξ`. -/
def Oth (Jl Jj : Set (Ten K m a b)) (T : Ten K m a b) : Prop :=
  ∀ ξ, ∀ v ∈ Wof Jj ξ, con T ξ *ᵥ v ∈ Uof Jl ξ

/-- `Oth` as a submodule. -/
def othSub (Jl Jj : Set (Ten K m a b)) : Submodule K (Ten K m a b) where
  carrier := {T | Oth Jl Jj T}
  add_mem' := fun {T T'} hT hT' ξ v hv => by
    rw [con_add, Matrix.add_mulVec]; exact Submodule.add_mem _ (hT ξ v hv) (hT' ξ v hv)
  zero_mem' := fun ξ v _ => by
    have : con (0 : Ten K m a b) ξ = 0 := by simp [con]
    rw [this, Matrix.zero_mulVec]; exact Submodule.zero_mem _
  smul_mem' := fun c T hT ξ v hv => by
    have : con (c • T) ξ = c • con T ξ := by simp [con, Finset.smul_sum, smul_smul, mul_comm]
    rw [this, Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ (hT ξ v hv)

theorem oth_of_l {Jl Jj : Set (Ten K m a b)} {T : Ten K m a b} (hT : T ∈ Jl) : Oth Jl Jj T :=
  fun _ v _ => Submodule.subset_span ⟨T, hT, v, rfl⟩

theorem oth_of_j {Jl Jj : Set (Ten K m a b)} {T : Ten K m a b} (hT : T ∈ Jj) : Oth Jl Jj T :=
  fun _ v hv => by rw [hv T hT]; exact Submodule.zero_mem _

/-! ### The action on the subspaces -/

section Act

variable (Cm : G →* Matrix (Fin m) (Fin m) K) (A : G →* Matrix (Fin a) (Fin a) K)
  (B : G →* Matrix (Fin b) (Fin b) K)

/-- The contraction of a transformed tensor at an arbitrary mark. -/
theorem con_act' (h : G) (T : Ten K m a b) (ξ : Fin m → K) :
    con (act Cm A B h T) ξ = A h * con T ((Cm h)ᵀ *ᵥ ξ) * (B h)ᵀ := by
  conv_lhs => rw [← mark_surj Cm h ξ]
  exact con_act Cm A B h T _

/-- **The action is an action.** -/
theorem act_mul (h h' : G) (T : Ten K m a b) :
    act Cm A B h (act Cm A B h' T) = act Cm A B (h * h') T := by
  refine ten_ext fun ξ => ?_
  rw [con_act', con_act', con_act', map_mul, map_mul, map_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

theorem act_one (T : Ten K m a b) : act Cm A B 1 T = T := by
  refine ten_ext fun ξ => ?_
  rw [con_act', map_one, map_one, map_one]
  simp only [Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mul, Matrix.mul_one]

theorem act_inv_act (h : G) (T : Ten K m a b) : act Cm A B h (act Cm A B h⁻¹ T) = T := by
  rw [act_mul, mul_inv_cancel, act_one]

variable {Cm A B}

/-- The column spaces are carried by `A(h)`. -/
theorem Uof_act {Jl : Set (Ten K m a b)} (hJ : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (h : G)
    (ξ : Fin m → K) : Uof Jl ((Cm h⁻¹)ᵀ *ᵥ ξ) = (Uof Jl ξ).map (A h).mulVecLin := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, v, rfl⟩
    rw [← act_inv_act Cm A B h T, con_act]
    refine ⟨con (act Cm A B h⁻¹ T) ξ *ᵥ ((B h)ᵀ *ᵥ v),
      Submodule.subset_span ⟨_, hJ _ T hT, _, rfl⟩, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [Uof, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨T, hT, v, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨_, hJ h T hT, (B h⁻¹)ᵀ *ᵥ v, ?_⟩
    rw [con_act, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul,
      inv_mul_hom B h, Matrix.transpose_one, Matrix.mul_one, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]

/-- The common kernels are carried by `B(h⁻¹)ᵀ`. -/
theorem Wof_act {Jj : Set (Ten K m a b)} (hJ : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj) (h : G)
    (ξ : Fin m → K) : Wof Jj ((Cm h⁻¹)ᵀ *ᵥ ξ) = (Wof Jj ξ).map ((B h⁻¹)ᵀ).mulVecLin := by
  apply le_antisymm
  · intro v hv
    refine ⟨(B h)ᵀ *ᵥ v, fun T hT => ?_, ?_⟩
    · have e := hv _ (hJ h T hT)
      rw [con_act, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e
      have := mulVecLin_injective (inv_mul_hom A h) (a₁ := con T ξ *ᵥ ((B h)ᵀ *ᵥ v)) (a₂ := 0)
        (by simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_zero] using e)
      exact this
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, mul_inv_hom B h,
        Matrix.transpose_one, Matrix.one_mulVec]
  · rintro _ ⟨w, hw, rfl⟩ T hT
    rw [← act_inv_act Cm A B h T, con_act, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, inv_mul_hom B h,
      Matrix.transpose_one, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hw _ (hJ _ T hT), Matrix.mulVec_zero]

omit [Group G] in
theorem Uof_smul (Jl : Set (Ten K m a b)) {r : K} (hr : r ≠ 0) (ξ : Fin m → K) :
    Uof Jl (r • ξ) = Uof Jl ξ := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, v, rfl⟩
    rw [con_smul_left, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
    exact Submodule.subset_span ⟨T, hT, _, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, v, rfl⟩
    refine Submodule.subset_span ⟨T, hT, r⁻¹ • v, ?_⟩
    rw [con_smul_left, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hr,
      one_smul]

omit [Group G] in
theorem Wof_smul (Jj : Set (Ten K m a b)) {r : K} (hr : r ≠ 0) (ξ : Fin m → K) :
    Wof Jj (r • ξ) = Wof Jj ξ := by
  ext v
  simp only [mem_Wof, con_smul_left, Matrix.smul_mulVec, smul_eq_zero, hr, false_or]

end Act

omit [Group G] in
theorem defect_zero_mark (Jl Jj : Set (Ten K m a b)) (T : Ten K m a b) :
    defect (Uof Jl 0) (Wof Jj 0) (con T 0) = 0 := by
  have hc : ∀ T' : Ten K m a b, con T' 0 = 0 := fun T' => by simp [con]
  have hU : Uof Jl 0 = ⊥ := by
    refine le_bot_iff.1 (Submodule.span_le.2 ?_)
    rintro _ ⟨T', -, v, rfl⟩
    rw [hc, Matrix.zero_mulVec]; exact Submodule.zero_mem _
  have hW : Wof Jj 0 = ⊤ := by
    ext v; simp only [mem_Wof, hc, Matrix.zero_mulVec, implies_true, Submodule.mem_top]
  unfold defect
  rw [hU, hW, hc, finrank_top, finrank_fin_fun, Nat.sub_self, add_zero]
  have : Submodule.map (0 : Matrix (Fin a) (Fin b) K).mulVecLin ⊤ ⊔ ⊥ = ⊥ := by
    rw [sup_bot_eq]
    refine le_bot_iff.1 ?_
    rintro _ ⟨v, -, rfl⟩
    simp
  rw [this, finrank_bot]

/-! ### The domain and the scalar parts -/

/-- **The operator of `ξ` is the scalar `c` up to defect below `a/3`**:
`3 defect(T(ξ) - c N₀) < a`, relative to `U_ξ` and `W_ξ`. -/
def Good2 (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b)
    (ξ : Fin m → K) (c : Matrix (Fin a) (Fin a) K) : Prop :=
  3 * defect (Uof Jl ξ) (Wof Jj ξ) (con T ξ - c * N₀) < a

variable (D : Subgroup G)

/-- **The domain**: every mark has a scalar of the commutant `𝕂`. -/
def Om2 (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) : Set (Ten K m a b) :=
  {T | ∀ ξ, ∃ c ∈ commSub D A, Good2 Jl Jj N₀ T ξ c}

variable {Cm : G →* Matrix (Fin m) (Fin m) K} {A : G →* Matrix (Fin a) (Fin a) K}
  {B : G →* Matrix (Fin b) (Fin b) K} {D} {N₀ : Matrix (Fin a) (Fin b) K}
  {Jl Jj : Set (Ten K m a b)}

/-- **The pairing submodule with the other pairs**: a main part with invariant pairings as slices
and a part from the other pairs. -/
def InJ2 (A : G →* Matrix (Fin a) (Fin a) K) (B : G →* Matrix (Fin b) (Fin b) K)
    (D : Subgroup G) (Jl Jj : Set (Ten K m a b)) (T : Ten K m a b) : Prop :=
  ∃ j₁ j₂, InJ A B D j₁ ∧ Oth Jl Jj j₂ ∧ T = j₁ + j₂

variable (hS : Setting D A B N₀)
include hS

/-- **The scalar is unique.** -/
theorem good2_unique {T : Ten K m a b} {ξ : Fin m → K} {c c' : Matrix (Fin a) (Fin a) K}
    (hc : c ∈ commSub D A) (hc' : c' ∈ commSub D A) (h : Good2 Jl Jj N₀ T ξ c)
    (h' : Good2 Jl Jj N₀ T ξ c') : c = c' := by
  have hd : (c' - c) * N₀ = (con T ξ - c * N₀) - (con T ξ - c' * N₀) := by
    rw [Matrix.sub_mul]; abel
  have hr := rank_sub_le' (con T ξ - c * N₀) (con T ξ - c' * N₀)
  have h1 := rank_le_defect (Uof Jl ξ) (Wof Jj ξ) (con T ξ - c * N₀)
  have h2 := rank_le_defect (Uof Jl ξ) (Wof Jj ξ) (con T ξ - c' * N₀)
  rw [← hd] at hr
  unfold Good2 at h h'
  exact (sub_eq_zero.1 (eq_zero_of_rank hS ((commSub D A).sub_mem hc' hc) (by omega))).symm

omit hS in
open Classical in
/-- **The scalar part** `c_T(ξ)` of the operator of `ξ` (zero if there is none). -/
noncomputable def cOf2 (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b)
    (ξ : Fin m → K) : Matrix (Fin a) (Fin a) K :=
  if h : ∃ c ∈ commSub D A, Good2 Jl Jj N₀ T ξ c then Classical.choose h else 0

omit hS in
theorem cOf2_spec {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (ξ : Fin m → K) :
    cOf2 D A Jl Jj N₀ T ξ ∈ commSub D A ∧ Good2 Jl Jj N₀ T ξ (cOf2 D A Jl Jj N₀ T ξ) := by
  unfold cOf2
  rw [dite_eq_left (hT ξ)]
  exact Classical.choose_spec (hT ξ)

theorem cOf2_eq {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) {ξ : Fin m → K}
    {c : Matrix (Fin a) (Fin a) K} (hc : c ∈ commSub D A) (h : Good2 Jl Jj N₀ T ξ c) :
    cOf2 D A Jl Jj N₀ T ξ = c :=
  good2_unique hS (cOf2_spec hT ξ).1 hc (cOf2_spec hT ξ).2 h

/-- **The scalar part is additive in the mark.** -/
theorem cOf2_add {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (ξ ξ' : Fin m → K) :
    cOf2 D A Jl Jj N₀ T (ξ + ξ') = cOf2 D A Jl Jj N₀ T ξ + cOf2 D A Jl Jj N₀ T ξ' := by
  obtain ⟨h1, g1⟩ := cOf2_spec hT (ξ + ξ')
  obtain ⟨h2, g2⟩ := cOf2_spec hT ξ
  obtain ⟨h3, g3⟩ := cOf2_spec hT ξ'
  set c1 := cOf2 D A Jl Jj N₀ T (ξ + ξ')
  set c2 := cOf2 D A Jl Jj N₀ T ξ
  set c3 := cOf2 D A Jl Jj N₀ T ξ'
  have hd : (c1 - (c2 + c3)) * N₀ =
      (con T ξ - c2 * N₀) + (con T ξ' - c3 * N₀) - (con T (ξ + ξ') - c1 * N₀) := by
    rw [con_add_left, Matrix.sub_mul, Matrix.add_mul]; abel
  have hr := rank_sub_le' ((con T ξ - c2 * N₀) + (con T ξ' - c3 * N₀))
    (con T (ξ + ξ') - c1 * N₀)
  have hr' := rank_add_le' (con T ξ - c2 * N₀) (con T ξ' - c3 * N₀)
  have k1 := rank_le_defect (Uof Jl (ξ + ξ')) (Wof Jj (ξ + ξ')) (con T (ξ + ξ') - c1 * N₀)
  have k2 := rank_le_defect (Uof Jl ξ) (Wof Jj ξ) (con T ξ - c2 * N₀)
  have k3 := rank_le_defect (Uof Jl ξ') (Wof Jj ξ') (con T ξ' - c3 * N₀)
  rw [← hd] at hr
  unfold Good2 at g1 g2 g3
  exact sub_eq_zero.1 (eq_zero_of_rank hS ((commSub D A).sub_mem h1 ((commSub D A).add_mem h2 h3))
    (by omega))

/-- **The scalar part is homogeneous in the mark.** -/
theorem cOf2_smul {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (r : K) (ξ : Fin m → K) :
    cOf2 D A Jl Jj N₀ T (r • ξ) = r • cOf2 D A Jl Jj N₀ T ξ := by
  obtain ⟨h2, g2⟩ := cOf2_spec hT ξ
  refine cOf2_eq hS hT ((commSub D A).smul_mem h2 r) ?_
  unfold Good2 at g2 ⊢
  by_cases hr : r = 0
  · subst hr
    rw [zero_smul, zero_smul, Matrix.zero_mul, sub_zero, defect_zero_mark]
    omega
  · rw [Uof_smul Jl hr, Wof_smul Jj hr, con_smul_left, Matrix.smul_mul, ← smul_sub,
      defect_smul _ _ _ hr]
    exact g2

/-- The scalar part is the combination of the scalar parts of the unit marks. -/
theorem cOf2_eq_sum {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (ξ : Fin m → K) :
    cOf2 D A Jl Jj N₀ T ξ = ∑ k, ξ k • cOf2 D A Jl Jj N₀ T (Pi.single k 1) := by
  have hξ : ξ = ∑ k, ξ k • (Pi.single k 1 : Fin m → K) := by
    funext j; simp [Pi.single_apply]
  conv_lhs => rw [hξ]
  have key : ∀ s : Finset (Fin m),
      cOf2 D A Jl Jj N₀ T (∑ k ∈ s, ξ k • (Pi.single k 1 : Fin m → K)) =
        ∑ k ∈ s, ξ k • cOf2 D A Jl Jj N₀ T (Pi.single k 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := cOf2_smul hS hT 0 0
      rwa [zero_smul, zero_smul] at this
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, cOf2_add hS hT, cOf2_smul hS hT, ih]
  exact key Finset.univ

omit hS in
/-- **The scalar pairing parameter**: the tensor with slices `c_T(e_k) N₀`. -/
noncomputable def piT2 (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) :
    Ten K m a b :=
  fun k => cOf2 D A Jl Jj N₀ T (Pi.single k 1) * N₀

/-- The contractions of `piT2 T` are `c_T(ξ) N₀`. -/
theorem con_piT2 {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (ξ : Fin m → K) :
    con (piT2 D A Jl Jj N₀ T) ξ = cOf2 D A Jl Jj N₀ T ξ * N₀ := by
  rw [cOf2_eq_sum hS hT ξ, Matrix.sum_mul]
  simp only [con, piT2, Matrix.smul_mul]

/-- **`piT2 T` lies in the main pairing submodule.** -/
theorem piT2_inJ {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) :
    InJ A B D (piT2 D A Jl Jj N₀ T) :=
  fun _ => mul_mem_pair hS.mem (cOf2_spec hT _).1

/-! ### Equivariance -/

variable (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)
include hJl hJj

omit hS in
/-- The transported scalar. -/
theorem conj_good2 {T : Ten K m a b} {ξ : Fin m → K} {c κ : Matrix (Fin a) (Fin a) K}
    (h : G) (hκ : A h * N₀ * (B h)ᵀ = κ * N₀) (hg : Good2 Jl Jj N₀ T ξ c) :
    Good2 Jl Jj N₀ (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ ξ) (A h * c * A h⁻¹ * κ) := by
  unfold Good2 at hg ⊢
  have e : con (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ ξ) - A h * c * A h⁻¹ * κ * N₀ =
      A h * (con T ξ - c * N₀) * (B h)ᵀ := by
    rw [con_act, Matrix.mul_assoc (A h * c * A h⁻¹) κ N₀, ← hκ]
    have hAA : A h⁻¹ * A h = 1 := inv_mul_hom A h
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc A h * c * A h⁻¹ * (A h * N₀ * (B h)ᵀ) = A h * c * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = A h * (c * N₀) * (B h)ᵀ := by rw [hAA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hRQ : (B h)ᵀ * (B h⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, inv_mul_hom B h, Matrix.transpose_one]
  rw [e, Uof_act hJl h ξ, Wof_act hJj h ξ, defect_conj _ (inv_mul_hom A h) hRQ]
  exact hg

/-- **The domain is preserved by the action.** -/
theorem om2_act {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (h : G) :
    act Cm A B h T ∈ Om2 D A Jl Jj N₀ := by
  intro ξ'
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  obtain ⟨c, hc, hg⟩ := hT ((Cm h)ᵀ *ᵥ ξ')
  refine ⟨A h * c * A h⁻¹ * κ, (commSub D A).mul_mem (conj_mem_comm hS h hc) hκ, ?_⟩
  have := conj_good2 hJl hJj h e hg
  rwa [mark_surj] at this

/-- **`piT2` is equivariant.** -/
theorem piT2_act {T : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (h : G) :
    piT2 D A Jl Jj N₀ (act Cm A B h T) = act Cm A B h (piT2 D A Jl Jj N₀ T) := by
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  have hT' := om2_act hS hJl hJj hT h
  refine ten_ext fun ξ' => ?_
  obtain ⟨hc, hg⟩ := cOf2_spec hT ((Cm h)ᵀ *ᵥ ξ')
  have hg' := conj_good2 hJl hJj h e hg
  rw [mark_surj] at hg'
  rw [con_piT2 hS hT', cOf2_eq hS hT' ((commSub D A).mul_mem (conj_mem_comm hS h hc) hκ) hg']
  conv_rhs => rw [← mark_surj Cm h ξ', con_act, con_piT2 hS hT]
  rw [Matrix.mul_assoc _ κ N₀, ← e]
  have hAA : A h⁻¹ * A h = 1 := inv_mul_hom A h
  calc A h * cOf2 D A Jl Jj N₀ T ((Cm h)ᵀ *ᵥ ξ') * A h⁻¹ * (A h * N₀ * (B h)ᵀ) =
        A h * cOf2 D A Jl Jj N₀ T ((Cm h)ᵀ *ᵥ ξ') * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hAA, Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit hJl hJj

/-! ### The pairing submodule -/

omit hS in
/-- The shifted scalar. -/
theorem good2_add {T j : Ten K m a b} {ξ : Fin m → K} {c s : Matrix (Fin a) (Fin a) K}
    {N : Matrix (Fin a) (Fin b) K} (hN : ∀ v ∈ Wof Jj ξ, N *ᵥ v ∈ Uof Jl ξ)
    (hs : con j ξ = s * N₀ + N) (hg : Good2 Jl Jj N₀ T ξ c) :
    Good2 Jl Jj N₀ (T + j) ξ (c + s) := by
  unfold Good2 at hg ⊢
  rw [con_add, hs, Matrix.add_mul,
    show con T ξ + (s * N₀ + N) - (c * N₀ + s * N₀) = (con T ξ - c * N₀) + N by abel,
    defect_add_null _ hN]
  exact hg

/-- The contraction of an element of the pairing submodule. -/
theorem con_inJ2 {j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) (ξ : Fin m → K) :
    ∃ s ∈ commSub D A, ∃ N : Matrix (Fin a) (Fin b) K,
      (∀ v ∈ Wof Jj ξ, N *ᵥ v ∈ Uof Jl ξ) ∧ con j ξ = s * N₀ + N := by
  obtain ⟨j₁, j₂, h₁, h₂, rfl⟩ := hj
  obtain ⟨s, hs, e⟩ := exists_scalar hS (con_mem_pair h₁ ξ)
  exact ⟨s, hs, con j₂ ξ, h₂ ξ, by rw [con_add, e]⟩

/-- **The domain is preserved by the pairing submodule.** -/
theorem om2_addJ {T j : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (hj : InJ2 A B D Jl Jj j) :
    T + j ∈ Om2 D A Jl Jj N₀ := by
  intro ξ
  obtain ⟨s, hs, N, hN, e⟩ := con_inJ2 hS hj ξ
  obtain ⟨c, hc, hg⟩ := hT ξ
  exact ⟨c + s, (commSub D A).add_mem hc hs, good2_add hN e hg⟩

/-- **`piT2` shifts by the main pairing submodule and is unchanged by the other pairs.** -/
theorem piT2_addJ {T j₁ j₂ : Ten K m a b} (hT : T ∈ Om2 D A Jl Jj N₀) (h₁ : InJ A B D j₁)
    (h₂ : Oth Jl Jj j₂) : piT2 D A Jl Jj N₀ (T + (j₁ + j₂)) = piT2 D A Jl Jj N₀ T + j₁ := by
  have hj : InJ2 A B D Jl Jj (j₁ + j₂) := ⟨j₁, j₂, h₁, h₂, rfl⟩
  have hT' := om2_addJ hS hT hj
  refine ten_ext fun ξ => ?_
  obtain ⟨s, hs, e⟩ := exists_scalar hS (con_mem_pair h₁ ξ)
  obtain ⟨hc, hg⟩ := cOf2_spec hT ξ
  have e' : con (j₁ + j₂) ξ = s * N₀ + con j₂ ξ := by rw [con_add, e]
  rw [con_piT2 hS hT', cOf2_eq hS hT' ((commSub D A).add_mem hc hs) (good2_add (h₂ ξ) e' hg),
    con_add, con_piT2 hS hT, e, Matrix.add_mul]

omit hS in
/-- The pairing submodule is closed under negation. -/
theorem inJ2_neg {j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) : InJ2 A B D Jl Jj (-j) := by
  obtain ⟨j₁, j₂, h₁, h₂, rfl⟩ := hj
  refine ⟨-j₁, -j₂, fun k => Submodule.neg_mem _ (h₁ k), ?_, by rw [neg_add]⟩
  have := (othSub Jl Jj).neg_mem (show j₂ ∈ othSub Jl Jj from h₂)
  exact this

end GroupIso.W18Paired
