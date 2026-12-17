import GroupIso.Classical.Alg.Cogen.W20.SqCoord

/-!
# One adjoint component of a special linear factor: coordinates

A helper for `W17Cogen.envCoverK_fqOut_adjoint` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. The instance `adjJ` has the single component `V^δ ⊗ V^{!δ}` of the factor
`a` (one factor dual). Its module is `Mat(d, F_p)` (`flat`) with `g` acting by
`X ↦ R_δ(g) X R_{!δ}(g)ᵀ`, `R_e = natMat e`, and over the field `L` of the factor it splits into the
twisted products `L^n ⊗ (L^n)^{*[j]}` (`Ψ = twistSplit` with the coordinates `U_δ`, `U_{!δ}`,
`W15Cogen.fieldData_twistSplit`). The field data are those of the square (`SqData`), for the
instance `adjJ`. The component `j = 0` is `gl_n(L)` with the conjugation action (`rhoM_not_mul`).

* `adjJ`, `adjJ_repM`.
* `aA`: the action of `x ∈ F_p[D]` on `Mat(d, F_p)`; `actA`: on the twisted product `j`;
  `psi_aA`: `Ψ(aA x X)_j = actA j x (Ψ(X)_j)`.
* `psiA`: `Ψ` as an additive equivalence; `toLin'_eq_of_actA`.
* `emb0A`: the embedding of the untwisted part `gl_n(L)` into the module.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The instance with the single adjoint component `V_a^δ ⊗ V_a^{!δ}`. -/
abbrev adjJ (a : ℕ) (δ : Bool) (t₁ t₂ : ℕ) : ReprRedInst :=
  subInst I [[⟨a, δ, t₁⟩, ⟨a, !δ, t₂⟩]]

variable {I} {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}

local notation "𝒜" => adjJ I a δ t₁ t₂

/-- The flattening for the instance `adjJ`. -/
def flatA (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (δ : Bool) (t₁ t₂ : ℕ) :
    Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) ≃+ (Fin (adjJ I a δ t₁ t₂).D → ZMod I.p) :=
  flat

local notation "𝔣" => flatA I a δ t₁ t₂

theorem flatA_symm_apply (v : Fin (adjJ I a δ t₁ t₂).D → ZMod I.p) (i j : Fin (I.d a)) :
    (𝔣).symm v i j = v (encF (i, j)) := rfl

/-- **The action on the adjoint component is `X ↦ R_δ X R_{!δ}ᵀ`.** -/
theorem adjJ_repM (g : (𝒜).grp) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    (𝒜).repM g (𝔣 X) = 𝔣 (natMat 𝒜 a δ g * X * (natMat 𝒜 a (!δ) g)ᵀ) := by
  change blockSum (kron (factorMat I.p I.d (fun i => (((𝒜).natGL i g : GL _ _) :
      Matrix _ _ (ZMod I.p))) ⟨a, δ, t₁⟩) (kron (factorMat I.p I.d (fun i =>
      (((𝒜).natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) ⟨a, !δ, t₂⟩) 1)) 1 *ᵥ flat X = _
  rw [W10Cogen.factorMat_eq (𝒜), W10Cogen.factorMat_eq (𝒜), kerTypeRep_eq_natMat,
    kerTypeRep_eq_natMat]
  exact flat_mulVec _ _ _ X

/-! ### The action of the group algebra -/

/-- The action of `x ∈ F_p[D]` on `Mat(d, F_p)`. -/
noncomputable def aA (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (δ : Bool) (t₁ t₂ : ℕ)
    (x : kD (adjJ I a δ t₁ t₂)) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) :=
  (flatA I a δ t₁ t₂).symm (Matrix.toLin' (actM (adjJ I a δ t₁ t₂) (W10Cogen.shRep
    (adjJ I a δ t₁ t₂) (adjJ I a δ t₁ t₂).shape) x) (flatA I a δ t₁ t₂ X))

theorem toLin'_flatA (x : kD 𝒜) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    Matrix.toLin' (actM 𝒜 (W10Cogen.shRep 𝒜 (𝒜).shape) x) (𝔣 X) = 𝔣 (aA I a δ t₁ t₂ x X) :=
  ((𝔣).apply_symm_apply _).symm

theorem aA_of (g : (𝒜).grp) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aA I a δ t₁ t₂ (MonoidAlgebra.of _ _ g) X =
      natMat 𝒜 a δ g * X * (natMat 𝒜 a (!δ) g)ᵀ := by
  rw [aA, actM_of]
  exact (congrArg (𝔣).symm (adjJ_repM g X)).trans ((𝔣).symm_apply_apply _)

theorem aA_add (x y : kD 𝒜) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aA I a δ t₁ t₂ (x + y) X = aA I a δ t₁ t₂ x X + aA I a δ t₁ t₂ y X := by
  rw [aA, aA, aA, map_add, map_add, LinearMap.add_apply, map_add]

theorem aA_smul (r : ZMod I.p) (x : kD 𝒜) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aA I a δ t₁ t₂ (r • x) X = r • aA I a δ t₁ t₂ x X := by
  rw [aA, aA, map_smul, map_smul, LinearMap.smul_apply]
  ext i j
  rw [flatA_symm_apply, Matrix.smul_apply, flatA_symm_apply]
  rfl

variable {L : Type} [Field L] [Fintype L] [CharP L I.p]

/-- The action of `x ∈ F_p[D]` on the twisted product `L^n ⊗ (L^n)^{(∗)[j]}`:
`Y ↦ Σ_g x_g ρ_{δ₁}(g) Y (ρ_{δ₂}(g)^{[j]})ᵀ`. -/
noncomputable def actP {J : ReprRedInst} [Fact J.p.Prime] {L : Type} [Field L] [CharP L J.p]
    {n : ℕ} (ρ : J.grp →* GL (Fin n) L) (δ₁ δ₂ : Bool) (j : ℕ) (x : kD J)
    (Y : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  x.coeff.sum fun g r => cL (p := J.p) (L := L) r •
    (rhoM J ρ δ₁ g * Y * ((rhoM J ρ δ₂ g).map fun z => z ^ J.p ^ j)ᵀ)

section ActP

variable {J : ReprRedInst} [Fact J.p.Prime] {L : Type} [Field L] [CharP L J.p] {n : ℕ}
  (ρ : J.grp →* GL (Fin n) L) {δ₁ δ₂ : Bool}

theorem actP_of (j : ℕ) (g : J.grp) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j (MonoidAlgebra.of _ _ g) Y =
      rhoM J ρ δ₁ g * Y * ((rhoM J ρ δ₂ g).map fun z => z ^ J.p ^ j)ᵀ := by
  simp [actP, MonoidAlgebra.of_apply]

theorem actP_add (j : ℕ) (x y : kD J) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j (x + y) Y = actP ρ δ₁ δ₂ j x Y + actP ρ δ₁ δ₂ j y Y := by
  unfold actP
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> intros <;> simp [add_smul]

theorem actP_smul (j : ℕ) (r : ZMod J.p) (x : kD J) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j (r • x) Y = cL (p := J.p) (L := L) r • actP ρ δ₁ δ₂ j x Y := by
  unfold actP
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [smul_eq_mul, map_mul, mul_smul]

theorem actP_addY (j : ℕ) (x : kD J) (Y Y' : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j x (Y + Y') = actP ρ δ₁ δ₂ j x Y + actP ρ δ₁ δ₂ j x Y' := by
  unfold actP
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul, smul_add]

theorem actP_smulY (j : ℕ) (x : kD J) (c : L) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j x (c • Y) = c • actP ρ δ₁ δ₂ j x Y := by
  unfold actP
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

theorem actP_zeroY (j : ℕ) (x : kD J) : actP ρ δ₁ δ₂ j x (0 : Matrix (Fin n) (Fin n) L) = 0 := by
  simpa using actP_smulY ρ (δ₁ := δ₁) (δ₂ := δ₂) j x 0 (0 : Matrix (Fin n) (Fin n) L)

theorem actP_mul (j : ℕ) (x y : kD J) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j (x * y) Y = actP ρ δ₁ δ₂ j x (actP ρ δ₁ δ₂ j y Y) := by
  induction x using MonoidAlgebra.induction_on generalizing Y with
  | of g =>
    induction y using MonoidAlgebra.induction_on generalizing Y with
    | of h =>
      rw [← map_mul, actP_of, actP_of, actP_of, rhoM_mul, rhoM_mul, map_frob_mul,
        Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    | add y y' hy hy' => rw [mul_add, actP_add, actP_add, hy, hy', actP_addY]
    | smul r y hy => rw [mul_smul_comm, actP_smul, actP_smul, hy, actP_smulY]
  | add x x' hx hx' => rw [add_mul, actP_add, actP_add, hx, hx']
  | smul r x hx => rw [smul_mul_assoc, actP_smul, actP_smul, hx]

theorem actP_one (j : ℕ) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j (1 : kD J) Y = Y := by
  rw [show (1 : kD J) = MonoidAlgebra.of (ZMod J.p) J.grp 1 from (map_one _).symm, actP_of]
  have h1 : (1 : Matrix (Fin n) (Fin n) L).map (fun z => z ^ J.p ^ j) = 1 :=
    Matrix.map_one _ (by simp [(Fact.out : J.p.Prime).ne_zero]) (by simp)
  have hr : ∀ e, rhoM J ρ e 1 = 1 := fun e => by cases e <;> simp [rhoM]
  rw [hr, hr, h1]
  simp

theorem actP_sub (j : ℕ) (x y : kD J) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j (x - y) Y = actP ρ δ₁ δ₂ j x Y - actP ρ δ₁ δ₂ j y Y := by
  rw [sub_eq_add_neg, actP_add, ← neg_one_smul (ZMod J.p) y, actP_smul]
  simp [sub_eq_add_neg]

theorem actP_sum (j : ℕ) (s : Finset J.grp) (t : J.grp → ZMod J.p)
    (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ δ₂ j (∑ g ∈ s, t g • MonoidAlgebra.of (ZMod J.p) J.grp g) Y =
      ∑ g ∈ s, cL (p := J.p) (L := L) (t g) •
        (rhoM J ρ δ₁ g * Y * ((rhoM J ρ δ₂ g).map fun z => z ^ J.p ^ j)ᵀ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold actP
    simp
  | insert g s hg ih =>
    rw [Finset.sum_insert hg, Finset.sum_insert hg, actP_add, actP_smul, actP_of, ih]

omit [CharP L J.p] in
/-- The contragredient: `ρ_{!e}(g)ᵀ ρ_e(g) = 1`. -/
theorem rhoM_not_mul (e : Bool) (g : J.grp) :
    (rhoM J ρ (!e) g)ᵀ * rhoM J ρ e g = 1 := by
  cases e
  · simp only [rhoM, Bool.not_false, ↓reduceIte]
    change ((((ρ g)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)ᵀ)ᵀ * _ = 1
    rw [Matrix.transpose_transpose]
    exact congrArg Units.val (inv_mul_cancel (ρ g))
  · simp only [rhoM, Bool.not_true, ↓reduceIte]
    change ((ρ g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)ᵀ *
      (((ρ g)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)ᵀ = 1
    rw [← Matrix.transpose_mul]
    have := congrArg Units.val (inv_mul_cancel (ρ g))
    simp only [Units.val_mul, Units.val_one] at this
    rw [this, Matrix.transpose_one]

omit [CharP L J.p] in
theorem rhoM_mul_not (e : Bool) (g : J.grp) :
    rhoM J ρ e g * (rhoM J ρ (!e) g)ᵀ = 1 :=
  mul_eq_one_comm.1 (rhoM_not_mul ρ e g)

/-- **The untwisted part is the conjugation action**: `g` acts on `j = 0` by
`Y ↦ B Y B⁻¹`, `B = ρ_δ(g)`. -/
theorem actP_zero_of (g : J.grp) (Y : Matrix (Fin n) (Fin n) L) :
    actP ρ δ₁ (!δ₁) 0 (MonoidAlgebra.of _ _ g) Y =
      rhoM J ρ δ₁ g * Y * (rhoM J ρ (!δ₁) g)ᵀ := by
  rw [actP_of]
  congr 2
  ext x y
  simp

end ActP

omit [Fintype L] in
/-- **The twisted-product coordinates of the action**: `Ψ(aA x X)_j = actA j x (Ψ(X)_j)`. -/
theorem psi_aA {f n : ℕ} (ρ : (𝒜).grp →* GL (Fin n) L) (U : Bool → Matrix (Fin n) (Fin (I.d a)) L)
    (hint : ∀ e g, U e * (natMat 𝒜 a e g).map cL = rhoM 𝒜 ρ e g * U e) (x : kD 𝒜)
    (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) (j : Fin f) :
    twistSplit (p := I.p) f (U δ) (U (!δ)) (aA I a δ t₁ t₂ x X) j =
      actP ρ δ (!δ) j x (twistSplit (p := I.p) f (U δ) (U (!δ)) X j) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [aA_of, actP_of]
    exact twistSplit_equivariant f (hint δ g) (hint (!δ) g) X j
  | add x y hx hy =>
    rw [aA_add, actP_add, twistSplit_add', Pi.add_apply, hx, hy]
  | smul r x hx =>
    rw [aA_smul, actP_smul, twistSplit_smul', Pi.smul_apply, hx]

/-- `Ψ` as an additive equivalence, for two coordinate matrices. -/
noncomputable def psiE2 {d f n : ℕ} (hf : Fintype.card L = I.p ^ f)
    {U V : Matrix (Fin n) (Fin d) L} (hU : CoordBij (p := I.p) U) (hV : CoordBij (p := I.p) V) :
    Matrix (Fin d) (Fin d) (ZMod I.p) ≃+ (Fin f → Matrix (Fin n) (Fin n) L) :=
  { Equiv.ofBijective _ (twistSplit_bijective (p := I.p) hf hU hV) with
    map_add' := fun X X' => twistSplit_add' U V X X' }

theorem psiE2_apply {d f n : ℕ} (hf : Fintype.card L = I.p ^ f)
    {U V : Matrix (Fin n) (Fin d) L} (hU : CoordBij (p := I.p) U) (hV : CoordBij (p := I.p) V)
    (X : Matrix (Fin d) (Fin d) (ZMod I.p)) :
    psiE2 hf hU hV X = twistSplit (p := I.p) f U V X := rfl

variable (S : SqData (adjJ I a δ t₁ t₂) a L)

/-- The twisted-product coordinates of a vector of the adjoint component. -/
noncomputable def psiMA (v : Fin (𝒜).D → ZMod I.p) : Fin S.f → Matrix (Fin S.n) (Fin S.n) L :=
  psiE2 S.hf (S.hU δ) (S.hU (!δ)) ((𝔣).symm v)

theorem psiMA_add (v w : Fin (𝒜).D → ZMod I.p) : psiMA S (v + w) = psiMA S v + psiMA S w := by
  simp [psiMA, map_add]

theorem psiMA_zero : psiMA S (0 : Fin (𝒜).D → ZMod I.p) = 0 := by
  simp [psiMA]

theorem psiMA_act (x : kD 𝒜) (v : Fin (𝒜).D → ZMod I.p) (j : Fin S.f) :
    psiMA S (Matrix.toLin' (actM 𝒜 (W10Cogen.shRep 𝒜 (𝒜).shape) x) v) j =
      actP S.ρ δ (!δ) j x (psiMA S v j) := by
  obtain ⟨X, rfl⟩ := (𝔣).surjective v
  rw [psiMA, psiMA, toLin'_flatA, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    psiE2_apply, psiE2_apply, psi_aA S.ρ S.U S.hint]

theorem psiMA_repM (g : (𝒜).grp) (v : Fin (𝒜).D → ZMod I.p) (j : Fin S.f) :
    psiMA S ((𝒜).repM g v) j = actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) (psiMA S v j) := by
  rw [← psiMA_act, actM_of]
  rfl

theorem psiMA_injective : Function.Injective (psiMA S) := by
  intro v w h
  exact (𝔣).symm.injective ((psiE2 S.hf (S.hU δ) (S.hU (!δ))).injective h)

/-- `psiMA` as an additive equivalence. -/
noncomputable def psiMAE : (Fin (𝒜).D → ZMod I.p) ≃+ (Fin S.f → Matrix (Fin S.n) (Fin S.n) L) :=
  (𝔣).symm.trans (psiE2 S.hf (S.hU δ) (S.hU (!δ)))

theorem psiMAE_apply (v : Fin (𝒜).D → ZMod I.p) : psiMAE S v = psiMA S v := rfl

/-- **Elements of `A_ρ` are determined by their actions on the twisted products.** -/
theorem toLin'_eq_of_actA (x x' : kD 𝒜)
    (h : ∀ j : Fin S.f, ∀ Y, actP S.ρ δ (!δ) j x Y = actP S.ρ δ (!δ) j x' Y) :
    Matrix.toLin' (actM 𝒜 (W10Cogen.shRep 𝒜 (𝒜).shape) x) =
      Matrix.toLin' (actM 𝒜 (W10Cogen.shRep 𝒜 (𝒜).shape) x') := by
  refine LinearMap.ext fun v => ?_
  apply psiMA_injective S
  funext j
  rw [psiMA_act, psiMA_act, h]

/-- **The embedding of the untwisted part** `gl_n(L)` (the component `j = 0`) into the module. -/
noncomputable def emb0A : Matrix (Fin S.n) (Fin S.n) L →+ (Fin (𝒜).D → ZMod I.p) :=
  (psiMAE S).symm.toAddMonoidHom.comp
    (AddMonoidHom.single (fun _ : Fin S.f => Matrix (Fin S.n) (Fin S.n) L) ⟨0, S.hf1⟩)

theorem psiMA_emb0A (Y : Matrix (Fin S.n) (Fin S.n) L) :
    psiMA S (emb0A S Y) = Pi.single ⟨0, S.hf1⟩ Y := by
  rw [← psiMAE_apply]
  simp [emb0A]

theorem emb0A_act (x : kD 𝒜) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    Matrix.toLin' (actM 𝒜 (W10Cogen.shRep 𝒜 (𝒜).shape) x) (emb0A S Y) =
      emb0A S (actP S.ρ δ (!δ) 0 x Y) := by
  apply psiMA_injective S
  funext j
  rw [psiMA_act, psiMA_emb0A, psiMA_emb0A]
  by_cases hj : j = ⟨0, S.hf1⟩
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, actP_zeroY]

theorem emb0A_repM (g : (𝒜).grp) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    (𝒜).repM g (emb0A S Y) = emb0A S (actP S.ρ δ (!δ) 0 (MonoidAlgebra.of _ _ g) Y) := by
  rw [← emb0A_act, actM_of]
  rfl

theorem emb0A_injective : Function.Injective (emb0A S) := by
  intro Y Y' h
  have := congrFun (congrArg (psiMA S) h) ⟨0, S.hf1⟩
  rwa [psiMA_emb0A, psiMA_emb0A, Pi.single_eq_same, Pi.single_eq_same] at this

end GroupIso.W20CogenSL
