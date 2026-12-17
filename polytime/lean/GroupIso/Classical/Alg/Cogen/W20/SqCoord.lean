import GroupIso.Classical.Alg.Cogen.W20.Flat
import GroupIso.Classical.Alg.Cogen.W20.Head
import GroupIso.Classical.Alg.Cogen.W20.Sep
import GroupIso.Classical.Alg.Cogen.W20.SqGen

/-!
# One square component of a special linear factor: coordinates

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. The instance `sqJ` has the single component `V^δ ⊗ V^δ` of the factor
`a` (`δ = true`: the dual). Its module is `Mat(d, F_p)` (`flat`) with `g` acting by
`X ↦ R(g) X R(g)ᵀ`, `R = natMat δ`, and over the field `L` of the factor it splits into the
twisted products `L^n ⊗ (L^n)^{[j]}` (`Ψ = twistSplit`, `W15Cogen.fieldData_twistSplit`). The
field data are collected in `SqData`: the natural representation `ρ : D → SL_n(L)` (onto), and
coordinates `U_e` (`e = δ` and `e = !δ`) intertwining `natMat e` with `ρ` (`e = false`) or its
contragredient (`e = true`).

* `SqData`, `rhoM`, `sqJ`, `sqJ_repM`.
* `aN`: the action of `x ∈ F_p[D]` on `Mat(d, F_p)`; `actT`: on the twisted product `j`;
  `psi_aN`: `Ψ(aN x X)_j = actT j x (Ψ(X)_j)`.
* `psiE`: `Ψ` as an additive equivalence.
* `envAlg_eq_of_actT`: elements of `A_ρ` with the same actions on all twisted products are
  equal.
* `emb0`: the embedding of the untwisted square `T = L^n ⊗ L^n` into the module.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The matrix of `g` on the natural module (`e = false`) or its contragredient (`e = true`). -/
noncomputable def rhoM {L : Type} [Field L] {n : ℕ} (ρ : I.grp →* GL (Fin n) L) (e : Bool)
    (g : I.grp) : Matrix (Fin n) (Fin n) L :=
  ((if e then dualHom n (ρ g) else ρ g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)

/-- **The field data of a special linear factor**: the field `L`, `|L| = p^f`, the natural
representation `ρ` of `D` onto `SL_n(L)`, and coordinates `U_e` of the natural module (`e = false`)
and of its dual (`e = true`). -/
structure SqData (a : ℕ) (L : Type) [Field L] [Fintype L] [CharP L I.p] where
  f : ℕ
  n : ℕ
  hf : Fintype.card L = I.p ^ f
  hf1 : 1 ≤ f
  hn : 64 ≤ n
  ρ : I.grp →* GL (Fin n) L
  hmem : ∀ g, ρ g ∈ slG L n
  hsurj : ∀ h ∈ slG L n, ∃ g, ρ g = h
  U : Bool → Matrix (Fin n) (Fin (I.d a)) L
  hU : ∀ e, CoordBij (p := I.p) (U e)
  hint : ∀ e g, U e * (natMat I a e g).map cL = rhoM I ρ e g * U e

/-- The instance with the single component `V_a^δ ⊗ V_a^δ`. -/
abbrev sqJ (a : ℕ) (δ : Bool) (t₁ t₂ : ℕ) : ReprRedInst :=
  subInst I [[⟨a, δ, t₁⟩, ⟨a, δ, t₂⟩]]

variable {I} {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}

local notation "𝒥" => sqJ I a δ t₁ t₂

omit [Fact I.p.Prime] in
theorem sqJ_D : (sqJ I a δ t₁ t₂).D = I.d a * (I.d a * 1) + 0 := rfl

/-- The flattening for the instance `sqJ`, with the coordinates of the instance. -/
def flatJ (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (δ : Bool) (t₁ t₂ : ℕ) :
    Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) ≃+ (Fin (sqJ I a δ t₁ t₂).D → ZMod I.p) :=
  flat

local notation "𝔣" => flatJ I a δ t₁ t₂

theorem flatJ_symm_apply (v : Fin (sqJ I a δ t₁ t₂).D → ZMod I.p) (i j : Fin (I.d a)) :
    (𝔣).symm v i j = v (encF (i, j)) := rfl

/-- **The action on the square component is `X ↦ R X Rᵀ`.** -/
theorem sqJ_repM (g : (𝒥).grp) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    (𝒥).repM g (𝔣 X) = 𝔣 (natMat 𝒥 a δ g * X * (natMat 𝒥 a δ g)ᵀ) := by
  change blockSum (kron (factorMat I.p I.d (fun i => (((𝒥).natGL i g : GL _ _) :
      Matrix _ _ (ZMod I.p))) ⟨a, δ, t₁⟩) (kron (factorMat I.p I.d (fun i =>
      (((𝒥).natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) ⟨a, δ, t₂⟩) 1)) 1 *ᵥ flat X = _
  rw [W10Cogen.factorMat_eq (𝒥), W10Cogen.factorMat_eq (𝒥), kerTypeRep_eq_natMat]
  exact flat_mulVec _ _ _ X

/-! ### The action of the group algebra -/

/-- The action of `x ∈ F_p[D]` on `Mat(d, F_p)`. -/
noncomputable def aN (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (δ : Bool) (t₁ t₂ : ℕ)
    (x : kD (sqJ I a δ t₁ t₂)) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) :=
  (flatJ I a δ t₁ t₂).symm (Matrix.toLin' (actM (sqJ I a δ t₁ t₂) (W10Cogen.shRep
    (sqJ I a δ t₁ t₂) (sqJ I a δ t₁ t₂).shape) x) (flatJ I a δ t₁ t₂ X))

theorem toLin'_flat (x : kD 𝒥) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x) (𝔣 X) =
      𝔣 (aN I a δ t₁ t₂ x X) :=
  ((𝔣).apply_symm_apply _).symm

theorem aN_of (g : (𝒥).grp) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aN I a δ t₁ t₂ (MonoidAlgebra.of _ _ g) X = natMat 𝒥 a δ g * X * (natMat 𝒥 a δ g)ᵀ := by
  rw [aN, actM_of]
  exact (congrArg (𝔣).symm (sqJ_repM g X)).trans ((𝔣).symm_apply_apply _)

theorem aN_add (x y : kD 𝒥) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aN I a δ t₁ t₂ (x + y) X = aN I a δ t₁ t₂ x X + aN I a δ t₁ t₂ y X := by
  rw [aN, aN, aN, map_add, map_add, LinearMap.add_apply, map_add]

theorem aN_smul (r : ZMod I.p) (x : kD 𝒥) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aN I a δ t₁ t₂ (r • x) X = r • aN I a δ t₁ t₂ x X := by
  rw [aN, aN, map_smul, map_smul, LinearMap.smul_apply]
  ext i j
  rw [flatJ_symm_apply, Matrix.smul_apply, flatJ_symm_apply]
  rfl

theorem aN_mul (x y : kD 𝒥) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aN I a δ t₁ t₂ (x * y) X = aN I a δ t₁ t₂ x (aN I a δ t₁ t₂ y X) := by
  rw [aN, aN, aN, map_mul, Matrix.toLin'_mul, LinearMap.comp_apply, AddEquiv.apply_symm_apply]

theorem aN_addX (x : kD 𝒥) (X Y : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    aN I a δ t₁ t₂ x (X + Y) = aN I a δ t₁ t₂ x X + aN I a δ t₁ t₂ x Y := by
  rw [aN, aN, aN, map_add, map_add, map_add]

variable {L : Type} [Field L] [Fintype L] [CharP L I.p]

/-- The action of `x ∈ F_p[D]` on the twisted product `L^n ⊗ (L^n)^{[j]}`. -/
noncomputable def actT {J : ReprRedInst} [Fact J.p.Prime] {L : Type} [Field L] [CharP L J.p]
    {n : ℕ} (ρ : J.grp →* GL (Fin n) L) (δ : Bool) (j : ℕ) (x : kD J)
    (Y : Matrix (Fin n) (Fin n) L) : Matrix (Fin n) (Fin n) L :=
  x.coeff.sum fun g r => cL (p := J.p) (L := L) r •
    (rhoM J ρ δ g * Y * ((rhoM J ρ δ g).map fun z => z ^ J.p ^ j)ᵀ)

theorem rhoM_mul {J : ReprRedInst} [Fact J.p.Prime] {L : Type} [Field L] {n : ℕ}
    (ρ : J.grp →* GL (Fin n) L) (e : Bool) (g h : J.grp) :
    rhoM J ρ e (g * h) = rhoM J ρ e g * rhoM J ρ e h := by
  cases e <;> simp [rhoM, map_mul]

theorem map_frob_mul {L : Type} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] {n : ℕ} (j : ℕ)
    (A B : Matrix (Fin n) (Fin n) L) :
    (A * B).map (fun z => z ^ p ^ j) = A.map (fun z => z ^ p ^ j) * B.map (fun z => z ^ p ^ j) :=
  Matrix.map_mul (f := iterateFrobenius L p j)

section ActT

variable {J : ReprRedInst} [Fact J.p.Prime] {L : Type} [Field L] [CharP L J.p] {n : ℕ}
  (ρ : J.grp →* GL (Fin n) L)

theorem actT_of (j : ℕ) (g : J.grp) (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j (MonoidAlgebra.of _ _ g) Y =
      rhoM J ρ δ g * Y * ((rhoM J ρ δ g).map fun z => z ^ J.p ^ j)ᵀ := by
  simp [actT, MonoidAlgebra.of_apply]

theorem actT_add (j : ℕ) (x y : kD J) (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j (x + y) Y = actT ρ δ j x Y + actT ρ δ j y Y := by
  unfold actT
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> intros <;> simp [add_smul]

theorem actT_smul (j : ℕ) (r : ZMod J.p) (x : kD J) (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j (r • x) Y = cL (p := J.p) (L := L) r • actT ρ δ j x Y := by
  unfold actT
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [smul_eq_mul, map_mul, mul_smul]

theorem actT_addY (j : ℕ) (x : kD J) (Y Y' : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j x (Y + Y') = actT ρ δ j x Y + actT ρ δ j x Y' := by
  unfold actT
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul, smul_add]

theorem actT_smulY (j : ℕ) (x : kD J) (c : L) (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j x (c • Y) = c • actT ρ δ j x Y := by
  unfold actT
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

theorem actT_zeroY (j : ℕ) (x : kD J) : actT ρ δ j x (0 : Matrix (Fin n) (Fin n) L) = 0 := by
  simpa using actT_smulY ρ j x 0 (0 : Matrix (Fin n) (Fin n) L)

theorem actT_mul (j : ℕ) (x y : kD J) (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j (x * y) Y = actT ρ δ j x (actT ρ δ j y Y) := by
  induction x using MonoidAlgebra.induction_on generalizing Y with
  | of g =>
    induction y using MonoidAlgebra.induction_on generalizing Y with
    | of h =>
      rw [← map_mul, actT_of, actT_of, actT_of, rhoM_mul, map_frob_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    | add y y' hy hy' => rw [mul_add, actT_add, actT_add, hy, hy', actT_addY]
    | smul r y hy => rw [mul_smul_comm, actT_smul, actT_smul, hy, actT_smulY]
  | add x x' hx hx' => rw [add_mul, actT_add, actT_add, hx, hx']
  | smul r x hx => rw [smul_mul_assoc, actT_smul, actT_smul, hx]

end ActT

omit [Fintype L] in
/-- `Ψ` is additive. -/
theorem twistSplit_add' {d f n : ℕ} (U V : Matrix (Fin n) (Fin d) L)
    (X X' : Matrix (Fin d) (Fin d) (ZMod I.p)) :
    twistSplit (p := I.p) f U V (X + X') =
      twistSplit (p := I.p) f U V X + twistSplit (p := I.p) f U V X' := by
  funext j
  have hm : (X + X').map (cL (p := I.p) (L := L)) = X.map cL + X'.map cL := by ext; simp
  simp only [twistSplit, Pi.add_apply, hm, Matrix.mul_add, Matrix.add_mul]

omit [Fintype L] in
theorem twistSplit_smul' {d f n : ℕ} (U V : Matrix (Fin n) (Fin d) L) (r : ZMod I.p)
    (X : Matrix (Fin d) (Fin d) (ZMod I.p)) :
    twistSplit (p := I.p) f U V (r • X) =
      cL (p := I.p) (L := L) r • twistSplit (p := I.p) f U V X := by
  funext j
  have hm : (r • X).map (cL (p := I.p) (L := L)) = cL (p := I.p) (L := L) r • X.map cL := by
    ext; simp
  simp only [twistSplit, Pi.smul_apply, hm, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype L] in
/-- **The twisted-product coordinates of the action**: `Ψ(aN x X)_j = actT j x (Ψ(X)_j)`. -/
theorem psi_aN {f n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (U : Matrix (Fin n) (Fin (I.d a)) L)
    (hint : ∀ g, U * (natMat 𝒥 a δ g).map cL = rhoM 𝒥 ρ δ g * U) (x : kD 𝒥)
    (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) (j : Fin f) :
    twistSplit (p := I.p) f U U (aN I a δ t₁ t₂ x X) j =
      actT ρ δ j x (twistSplit (p := I.p) f U U X j) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [aN_of, actT_of]
    exact twistSplit_equivariant f (hint g) (hint g) X j
  | add x y hx hy =>
    rw [aN_add, actT_add, twistSplit_add', Pi.add_apply, hx, hy]
  | smul r x hx =>
    rw [aN_smul, actT_smul, twistSplit_smul', Pi.smul_apply, hx]

/-- `Ψ` as an additive equivalence. -/
noncomputable def psiE {d f n : ℕ} (hf : Fintype.card L = I.p ^ f)
    {U : Matrix (Fin n) (Fin d) L} (hU : CoordBij (p := I.p) U) :
    Matrix (Fin d) (Fin d) (ZMod I.p) ≃+ (Fin f → Matrix (Fin n) (Fin n) L) :=
  { Equiv.ofBijective _ (twistSplit_bijective (p := I.p) hf hU hU) with
    map_add' := fun X X' => twistSplit_add' U U X X' }

theorem psiE_apply {d f n : ℕ} (hf : Fintype.card L = I.p ^ f)
    {U : Matrix (Fin n) (Fin d) L} (hU : CoordBij (p := I.p) U)
    (X : Matrix (Fin d) (Fin d) (ZMod I.p)) :
    psiE hf hU X = twistSplit (p := I.p) f U U X := rfl

/-- **Elements of `A_ρ` are determined by their actions on the twisted products.** -/
theorem toLin'_eq_of_actT {f n : ℕ} (hf : Fintype.card L = I.p ^ f)
    (ρ : (𝒥).grp →* GL (Fin n) L) {U : Matrix (Fin n) (Fin (I.d a)) L}
    (hU : CoordBij (p := I.p) U)
    (hint : ∀ g, U * (natMat 𝒥 a δ g).map cL = rhoM 𝒥 ρ δ g * U) (x x' : kD 𝒥)
    (h : ∀ j : Fin f, ∀ Y, actT ρ δ j x Y = actT ρ δ j x' Y) :
    Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x) =
      Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x') := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨X, rfl⟩ := (𝔣).surjective v
  rw [toLin'_flat, toLin'_flat]
  congr 1
  apply (psiE hf hU).injective
  funext j
  rw [psiE_apply, psiE_apply, psi_aN ρ _ hint, psi_aN ρ _ hint, h]

/-- **The embedding of the untwisted square** `T = L^n ⊗ L^n` (the component `j = 0`) into the
module. -/
noncomputable def emb0 (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (δ : Bool) (t₁ t₂ : ℕ)
    {L : Type} [Field L] [Fintype L] [CharP L I.p] {f n : ℕ} (hf : Fintype.card L = I.p ^ f)
    (hf1 : 1 ≤ f) {U : Matrix (Fin n) (Fin (I.d a)) L} (hU : CoordBij (p := I.p) U) :
    Matrix (Fin n) (Fin n) L →+ (Fin (sqJ I a δ t₁ t₂).D → ZMod I.p) :=
  (flatJ I a δ t₁ t₂).toAddMonoidHom.comp ((psiE hf hU).symm.toAddMonoidHom.comp
    (AddMonoidHom.single (fun _ : Fin f => Matrix (Fin n) (Fin n) L) ⟨0, hf1⟩))

theorem psiE_emb0 {f n : ℕ} (hf : Fintype.card L = I.p ^ f) (hf1 : 1 ≤ f)
    {U : Matrix (Fin n) (Fin (I.d a)) L} (hU : CoordBij (p := I.p) U)
    (Y : Matrix (Fin n) (Fin n) L) :
    psiE hf hU ((𝔣).symm (emb0 I a δ t₁ t₂ hf hf1 hU Y)) = Pi.single ⟨0, hf1⟩ Y := by
  simp [emb0]

end GroupIso.W20CogenSL
