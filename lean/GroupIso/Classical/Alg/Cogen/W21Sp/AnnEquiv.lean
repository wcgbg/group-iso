import GroupIso.Classical.Alg.Cogen.W21Sp.FieldSp
import GroupIso.Classical.Alg.Cogen.W21Sp.Ann
import GroupIso.Classical.Alg.Cogen.W20.SqQuot
import GroupIso.Classical.Alg.Cogen.W20.Sep

/-!
# The annihilator of a symplectic block

A helper for `W21CogenSp.ann_equiv` (`family:binary-images`, `family:general-linear-symplectic-unitary-tensor-squares`), namespace
`GroupIso.W21CogenSp`. For a symplectic factor `a` in characteristic two:

* `actM_intertwine`, `actM_zero_iff`: conjugate matrix representations have the same annihilator;
* `actM_single`: a component kills `x` iff its one-component shape does;
* `actM_compRep_one`: the action on a component `V^δ` is `kron (Σ x_g R^δ(g)) 1`;
* `kill_nat`: if `x ∈ F_2[D]` kills `V ⊗ V` then it kills `V`: in the coordinates of the field data
  `V ↪ T/A` by `v ↦ [diag((U v)²)]`, and `T` is a summand of `V ⊗ V`
  (`W15Cogen.fieldData_twistSplit`).

All proved; no citation.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W4Cogen GroupIso.MatrixGroup GroupIso.W11Cogen

variable {I : ReprRedInst} [Fact I.p.Prime]

theorem actM_intertwine {k l : ℕ} (ρ : I.grp →* Matrix (Fin k) (Fin k) (ZMod I.p))
    (ρ' : I.grp →* Matrix (Fin l) (Fin l) (ZMod I.p)) (P : Matrix (Fin l) (Fin k) (ZMod I.p))
    (hP : ∀ g, ρ' g * P = P * ρ g) (x : kD I) : actM I ρ' x * P = P * actM I ρ x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [actM_of, actM_of, hP]
  | add x y hx hy => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, hx]

/-- Conjugate matrix representations have the same annihilator. -/
theorem actM_zero_iff {k : ℕ} (ρ ρ' : I.grp →* Matrix (Fin k) (Fin k) (ZMod I.p))
    (P P' : Matrix (Fin k) (Fin k) (ZMod I.p)) (hPP' : P * P' = 1) (hP'P : P' * P = 1)
    (hP : ∀ g, ρ' g * P = P * ρ g) (x : kD I) : actM I ρ' x = 0 ↔ actM I ρ x = 0 := by
  have h := actM_intertwine ρ ρ' P hP x
  constructor
  · intro h0
    rw [h0, Matrix.zero_mul] at h
    have := congrArg (fun M => P' * M) h.symm
    simpa [← Matrix.mul_assoc, hP'P] using this
  · intro h0
    rw [h0, Matrix.mul_zero] at h
    have := congrArg (fun M => M * P') h
    simpa [Matrix.mul_assoc, hPP'] using this

/-- A component kills `x` iff its one-component shape does. -/
theorem actM_single (c : Component) (x : kD I) :
    actM I (W10Cogen.shRep I [c]) x = 0 ↔ actM I (compRep I c) x = 0 := by
  rw [act_cons]
  have h0 : actM I (W10Cogen.shRep I []) x = 0 := by
    ext i; exact absurd i.2 (by simp [shapeDim])
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
    simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁] at this
    exact this.trans rfl
  · intro h
    rw [h, h0, blockSum_zero]
    rfl

/-- The `F_p`-matrices of the natural module (`δ = false`) or its dual, as a homomorphism. -/
noncomputable def natHom (a : ℕ) (δ : Bool) : I.grp →* Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) :=
  (Units.coeHom _).comp (if δ then (dualHomR (I.d a)).comp (I.natGL a) else I.natGL a)

theorem natHom_apply (a : ℕ) (δ : Bool) (g : I.grp) : natHom a δ g = natMat I a δ g := by
  cases δ <;> rfl

theorem kron_add_left {K : Type*} [CommRing K] {a b : ℕ} (A A' : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) : kron (A + A') B = kron A B + kron A' B := by
  simp only [kron, Matrix.add_kronecker, Matrix.reindex_apply]
  rfl

theorem kron_smul_left {K : Type*} [CommRing K] {a b : ℕ} (r : K) (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) : kron (r • A) B = r • kron A B := by
  simp only [kron, Matrix.smul_kronecker, Matrix.reindex_apply]
  rfl

theorem kron_zero_left {K : Type*} [CommRing K] {a b : ℕ} (B : Matrix (Fin b) (Fin b) K) :
    kron (0 : Matrix (Fin a) (Fin a) K) B = 0 := by
  simp only [kron, Matrix.zero_kronecker, Matrix.reindex_apply]
  rfl

/-- The action of `x` on a component `V^δ`. -/
theorem actM_compRep_one (a : ℕ) (δ : Bool) (t : ℕ) (x : kD I) :
    actM I (compRep I [⟨a, δ, t⟩]) x = kron (actM I (natHom a δ) x) 1 := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [actM_of, actM_of, compRep_cons, natHom_apply]
    rw [show ((I.kerTypeRep (some (a, δ)) g : GL _ _) : Matrix _ _ (ZMod I.p)) = natMat I a δ g
      from kerTypeRep_eq_natMat I a δ g]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, kron_add_left]; rfl
  | smul r x hx => rw [map_smul, map_smul, hx, kron_smul_left]; rfl

/-- The matrix of `g` on a component `V^{δ₁} ⊗ V^{δ₂}`. -/
theorem compRep_two (a : ℕ) (δ₁ δ₂ : Bool) (t₁ t₂ : ℕ) (g : I.grp) :
    compRep I [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] g =
      kron (natMat I a δ₁ g) (kron (natMat I a δ₂ g) (1 : Matrix (Fin 1) (Fin 1) (ZMod I.p))) := by
  rw [compRep_cons, compRep_cons, kerTypeRep_eq_natMat I, kerTypeRep_eq_natMat I]
  rfl

/-- **Polar duality for a symplectic factor over `F_p`**: an invertible `Q` with
`Q R(g) = R^*(g) Q` (`dual_iso` with the form `B`). -/
theorem exists_Q {a : ℕ} {L : Type} [Field L] [CharP L I.p] {n : ℕ} (ρ : I.grp →* GL (Fin n) L)
    {U U' : Matrix (Fin n) (Fin (I.d a)) L} (hU : CoordBij (p := I.p) U)
    (hU' : CoordBij (p := I.p) U')
    (hint : ∀ g, U * (natMat I a false g).map cL = ((ρ g : GL _ _) : Matrix _ _ L) * U)
    (hint' : ∀ g, U' * (natMat I a true g).map cL =
      ((dualHom n (ρ g) : GL _ _) : Matrix _ _ L) * U')
    (B : Matrix (Fin n) (Fin n) L) (hB : IsUnit B.det) (hmem : ∀ g, ρ g ∈ spG B) :
    ∃ Q : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p), IsUnit Q.det ∧
      ∀ g, Q * natMat I a false g = natMat I a true g * Q := by
  have hBρ : ∀ g, B * ((ρ g : GL _ _) : Matrix _ _ L) =
      ((dualHom n (ρ g) : GL _ _) : Matrix _ _ L) * B := by
    intro g
    have hg : (((ρ g : GL _ _) : Matrix _ _ L))ᵀ * B * ((ρ g : GL _ _) : Matrix _ _ L) = B :=
      hmem g
    change _ = (((ρ g)⁻¹ : GL _ _) : Matrix _ _ L)ᵀ * B
    conv_rhs => rw [← hg]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]
  exact dual_iso (natMat I a false) (natMat I a true) (fun g => ((ρ g : GL _ _) : Matrix _ _ L))
    (fun g => ((dualHom n (ρ g) : GL _ _) : Matrix _ _ L)) hU hU' hint hint' B hB hBρ

theorem conj_two {R : Type*} [CommRing R] {d : ℕ} (N₁ N₂ Q₁ Q₂ N : Matrix (Fin d) (Fin d) R)
    (h₁ : N₁ * Q₁ = Q₁ * N) (h₂ : N₂ * Q₂ = Q₂ * N) :
    kron N₁ (kron N₂ (1 : Matrix (Fin 1) (Fin 1) R)) * kron Q₁ (kron Q₂ 1) =
      kron Q₁ (kron Q₂ 1) * kron N (kron N (1 : Matrix (Fin 1) (Fin 1) R)) := by
  rw [← kron_mul, ← kron_mul, ← kron_mul, ← kron_mul, h₁, h₂, Matrix.one_mul]

/-- A shape kills `x` only if each of its components does. -/
theorem act_comp_of_shape (x : kD I) : ∀ Z : TensorShape, actM I (W10Cogen.shRep I Z) x = 0 →
    ∀ c ∈ Z, actM I (compRep I c) x = 0
  | [], _ => by simp
  | c :: Z, h => by
    rw [act_cons] at h
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · ext i j
      have := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
      simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁] at this
      exact this.trans rfl
    · refine act_comp_of_shape x Z ?_ c' hc'
      ext i j
      have := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
      simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂] at this
      exact this.trans rfl

variable {a : ℕ}

local notation "𝒥₀" => sqJ I a false 0 0

theorem diagSq_smul {L : Type} [Field L] {n : ℕ} (c : L) (w : Fin n → L) :
    diagSq (c • w) = c ^ 2 • diagSq w := by
  ext i j
  simp only [diagSq, Matrix.diagonal_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem diag_eq_zero_of_alt {L : Type} [Field L] (h2 : (2 : L) = 0) {n : ℕ}
    {Y : Matrix (Fin n) (Fin n) L}
    (hY : Y ∈ (altSub : Submodule L (Matrix (Fin n) (Fin n) L))) (i : Fin n) : Y i i = 0 := by
  obtain ⟨Z, rfl⟩ := hY
  change Z i i + Zᵀ i i = 0
  rw [Matrix.transpose_apply, ← two_mul, h2, zero_mul]

/-- **An element killing `V ⊗ V` kills `V`** (`family:general-linear-symplectic-unitary-tensor-squares`): `V ↪ T/A`,
`v ↦ [diag((U v)²)]`, and `T` is the untwisted summand of `V ⊗ V`. -/
theorem kill_nat (hp : I.p = 2) {L : Type} [Field L] [Fintype L] [CharP L I.p] {f n : ℕ}
    (hf : Fintype.card L = I.p ^ f) (hf1 : 1 ≤ f) (ρ : (𝒥₀).grp →* GL (Fin n) L)
    {U : Matrix (Fin n) (Fin (I.d a)) L} (hU : CoordBij (p := I.p) U)
    (hint : ∀ g, U * (natMat 𝒥₀ a false g).map cL = rhoM 𝒥₀ ρ false g * U) (x : kD 𝒥₀)
    (hx : actM 𝒥₀ (W10Cogen.shRep 𝒥₀ (𝒥₀).shape) x = 0) :
    actM 𝒥₀ (natHom (I := 𝒥₀) a false) x = 0 := by
  have : CharP L (𝒥₀).p := inferInstanceAs (CharP L I.p)
  have h2 : (2 : L) = 0 := by
    have : ((I.p : ℕ) : L) = 0 := CharP.cast_eq_zero L I.p
    rwa [hp, Nat.cast_ofNat] at this
  -- `x` acts as `0` on `T`
  have haN : ∀ X, aN I a false 0 0 x X = 0 := by
    intro X
    rw [aN, hx, map_zero, LinearMap.zero_apply, map_zero]
  have hT : ∀ Z, actT ρ false 0 x Z = 0 := by
    intro Z
    obtain ⟨X, hX⟩ := (psiE hf hU).surjective (Pi.single ⟨0, hf1⟩ Z)
    have h := psi_aN (I := I) (a := a) (δ := false) (t₁ := 0) (t₂ := 0) ρ U hint x X ⟨0, hf1⟩
    rw [haN, ← psiE_apply hf hU, map_zero, ← psiE_apply hf hU, hX, Pi.single_eq_same] at h
    exact h.symm
  -- the embedding of `V` into `T/A`
  have hpow : ∀ r : ZMod I.p, cL (p := I.p) (L := L) r ^ 2 = cL r := by
    intro r
    rw [← map_pow, ← hp, ZMod.pow_card]
  have hcL : ∀ (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) (y : Fin (I.d a) → ZMod I.p),
      (fun l => cL (p := I.p) (L := L) ((X *ᵥ y) l)) = X.map cL *ᵥ fun l => cL (y l) :=
    fun X y => funext fun l => RingHom.map_mulVec _ _ _ _
  have hmap : ∀ M : Matrix (Fin n) (Fin n) L, M.map (fun z => z ^ I.p ^ 0) = M := fun M => by
    ext; simp
  have key : ∀ v (y : kD 𝒥₀), actT ρ false 0 y (diagSq (U *ᵥ fun l => cL (v l))) -
      diagSq (U *ᵥ fun l => cL ((actM 𝒥₀ (natHom (I := 𝒥₀) a false) y *ᵥ v) l)) ∈
        (altSub : Submodule L (Matrix (Fin n) (Fin n) L)) := by
    intro v y
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      rw [actT_of, actM_of, natHom_apply, hmap, hcL, Matrix.mulVec_mulVec]
      rw [hint g, ← Matrix.mulVec_mulVec]
      exact conj_diagSq h2 _ _
    | add y z hy hz =>
      rw [actT_add, map_add, Matrix.add_mulVec]
      have e : (fun l => cL (p := I.p) (L := L) ((actM 𝒥₀ (natHom (I := 𝒥₀) a false) y *ᵥ v +
          actM 𝒥₀ (natHom (I := 𝒥₀) a false) z *ᵥ v) l)) = (fun l => cL ((actM 𝒥₀ (natHom (I := 𝒥₀) a false) y *ᵥ v) l)) +
          (fun l => cL ((actM 𝒥₀ (natHom (I := 𝒥₀) a false) z *ᵥ v) l)) := funext fun l => by simp
      rw [e, Matrix.mulVec_add, diagSq_add h2]
      have := Submodule.add_mem _ hy hz
      convert this using 1
      abel
    | smul r y hy =>
      rw [actT_smul, map_smul, Matrix.smul_mulVec]
      have e : (fun l => cL (p := I.p) (L := L) ((r • (actM 𝒥₀ (natHom (I := 𝒥₀) a false) y *ᵥ v)) l)) =
          (cL (p := I.p) (L := L) r) • ((fun l => cL (p := I.p) (L := L)
            ((actM 𝒥₀ (natHom (I := 𝒥₀) a false) y *ᵥ v) l)) : Fin (I.d a) → L) := by
        funext l
        rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [e, Matrix.mulVec_smul, diagSq_smul, hpow, ← smul_sub]
      exact Submodule.smul_mem _ _ hy
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
  have h1 := key v x
  rw [hT, zero_sub] at h1
  have h3 := Submodule.neg_mem _ h1
  rw [neg_neg] at h3
  have hu : (U *ᵥ fun l => cL ((actM 𝒥₀ (natHom (I := 𝒥₀) a false) x *ᵥ v) l)) = 0 := by
    funext i
    have := diag_eq_zero_of_alt h2 h3 i
    simp only [diagSq, Matrix.diagonal_apply_eq] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  apply hU.1
  change (U *ᵥ fun l => cL ((actM 𝒥₀ (natHom (I := 𝒥₀) a false) x *ᵥ v) l)) = U *ᵥ fun l => cL ((0 : Fin (I.d a) → ZMod I.p) l)
  rw [hu]
  have : (fun l => cL (p := I.p) (L := L) ((0 : Fin (I.d a) → ZMod I.p) l)) = 0 :=
    funext fun l => map_zero _
  rw [this, Matrix.mulVec_zero]

end GroupIso.W21CogenSp
