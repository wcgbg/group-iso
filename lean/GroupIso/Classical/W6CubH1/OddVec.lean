import GroupIso.Classical.W6CubH1.OddWeights

/-!
# Additive Levi maps from the quotient radical parameters (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. The quotient `U/C ≅ A ⊗ K_{χ^{-1}}` of the radical of the odd unitary parabolic
is parametrized by vectors `X ∈ K^m`, on which the Levi acts by `X ↦ χ(A)^{-1} A X`. "A first
nonzero weight of `c(U)` now factors through `U/C`. For its scalar component
`W_a = A^{[a]} ⊗ K_{χ^{-2^a}}` one has `Hom_L(W_a, J_d) = Ext^1_L(W_a, J_d) = 0` ... Consequently
every map to `(T/J(T))_d` lifts uniquely to `T_d`" (`tensor:su-cubic-cohomology`).

* `encV`, `coordV`: the encoding `Σ_i e_i ⊗ h(e_i)` of a linear map from `K^m` and its coordinates;
* `lin_vec_lift`: a `K`-linear map `h : K^m → W`, equivariant modulo `J` for `X ↦ ψ(A) A^{[a]} X`
  and with values in the image of an equivariant projection `π`, agrees modulo `J` with the
  coordinates of a fixed tensor of `W_a^* ⊗ π(W)`, if `H^1(L, W_a^* ⊗ J) = 0`
  (`family:quotient-cocycles` (1));
* `fixed_vec_equiv`: the coordinates of a fixed tensor form an exactly equivariant map;
* `add_vec_lift`: the same for additive maps, through their `2^a`-semilinear components.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] {m : ℕ}

/-- The encoding `Σ_i e_i ⊗ φ(e_i)` of a map from `K^m`. -/
noncomputable def encV {W : Type} [AddCommGroup W] [Module K W] (φ : (Fin m → K) → W) :
    (Fin m → K) ⊗[K] W :=
  ∑ i, (ev i : Fin m → K) ⊗ₜ[K] φ (ev i)

/-- The coordinate of the first factor. -/
noncomputable def coordV {W : Type} [AddCommGroup W] [Module K W] (i : Fin m) :
    (Fin m → K) ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap ∘ₗ LinearMap.rTensor W (LinearMap.proj i)

theorem coordV_tmul {W : Type} [AddCommGroup W] [Module K W] (i : Fin m) (u : Fin m → K)
    (w : W) : coordV i (u ⊗ₜ[K] w) = u i • w := by
  simp [coordV]

theorem coordV_encV {W : Type} [AddCommGroup W] [Module K W] (i : Fin m)
    (φ : (Fin m → K) → W) : coordV i (encV φ) = φ (ev i) := by
  simp only [encV, map_sum, coordV_tmul, ev, Pi.single_apply]
  simp

/-- A tensor is the sum of its coordinates. -/
theorem eq_sum_coordV {W : Type} [AddCommGroup W] [Module K W] (y : (Fin m → K) ⊗[K] W) :
    y = ∑ i, (ev i : Fin m → K) ⊗ₜ[K] coordV i y := by
  induction y using TensorProduct.inductionOn with
  | tmul u w =>
    have hu : u = ∑ i, u i • (ev i : Fin m → K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [coordV_tmul]
    conv_lhs => rw [hu, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul]
  | add y y' hy hy' =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← hy, ← hy']

/-- A tensor is the encoding of its coordinates. -/
theorem encV_coordV {W : Type} [AddCommGroup W] [Module K W] (y : (Fin m → K) ⊗[K] W) :
    encV (fun Z => ∑ i, Z i • coordV i y) = y := by
  conv_rhs => rw [eq_sum_coordV y]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [ev, Pi.single_apply]

/-- Change of basis in the encoding: `(N ⊗ 1) enc(φ) = enc(φ ∘ Nᵀ)` for linear `φ`. -/
theorem map_encV {W : Type} [AddCommGroup W] [Module K W] (N : Matrix (Fin m) (Fin m) K)
    (φ : (Fin m → K) →ₗ[K] W) :
    TensorProduct.map (Matrix.toLin' N) LinearMap.id (encV (W := W) φ) =
      encV (fun X => φ (Nᵀ *ᵥ X)) := by
  simp only [encV, map_sum, TensorProduct.map_tmul, Matrix.toLin'_apply, LinearMap.id_apply,
    mulVec_ev, TensorProduct.sum_tmul, map_smul, TensorProduct.tmul_sum, Matrix.transpose_apply,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  exact Finset.sum_comm

section Lift

variable {W : Type} [AddCommGroup W] [Module K W]

/-- `D ⊗ J` inside `D ⊗ W`, `D = K^m`. -/
noncomputable def tJV (J : Submodule K W) : Submodule K ((Fin m → K) ⊗[K] W) :=
  LinearMap.range (LinearMap.lTensor (Fin m → K) J.subtype)

theorem encV_mem (J : Submodule K W) (φ : (Fin m → K) → W) (hφ : ∀ X, φ X ∈ J) :
    encV φ ∈ tJV J :=
  Submodule.sum_mem _ fun i _ => ⟨(ev i : Fin m → K) ⊗ₜ[K] ⟨_, hφ _⟩, rfl⟩

theorem coordV_mem (J : Submodule K W) (i : Fin m) {z : (Fin m → K) ⊗[K] W} (hz : z ∈ tJV J) :
    coordV i z ∈ J := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul u w => simpa [coordV_tmul] using J.smul_mem _ w.2
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact J.add_mem h₁ h₂

theorem lTensor_mem_tJV (J : Submodule K W) (f : W →ₗ[K] W) (hf : ∀ x ∈ J, f x ∈ J)
    {z : (Fin m → K) ⊗[K] W} (hz : z ∈ tJV J) : LinearMap.lTensor _ f z ∈ tJV J := by
  obtain ⟨y, rfl⟩ := hz
  refine ⟨LinearMap.lTensor _ (f.restrict hf) y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  rfl

theorem encV_sub (φ φ' : (Fin m → K) → W) : encV φ - encV φ' = encV (fun X => φ X - φ' X) := by
  simp only [encV, ← Finset.sum_sub_distrib, TensorProduct.tmul_sub]

theorem lTensor_encV (f : W →ₗ[K] W) (φ : (Fin m → K) → W) :
    LinearMap.lTensor _ f (encV φ) = encV (fun X => f (φ X)) := by
  simp [encV, map_sum]

/-- The linear map with the coordinates of a tensor. -/
noncomputable def coordMap (y : (Fin m → K) ⊗[K] W) : (Fin m → K) →ₗ[K] W :=
  ∑ i, (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (coordV i y)

theorem coordMap_apply (y : (Fin m → K) ⊗[K] W) (Z : Fin m → K) :
    coordMap y Z = ∑ i, Z i • coordV i y := by
  simp [coordMap, LinearMap.sum_apply]

theorem coordMap_ev (y : (Fin m → K) ⊗[K] W) (i : Fin m) : coordMap y (ev i) = coordV i y := by
  rw [coordMap_apply]
  simp [ev, Pi.single_apply]

/-- A linear map from `K^m` is determined modulo `J` by its values on the basis. -/
theorem lin_mem_of_ev (J : Submodule K W) (h : (Fin m → K) →ₗ[K] W)
    (hh : ∀ i, h (ev i) ∈ J) (X : Fin m → K) : h X ∈ J := by
  have hX : X = ∑ i, X i • (ev i : Fin m → K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hX, map_sum]
  exact J.sum_mem fun i _ => by rw [map_smul]; exact J.smul_mem _ (hh i)

variable [CharP K 2] {L0 : Subgroup (GL (Fin m) K)}

/-- The dual `W_a^*` of the parameter module `W_a = A^{[a]} ⊗ K_ψ`. -/
noncomputable abbrev parD (ψ : L0 →* Kˣ) (a : ℕ) : Representation K L0 (Fin m → K) :=
  scl ψ⁻¹ (bas L0 (a, true))

/-- The action of `W_a^* ⊗ W` on an encoding. -/
theorem tp_parD_encV (ρ : Representation K L0 W) (ψ : L0 →* Kˣ) (a : ℕ) (A : L0)
    (φ : (Fin m → K) →ₗ[K] W) :
    tp (parD ψ a) ρ A (encV φ) = encV (fun X => ρ A (φ ((((ψ A)⁻¹ : Kˣ) : K) •
      ((((twistHom 2 m a (A : GL (Fin m) K))⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ
        X)))) := by
  set P : Matrix (Fin m) (Fin m) K :=
    (((twistHom 2 m a (A : GL (Fin m) K))⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  have hD : ∀ v, parD ψ a A v = (((ψ A)⁻¹ : Kˣ) : K) • Pᵀ *ᵥ v := fun v => rfl
  have h1 : tp (parD ψ a) ρ A (encV φ) = TensorProduct.map
      (Matrix.toLin' ((((ψ A)⁻¹ : Kˣ) : K) • Pᵀ)) LinearMap.id (encV (ρ A ∘ₗ φ)) := by
    simp only [encV, map_sum, tp_apply, TensorProduct.map_tmul, hD, Matrix.toLin'_apply,
      LinearMap.id_apply, LinearMap.comp_apply, Matrix.smul_mulVec]
  rw [h1, map_encV]
  congr 1
  ext X
  simp [Matrix.transpose_smul, Matrix.smul_mulVec]

/-- **Lifting a linear map modulo `J`** (`tensor:su-cubic-cohomology`): see the module docstring. -/
theorem lin_vec_lift (ρ : Representation K L0 W) (J : Submodule K W)
    (π : W →ₗ[K] W) (hπρ : ∀ g w, π (ρ g w) = ρ g (π w)) (hπJ : ∀ x ∈ J, π x ∈ J)
    (hππ : ∀ w, π (π w) = π w) (ψ : L0 →* Kˣ) (a : ℕ)
    (h1 : H1QuotZero (tp (parD ψ a) ρ) (tJV J).toAddSubgroup ⊥)
    (h : (Fin m → K) →ₗ[K] W) (hπh : ∀ X, π (h X) = h X)
    (heq : ∀ (A : L0) X, h (((ψ A : Kˣ) : K) • (tw a A *ᵥ X)) - ρ A (h X) ∈ J) :
    ∃ y, (∀ A, tp (parD ψ a) ρ A y = y) ∧ LinearMap.lTensor _ π y = y ∧
      ∀ i, h (ev i) - coordV i y ∈ J := by
  set σ := tp (parD ψ a) ρ
  set x := encV (W := W) h
  have hfix : ∀ A : L0, σ A x - x ∈ (tJV J).toAddSubgroup := by
    intro A
    set P : Matrix (Fin m) (Fin m) K :=
      (((twistHom 2 m a (A : GL (Fin m) K))⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    have hP : tw a (A : GL (Fin m) K) * P = 1 := by
      rw [tw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Submodule.mem_toAddSubgroup, tp_parD_encV, encV_sub]
    refine encV_mem J _ fun X => ?_
    have := heq A ((((ψ A)⁻¹ : Kˣ) : K) • (P *ᵥ X))
    rw [Matrix.mulVec_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
      Matrix.mulVec_mulVec, hP, Matrix.one_mulVec] at this
    have := J.neg_mem this
    rwa [neg_sub] at this
  have hinj : H1MapInj σ (tJV J).toAddSubgroup ⊤ := by
    intro c hcJ hc _
    obtain ⟨b, hbJ, hb⟩ := h1 c hcJ fun g h => by
      rw [hc g h, AddSubgroup.mem_bot]; abel
    exact ⟨b, hbJ, fun g => by simpa [sub_eq_zero] using hb g⟩
  obtain ⟨x', -, hxx', hx'⟩ := (family_quotient_cocycles σ (tJV J).toAddSubgroup ⊤ le_top).1
    hinj x (AddSubgroup.mem_top _) hfix
  have hcomm : ∀ A z, σ A (LinearMap.lTensor _ π z) = LinearMap.lTensor _ π (σ A z) := by
    intro A z
    induction z using TensorProduct.inductionOn with
    | tmul u w => simp [σ, tp_apply, hπρ]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hπx : LinearMap.lTensor _ π x = x := by
    rw [lTensor_encV]
    exact congrArg encV (funext hπh)
  refine ⟨LinearMap.lTensor _ π x', fun A => by rw [hcomm, hx'], ?_, fun i => ?_⟩
  · rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show π ∘ₗ π = π from LinearMap.ext hππ]
  · have hd : x - LinearMap.lTensor _ π x' ∈ tJV J := by
      rw [← hπx, ← map_sub]
      exact lTensor_mem_tJV J π hπJ hxx'
    have := coordV_mem J i hd
    rwa [map_sub, coordV_encV] at this

/-- **Fixed tensors give equivariant maps** (`tensor:su-cubic-cohomology`): the coordinates of a tensor
of `W_a^* ⊗ W` fixed by the Levi form a map `W_a → W` that is exactly equivariant. -/
theorem fixed_vec_equiv (ρ : Representation K L0 W) (ψ : L0 →* Kˣ) (a : ℕ)
    (y : (Fin m → K) ⊗[K] W) (hy : ∀ A, tp (parD ψ a) ρ A y = y) (A : L0) (Z : Fin m → K) :
    coordMap y (((ψ A : Kˣ) : K) • (tw a A *ᵥ Z)) = ρ A (coordMap y Z) := by
  set P : Matrix (Fin m) (Fin m) K :=
    (((twistHom 2 m a (A : GL (Fin m) K))⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  have hP : P * tw a (A : GL (Fin m) K) = 1 := by
    rw [tw, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hy' := hy A
  rw [← encV_coordV y] at hy'
  have hφ : (fun Z => ∑ i, Z i • coordV i y) = coordMap y := funext fun Z => (coordMap_apply y Z).symm
  rw [hφ, tp_parD_encV] at hy'
  -- compare coordinates
  have hc : ∀ i, ρ A (coordMap y ((((ψ A)⁻¹ : Kˣ) : K) • (P *ᵥ ev i))) = coordMap y (ev i) := by
    intro i
    have := congrArg (coordV i) hy'
    rwa [coordV_encV, coordV_encV] at this
  have hlin : ∀ X, ρ A (coordMap y ((((ψ A)⁻¹ : Kˣ) : K) • (P *ᵥ X))) = coordMap y X := by
    intro X
    have := lin_mem_of_ev (⊥ : Submodule K W)
      ((ρ A ∘ₗ coordMap y ∘ₗ (Matrix.toLin' ((((ψ A)⁻¹ : Kˣ) : K) • P))) - coordMap y)
      (fun i => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Matrix.toLin'_apply,
          Matrix.smul_mulVec, Submodule.mem_bot, sub_eq_zero]
        exact hc i) X
    simpa [Matrix.smul_mulVec, sub_eq_zero] using this
  have := hlin (((ψ A : Kˣ) : K) • (tw a A *ᵥ Z))
  rw [Matrix.mulVec_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
    Matrix.mulVec_mulVec, hP, Matrix.one_mulVec] at this
  exact this.symm

end Lift

section Add

variable [Fintype K] [CharP K 2] {L0 : Subgroup (GL (Fin m) K)} {W : Type} [AddCommGroup W]
  [Module K W]

/-- The entrywise twist `X^{[a]}` of a vector. -/
noncomputable abbrev vtw (a : ℕ) (X : Fin m → K) : Fin m → K :=
  fun i => iterateFrobenius K 2 a (X i)

omit [Fintype K] in
theorem vtw_smul (a : ℕ) (c : K) (X : Fin m → K) :
    vtw a (c • X) = iterateFrobenius K 2 a c • vtw a X := by
  ext i
  simp [vtw]

omit [Fintype K] in
theorem vtw_tw_mulVec (a b : ℕ) (A : GL (Fin m) K) (X : Fin m → K) :
    vtw b (tw a A *ᵥ X) = tw (a + b) A *ᵥ vtw b X := by
  ext i
  simp only [vtw, Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [tw, twistHom, P6Sym.iterateFrobenius_comp_apply]

theorem vtw_vtw_log (a : ℕ) (ha : a ≤ Nat.log 2 (Fintype.card K)) (X : Fin m → K) :
    vtw (Nat.log 2 (Fintype.card K) - a) (vtw a X) = X := by
  ext i
  simp only [vtw]
  rw [P6Sym.iterateFrobenius_comp_apply, Nat.add_sub_cancel' ha, P6Sym.iterateFrobenius_log]

/-- The character `χ^{-2^a}` of the scalar component `W_a`. -/
noncomputable def chiA (χ : L0 →* Kˣ) (a : ℕ) : L0 →* Kˣ := (powMonoidHom (2 ^ a)).comp χ⁻¹

/-- **Additive maps from the quotient radical parameters** (`tensor:su-cubic-cohomology`): an additive
map `f : K^m → W` (modulo `J`), equivariant modulo `J` for `X ↦ χ(A)^{-1} A X`, with values in the
image of an equivariant projection `π`, agrees modulo `J` with `Σ_a h_a(X^{[a]})`, where each
`h_a` is the coordinate map of a Levi-fixed tensor of `W_a^* ⊗ π(W)`, provided
`H^1(L, W_a^* ⊗ J) = 0` for every `a` (the `2^a`-semilinear components,
`P6Sym.exists_semilinear_decomp`, `family:parabolic-hom`). -/
theorem add_vec_lift (ρ : Representation K L0 W) (J : Submodule K W)
    (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) (π : W →ₗ[K] W) (hπρ : ∀ g w, π (ρ g w) = ρ g (π w))
    (hπJ : ∀ x ∈ J, π x ∈ J) (hππ : ∀ w, π (π w) = π w) (χ : L0 →* Kˣ)
    (h1 : ∀ a, H1QuotZero (tp (parD (chiA χ a) a) ρ) (tJV J).toAddSubgroup ⊥)
    (f : (Fin m → K) → W) (hπf : ∀ X, π (f X) = f X)
    (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ (A : L0) X, f ((((χ A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X)) - ρ A (f X) ∈ J) :
    ∃ y : ℕ → (Fin m → K) ⊗[K] W, (∀ a A, tp (parD (chiA χ a) a) ρ A (y a) = y a) ∧
      (∀ a, LinearMap.lTensor _ π (y a) = y a) ∧
      ∀ X, f X - ∑ a ∈ Finset.range (Nat.log 2 (Fintype.card K)),
        coordMap (y a) (vtw a X) ∈ J := by
  classical
  set e := Nat.log 2 (Fintype.card K)
  have hJ' : ∀ g, J ≤ J.comap (ρ g) := fun g x hx => hJ g x hx
  set ρQ := ρ.quotient J hJ'
  have hρQ : ∀ g x, ρQ g (J.mkQ x) = J.mkQ (ρ g x) := fun _ _ => rfl
  let F : (Fin m → K) →+ W ⧸ J := AddMonoidHom.mk' (fun X => J.mkQ (f X)) fun X Y => by
    rw [← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hadd X Y
  have hF : ∀ X, F X = J.mkQ (f X) := fun _ => rfl
  obtain ⟨ψs, hsum, hsemi, hequiv⟩ := P6Sym.exists_semilinear_decomp (K := K) (p := 2) F
  obtain ⟨sec, hsec⟩ := J.mkQ.exists_rightInverse_of_surjective J.range_mkQ
  have hsec' : ∀ q, J.mkQ (sec q) = q := fun q => LinearMap.congr_fun hsec q
  -- the descended projection
  set πQ : W ⧸ J →ₗ[K] W ⧸ J := J.mapQ J π hπJ
  have hπQ : ∀ w, πQ (J.mkQ w) = J.mkQ (π w) := fun _ => rfl
  have hπQρ : ∀ g q, ρQ g (πQ q) = πQ (ρQ g q) := by
    intro g q
    induction q using Submodule.Quotient.induction_on with
    | H w => rw [← Submodule.mkQ_apply, hπQ, hρQ, hρQ, hπQ, hπρ]
  have key : ∀ a, ∃ y : (Fin m → K) ⊗[K] W, ((∀ A, tp (parD (chiA χ a) a) ρ A y = y) ∧
      LinearMap.lTensor _ π y = y) ∧
        (a < e → ∀ X, π (sec (ψs a X)) - coordMap y (vtw a X) ∈ J) := by
    intro a
    by_cases ha : a < e
    swap
    · exact ⟨0, ⟨fun A => map_zero _, map_zero _⟩, fun h => absurd h ha⟩
    -- equivariance of the component
    have hψeq : ∀ (A : L0) X,
        ψs a ((((χ A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X)) = ρQ A (ψs a X) := by
      intro A X
      let T : (Fin m → K) →ₗ[K] (Fin m → K) :=
        { toFun := fun X => (((χ A)⁻¹ : Kˣ) : K) • ((A : GL (Fin m) K) *ᵥ X)
          map_add' := fun X Y => by simp [Matrix.mulVec_add]
          map_smul' := fun c X => by
            simp only [RingHom.id_apply]
            rw [Matrix.mulVec_smul, smul_comm] }
      refine hequiv T (ρQ A) (fun X => ?_) a X
      change F (T X) = ρQ A (F X)
      rw [hF, hF, hρQ, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact heq A X
    -- the linear map on the twist by `a`
    let hl : (Fin m → K) →ₗ[K] W ⧸ J :=
      { toFun := fun X => ψs a (vtw (e - a) X)
        map_add' := fun X Y => by
          rw [show vtw (e - a) (X + Y) = vtw (e - a) X + vtw (e - a) Y by ext i; simp [vtw],
            map_add]
        map_smul' := fun c X => by
          rw [vtw_smul, hsemi, RingHom.id_apply]
          congr 1
          rw [iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel ha.le]
          exact P6Sym.pow_pow_log c }
    have hhl : ∀ X, hl X = ψs a (vtw (e - a) X) := fun _ => rfl
    have hleq : ∀ (A : L0) X, hl ((((chiA χ a) A : Kˣ) : K) • (tw a (A : GL (Fin m) K) *ᵥ X)) =
        ρQ A (hl X) := by
      intro A X
      rw [hhl, hhl, vtw_smul, vtw_tw_mulVec, Nat.add_sub_cancel' ha.le, tw_log_zero, ← hψeq]
      congr 2
      simp only [chiA, MonoidHom.comp_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val,
        iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.add_sub_cancel' ha.le]
      exact P6Sym.pow_pow_log _
    set h : (Fin m → K) →ₗ[K] W := π ∘ₗ sec ∘ₗ hl
    have hmk : ∀ X, J.mkQ (h X) = πQ (hl X) := fun X => by
      simp only [h, LinearMap.comp_apply, ← hπQ, hsec']
    obtain ⟨y, hyfix, hyπ, hyc⟩ := lin_vec_lift ρ J π hπρ hπJ hππ (chiA χ a) a (h1 a) h
      (fun X => hππ _) (fun A X => by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hmk, ← hρQ, hmk,
          hleq, hπQρ, sub_self])
    refine ⟨y, ⟨hyfix, hyπ⟩, fun _ X => ?_⟩
    have hc := lin_mem_of_ev J (h - coordMap y) (fun i => by
      rw [LinearMap.sub_apply, coordMap_ev]; exact hyc i) (vtw a X)
    rw [LinearMap.sub_apply] at hc
    have e1 : h (vtw a X) = π (sec (ψs a X)) := by
      simp only [h, LinearMap.comp_apply, hhl]
      exact congrArg (fun Z => π (sec (ψs a Z))) (vtw_vtw_log a ha.le X)
    rwa [e1] at hc
  choose y hy using key
  refine ⟨y, fun a A => (hy a).1.1 A, fun a => (hy a).1.2, fun X => ?_⟩
  have h1' : f X - ∑ a ∈ Finset.range e, π (sec (ψs a X)) ∈ J := by
    have hsum' : ∀ v, F v = ∑ s ∈ Finset.range e, ψs s v := hsum
    have hq : ∀ a, J.mkQ (π (sec (ψs a X))) = πQ (ψs a X) := fun a => by rw [← hπQ, hsec']
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
    simp only [hq]
    rw [← map_sum, ← hsum', hF, hπQ, hπf, sub_self]
  have h2 : ∑ a ∈ Finset.range e, (π (sec (ψs a X)) - coordMap (y a) (vtw a X)) ∈ J :=
    J.sum_mem fun a ha => (hy a).2 (Finset.mem_range.1 ha) X
  have := J.add_mem h1' h2
  rw [Finset.sum_sub_distrib] at this
  convert this using 1
  abel

end Add

end GroupIso.W6CubH1
