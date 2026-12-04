import GroupIso.Classical.W6CubH1.Tensor
import GroupIso.Classical.Cocycles
import GroupIso.Classical.OddWhole.Sym.Semilinear

/-!
# Additive Levi maps from the radical parameters vanish modulo `J` (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`), namespace `GroupIso.W6CubH1`. Let `SL_m(K) ≤ L ≤ GL_m(K)` act on a
module `W` with an invariant subspace `J`, and on matrices by `X ↦ A X (A^{[s]})ᵀ` (the radical
parameters `A^{[a]} ⊗ A^{[a+s]}` of `tensor:su-cubic-cohomology` and `Λ²A` of `tensor:omega-cubic-cohomology`, through
`X ↦ X + X^†`). The paper's argument: "A first nonzero weight ... is an additive `L'`-equivariant
map from one of the whole quadratic products `S` to `(T/J(T))_d`. But `Hom_{L'}(S, T_d) = 0`,
`Ext^1_{L'}(S, J_d) = 0` ... a linear lift of a map `S → T_d/J_d` has equivariance defect a
`1`-cocycle in `Hom(S, J_d)` ... Subtract its primitive to get an equivariant lift in
`Hom_{L'}(S, T_d) = 0`" (`tensor:su-cubic-cohomology`).

* `lin_hom_mem`: a `K`-linear map `h : Mat_m(K) → W`, equivariant modulo `J` for the twisted
  action `X ↦ A^{[a]} X (A^{[b]})ᵀ`, takes values in `J` if `(D ⊗ W)^L = 0` and
  `H^1(L, D ⊗ J) = 0`, `D = E^{[a]*} ⊗ E^{[b]*}`. The map is encoded by the tensor
  `Σ_{i,j} e_i ⊗ e_j ⊗ h(E_{ij}) ∈ D ⊗ W`, which is fixed modulo `D ⊗ J`; it lifts to a fixed
  tensor (`family:quotient-cocycles` (1)), which is zero.
* `add_hom_mem`: the same for additive maps, through the `2^a`-semilinear components
  (`P6Sym.exists_semilinear_decomp`, `family:parabolic-hom`).

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] {m : ℕ}

/-- The standard basis vectors of `K^m`. -/
abbrev ev (i : Fin m) : Fin m → K := Pi.single i 1

/-- The encoding `Σ_{i,j} e_i ⊗ e_j ⊗ φ(E_{ij})` of a linear map from matrices. -/
noncomputable def enc {W : Type} [AddCommGroup W] [Module K W]
    (φ : Matrix (Fin m) (Fin m) K → W) : ((Fin m → K) ⊗[K] (Fin m → K)) ⊗[K] W :=
  ∑ i, ∑ j, ((ev i : Fin m → K) ⊗ₜ[K] (ev j : Fin m → K)) ⊗ₜ[K] φ (Matrix.single i j 1)

theorem mulVec_ev (M : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    M *ᵥ (ev i : Fin m → K) = ∑ k, M k i • (ev k : Fin m → K) := by
  ext l
  simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]

theorem sum_single_mul (M N : Matrix (Fin m) (Fin m) K) (k l : Fin m) :
    ∑ i, ∑ j, (M k i * N l j) • Matrix.single i j (1 : K) = Mᵀ * Matrix.single k l 1 * N := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- Change of basis in the encoding: `(M ⊗ N ⊗ 1) enc(φ) = enc(φ(Mᵀ · N))` for linear `φ`. -/
theorem map_enc {W : Type} [AddCommGroup W] [Module K W] (M N : Matrix (Fin m) (Fin m) K)
    (φ : Matrix (Fin m) (Fin m) K →ₗ[K] W) :
    TensorProduct.map (TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' N)) LinearMap.id
        (enc (W := W) φ) = enc (fun X => φ (Mᵀ * X * N)) := by
  set F : Fin m → Fin m → Fin m → Fin m → ((Fin m → K) ⊗[K] (Fin m → K)) ⊗[K] W :=
    fun i j k l => (M k i * N l j) • (((ev k : Fin m → K) ⊗ₜ[K] (ev l : Fin m → K)) ⊗ₜ[K]
      φ (Matrix.single i j 1)) with hF
  have lhs : TensorProduct.map (TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' N))
      LinearMap.id (enc (W := W) φ) = ∑ i, ∑ j, ∑ l, ∑ k, F i j k l := by
    simp only [enc, map_sum, TensorProduct.map_tmul, Matrix.toLin'_apply, LinearMap.id_apply,
      mulVec_ev, TensorProduct.sum_tmul, TensorProduct.tmul_sum, hF]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_smul, mul_comm (N l j)]
  have rhs : enc (fun X => φ (Mᵀ * X * N)) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
    simp only [enc, ← sum_single_mul, map_sum, map_smul, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, hF]
  rw [lhs, rhs]
  calc ∑ i, ∑ j, ∑ l, ∑ k, F i j k l = ∑ i, ∑ j, ∑ k, ∑ l, F i j k l := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, F i j k l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ l, ∑ j, F i j k l := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_comm

theorem enc_comp {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (f : W →ₗ[K] W') (φ : Matrix (Fin m) (Fin m) K → W) :
    LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin m → K)) f (enc φ) = enc (fun X => f (φ X)) := by
  simp [enc, map_sum]

theorem enc_add {W : Type} [AddCommGroup W] [Module K W] (φ ψ : Matrix (Fin m) (Fin m) K → W) :
    enc φ + enc ψ = enc (fun X => φ X + ψ X) := by
  simp only [enc, TensorProduct.tmul_add, Finset.sum_add_distrib]

theorem enc_sub {W : Type} [AddCommGroup W] [Module K W] (φ ψ : Matrix (Fin m) (Fin m) K → W) :
    enc φ - enc ψ = enc (fun X => φ X - ψ X) := by
  rw [sub_eq_iff_eq_add, enc_add]
  simp

/-- `D ⊗ J` inside `D ⊗ W`, `D = K^m ⊗ K^m`. -/
noncomputable def tJ {W : Type} [AddCommGroup W] [Module K W] (J : Submodule K W) :
    Submodule K (((Fin m → K) ⊗[K] (Fin m → K)) ⊗[K] W) :=
  LinearMap.range (LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin m → K)) J.subtype)

/-- `D ⊗ J` as an additive subgroup. -/
noncomputable def tJA {W : Type} [AddCommGroup W] [Module K W] (J : Submodule K W) :
    AddSubgroup (((Fin m → K) ⊗[K] (Fin m → K)) ⊗[K] W) :=
  (tJ J).toAddSubgroup

theorem enc_mem {W : Type} [AddCommGroup W] [Module K W] (J : Submodule K W)
    (φ : Matrix (Fin m) (Fin m) K → W) (hφ : ∀ X, φ X ∈ J) :
    enc φ ∈ tJ J := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  exact ⟨((ev i : Fin m → K) ⊗ₜ[K] (ev j : Fin m → K)) ⊗ₜ[K] ⟨_, hφ _⟩, rfl⟩

/-- The coordinate `(k, l)` of the first two tensor factors. -/
noncomputable def coordKL {W : Type} [AddCommGroup W] [Module K W] (k l : Fin m) :
    ((Fin m → K) ⊗[K] (Fin m → K)) ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap ∘ₗ LinearMap.rTensor W
    (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (LinearMap.proj k) (LinearMap.proj l)))

theorem coordKL_tmul {W : Type} [AddCommGroup W] [Module K W] (k l : Fin m) (u v : Fin m → K)
    (w : W) : coordKL k l ((u ⊗ₜ[K] v) ⊗ₜ[K] w) = (u k * v l) • w := by
  simp [coordKL]

theorem coordKL_enc {W : Type} [AddCommGroup W] [Module K W] (k l : Fin m)
    (φ : Matrix (Fin m) (Fin m) K → W) : coordKL k l (enc φ) = φ (Matrix.single k l 1) := by
  simp only [enc, map_sum, coordKL_tmul, ev, Pi.single_apply]
  simp [Finset.sum_ite_eq]

theorem coordKL_mem {W : Type} [AddCommGroup W] [Module K W] (J : Submodule K W) (k l : Fin m)
    {z : ((Fin m → K) ⊗[K] (Fin m → K)) ⊗[K] W}
    (hz : z ∈ tJ J) :
    coordKL k l z ∈ J := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul d j =>
    induction d using TensorProduct.inductionOn with
    | tmul u v => simpa [coordKL_tmul] using J.smul_mem _ j.2
    | add d₁ d₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add]
      exact J.add_mem h₁ h₂
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact J.add_mem h₁ h₂

variable [Fintype K] [CharP K 2]

/-- The matrix of the Frobenius twist `A^{[a]}`. -/
noncomputable abbrev tw (a : ℕ) (A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  ((twistHom 2 m a A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)

omit [Fintype K] in
/-- The matrix of the dual twist is the inverse transpose. -/
theorem twistDual_true (a : ℕ) (A : GL (Fin m) K) :
    ((twistDualHom 2 m a true A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      ((((twistHom 2 m a A)⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K)ᵀ := rfl

omit [Fintype K] in
/-- **`K`-linear maps from the twisted matrices** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`): a linear
map `h : Mat_m(K) → W` that is equivariant modulo `J` for `X ↦ A^{[a]} X (A^{[b]})ᵀ` takes values
in `J`, provided `(E^{[a]*} ⊗ E^{[b]*} ⊗ W)^L = 0` and `H^1(L, E^{[a]*} ⊗ E^{[b]*} ⊗ J) = 0`. -/
theorem lin_hom_mem (L0 : Subgroup (GL (Fin m) K)) {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K L0 W) (J : Submodule K W) (a b : ℕ)
    (h0 : H0Zero (tp (tp (basic 2 L0.subtype (a, true)) (basic 2 L0.subtype (b, true))) ρ))
    (h1 : H1QuotZero (tp (tp (basic 2 L0.subtype (a, true)) (basic 2 L0.subtype (b, true))) ρ)
      (tJA (m := m) J) ⊥)
    (h : Matrix (Fin m) (Fin m) K →ₗ[K] W)
    (heq : ∀ A : L0, ∀ X, h (tw a A * X * (tw b A)ᵀ) - ρ A (h X) ∈ J) : ∀ X, h X ∈ J := by
  set σ := tp (tp (basic 2 L0.subtype (a, true)) (basic 2 L0.subtype (b, true))) ρ
  set J' := tJ (m := m) J
  set x := enc (fun X => h X)
  -- the encoding is fixed modulo `D ⊗ J`
  have hfix : ∀ A : L0, σ A x - x ∈ tJA (m := m) J := by
    intro A
    set Pi : Matrix (Fin m) (Fin m) K := (((twistHom 2 m a (A : GL (Fin m) K))⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K)
    set Ri : Matrix (Fin m) (Fin m) K := (((twistHom 2 m b (A : GL (Fin m) K))⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K)
    have hP : tw a (A : GL (Fin m) K) * Pi = 1 := by
      rw [tw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hR : tw b (A : GL (Fin m) K) * Ri = 1 := by
      rw [tw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hσ : σ A x = LinearMap.lTensor _ (ρ A) (TensorProduct.map (TensorProduct.map
        (Matrix.toLin' Piᵀ) (Matrix.toLin' Riᵀ)) LinearMap.id x) := by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
      simp only [σ, tp_apply, LinearMap.comp_id]
      congr 2
    rw [hσ, map_enc, enc_comp]
    simp only [Matrix.transpose_transpose]
    rw [enc_sub]
    refine enc_mem J _ fun X => ?_
    have := heq A (Pi * X * Riᵀ)
    rw [show tw a (A : GL (Fin m) K) * (Pi * X * Riᵀ) * (tw b (A : GL (Fin m) K))ᵀ = X by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hR, Matrix.transpose_one, Matrix.mul_one]] at this
    have := J.neg_mem this
    rwa [neg_sub] at this
  -- `H^1(L, D ⊗ J) = 0` makes `H^1(D ⊗ J) → H^1(D ⊗ W)` injective
  have hinj : H1MapInj σ (tJA (m := m) J) ⊤ := by
    intro c hcJ hc _
    obtain ⟨b, hbJ, hb⟩ := h1 c hcJ fun g h => by
      rw [hc g h, AddSubgroup.mem_bot]; abel
    exact ⟨b, hbJ, fun g => by simpa [sub_eq_zero] using hb g⟩
  obtain ⟨x', -, hxx', hx'⟩ := (family_quotient_cocycles σ (tJA (m := m) J) ⊤ le_top).1 hinj x
    (AddSubgroup.mem_top _) hfix
  have hx'0 : x' ∈ tJA (m := m) J := by
    have := h0 x' (AddSubgroup.mem_top _) fun g => by
      rw [hx' g, sub_self]; exact AddSubgroup.zero_mem _
    rw [AddSubgroup.mem_bot] at this
    rw [this]
    exact AddSubgroup.zero_mem _
  have hxx'' := (tJA (m := m) J).add_mem hxx' hx'0
  rw [sub_add_cancel] at hxx''
  -- read off the coordinates
  have hE : ∀ k l, h (Matrix.single k l 1) ∈ J := fun k l => by
    have := coordKL_mem J k l hxx''
    rwa [coordKL_enc] at this
  intro X
  rw [Matrix.matrix_eq_sum_single X, map_sum]
  refine J.sum_mem fun i _ => ?_
  rw [map_sum]
  refine J.sum_mem fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
  exact J.smul_mem _ (hE i j)

omit [Fintype K] in
theorem tw_map (a t : ℕ) (A : GL (Fin m) K) :
    (tw a A).map (iterateFrobenius K 2 t) = tw (a + t) A := by
  ext i j
  simp [tw, twistHom, P6Sym.iterateFrobenius_comp_apply]

omit [Fintype K] in
theorem tw_zero (A : GL (Fin m) K) : tw 0 A = (A : Matrix (Fin m) (Fin m) K) := by
  ext i j
  simp [tw, twistHom]

theorem tw_log (a : ℕ) (A : GL (Fin m) K) :
    tw (a + Nat.log 2 (Fintype.card K)) A = tw a A := by
  ext i j
  simp only [tw, twistHom, Matrix.GeneralLinearGroup.map_apply]
  rw [← P6Sym.iterateFrobenius_comp_apply, P6Sym.iterateFrobenius_log]

theorem tw_log_zero (A : GL (Fin m) K) :
    tw (Nat.log 2 (Fintype.card K)) A = (A : Matrix (Fin m) (Fin m) K) := by
  rw [← zero_add (Nat.log 2 (Fintype.card K)), tw_log, tw_zero]

theorem map_log (X : Matrix (Fin m) (Fin m) K) (a : ℕ) (ha : a ≤ Nat.log 2 (Fintype.card K)) :
    (X.map (iterateFrobenius K 2 a)).map (iterateFrobenius K 2 (Nat.log 2 (Fintype.card K) - a)) =
      X := by
  ext i j
  simp only [Matrix.map_apply]
  rw [P6Sym.iterateFrobenius_comp_apply, Nat.add_sub_cancel' ha, P6Sym.iterateFrobenius_log]

/-- **Additive maps from the twisted matrices** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`;
the prime-field components of `tensor:su-cubic-cohomology`, "after prime-field scalar extension"). An
additive map `f : Mat_m(K) → W` (modulo `J`) that is equivariant modulo `J` for
`X ↦ A X (A^{[s]})ᵀ` takes values in `J`, provided `(E^{[a]*} ⊗ E^{[a+s]*} ⊗ W)^L = 0` and
`H^1(L, E^{[a]*} ⊗ E^{[a+s]*} ⊗ J) = 0` for every `a`. The `2^a`-semilinear components of
`f` modulo `J` (`P6Sym.exists_semilinear_decomp`) become `K`-linear on the twist by `a`, and each
vanishes by `lin_hom_mem`. -/
theorem add_hom_mem (L0 : Subgroup (GL (Fin m) K)) {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K L0 W) (J : Submodule K W) (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) (s : ℕ)
    (h0 : ∀ a, H0Zero (tp (tp (basic 2 L0.subtype (a, true)) (basic 2 L0.subtype (a + s, true)))
      ρ))
    (h1 : ∀ a, H1QuotZero (tp (tp (basic 2 L0.subtype (a, true))
      (basic 2 L0.subtype (a + s, true))) ρ) (tJA (m := m) J) ⊥)
    (f : Matrix (Fin m) (Fin m) K → W) (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ (A : L0) X,
      f ((A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ) - ρ A (f X) ∈ J) :
    ∀ X, f X ∈ J := by
  have hJ' : ∀ g, J ≤ J.comap (ρ g) := fun g x hx => hJ g x hx
  set ρQ := ρ.quotient J hJ'
  have hρQ : ∀ g x, ρQ g (J.mkQ x) = J.mkQ (ρ g x) := fun _ _ => rfl
  let F : Matrix (Fin m) (Fin m) K →+ W ⧸ J := AddMonoidHom.mk' (fun X => J.mkQ (f X)) fun X Y => by
    rw [← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hadd X Y
  have hF : ∀ X, F X = J.mkQ (f X) := fun _ => rfl
  obtain ⟨ψ, hsum, hsemi, hequiv⟩ := P6Sym.exists_semilinear_decomp (K := K) (p := 2) F
  set e := Nat.log 2 (Fintype.card K)
  obtain ⟨sec, hsec⟩ := J.mkQ.exists_rightInverse_of_surjective J.range_mkQ
  have hsec' : ∀ q, J.mkQ (sec q) = q := fun q => LinearMap.congr_fun hsec q
  -- each semilinear component vanishes
  have hψ : ∀ a < e, ∀ X, ψ a X = 0 := by
    intro a ha
    -- equivariance of the component
    have hψeq : ∀ (A : L0) X,
        ψ a ((A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ) = ρQ A (ψ a X) := by
      intro A X
      let T : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K :=
        { toFun := fun X => (A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ
          map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c X => by simp }
      refine hequiv T (ρQ A) (fun X => ?_) a X
      change F (T X) = ρQ A (F X)
      rw [hF, hF, hρQ, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact heq A X
    -- the linear map on the twist by `a`
    let hl : Matrix (Fin m) (Fin m) K →ₗ[K] W ⧸ J :=
      { toFun := fun X => ψ a (X.map (iterateFrobenius K 2 (e - a)))
        map_add' := fun X Y => by rw [Matrix.map_add _ (map_add _), map_add]
        map_smul' := fun c X => by
          rw [Matrix.map_smul' _ _ _ (map_mul _), hsemi, RingHom.id_apply]
          congr 1
          rw [iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel ha.le]
          exact P6Sym.pow_pow_log c }
    have hhl : ∀ X, hl X = ψ a (X.map (iterateFrobenius K 2 (e - a))) := fun _ => rfl
    have hlin := lin_hom_mem L0 ρ J a (a + s) (h0 a) (h1 a) (sec ∘ₗ hl) fun A X => by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, LinearMap.comp_apply,
        LinearMap.comp_apply, hsec', ← hρQ, hsec', hhl, hhl, Matrix.map_mul, Matrix.map_mul,
        Matrix.transpose_map, tw_map, tw_map, Nat.add_sub_cancel' ha.le, tw_log_zero,
        show a + s + (e - a) = s + e by omega, tw_log, sub_eq_zero]
      exact hψeq A _
    intro X
    have := hlin (X.map (iterateFrobenius K 2 a))
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.comp_apply, hsec',
      hhl, map_log X a ha.le] at this
    exact this
  intro X
  have h := hsum X
  rw [Finset.sum_eq_zero fun a ha => hψ a (Finset.mem_range.1 ha) X, hF,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact h

end GroupIso.W6CubH1
