import GroupIso.Classical.W4PrB.SUNat
import GroupIso.Classical.Pairing.Base

/-!
# `tensor:su-cubic-cohomology`: cubic modules with a nontrivial central character (wave 4, `PrB`)

Helpers for `GroupIso.Classical.su_cubic_h1_quot` (`family:cohomology-cubic-pairing-quotients`), namespace
`GroupIso.W4PrB`. For `T = T₁ ⊗ T₂ ⊗ T₃` (twisted natural or dual modules of `SU(σ, H)`) and its
pairing submodule `J(T)`, `H^1(SU(σ, H), T/J(T)) = 0` when a norm-one scalar `c` acts on `T` by
`μ(c) ≠ 1`, by the method the paper uses for the square modules (`family:binary-acyclic`):

* `pairingSub_stable`: `J(T)`, defined from `SU`-invariants, is stable under `U(σ, H)` (which
  normalizes `SU(σ, H)`), so `T/J(T)` is a `U(σ, H)`-module;
* central scalars (`family:binary-acyclic`): `H^1(U(σ, H), T/J(T)) = 0`;
* `cube_weights`, `quot_weights_of`: the torus weights of `T` in an orthonormal basis are supported
  on at most three coordinates, and so are those of the quotient `T/J(T)` (a weight vector of the
  quotient lifts to one of `T` by averaging over the diagonal norm-one torus, of odd order);
* `family:unitary-h1-transfer` (`P6bC2BA.h1Zero_su_of_u`, `n > 3 + 3`).

The trivial-central-character case uses the parabolic argument in
`GroupIso.Classical.su_cubic_h1_quot_trivChar` (`Classical/Pairing/CubicB.lean`), with the
odd-index restriction and `W6CubH1`'s even- and odd-dimensional stabilizer calculations.
-/

namespace GroupIso.W4PrB

open Matrix GroupIso.Classical GroupIso.Classical.P6bC2BA
open scoped TensorProduct

variable {K : Type} [Field K] {n : ℕ}

/-! ## The diagonal torus of `U(σ, 1)` -/

section Torus

/-- The diagonal elements of `U(σ, 1)`. -/
def diagSub (σ : K ≃+* K) : Subgroup (uG σ (1 : Matrix (Fin n) (Fin n) K)) where
  carrier := {t | ∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0}
  one_mem' := fun i j h => by simp [Matrix.one_apply_ne h]
  mul_mem' := fun {a b} ha hb i j h => by
    change (((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((b : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K)) i j = 0
    rw [eq_diagonal_of _ ha, eq_diagonal_of _ hb, diagonal_mul_diagonal, diagonal_apply_ne _ h]
  inv_mem' := fun {a} ha => (inv_diag_of_diag (a : GL (Fin n) K) ha).1

theorem mem_diagSub {σ : K ≃+* K} {t : uG σ (1 : Matrix (Fin n) (Fin n) K)} :
    t ∈ diagSub σ ↔ ∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0 :=
  Iff.rfl

instance [Finite K] (σ : K ≃+* K) : Finite (diagSub (n := n) σ) := by
  have : Finite (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Finite (Fin n → Fin n → K))
  exact Finite.of_injective (fun t : diagSub (n := n) σ =>
    (((t : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    fun a b h => Subtype.ext (Subtype.ext (Units.ext h))

/-- In characteristic two the diagonal torus has odd order: it has no involution. -/
theorem diagSub_card_odd [Finite K] [CharP K 2] (σ : K ≃+* K) :
    ¬2 ∣ Nat.card (diagSub (n := n) σ) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have ht1 : t ≠ 1 := by
    intro e; rw [e, orderOf_one] at ht; exact absurd ht (by norm_num)
  apply ht1
  set T := ((((t : diagSub σ) : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) :
    Matrix (Fin n) (Fin n) K) with hT
  have hTd := eq_diagonal_of T t.2
  have hTT : T * T = 1 := by
    have := congrArg (fun x : diagSub (n := n) σ =>
      (((x : uG σ (1 : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ht2
    simpa [pow_two] using this
  have hdiag : ∀ i, T i i = 1 := fun i => by
    have := congrFun (congrFun hTT i) i
    rw [hTd, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq] at this
    have h0 : (T i i + 1) * (T i i + 1) = 0 := by
      have e : (T i i + 1) * (T i i + 1) = T i i * T i i + 1 + (T i i + T i i) := by ring
      rw [e, this, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
    have := mul_self_eq_zero.1 h0
    rw [← CharTwo.neg_eq (1 : K)] at this
    exact eq_of_add_neg_eq_zero this
  have hT1 : T = 1 := by
    rw [hTd]; ext i j
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  exact Subtype.ext (Subtype.ext (Units.ext hT1))

/-- **Weights of a quotient**: if every torus weight of `M` is supported on at most `r`
coordinates, so is every torus weight of a quotient `M/J` (characteristic two, so the diagonal
torus has odd order): a weight vector `v = [x]` of `M/J` with character `χ` lifts to the weight
vector `∑_t χ(t)⁻¹ t x` of `M`. -/
theorem quot_weights_of [Finite K] [CharP K 2] (σ : K ≃+* K) {M : Type} [AddCommGroup M]
    [Module K M] (ρ : Representation K (uG σ (1 : Matrix (Fin n) (Fin n) K)) M) (r : ℕ)
    (J : Submodule K M) (hJ : ∀ g, J ≤ J.comap (ρ g)) (hw : WeightBound σ ρ r) :
    WeightBound σ (ρ.quotient J hJ) r := by
  classical
  intro v χ hv hχ
  have hq : ∀ g x, ρ.quotient J hJ g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ρ g x) := fun _ _ => rfl
  have hχ' : ∀ t ∈ diagSub (n := n) σ, ρ.quotient J hJ t v = χ t • v := fun t ht => hχ t ht
  have hχ0 : ∀ t ∈ diagSub (n := n) σ, χ t ≠ 0 := by
    intro t ht h0
    apply hv
    have e := hχ' t ht
    rw [h0, zero_smul] at e
    have : ρ.quotient J hJ t⁻¹ (ρ.quotient J hJ t v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [← this, e, map_zero]
  have hχmul : ∀ s ∈ diagSub (n := n) σ, ∀ t ∈ diagSub (n := n) σ, χ (s * t) = χ s * χ t := by
    intro s hs t ht
    have e1 := hχ' (s * t) ((diagSub σ).mul_mem hs ht)
    rw [map_mul, mul_apply_eq_comp, hχ' t ht, map_smul, hχ' s hs, smul_smul] at e1
    exact (smul_left_injective K hv e1).symm.trans (mul_comm _ _)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J v
  have : Fintype (diagSub (n := n) σ) := Fintype.ofFinite _
  set y : M := ∑ d : diagSub (n := n) σ, (χ d)⁻¹ • ρ d x with hy
  have hcard : (Fintype.card (diagSub (n := n) σ) : K) = 1 := by
    have hodd := diagSub_card_odd (n := n) σ
    rw [Nat.card_eq_fintype_card, Nat.two_dvd_ne_zero] at hodd
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card (diagSub (n := n) σ) = 2 * k + 1 :=
      ⟨Fintype.card (diagSub (n := n) σ) / 2, by omega⟩
    rw [hk]; push_cast; rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  have hymk : (Submodule.Quotient.mk y : M ⧸ J) = Submodule.Quotient.mk x := by
    rw [hy, ← Submodule.mkQ_apply, map_sum]
    have e : ∀ d : diagSub (n := n) σ, J.mkQ ((χ d)⁻¹ • ρ d x) =
        Submodule.Quotient.mk x := fun d => by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← hq, hχ' d d.2, smul_smul, inv_mul_cancel₀ (hχ0 d d.2),
        one_smul]
    rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul K, hcard, one_smul]
  have hy0 : y ≠ 0 := fun h => hv (by rw [← hymk, h, Submodule.Quotient.mk_zero])
  refine hw y χ hy0 fun t ht => ?_
  have htD : t ∈ diagSub (n := n) σ := ht
  set t' : diagSub (n := n) σ := ⟨t, htD⟩
  rw [hy, map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft t')]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Equiv.coe_mulLeft, map_smul, Subgroup.coe_mul, smul_smul]
  rw [← mul_apply_eq_comp, ← map_mul, hχmul t htD d d.2, _root_.mul_inv_rev,
    mul_comm (χ d)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hχ0 t htD), one_mul]

/-- `quot_weights_of` for a representation pulled back along `e`. -/
theorem quot_weights_comp [Finite K] [CharP K 2] (σ : K ≃+* K) {G : Type} [Group G] {M : Type}
    [AddCommGroup M] [Module K M] (ρ : Representation K G M)
    (e : uG σ (1 : Matrix (Fin n) (Fin n) K) →* G) (r : ℕ)
    (J : Submodule K M) (hJ : ∀ g, J ≤ J.comap (ρ g)) (hw : WeightBound σ (ρ.comp e) r) :
    WeightBound σ ((ρ.quotient J hJ).comp e) r := by
  have h := quot_weights_of σ (ρ.comp e) r J (fun g => hJ (e g)) hw
  intro v χ hv hχ
  exact h v χ hv hχ

end Torus

/-! ## The weights of the cubic module -/

section Cube

/-- The coordinate functional `a ⊗ b ⊗ c ↦ a_i b_j c_k` of `K^n ⊗ K^n ⊗ K^n`. -/
noncomputable def ev3 (i j k : Fin n) : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj i)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj j) (LinearMap.proj k))

theorem ev3_tmul (i j k : Fin n) (a b c : Fin n → K) :
    ev3 i j k (a ⊗ₜ (b ⊗ₜ c)) = a i * (b j * c k) := by
  simp [ev3]

theorem mulVec_diag_apply (D : Matrix (Fin n) (Fin n) K) (hD : ∀ j k, j ≠ k → D j k = 0)
    (a : Fin n → K) (i : Fin n) : (D *ᵥ a) i = D i i * a i := by
  rw [eq_diagonal_of D hD, Matrix.mulVec_diagonal]
  simp

theorem ev3_diag (D₀ D₁ D₂ : Matrix (Fin n) (Fin n) K) (h₀ : ∀ j k, j ≠ k → D₀ j k = 0)
    (h₁ : ∀ j k, j ≠ k → D₁ j k = 0) (h₂ : ∀ j k, j ≠ k → D₂ j k = 0) (i j k : Fin n)
    (y : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :
    ev3 i j k (TensorProduct.map (Matrix.toLin' D₀)
        (TensorProduct.map (Matrix.toLin' D₁) (Matrix.toLin' D₂)) y) =
      (D₀ i i * (D₁ j j * D₂ k k)) * ev3 i j k y := by
  induction y using TensorProduct.inductionOn with
  | tmul a bc =>
    induction bc using TensorProduct.inductionOn with
    | tmul b c =>
      simp only [TensorProduct.map_tmul, Matrix.toLin'_apply, ev3_tmul, mulVec_diag_apply _ h₀,
        mulVec_diag_apply _ h₁, mulVec_diag_apply _ h₂]
      ring
    | add u w hu hw =>
      simp only [TensorProduct.tmul_add, map_add, hu, hw, mul_add]
  | add u w hu hw => simp only [map_add, hu, hw, mul_add]

theorem ev3_sep (y : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (h : ∀ i j k, ev3 i j k y = 0) : y = 0 := by
  set B := (Pi.basisFun K (Fin n)).tensorProduct
    ((Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n)))
  have hB : ∀ i j k (z : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      B.repr z (i, (j, k)) = ev3 i j k z := by
    intro i j k z
    induction z using TensorProduct.inductionOn with
    | tmul a bc =>
      induction bc using TensorProduct.inductionOn with
      | tmul b c =>
        simp only [B, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, ev3_tmul, smul_eq_mul]
        ring
      | add u w hu hw =>
        simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply] at hu hw ⊢
        rw [hu, hw]
    | add u w hu hw =>
      simp only [map_add, Finsupp.add_apply] at hu hw ⊢
      rw [hu, hw]
  apply B.repr.injective
  ext ⟨i, j, k⟩
  rw [hB, h, map_zero, Finsupp.zero_apply]

theorem matRep_eq_toLin' {D : Type*} [Group D] (ρ : D →* GL (Fin n) K) (g : D) :
    matRep ρ g = Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) K) :=
  LinearMap.ext fun v => by rw [matRep_apply, Matrix.toLin'_apply]

variable [CharP K 2]

/-- The `U(σ, H)`-module `V^{[r]}` (`s = (r, false)`) or `V^{[r]*}` (`s = (r, true)`). -/
noncomputable abbrev ρU (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (s : ℕ × Bool) :
    Representation K (uG σ H) (Fin n → K) :=
  (matRep (twistDualHom 2 n s.1 s.2)).comp (uG σ H).subtype

/-- **The weights of `T = T₁ ⊗ T₂ ⊗ T₃`** in an orthonormal basis `P`: the coordinates of
`(C₁ ⊗ C₂ ⊗ C₃) x` (`vec_coord`) are weight vectors supported on at most three coordinates. -/
theorem cube_weights (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) (sl : Fin 3 → ℕ × Bool) :
    WeightBound σ ((cubeRep (ρU σ H (sl 0)) (ρU σ H (sl 1)) (ρU σ H (sl 2))).comp
      (uConj σ H P hP).toMonoidHom) 3 := by
  obtain ⟨C₀, C₀', hC₀, hD₀⟩ := vec_coord σ P (sl 0).1 (sl 0).2
  obtain ⟨C₁, C₁', hC₁, hD₁⟩ := vec_coord σ P (sl 1).1 (sl 1).2
  obtain ⟨C₂, C₂', hC₂, hD₂⟩ := vec_coord σ P (sl 2).1 (sl 2).2
  set L := TensorProduct.map (Matrix.toLin' C₀)
    (TensorProduct.map (Matrix.toLin' C₁) (Matrix.toLin' C₂)) with hL
  set L' := TensorProduct.map (Matrix.toLin' C₀')
    (TensorProduct.map (Matrix.toLin' C₁') (Matrix.toLin' C₂')) with hL'
  have hLL : ∀ y, L' (L y) = y := fun y => by
    rw [← LinearMap.comp_apply, hL, hL', ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hC₀, hC₁, hC₂,
      Matrix.toLin'_one, TensorProduct.map_id, TensorProduct.map_id, LinearMap.id_apply]
  let ℓ : Fin n × Fin n × Fin n → _ →ₗ[K] K := fun ijk => ev3 ijk.1 ijk.2.1 ijk.2.2 ∘ₗ L
  refine weights_of_coords σ _ 3 ℓ (fun x hx => ?_) (fun ijk => {ijk.1, ijk.2.1, ijk.2.2})
    (fun ijk => Finset.card_le_three) (fun ijk t ht hSt x => ?_)
  · by_contra hall
    push Not at hall
    apply hx
    have h0 : L x = 0 := ev3_sep _ fun i j k => hall (i, j, k)
    rw [← hLL x, h0, map_zero]
  · obtain ⟨i, j, k⟩ := ijk
    obtain ⟨D₀, hD₀d, hD₀1, hact₀⟩ := hD₀ t ht
    obtain ⟨D₁, hD₁d, hD₁1, hact₁⟩ := hD₁ t ht
    obtain ⟨D₂, hD₂d, hD₂1, hact₂⟩ := hD₂ t ht
    have hti : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1 := hSt i (by simp)
    have htj : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j j = 1 := hSt j (by simp)
    have htk : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k k = 1 := hSt k (by simp)
    have hρ : (cubeRep (ρU σ H (sl 0)) (ρU σ H (sl 1)) (ρU σ H (sl 2))).comp
        (uConj σ H P hP).toMonoidHom t x = TensorProduct.map
          (Matrix.toLin' ((twistDualHom 2 n (sl 0).1 (sl 0).2 (P * t * P⁻¹) : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K))
          (TensorProduct.map
            (Matrix.toLin' ((twistDualHom 2 n (sl 1).1 (sl 1).2 (P * t * P⁻¹) : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K))
            (Matrix.toLin' ((twistDualHom 2 n (sl 2).1 (sl 2).2 (P * t * P⁻¹) : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K))) x := by
      simp only [MonoidHom.comp_apply, cubeRep, Representation.tprod_apply]
      simp only [MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, uConj_coe, matRep_eq_toLin']
    change ev3 i j k (L _) = ev3 i j k (L x)
    rw [hρ, hL, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      hact₀, hact₁, hact₂, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_mul,
      TensorProduct.map_comp, TensorProduct.map_comp, LinearMap.comp_apply, ev3_diag _ _ _
        hD₀d hD₁d hD₂d, hD₀1 i hti, hD₁1 j htj, hD₂1 k htk, one_mul, one_mul, one_mul]

end Cube

/-! ## The pairing submodule is stable under the normalizer -/

section Stable

variable {U S : Type} [Group U] [Group S] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

theorem invariants_stable {Va Vb : Type} [AddCommGroup Va] [Module K Va] [AddCommGroup Vb]
    [Module K Vb] (ρa : Representation K U Va) (ρb : Representation K U Vb) (ι : S →* U)
    (hι : ∀ (u : U) (g : S), ∃ g' : S, ι g * u = u * ι g') (u : U)
    {η : Va ⊗[K] Vb} (hη : η ∈ (Representation.tprod (ρa.comp ι) (ρb.comp ι)).invariants) :
    (ρa.tprod ρb) u η ∈ (Representation.tprod (ρa.comp ι) (ρb.comp ι)).invariants := by
  intro g
  obtain ⟨g', hg'⟩ := hι u g
  have e : ∀ h : S, (Representation.tprod (ρa.comp ι) (ρb.comp ι)) h = (ρa.tprod ρb) (ι h) := fun h => by
    simp only [Representation.tprod_apply, MonoidHom.comp_apply]
  rw [e, ← mul_apply_eq_comp, ← map_mul, hg', map_mul, mul_apply_eq_comp, ← e, hη g']

/-- **`J(T)` is stable under a group normalizing the image of `ι`**: if `ι(S)` is normalized by
`U`, the pairing submodule of the `S`-modules `ρᵢ ∘ ι` is stable under the cubic action of `U`. -/
theorem pairingSub_stable_of_normal (ρ₁ : Representation K U V₁) (ρ₂ : Representation K U V₂)
    (ρ₃ : Representation K U V₃) (ι : S →* U)
    (hι : ∀ (u : U) (g : S), ∃ g' : S, ι g * u = u * ι g') (u : U) :
    pairingSub (ρ₁.comp ι) (ρ₂.comp ι) (ρ₃.comp ι) ≤
      (pairingSub (ρ₁.comp ι) (ρ₂.comp ι) (ρ₃.comp ι)).comap (cubeRep ρ₁ ρ₂ ρ₃ u) := by
  rintro _ ⟨⟨y₁, y₂, y₃⟩, rfl⟩
  rw [Submodule.mem_comap]
  simp only [pairingMap, LinearMap.coprod_apply, map_add]
  refine add_mem ?_ (add_mem ?_ ?_)
  · induction y₁ using TensorProduct.inductionOn with
    | tmul v η =>
      refine ⟨((ρ₁ u v) ⊗ₜ ⟨_, invariants_stable ρ₂ ρ₃ ι hι u η.2⟩, 0, 0), ?_⟩
      simp [pairingMap, cubeRep, Representation.tprod_apply]
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb
  · induction y₂ using TensorProduct.inductionOn with
    | tmul η v =>
      refine ⟨(0, ⟨_, invariants_stable ρ₁ ρ₃ ι hι u η.2⟩ ⊗ₜ (ρ₂ u v), 0), ?_⟩
      have := kappa₂_equivariant ρ₁ ρ₂ ρ₃ u η v
      simpa [pairingMap] using this
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb
  · induction y₃ using TensorProduct.inductionOn with
    | tmul η v =>
      refine ⟨(0, 0, ⟨_, invariants_stable ρ₁ ρ₂ ι hι u η.2⟩ ⊗ₜ (ρ₃ u v)), ?_⟩
      have := kappa₃_equivariant ρ₁ ρ₂ ρ₃ u η v
      simpa [pairingMap] using this
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb

end Stable

/-! ## Cubic modules with a nontrivial central character -/

section Glue

variable [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem suG_normal (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (u : uG σ H) (g : suG σ H) :
    ∃ g' : suG σ H, (Subgroup.inclusion (inf_le_left : suG σ H ≤ uG σ H)) g * u =
      u * (Subgroup.inclusion (inf_le_left : suG σ H ≤ uG σ H)) g' := by
  refine ⟨⟨(u : GL (Fin n) K)⁻¹ * g * u, (uG σ H).mul_mem ((uG σ H).mul_mem
    ((uG σ H).inv_mem u.2) g.2.1) u.2, MonoidHom.mem_ker.2 ?_⟩, Subtype.ext ?_⟩
  · have := det_conj (u : GL (Fin n) K)⁻¹ (g : GL (Fin n) K)
    rw [inv_inv] at this
    exact this.trans (MonoidHom.mem_ker.1 g.2.2)
  · change (g : GL (Fin n) K) * u = u * ((u : GL (Fin n) K)⁻¹ * g * u)
    group

omit [Fintype K] in
/-- `c · I` acts on `T = T₁ ⊗ T₂ ⊗ T₃` by the product of the scalars on the factors. -/
theorem cube_scalar (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (sl : Fin 3 → ℕ × Bool)
    (s : uG σ H) {c : K} (hc0 : c ≠ 0)
    (hsc : ((s : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c • 1)
    (x : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :
    cubeRep (ρU σ H (sl 0)) (ρU σ H (sl 1)) (ρU σ H (sl 2)) s x =
      (scal (sl 0).1 (sl 0).2 c * scal (sl 1).1 (sl 1).2 c * scal (sl 2).1 (sl 2).2 c) • x := by
  have hρ : ∀ i, ρU σ H (sl i) s = scal (sl i).1 (sl i).2 c • LinearMap.id := fun i =>
    LinearMap.ext fun v => by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, matRep_apply,
        twistDual_scalar (s : GL (Fin n) K) hc0 hsc, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
  simp only [cubeRep, Representation.tprod_apply, hρ, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply,
    smul_smul]
  ring_nf

/-- **`H^1(SU(σ, H), T/J(T)) = 0` when a norm-one scalar acts on `T` by `μ(c) ≠ 1`** (central
scalars and `family:unitary-h1-transfer`, as for the square modules, `family:binary-acyclic`). -/
theorem su_cubic_h1_quot_of_scalar (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hn : 7 ≤ n) (sl : Fin 3 → ℕ × Bool) (c : K)
    (hc : c * σ c = 1)
    (hμ : scal (sl 0).1 (sl 0).2 c * scal (sl 1).1 (sl 1).2 c * scal (sl 2).1 (sl 2).2 c ≠ 1) :
    H1QuotZero (cubeRep ((matRep (twistDualHom 2 n (sl 0).1 (sl 0).2)).comp (suG σ H).subtype)
        ((matRep (twistDualHom 2 n (sl 1).1 (sl 1).2)).comp (suG σ H).subtype)
        ((matRep (twistDualHom 2 n (sl 2).1 (sl 2).2)).comp (suG σ H).subtype)) ⊤
      (pairingSub ((matRep (twistDualHom 2 n (sl 0).1 (sl 0).2)).comp (suG σ H).subtype)
        ((matRep (twistDualHom 2 n (sl 1).1 (sl 1).2)).comp (suG σ H).subtype)
        ((matRep (twistDualHom 2 n (sl 2).1 (sl 2).2)).comp (suG σ H).subtype)).toAddSubgroup := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨s, hsc, hs⟩ := exists_central_scalar σ H c hc0 hc
  let ι : suG σ H →* uG σ H := Subgroup.inclusion inf_le_left
  have hρ : ∀ i, (matRep (twistDualHom 2 n (sl i).1 (sl i).2)).comp (suG σ H).subtype =
      (ρU σ H (sl i)).comp ι := fun i => MonoidHom.ext fun _ => rfl
  rw [hρ 0, hρ 1, hρ 2]
  let ρT := cubeRep (ρU σ H (sl 0)) (ρU σ H (sl 1)) (ρU σ H (sl 2))
  let J := pairingSub ((ρU σ H (sl 0)).comp ι) ((ρU σ H (sl 1)).comp ι) ((ρU σ H (sl 2)).comp ι)
  have hJ : ∀ u, J ≤ J.comap (ρT u) := fun u =>
    pairingSub_stable_of_normal _ _ _ ι (suG_normal σ H) u
  have hUq : H1QuotZero ρT ⊤ J.toAddSubgroup := by
    have key := h1QuotZero_of_central_scalar ρT (N := ⊤) (P := J) s hs _
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hμ)) fun x _ => by
        rw [cube_scalar σ H sl s hc0 hsc, sub_self]; exact J.zero_mem
    rwa [Submodule.top_toAddSubgroup] at key
  have hU : H1Zero (ρT.quotient J hJ) := (h1Zero_quotient_iff ρT J hJ).2 hUq
  obtain ⟨P, hP⟩ := unitary_frame σ H hV
  have hwt : WeightBound σ ((ρT.quotient J hJ).comp (uConj σ H P hP).toMonoidHom) 3 :=
    quot_weights_comp σ ρT (uConj σ H P hP).toMonoidHom 3 J hJ (cube_weights σ H P hP sl)
  have hSU := h1Zero_su_of_u σ hV.1 hV.2.1 H P hP _ 3 hwt (by omega) hU
  have hJ' : ∀ g, J ≤ J.comap (cubeRep ((ρU σ H (sl 0)).comp ι) ((ρU σ H (sl 1)).comp ι)
      ((ρU σ H (sl 2)).comp ι) g) := fun g x hx => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨paramRep _ _ _ g y, LinearMap.congr_fun (pairingMap_equivariant _ _ _ g) y⟩
  refine (h1Zero_quotient_iff _ J hJ').1 ((h1QuotZero_congr _ _ (fun g x => ?_) ⊤ ⊥).1 hSU)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J x
  rfl

end Glue

end GroupIso.W4PrB
