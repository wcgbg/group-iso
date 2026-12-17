import GroupIso.Deg2.W10Shifts.ShBasic
import GroupIso.Deg2.W10Shifts.USpecB
import GroupIso.Deg2.W7ClTwo.QInv

/-!
# Fixed tensors of a square summand lie in `A`

For the square models `T/A` and `I_0` of `family:binary-target-models`, the
class of a `D`-fixed tensor `X ∈ T = V ⊗ V` modulo `A = im(1 + τ)` vanishes: in characteristic `2`
every fixed tensor is symmetric (the fixed tensors form a line over the field, by Schur's lemma,
and `Xᵀ = λ X` forces `λ² = 1`), and its diagonal is the square of a fixed vector (the quadratic
form `v ↦ vᵀ X v` is invariant), hence zero. So the correlated relations `C` contribute no scalar
shift on these coordinates (`family:projected-equation-construction`).

* `fix_alt`: the abstract statement, for an irreducible module without fixed vectors whose
  commutant is the field;
* `basic_cent`: the commutant of a natural-type basic module of full dimension `a = n_i` is the
  field `L` (here `e : L → K_i` is bijective).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical

noncomputable section

/-- The commutant is the field. -/
def CentL {G : Type*} [Group G] {L : Type*} [Field L] {a : ℕ} (ρ : G →* GL (Fin a) L) : Prop :=
  ∀ C : Matrix (Fin a) (Fin a) L,
    (∀ g, (ρ g : Matrix (Fin a) (Fin a) L) * C = C * (ρ g : Matrix (Fin a) (Fin a) L)) →
      ∃ μ : L, C = μ • 1

section Abstract

variable {G : Type*} [Group G] {L : Type*} [Field L] [Fintype L] [CharP L 2] {a : ℕ}

omit [Fintype L] in
/-- The quadratic form of a symmetric matrix is additive in characteristic `2`. -/
theorem qf_add_of_symm {X : Matrix (Fin a) (Fin a) L} (hX : Xᵀ = X) (u w : Fin a → L) :
    W7ClTwo.qf X (u + w) = W7ClTwo.qf X u + W7ClTwo.qf X w := by
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have hc : u ⬝ᵥ X *ᵥ w = w ⬝ᵥ X *ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX, dotProduct_comm]
  simp only [W7ClTwo.qf, mulVec_add, dotProduct_add, add_dotProduct]
  rw [hc]
  linear_combination (w ⬝ᵥ X *ᵥ u) * h2

omit [Fintype L] [CharP L 2] in
theorem qf_smul (X : Matrix (Fin a) (Fin a) L) (c : L) (v : Fin a → L) :
    W7ClTwo.qf X (c • v) = c ^ 2 * W7ClTwo.qf X v := by
  simp only [W7ClTwo.qf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **Fixed tensors are alternating** (characteristic `2`). -/
theorem fix_alt (ρ : G →* GL (Fin a) L) (hI : IrrL ρ) (hN : NoFix ρ) (hC : CentL ρ)
    (X : Matrix (Fin a) (Fin a) L)
    (hX : ∀ g, (ρ g : Matrix (Fin a) (Fin a) L) * X * (ρ g : Matrix (Fin a) (Fin a) L)ᵀ = X) :
    X ∈ altSub (K := L) (n := a) := by
  by_cases hX0 : X = 0
  · rw [hX0]; exact Submodule.zero_mem _
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  obtain ⟨hh, hU⟩ := fixed_isUnit ρ ρ hI hI hX hX0
  have hU' : IsUnit X := by
    have e : X.submatrix id (Fin.cast hh) = X := by ext; simp
    rwa [e] at hU
  have hdet := (isUnit_iff_isUnit_det X).1 hU'
  have hXi : X * X⁻¹ = 1 := mul_nonsing_inv X hdet
  have hiX : X⁻¹ * X = 1 := nonsing_inv_mul X hdet
  -- `Xᵀ X⁻¹` commutes with `ρ`
  have hT := fixed_transpose ρ ρ hX
  have hcomm : ∀ g, (ρ g : Matrix (Fin a) (Fin a) L) * (Xᵀ * X⁻¹) =
      (Xᵀ * X⁻¹) * (ρ g : Matrix (Fin a) (Fin a) L) := by
    intro g
    have e1 := fixed_intertwine ρ ρ hX g
    have e2 := fixed_intertwine ρ ρ hT g
    have e3 : (ρ g⁻¹ : Matrix (Fin a) (Fin a) L)ᵀ * X⁻¹ = X⁻¹ * (ρ g : Matrix (Fin a) (Fin a) L) := by
      calc (ρ g⁻¹ : Matrix (Fin a) (Fin a) L)ᵀ * X⁻¹
          = X⁻¹ * (X * (ρ g⁻¹ : Matrix (Fin a) (Fin a) L)ᵀ) * X⁻¹ := by
            rw [← Matrix.mul_assoc, hiX, Matrix.one_mul]
        _ = X⁻¹ * (ρ g : Matrix (Fin a) (Fin a) L) * X * X⁻¹ := by
            rw [← e1]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_assoc _ X, hXi, Matrix.mul_one]
    calc (ρ g : Matrix (Fin a) (Fin a) L) * (Xᵀ * X⁻¹)
        = Xᵀ * ((ρ g⁻¹ : Matrix (Fin a) (Fin a) L)ᵀ * X⁻¹) := by
          rw [← Matrix.mul_assoc, e2, Matrix.mul_assoc]
      _ = _ := by rw [e3, Matrix.mul_assoc]
  obtain ⟨μ, hμ⟩ := hC _ hcomm
  have hXT : Xᵀ = μ • X := by
    calc Xᵀ = Xᵀ * X⁻¹ * X := by rw [Matrix.mul_assoc, hiX, Matrix.mul_one]
      _ = μ • X := by rw [hμ, Matrix.smul_mul, Matrix.one_mul]
  have hμ1 : μ = 1 := by
    have h3 : X = (μ * μ) • X := by
      calc X = Xᵀᵀ := (transpose_transpose X).symm
        _ = (μ * μ) • X := by rw [hXT, transpose_smul, hXT, smul_smul]
    have h4 : (μ * μ - 1) • X = 0 := by rw [sub_smul, ← h3, one_smul, sub_self]
    have h5 : μ * μ - 1 = 0 := by
      by_contra h
      exact hX0 ((smul_eq_zero.1 h4).resolve_left h)
    have h6 : (μ - 1) * (μ - 1) = 0 := by linear_combination h5 + (1 - μ) * h2
    have := mul_self_eq_zero.1 h6
    exact sub_eq_zero.1 this
  rw [hμ1, one_smul] at hXT
  -- the diagonal is the square of a fixed vector
  have hsq : ∀ c : L, ∃ s : L, s ^ 2 = c := fun c => by
    obtain ⟨s, hs⟩ := Finite.surjective_of_injective (frobenius_inj L 2) c
    exact ⟨s, by rw [← frobenius_def]; exact hs⟩
  choose sq hsqd using hsq
  set s : Fin a → L := fun i => sq (X i i) with hs
  have hadd1 : ∀ u w : Fin a → L, (s ⬝ᵥ (u + w)) ^ 2 = (s ⬝ᵥ u) ^ 2 + (s ⬝ᵥ w) ^ 2 := by
    intro u w
    rw [dotProduct_add]
    linear_combination (s ⬝ᵥ u) * (s ⬝ᵥ w) * h2
  have hsum : ∀ (t : Finset (Fin a)) (v : Fin a → L),
      W7ClTwo.qf X (∑ k ∈ t, Pi.single k (v k)) = (s ⬝ᵥ ∑ k ∈ t, Pi.single k (v k)) ^ 2 := by
    intro t v
    induction t using Finset.induction_on with
    | empty => simp [W7ClTwo.qf]
    | insert k t hk ih =>
      rw [Finset.sum_insert hk, qf_add_of_symm hXT, hadd1, ih]
      congr 1
      have e : (Pi.single k (v k) : Fin a → L) = v k • (Pi.single k 1 : Fin a → L) := by
        ext j; by_cases h : j = k <;> simp [h]
      rw [e, qf_smul, dotProduct_smul, smul_eq_mul]
      simp only [W7ClTwo.qf, mulVec_single, dotProduct_single, mul_one, mul_pow]
      rw [show s k ^ 2 = X k k from hsqd (X k k)]
      simp [MulOpposite.op_one, Matrix.col_apply]
  have hqf : ∀ v, W7ClTwo.qf X v = (s ⬝ᵥ v) ^ 2 := by
    intro v
    have := hsum Finset.univ v
    rwa [Finset.univ_sum_single v] at this
  have hfix : ∀ g, (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ s = s := by
    intro g
    have hv : ∀ v, ((ρ g : Matrix (Fin a) (Fin a) L) *ᵥ s) ⬝ᵥ v = s ⬝ᵥ v := by
      intro v
      have e1 := W7ClTwo.qf_mul_transpose (ρ g : Matrix (Fin a) (Fin a) L) X v
      rw [hX g, hqf, hqf] at e1
      have e2 : s ⬝ᵥ ((ρ g : Matrix (Fin a) (Fin a) L)ᵀ *ᵥ v) = s ⬝ᵥ v :=
        (frobenius_inj L 2) (by rw [frobenius_def, frobenius_def]; exact e1.symm)
      rw [← e2, dotProduct_mulVec, vecMul_transpose]
    funext k
    have := hv (Pi.single k 1)
    simpa [dotProduct_single] using this
  have hs0 := hN s hfix
  have hdiag : ∀ i, X i i = 0 := fun i => by
    rw [← hsqd (X i i)]
    have : s i = 0 := by rw [hs0]; rfl
    rw [show sq (X i i) = s i from rfl, this]; ring
  refine (alt_iff X).1 fun x y => ?_
  split_ifs with hxy
  · exact hdiag x
  · have : X y x = X x y := by rw [← transpose_apply X x y, hXT]
    rw [this]
    linear_combination X x y * h2

end Abstract

/-! ### The commutant of a basic module of full dimension -/

section Cent

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p} (hstab : ClProd.Stable Fs)
  {L : Type} [Field L] [Fintype L] {a : ℕ}
include hstab

/-- **The commutant of a natural-type basic module of full dimension is the field `L`.** -/
theorem basic_cent (ρ : ClProd Fs →* GL (Fin a) L) (i : Fin t) (e : L →+* (Fs i).K) (r : ℕ)
    (dual : Bool)
    (hb : letI : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
      ∃ b : Module.Basis (Fin a) L (Fin (Fs i).n → (Fs i).K), ∀ (g : ClProd Fs) (c : Fin a → L),
        ∑ k, ((ρ g : Matrix (Fin a) (Fin a) L).mulVec c) k • b k =
          ((twistDualHom p (Fs i).n r dual (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
            Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K).mulVec (∑ k, c k • b k))
    (ha : a = (Fs i).n) : CentL ρ := by
  let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hb
  set β : (Fin a → L) → (Fin (Fs i).n → (Fs i).K) := fun c => ∑ k, c k • b k with hβ
  have hβe : ∀ c, β c = b.equivFun.symm c := fun c => by
    rw [Module.Basis.equivFun_symm_apply]
  have hβs : ∀ c, b.equivFun (β c) = c := fun c => by rw [hβe, LinearEquiv.apply_symm_apply]
  have hsβ : ∀ w, β (b.equivFun w) = w := fun w => by rw [hβe, LinearEquiv.symm_apply_apply]
  have hβsmul : ∀ (μ : L) c, β (μ • c) = e μ • β c := fun μ c => by
    rw [hβe, hβe, map_smul]; rfl
  intro C hC
  -- the transported map commutes with the group
  let f : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K) :=
    { toFun := fun w => β (C *ᵥ b.equivFun w)
      map_zero' := by simp [hβ]
      map_add' := fun w w' => by
        simp only [map_add, mulVec_add, hβ, Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  have hf : ∀ M ∈ Set.range fun g : (Fs i).form.derived =>
      ((twistDualHom p (Fs i).n r dual (g : GL (Fin (Fs i).n) (Fs i).K) : GL _ _) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K), ∀ w, f (M *ᵥ w) = M *ᵥ f w := by
    rintro _ ⟨x, rfl⟩ w
    have hρ : ∀ c, β ((ρ (Pi.mulSingle i x) : Matrix (Fin a) (Fin a) L) *ᵥ c) =
        ((twistDualHom p (Fs i).n r dual (x : GL (Fin (Fs i).n) (Fs i).K) : GL _ _) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ β c := fun c => by
      have := hb (Pi.mulSingle i x) c
      rw [nat_mulSingle] at this
      exact this
    show β (C *ᵥ b.equivFun _) = _ *ᵥ β (C *ᵥ b.equivFun w)
    obtain ⟨c, rfl⟩ : ∃ c, β c = w := ⟨b.equivFun w, hsβ w⟩
    rw [← hρ, hβs, hβs, mulVec_mulVec, ← hC, ← mulVec_mulVec, hρ]
  have hlin := scalSpan_comm (scalSpan_twistDual (p := p) (Fs i).form (hstab i).1 (hstab i).2 r dual)
    f hf
  obtain ⟨-, hCF⟩ := W4OddR.clForm_twistDual_irr_cent (p := p) (Fs i).form (hstab i).1
    (two_le_n hstab i) (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hstab i).2.2 r dual
  obtain ⟨κ, hκ⟩ := hCF (W6Cl.addMatK f) fun x => GroupIso.W5Cl.matrix_eq_of_mulVec fun w => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, W6Cl.addMatK_mulVec hlin, W6Cl.addMatK_mulVec hlin]
    exact (hf _ ⟨x, rfl⟩ w).symm
  have hfκ : ∀ w, f w = κ • w := fun w => by
    rw [← W6Cl.addMatK_mulVec hlin w, hκ, smul_mulVec, one_mulVec]
  -- `e` is surjective (`a = n`)
  have hcard : Fintype.card L = Fintype.card (Fs i).K := by
    have h1 := Fintype.card_congr b.equivFun.toEquiv
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← ha] at h1
    have hn : a ≠ 0 := by have := two_le_n hstab i; omega
    exact (Nat.pow_left_injective hn h1).symm
  have hesurj : Function.Surjective e := by
    have := (Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, hcard⟩
    exact this.2
  obtain ⟨μ, hμ⟩ := hesurj κ
  refine ⟨μ, GroupIso.W5Cl.matrix_eq_of_mulVec fun c => ?_⟩
  rw [smul_mulVec, one_mulVec]
  have h1 := hfκ (β c)
  change β (C *ᵥ b.equivFun (β c)) = κ • β c at h1
  rw [hβs, ← hμ, ← hβsmul] at h1
  have := congrArg b.equivFun h1
  rwa [hβs, hβs] at this

end Cent

end

end GroupIso.W10Shifts
