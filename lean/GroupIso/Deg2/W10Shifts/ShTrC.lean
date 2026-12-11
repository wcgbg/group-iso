import GroupIso.Deg2.W10Shifts.ShTrB

/-!
# The scalar-shift tuples in characteristic two: the size of a candidate span

For `W10Shifts.combineL2_tracked` (`family:projected-equation-construction`, with the count of `family:scalar-shifts`):

* `card_le_of_comm`: an injective family of `F_p`-matrices commuting with `D` on `V_i` has at most
  `|K_i| ≤ p^{d_i}` members (through the classical witness they are scalars of `K_i`,
  `comm_scalar`);
* `conj_sq`: the realized equation `ρ₁(g) X ρ₂(g)ᵀ = Y + Z` with an invertible fixed `C` becomes the
  matrix equation `ρ₁(g) (X C⁻¹) = ((Y + Z) C⁻¹) ρ₁(g)` modulo the shift `Z C⁻¹` (square summands,
  padded by `idR`).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl GroupIso.W9Forms Deg2.Alg2.FpA

noncomputable section

/-- **An injective family of matrices commuting with `D` on `V_i` has at most `p^{d_i}`
members.** -/
theorem card_le_of_comm {R : ReprRedInst} [Fact R.p.Prime] {Fs : Fin R.t → ClFactor R.p}
    {Φ : ClProd Fs →* R.grp} (hW : R.ClassicalWitness Fs Φ) {i : ℕ} (hi : i < R.t) {ι : Type*}
    [Fintype ι] (F : ι → Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
    (hF : Function.Injective F)
    (hc : ∀ k (g : R.grp), ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
        *
      F k = F k * ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))) :
    Fintype.card ι ≤ R.p ^ R.d i := by
  obtain ⟨hstab, -, -, ψ, hψ⟩ := hW
  set i₀ : Fin R.t := ⟨i, hi⟩
  let ψ' : (Fin (Fs i₀).n → (Fs i₀).K) ≃+ (Fin (R.d i) → ZMod R.p) := ψ i₀
  have hψ' : ∀ (g : ClProd Fs) v, ((R.natGL i (Φ g) : GL _ _) : Matrix _ _ (ZMod R.p)) *ᵥ ψ' v =
      ψ' (((ClProd.nat Fs i₀ g : GL _ _) : Matrix _ _ (Fs i₀).K) *ᵥ v) :=
    fun g v => natGL_psi ψ hψ i₀ g v
  let tr : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p) →
      ((Fin (Fs i₀).n → (Fs i₀).K) →+ (Fin (Fs i₀).n → (Fs i₀).K)) := fun N =>
    { toFun := fun v => ψ'.symm (N *ᵥ ψ' v)
      map_zero' := by simp
      map_add' := fun v w => by simp [mulVec_add] }
  have e3 : ∀ N u, ψ' (tr N u) = N *ᵥ ψ' u := fun N u => AddEquiv.apply_symm_apply _ _
  have hsc : ∀ k, ∃ κ : (Fs i₀).K, ∀ v, tr (F k) v = κ • v := by
    intro k
    exact comm_scalar (Fs i₀).form (hstab i₀).1 (hstab i₀).2 (tr (F k)) fun xg v => by
      have e1 := hψ' (Pi.mulSingle i₀ xg) v
      rw [nat_mulSingle] at e1
      have e2 := hψ' (Pi.mulSingle i₀ xg) (tr (F k) v)
      rw [nat_mulSingle] at e2
      have h := hc k (Φ (Pi.mulSingle i₀ xg))
      apply ψ'.injective
      rw [e3, ← e1, ← e2, e3, mulVec_mulVec, mulVec_mulVec, h]
  choose κ hκ using hsc
  have hinj : Function.Injective κ := by
    intro k k' h
    refine hF (Matrix.toLin'.injective (LinearMap.ext fun w => ?_))
    obtain ⟨v, rfl⟩ := ψ'.surjective w
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← e3, ← e3, hκ k v, hκ k' v, h]
  have h1 := Fintype.card_le_of_injective κ hinj
  have hn : 1 ≤ (Fs i₀).n := by have := two_le_n hstab i₀; omega
  have h2 : Fintype.card (Fs i₀).K ≤ Fintype.card (Fin (Fs i₀).n → (Fs i₀).K) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc Fintype.card (Fs i₀).K = Fintype.card (Fs i₀).K ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos hn
  have h3 : Fintype.card (Fin (Fs i₀).n → (Fs i₀).K) = R.p ^ R.d i := by
    rw [Fintype.card_congr ψ'.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  omega

/-- The rectangular identity of a square shape is the identity. -/
theorem idR_self {L : Type*} [Field L] (a : ℕ) : idR (L := L) a a = 1 := by
  ext r c
  simp only [idR, scalarRect, Matrix.one_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

/-- **The realized equation as a matrix equation modulo a shift**: for square shapes, with an
invertible fixed `C`. -/
theorem conj_sq {L : Type*} [Field L] {a b : ℕ} (h : a = b) (R1 : GL (Fin a) L)
    (R2 : Matrix (Fin b) (Fin b) L) {X Y Z C : Matrix (Fin a) (Fin b) L}
    (hC : IsUnit (C * (idR a b)ᵀ)) (hfix : (R1 : Matrix (Fin a) (Fin a) L) * C * R2ᵀ = C)
    (heq : (R1 : Matrix (Fin a) (Fin a) L) * X * R2ᵀ = Y + Z) :
    (R1 : Matrix (Fin a) (Fin a) L) * (X * (idR a b)ᵀ * (C * (idR a b)ᵀ)⁻¹) =
      ((Y * (idR a b)ᵀ + Z * (idR a b)ᵀ) * (C * (idR a b)ᵀ)⁻¹) * (R1 : Matrix (Fin a) (Fin a) L) :=
          by
  subst h
  simp only [idR_self, transpose_one, Matrix.mul_one] at hC ⊢
  have hCu := (isUnit_iff_isUnit_det _).1 hC
  set G := ((R1⁻¹ : GL (Fin a) L) : Matrix (Fin a) (Fin a) L)
  have hGR : G * (R1 : Matrix (Fin a) (Fin a) L) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  -- `R2ᵀ C⁻¹ R1 = C⁻¹`
  have hR2 : R2ᵀ * C⁻¹ * (R1 : Matrix (Fin a) (Fin a) L) = C⁻¹ := by
    have h1 : C * R2ᵀ = G * C := by
      calc C * R2ᵀ = G * ((R1 : Matrix (Fin a) (Fin a) L) * C * R2ᵀ) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGR, Matrix.one_mul]
        _ = G * C := by rw [hfix]
    calc R2ᵀ * C⁻¹ * (R1 : Matrix (Fin a) (Fin a) L)
        = C⁻¹ * (C * R2ᵀ) * C⁻¹ * (R1 : Matrix (Fin a) (Fin a) L) := by
          rw [← Matrix.mul_assoc C⁻¹, nonsing_inv_mul _ hCu, Matrix.one_mul]
      _ = C⁻¹ * G * (C * C⁻¹) * (R1 : Matrix (Fin a) (Fin a) L) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = C⁻¹ * (G * (R1 : Matrix (Fin a) (Fin a) L)) := by
          rw [mul_nonsing_inv _ hCu, Matrix.mul_one, Matrix.mul_assoc]
      _ = C⁻¹ := by rw [hGR, Matrix.mul_one]
  rw [← heq]
  calc (R1 : Matrix (Fin a) (Fin a) L) * (X * C⁻¹)
      = (R1 : Matrix (Fin a) (Fin a) L) * X * (R2ᵀ * C⁻¹ * (R1 : Matrix (Fin a) (Fin a) L)) := by
        rw [hR2, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end

end GroupIso.W10Shifts
