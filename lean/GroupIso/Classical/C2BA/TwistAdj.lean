import GroupIso.Classical.C2BA.Twist

/-!
# Unitary tensor products with relative twist `f`

Helpers for `GroupIso.Classical.su_twist_adjoint_h1` (`family:binary-acyclic` with `family:su-square`, `family:binary-acyclic`), namespace `GroupIso.Classical.P6bC2BA`:

* `h1Zero_of_addEquiv`: `H^1 = 0` transfers along an equivariant additive bijection (the
  Frobenius-semilinear bijections below are not `K`-linear);
* `uG_inv_mul_inv`: for `g ∈ U(σ, H)`, `g⁻¹ H⁻¹ = H⁻¹ (g^σ)ᵀ`, i.e. `V^σ ≅ V^*` through the
  Hermitian form;
* `h1Zero_twist_of_adjoint`: if `Frob^b = Frob^a ∘ σ` on `K`, the bijection `Z ↦ (Z H⁻¹)^{[a]}`
  identifies `End_K(V)^{[a]}` (`g · Z = g Z g⁻¹`, twisted by `a`) with `V^{[a]} ⊗ V^{[b]}`
  (`g · Y = g^{[a]} Y (g^{[b]})ᵀ`) for every subgroup of `U(σ, H)`.
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical Matrix

/-- Transport of `H^1 = 0` along an additive bijection `Φ : W' ≃+ W` with `Φ(g y) = g Φ(y)`. -/
theorem h1Zero_of_addEquiv {k k' G W W' : Type*} [CommRing k] [CommRing k'] [Group G]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k' W']
    (ρ : Representation k G W) (ρ' : Representation k' G W') (Φ : W' ≃+ W)
    (hΦ : ∀ g y, Φ (ρ' g y) = ρ g (Φ y)) (h : H1Zero ρ') : H1Zero ρ :=
  P6Sym.h1Zero_of_equiv ρ ρ' (MulEquiv.refl G) Φ.symm (fun g x => Φ.injective (by
    rw [hΦ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; rfl)) h

variable {K : Type} [Field K]

/-- For `g ∈ U(σ, H)` with `H` invertible: `g⁻¹ H⁻¹ = H⁻¹ (g^σ)ᵀ`. -/
theorem uG_inv_mul_inv {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hHu : IsUnit H.det)
    {g : GL (Fin n) K} (hg : g ∈ uG σ H) :
    ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * H⁻¹ =
      H⁻¹ * ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ := by
  have hg' : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H := hg
  set G := (g : Matrix (Fin n) (Fin n) K)
  set Gi := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGGi : G * Gi = 1 := by
    simp only [G, Gi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e1 : (G.map σ)ᵀ * H = H * Gi := by
    calc (G.map σ)ᵀ * H = (G.map σ)ᵀ * H * G * Gi := by
          rw [Matrix.mul_assoc _ G, hGGi, Matrix.mul_one]
      _ = H * Gi := by rw [hg']
  calc Gi * H⁻¹ = H⁻¹ * (H * Gi) * H⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu, Matrix.one_mul]
    _ = H⁻¹ * ((G.map σ)ᵀ * H) * H⁻¹ := by rw [e1]
    _ = H⁻¹ * (G.map σ)ᵀ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHu, Matrix.mul_one]

variable [Fintype K] [CharP K 2]

/-- **`V^{[a]} ⊗ V^{[b]} ≅ End_K(V)^{[a]}` when `V^{[b]} ≅ (V^*)^{[a]}`** (`family:binary-acyclic`): if `Frob^b = Frob^a ∘ σ` on `K` and `G ≤ U(σ, H)`, then `H^1(G, End_K(V)) = 0` gives
`H^1(G, V^{[a]} ⊗ V^{[b]}) = 0`. The additive bijection `Z ↦ (Z H⁻¹)^{[a]}` carries
`g Z g⁻¹` to `g^{[a]} (Z H⁻¹)^{[a]} (g^{[b]})ᵀ`, by `uG_inv_mul_inv`. -/
theorem h1Zero_twist_of_adjoint {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hHu : IsUnit H.det) (G : Subgroup (GL (Fin n) K)) (hG : G ≤ uG σ H) (a b : ℕ)
    (hb : ∀ x : K, iterateFrobenius K 2 b x = iterateFrobenius K 2 a (σ x))
    (h : H1Zero (Cited.matPairRep ((twistDualHom 2 n 0 false).comp G.subtype)
      ((twistDualHom 2 n 0 true).comp G.subtype))) :
    H1Zero (Cited.matPairRep ((twistHom 2 n a).comp G.subtype) ((twistHom 2 n b).comp G.subtype)) := by
  set φ : K →+* K := iterateFrobenius K 2 a
  let Φ₀ : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun Z => (Z * H⁻¹).map φ
      map_zero' := by simp
      map_add' := fun Z W => by rw [Matrix.add_mul, Matrix.map_add _ (map_add φ)] }
  have hinj : Function.Injective Φ₀ := by
    intro Z W hZW
    have h1 : Z * H⁻¹ = W * H⁻¹ := by
      ext i j
      exact φ.injective (congrFun (congrFun hZW i) j)
    calc Z = Z * H⁻¹ * H := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu, Matrix.mul_one]
      _ = W := by rw [h1, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu, Matrix.mul_one]
  have : Finite (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Finite (Fin n → Fin n → K))
  let Φ : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
    AddEquiv.ofBijective Φ₀ (Finite.injective_iff_bijective.1 hinj)
  refine h1Zero_of_addEquiv _ _ Φ (fun g Z => ?_) h
  have hmem : (g : GL (Fin n) K) ∈ uG σ H := hG g.2
  have hmapmul : ∀ X Y : Matrix (Fin n) (Fin n) K, (X * Y).map φ = X.map φ * Y.map φ :=
    fun X Y => Matrix.map_mul
  have hgb : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K 2 b) =
      (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ).map φ := by
    ext i j
    exact hb _
  show ((((twistDualHom 2 n 0 false (g : GL (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      Z * (((twistDualHom 2 n 0 true (g : GL (Fin n) K)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *
        H⁻¹).map φ =
    ((twistHom 2 n a (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (Z * H⁻¹).map φ *
      ((twistHom 2 n b (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
  have htw0 : twistHom (K := K) 2 n 0 (g : GL (Fin n) K) = g := twistDualHom_zero_false 2 _
  have h0 : ((twistDualHom 2 n 0 false (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (g : GL (Fin n) K) := by
    show ((twistHom 2 n 0 (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = _
    rw [htw0]
  have h1 : ((twistDualHom 2 n 0 true (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K)ᵀ = (((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    show ((((twistHom 2 n 0 (g : GL (Fin n) K))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ)ᵀ = _
    rw [Matrix.transpose_transpose, htw0]
  have ha : ((twistHom 2 n a (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map φ := rfl
  have hb' : ((twistHom 2 n b (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K 2 b) := rfl
  rw [h0, h1, ha, hb', hgb, Matrix.mul_assoc, uG_inv_mul_inv σ H hHu hmem, hmapmul, hmapmul,
    hmapmul, hmapmul]
  simp only [Matrix.mul_assoc, Matrix.transpose_map]
