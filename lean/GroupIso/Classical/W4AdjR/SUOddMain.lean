import GroupIso.Classical.W4AdjR.SUOddRad

/-!
# The adjoint module of the odd-dimensional special unitary group in characteristic two

The proof of `GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd` (`family:binary-acyclic`), namespace `GroupIso.W4AdjR`:

* `suO_adj_h1`: `H^1(SU(σ, hypO), End_K(V)) = 0` given `hGL`: normalize a cocycle on the Levi
  (`levi_suO`), kill the center value (`center_suO`), then the non-central radical values
  (`noncentral_suO`); the cocycle is then a coboundary on `parO0 = levO(detK0) · u(X, Z)`
  (`parO0_decomp`), a subgroup of odd index (`parO0_index_isUnit`), and restriction to it is
  injective in characteristic `2` (`P6Sym.affCoboundary_of_restrict`; `family:binary-acyclic`,
  "Again odd-index restriction proves `H^1(D, End_K(V)) = 0`");
* `su_adjoint_h1_odd'`: the same for every nondegenerate Hermitian form of odd dimension, in a
  basis `Q = P · diag(N₀, 1)` with `P` orthonormal (`unitary_frame`) and
  `N₀ = [[1, θ], [1, σ(θ)]]`, `θ + σ(θ) = 1`, so that `Qᴴ H Q = hypO`.

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6Sym GroupIso.Classical.P6bC2BA
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_neg cT_smul cT_cT cT_one cT_zero suI
  mem_suI detK0 conjGL conjGL_val conjEquiv suI_eq_suG)

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

/-- **`H^1(SU(σ, hypO), End_K(V)) = 0`** in characteristic `2` given `hGL` (`family:binary-acyclic`). -/
theorem suO_adj_h1 [Fintype K] {σ : K ≃+* K} (hσ1 : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype)) :
    H1Zero (adS (suO m σ)) := by
  obtain ⟨f, -, -, -, hσf⟩ := unitary_frob σ hσ1 hσσ
  have hf : ∀ x, σ x = iterateFrobenius K 2 f x := fun x => by rw [hσf, iterateFrobenius_def]
  rw [h1Zero_iff]
  intro c hc
  have hcb : ∀ g h, c (g * h) = c g + adS (suO m σ) g (c h) := hc
  -- the Levi
  obtain ⟨β, hβ⟩ := levi_suO hσσ hf hm hGL (fun A => c (levO hσσ A)) fun A B => by
    rw [map_mul]
    exact hcb _ _
  set c' : suO m σ → Matrix (Io m) (Io m) K := fun g => c g - (adS (suO m σ) g β - β)
    with hc'def
  have hc' : ∀ g h, c' (g * h) = c' g + adS (suO m σ) g (c' h) := by
    intro g h
    simp only [hc'def, hcb, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc'lev : ∀ A, c' (levO hσσ A) = 0 := fun A => by
    simp only [hc'def]
    rw [show c (levO hσσ A) = _ from hβ A]
    simp
  -- the center
  have hlc : ∀ (A : detK0 m σ) (Z : hermS m σ), levO hσσ A * cO σ (Multiplicative.ofAdd Z) =
      cO σ (Multiplicative.ofAdd
        (hermConj hσσ ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) Z)) * levO hσσ A := by
    intro A Z
    simp only [levO, cO, MonoidHom.comp_apply, ← map_mul, levU_mul_uU]
  obtain ⟨β₁, hβ₁lev, hβ₁⟩ := center_suO hσσ hσ1 hf (by omega)
    (fun Z => c' (cO σ (Multiplicative.ofAdd Z)))
    (fun Z W => by simp only [ofAdd_add, map_mul, hc'])
    (fun A Z => by
      have h := congrArg c' (hlc A Z)
      rw [hc', hc', hc'lev, map_zero, add_zero, zero_add] at h
      exact h.symm)
  set c'' : suO m σ → Matrix (Io m) (Io m) K := fun g => c' g - (adS (suO m σ) g β₁ - β₁)
    with hc''def
  have hc'' : ∀ g h, c'' (g * h) = c'' g + adS (suO m σ) g (c'' h) := by
    intro g h
    simp only [hc''def, hc', map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc''lev : ∀ A, c'' (levO hσσ A) = 0 := fun A => by
    simp only [hc''def, hc'lev, hβ₁lev, sub_self]
  have hc''cen : ∀ Z, c'' (cO σ (Multiplicative.ofAdd Z)) = 0 := fun Z => by
    simp only [hc''def]
    rw [show c' (cO σ (Multiplicative.ofAdd Z)) = _ from hβ₁ Z, sub_self]
  -- the non-central radical
  obtain ⟨β₂, hβ₂lev, hβ₂⟩ := noncentral_suO hσσ hσ1 hf (by omega) c'' hc'' hc''lev hc''cen
  have hP : ∀ x ∈ parO0 m σ, c'' x = adS (suO m σ) x β₂ - β₂ := by
    intro x hx
    obtain ⟨A, X, Z, h, rfl⟩ := parO0_decomp hσσ hx
    rw [hc'', hc''lev, zero_add, hβ₂, map_sub, map_mul, mul_apply_eq_comp, hβ₂lev]
  obtain ⟨b', hb'⟩ := affCoboundary_of_restrict (adS (suO m σ)) (parO0 m σ)
    (parO0_index_isUnit hσσ) (show AffCocycle (adS (suO m σ)) c'' from hc'') β₂ hP
  refine ⟨b' + β₁ + β, fun g => ?_⟩
  have h := hb' g
  simp only [hc''def, hc'def] at h
  rw [map_add, map_add]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h
  rw [h]
  abel

/-- **`H^1(SU_n(K/K₀), End_K(V)) = 0`** in characteristic `2` for every nondegenerate Hermitian
form `H` of odd dimension `n = 2m + 1`, `m ≥ 8`, given `hGL` (`family:binary-acyclic`). An
orthonormal basis `P` (`unitary_frame`) and `diag(N₀, 1)` with `N₀ = [[1, θ], [1, σ(θ)]]`
(`θ + σ(θ) = 1`, `N₀ᴴ N₀ = [[0, 1], [1, 0]]` in characteristic `2`) give `Q` with
`Qᴴ H Q = hypO`; conjugation by `Q` carries `SU(σ, H)` and its adjoint module to `suO` and `adS`,
where `suO_adj_h1` applies. -/
theorem su_adjoint_h1_odd' [Fintype K] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hmn : m + m + 1 = n) (hm : 8 ≤ m)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 →
        H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype)) :
    H1Zero (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 true) := by
  obtain ⟨P, hP⟩ := unitary_frame σ H hV
  obtain ⟨hσ1, hσσ, -, -⟩ := hV
  obtain ⟨θ, hθ⟩ := exists_add_inv_eq_one₂ σ hσ1 hσσ
  have hθ' : σ θ + θ = 1 := by rw [add_comm, hθ]
  let τ : Io m ≃ Fin n :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
      (finCongr hmn)
  let N₀ : Matrix (Ix m) (Ix m) K := fromBlocks ((1 : K) • 1) (θ • 1) ((1 : K) • 1) (σ θ • 1)
  let N₁ : Matrix (Ix m) (Ix m) K := fromBlocks (σ θ • 1) (θ • 1) ((1 : K) • 1) ((1 : K) • 1)
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hs : ∀ a b : K, (a • (1 : Matrix (Fin m) (Fin m) K)) * (b • 1) = (a * b) • 1 := by
    intro a b
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have ha : ∀ a b : K, (a • (1 : Matrix (Fin m) (Fin m) K)) + b • 1 = (a + b) • 1 :=
    fun a b => (add_smul a b 1).symm
  have hone : fromBlocks ((1 : K) • (1 : Matrix (Fin m) (Fin m) K)) ((0 : K) • 1) ((0 : K) • 1)
      ((1 : K) • 1) = (1 : Matrix (Ix m) (Ix m) K) := by
    simp only [one_smul, zero_smul]
    exact fromBlocks_one
  have hN01 : N₀ * N₁ = 1 := by
    simp only [N₀, N₁, fromBlocks_multiply, hs, ha]
    rw [← hone]
    congr 2 <;> [linear_combination hθ'; linear_combination θ * h2;
      linear_combination σ θ * h2; linear_combination hθ]
  have hN10 : N₁ * N₀ = 1 := by
    simp only [N₀, N₁, fromBlocks_multiply, hs, ha]
    rw [← hone]
    congr 2 <;> [linear_combination hθ'; linear_combination θ * σ θ * h2;
      linear_combination h2; linear_combination hθ]
  have hNH : cT σ N₀ * N₀ = hypH m := by
    simp only [N₀, cT_fromBlocks, cT_smul_one, map_one, hσσ, fromBlocks_multiply, hs, ha]
    have h0 : fromBlocks ((0 : K) • (1 : Matrix (Fin m) (Fin m) K)) ((1 : K) • 1) ((1 : K) • 1)
        ((0 : K) • 1) = hypH (K := K) m := by
      simp only [one_smul, zero_smul]
      rfl
    rw [← h0]
    congr 2 <;> [linear_combination h2; linear_combination hθ; linear_combination hθ';
      linear_combination θ * σ θ * h2]
  -- `diag(N₀, 1)` and its inverse
  let M₀ : Matrix (Io m) (Io m) K := dO N₀
  let M₁ : Matrix (Io m) (Io m) K := dO N₁
  have hM01 : M₀ * M₁ = 1 := by rw [← dO_mul, hN01, dO_one]
  have hM10 : M₁ * M₀ = 1 := by rw [← dO_mul, hN10, dO_one]
  have hMH : cT σ M₀ * M₀ = hypO m := by
    simp only [M₀, dO, cT_fromBlocks', fromBlocks_multiply, cT_zero, cT_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, hNH, hypO_eq]
  set Pm := (P : Matrix (Fin n) (Fin n) K) with hPm
  set Pi := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) with hPi
  have hPPi : Pm * Pi = 1 := by rw [hPm, hPi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPiP : Pi * Pm = 1 := by rw [hPm, hPi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let Q : Matrix (Fin n) (Io m) K := Pm.submatrix id τ * M₀
  let Q' : Matrix (Io m) (Fin n) K := M₁ * Pi.submatrix τ id
  have h2 : Q * Q' = 1 := by
    calc Q * Q' = Pm.submatrix id τ * (M₀ * M₁) * Pi.submatrix τ id := by
          simp only [Q, Q', Matrix.mul_assoc]
      _ = 1 := by
        rw [hM01, Matrix.mul_one, Matrix.submatrix_mul_equiv, hPPi, Matrix.submatrix_id_id]
  have h1 : Q' * Q = 1 := by
    calc Q' * Q = M₁ * (Pi.submatrix τ id * Pm.submatrix id τ) * M₀ := by
          simp only [Q, Q', Matrix.mul_assoc]
      _ = 1 := by
        rw [show Pi.submatrix τ id = Pi.submatrix τ (Equiv.refl _) from rfl,
          show Pm.submatrix id τ = Pm.submatrix (Equiv.refl _) τ from rfl,
          Matrix.submatrix_mul_equiv, hPiP, Matrix.submatrix_one_equiv, Matrix.mul_one, hM10]
  have hQ : cT σ Q * H * Q = hypO m := by
    have hcT : cT σ (Pm.submatrix id τ) = (cT σ Pm).submatrix τ id := by
      ext i j
      rfl
    have hP' : cT σ Pm * H * Pm = 1 := hP
    calc cT σ Q * H * Q = cT σ M₀ * ((cT σ Pm).submatrix τ (Equiv.refl _) *
          H.submatrix (Equiv.refl _) (Equiv.refl _) * Pm.submatrix (Equiv.refl _) τ) * M₀ := by
          simp only [Q, cT_mul, hcT, Matrix.mul_assoc]
          rfl
      _ = hypO m := by
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hP',
          Matrix.submatrix_one_equiv, Matrix.mul_one, hMH]
  let φ : (ClForm.unitary σ H).derived ≃* suO m σ :=
    (MulEquiv.subgroupCongr (suI_eq_suG σ H)).symm.trans (conjEquiv σ h1 h2 hQ)
  have hφ : ∀ g : (ClForm.unitary σ H).derived,
      (((φ g : suO m σ) : GL (Io m) K) : Matrix (Io m) (Io m) K) =
        Q' * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q := fun _ => rfl
  have hφi : ∀ g : (ClForm.unitary σ H).derived,
      ((((φ g : suO m σ) : GL (Io m) K))⁻¹ : GL (Io m) K) = conjGL Q Q' h1 h2
        ((g : GL (Fin n) K))⁻¹ := fun g => by
    rw [map_inv]
    rfl
  let E : Matrix (Fin n) (Fin n) K ≃+ Matrix (Io m) (Io m) K :=
    { toFun := fun X => Q' * X * Q
      invFun := fun Y => Q * Y * Q'
      left_inv := fun X => by
        simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine P6Sym.h1Zero_of_equiv _ _ φ E (fun g X => ?_) (suO_adj_h1 hσ1 hσσ hm hGL)
  change Q' * (((twistDualHom 2 n 0 false (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * X *
      ((twistDualHom 2 n 0 true (g : GL (Fin n) K) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ) * Q = adS (suO m σ) (φ g) (Q' * X * Q)
  rw [adS_apply, hφ, hφi, conjGL_val, twistDualHom_false_coe, twistDualHom_true_coe,
    map_frob_zero, map_frob_zero, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Q', h2, Matrix.one_mul, ← Matrix.mul_assoc Q Q', h2, Matrix.one_mul]

end GroupIso.W4AdjR
