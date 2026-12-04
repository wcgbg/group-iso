import GroupIso.Classical.OddWhole.Basic
import GroupIso.Classical.W4PrB.SUNat
import GroupIso.Classical.CharTwo.OrthH1

/-!
# `H^1` of the same-factor products of a special unitary factor in characteristic two

A helper for `W17Cogen.factorEnvCover_type` (`family:binary-acyclic`, `family:representation-reduction`), namespace
`GroupIso.W19CogenTy`: `factorH1_unitary_two`, the hypothesis `FactorH1` of
`odd_whole_hom_oneFactor` for a stable special unitary factor `SU_n(K/K₀)` with `p = 2`: `H^1`
vanishes on every basic module `(V^{[r]})^{(∗)}` and on every same-factor product
`(V^{[r₁]})^{(∗)} ⊗_K (V^{[r₂]})^{(∗)}`.

"On a nonorthogonal nontrivial injective in `I_rem` use its identity map. Its first cohomology
vanishes by Lemma `family:binary-acyclic` [...] The simple same-factor modules with unequal twists
are included there" (`family:representation-reduction`). Here:

* the dual of a twisted natural module is a twisted natural module: for `g ∈ U(σ, H)`,
  `g^{-t} = Hᵀ g^σ H^{-t}` (`P6bC2BA.uG_inv_mul_inv`) and `σ = Frob^f`, so
  `(V^{[r]})^* ≅ V^{[r + f]}` through the Hermitian form (`twistDual_conj`; `family:binary-acyclic`, `family:binary-images`: relative twist `f` gives an adjoint);
* `V^{[a]} ⊗ V^{[b]}`: `family:binary-acyclic` for `SU_n` (`su_square_h1` when
  `b - a ≢ f (mod 2f)`, `su_twist_adjoint_h1` with `su_adjoint_h1` otherwise, `family:binary-acyclic`);
* `V^{[r]}` and its dual: `W4PrB.su_vec_h1` (`tensor:su-cubic-cohomology`).
-/

namespace GroupIso.W19CogenTy

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

omit [Fintype K] in
/-- **The dual of a twisted natural module of a unitary group is a twisted natural module**
(`family:binary-acyclic`, `family:binary-images`): for `σ = Frob^f` and `g ∈ U(σ, H)`, the matrix of `(V^{[r]})^{(∗)}` is
`P · g^{[s]} · Q` with `P Q = Q P = 1` fixed (`s = r`, `P = Q = 1` for `V^{[r]}`; `s = r + f`,
`P = (Hᵀ)^{[r]}`, `Q = (H^{-t})^{[r]}` for the dual). -/
theorem twistDual_conj (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hHu : IsUnit H.det) (f : ℕ)
    (hσf : ∀ x : K, σ x = x ^ 2 ^ f) (r : ℕ) (d : Bool) :
    ∃ (s : ℕ) (P Q : Matrix (Fin n) (Fin n) K), P * Q = 1 ∧ Q * P = 1 ∧
      ∀ g ∈ uG σ H, ((twistDualHom 2 n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        P * ((twistHom 2 n s g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q := by
  cases d with
  | false => exact ⟨r, 1, 1, by simp, by simp, fun g _ => by simp [twistDualHom]⟩
  | true =>
    set φ : K →+* K := iterateFrobenius K 2 r
    have hHt : IsUnit Hᵀ.det := by rwa [Matrix.det_transpose]
    refine ⟨r + f, Hᵀ.map φ, (H⁻¹)ᵀ.map φ, ?_, ?_, fun g hg => ?_⟩
    · rw [← Matrix.map_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hHu,
        Matrix.transpose_one, Matrix.map_one _ (map_zero φ) (map_one φ)]
    · rw [← Matrix.map_mul, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hHu,
        Matrix.transpose_one, Matrix.map_one _ (map_zero φ) (map_one φ)]
    · have h1 := P6bC2BA.uG_inv_mul_inv σ H hHu hg
      set G := (g : Matrix (Fin n) (Fin n) K)
      set Gi := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      -- `g^{-t} = Hᵀ g^σ H^{-t}`
      have h2 : Giᵀ = Hᵀ * G.map σ * (H⁻¹)ᵀ := by
        have := congrArg Matrix.transpose h1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
        calc Giᵀ = Hᵀ * ((H⁻¹)ᵀ * Giᵀ) := by
              rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hHu,
                Matrix.transpose_one, Matrix.one_mul]
          _ = Hᵀ * G.map σ * (H⁻¹)ᵀ := by rw [this, Matrix.mul_assoc]
      have hd : ((twistDualHom 2 n r true g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          Giᵀ.map φ := by
        show ((((twistHom 2 n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
        rw [← map_inv]
        rfl
      have hs : ((twistHom 2 n (r + f) g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (G.map σ).map φ := by
        ext i j
        show iterateFrobenius K 2 (r + f) (G i j) = φ (σ (G i j))
        rw [hσf, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm]
      rw [hd, hs, h2, Matrix.map_mul, Matrix.map_mul]

/-- `H^1` vanishes on `V^{[a]} ⊗ V^{[b]}` in matrix coordinates `X ↦ g^{[a]} X (g^{[b]})ᵀ` for a
stable `SU_n(K/K₀)`, every `a, b` (`family:binary-acyclic`). -/
theorem h1Zero_twistPair (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (a b : ℕ) :
    H1Zero (Cited.matPairRep ((twistHom 2 n a).comp (suG σ H).subtype)
      ((twistHom 2 n b).comp (suG σ H).subtype)) := by
  have hT : H1Zero ((Representation.tprod (matRep (twistHom 2 n a))
      (matRep (twistHom 2 n b))).comp (suG σ H).subtype) := by
    by_cases hab : a + Nat.log 2 (Fintype.card K) / 2 ≡ b [MOD Nat.log 2 (Fintype.card K)]
    · have hadj := su_adjoint_h1 σ H hV hS
        (fun m hm G hG => (family_finite_gl (p := 2) m hm G hG).1)
      exact su_twist_adjoint_h1 σ H hV hadj a b hab
    · exact (su_square_h1 σ H hV hS).2.2 a b hab
  refine P6bC2BA.h1Zero_matPairRep_of_tprod _ _ ((h1QuotZero_congr _ _ (fun g x => ?_) _ _).1 hT)
  rw [MonoidHom.comp_apply, Representation.tprod_apply, Representation.tprod_apply]
  rfl

/-- **`FactorH1` for a stable special unitary factor in characteristic two** (`family:binary-acyclic`, `tensor:su-cubic-cohomology`, `family:representation-reduction`): `H^1` vanishes on every same-factor product
`(V^{[r₁]})^{(∗)} ⊗ (V^{[r₂]})^{(∗)}` and on every basic module `(V^{[r]})^{(∗)}`. -/
theorem factorH1_unitary_two {p : ℕ} [Fact p.Prime] (hp : p = 2) (F : ClFactor p)
    (σ : F.K ≃+* F.K) (H : Matrix (Fin F.n) (Fin F.n) F.K) (hU : F.form = .unitary σ H)
    (hV : F.form.Valid) (hS : F.form.Stable) : FactorH1 F := by
  subst hp
  have hV' : (ClForm.unitary σ H).Valid := hU ▸ hV
  have hS' : (ClForm.unitary σ H).Stable := hU ▸ hS
  have hn : 64 ≤ F.n := hS'.1
  obtain ⟨hσ, hσσ, hHH, hHu⟩ := id hV'
  obtain ⟨f, -, -, -, hσf⟩ := P6bC2BA.unitary_frob σ hσ hσσ
  unfold FactorH1
  rw [hU]
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => ?_⟩
  · obtain ⟨s₁, P₁, Q₁, hPQ₁, hQP₁, h₁⟩ := twistDual_conj σ H hHu f hσf r₁ d₁
    obtain ⟨s₂, P₂, Q₂, hPQ₂, hQP₂, h₂⟩ := twistDual_conj σ H hHu f hσf r₂ d₂
    have hpair := h1Zero_twistPair σ H hV' hS' s₁ s₂
    let e : Matrix (Fin F.n) (Fin F.n) F.K ≃ₗ[F.K] Matrix (Fin F.n) (Fin F.n) F.K :=
      { toFun := fun X => P₁ * X * P₂ᵀ
        invFun := fun X => Q₁ * X * Q₂ᵀ
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by
          rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        left_inv := fun X => by
          show Q₁ * (P₁ * X * P₂ᵀ) * Q₂ᵀ = X
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP₁, Matrix.one_mul, Matrix.mul_assoc,
            ← Matrix.transpose_mul, hQP₂, Matrix.transpose_one, Matrix.mul_one]
        right_inv := fun X => by
          show P₁ * (Q₁ * X * Q₂ᵀ) * P₂ᵀ = X
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ₁, Matrix.one_mul, Matrix.mul_assoc,
            ← Matrix.transpose_mul, hPQ₂, Matrix.transpose_one, Matrix.mul_one] }
    refine GroupIso.Classical.h1Zero_of_equivariantEquiv _ _ e (fun g X => ?_) hpair
    have hg : (g : GL (Fin F.n) F.K) ∈ uG σ H := g.2.1
    show P₁ * (_ * X * _ᵀ) * P₂ᵀ =
      ((twistDualHom 2 F.n r₁ d₁ (g : GL (Fin F.n) F.K) : GL (Fin F.n) F.K) :
          Matrix (Fin F.n) (Fin F.n) F.K) * (P₁ * X * P₂ᵀ) *
        ((twistDualHom 2 F.n r₂ d₂ (g : GL (Fin F.n) F.K) : GL (Fin F.n) F.K) :
          Matrix (Fin F.n) (Fin F.n) F.K)ᵀ
    rw [h₁ _ hg, h₂ _ hg]
    set C₁ := ((twistHom 2 F.n s₁ (g : GL (Fin F.n) F.K) : GL (Fin F.n) F.K) :
      Matrix (Fin F.n) (Fin F.n) F.K)
    set C₂ := ((twistHom 2 F.n s₂ (g : GL (Fin F.n) F.K) : GL (Fin F.n) F.K) :
      Matrix (Fin F.n) (Fin F.n) F.K)
    change P₁ * (C₁ * X * C₂ᵀ) * P₂ᵀ = _
    calc P₁ * (C₁ * X * C₂ᵀ) * P₂ᵀ = P₁ * C₁ * (Q₁ * P₁) * X * (Q₂ * P₂)ᵀ * C₂ᵀ * P₂ᵀ := by
          rw [hQP₁, hQP₂, Matrix.transpose_one]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (P₁ * C₁ * Q₁) * (P₁ * X * P₂ᵀ) * (P₂ * C₂ * Q₂)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · exact W4PrB.su_vec_h1 σ H ⟨hσ, hσσ, hHH, hHu⟩ (by omega) r d

end GroupIso.W19CogenTy
