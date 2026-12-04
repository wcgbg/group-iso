import GroupIso.Classical.OddWhole.Basic
import GroupIso.Classical.CharTwo.OrthH1
import GroupIso.Classical.CharTwo.BinaryAcyclic
import GroupIso.Classical.OddWhole.Sym.Basic

/-!
# `H^1` of the same-factor products of a symplectic or orthogonal factor in characteristic two

Helpers for `W19CogenTy.factorEnvCover_spOmega` (`family:first-cohomology-characteristic-two`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`:

* `formDual_conj`: for a group preserving a bilinear form with invertible Gram matrix `B`
  (`gᵀ B g = B`), the dual of a twisted natural module is the same twist conjugated by `B`:
  `(V^{[r]})^* ≅ V^{[r]}` (polar duality, `family:binary-images`: "for symplectic and orthogonal
  groups polar duality makes the corresponding dual identifications");
* `pairH1_of_conj`: `H^1` on all same-factor products `(V^{[r₁]})^{(∗)} ⊗ (V^{[r₂]})^{(∗)}` from `H^1`
  on all `V^{[a]} ⊗ V^{[b]}`, for such a group;
* `factorH1_orthogonal_two`: `FactorH1` for a stable orthogonal factor, `p = 2`, from
  `family:orthogonal-h1`;
* `factorPairH1_symplectic_two`: the pair clause of `FactorH1` for a stable symplectic factor,
  `p = 2`, from `family:binary-acyclic`. The basic clause fails for
  `Sp_{2m}(K)` in characteristic two (`H^1(Sp_{2m}(K), V) ≅ K`), so `FactorH1` itself does not
  hold there.
-/

namespace GroupIso.W20CogenSpO

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- **Polar duality for twisted natural modules** (`family:binary-images`): if every `g ∈ G` preserves
the form with invertible Gram matrix `B` (`gᵀ B g = B`), then on `G` the matrix of
`(V^{[r]})^{(∗)}` is `P · g^{[r]} · Q` with `P Q = Q P = 1` fixed (`P = Q = 1` for `V^{[r]}`;
`P = B^{[r]}`, `Q = (B⁻¹)^{[r]}` for the dual, since `g^{-t} = B g B⁻¹`). -/
theorem formDual_conj (G : Subgroup (GL (Fin n) K)) (B : Matrix (Fin n) (Fin n) K)
    (hBu : IsUnit B.det) (hB : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K)ᵀ * B * g = B) (r : ℕ)
    (d : Bool) :
    ∃ (P Q : Matrix (Fin n) (Fin n) K), P * Q = 1 ∧ Q * P = 1 ∧
      ∀ g ∈ G, ((twistDualHom 2 n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        P * ((twistHom 2 n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q := by
  cases d with
  | false => exact ⟨1, 1, by simp, by simp, fun g _ => by simp [twistDualHom]⟩
  | true =>
    set φ : K →+* K := iterateFrobenius K 2 r
    refine ⟨B.map φ, B⁻¹.map φ, ?_, ?_, fun g hg => ?_⟩
    · rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hBu, Matrix.map_one _ (map_zero φ) (map_one φ)]
    · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hBu, Matrix.map_one _ (map_zero φ) (map_one φ)]
    · set G' := (g : Matrix (Fin n) (Fin n) K)
      set Gi := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      have h1 : G' * Gi = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
      -- `g^{-t} = B g B⁻¹`
      have h2 : Giᵀ = B * G' * B⁻¹ := by
        calc Giᵀ = Giᵀ * (G'ᵀ * B * G') * B⁻¹ := by
              rw [hB g hg, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.mul_one]
          _ = (G' * Gi)ᵀ * B * G' * B⁻¹ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = B * G' * B⁻¹ := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      have hd : ((twistDualHom 2 n r true g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          Giᵀ.map φ := by
        show ((((twistHom 2 n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
        rw [← map_inv]
        rfl
      have hs : ((twistHom 2 n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = G'.map φ := rfl
      rw [hd, hs, h2, Matrix.map_mul, Matrix.map_mul]

/-- An invertible change of coordinates `X ↦ P₁ X P₂ᵀ` on `Mat(n, K)`. -/
def conjEquiv (P₁ Q₁ P₂ Q₂ : Matrix (Fin n) (Fin n) K) (hQP₁ : Q₁ * P₁ = 1) (hPQ₁ : P₁ * Q₁ = 1)
    (hQP₂ : Q₂ * P₂ = 1) (hPQ₂ : P₂ * Q₂ = 1) :
    Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun X := P₁ * X * P₂ᵀ
  invFun X := Q₁ * X * Q₂ᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv X := by
    show Q₁ * (P₁ * X * P₂ᵀ) * Q₂ᵀ = X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP₁, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, hQP₂, Matrix.transpose_one, Matrix.mul_one]
  right_inv X := by
    show P₁ * (Q₁ * X * Q₂ᵀ) * P₂ᵀ = X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ₁, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, hPQ₂, Matrix.transpose_one, Matrix.mul_one]

/-- **`H^1` on the same-factor products from `H^1` on the twisted products**, for a group
preserving a form with invertible Gram matrix (`formDual_conj`): if `H^1(G, V^{[a]} ⊗ V^{[b]}) = 0`
for all `a, b` (in matrix coordinates `X ↦ g^{[a]} X (g^{[b]})ᵀ`), then
`H^1(G, (V^{[r₁]})^{(∗)} ⊗ (V^{[r₂]})^{(∗)}) = 0` for all twists and duals. -/
theorem pairH1_of_conj (G : Subgroup (GL (Fin n) K)) (B : Matrix (Fin n) (Fin n) K)
    (hBu : IsUnit B.det) (hB : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K)ᵀ * B * g = B)
    (hpair : ∀ a b : ℕ, H1Zero (Cited.matPairRep ((twistHom 2 n a).comp G.subtype)
      ((twistHom 2 n b).comp G.subtype)))
    (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) :
    H1Zero (Cited.matPairRep ((twistDualHom 2 n r₁ d₁).comp G.subtype)
      ((twistDualHom 2 n r₂ d₂).comp G.subtype)) := by
  obtain ⟨P₁, Q₁, hPQ₁, hQP₁, h₁⟩ := formDual_conj G B hBu hB r₁ d₁
  obtain ⟨P₂, Q₂, hPQ₂, hQP₂, h₂⟩ := formDual_conj G B hBu hB r₂ d₂
  refine h1Zero_of_equivariantEquiv _ _ (conjEquiv P₁ Q₁ P₂ Q₂ hQP₁ hPQ₁ hQP₂ hPQ₂)
    (fun g X => ?_) (hpair r₁ r₂)
  have hg : (g : GL (Fin n) K) ∈ G := g.2
  show P₁ * (_ * X * _ᵀ) * P₂ᵀ =
    ((twistDualHom 2 n r₁ d₁ (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (P₁ * X * P₂ᵀ) *
      ((twistDualHom 2 n r₂ d₂ (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
  rw [h₁ _ hg, h₂ _ hg]
  set C₁ := ((twistHom 2 n r₁ (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set C₂ := ((twistHom 2 n r₂ (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  change P₁ * (C₁ * X * C₂ᵀ) * P₂ᵀ = _
  calc P₁ * (C₁ * X * C₂ᵀ) * P₂ᵀ = P₁ * C₁ * (Q₁ * P₁) * X * (Q₂ * P₂)ᵀ * C₂ᵀ * P₂ᵀ := by
        rw [hQP₁, hQP₂, Matrix.transpose_one]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (P₁ * C₁ * Q₁) * (P₁ * X * P₂ᵀ) * (P₂ * C₂ * Q₂)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **`H^1` on the basic modules from `H^1` on the twisted natural modules**, for a group
preserving a form with invertible Gram matrix: `H^1(G, (V^{[r]})^{(∗)}) = 0`. -/
theorem basicH1_of_conj (G : Subgroup (GL (Fin n) K)) (B : Matrix (Fin n) (Fin n) K)
    (hBu : IsUnit B.det) (hB : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K)ᵀ * B * g = B)
    (hvec : ∀ a : ℕ, H1Zero ((matRep (twistHom 2 n a)).comp G.subtype)) (r : ℕ) (d : Bool) :
    H1Zero (matRep ((twistDualHom 2 n r d).comp G.subtype)) := by
  obtain ⟨P, Q, hPQ, hQP, h⟩ := formDual_conj G B hBu hB r d
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun v => P *ᵥ v
      invFun := fun v => Q *ᵥ v
      map_add' := fun v w => Matrix.mulVec_add _ _ _
      map_smul' := fun c v => by rw [Matrix.mulVec_smul, RingHom.id_apply]
      left_inv := fun v => by
        show Q *ᵥ (P *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      right_inv := fun v => by
        show P *ᵥ (Q *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec] }
  refine h1Zero_of_equivariantEquiv _ _ e (fun g v => ?_) (hvec r)
  have hg : (g : GL (Fin n) K) ∈ G := g.2
  show P *ᵥ (matRep (twistHom 2 n r) (g : GL (Fin n) K) v) =
    matRep (twistDualHom 2 n r d) (g : GL (Fin n) K) (P *ᵥ v)
  rw [matRep_apply, matRep_apply, h _ hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]

variable [Fintype K]

omit [Fintype K] in
/-- `H^1(G, V^{[a]} ⊗ V^{[b]})` in matrix coordinates from the tensor-product form. -/
theorem matPair_of_tprod (G : Subgroup (GL (Fin n) K)) (a b : ℕ)
    (h : H1Zero ((Representation.tprod (matRep (twistHom 2 n a))
      (matRep (twistHom 2 n b))).comp G.subtype)) :
    H1Zero (Cited.matPairRep ((twistHom 2 n a).comp G.subtype)
      ((twistHom 2 n b).comp G.subtype)) := by
  refine P6bC2BA.h1Zero_matPairRep_of_tprod _ _ ((h1QuotZero_congr _ _ (fun g x => ?_) _ _).1 h)
  rw [MonoidHom.comp_apply, Representation.tprod_apply, Representation.tprod_apply]
  rfl

/-- **`FactorH1` for a stable orthogonal factor in characteristic two** (`family:first-cohomology-characteristic-two`, `family:representation-reduction`): `H^1` vanishes on every basic module `(V^{[r]})^{(∗)}` and on every same-factor
product `(V^{[r₁]})^{(∗)} ⊗ (V^{[r₂]})^{(∗)}` of `Ω(Q)`: `family_orthogonal_h1` for the twisted
modules and products, and polar duality (`formDual_conj` with the polar Gram matrix) for the
duals. -/
theorem factorH1_orthogonal_two {p : ℕ} [Fact p.Prime] (hp : p = 2) (F : ClFactor p)
    (Q : QuadraticForm F.K (Fin F.n → F.K)) (hO : F.form = .orthogonal Q) (hV : F.form.Valid)
    (hS : F.form.Stable) : FactorH1 F := by
  subst hp
  have hV' : (ClForm.orthogonal Q).Valid := hO ▸ hV
  have hS' : (ClForm.orthogonal Q).Stable := hO ▸ hS
  obtain ⟨hvec, hpair, -⟩ := family_orthogonal_h1 Q hV' hS'
  have hBu : IsUnit (polarMat Q).det := isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV')
  have hB : ∀ g ∈ omegaG Q, ((g : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K)ᵀ *
      polarMat Q * g = polarMat Q := fun g hg => oG_gram Q (P6bC2OrthH1.omegaG_le_oG Q hg)
  unfold FactorH1
  rw [hO]
  exact ⟨fun r₁ d₁ r₂ d₂ => pairH1_of_conj (omegaG Q) (polarMat Q) hBu hB
      (fun a b => matPair_of_tprod _ a b (hpair a b)) r₁ d₁ r₂ d₂,
    fun r d => basicH1_of_conj (omegaG Q) (polarMat Q) hBu hB hvec r d⟩

/-- `H^1(Sp(J), V^{[a]} ⊗ V^{[b]}) = 0` for every twist, in matrix coordinates, for a stable
symplectic form on `K^n` (`P6bC2BA.spG_twist_pair_h1₂`, `family:binary-acyclic`, after writing
`n = 2m`). -/
theorem sp_twistPair_h1 (J : Matrix (Fin n) (Fin n) K) (hV : (ClForm.symplectic J).Valid)
    (hS : (ClForm.symplectic J).Stable) (a b : ℕ) :
    H1Zero (Cited.matPairRep ((twistHom 2 n a).comp (spG J).subtype)
      ((twistHom 2 n b).comp (spG J).subtype)) := by
  obtain ⟨m, -, -, hm, -⟩ := P6Sym.exists_sympl_change J hV.1 hV.2.1 hV.2.2
  subst hm
  have hm10 : 10 ≤ m := by have := hS.1; omega
  exact matPair_of_tprod _ a b (P6bC2BA.spG_twist_pair_h1₂ hm10 J hV
    (fun c h1 h2 => (Cited.ffss99_gl_h1_short (K := K) (p := 2) m (by omega)).1 c h1 h2) a b)

/-- **The pair clause of `FactorH1` for a stable symplectic factor in characteristic two**
(`family:binary-acyclic`, `family:representation-reduction`): `H^1` vanishes on every same-factor product
`(V^{[r₁]})^{(∗)} ⊗ (V^{[r₂]})^{(∗)}` of `Sp(J)` (`sp_twistPair_h1` and polar duality). -/
theorem factorPairH1_symplectic_two {p : ℕ} [Fact p.Prime] (hp : p = 2) (F : ClFactor p)
    (J : Matrix (Fin F.n) (Fin F.n) F.K) (hJ : F.form = .symplectic J) (hV : F.form.Valid)
    (hS : F.form.Stable) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) :
    H1Zero (Cited.clPairRep p F.form r₁ d₁ r₂ d₂) := by
  subst hp
  have hV' : (ClForm.symplectic J).Valid := hJ ▸ hV
  have hS' : (ClForm.symplectic J).Stable := hJ ▸ hS
  have hB : ∀ g ∈ spG J, ((g : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K)ᵀ * J * g = J :=
    fun g hg => (P6Sym.mem_spG_iff J g).1 hg
  rw [hJ]
  exact pairH1_of_conj (spG J) J hV'.2.2 hB (sp_twistPair_h1 J hV' hS') r₁ d₁ r₂ d₂

end GroupIso.W20CogenSpO
