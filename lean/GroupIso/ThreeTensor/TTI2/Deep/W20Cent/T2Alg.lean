import GroupIso.ThreeTensor.TTI2.Deep.W19NatSmall.Call
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Math

/-!
# The test of Step T2: dual constituents and transposed algebras

The linear algebra that lets the argument of `tensor:field-quotient-alternative`(ii) (`tensor:field-quotient-alternative`, proof of `tensor:field-quotient-alternative`), in the form `W19NatSmall.qpass_of_simple`, run on the test of Step T2
(`tensor:T2`), whose algebra `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` acts on `A₂ = V₂^*`:

* `finrank_perp`, `perp_perp`, `perp_anti`: the orthogonal complement `X^⊥` of `K^n` for the dot
  product (`W12T.perp`) has dimension `n - dim X` and `X^⊥⊥ = X`;
* `dual_simple`: a simple subquotient `U/L` for a family `Σ` of linear maps gives the simple
  subquotient `L^⊥/U^⊥` of the same dimension for the transposed family `Σ^T`;
* `algB_transpose`: the transposes of the elements of `𝓑_S` lie in the tuple algebra
  `W17Bal.tAlg` of the pairing `N`, the contractions `C_v(T)`, `v ∈ S`, and `𝔽^T = End_D(V₂)`
  (the operator `O(v) = (N^T)^{-1} C_v^T` is the transpose of the matrix `M` with `M N = C_v`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20Cent

open Matrix Module
open GroupIso.W12T (perp mem_perp)

/-! ### Orthogonal complements -/

section Perp

variable {K : Type*} [Field K] {n : ℕ}

/-- The functional `x ↦ y ⬝ x`. -/
def dotL (y : Fin n → K) : Module.Dual K (Fin n → K) where
  toFun x := y ⬝ᵥ x
  map_add' x x' := dotProduct_add y x x'
  map_smul' c x := dotProduct_smul c y x

/-- The dot product identifies `K^n` with its dual. -/
noncomputable def dotE : (Fin n → K) ≃ₗ[K] Module.Dual K (Fin n → K) :=
  LinearEquiv.ofBijective
    { toFun := dotL
      map_add' := fun y y' => LinearMap.ext fun x => by
        show (y + y') ⬝ᵥ x = y ⬝ᵥ x + y' ⬝ᵥ x
        exact add_dotProduct y y' x
      map_smul' := fun c y => LinearMap.ext fun x => by
        show (c • y) ⬝ᵥ x = c • (y ⬝ᵥ x)
        exact smul_dotProduct c y x }
    ⟨fun y y' h => by
      funext i
      have := LinearMap.congr_fun h (Pi.single i 1)
      simpa [dotL] using this,
     fun f => ⟨fun i => f (Pi.single i 1), LinearMap.ext fun x =>
      (GroupIso.W12T.dual_eq_dot f x).symm⟩⟩

theorem dotE_apply (y x : Fin n → K) : dotE y x = y ⬝ᵥ x := rfl

/-- `X^⊥` is the preimage of the dual annihilator. -/
theorem perp_eq_comap (X : Submodule K (Fin n → K)) :
    perp X = X.dualAnnihilator.comap (dotE : (Fin n → K) ≃ₗ[K] _).toLinearMap := by
  ext y
  simp only [mem_perp, Submodule.mem_comap, Submodule.mem_dualAnnihilator, LinearEquiv.coe_coe,
    dotE_apply]
  exact forall₂_congr fun x _ => by rw [dotProduct_comm]

/-- **`dim X^⊥ = n - dim X`.** -/
theorem finrank_perp (X : Submodule K (Fin n → K)) :
    finrank K (perp X) + finrank K X = n := by
  have h1 : finrank K (perp X) = finrank K X.dualAnnihilator := by
    rw [perp_eq_comap]
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq X
  rw [h1, Module.finrank_fin_fun] at *
  omega

/-- **`X^⊥⊥ = X`.** -/
theorem perp_perp (X : Submodule K (Fin n → K)) : perp (perp X) = X := by
  ext x
  rw [GroupIso.W12T.mem_iff_dot X x, mem_perp]
  refine ⟨fun h a ha => ?_, fun h y hy => ?_⟩
  · exact h a fun u hu => by rw [dotProduct_comm]; exact ha u hu
  · exact h y fun u hu => by rw [dotProduct_comm]; exact hy u hu

theorem perp_anti {X Y : Submodule K (Fin n → K)} (h : X ≤ Y) : perp Y ≤ perp X :=
  fun _ hy x hx => hy x (h hx)

/-- The transpose of a linear map of `K^n`, through its matrix. -/
noncomputable def tr (σ : (Fin n → K) →ₗ[K] (Fin n → K)) : (Fin n → K) →ₗ[K] (Fin n → K) :=
  Matrix.toLin' (LinearMap.toMatrix' σ)ᵀ

theorem dot_tr (σ : (Fin n → K) →ₗ[K] (Fin n → K)) (x y : Fin n → K) :
    x ⬝ᵥ tr σ y = σ x ⬝ᵥ y := by
  have hx : σ x = LinearMap.toMatrix' σ *ᵥ x := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [tr, Matrix.toLin'_apply, hx, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

theorem tr_tr (σ : (Fin n → K) →ₗ[K] (Fin n → K)) : tr (tr σ) = σ := by
  rw [tr, tr, LinearMap.toMatrix'_toLin', Matrix.transpose_transpose, Matrix.toLin'_toMatrix']

/-- `X^⊥` is invariant under `σ^T` when `X` is invariant under `σ`. -/
theorem perp_inv {σ : (Fin n → K) →ₗ[K] (Fin n → K)} {X : Submodule K (Fin n → K)}
    (h : ∀ v ∈ X, σ v ∈ X) : ∀ y ∈ perp X, tr σ y ∈ perp X := by
  intro y hy x hx
  rw [dot_tr]
  exact hy _ (h x hx)

/-- **The dual of a simple subquotient** (`tensor:g7-centralizer-progress` for the dual argument `A₂ = V₂^*`):
if `U/L` is a simple subquotient for the family `Σ`, then `L^⊥/U^⊥` is a simple subquotient of the
same dimension for the transposed family `Σ^T`. -/
theorem dual_simple {Sg : Set ((Fin n → K) →ₗ[K] (Fin n → K))} {L U : Submodule K (Fin n → K)}
    (hL : ∀ σ ∈ Sg, ∀ v ∈ L, σ v ∈ L) (hU : ∀ σ ∈ Sg, ∀ v ∈ U, σ v ∈ U) (hLU : L ≤ U)
    (hsimple : ∀ M : Submodule K (Fin n → K), (∀ σ ∈ Sg, ∀ v ∈ M, σ v ∈ M) → L ≤ M → M ≤ U →
      M = L ∨ M = U) :
    (∀ τ ∈ tr '' Sg, ∀ v ∈ perp U, τ v ∈ perp U) ∧ (∀ τ ∈ tr '' Sg, ∀ v ∈ perp L, τ v ∈ perp L) ∧
      perp U ≤ perp L ∧
      (∀ M : Submodule K (Fin n → K), (∀ τ ∈ tr '' Sg, ∀ v ∈ M, τ v ∈ M) → perp U ≤ M →
        M ≤ perp L → M = perp U ∨ M = perp L) ∧
      finrank K (perp L) - finrank K (perp U) = finrank K U - finrank K L := by
  refine ⟨?_, ?_, perp_anti hLU, fun M hM h1 h2 => ?_, ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩; exact perp_inv (hU σ hσ)
  · rintro _ ⟨σ, hσ, rfl⟩; exact perp_inv (hL σ hσ)
  · have hM' : ∀ σ ∈ Sg, ∀ v ∈ perp M, σ v ∈ perp M := by
      intro σ hσ v hv
      have := perp_inv (σ := tr σ) (X := M) (hM _ ⟨σ, hσ, rfl⟩) v hv
      rwa [tr_tr] at this
    have hl : L ≤ perp M := by rw [← perp_perp L]; exact perp_anti h2
    have hu : perp M ≤ U := by rw [← perp_perp U]; exact perp_anti h1
    rcases hsimple _ hM' hl hu with h | h
    · right; rw [← h, perp_perp]
    · left; rw [← h, perp_perp]
  · have := finrank_perp L
    have := finrank_perp U
    have := Submodule.finrank_mono hLU
    omega

end Perp

/-! ### The algebra of the test of Step T2 and the tuple algebra -/

section AlgB

open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W16Jz (commSub)
open GroupIso.W14T23 (endD actA2 opO algB sqM)

/-- **The operator `O(v)` is the transpose of the matrix `M` with `M N = C_v`**: for a square
pairing matrix `N` of full rank, `O(v)^T N = C`. -/
theorem opO_transpose_mul {K : Type*} [Field K] {d1 d2 : ℕ} (h : d1 = d2)
    {N : Matrix (Fin d1) (Fin d2) K} (hN : N.rank = d1) (Cv : Matrix (Fin d1) (Fin d2) K) :
    (opO N Cv)ᵀ * N = Cv := by
  subst h
  have hsq : ∀ M : Matrix (Fin d1) (Fin d1) K, sqM rfl M = M := fun M => by
    ext i j; simp [sqM]
  have hu : IsUnit N := by
    rw [← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
      Fintype.card_fin]
    exact hN
  have hdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 hu
  rw [opO, dite_eq_left_of_eq_true (eq_self _), hsq, hsq, Matrix.transpose_mul,
    Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

variable {C : ℕ} (g : CallSt) [Fact (pOf g).Prime]
  (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g)))

/-- **`𝔽^T = End_D(V₂)`**: the transpose of an element of `𝔽 = End_D(A₂)` commutes with the action
of `D̂` on `V₂`. -/
theorem endD_transpose {X : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))}
    (hX : X ∈ endD g ρ C) : Xᵀ ∈ commSub (GroupIso.W12Cubic.Dh C g ρ) (ρ 1) := by
  intro δ hδ
  have hδ' : δ⁻¹ ∈ GroupIso.W12Cubic.Dh C g ρ := Subgroup.inv_mem _ hδ
  have hc := (Subalgebra.mem_centralizer_iff _).1 hX (actA2 g ρ δ⁻¹) ⟨δ⁻¹, hδ', rfl⟩
  have hinv : (ρ 1 δ⁻¹)⁻¹ = ρ 1 δ :=
    Matrix.inv_eq_left_inv (by rw [← map_mul, mul_inv_cancel, map_one])
  rw [actA2, hinv] at hc
  have := congrArg Matrix.transpose hc
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
  exact this.symm

/-- The tensor of the three contractions `C_{S_k}(T)` (marks the unit vectors). -/
noncomputable def tenS (T : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g))
    (S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g)) :
    GroupIso.W17Bal.Ten (ZMod (pOf g)) 3 (g.1.d 1) (g.1.d 2) :=
  fun k => GroupIso.W11DeepT.contr g.1.d (S k) T

/-- The unit marks. -/
def unitS : Fin 3 → Fin 3 → ZMod (pOf g) := fun k => Pi.single k 1

theorem con_tenS (T : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g))
    (S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g)) (k : Fin 3) :
    GroupIso.W17Bal.con (tenS g T S) (unitS g k) = GroupIso.W11DeepT.contr g.1.d (S k) T := by
  simp [GroupIso.W17Bal.con, unitS, Pi.single_apply, tenS]

/-- **The transposes of the elements of `𝓑_S` lie in the tuple algebra** `⟨𝔽^T, M_k⟩`, `M_k N =
C_{S_k}(T)` (`W17Bal.tAlg` for `D̂` on `V₂`, the pairing `N` and the contractions), when `N` is a
square pairing matrix of full rank. -/
theorem algB_transpose (hd : g.1.d 1 = g.1.d 2)
    {N : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 2)) (ZMod (pOf g))} (hN : N.rank = g.1.d 1)
    (T : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g))
    (S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g))
    {Y : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))} (hY : Y ∈ algB g ρ C N T S) :
    Yᵀ ∈ GroupIso.W17Bal.tAlg (GroupIso.W12Cubic.Dh C g ρ) (ρ 1) N (tenS g T S) (unitS g) := by
  set B := GroupIso.W17Bal.tAlg (GroupIso.W12Cubic.Dh C g ρ) (ρ 1) N (tenS g T S) (unitS g)
  let Bt : Subalgebra (ZMod (pOf g)) (Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) :=
    { carrier := {Y | Yᵀ ∈ B}
      mul_mem' := fun {Y Z} hY hZ => by
        show (Y * Z)ᵀ ∈ B
        rw [Matrix.transpose_mul]; exact B.mul_mem hZ hY
      add_mem' := fun {Y Z} hY hZ => by
        show (Y + Z)ᵀ ∈ B
        rw [Matrix.transpose_add]; exact B.add_mem hY hZ
      algebraMap_mem' := fun c => by
        show (algebraMap (ZMod (pOf g)) _ c)ᵀ ∈ B
        rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
          ← Algebra.algebraMap_eq_smul_one]
        exact B.algebraMap_mem c }
  have hle : algB g ρ C N T S ≤ Bt := by
    refine Algebra.adjoin_le ?_
    rintro X (hX | ⟨k, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (endD_transpose g ρ hX))
    · refine Algebra.subset_adjoin (Or.inr ⟨k, ?_⟩)
      rw [con_tenS]
      exact opO_transpose_mul hd hN _
  exact hle hY

end AlgB

end GroupIso.W20Cent
