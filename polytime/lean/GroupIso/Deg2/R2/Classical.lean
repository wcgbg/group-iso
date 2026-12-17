import GroupIso.Deg2.Classical
import GroupIso.MatrixGroup.Linear
import GroupIso.Algo.FqLinAlg.Spec
import Mathlib.FieldTheory.Finite.Basic

/-!
# Classical factors from classical matrix groups

`thm:large-component` (4): natural coordinates in the stable range), `family:classical-groups-over-finite-fields`
(the classical groups and forms of `def:explicit-classical-central-product`) and `transport:structural-guarantees-recursive-data` (the
selected product of a prepared call is an explicit central product of classical groups).

`thm:large-component`(4) (`GroupIso.MatrixGroup.CoordSpec`) describes each local classical
component in natural coordinates as a subgroup `T ≤ GL(a, K)` with
`IsClassicalMatrixGroup 64 32 T`, over the presented field `K = F_p[X]/(poly)`; the form is only
asserted to exist. A `CentralProductPres` (`Deg2/Classical.lean`) lists, for each factor, the type,
a form matrix and generators of the whole group (`ClassicalFactor`, `ClassicalFactor.Valid`,
`ClassicalFactor.Stable`). This file shows that the first gives the second:

* `classicalFactor_exists` (proved): for a valid presented field `F` and
  `IsClassicalMatrixGroup 64 32 T`, there is a valid stable classical factor over `F` of natural
  dimension `a` whose group is `T`. The form is the one asserted by `IsClassicalMatrixGroup`; for
  the unitary type, the involution of `IsClassicalMatrixGroup` is the unique involutive
  automorphism `a ↦ a^{p^{f/2}}` of `F_{p^f}` (`involution_eq`), and the Gram matrix of the
  Hermitian form is the conjugate `B^σ` of the matrix `B` of `IsClassicalMatrixGroup`. The
  generators are a list of all elements of `T`.
* `encElt`, `encMat`: well-formed encodings of field elements and matrices (`F.dec` is onto).
-/

namespace GroupIso.Deg2.R2

open GroupIso.Deg2 GroupIso.MatrixGroup Matrix

variable {F : FieldPres} (hF : F.Valid)

/-! ### Encodings -/

/-- The coordinates of a field element in the power basis, as a well-formed list. -/
noncomputable def encElt (k : F.K) : FElt := List.ofFn fun i => (FqLA.coord hF k i).val

theorem encElt_length (k : F.K) : (encElt hF k).length = F.deg := by simp [encElt]

theorem encElt_lt (k : F.K) : ∀ a ∈ encElt hF k, a < F.p := by
  have : NeZero F.p := ⟨hF.prime.ne_zero⟩
  intro a ha
  simp only [encElt, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact ZMod.val_lt _

theorem dec_encElt (k : F.K) : F.dec (encElt hF k) = k := by
  have : NeZero F.p := ⟨hF.prime.ne_zero⟩
  have h := (FqLA.powBasis hF).sum_equivFun k
  conv_rhs => rw [← h]
  unfold FieldPres.dec
  rw [← Fin.sum_congr' _ (encElt_length hF k).symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ((encElt hF k)[(Fin.cast (encElt_length hF k).symm i : ℕ)] : ZMod F.p) =
      (FqLA.powBasis hF).equivFun k i := by
    simp [encElt, FqLA.coord]
    rfl
  rw [FqLA.powBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← h1]
  rfl

/-- A well-formed encoding of a matrix. -/
noncomputable def encMat (n m : ℕ) (M : Matrix (Fin n) (Fin m) F.K) : FMat :=
  List.ofFn fun i => List.ofFn fun j => encElt hF (M i j)

theorem encMat_wf (n m : ℕ) (M : Matrix (Fin n) (Fin m) F.K) :
    WellFormedMat F.p F.deg n m (encMat hF n m M) := by
  refine ⟨by simp [encMat], fun r hr => ?_⟩
  simp only [encMat, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_ofFn] at he
  obtain ⟨j, rfl⟩ := he
  exact ⟨encElt_length hF _, encElt_lt hF _⟩

theorem decMat_encMat (n m : ℕ) (M : Matrix (Fin n) (Fin m) F.K) :
    decMat F.dec n m (encMat hF n m M) = M := by
  ext i j
  simp only [decMat, encMat, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [dec_encElt]

/-! ### Finiteness and generators -/

include hF in
/-- A valid presented field is finite. -/
theorem finite_K : Finite F.K := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  have : Module.Finite (ZMod F.p) F.K := Module.Finite.of_basis (FqLA.powBasis hF)
  exact Module.finite_of_finite (ZMod F.p)

theorem forall₂_enc (n : ℕ) (l : List (GL (Fin n) F.K)) :
    List.Forall₂ (fun (c : GL (Fin n) F.K) (b : Matrix (Fin n) (Fin n) F.K) =>
      decMat F.dec n n (encMat hF n n c.1) = b) l (l.map Units.val) := by
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro g _
  exact decMat_encMat hF _ _ _

/-- The group of a classical factor does not depend on its listed generators. -/
theorem group_gens (n : ℕ) (ty : ClassicalType) (form : FMat) (l : List FMat) :
    (⟨F, n, ty, form, l⟩ : ClassicalFactor).group =
      (⟨F, n, ty, form, []⟩ : ClassicalFactor).group := by
  cases ty <;> rfl

include hF in
/-- A classical factor over a valid field has a well-formed list of generators of its group: the
list of all elements. -/
theorem exists_gens (n : ℕ) (ty : ClassicalType) (form : FMat) :
    ∃ l : List FMat, (∀ A ∈ l, WellFormedMat F.p F.deg n n A) ∧
      (⟨F, n, ty, form, l⟩ : ClassicalFactor).GensOK := by
  have := finite_K hF
  have hfin : ((⟨F, n, ty, form, []⟩ : ClassicalFactor).group : Set (GL (Fin n) F.K)).Finite :=
    Set.toFinite _
  let gs : List (GL (Fin n) F.K) := hfin.toFinset.toList
  refine ⟨gs.map fun g => encMat hF n n g.1, fun A hA => ?_, gs, ?_, ?_⟩
  · simp only [List.mem_map] at hA
    obtain ⟨g, -, rfl⟩ := hA
    exact encMat_wf hF _ _ _
  · simp only [List.forall₂_map_left_iff, bind_pure_comp]
    exact forall₂_enc hF n gs
  · rw [group_gens]
    have hset : {g | g ∈ gs} =
        ((⟨F, n, ty, form, []⟩ : ClassicalFactor).group : Set (GL (Fin n) F.K)) := by
      ext g; simp [gs]
    exact (congrArg Subgroup.closure hset).trans (Subgroup.closure_eq _)

/-! ### Matrices of forms -/

section Forms

variable {K : Type*} [CommRing K] {n : ℕ}

/-- A matrix is determined by its bilinear form `(u, v) ↦ u ⬝ M v`. -/
theorem mat_eq_of_dot {M N : Matrix (Fin n) (Fin n) K}
    (h : ∀ u v : Fin n → K, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [single_dotProduct, mulVec_single_one] using this

/-- `(g u) ⬝ B (g v) = u ⬝ (gᵀ B g) v`. -/
theorem dot_mulVec_mulVec (g B : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    (g *ᵥ u) ⬝ᵥ B *ᵥ (g *ᵥ v) = u ⬝ᵥ (gᵀ * B * g) *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- `(g u) ⬝ B (h v) = u ⬝ (gᵀ B h) v`. -/
theorem dot_mulVec_mulVec' (g B h : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    (g *ᵥ u) ⬝ᵥ B *ᵥ (h *ᵥ v) = u ⬝ᵥ (gᵀ * B * h) *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem isometry_iff (g B : Matrix (Fin n) (Fin n) K) :
    (∀ u v, (g *ᵥ u) ⬝ᵥ B *ᵥ (g *ᵥ v) = u ⬝ᵥ B *ᵥ v) ↔ gᵀ * B * g = B := by
  simp only [dot_mulVec_mulVec]
  exact ⟨mat_eq_of_dot, fun h u v => by rw [h]⟩

/-- An alternating matrix (skew-symmetric with zero diagonal) gives an alternating form. -/
theorem dot_self_eq_zero {B : Matrix (Fin n) (Fin n) K} (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0)
    (v : Fin n → K) : v ⬝ᵥ B *ᵥ v = 0 := by
  have hf : ∀ i j, v i * (B i j * v j) + v j * (B j i * v i) = 0 := by
    intro i j
    have : B j i = -B i j := by
      have := congrFun (congrFun hskew i) j
      simpa [transpose_apply] using this
    rw [this]; ring
  have h1 : v ⬝ᵥ B *ᵥ v = ∑ i, ∑ j, v i * (B i j * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1]
  -- split into `i < j`, `j < i` and the diagonal
  have h2 : ∀ i j, v i * (B i j * v j) =
      (if i < j then v i * (B i j * v j) else 0) + (if j < i then v i * (B i j * v j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hdiag]
    · simp [h, h.not_gt]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then v i * (B i j * v j) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact hf i j
  · simp

end Forms

/-! ### The involution of a finite field -/

include hF in
/-- **The involutive automorphism of `F_{p^f}`**: a ring automorphism `σ ≠ 1` with `σ² = 1` exists
only for `f` even, and then it is `a ↦ a^{p^{f/2}}`. Every automorphism is a power `Frob^n`,
`n < f`, of the Frobenius, which has order `f`; `σ² = 1` and `σ ≠ 1` force `2n = f`. -/
theorem involution_eq (σ : F.K ≃+* F.K) (h1 : σ ≠ RingEquiv.refl F.K)
    (h2 : σ.trans σ = RingEquiv.refl F.K) :
    Even F.deg ∧ ∀ x : F.K, σ x = x ^ (F.p ^ (F.deg / 2)) := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible F.toPoly) := ⟨hF.irreducible⟩
  have : Module.Finite (ZMod F.p) F.K := Module.Finite.of_basis (FqLA.powBasis hF)
  have : Finite F.K := Module.finite_of_finite (ZMod F.p)
  have hrank : Module.finrank (ZMod F.p) F.K = F.deg := by
    rw [Module.finrank_eq_card_basis (FqLA.powBasis hF), Fintype.card_fin]
  have hcomm : ∀ r : ZMod F.p, σ (algebraMap (ZMod F.p) F.K r) = algebraMap (ZMod F.p) F.K r := by
    intro r
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast]
  let τ : F.K ≃ₐ[ZMod F.p] F.K := AlgEquiv.ofRingEquiv (f := σ) hcomm
  have hτσ : ∀ x, τ x = σ x := fun _ => rfl
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod F.p) F.K).2 τ
  set Fr := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod F.p) F.K
  replace hn : Fr ^ n.1 = τ := hn
  have hpow : ∀ x : F.K, τ x = x ^ (F.p ^ n.1) := by
    intro x
    rw [← hn, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  have hn0 : n.1 ≠ 0 := by
    intro h0
    apply h1
    ext x
    rw [← hτσ, hpow, h0, pow_zero, pow_one]
    rfl
  have hord : orderOf Fr = F.deg := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]
  have hsq : Fr ^ (n.1 * 2) = 1 := by
    rw [pow_mul, hn]
    ext x
    show τ (τ x) = x
    rw [hτσ, hτσ]
    exact congrArg (fun e : F.K ≃+* F.K => e x) h2
  have hdvd : F.deg ∣ n.1 * 2 := hord ▸ orderOf_dvd_of_pow_eq_one hsq
  have hlt : n.1 < F.deg := hrank ▸ n.2
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  subst hc1
  refine ⟨⟨n.1, by omega⟩, fun x => ?_⟩
  rw [← hτσ, hpow, show F.deg / 2 = n.1 by omega]

/-! ### Classical factors -/

/-- The data of a classical factor without generators, as required by `classicalFactor_exists`:
a well-formed form matrix with the form conditions, the stable range, and the group `T`. -/
def FactorData (F : FieldPres) (a : ℕ) (T : Subgroup (GL (Fin a) F.K)) (ty : ClassicalType)
    (form : FMat) : Prop :=
  WellFormedMat F.p F.deg a a form ∧ (⟨F, a, ty, form, []⟩ : ClassicalFactor).FormOK ∧
    (⟨F, a, ty, form, []⟩ : ClassicalFactor).Stable ∧
    (⟨F, a, ty, form, []⟩ : ClassicalFactor).group = T

variable {a : ℕ} (T : Subgroup (GL (Fin a) F.K))

include hF in
theorem factorData_SL (ha : 64 ≤ a)
    (hT : (T : Set (GL (Fin a) F.K)) =
      {g : GL (Fin a) F.K | (g : Matrix (Fin a) (Fin a) F.K).det = 1}) :
    FactorData F a T .SL (encMat hF a a 0) := by
  refine ⟨encMat_wf hF _ _ _, trivial, ⟨ha, trivial⟩, ?_⟩
  ext g
  show g ∈ (Matrix.GeneralLinearGroup.det).ker ↔ g ∈ T
  rw [MonoidHom.mem_ker, ← SetLike.mem_coe, hT, Set.mem_ofPred_eq, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

include hF in
theorem factorData_Sp (ha : 64 ≤ a) (B : Matrix (Fin a) (Fin a) F.K) (hBu : IsUnit B.det)
    (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) (hiso : HasIsotropic (RingHom.id F.K) B 32)
    (hT : (T : Set (GL (Fin a) F.K)) =
      {g : GL (Fin a) F.K | (g : Matrix (Fin a) (Fin a) F.K)ᵀ * B * g = B}) :
    FactorData F a T .Sp (encMat hF a a B) := by
  have hfm : decMat F.dec a a (encMat hF a a B) = B := decMat_encMat hF a a B
  refine ⟨encMat_wf hF _ _ _, ?_, ⟨ha, ?_⟩, ?_⟩
  · show (∀ v, v ⬝ᵥ decMat F.dec a a (encMat hF a a B) *ᵥ v = 0) ∧
      IsUnit (decMat F.dec a a (encMat hF a a B)).det
    rw [hfm]
    exact ⟨dot_self_eq_zero hskew hdiag, hBu⟩
  · obtain ⟨U, hU, hUiso⟩ := hiso
    refine ⟨U, hU, fun u hu v hv => ?_⟩
    show u ⬝ᵥ decMat F.dec a a (encMat hF a a B) *ᵥ v = 0
    rw [hfm]
    simpa using hUiso u hu v hv
  · ext g
    show (∀ u v, (g.1 *ᵥ u) ⬝ᵥ decMat F.dec a a (encMat hF a a B) *ᵥ (g.1 *ᵥ v) =
      u ⬝ᵥ decMat F.dec a a (encMat hF a a B) *ᵥ v) ↔ g ∈ T
    rw [hfm, isometry_iff, ← SetLike.mem_coe, hT]
    rfl

include hF in
theorem factorData_Omega (ha : 64 ≤ a) (Q : Matrix (Fin a) (Fin a) F.K)
    (hQu : IsUnit (Q + Qᵀ).det)
    (hsing : ∃ U : Submodule F.K (Fin a → F.K), 32 ≤ Module.finrank F.K U ∧
      ∀ x ∈ U, quadForm Q x = 0)
    (hT : T = ⁅orthSub Q, orthSub Q⁆) :
    FactorData F a T .Omega (encMat hF a a Q) := by
  have hfm : decMat F.dec a a (encMat hF a a Q) = Q := decMat_encMat hF a a Q
  have hquad : ∀ v, (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).quad v =
      quadForm Q v := fun v => by
    show v ⬝ᵥ decMat F.dec a a (encMat hF a a Q) *ᵥ v = _
    rw [hfm]; rfl
  refine ⟨encMat_wf hF _ _ _, ?_, ⟨ha, ?_⟩, ?_⟩
  · intro u hu
    have hpol : ∀ v, (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).polar u v =
        u ⬝ᵥ (Q + Qᵀ) *ᵥ v := fun v => by
      show (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).quad (u + v) -
        (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).quad u -
        (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).quad v = _
      have key : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Qᵀ *ᵥ v := by
        rw [dotProduct_mulVec, dotProduct_comm, mulVec_transpose]
      rw [hquad, hquad, hquad]
      simp only [quadForm, mulVec_add, dotProduct_add, add_dotProduct, add_mulVec]
      rw [key]
      ring
    have hz : u ᵥ* (Q + Qᵀ) = 0 := by
      ext j
      have := hu (Pi.single j 1)
      rw [hpol, dotProduct_mulVec, dotProduct_single, mul_one] at this
      simpa using this
    have hinj := vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hQu)
    exact hinj (hz.trans (zero_vecMul _).symm)
  · obtain ⟨U, hU, hUq⟩ := hsing
    exact ⟨U, hU, fun v hv => (hquad v).trans (hUq v hv)⟩
  · have horth : (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).orth = orthSub Q := by
      ext g
      show (∀ u (_ : Fin a → F.K), (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).quad
        (g.1 *ᵥ u) = (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).quad u) ↔
          ∀ x, quadForm Q (g.1 *ᵥ x) = quadForm Q x
      simp only [hquad]
      exact ⟨fun h x => h x 0, fun h u _ => h u⟩
    show ⁅(⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).orth,
      (⟨F, a, .Omega, encMat hF a a Q, []⟩ : ClassicalFactor).orth⁆ = T
    rw [horth, hT]

include hF in
theorem factorData_SU (ha : 64 ≤ a) (σ : F.K ≃+* F.K) (hσ1 : σ ≠ RingEquiv.refl F.K)
    (hσ2 : σ.trans σ = RingEquiv.refl F.K) (B : Matrix (Fin a) (Fin a) F.K) (hBu : IsUnit B.det)
    (hBh : (B.map σ)ᵀ = B) (hiso : HasIsotropic (σ : F.K →+* F.K) B 32)
    (hT : (T : Set (GL (Fin a) F.K)) = {g : GL (Fin a) F.K |
      (g : Matrix (Fin a) (Fin a) F.K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) F.K).map σ)ᵀ * B * g = B}) :
    FactorData F a T .SU (encMat hF a a (B.map σ)) := by
  obtain ⟨heven, hσeq⟩ := involution_eq hF σ hσ1 hσ2
  have hσσ : ∀ x, σ (σ x) = x := fun x => congrArg (fun e : F.K ≃+* F.K => e x) hσ2
  set J := B.map σ with hJ
  set G : ClassicalFactor := ⟨F, a, .SU, encMat hF a a J, []⟩ with hG
  have hfm : decMat F.dec a a (encMat hF a a J) = J := decMat_encMat hF a a J
  have hsig : ∀ x, G.sigma x = σ x := fun x => (hσeq x).symm
  have hherm : ∀ u v, G.herm u v = u ⬝ᵥ J *ᵥ (fun i => σ (v i)) := fun u v => by
    show u ⬝ᵥ decMat F.dec a a (encMat hF a a J) *ᵥ (fun i => G.sigma (v i)) = _
    rw [hfm]; simp only [hsig]
  have hJJ : J.map σ = B := by ext i j; simp [J, hσσ]
  have hmapv : ∀ (M : Matrix (Fin a) (Fin a) F.K) (w : Fin a → F.K),
      (fun i => σ ((M *ᵥ w) i)) = M.map σ *ᵥ fun i => σ (w i) := fun M w => by
    funext i
    exact RingHom.map_mulVec (σ : F.K →+* F.K) M w i
  have hconj : ∀ u v : Fin a → F.K,
      σ (u ⬝ᵥ J *ᵥ (fun i => σ (v i))) = (fun i => σ (u i)) ⬝ᵥ B *ᵥ v := by
    intro u v
    have h1 := RingHom.map_dotProduct (σ : F.K →+* F.K) u (J *ᵥ fun i => σ (v i))
    simp only [RingEquiv.coe_toRingHom] at h1
    rw [h1]
    have h2 : (σ ∘ (J *ᵥ fun i => σ (v i))) = B *ᵥ v := by
      have := hmapv J (fun i => σ (v i))
      simp only [hσσ, hJJ] at this
      exact this
    rw [h2]; rfl
  have hswap : ∀ v w : Fin a → F.K, v ⬝ᵥ J *ᵥ w = w ⬝ᵥ B *ᵥ v := by
    intro v w
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hBh]
  refine ⟨encMat_wf hF _ _ _, ?_, ⟨ha, ?_⟩, ?_⟩
  · refine ⟨heven, fun u v => ?_, ?_⟩
    · rw [hsig, hherm, hherm, hconj, hswap]
    · show IsUnit (decMat F.dec a a (encMat hF a a J)).det
      rw [hfm]
      have : J.det = σ B.det := by rw [RingEquiv.map_det]; rfl
      rw [this]
      exact hBu.map σ
  · obtain ⟨U, hU, hUiso⟩ := hiso
    refine ⟨U, hU, fun u hu v hv => ?_⟩
    rw [hherm]
    have h0 : σ (u ⬝ᵥ J *ᵥ (fun i => σ (v i))) = 0 := by
      rw [hconj]; exact hUiso u hu v hv
    rw [← hσσ (u ⬝ᵥ J *ᵥ (fun i => σ (v i))), h0, map_zero]
  · ext g
    have hmem : g ∈ T ↔ (g : Matrix (Fin a) (Fin a) F.K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) F.K).map σ)ᵀ * B * g = B := by
      rw [← SetLike.mem_coe, hT]; rfl
    rw [hmem]
    show (g ∈ isometryGroup G.herm ∧ g ∈ (Matrix.GeneralLinearGroup.det).ker) ↔ _
    rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one,
      and_comm]
    refine and_congr_right fun _ => ?_
    have hiso' : g ∈ isometryGroup G.herm ↔
        (g : Matrix (Fin a) (Fin a) F.K)ᵀ * J * (g : Matrix (Fin a) (Fin a) F.K).map σ = J := by
      show (∀ u v, G.herm (g.1 *ᵥ u) (g.1 *ᵥ v) = G.herm u v) ↔ _
      simp only [hherm, hmapv, dot_mulVec_mulVec']
      constructor
      · intro h
        refine mat_eq_of_dot fun u w => ?_
        have := h u (fun i => σ (w i))
        simp only [hσσ] at this
        exact this
      · intro h u v; rw [h]
    rw [hiso']
    have hinj : Function.Injective fun M : Matrix (Fin a) (Fin a) F.K => M.map σ :=
      Matrix.map_injective σ.injective
    rw [← hinj.eq_iff]
    simp only [Matrix.map_mul, transpose_map, hJJ]
    have : ((g : Matrix (Fin a) (Fin a) F.K).map σ).map σ = g := by ext i j; simp [hσσ]
    rw [this]

include hF in
/-- **Classical factors from classical matrix groups** (the bridge from
`thm:large-component`(4) to `def:explicit-classical-central-product`, `thm:large-component`, `def:explicit-classical-central-product`): if `T ≤ GL(a, K)`, `K = F_p[X]/(poly)` a valid presented field, is a classical group in
natural coordinates in the stable range (`IsClassicalMatrixGroup 64 32 T`, as in `CoordSpec`), then
there are a type, a well-formed form matrix and well-formed generators giving a valid classical
factor over `K` of natural dimension `a`, in the stable range, whose group is `T`. -/
theorem classicalFactor_exists (hT : IsClassicalMatrixGroup 64 32 T) :
    ∃ (ty : ClassicalType) (form : FMat) (gens : List FMat),
      (⟨F, a, ty, form, gens⟩ : ClassicalFactor).Valid ∧
      (⟨F, a, ty, form, gens⟩ : ClassicalFactor).Stable ∧
      (⟨F, a, ty, form, gens⟩ : ClassicalFactor).group = T := by
  obtain ⟨ha, hcases⟩ := hT
  suffices h : ∃ ty form, FactorData F a T ty form by
    obtain ⟨ty, form, hwf, hform, hst, hgrp⟩ := h
    obtain ⟨l, hlwf, hl⟩ := exists_gens hF a ty form
    refine ⟨ty, form, l, ⟨hF, hwf, hlwf, ?_, hl⟩, ?_, ?_⟩
    · cases ty <;> exact hform
    · cases ty <;> exact hst
    · rw [group_gens]; exact hgrp
  rcases hcases with h | ⟨B, hBu, hskew, hdiag, hiso, h⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, hiso, h⟩ |
    ⟨Q, hQu, hsing, h⟩
  · exact ⟨_, _, factorData_SL hF T ha h⟩
  · exact ⟨_, _, factorData_Sp hF T ha B hBu hskew hdiag hiso h⟩
  · exact ⟨_, _, factorData_SU hF T ha σ hσ1 hσ2 B hBu hBh hiso h⟩
  · exact ⟨_, _, factorData_Omega hF T ha Q hQu hsing h⟩

end GroupIso.Deg2.R2
