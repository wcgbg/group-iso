import GroupIso.W4DMisc.InterShape

/-!
# Matrices over `F_q` as matrices over `F_p`, and as permutations of vectors

For the proof of `transport:intersection` ("use the underlying prime-field
spaces"; `prelim:matrix-to-permutation`, matrix groups as permutation groups on their vectors):

* `eHom`: the restriction of scalars `Mat(n, F_q) → Mat(n f, F_p)`, `A ↦ flat ∘ A ∘ flat⁻¹`, an
  injective monoid homomorphism; `decMat_eMat`: `eMat` computes it.
* `bdGL`: `(X, Y) ↦ diag(X, Y)`, injective.
* `psi`: `(g₁, g₂) ↦` the permutation of the vectors of `F_p^{2a}` by `diag(g₁, g₂)`, injective.
* `colsP_spec`, `readQ_spec`, `wCols_spec`: reading matrices back from permutations.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg Matrix

variable {F : FieldPres} (hF : F.Valid) (n : ℕ)

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-- The `F_p`-linear map `flat ∘ A ∘ flat⁻¹`. -/
noncomputable def eLin (A : Matrix (Fin n) (Fin n) F.K) :
    (Fin (n * F.deg) → ZMod F.p) →ₗ[ZMod F.p] (Fin (n * F.deg) → ZMod F.p) :=
  (FqLA.flat hF n).toLinearMap ∘ₗ (A.mulVecLin.restrictScalars (ZMod F.p)) ∘ₗ
    (FqLA.flat hF n).symm.toLinearMap

/-- **Restriction of scalars** of matrices. -/
noncomputable def eHom : Matrix (Fin n) (Fin n) F.K →* Matrix (Fin (n * F.deg)) (Fin (n * F.deg))
    (ZMod F.p) where
  toFun A := LinearMap.toMatrix' (eLin hF n A)
  map_one' := by
    show LinearMap.toMatrix' (eLin hF n 1) = 1
    conv_rhs => rw [← LinearMap.toMatrix'_id]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext fun y => by simp [eLin])
  map_mul' A B := by
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext (fun (y : Fin (n * F.deg) → ZMod F.p) => ?_)
    simp [eLin, Matrix.mulVec_mulVec]

theorem eHom_mulVec (A : Matrix (Fin n) (Fin n) F.K) (y : Fin (n * F.deg) → ZMod F.p) :
    eHom hF n A *ᵥ y = FqLA.flat hF n (A *ᵥ (FqLA.flat hF n).symm y) := by
  show LinearMap.toMatrix' (eLin hF n A) *ᵥ y = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem eHom_injective : Function.Injective (eHom hF n) := by
  intro A B h
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  have := congrArg (fun M => M *ᵥ FqLA.flat hF n x) h
  simp only [eHom_mulVec, LinearEquiv.symm_apply_apply] at this
  simpa [Matrix.toLin'_apply] using (FqLA.flat hF n).injective this

theorem decMat_expand (A : FMat) :
    decMat (decFp F.p) (n * F.deg) (n * F.deg) (FqLA.expandMat F n n A) =
      eHom hF n (decMat F.dec n n A) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, eHom_mulVec, FqLA.decMat_expandMat_mulVec hF]

/-- Restriction of scalars on invertible matrices. -/
noncomputable def eGL : GL (Fin n) F.K →* GL (Fin (n * F.deg)) (ZMod F.p) :=
  Units.map (eHom hF n)

theorem eGL_injective : Function.Injective (eGL hF n) := fun _ _ h =>
  Units.ext (eHom_injective hF n (congrArg Units.val h))

theorem flat_symm_single (j : Fin n) :
    (FqLA.flat hF n).symm (Pi.single (finProdFinEquiv (j, ⟨0, hF.deg_pos⟩)) 1) = Pi.single j 1 := by
  funext i
  rw [FqLA.flat_symm_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single ⟨0, hF.deg_pos⟩]
    · simp
    · intro k _ hk
      rw [Pi.single_eq_of_ne (fun h => hk (by
        simpa using congrArg Prod.snd (finProdFinEquiv.injective h))), zero_smul]
    · simp
  · rw [Pi.single_eq_of_ne hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Pi.single_eq_of_ne (fun h => hij (by
      simpa using congrArg Prod.fst (finProdFinEquiv.injective h))), zero_smul]

/-! ### Block-diagonal matrices -/

section Block

variable {R : Type*} [CommRing R] {a : ℕ}

/-- `(X, Y) ↦ diag(X, Y)` on matrices. -/
noncomputable def bdM : Matrix (Fin a) (Fin a) R × Matrix (Fin a) (Fin a) R →*
    Matrix (Fin (a + a)) (Fin (a + a)) R where
  toFun x := blockSum x.1 x.2
  map_one' := blockSum_one
  map_mul' _ _ := blockSum_mul _ _ _ _

/-- `(X, Y) ↦ diag(X, Y)` on invertible matrices. -/
noncomputable def bdGL : GL (Fin a) R × GL (Fin a) R →* GL (Fin (a + a)) R :=
  (Units.map bdM).comp MulEquiv.prodUnits.symm.toMonoidHom

theorem bdGL_val (x : GL (Fin a) R × GL (Fin a) R) :
    (bdGL x : Matrix (Fin (a + a)) (Fin (a + a)) R) = blockSum x.1.val x.2.val := rfl

theorem blockSum_inj' {A A' B B' : Matrix (Fin a) (Fin a) R}
    (h : blockSum A B = blockSum A' B') : A = A' ∧ B = B' := by
  have h2 := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  obtain ⟨h1, -, -, h4⟩ := Matrix.fromBlocks_inj.1 h2
  exact ⟨h1, h4⟩

theorem bdGL_injective : Function.Injective (bdGL (R := R) (a := a)) := by
  intro x y h
  have h1 := blockSum_inj' (congrArg Units.val h : blockSum x.1.val x.2.val = _)
  exact Prod.ext (Units.ext h1.1) (Units.ext h1.2)

theorem blockSum_mulVec_castAdd (A B : Matrix (Fin a) (Fin a) R) (v : Fin (a + a) → R)
    (i : Fin a) :
    (blockSum A B *ᵥ v) (Fin.castAdd a i) = (A *ᵥ fun j => v (Fin.castAdd a j)) i := by
  simp only [blockSum, reindex_apply, mulVec, dotProduct, submatrix_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, finSumFinEquiv_apply_left]
  simp

end Block

/-! ### Permutations of the vectors of `W ⊕ W` -/

section Perm

variable (I : IntersectInst) [Fact I.field.p.Prime]
  (hb : I.field.p ^ (iA I + iA I) ≤ I.budget)

/-- **`(g₁, g₂) ↦` the permutation of the vectors of `W ⊕ W` by `diag(g₁, g₂)`.** -/
noncomputable def psi (hF : I.field.Valid) :
    GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K →*
      Equiv.Perm (Fin ((allVecs I.field.p (iA I + iA I) I.budget).length + 0)) :=
  (pairHomK hb 0).comp (MonoidHom.prod (bdGL.comp ((eGL hF I.n).prodMap (eGL hF I.n))) 1)

theorem psi_injective (hF : I.field.Valid) : Function.Injective (psi I hb hF) := by
  intro x y h
  have h1 := pairHomK_injective hb 0 h
  have h2 := bdGL_injective (congrArg Prod.fst h1)
  exact Prod.ext (eGL_injective hF I.n (congrArg Prod.fst h2))
    (eGL_injective hF I.n (congrArg Prod.snd h2))

include hb in
/-- **The columns read from a permutation of the vectors.** -/
theorem colsP_spec {perm : List ℕ} {X : GL (Fin (iA I + iA I)) (ZMod I.field.p)}
    (h : PermRep ((allVecs I.field.p (iA I + iA I) I.budget).length + 0) perm
      (pairHomK hb 0 (X, 1))) {j : ℕ} (hj : j < iA I) :
    decVec (decFp I.field.p) (iA I + iA I) ((colsP I perm).getD j []) =
      X.val *ᵥ Pi.single ⟨j, by omega⟩ 1 := by
  set L := allVecs I.field.p (iA I + iA I) I.budget with hL
  have hunit : unitV (iA I + iA I) j ∈ L := by
    rw [hL, mem_allVecs_iffK hb]
    refine ⟨by simp [unitV], fun e he => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    have hp := (Fact.out : I.field.p.Prime).one_lt
    by_cases hij : i = j
    · exact ⟨1, hp, by simp [hij]⟩
    · exact ⟨0, by omega, by simp [hij]⟩
  set t := @List.idxOf _ instBEqOfDecidableEq (unitV (iA I + iA I) j) L with ht
  have htl : t < L.length := @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hunit
  have hLt : L[t]'htl = unitV (iA I + iA I) j :=
    @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ htl
  have hvt : vecEquivK hb ⟨t, htl⟩ = Pi.single ⟨j, by omega⟩ 1 := by
    rw [vecEquivK_apply]
    simp only [Fin.getElem_fin]
    rw [hLt, decVec_unitV _ _ (by omega)]
  set t' := (vecEquivK hb).symm (X.val *ᵥ Pi.single ⟨j, by omega⟩ 1) with ht'
  have hperm : perm.getD t 0 = (t' : ℕ) := by
    have h2 := h.2 ⟨t, by simp; exact htl⟩
    rw [h2, pairHomK_apply]
    have hs : finSumFinEquiv.symm (⟨t, by simp; exact htl⟩ : Fin (L.length + 0)) =
        Sum.inl ⟨t, htl⟩ := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; rfl
    rw [hs, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.permCongr_apply,
      Equiv.symm_symm, glPermK_apply, hvt]
    rfl
  unfold colsP
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rw [← ht, hperm, List.getD_eq_getElem _ _ t'.2]
  have := vecEquivK_apply hb t'
  rw [ht', Equiv.apply_symm_apply] at this
  rw [this]
  rfl

omit [Fact I.field.p.Prime] in
/-- **Reading back a matrix over `F_q`** from expanded columns. -/
theorem readQ_spec (hF : I.field.Valid) {cs : List FVec}
    {c : Fin I.n → Fin I.n → I.field.K}
    (hc : ∀ j : Fin I.n, decVec (decFp I.field.p) (I.n * I.field.deg)
      (cs.getD (j * I.field.deg) []) = FqLA.flat hF I.n (c j)) :
    decMat I.field.dec I.n I.n (readQ I cs) = Matrix.of fun i j => c j i := by
  ext i j
  have h := congrFun (FqLA.decVec_collapse hF I.n (cs.getD (j * I.field.deg) [])) i
  rw [hc j, LinearEquiv.symm_apply_apply] at h
  simp only [decMat, readQ, Matrix.of_apply]
  rw [FqLA.getD_map_range _ _ _ i.2, FqLA.getD_map_range _ _ _ j.2]
  exact h

omit [Fact I.field.p.Prime] in
theorem finProd_zero_eq (hF : I.field.Valid) (j : Fin I.n) :
    (finProdFinEquiv (j, (⟨0, hF.deg_pos⟩ : Fin I.field.deg)) : ℕ) = j * I.field.deg := by
  simp [finProdFinEquiv_apply_val, mul_comm]

include hb in
/-- The first block of the matrix of `ψ(g₁, g₂)`, on the expanded unit vectors. -/
theorem colsP_first (hF : I.field.Valid) {perm : List ℕ} {g : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K}
    (h : PermRep ((allVecs I.field.p (iA I + iA I) I.budget).length + 0) perm (psi I hb hF g))
    (j : Fin I.n) :
    decVec (decFp I.field.p) (I.n * I.field.deg) ((colsP I perm).getD (j * I.field.deg) []) =
      FqLA.flat hF I.n ((g.1 : Matrix (Fin I.n) (Fin I.n) I.field.K) *ᵥ Pi.single j 1) := by
  have hj : j * I.field.deg < iA I := by
    have := (finProdFinEquiv (j, (⟨0, hF.deg_pos⟩ : Fin I.field.deg))).2
    rw [finProd_zero_eq I hF j] at this
    exact this
  have hc := colsP_spec I hb (X := bdGL ((eGL hF I.n).prodMap (eGL hF I.n) g)) h hj
  funext i
  have h1 : decVec (decFp I.field.p) (I.n * I.field.deg) ((colsP I perm).getD (j * I.field.deg) [])
      i = decVec (decFp I.field.p) (iA I + iA I) ((colsP I perm).getD (j * I.field.deg) [])
        (Fin.castAdd (iA I) i) := rfl
  rw [h1, hc, bdGL_val, blockSum_mulVec_castAdd]
  have h2 : (fun l : Fin (iA I) => (Pi.single (⟨j * I.field.deg, by omega⟩ : Fin (iA I + iA I))
      (1 : ZMod I.field.p) : Fin (iA I + iA I) → ZMod I.field.p) (Fin.castAdd (iA I) l)) =
      Pi.single (finProdFinEquiv (j, (⟨0, hF.deg_pos⟩ : Fin I.field.deg))) 1 := by
    funext l
    simp only [Pi.single_apply]
    congr 1
    apply propext
    rw [Fin.ext_iff, Fin.ext_iff, finProd_zero_eq I hF j]
    rfl
  rw [h2]
  show (eHom hF I.n (g.1 : Matrix _ _ _) *ᵥ _) i = _
  rw [eHom_mulVec, flat_symm_single]

end Perm

end GroupIso.W4DMisc
