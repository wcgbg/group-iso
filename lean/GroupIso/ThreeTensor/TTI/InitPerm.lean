import GroupIso.ThreeTensor.TTI.TensorIso
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# The initial call: the permutation representation of `Γ_in`

`prelim:matrix-to-permutation` (matrix groups act faithfully on their vectors) and `tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (the group encoding of
`struct:permutation-operations` for the recursion of `tensor:three-tensor`). An element
`g = (g₁, g₂, g₃)` of `Γ = GL(n₁, q) × GL(n₂, q) × GL(n₃, q)` permutes the vectors of the three
spaces `U_i = F_q^{n_i}`, listed as the vectors of `F_p^{n_i f}` (`allVecs`, `q^{n_i} ≤ budget` of
them), and the three lists are glued. The permutation `triHom g` is faithful, and its image list
`triPerm` is computed from the matrices of `g` (`permRep_triPerm`). Conversely the matrices of
`g` are read off from the images of the unit vectors (`recMat`, `decMat_recMat`).
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM Matrix
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_state allVecs_complete allVecs_iter mulVecF
  mulVecF_dec dotRow velt IsDigitVec)

/-! ### Image lists -/

/-- The permutation of the vectors of `F_p^{n f}` induced by an `n × n` matrix `G` over `F_q`,
as the list of images of the vectors of `allVecs`, numbered by position. -/
def blockPerm (F : FieldPres) (n budget : ℕ) (G : FMat) : List ℕ :=
  (allVecs F.p (n * F.deg) budget).map fun w =>
    @List.idxOf _ instBEqOfDecidableEq (mulVecF F.p (n * F.deg) (FqLA.expandMat F n n G) w)
      (allVecs F.p (n * F.deg) budget)

/-- The number of vectors of `F_p^{n f}` listed. -/
abbrev nVecs (F : FieldPres) (n budget : ℕ) : ℕ := (allVecs F.p (n * F.deg) budget).length

/-- The glued image list of a matrix triple on the three lists of vectors. -/
def triPerm (F : FieldPres) (n₁ n₂ n₃ budget : ℕ) (t : MatTriple) : List ℕ :=
  blockPerm F n₁ budget t.1 ++
    (blockPerm F n₂ budget t.2.1 ++
      (blockPerm F n₃ budget t.2.2).map (· + nVecs F n₂ budget)).map (· + nVecs F n₁ budget)

/-! ### Sums of permutations -/

theorem permRep_sum {a b : ℕ} {l₁ l₂ : List ℕ} {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin b)}
    (h₁ : PermRep a l₁ σ) (h₂ : PermRep b l₂ τ) :
    PermRep (a + b) (l₁ ++ l₂.map (· + a))
      (Equiv.permCongrHom finSumFinEquiv (Equiv.Perm.sumCongrHom _ _ (σ, τ))) := by
  refine ⟨by simp [h₁.1, h₂.1], fun t => ?_⟩
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.Perm.sumCongrHom_apply]
  by_cases ht : (t : ℕ) < a
  · have hs : finSumFinEquiv.symm t = Sum.inl ⟨t, ht⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp
    rw [hs, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd,
      List.getD_append _ _ _ _ (by rw [h₁.1]; exact ht), ← h₁.2 ⟨t, ht⟩]
  · have hs : finSumFinEquiv.symm t = Sum.inr ⟨t - a, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp; omega
    rw [hs, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd,
      List.getD_append_right _ _ _ _ (by rw [h₁.1]; omega), h₁.1,
      List.getD_eq_getElem _ _ (by simp [h₂.1]; omega), List.getElem_map,
      ← List.getD_eq_getElem _ 0, h₂.2 ⟨t - a, by omega⟩]
    omega

theorem sum_apply_left {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin a) :
    (Equiv.permCongrHom finSumFinEquiv (Equiv.Perm.sumCongrHom _ _ (σ, τ)) (Fin.castAdd b i) :
      ℕ) = σ i := by
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.Perm.sumCongrHom_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left, Fin.val_castAdd]

theorem sum_apply_right {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (j : Fin b) :
    (Equiv.permCongrHom finSumFinEquiv (Equiv.Perm.sumCongrHom _ _ (σ, τ)) (Fin.natAdd a j) :
      ℕ) = a + τ j := by
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.Perm.sumCongrHom_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Fin.val_natAdd]

theorem sum_injective {a b : ℕ} :
    Function.Injective fun x : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) =>
      Equiv.permCongrHom finSumFinEquiv (Equiv.Perm.sumCongrHom _ _ x) :=
  (Equiv.permCongrHom finSumFinEquiv).injective.comp Equiv.Perm.sumCongrHom_injective

/-! ### The action of `GL(n, q)` on the vectors -/

section Block

variable {F : FieldPres} (hF : F.Valid) {budget : ℕ}

/-- `GL(n, K)` acting on `K^n`. -/
def glAct (K : Type*) [CommRing K] (n : ℕ) : GL (Fin n) K →* Equiv.Perm (Fin n → K) where
  toFun A :=
    { toFun := fun v => A.val *ᵥ v
      invFun := fun v => (A⁻¹).val *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec] }
  map_one' := by ext v; simp
  map_mul' A B := by ext v; simp [Matrix.mulVec_mulVec]

theorem glAct_apply {K : Type*} [CommRing K] {n : ℕ} (A : GL (Fin n) K) (v : Fin n → K) :
    glAct K n A v = A.val *ᵥ v := rfl

theorem glAct_injective (K : Type*) [CommRing K] (n : ℕ) : Function.Injective (glAct K n) := by
  intro A B h
  refine Units.ext (Matrix.ext fun i j => ?_)
  have := congrFun (congrArg (fun σ : Equiv.Perm (Fin n → K) => (σ : (Fin n → K) → Fin n → K))
    h) (Pi.single j 1)
  simpa [glAct_apply, Matrix.mulVec_single] using congrFun this i

variable (n : ℕ) (hb : F.p ^ (n * F.deg) ≤ budget)

/-- The numbering of the vectors of `F_q^n` by their position in `allVecs` (through the flat
coordinates `FqLA.flat`). -/
noncomputable def vecNum : Fin (nVecs F n budget) ≃ (Fin n → F.K) :=
  have := Fact.mk hF.prime
  (Equiv.ofBijective (fun k : Fin (nVecs F n budget) =>
      decVec (decFp F.p) (n * F.deg) (allVecs F.p (n * F.deg) budget)[k]) <| by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := allVecs_complete hb y
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      exact ⟨⟨k, hk⟩, rfl⟩
    · rw [Fintype.card_fin, nVecs]
      unfold allVecs
      rw [(allVecs_iter budget hF.prime.one_lt.le _ hb).1]
      simp [ZMod.card]).trans (FqLA.flat hF n).symm.toEquiv

theorem vecNum_apply (k : Fin (nVecs F n budget)) :
    vecNum hF n hb k = (FqLA.flat hF n).symm
      (decVec (decFp F.p) (n * F.deg) (allVecs F.p (n * F.deg) budget)[k]) := rfl

/-- **The action of `GL(n, q)` on the listed vectors.** -/
noncomputable def blockHom : GL (Fin n) F.K →* Equiv.Perm (Fin (nVecs F n budget)) :=
  (Equiv.permCongrHom (vecNum hF n hb).symm).toMonoidHom.comp (glAct F.K n)

theorem blockHom_injective : Function.Injective (blockHom hF n hb) :=
  (Equiv.permCongrHom (vecNum hF n hb).symm).injective.comp (glAct_injective F.K n)

theorem vecNum_blockHom (A : GL (Fin n) F.K) (k : Fin (nVecs F n budget)) :
    vecNum hF n hb (blockHom hF n hb A k) = A.val *ᵥ vecNum hF n hb k := by
  simp [blockHom, glAct_apply]

include hF in
theorem mem_allVecs_digit {a : ℕ} {w : FVec} (hw : IsDigitVec F.p a w) (ha : F.p ^ a ≤ budget) :
    w ∈ allVecs F.p a budget :=
  ((allVecs_iter budget hF.prime.one_lt.le a ha).2 w).2 hw

include hF in
theorem mulVecF_digit' {a : ℕ} (A : FMat) (w : FVec) : IsDigitVec F.p a (mulVecF F.p a A w) := by
  have hp : max F.p 1 = F.p := max_eq_left hF.prime.one_lt.le
  refine ⟨by simp [mulVecF], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  refine ⟨_, ?_, rfl⟩
  unfold dotRow
  have key : ∀ (l : List ℕ) (init : ℕ), init < max F.p 1 →
      l.foldl (fun acc j => (acc + FpLA.entry F.p A i j * velt w j) % max F.p 1) init <
        max F.p 1 := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons j l ih => intro init _; exact ih _ (Nat.mod_lt _ (by omega))
  exact lt_of_lt_of_eq (key _ 0 (by omega)) hp

/-- **The listed action**: `blockPerm` lists `blockHom A` when the list `G` decodes to `A`. -/
theorem permRep_blockPerm {G : FMat} {A : GL (Fin n) F.K} (hA : decMat F.dec n n G = A.val) :
    PermRep (nVecs F n budget) (blockPerm F n budget G) (blockHom hF n hb A) := by
  have := Fact.mk hF.prime
  refine ⟨by simp [blockPerm, nVecs], fun t => ?_⟩
  set V := allVecs F.p (n * F.deg) budget
  have hmem : mulVecF F.p (n * F.deg) (FqLA.expandMat F n n G) V[(t : ℕ)] ∈ V :=
    mem_allVecs_digit hF (mulVecF_digit' hF _ _) hb
  set j := @List.idxOf _ instBEqOfDecidableEq
    (mulVecF F.p (n * F.deg) (FqLA.expandMat F n n G) V[(t : ℕ)]) V with hjdef
  have hj : j < V.length := @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hmem
  have hval : (blockPerm F n budget G).getD t 0 = j := by
    rw [blockPerm, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  have hjx : V[j]'hj = mulVecF F.p (n * F.deg) (FqLA.expandMat F n n G) V[(t : ℕ)] :=
    @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ hj
  rw [hval]
  have : blockHom hF n hb A t = ⟨j, hj⟩ := by
    apply (vecNum hF n hb).injective
    rw [vecNum_blockHom, vecNum_apply, vecNum_apply]
    simp only [Fin.getElem_fin]
    rw [hjx, mulVecF_dec, FqLA.decMat_expandMat_mulVec hF, LinearEquiv.symm_apply_apply, hA]
  rw [this]

end Block

/-! ### The faithful action of `Γ` -/

section Tri

variable {F : FieldPres} (hF : F.Valid) {budget n₁ n₂ n₃ : ℕ}
  (h₁ : F.p ^ (n₁ * F.deg) ≤ budget) (h₂ : F.p ^ (n₂ * F.deg) ≤ budget)
  (h₃ : F.p ^ (n₃ * F.deg) ≤ budget)

/-- The number of points of the permutation domain. -/
abbrev mTri (F : FieldPres) (n₁ n₂ n₃ budget : ℕ) : ℕ :=
  nVecs F n₁ budget + (nVecs F n₂ budget + nVecs F n₃ budget)

/-- **The action of `Γ = GL(n₁) × GL(n₂) × GL(n₃)` on the three lists of vectors.** -/
noncomputable def triHom : Gam F.K n₁ n₂ n₃ →* Equiv.Perm (Fin (mTri F n₁ n₂ n₃ budget)) :=
  (Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp ((Equiv.Perm.sumCongrHom _ _).comp
    (MonoidHom.prodMap (blockHom hF n₁ h₁) ((Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp
      ((Equiv.Perm.sumCongrHom _ _).comp
        (MonoidHom.prodMap (blockHom hF n₂ h₂) (blockHom hF n₃ h₃))))))

theorem triHom_injective : Function.Injective (triHom hF h₁ h₂ h₃) := by
  intro g g' h
  obtain ⟨e1, e23⟩ := Prod.ext_iff.1 (sum_injective h)
  obtain ⟨e2, e3⟩ := Prod.ext_iff.1 (sum_injective e23)
  exact Prod.ext (blockHom_injective hF _ _ e1)
    (Prod.ext (blockHom_injective hF _ _ e2) (blockHom_injective hF _ _ e3))

/-- **The listed action of `Γ`**: `triPerm` lists `triHom g` when the triple codes `g`. -/
theorem permRep_triPerm {t : MatTriple} {g : Gam F.K n₁ n₂ n₃}
    (h1 : decMat F.dec n₁ n₁ t.1 = g.1.val) (h2 : decMat F.dec n₂ n₂ t.2.1 = g.2.1.val)
    (h3 : decMat F.dec n₃ n₃ t.2.2 = g.2.2.val) :
    PermRep (mTri F n₁ n₂ n₃ budget) (triPerm F n₁ n₂ n₃ budget t) (triHom hF h₁ h₂ h₃ g) :=
  permRep_sum (permRep_blockPerm hF n₁ h₁ h1)
    (permRep_sum (permRep_blockPerm hF n₂ h₂ h2) (permRep_blockPerm hF n₃ h₃ h3))

theorem triHom_apply₁ (g : Gam F.K n₁ n₂ n₃) (k : Fin (nVecs F n₁ budget)) :
    (triHom hF h₁ h₂ h₃ g (Fin.castAdd _ k) : ℕ) = blockHom hF n₁ h₁ g.1 k :=
  sum_apply_left _ _ k

theorem triHom_apply₂ (g : Gam F.K n₁ n₂ n₃) (k : Fin (nVecs F n₂ budget)) :
    (triHom hF h₁ h₂ h₃ g (Fin.natAdd _ (Fin.castAdd _ k)) : ℕ) =
      nVecs F n₁ budget + blockHom hF n₂ h₂ g.2.1 k := by
  rw [triHom, MonoidHom.comp_apply, MonoidHom.comp_apply]
  erw [sum_apply_right]
  simp

theorem triHom_apply₃ (g : Gam F.K n₁ n₂ n₃) (k : Fin (nVecs F n₃ budget)) :
    (triHom hF h₁ h₂ h₃ g (Fin.natAdd _ (Fin.natAdd _ k)) : ℕ) =
      nVecs F n₁ budget + (nVecs F n₂ budget + blockHom hF n₃ h₃ g.2.2 k) := by
  rw [triHom, MonoidHom.comp_apply, MonoidHom.comp_apply]
  erw [sum_apply_right]
  simp

end Tri

/-! ### Reading the matrices off a permutation -/

/-- The coefficient list of the unit vector `e_c` of `F_q^n`. -/
def unitQ (f n c : ℕ) : FVec := (List.range n).map fun r => if r = c then oneE f else zeroE f

/-- The position in `allVecs` of the unit vector `e_c` of `F_q^n`. -/
def unitIdx (F : FieldPres) (n budget c : ℕ) : ℕ :=
  @List.idxOf _ instBEqOfDecidableEq (FqLA.expandVec F n (unitQ F.deg n c))
    (allVecs F.p (n * F.deg) budget)

/-- The `n × n` matrix over `F_q` whose column `c` is the vector at the image of `e_c`, for the
block of `n` listed vectors at offset `off` of the permutation list `l`. -/
def recMat (F : FieldPres) (n budget off : ℕ) (l : List ℕ) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c =>
    (FqLA.collapse F n ((allVecs F.p (n * F.deg) budget).getD
      (l.getD (off + unitIdx F n budget c) 0 - off) [])).getD r []

/-- The matrix triple read off a permutation list of the three blocks. -/
def recTriple (F : FieldPres) (n₁ n₂ n₃ budget : ℕ) (l : List ℕ) : MatTriple :=
  (recMat F n₁ budget 0 l, recMat F n₂ budget (nVecs F n₁ budget) l,
    recMat F n₃ budget (nVecs F n₁ budget + nVecs F n₂ budget) l)

section Rec

variable {F : FieldPres} (hF : F.Valid) {budget : ℕ}

theorem decVec_unitQ (n c : ℕ) (hc : c < n) :
    decVec F.dec n (unitQ F.deg n c) = Pi.single (⟨c, hc⟩ : Fin n) 1 := by
  funext r
  simp only [decVec, unitQ, FqLA.getD_map_range _ _ _ r.2]
  by_cases h : (r : ℕ) = c
  · have : r = ⟨c, hc⟩ := Fin.ext h
    subst this
    simp [dec_oneE]
  · have : r ≠ ⟨c, hc⟩ := fun e => h (congrArg Fin.val e)
    simp [h, this, dec_zeroE]

include hF in
theorem digit_expandVec (n : ℕ) (v : FVec) : IsDigitVec F.p (n * F.deg) (FqLA.expandVec F n v) := by
  refine ⟨by simp [FqLA.expandVec], fun e he => ?_⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 he
  refine ⟨_, ?_, rfl⟩
  by_cases hs : s % F.deg < (FqLA.red F (v.getD (s / F.deg) [])).length
  · rw [List.getD_eq_getElem _ _ hs]
    exact FqLA.lt_of_mem_red hF (List.getElem_mem hs)
  · rw [List.getD_eq_default _ _ (not_lt.1 hs)]; exact hF.prime.pos

variable (n : ℕ) (hb : F.p ^ (n * F.deg) ≤ budget)

include hF hb in
theorem unitIdx_lt (c : ℕ) : unitIdx F n budget c < nVecs F n budget :=
  @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _
    (mem_allVecs_digit hF (digit_expandVec hF n _) hb)

theorem vecNum_unitIdx (c : ℕ) (hc : c < n) :
    vecNum hF n hb ⟨unitIdx F n budget c, unitIdx_lt hF n hb c⟩ = Pi.single ⟨c, hc⟩ 1 := by
  rw [vecNum_apply]
  have hx : (allVecs F.p (n * F.deg) budget)[unitIdx F n budget c]'(unitIdx_lt hF n hb c) =
      FqLA.expandVec F n (unitQ F.deg n c) :=
    @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ _
  simp only [Fin.getElem_fin]
  rw [hx, FqLA.decVec_expandVec hF, LinearEquiv.symm_apply_apply, decVec_unitQ n c hc]

/-- **The matrix read off a permutation.** If the list `l` lists, at the offset `off`, the action
of `A` on the block of vectors, then `recMat` decodes to `A`. -/
theorem decMat_recMat {off : ℕ} {l : List ℕ} {A : GL (Fin n) F.K}
    (hl : ∀ k : Fin (nVecs F n budget), l.getD (off + k) 0 = off + (blockHom hF n hb A k : ℕ)) :
    decMat F.dec n n (recMat F n budget off l) = A.val := by
  ext r c
  set k : Fin (nVecs F n budget) := ⟨unitIdx F n budget c, unitIdx_lt hF n hb c⟩
  have hk := hl k
  simp only [decMat, recMat, FqLA.getD_map_range _ _ _ r.2, FqLA.getD_map_range _ _ _ c.2]
  change F.dec ((FqLA.collapse F n ((allVecs F.p (n * F.deg) budget).getD
    (l.getD (off + (k : ℕ)) 0 - off) [])).getD r []) = _
  rw [hk, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (blockHom hF n hb A k).2]
  have e := congrFun (FqLA.decVec_collapse hF n
    ((allVecs F.p (n * F.deg) budget)[(blockHom hF n hb A k : ℕ)])) r
  simp only [decVec] at e
  have hv : (FqLA.flat hF n).symm (decVec (decFp F.p) (n * F.deg)
      ((allVecs F.p (n * F.deg) budget)[(blockHom hF n hb A k : ℕ)])) =
      vecNum hF n hb (blockHom hF n hb A k) := by
    rw [vecNum_apply]; rfl
  rw [e, hv, vecNum_blockHom, vecNum_unitIdx hF n hb c c.2, Matrix.mulVec_single]
  simp

end Rec

section RecTri

variable {F : FieldPres} (hF : F.Valid) {budget n₁ n₂ n₃ : ℕ}
  (h₁ : F.p ^ (n₁ * F.deg) ≤ budget) (h₂ : F.p ^ (n₂ * F.deg) ≤ budget)
  (h₃ : F.p ^ (n₃ * F.deg) ≤ budget)

/-- **The matrix triple read off a permutation list of `triHom g` decodes to `g`.** -/
theorem decMat_recTriple {l : List ℕ} {g : Gam F.K n₁ n₂ n₃}
    (hl : PermRep (mTri F n₁ n₂ n₃ budget) l (triHom hF h₁ h₂ h₃ g)) :
    decMat F.dec n₁ n₁ (recTriple F n₁ n₂ n₃ budget l).1 = g.1.val ∧
    decMat F.dec n₂ n₂ (recTriple F n₁ n₂ n₃ budget l).2.1 = g.2.1.val ∧
    decMat F.dec n₃ n₃ (recTriple F n₁ n₂ n₃ budget l).2.2 = g.2.2.val := by
  refine ⟨decMat_recMat hF n₁ h₁ fun k => ?_, decMat_recMat hF n₂ h₂ fun k => ?_,
    decMat_recMat hF n₃ h₃ fun k => ?_⟩
  · have := hl.2 (Fin.castAdd _ k)
    rw [triHom_apply₁] at this
    simpa using this
  · have := hl.2 (Fin.natAdd _ (Fin.castAdd _ k))
    rw [triHom_apply₂] at this
    simpa using this
  · have := hl.2 (Fin.natAdd _ (Fin.natAdd _ k))
    rw [triHom_apply₃] at this
    simp only [Fin.val_natAdd] at this
    rw [show nVecs F n₁ budget + nVecs F n₂ budget + (k : ℕ) =
      nVecs F n₁ budget + (nVecs F n₂ budget + k) by omega, this]
    omega

end RecTri

end GroupIso.ThreeTensor.TTI
