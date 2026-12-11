import GroupIso.Deg2.R4b.W5Inst
import GroupIso.Deg2.R4b.MatsDefs

/-!
# Step L2: the classical instance from the recognition is correct

`quadratic:step-classical` (Step L2 of `quadratic:completion`) and `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`). Not a numbered environment.

`instMats_buildOut`: for a classical core call `φ` with two positions and a correct output `o` of
the recognition (`RecSpec`), `buildOut φ o` meets the specification `InstMats` of
`GroupIso.Deg2.W3R4.classical_instance_mats`:

* the coordinate change `T` is injective, maps `N, P, x, y` to those of the instance, and
  intertwines the actions (`Tm_intertwine`, from the change of basis `R1.tInvOf` and the
  splitting of `Deg2/R4b/W5Split.lean`);
* the group of the instance is the image of the cover `∏ G_i`, faithful, with the factor
  generators in order (`exists_piI`); the argument spaces are the labelled natural and dual
  modules in the listed coordinates;
* the remaining conditions of validity (`W4R4.ClassicalPre`) are those of the recognition.
-/

namespace GroupIso.W5R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.Deg2.W4Eval GroupIso.GroupIsoSec.CohomAlg Matrix

variable {R : RootPar} {φ : CallSt} {o : RecOut}

/-! ### The pieces -/

section Pieces

theorem szs_pzOf (i : ℕ) : szs (pzOf φ o) i =
    if kindOf φ i = 0 then pieceSizes o i else List.replicate (φ.1.d i) 1 := by
  unfold szs pzOf pieceSizes
  split_ifs <;> simp

theorem pzOK_pzOf (hs : RecSpec R φ o) {i : ℕ} (hi : i < nmod φ) :
    PzOK (pz := pzOf φ o) (d := φ.1.d) (ldimOf o) i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [szs_pzOf]
    split_ifs with h
    · exact hs.bl_sum i hi h
    · simp
  · intro t ht a ha
    unfold pzOf at ht ha ⊢
    split_ifs at ht ha ⊢ with h
    · rw [List.getD_eq_getElem _ _ ht] at ha ⊢
      simp only [List.getElem_map, Option.some.injEq] at ha ⊢
      rw [← ha]
    · rw [List.getD_eq_getElem _ _ ht] at ha
      simp at ha
  · intro t ht ha
    unfold pzOf at ht ha ⊢
    split_ifs at ht ha ⊢ with h
    · rw [List.getD_eq_getElem _ _ ht] at ha
      simp at ha
    · rw [List.getD_eq_getElem _ _ ht]; simp

end Pieces

/-! ### The shape and the dimension -/

section Shape

theorem shape_len (hf : Pre φ R) (hr : R.r = 2) : ∀ c ∈ φ.1.shape, c.length ≤ 2 := by
  intro c hc
  have := (TensorShape.length_le_degree hc).trans hf.valid.degree
  rwa [hr] at this

theorem shape_idx (hf : Pre φ R) : ∀ c ∈ φ.1.shape, ∀ f ∈ c, f.idx < nmod φ :=
  fun c hc f hfc => hf.valid.factors c hc f hfc

theorem shape_pz (hf : Pre φ R) (hs : RecSpec R φ o) :
    ∀ c ∈ φ.1.shape, ∀ f ∈ c, PzOK (pz := pzOf φ o) (d := φ.1.d) (ldimOf o) f.idx :=
  fun c hc f hfc => pzOK_pzOf hs (shape_idx hf c hc f hfc)

theorem instQ_d : (instQ φ o).d = ldimOf o := rfl

/-- **The expanded tensor module has the dimension of `Z`.** -/
theorem instQ_D (hf : Pre φ R) (hr : R.r = 2) (hs : RecSpec R φ o) :
    (instQ φ o).D = φ.1.D :=
  shapeDim_expS (shape_len hf hr) (shape_pz hf hs)

theorem srcS_lt' (hf : Pre φ R) (hr : R.r = 2) (hs : RecSpec R φ o) {k : ℕ} (hk : k < φ.1.D) :
    srcS (pzOf φ o) φ.1.d φ.1.shape k < φ.1.D :=
  srcS_lt (shape_len hf hr) (shape_pz hf hs) hk

/-- The source map, as a bijection of the coordinates. -/
noncomputable def sigE (hf : Pre φ R) (hr : R.r = 2) (hs : RecSpec R φ o) :
    Fin (instQ φ o).D ≃ Fin φ.1.D :=
  Equiv.ofBijective (fun k => ⟨srcS (pzOf φ o) φ.1.d φ.1.shape k,
      srcS_lt' hf hr hs (lt_of_lt_of_eq k.2 (instQ_D hf hr hs))⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun k l hkl => ?_, by simp [instQ_D hf hr hs]⟩
    have hk := lt_of_lt_of_eq k.2 (instQ_D hf hr hs)
    have hl := lt_of_lt_of_eq l.2 (instQ_D hf hr hs)
    exact Fin.ext (srcS_inj (shape_len hf hr) (shape_pz hf hs) hk hl (congrArg Fin.val hkl)))

theorem sigE_apply (hf : Pre φ R) (hr : R.r = 2) (hs : RecSpec R φ o) (k : Fin (instQ φ o).D) :
    (sigE hf hr hs k : ℕ) = srcS (pzOf φ o) φ.1.d φ.1.shape k := rfl

end Shape

/-! ### The change of basis -/

section Basis

theorem invOK_adOf (hf : Pre φ R) (hs : RecSpec R φ o) : InvOK R φ (adOf φ o) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : φ.1.field.p = R.p := by rw [hf.field]; rfl
  refine ⟨fun i => ?_⟩
  by_cases hi : i < nmod φ
  · have hget : (adOf φ o).getD i ([], [], []) = if kindOf φ i = 0 then
        (o.Einv.getD i [], o.E.getD i [], []) else
        (FpA.idMatP φ.1.field.p (φ.1.d i), FpA.idMatP φ.1.field.p (φ.1.d i), []) := by
      unfold adOf
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    unfold R1.bMat R1.biMat
    rw [hget]
    split_ifs with h
    · exact mul_eq_one_comm.1 (hs.E_inv i hi h)
    · simp only [hp]
      rw [FpA.decMat_idMatP, Matrix.one_mul]
  · have h0 : φ.1.d i = 0 := by
      rw [QTMTInst.d]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    exact matrix_subsingleton' h0 _ _

theorem biMat_adOf (hf : Pre φ R) {i : ℕ} (hi : i < nmod φ) :
    R1.biMat R φ (adOf φ o) i = if kindOf φ i = 0 then
      decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.E.getD i []) else 1 := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : φ.1.field.p = R.p := by rw [hf.field]; rfl
  have hget : (adOf φ o).getD i ([], [], []) = if kindOf φ i = 0 then
      (o.Einv.getD i [], o.E.getD i [], []) else
      (FpA.idMatP φ.1.field.p (φ.1.d i), FpA.idMatP φ.1.field.p (φ.1.d i), []) := by
    unfold adOf
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  unfold R1.biMat
  rw [hget]
  split_ifs
  · rfl
  · simp only [hp]; exact FpA.decMat_idMatP _

theorem bMat_adOf (hf : Pre φ R) {i : ℕ} (hi : i < nmod φ) :
    R1.bMat R φ (adOf φ o) i = if kindOf φ i = 0 then
      decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.Einv.getD i []) else 1 := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : φ.1.field.p = R.p := by rw [hf.field]; rfl
  have hget : (adOf φ o).getD i ([], [], []) = if kindOf φ i = 0 then
      (o.Einv.getD i [], o.E.getD i [], []) else
      (FpA.idMatP φ.1.field.p (φ.1.d i), FpA.idMatP φ.1.field.p (φ.1.d i), []) := by
    unfold adOf
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  unfold R1.bMat
  rw [hget]
  split_ifs
  · rfl
  · simp only [hp]; exact FpA.decMat_idMatP _

/-- The decoded change of basis on the tensor module. -/
theorem dec_T0 (hf : Pre φ R) (hs : RecSpec R φ o) :
    decMat (decFp R.p) φ.1.D φ.1.D (T0 φ o) = R1.tInvM R φ (adOf φ o) :=
  dec_tInvOfI hf (invOK_adOf hf hs)

/-- **The decoded coordinate change**: the rows of the change of basis, permuted by the source
map. -/
theorem dec_Tm (hf : Pre φ R) (hr : R.r = 2) (hs : RecSpec R φ o) :
    decMat (decFp R.p) (instQ φ o).D φ.1.D (Tm φ o) =
      (R1.tInvM R φ (adOf φ o)).submatrix (sigE hf hr hs) id := by
  rw [← dec_T0 hf hs]
  ext i j
  have hi := lt_of_lt_of_eq i.2 (instQ_D hf hr hs)
  have hx : φ.1.x.length = φ.1.D := R1.x_length hf
  have hrow : (Tm φ o).getD i [] = (T0 φ o).getD (srcS (pzOf φ o) φ.1.d φ.1.shape i) [] := by
    unfold Tm srcL
    rw [List.getD_eq_getElem _ _ (by simp [hx]; exact hi)]
    simp only [List.getElem_map, List.getElem_range]
    rw [srcSF_eq (shape_len hf hr)]
  simp only [decMat, Matrix.submatrix_apply, id]
  rw [hrow]
  rfl

end Basis

/-! ### Block-diagonal matrices -/

section BlockLemmas

variable {K : Type*} [CommRing K]

theorem blockDiag_transpose {sz : List ℕ} {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {B : ℕ → ℕ → ℕ → K} (h : BlockDiagMV sz A B) :
    BlockDiagMV sz Aᵀ (fun t u v => B t v u) := by
  intro t ht t' ht' u hu v hv
  have e : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (i j : ℕ), mv Mᵀ i j = mv M j i := by
    intro m M i j
    unfold mv
    by_cases hij : i < m ∧ j < m
    · rw [dite_eq_left hij, dite_eq_left ⟨hij.2, hij.1⟩]; rfl
    · rw [dite_eq_right hij, dite_eq_right (fun h => hij ⟨h.2, h.1⟩)]
  rw [e, h t' ht' t ht v hv u hu]
  by_cases htt : t = t'
  · subst htt; simp
  · rw [ite_eq_right (Ne.symm htt), ite_eq_right htt]

theorem blockDiag_one_rep (n : ℕ) :
    BlockDiagMV (List.replicate n 1) (1 : Matrix (Fin n) (Fin n) K)
      (fun _ u v => mv (1 : Matrix (Fin 1) (Fin 1) K) u v) := by
  intro t ht t' ht' u hu v hv
  simp only [List.length_replicate] at ht ht'
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_replicate] at hu
  rw [List.getD_eq_getElem _ _ (by simpa using ht'), List.getElem_replicate] at hv
  obtain rfl : u = 0 := by omega
  obtain rfl : v = 0 := by omega
  have ho : ∀ s, s ≤ n → offs (List.replicate n 1) s = s := by
    intro s hs
    unfold offs
    rw [List.take_replicate, List.sum_replicate, smul_eq_mul, Nat.mul_one, min_eq_left hs]
  rw [ho t ht.le, ho t' ht'.le, Nat.add_zero, Nat.add_zero, Deg2.W3Eval.mv_one' ht ht']
  show _ = if t = t' then mv (1 : Matrix (Fin 1) (Fin 1) K) 0 0 else 0
  rw [mv_one_one]
  simp

/-- Over `F_p`, Frobenius twists of matrices are trivial. -/
theorem map_pow_zmod {q : ℕ} [Fact q.Prime] {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod q)) (t : ℕ) :
    M.map (· ^ (q ^ t)) = M := by
  ext i j
  simp [ZMod.pow_card_pow]

theorem factorMat_zmod {q : ℕ} [Fact q.Prime] {d : ℕ → ℕ}
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod q)) (f : Factor) :
    factorMat q d M f = if f.dual then ((M f.idx)⁻¹)ᵀ else M f.idx := by
  unfold factorMat
  simp only [map_pow_zmod]

end BlockLemmas

/-! ### The coordinate change intertwines the actions -/

section Intertwine

theorem actFam_aux {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    {y : ActTgt R φ} (hy : y ∈ (actImage φ R ρ).range) {i : ℕ} (hk : kindOf φ i ≠ 0) :
    actFam R φ y i = 1 := by
  obtain ⟨g, rfl⟩ := hy
  unfold actFam
  split_ifs with hi
  · simp [actImage, hk]
  · rfl

variable (hf : Pre φ R) (hr : R.r = 2) (hs : RecSpec R φ o)
include hf hr hs

/-- **The coordinate change intertwines the actions** (`transport:quadratic-terminal`): if `h` acts on
the factor modules as `π(x)`, an element of the classical product, and the representations of the
instance send `gI` to the label matrices `λ_a(x)`, then `L_I(gI) T = T L(h)`. -/
theorem Tm_intertwine
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    (π : o.cp.Cover →* ActTgt R φ) (hπ : π.range = (actImage φ R ρ).range)
    (lam : (a : ℕ) → o.cp.Cover →* Matrix (Fin (ldimOf o a)) (Fin (ldimOf o a)) (ZMod R.p))
    (hblk : ∀ i < nmod φ, kindOf φ i = 0 → ∀ x : o.cp.Cover,
      BlockDiagMV (pieceSizes o i)
        (decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.E.getD i []) * actFam R φ (π x) i *
          decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.Einv.getD i []))
        (fun t u v => mv (lam ((o.bl.getD i []).getD t 0) x) u v))
    (ρI : (a : ℕ) → (instQ φ o).H →* Matrix (Fin (ldimOf o a)) (Fin (ldimOf o a)) (ZMod R.p))
    (gI : (instQ φ o).H) (x : o.cp.Cover) (hgI : ∀ a, ρI a gI = lam a x)
    (h : φ.1.H) (hh : fullImage R φ ρ h = π x) :
    (instQ φ o).L ρI gI * decMat (decFp R.p) (instQ φ o).D φ.1.D (Tm φ o) =
      decMat (decFp R.p) (instQ φ o).D φ.1.D (Tm φ o) * φ.1.L ρ h := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : φ.1.field.p = R.p := by rw [hf.field]; rfl
  have had := invOK_adOf hf hs
  set M1 : (i : ℕ) → Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p) :=
    fun i => R1.biMat R φ (adOf φ o) i * ρ i h * R1.bMat R φ (adOf φ o) i with hM1
  -- the action of `h` on the factor modules
  have hρ : ∀ i, ρ i h = actFam R φ (π x) i := fun i => by
    rw [← hh, actFam_fullImage]
  have hρinv : ∀ i, ρ i h⁻¹ = actFam R φ (π x⁻¹) i := fun i => by
    have e := congrFun (actFam_fullImage ρ h⁻¹) i
    rw [← e, map_inv (fullImage R φ ρ), hh, ← map_inv π]
  have hmem : ∀ y, π y ∈ (actImage φ R ρ).range := fun y => hπ ▸ ⟨y, rfl⟩
  -- the matrices of the pieces
  have hblock : ∀ c ∈ φ.1.shape, ∀ f ∈ c,
      BDf (pzOf φ o) φ.1.d R.p M1 (fun a => ρI a gI) f := by
    intro c hc f hfc
    have hi := shape_idx hf c hc f hfc
    have hpz := shape_pz hf hs c hc f hfc
    rw [BDf, factorMat_zmod]
    by_cases hk : kindOf φ f.idx = 0
    · -- an active module
      have hM : M1 f.idx = decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.E.getD f.idx []) *
          actFam R φ (π x) f.idx *
            decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.Einv.getD f.idx []) := by
        simp only [hM1, biMat_adOf hf hi, bMat_adOf hf hi, hk, ↓reduceIte, hρ]
      have hszs : szs (pzOf φ o) f.idx = pieceSizes o f.idx := by rw [szs_pzOf, ite_eq_left hk]
      have hpc : ∀ t < (pzOf φ o f.idx).length,
          pcF (pzOf φ o) f t = [⟨(o.bl.getD f.idx []).getD t 0, f.dual, 0⟩] := by
        intro t ht
        unfold pcF
        unfold pzOf at ht ⊢
        rw [ite_eq_left hk] at ht ⊢
        have ht' : t < (o.bl.getD f.idx []).length := by simpa using ht
        rw [List.getD_eq_getElem _ _ ht, List.getElem_map,
          List.getD_eq_getElem (o.bl.getD f.idx []) 0 ht']
      have hcm : ∀ t < (pzOf φ o f.idx).length, ∀ u v, mv (compMat R.p (ldimOf o)
          (fun a => ρI a gI) (pcF (pzOf φ o) f t)) u v =
            mv (if f.dual then ((lam ((o.bl.getD f.idx []).getD t 0) x)⁻¹)ᵀ
              else lam ((o.bl.getD f.idx []).getD t 0) x) u v := by
        intro t ht u v
        rw [hpc t ht]
        show mv (kron (factorMat R.p (ldimOf o) (fun a => ρI a gI) _)
          (1 : Matrix (Fin 1) (Fin 1) (ZMod R.p))) u v = _
        rw [mv_kron_one_right, factorMat_zmod, hgI]
      have hlen : (pzOf φ o f.idx).length = (pieceSizes o f.idx).length := by
        rw [← hszs, length_szs]
      cases hd : f.dual
      · simp only [Bool.false_eq_true, ite_false]
        intro t ht t' ht' u hu v hv
        rw [hszs] at ht ht' hu hv ⊢
        dsimp only
        rw [hM, hblk f.idx hi hk x t ht t' ht' u hu v hv]
        by_cases htt : t = t'
        · subst htt
          rw [ite_eq_left rfl, ite_eq_left rfl, hcm t (by rw [hlen]; exact ht), hd]
          rfl
        · rw [ite_eq_right htt, ite_eq_right htt]
      · simp only [ite_true]
        -- the inverse is the action of `x⁻¹`
        have hinv : (M1 f.idx)⁻¹ =
            decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.E.getD f.idx []) *
              actFam R φ (π x⁻¹) f.idx *
                decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.Einv.getD f.idx []) := by
          refine Matrix.inv_eq_right_inv ?_
          rw [hM]
          have h1 : decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.Einv.getD f.idx []) *
              decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.E.getD f.idx []) = 1 :=
            mul_eq_one_comm.1 (hs.E_inv f.idx hi hk)
          have h2 : actFam R φ (π x) f.idx * actFam R φ (π x⁻¹) f.idx = 1 := by
            rw [← hρ, ← hρinv, ← map_mul, mul_inv_cancel, map_one]
          calc _ = decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.E.getD f.idx []) *
                actFam R φ (π x) f.idx *
                (decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.Einv.getD f.idx []) *
                  decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.E.getD f.idx [])) *
                actFam R φ (π x⁻¹) f.idx *
                  decMat (decFp R.p) (φ.1.d f.idx) (φ.1.d f.idx) (o.Einv.getD f.idx []) := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [h1, Matrix.mul_one, Matrix.mul_assoc _ (actFam R φ (π x) f.idx), h2,
                  Matrix.mul_one, hs.E_inv f.idx hi hk]
        have hlinv : ∀ a, (lam a x)⁻¹ = lam a x⁻¹ := fun a =>
          Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])
        intro t ht t' ht' u hu v hv
        rw [hszs] at ht ht' hu hv ⊢
        have hT := blockDiag_transpose (hinv ▸ hblk f.idx hi hk x⁻¹ :
          BlockDiagMV (pieceSizes o f.idx) (M1 f.idx)⁻¹ _)
        dsimp only
        rw [hT t ht t' ht' u hu v hv]
        by_cases htt : t = t'
        · subst htt
          rw [ite_eq_left rfl, ite_eq_left rfl, hcm t (by rw [hlen]; exact ht), hd,
            ite_eq_left rfl, hlinv]
          dsimp only
          unfold mv
          by_cases huv : u < ldimOf o ((o.bl.getD f.idx []).getD t 0) ∧
              v < ldimOf o ((o.bl.getD f.idx []).getD t 0)
          · rw [dite_eq_left huv, dite_eq_left ⟨huv.2, huv.1⟩]; rfl
          · rw [dite_eq_right huv, dite_eq_right (fun h => huv ⟨h.2, h.1⟩)]
        · rw [ite_eq_right htt, ite_eq_right htt]
    · -- an auxiliary module, acted on trivially
      have hM : M1 f.idx = 1 := by
        simp only [hM1, biMat_adOf hf hi, bMat_adOf hf hi, hk, ↓reduceIte, Matrix.one_mul,
          Matrix.mul_one, hρ]
        exact actFam_aux (hmem x) hk
      have hszs : szs (pzOf φ o) f.idx = List.replicate (φ.1.d f.idx) 1 := by
        rw [szs_pzOf, ite_eq_right hk]
      have hpc : ∀ t, pcF (pzOf φ o) f t = [] := by
        intro t
        unfold pcF pzOf
        rw [ite_eq_right hk]
        by_cases ht : t < φ.1.d f.idx
        · rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_replicate]
        · rw [List.getD_eq_default _ _ (by simpa using ht)]
      rw [hM, hszs]
      simp only [inv_one, Matrix.transpose_one, ite_self]
      intro t ht t' ht' u hu v hv
      have key := blockDiag_one_rep (K := ZMod R.p) (φ.1.d f.idx) t ht t' ht' u hu v hv
      dsimp only at key ⊢
      rw [hpc t]
      exact key
  -- the entries of the expanded matrix
  obtain ⟨L1, hL1def⟩ : ∃ L1 : Matrix (Fin φ.1.D) (Fin φ.1.D) (ZMod R.p),
      L1 = shapeMat R.p φ.1.d M1 φ.1.shape := ⟨_, rfl⟩
  have hL1 : (instQ φ o).L ρI gI = L1.submatrix (sigE hf hr hs) (sigE hf hr hs) := by
    have e1 : (instQ φ o).L ρI gI = shapeMat R.p (ldimOf o) (fun a => ρI a gI)
        (expS (pzOf φ o) φ.1.shape) := by
      show shapeMat φ.1.field.p _ _ _ = _; rw [hp]; rfl
    ext k l
    have e := mv_expS (p := R.p) (pz := pzOf φ o) M1 (fun a => ρI a gI) (shape_len hf hr)
      (fun c hc f hfc => ⟨shape_pz hf hs c hc f hfc, hblock c hc f hfc⟩)
      (lt_of_lt_of_eq k.2 (instQ_D hf hr hs)) (lt_of_lt_of_eq l.2 (instQ_D hf hr hs))
    rw [e1, Matrix.submatrix_apply, hL1def]
    refine (mv_fin _ _ _).symm.trans (e.trans ?_)
    rw [← sigE_apply hf hr hs k, ← sigE_apply hf hr hs l]
    exact mv_fin _ _ _
  -- the change of basis intertwines `L(h)` and the conjugated matrices
  have hconj : L1 * R1.tInvM R φ (adOf φ o) = R1.tInvM R φ (adOf φ o) * φ.1.L ρ h := by
    have h3 : (fun i => M1 i * R1.biMat R φ (adOf φ o) i) =
        (fun i => R1.biMat R φ (adOf φ o) i * ρ i h) := by
      funext i
      simp only [hM1, Matrix.mul_assoc, had.inv i, Matrix.mul_one]
    have h1 := shapeMat_mul (p := R.p) (d := φ.1.d) M1 (R1.biMat R φ (adOf φ o)) φ.1.shape
    have h2 := shapeMat_mul (p := R.p) (d := φ.1.d) (R1.biMat R φ (adOf φ o)) (fun i => ρ i h)
      φ.1.shape
    rw [h3] at h1
    rw [hL1def]
    have e2 : φ.1.L ρ h = shapeMat R.p φ.1.d (fun i => ρ i h) φ.1.shape := by
      show shapeMat φ.1.field.p _ _ _ = _; rw [hp]
    rw [e2]
    exact h1.symm.trans h2
  rw [dec_Tm hf hr hs, hL1, Matrix.submatrix_mul_equiv, hconj,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]

end Intertwine

end GroupIso.W5R4
