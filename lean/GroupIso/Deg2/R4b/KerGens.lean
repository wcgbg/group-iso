import GroupIso.Deg2.R4b.PairAct
import GroupIso.Deg2.Alg2.FibCall

/-!
# The kernel of the action on the factor modules

`quadratic:step-kernel` (Step L1 of `quadratic:completion`), `rewrite:step-local` (R4(b)) and `prelim:permutation-model`
(`struct:permutation-operations`). The kernel `K` of the joint action of the group `H` of a call
on its factor modules `V_0, …, V_{s-1}` is computed as a pointwise stabilizer: `H` acts faithfully
on `F_p^a ⊔ Ω`, `a = Σ dim V_i`, by the block-diagonal matrix of `h` on `V_0 ⊕ ⋯ ⊕ V_{s-1}` on the
vectors and by `h` on the points (degree `p^a + m ≤ budget + m`), and `K` is the pointwise
stabilizer of the vectors (`Cited.sims71_pointwiseStabilizer`), read on `Ω`.

* `sumShape s`: the direct sum `V_0 ⊕ ⋯ ⊕ V_{s-1}` as a tensor shape; its matrix is block
  diagonal, and it is `1` exactly when every factor matrix is `1` (`shapeMat_sumShape_eq_one`).
* `jointGens I`: the generators of `H` acting on `F_p^a ⊔ Ω` (`jointGens_rep`).
* `kerGens pws I`: generators of `K`; `kerGens_spec`.
-/

namespace GroupIso.Deg2.R4b

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  Matrix Turing.MultiTapeTM

/-! ### Definitions -/

/-- The direct sum of the first `s` factor modules, as a tensor shape. -/
def sumShape (s : ℕ) : TensorShape := (List.range s).map fun i => [⟨i, false, 0⟩]

/-- `sumShape` in tuple form. -/
def sumShapeT (s : ℕ) : List (List (ℕ × Bool × ℕ)) := (List.range s).map fun i => [(i, false, 0)]

theorem shapeT_sumShape (s : ℕ) : shapeT (sumShape s) = sumShapeT s := by
  simp [shapeT, sumShape, sumShapeT, toT]

/-- The sum of a list, as the length of a flattened list. -/
def dimSum (ds : List ℕ) : ℕ := (ds.flatMap List.range).length

theorem dimSum_eq (ds : List ℕ) : dimSum ds = ds.sum := by
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    rw [dimSum, List.flatMap_cons, List.length_append, List.length_range, List.sum_cons, ← ih]
    rfl

/-- The listed data of the generator `j`: its factor matrices and their inverses. -/
def genData (I : QTMTInst) (j : ℕ) : QData := (qGenData I).getD j ([], [], [])

/-- The matrix of the generator `j` on the direct sum of the factor modules. -/
def bdGen (I : QTMTInst) (j : ℕ) : FMat :=
  tensorMatP I.field.p (dimSum I.dims) I.dims (genData I j).1 (genData I j).2.1
    (sumShapeT I.dims.length)

/-- The number of vectors of the direct sum of the factor modules. -/
def nVec (I : QTMTInst) : ℕ := (allVecs I.field.p (dimSum I.dims) I.budget).length

/-- The generators of `H` acting on `F_p^a ⊔ Ω`. -/
def jointGens (I : QTMTInst) : List (List ℕ) :=
  (List.range I.gens.length).map fun j =>
    pairPermK I.field.p (dimSum I.dims) I.budget I.m (bdGen I j, I.gens.getD j [])

/-- The group `H` acting on `F_p^a ⊔ Ω`. -/
def jointGrp (I : QTMTInst) : PermGrp := ⟨nVec I + I.m, jointGens I⟩

/-- **Generators of the kernel `K` of the action on the factor modules**: the pointwise stabilizer
of the vectors, read on `Ω`. -/
def kerGens (pws : PermGrp × List ℕ → ElemsOut) (I : QTMTInst) : List (List ℕ) :=
  (pws (jointGrp I, List.range (nVec I))).1.map (projL (nVec I))

/-- The pointwise stabilizer algorithm is correct (`Cited.sims71_pointwiseStabilizer`). -/
def PwsOK (pws : PermGrp × List ℕ → ElemsOut) : Prop :=
  ∀ (G : PermGrp) (A : List ℕ), G.Valid → (∀ a ∈ A, a < G.m) →
    GensOutSpec G.m G.gens (pws (G, A)) (G.pointwiseStab A)

/-! ### The direct sum of the factor modules -/

section Shape

variable {K : Type*} [CommRing K]

theorem kron_one_right_eq_one_iff {a : ℕ} (A : Matrix (Fin a) (Fin a) K) :
    kron A (1 : Matrix (Fin 1) (Fin 1) K) = 1 ↔ A = 1 := by
  constructor
  · intro h
    rw [← kron_one] at h
    have h2 := (Matrix.reindex finProdFinEquiv finProdFinEquiv).injective h
    ext i j
    have := congrFun (congrFun h2 (i, 0)) (j, 0)
    simpa only [kroneckerMap_apply, one_apply_eq, mul_one] using this
  · rintro rfl
    exact kron_one

theorem blockSum_eq_one_iff {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    blockSum A B = 1 ↔ A = 1 ∧ B = 1 := by
  constructor
  · intro h
    rw [← blockSum_one] at h
    have h2 := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
    obtain ⟨h1, -, -, h4⟩ := Matrix.fromBlocks_inj.1 h2
    exact ⟨h1, h4⟩
  · rintro ⟨rfl, rfl⟩
    exact blockSum_one

variable {p : ℕ} {d : ℕ → ℕ}

theorem shapeMat_cons_eq_one (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (c : Component)
    (Z : TensorShape) :
    shapeMat p d M (c :: Z) = 1 ↔ compMat p d M c = 1 ∧ shapeMat p d M Z = 1 :=
  blockSum_eq_one_iff _ _

/-- **The matrix of a direct sum of factor modules is `1` exactly when every factor matrix
is `1`.** -/
theorem shapeMat_sumShape_eq_one (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (l : List ℕ) :
    shapeMat p d M (l.map fun i => [⟨i, false, 0⟩]) = 1 ↔ ∀ i ∈ l, M i = 1 := by
  induction l with
  | nil => simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, iff_true]; rfl
  | cons i l ih =>
    rw [List.map_cons, shapeMat_cons_eq_one, ih, List.forall_mem_cons]
    have hc : compMat p d M [⟨i, false, 0⟩] = 1 ↔ M i = 1 := by
      show kron (factorMat p d M ⟨i, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K) = 1 ↔ _
      have : factorMat p d M ⟨i, false, 0⟩ = M i := by simp [factorMat]
      rw [this, kron_one_right_eq_one_iff]
    rw [hc]

end Shape

/-! ### The block-diagonal matrices -/

section Sem

variable {I : QTMTInst}

theorem shapeDim_sumShape :
    shapeDim I.d (sumShape I.dims.length) = dimSum I.dims := by
  rw [dimSum_eq, shapeDim, sumShape, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, compDim, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [List.length_map, List.length_range] at h1
  rw [QTMTInst.d, List.getD_eq_getElem _ _ h1]

variable [Fact I.field.p.Prime]

/-- **The block-diagonal matrix** of `h` on `V_0 ⊕ ⋯ ⊕ V_{s-1}`, a homomorphism. -/
noncomputable def bdHom (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :
    I.H →* Matrix (Fin (dimSum I.dims)) (Fin (dimSum I.dims)) (ZMod I.field.p) where
  toFun h := Matrix.reindex (finCongr shapeDim_sumShape) (finCongr shapeDim_sumShape)
    (shapeMat I.field.p I.d (fun i => ρ i h) (sumShape I.dims.length))
  map_one' := by simp only [map_one, shapeMat_one, reindex_apply, submatrix_one_equiv]
  map_mul' g h := by
    simp only [map_mul, shapeMat_mul, reindex_apply, submatrix_mul_equiv]

theorem bdHom_eq_one_iff (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (h : I.H) : bdHom ρ h = 1 ↔ ∀ i, ρ i h = 1 := by
  have e : bdHom ρ h = 1 ↔
      shapeMat I.field.p I.d (fun i => ρ i h) (sumShape I.dims.length) = 1 := by
    constructor
    · intro h1
      apply (Matrix.reindex (finCongr (shapeDim_sumShape (I := I)))
        (finCongr (shapeDim_sumShape (I := I)))).injective
      refine h1.trans ?_
      rw [reindex_apply, submatrix_one_equiv]
    · intro h1
      show Matrix.reindex _ _ _ = 1
      rw [h1, reindex_apply, submatrix_one_equiv]
  rw [e, sumShape, shapeMat_sumShape_eq_one]
  constructor
  · intro h1 i
    by_cases hi : i < I.dims.length
    · exact h1 i (List.mem_range.2 hi)
    · have h0 : I.d i = 0 := by
        rw [QTMTInst.d]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
      exact matrix_subsingleton' h0 _ _
  · intro h1 i _
    exact h1 i

end Sem

/-! ### The joint action and the kernel -/

section Joint

theorem exists_forall₂_of_forall {α β : Type*} {R : α → β → Prop} :
    ∀ l : List α, (∀ x ∈ l, ∃ y, R x y) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨l', hl'⟩ := exists_forall₂_of_forall l fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: l', List.Forall₂.cons hy hl'⟩

theorem forall₂_comp {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hRST : ∀ a b c, R a b → S b c → T a c) :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ →
      List.Forall₂ T l₁ l₃
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, List.Forall₂.cons h1 t1, List.Forall₂.cons h2 t2 =>
    List.Forall₂.cons (hRST _ _ _ h1 h2) (forall₂_comp hRST t1 t2)

theorem forall₂_mem_left' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_mem_right' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem forall₂_getD' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {j : ℕ} (hj : j < l₁.length) (d₁ : α) (d₂ : β) :
    R (l₁.getD j d₁) (l₂.getD j d₂) := by
  have hlen := h.length_eq
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hlen ▸ hj)]
  exact (List.forall₂_iff_get.1 h).2 j hj (hlen ▸ hj)

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ}

omit [Fact I.field.p.Prime] in
theorem budget_sum (hv : I.ValidOver (decFp I.field.p) k) (hdeg : I.field.deg = 1) :
    I.field.p ^ dimSum I.dims ≤ I.budget := by
  have := hv.budget
  rwa [hdeg, one_mul, ← dimSum_eq] at this

/-- **The joint action of `H` on `F_p^a ⊔ Ω`**: the block-diagonal matrix on the vectors and the
permutation on the points. -/
noncomputable def jointHom (hb : I.field.p ^ dimSum I.dims ≤ I.budget)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :
    I.H →* Equiv.Perm (Fin (nVec I + I.m)) :=
  (pairHomK hb I.m).comp ((bdHom ρ).toHomUnits.prod I.H.subtype)

theorem jointHom_injective (hb : I.field.p ^ dimSum I.dims ≤ I.budget)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :
    Function.Injective (jointHom hb ρ) :=
  (pairHomK_injective hb I.m).comp fun _ _ h => Subtype.ext (congrArg Prod.snd h)

variable (hv : I.ValidOver (decFp I.field.p) k)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  (hρ : I.RepOK (decFp I.field.p) ρ)
include hv hρ

/-- The listed matrix of a generator on the direct sum decodes to its block-diagonal matrix. -/
theorem decMat_bdGen {j : ℕ} (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)}
    (hσ : PermRep I.m (I.gens.getD j []) σ) (hσH : σ ∈ I.H) :
    decMat (decFp I.field.p) (dimSum I.dims) (dimSum I.dims) (bdGen I j) = bdHom ρ ⟨σ, hσH⟩ := by
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨gs, hgs, hrel⟩ := qGenData_rel hv rfl hρ hch
  have hlen : (qGenData I).length = I.gens.length := by simp [qGenData]
  have hr := forall₂_getD' hrel (hlen.symm ▸ hj) ([], [], []) 1
  have hgsj : gs.getD j 1 = ⟨σ, hσH⟩ := by
    have hlg : gs.length = I.gens.length := by
      have := congrArg List.length hgs; simpa using this
    apply Subtype.ext
    have h1 := congrArg (fun l => l.getD j 1) hgs
    simp only [List.getD_eq_getElem _ _ (show j < (gs.map Subtype.val).length by simp [hlg, hj]),
      List.getD_eq_getElem _ _ (show j < (I.gens.map (decPerm I.m)).length by simp [hj]),
      List.getElem_map] at h1
    rw [List.getD_eq_getElem _ _ (show j < gs.length by rw [hlg]; exact hj), h1]
    rw [List.getD_eq_getElem _ _ hj] at hσ
    exact decPerm_eq hσ
  rw [hgsj] at hr
  have hfac : FacOK I.field.p I.dims (genData I j).1 (genData I j).2.1
      (fun i => ρ i ⟨σ, hσH⟩) := hr.1
  have key := decMat_tensorMatP hfac (sumShape I.dims.length)
  have e : bdGen I j = tensorMatP I.field.p (shapeDim (fun k => I.dims.getD k 0)
      (sumShape I.dims.length)) I.dims (genData I j).1 (genData I j).2.1
      (shapeT (sumShape I.dims.length)) := by
    rw [bdGen, shapeT_sumShape]
    congr 1
    exact (shapeDim_sumShape (I := I)).symm
  ext r c
  have := congrFun (congrFun key ((finCongr (shapeDim_sumShape (I := I))).symm r))
    ((finCongr (shapeDim_sumShape (I := I))).symm c)
  rw [← e] at this
  exact this

/-- **The listed generators of the joint action** represent the joint images of the generators
of `H`. -/
theorem jointGens_rep (hb : I.field.p ^ dimSum I.dims ≤ I.budget) {j : ℕ}
    (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)}
    (hσ : PermRep I.m (I.gens.getD j []) σ) (hσH : σ ∈ I.H) :
    PermRep (nVec I + I.m) ((jointGens I).getD j []) (jointHom hb ρ ⟨σ, hσH⟩) := by
  rw [jointGens, getD_map_range _ _ hj]
  exact pairPermK_rep hb (x := ((bdHom ρ).toHomUnits ⟨σ, hσH⟩, σ))
    (decMat_bdGen hv hρ hj hσ hσH) hσ

omit [Fact I.field.p.Prime] hρ in
theorem exists_gen {j : ℕ} (hj : j < I.gens.length) :
    ∃ σ, PermRep I.m (I.gens.getD j []) σ ∧ σ ∈ I.H := by
  rw [List.getD_eq_getElem _ _ hj]
  obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hj)
  exact ⟨σ, hσ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩

theorem jointGrp_valid (hb : I.field.p ^ dimSum I.dims ≤ I.budget) : (jointGrp I).Valid := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have hj' := List.mem_range.1 hj
  obtain ⟨σ, hσ, hσH⟩ := exists_gen hv hj'
  have := jointGens_rep hv hρ hb hj' hσ hσH
  rw [jointGens, getD_map_range _ _ hj'] at this
  exact ⟨_, this⟩

/-- **The group of the joint action** is the image of `H`. -/
theorem jointGrp_G (hb : I.field.p ^ dimSum I.dims ≤ I.budget) :
    (jointGrp I).G = (jointHom hb ρ).range := by
  set S : Set (Equiv.Perm (Fin I.m)) := {σ | ∃ l ∈ I.gens, PermRep I.m l σ}
  have htop : Subgroup.closure (((↑) : I.H → Equiv.Perm (Fin I.m)) ⁻¹' S) = ⊤ :=
    Subgroup.closure_closure_coe_preimage (k := S)
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure]
  show Subgroup.closure _ = _
  congr 1
  ext τ
  simp only [Set.mem_ofPred_eq, S]
  constructor
  · rintro ⟨l, hl, hτ⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have hj' := List.mem_range.1 hj
    obtain ⟨σ, hσ, hσH⟩ := exists_gen hv hj'
    have h1 := jointGens_rep hv hρ hb hj' hσ hσH
    rw [jointGens, getD_map_range _ _ hj'] at h1
    refine ⟨⟨σ, hσH⟩, ⟨I.gens.getD j [], ?_, hσ⟩, h1.unique hτ⟩
    rw [List.getD_eq_getElem _ _ hj']
    exact List.getElem_mem hj'
  · rintro ⟨h, ⟨l, hl, hlh⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hσ : PermRep I.m (I.gens.getD j []) h.1 := by rwa [List.getD_eq_getElem _ _ hj]
    have h1 := jointGens_rep hv hρ hb hj hσ h.2
    refine ⟨(jointGens I).getD j [], ?_, h1⟩
    rw [List.getD_eq_getElem _ _ (by simpa [jointGens] using hj)]
    exact List.getElem_mem _

/-- **The pointwise stabilizer of the vectors** is the image of the kernel of the action on the
factor modules. -/
theorem pointwiseStab_eq (hb : I.field.p ^ dimSum I.dims ≤ I.budget) :
    (jointGrp I).pointwiseStab (List.range (nVec I)) = jointHom hb ρ '' (bdHom ρ).ker := by
  ext τ
  simp only [PermGrp.pointwiseStab, Set.mem_ofPred_eq, List.mem_range]
  rw [jointGrp_G hv hρ hb]
  constructor
  · rintro ⟨⟨h, rfl⟩, hfix⟩
    refine ⟨h, ?_, rfl⟩
    have := (pairHomK_fix_iff hb I.m ((bdHom ρ).toHomUnits h, h.1)).1 hfix
    have h2 := congrArg Units.val this
    simpa using h2
  · rintro ⟨h, h1, rfl⟩
    refine ⟨⟨h, rfl⟩, (pairHomK_fix_iff hb I.m ((bdHom ρ).toHomUnits h, h.1)).2 ?_⟩
    exact Units.ext h1

end Joint

/-! ### The kernel generators -/

section Kernel

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ}
  {pws : PermGrp × List ℕ → ElemsOut}

/-- **The kernel generators** (`quadratic:step-kernel`): `kerGens` lists permutations generating the
kernel `K = {h ∈ H : ρ_i(h) = 1 for all i}` of the action on the factor modules. -/
theorem kerGens_spec (hpws : PwsOK pws) (hv : I.ValidOver (decFp I.field.p) k)
    (hdeg : I.field.deg = 1)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) :
    PermsOK I.m (kerGens pws I) ∧
      genGroup I.m (kerGens pws I) = (bdHom ρ).ker.map I.H.subtype := by
  have hb := budget_sum hv hdeg
  set ψ := jointHom hb ρ with hψ
  have hA : ∀ a ∈ List.range (nVec I), a < (jointGrp I).m := fun a ha => by
    have := List.mem_range.1 ha
    show a < nVec I + I.m
    omega
  obtain ⟨⟨-, hs, hrep, heval⟩, hcl⟩ := hpws (jointGrp I) (List.range (nVec I))
    (jointGrp_valid hv hρ hb) hA
  set out := pws (jointGrp I, List.range (nVec I)) with hout
  rw [pointwiseStab_eq hv hρ hb] at hcl
  have hcl' : ((Subgroup.closure {τ | τ ∈ hs} : Subgroup (Equiv.Perm (Fin (nVec I + I.m)))) :
      Set (Equiv.Perm (Fin (nVec I + I.m)))) = ψ '' (bdHom ρ).ker := by
    rw [← heval]; exact hcl
  have hpre : ∀ τ ∈ hs, ∃ h : I.H, ψ h = τ ∧ h ∈ (bdHom ρ).ker := by
    intro τ hτ
    have : τ ∈ ((Subgroup.closure {τ | τ ∈ hs} : Subgroup (Equiv.Perm (Fin (nVec I + I.m)))) :
        Set (Equiv.Perm (Fin (nVec I + I.m)))) :=
      Subgroup.subset_closure hτ
    rw [hcl'] at this
    obtain ⟨h, hh, rfl⟩ := this
    exact ⟨h, rfl, hh⟩
  obtain ⟨hK, hhK⟩ := exists_forall₂_of_forall hs hpre
  have hrepK : List.Forall₂ (PermRep I.m) (kerGens pws I) (hK.map Subtype.val) := by
    rw [kerGens, ← hout, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_comp (fun l τ h hl hτh => ?_) hrep hhK
    obtain ⟨rfl, -⟩ := hτh
    exact projL_rep hb (x := ((bdHom ρ).toHomUnits h, h.1)) hl
  refine ⟨permsOK_of_forall₂ hrepK, ?_⟩
  rw [← closure_eq_genGroup hrepK]
  have himK : Subgroup.closure {h | h ∈ hK} = (bdHom ρ).ker := by
    apply Subgroup.map_injective (jointHom_injective hb ρ)
    rw [MonoidHom.map_closure]
    apply SetLike.coe_injective
    rw [Subgroup.coe_map, ← hcl']
    congr 2
    ext τ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨τ', hτ', hR⟩ := forall₂_mem_right' hhK hh
      have e : jointHom hb ρ h = τ' := hR.1
      exact e ▸ hτ'
    · intro hτ
      obtain ⟨h, hh, hR⟩ := forall₂_mem_left' hhK hτ
      exact ⟨h, hh, hR.1⟩
  rw [← himK, MonoidHom.map_closure]
  congr 1
  ext σ
  simp

end Kernel

end GroupIso.Deg2.R4b
