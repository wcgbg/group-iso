import GroupIso.ThreeTensor.TTI.InitCoord
import GroupIso.Deg2.Alg.Sem

/-!
# The initial call `(tensor:initial-call)`

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`, `tensor:three-tensor`. From an instance of `tensor:three-tensor`, the initial call
`rootCall` is the quotient tensor module transporter instance over `F_p` with

* the group `Γ_in` acting on the glued lists of vectors of `U₁, U₂, U₃` (`triPerm`, faithful);
* the listed argument spaces `V_i = A_i^*` with the action matrices `repM` of the generators;
* `Z = V₁ ⊗ V₂ ⊗ V₃` (`rootShape`), `P = 0`, `N = Z`, `c = 0`;
* the trace coordinates of `T` and `T'` as source and target (`xList`).

`rootCall_isRoot`: it is an initial call (`IsRoot`). `spec_recover`: from a complete answer of it,
`recover` gives the complete transporter `Trans_{Γ_in}(T, T')`, reading the matrix triples off the
permutations (`recTriple`).
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM Matrix
open GroupIso.Deg2.Alg (CallSt grp tr instM trans_unique)

/-- The unit vectors of `F_p^D`, spanning `N = Z`. -/
def unitVecs (D : ℕ) : List FVec :=
  (List.range D).map fun i => (List.range D).map fun j => [if i = j then 1 else 0]

/-- The zero vector of `F_p^D`. -/
def zeroVec (D : ℕ) : FVec := List.replicate D [0]

/-- **The initial call** of an instance of `tensor:three-tensor`, as a quotient tensor module
transporter instance over `F_p`. -/
def rootQ (I : TI3CosetInst) : QTMTInst :=
  ⟨FieldPres.prime I.field.p, mTri I.field I.n₁ I.n₂ I.n₃ I.budget,
    I.gens.map (triPerm I.field I.n₁ I.n₂ I.n₃ I.budget), dimsOf I.field I.n₁ I.n₂ I.n₃,
    I.gens.map (fun t => [repM I.field I.n₁ t.1, repM I.field I.n₂ t.2.1,
      repM I.field I.n₃ t.2.2]),
    rootShape, [],
    unitVecs (I.n₁ * I.field.deg * (I.n₂ * I.field.deg * (I.n₃ * I.field.deg * 1)) + 0),
    I.gens.map (fun _ =>
      zeroVec (I.n₁ * I.field.deg * (I.n₂ * I.field.deg * (I.n₃ * I.field.deg * 1)) + 0)),
    xList I.field I.n₁ I.n₂ I.n₃ I.T, xList I.field I.n₁ I.n₂ I.n₃ I.T', I.budget⟩

/-- The initial call with empty bookkeeping. -/
def rootCall (I : TI3CosetInst) : CallSt := (rootQ I, rootBook)

/-- **Recovery**: the answer of the initial call, with the permutations read back as matrix
triples. -/
def recover (x : TI3CosetInst × TransOut) : TI3CosetInst.Out :=
  x.2.map fun a => (recTriple x.1.field x.1.n₁ x.1.n₂ x.1.n₃ x.1.budget a.1,
    a.2.map (recTriple x.1.field x.1.n₁ x.1.n₂ x.1.n₃ x.1.budget))

/-! ### Semantics -/

section Sem

variable {I : TI3CosetInst} (hI : I.Valid)

include hI in
theorem pow_le_budget_i {n : ℕ} (hn : n ≤ I.n₁ + I.n₂ + I.n₃) :
    I.field.p ^ (n * I.field.deg) ≤ I.budget := by
  have hq : 1 ≤ I.field.q := Nat.one_le_pow _ _ hI.1.prime.pos
  calc I.field.p ^ (n * I.field.deg) = I.field.q ^ n := by
        rw [FieldPres.q, ← pow_mul, mul_comm]
    _ ≤ I.field.q ^ (I.n₁ + I.n₂ + I.n₃) := Nat.pow_le_pow_right hq hn
    _ ≤ I.budget := hI.2.2.2.2.2

/-- The faithful action of `Γ` on the points of the initial call. -/
noncomputable abbrev Ψ : I.G →* Equiv.Perm (Fin (mTri I.field I.n₁ I.n₂ I.n₃ I.budget)) :=
  triHom hI.1 (pow_le_budget_i hI (by omega)) (pow_le_budget_i hI (by omega))
    (pow_le_budget_i hI (by omega))

theorem Ψ_injective : Function.Injective (Ψ hI) := triHom_injective _ _ _ _

/-- The generators of the initial call list the images of the generators of `Γ_in`. -/
theorem permRep_gen {t : MatTriple} {g : I.G} (hg : I.Codes t g) :
    PermRep (mTri I.field I.n₁ I.n₂ I.n₃ I.budget) (triPerm I.field I.n₁ I.n₂ I.n₃ I.budget t)
      (Ψ hI g) :=
  permRep_triPerm hI.1 _ _ _ hg.1.symm hg.2.1.symm hg.2.2.symm

/-- **The group of the initial call is the image of `Γ_in`.** -/
theorem H_eq : (rootQ I).H = (I.Γin).map (Ψ hI) := by
  rw [QTMTInst.H, genGroup, TI3CosetInst.Γin, MonoidHom.map_closure]
  congr 1
  ext σ
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g, hg⟩ := hI.2.2.2.1 t ht
    exact ⟨g, ⟨t, ht, hg⟩, (hσ.unique (permRep_gen hI hg)).symm⟩
  · rintro ⟨g, ⟨t, ht, hg⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, permRep_gen hI hg⟩

theorem H_le_range : (rootQ I).H ≤ (Ψ hI).range := by
  rw [H_eq hI]; exact Subgroup.map_le_range _ _

/-- The preimage in `Γ` of a permutation in the image. -/
noncomputable def preim (σ : Equiv.Perm (Fin (mTri I.field I.n₁ I.n₂ I.n₃ I.budget))) : I.G :=
  open Classical in
  if h : σ ∈ (Ψ hI).range then (MonoidHom.ofInjective (Ψ_injective hI)).symm ⟨σ, h⟩ else 1

theorem Ψ_preim {σ : Equiv.Perm (Fin (mTri I.field I.n₁ I.n₂ I.n₃ I.budget))}
    (h : σ ∈ (Ψ hI).range) : Ψ hI (preim hI σ) = σ := by
  simp only [preim, h, ↓reduceDIte]
  exact congrArg Subtype.val ((MonoidHom.ofInjective (Ψ_injective hI)).apply_symm_apply ⟨σ, h⟩)

theorem preim_Ψ (g : I.G) : preim hI (Ψ hI g) = g :=
  Ψ_injective hI (Ψ_preim hI ⟨g, rfl⟩)

/-- The inverse of `Ψ` on the group of the initial call. -/
noncomputable def Ψinv : (rootQ I).H →* I.G :=
  (MonoidHom.ofInjective (Ψ_injective hI)).symm.toMonoidHom.comp
    (Subgroup.inclusion (H_le_range hI))

theorem Ψinv_eq (h : (rootQ I).H) : Ψinv hI h = preim hI h.1 := by
  apply Ψ_injective hI
  rw [Ψ_preim hI (H_le_range hI h.2)]
  exact congrArg Subtype.val ((MonoidHom.ofInjective (Ψ_injective hI)).apply_symm_apply _)

/-- The action matrices of `g` on the listed argument spaces, as homomorphisms. -/
noncomputable def repHomFam :
    (i : ℕ) → I.G →* Matrix (Fin (dOf I.field I.n₁ I.n₂ I.n₃ i))
      (Fin (dOf I.field I.n₁ I.n₂ I.n₃ i)) (ZMod I.field.p)
  | 0 => (rhoHom hI.1 I.n₁).comp (MonoidHom.fst _ _)
  | 1 => (rhoHom hI.1 I.n₂).comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))
  | 2 => (rhoHom hI.1 I.n₃).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))
  | _ + 3 => 1

theorem repHomFam_eq (g : I.G) : (fun i => repHomFam hI i g) = repFun hI.1 g := by
  funext i
  rcases i with _ | _ | _ | i <;> rfl

/-- The representations of the initial call. -/
noncomputable def ρ₀ (i : ℕ) : (rootQ I).H →* Matrix (Fin ((rootQ I).d i)) (Fin ((rootQ I).d i))
    (ZMod I.field.p) :=
  (repHomFam hI i).comp (Ψinv hI)

theorem repOK_ρ₀ : (rootQ I).RepOK (decFp I.field.p) (ρ₀ hI) := by
  intro i hi j hj σ hσ
  have hjI : j < I.gens.length := by simpa [rootQ] using hj
  set t := I.gens[j] with ht
  obtain ⟨g, hg⟩ := hI.2.2.2.1 t (List.getElem_mem hjI)
  have hσ' : σ = Ψ hI g := by
    refine hσ.unique ?_
    have := permRep_gen hI hg
    simpa [rootQ, List.getElem_map, ← ht] using this
  have hΨ : Ψinv hI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ = g := by
    rw [Ψinv_eq]
    show preim hI σ = g
    rw [hσ', preim_Ψ]
  change repHomFam hI i (Ψinv hI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) = _
  rw [hΨ]
  rw [List.getD_eq_getElem _ _ (by simpa [rootQ] using hjI), List.getElem_map]
  simp only [rootQ, List.getElem_map, ← ht]
  have hdims : (dimsOf I.field I.n₁ I.n₂ I.n₃).length = 3 := rfl
  change i < (dimsOf I.field I.n₁ I.n₂ I.n₃).length at hi
  rw [hdims] at hi
  interval_cases i
  · change rhoHom hI.1 I.n₁ g.1 = decMat (decFp I.field.p) (I.n₁ * I.field.deg)
      (I.n₁ * I.field.deg) (repM I.field I.n₁ t.1)
    rw [decMat_repM hI.1, ← hg.1]; rfl
  · change rhoHom hI.1 I.n₂ g.2.1 = decMat (decFp I.field.p) (I.n₂ * I.field.deg)
      (I.n₂ * I.field.deg) (repM I.field I.n₂ t.2.1)
    rw [decMat_repM hI.1, ← hg.2.1]; rfl
  · change rhoHom hI.1 I.n₃ g.2.2 = decMat (decFp I.field.p) (I.n₃ * I.field.deg)
      (I.n₃ * I.field.deg) (repM I.field I.n₃ t.2.2)
    rw [decMat_repM hI.1, ← hg.2.2]; rfl

theorem decVec_zeroVec {p D D' : ℕ} : decVec (decFp p) D (zeroVec D') = 0 := by
  funext i
  simp only [decVec, zeroVec, decFp, Pi.zero_apply]
  by_cases h : (i : ℕ) < D'
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp

theorem decVec_unitVecs {p D : ℕ} (i : Fin D) :
    decVec (decFp p) D ((unitVecs D).getD i []) = Pi.single i 1 := by
  funext j
  rw [unitVecs, FqLA.getD_map_range _ _ _ i.2]
  simp only [decVec, FqLA.getD_map_range _ _ _ j.2, decFp, List.headD_cons]
  by_cases h : (i : ℕ) = j
  · have : i = j := Fin.ext h
    subst this; simp
  · have : j ≠ i := fun e => h (congrArg Fin.val e.symm)
    simp [h, this]

theorem Nsp_top : (rootQ I).Nsp (decFp I.field.p) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [show Pi.single i (v i) = v i • Pi.single (M := fun _ => ZMod I.field.p) i 1 by
    ext j; by_cases h : j = i <;> simp [h]]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(unitVecs (I.n₁ * I.field.deg * (I.n₂ * I.field.deg * (I.n₃ * I.field.deg * 1)) + 0)).getD
      i [], ?_, ?_⟩)
  · exact GroupIso.Deg2.Alg.getD_mem_of_lt
      (by simp only [rootQ, unitVecs, List.length_map, List.length_range]; exact i.2) _
  · exact decVec_unitVecs i

/-! ### Validity -/

theorem wf_trList {F : FieldPres} (hp : 0 < F.p) {n₁ n₂ n₃ : ℕ} (T : List (List FVec)) :
    WellFormedVec F.p 1 (n₁ * F.deg * (n₂ * F.deg * (n₃ * F.deg * 1)) + 0)
      (xList F n₁ n₂ n₃ T) := by
  refine ⟨by simp [xList], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact trVal_lt _ _ hp⟩

theorem wf_expandMat_entry {F : FieldPres} (hF : F.Valid) (n : ℕ) (A : FMat) {i j : ℕ}
    (hi : i < n * F.deg) (hj : j < n * F.deg) :
    (((FqLA.expandMat F n n A).getD i []).getD j []).length = 1 ∧
      ∀ a ∈ ((FqLA.expandMat F n n A).getD i []).getD j [], a < F.p := by
  rw [FqLA.expandMat, FqLA.getD_map_range _ _ _ hi, FqLA.getD_map_range _ _ _ hj]
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  by_cases h : i % F.deg < (FqLA.red F (List.replicate (j % F.deg) 0 ++
      ((A.getD (i / F.deg) []).getD (j / F.deg) []))).length
  · rw [List.getD_eq_getElem _ _ h]
    exact FqLA.lt_of_mem_red hF (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact hF.prime.pos

theorem wf_repM {F : FieldPres} (hF : F.Valid) (n : ℕ) (G : FMat) :
    WellFormedMat F.p 1 (n * F.deg) (n * F.deg) (repM F n G) := by
  refine ⟨by simp [repM, transposeL], fun row hrow => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  exact wf_expandMat_entry hF n _ (List.mem_range.1 hi) (List.mem_range.1 hj)

include hI in
/-- **The initial call is a valid degree-3 instance over `F_p`.** -/
theorem rootQ_valid : (rootQ I).ValidFp 3 := by
  have hF := hI.1
  have hp : 1 < I.field.p := hF.prime.one_lt
  refine ⟨hF.prime, rfl, ?_⟩
  refine
    { perms := ?_, reps_len := by simp [rootQ], reps_wf := ?_, rep := ⟨ρ₀ hI, repOK_ρ₀ hI⟩,
      factors := ?_, degree := by show rootShape.degree ≤ 3; decide, vecs_wf := ?_,
      P_le_N := ?_, invariant := ?_,
      cocycle := ?_, x_mem := ?_, y_mem := ?_, budget := ?_ }
  · intro l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g, hg⟩ := hI.2.2.2.1 t ht
    exact ⟨_, permRep_gen hI hg⟩
  · intro r hr
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨rfl, fun i hi => ?_⟩
    change i < 3 at hi
    interval_cases i
    · exact wf_repM hF _ _
    · exact wf_repM hF _ _
    · exact wf_repM hF _ _
  · intro c hc f hf
    simp only [rootQ, rootShape, List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [rootQ, dimsOf]
  · intro v hv
    show WellFormedVec I.field.p 1
      (I.n₁ * I.field.deg * (I.n₂ * I.field.deg * (I.n₃ * I.field.deg * 1)) + 0) v
    simp only [rootQ, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with (hv | hv) | hv | hv
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      refine ⟨by simp, fun e he => ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      refine ⟨rfl, fun a ha => ?_⟩
      rw [List.mem_singleton.1 ha]
      split_ifs <;> omega
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
      refine ⟨by simp [zeroVec], fun e he => ?_⟩
      rw [zeroVec, List.mem_replicate] at he
      rw [he.2]
      exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; omega⟩
    · rw [hv]; exact wf_trList hF.prime.pos _
    · rw [hv]; exact wf_trList hF.prime.pos _
  · have : (rootQ I).Psp (decFp (rootQ I).field.p) = ⊥ := by
      rw [QTMTInst.Psp, spanVecs, Submodule.span_eq_bot]
      rintro _ ⟨v, hv, -⟩
      simp [rootQ] at hv
    rw [this]; exact bot_le
  · intro ρ _ h
    have hN : (rootQ I).Nsp (decFp (rootQ I).field.p) = ⊤ := Nsp_top
    refine ⟨by rw [hN]; exact le_top, ?_⟩
    have : (rootQ I).Psp (decFp (rootQ I).field.p) = ⊥ := by
      rw [QTMTInst.Psp, spanVecs, Submodule.span_eq_bot]
      rintro _ ⟨v, hv, -⟩
      simp [rootQ] at hv
    rw [this, Submodule.map_bot]
  · intro ρ _
    refine ⟨0, fun h => Submodule.zero_mem _, fun g h => ?_, fun j hj σ hσ => ?_⟩
    · simp
    · have hj' : j < I.gens.length := by simpa [rootQ] using hj
      rw [show (rootQ I).c.getD j [] = zeroVec
          (I.n₁ * I.field.deg * (I.n₂ * I.field.deg * (I.n₃ * I.field.deg * 1)) + 0) by
        simp [rootQ, hj']]
      rw [decVec_zeroVec]
      simp
  · rw [show (rootQ I).Nsp (decFp (rootQ I).field.p) = ⊤ from Nsp_top]; exact Submodule.mem_top
  · rw [show (rootQ I).Nsp (decFp (rootQ I).field.p) = ⊤ from Nsp_top]; exact Submodule.mem_top
  · change I.field.p ^ (1 * (I.n₁ * I.field.deg + (I.n₂ * I.field.deg + (I.n₃ * I.field.deg + 0))))
      ≤ I.budget
    have := pow_le_budget_i hI (n := I.n₁ + I.n₂ + I.n₃) le_rfl
    rw [one_mul]
    convert this using 2
    ring

include hI in
/-- **The initial call** satisfies `IsRoot`. -/
theorem rootCall_isRoot :
    IsRoot ⟨(rootCall I).1.m, (GroupIso.Deg2.Alg.encCallSt (rootCall I)).length⟩ (rootCall I) where
  valid := rootQ_valid hI
  m_eq := rfl
  len := le_rfl
  book := rfl
  dims := rfl
  shape := rfl
  P_nil := rfl
  N_top := Nsp_top
  c_zero := fun v hv => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
    exact decVec_zeroVec

/-! ### The transporter of the initial call -/

theorem Psp_root : (rootQ I).Psp (decFp I.field.p) = ⊥ := by
  rw [QTMTInst.Psp, spanVecs, Submodule.span_eq_bot]
  rintro _ ⟨v, hv, -⟩
  simp [rootQ] at hv

theorem cocycleOK_zero : (rootQ I).CocycleOK (decFp I.field.p) (ρ₀ hI) 0 := by
  refine ⟨fun h => Submodule.zero_mem _, fun g h => by simp, fun j hj σ hσ => ?_⟩
  have hj' : j < I.gens.length := by simpa [rootQ] using hj
  rw [show (rootQ I).c.getD j [] = zeroVec
      (I.n₁ * I.field.deg * (I.n₂ * I.field.deg * (I.n₃ * I.field.deg * 1)) + 0) by
    simp [rootQ, hj']]
  rw [decVec_zeroVec]
  simp

/-- The transporter of the initial call, with the representations `ρ₀` and no translations: the
images of the `g ∈ Γ_in` with `g • T = T'`. -/
theorem trans_root : (rootQ I).Trans (decFp I.field.p) (ρ₀ hI) 0 =
    {σ | ∃ h : (rootQ I).H, h.1 = σ ∧ Ψinv hI h • I.src = I.tgt} := by
  ext σ
  simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [Psp_root, Submodule.mem_bot, Pi.zero_apply, add_zero, sub_eq_zero]
  have hL : (rootQ I).L (ρ₀ hI) h =
      shapeMat I.field.p (dOf I.field I.n₁ I.n₂ I.n₃) (repFun hI.1 (Ψinv hI h)) rootShape := by
    rw [QTMTInst.L, ← repHomFam_eq hI]
    rfl
  rw [hL]
  change shapeMat I.field.p (dOf I.field I.n₁ I.n₂ I.n₃) (repFun hI.1 (Ψinv hI h)) rootShape *ᵥ
      decVec (decFp I.field.p) (DZ I.field I.n₁ I.n₂ I.n₃) (xList I.field I.n₁ I.n₂ I.n₃ I.T) =
    decVec (decFp I.field.p) (DZ I.field I.n₁ I.n₂ I.n₃) (xList I.field I.n₁ I.n₂ I.n₃ I.T') ↔ _
  rw [decVec_xList hI.1, decVec_xList hI.1, crd_smul]
  exact (crd_injective hI.1).eq_iff

/-- **The transporter of the initial call** is the image of `Trans_{Γ_in}(T, T')`. -/
theorem tr_root : tr (rootCall I) (rootQ I).m =
    {σ | ∃ h : (rootQ I).H, h.1 = σ ∧ Ψinv hI h • I.src = I.tgt} := by
  have := Fact.mk hI.1.prime
  have hv : (rootQ I).ValidOver (decFp I.field.p) 3 := (rootQ_valid hI).2.2
  ext σ
  constructor
  · intro hσ
    rw [← trans_root hI]
    exact hσ (ρ₀ hI) 0 (repOK_ρ₀ hI) (cocycleOK_zero hI)
  · intro hσ ρ ch hρ hch
    have : Fact (GroupIso.Deg2.Alg.pOf (rootCall I)).Prime := ⟨hI.1.prime⟩
    have hv' : (instM (rootCall I) (rootQ I).m).ValidOver
        (decFp (GroupIso.Deg2.Alg.pOf (rootCall I))) 3 := hv
    have hρ0 : (instM (rootCall I) (rootQ I).m).RepOK
        (decFp (GroupIso.Deg2.Alg.pOf (rootCall I))) (ρ₀ hI) := repOK_ρ₀ hI
    have hch0 : (instM (rootCall I) (rootQ I).m).CocycleOK
        (decFp (GroupIso.Deg2.Alg.pOf (rootCall I))) (ρ₀ hI) 0 := cocycleOK_zero hI
    rw [trans_unique hv' rfl hρ hρ0 hch hch0]
    rw [← trans_root hI] at hσ
    exact hσ

theorem mem_H_iff (g : I.G) : Ψ hI g ∈ (rootQ I).H ↔ g ∈ I.Γin := by
  rw [H_eq hI]
  exact Subgroup.mem_map_iff_mem (Ψ_injective hI)

theorem preim_mem {σ : Equiv.Perm (Fin (mTri I.field I.n₁ I.n₂ I.n₃ I.budget))}
    (hσ : σ ∈ (rootQ I).H) : Ψ hI (preim hI σ) = σ ∧ preim hI σ ∈ I.Γin := by
  have h1 := Ψ_preim hI (H_le_range hI hσ)
  exact ⟨h1, (mem_H_iff hI _).1 (by rw [h1]; exact hσ)⟩

theorem mem_tr_iff (g : I.G) (hg : g ∈ I.Γin) :
    Ψ hI g ∈ tr (rootCall I) (rootQ I).m ↔ g • I.src = I.tgt := by
  rw [tr_root hI]
  constructor
  · rintro ⟨h, hh, hT⟩
    rwa [Ψinv_eq, hh, preim_Ψ] at hT
  · intro hT
    refine ⟨⟨Ψ hI g, (mem_H_iff hI g).2 hg⟩, rfl, ?_⟩
    rw [Ψinv_eq]
    show preim hI (Ψ hI g) • I.src = I.tgt
    rwa [preim_Ψ]

theorem codes_rec {l : List ℕ} {g : I.G}
    (hl : PermRep (mTri I.field I.n₁ I.n₂ I.n₃ I.budget) l (Ψ hI g)) :
    I.Codes (recTriple I.field I.n₁ I.n₂ I.n₃ I.budget l) g := by
  obtain ⟨h1, h2, h3⟩ := decMat_recTriple hI.1 _ _ _ hl
  exact ⟨h1.symm, h2.symm, h3.symm⟩

include hI in
/-- **Recovery**: a complete answer of the initial call gives the complete transporter
`Trans_{Γ_in}(T, T')`. -/
theorem spec_recover {out : TransOut}
    (h : TransOutSpec (grp (rootCall I) (rootQ I).m) (tr (rootCall I) (rootQ I).m) out) :
    I.Spec (recover (I, out)) := by
  rcases out with _ | ⟨w, gs⟩
  · intro g hg hgT
    exact h (Ψ hI g) ((mem_H_iff hI g).2 hg) ((mem_tr_iff hI g hg).2 hgT)
  · obtain ⟨w', hw, hwH, hwT, gs', hgs, hgsH, hcl⟩ := h
    obtain ⟨hΨw, hwΓ⟩ := preim_mem hI hwH
    set w'' := preim hI w'
    have hgs'' : List.Forall₂ I.Codes (gs.map (recTriple I.field I.n₁ I.n₂ I.n₃ I.budget))
        (gs'.map (preim hI)) ∧ ∀ g ∈ gs'.map (preim hI), g ∈ I.Γin := by
      clear hcl
      induction hgs with
      | nil =>
        refine ⟨List.Forall₂.nil, fun g hg => ?_⟩
        cases hg
      | @cons l σ ls σs hlσ _ ih =>
        have hσH : σ ∈ (rootQ I).H := hgsH σ (List.mem_cons_self ..)
        obtain ⟨hΨσ, hσΓ⟩ := preim_mem hI hσH
        obtain ⟨ih1, ih2⟩ := ih fun τ hτ => hgsH τ (List.mem_cons_of_mem _ hτ)
        refine ⟨List.Forall₂.cons (codes_rec hI (hΨσ.symm ▸ hlσ)) ih1, fun g hg => ?_⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hσΓ
        · exact ih2 g hg
    refine ⟨w'', codes_rec hI (hΨw.symm ▸ hw), hwΓ, (mem_tr_iff hI w'' hwΓ).1 (hΨw.symm ▸ hwT),
      gs'.map (preim hI), hgs''.1, hgs''.2, fun k => ?_⟩
    have himg : (Ψ hI) '' {g | g ∈ gs'.map (preim hI)} = {σ | σ ∈ gs'} := by
      ext σ
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hg
        rw [(preim_mem hI (hgsH τ hτ)).1]; exact hτ
      · intro hσ
        exact ⟨preim hI σ, List.mem_map.2 ⟨σ, hσ, rfl⟩, (preim_mem hI (hgsH σ hσ)).1⟩
    rw [← Subgroup.mem_map_iff_mem (Ψ_injective hI), MonoidHom.map_closure, himg]
    refine (hcl (Ψ hI k)).trans ?_
    constructor
    · rintro ⟨hkH, hkT⟩
      have hkΓ := (mem_H_iff hI k).1 hkH
      refine ⟨hkΓ, ?_⟩
      have hkT' : Ψ hI (w'' * k) ∈ tr (rootCall I) (rootQ I).m := by
        rw [map_mul, hΨw]; exact hkT
      exact (mem_tr_iff hI _ (I.Γin.mul_mem hwΓ hkΓ)).1 hkT'
    · rintro ⟨hkΓ, hkT⟩
      refine ⟨(mem_H_iff hI k).2 hkΓ, ?_⟩
      have := (mem_tr_iff hI _ (I.Γin.mul_mem hwΓ hkΓ)).2 hkT
      rw [map_mul, hΨw] at this
      exact this

end Sem

end GroupIso.ThreeTensor.TTI
