import GroupIso.W4DMisc.InterEmb
import GroupIso.W4DMisc.LocalSizeSpec

/-!
# The reduction of `transport:intersection` to `thm:deg2`: correctness

`transport:intersection`. For a valid instance:

* `qH_eq`: the group of `qInst` is `ψ(G₁ × G₂)`, `ψ` the faithful permutation action of
  `diag(g₁, g₂)` on the vectors of `W ⊕ W`;
* `rho0`, `rho0_repOK`: the representations on `W₁` and `W₂` (`g₁` and `g₂` expanded);
* `qInst_valid`: `qInst` is an instance of `def:QTMT-deg2`;
* `trans_iff`: `ψ(g₁, g₂)` maps `x = I` to `y = u⁻¹ v` exactly when `u g₁ = v g₂`
  (`transport:intersection`);
* `outConv_spec`: the answer read back describes `uG₁ ∩ vG₂ = w (G₁ ∩ G₂)` (`transport:intersection`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg Matrix

variable (I : IntersectInst)

theorem decMat_bdL {p a : ℕ} (A B : FMat) :
    decMat (decFp p) (a + a) (a + a) (bdL a A B) =
      blockSum (decMat (decFp p) a a A) (decMat (decFp p) a a B) := by
  ext i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
    simp only [decMat, bdL, blockSum, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;>
    rw [FqLA.getD_map_range _ _ _ (by omega),
      FqLA.getD_map_range _ _ _ (by omega)] <;>
    simp [ent, decFp]

/-- The listed generators of `G₁` (or `G₂`) as invertible matrices. -/
def gensSet (gens : List FMat) : Set (GL (Fin I.n) I.field.K) :=
  {g | ∃ A ∈ gens, decMat I.field.dec I.n I.n A = (g : Matrix _ _ _)}

theorem closure_gensSet (gens : List FMat) : I.gensGroup gens = Subgroup.closure (gensSet I gens) :=
  rfl

theorem closure_union_prod {G : Type*} [Group G] (s t : Set G) :
    Subgroup.closure (s ×ˢ {1} ∪ {1} ×ˢ t) = (Subgroup.closure s).prod (Subgroup.closure t) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Subgroup.subset_closure h1, by simp at h2; simp [h2]⟩
    · exact ⟨by simp at h1; simp [h1], Subgroup.subset_closure h2⟩
  · rw [Subgroup.prod_le_iff]
    constructor
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Or.inl ⟨hx, rfl⟩)
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Or.inr ⟨rfl, hx⟩)

section Valid

variable {I} (hv : I.Valid)

include hv in
theorem iBudget : I.field.p ^ (iA I + iA I) ≤ I.budget := by
  have h := hv.budget
  have : iA I + iA I = I.field.deg * (2 * I.n) := by unfold iA; ring
  rw [this]; exact h

/-- A listed invertible matrix as an element of `GL`. -/
noncomputable def toGL {A : FMat} (h : IsUnit (decMat I.field.dec I.n I.n A).det) :
    GL (Fin I.n) I.field.K :=
  Matrix.nonsingInvUnit _ h

theorem toGL_val {A : FMat} (h : IsUnit (decMat I.field.dec I.n I.n A).det) :
    (toGL h : Matrix (Fin I.n) (Fin I.n) I.field.K) = decMat I.field.dec I.n I.n A := rfl

include hv in
theorem unit_of_mem {A : FMat} (hA : A ∈ I.gens1 ++ I.gens2 ++ [I.u, I.v]) :
    IsUnit (decMat I.field.dec I.n I.n A).det := (hv.wf A hA).2

include hv in
theorem unit1 {A : FMat} (h : A ∈ I.gens1) : IsUnit (decMat I.field.dec I.n I.n A).det :=
  unit_of_mem hv (by simp [h])

include hv in
theorem unit2 {A : FMat} (h : A ∈ I.gens2) : IsUnit (decMat I.field.dec I.n I.n A).det :=
  unit_of_mem hv (by simp [h])

include hv in
theorem unitU : IsUnit (decMat I.field.dec I.n I.n I.u).det := unit_of_mem hv (by simp)

include hv in
theorem unitVv : IsUnit (decMat I.field.dec I.n I.n I.v).det := unit_of_mem hv (by simp)

include hv in
theorem eMat_dec (A : FMat) :
    decMat (decFp I.field.p) (iA I) (iA I) (eMat I A) =
      eHom hv.field I.n (decMat I.field.dec I.n I.n A) :=
  decMat_expand hv.field I.n A

variable [Fact I.field.p.Prime]

/-- The generators `(s, 1)` and `(1, t)` of `G₁ × G₂`. -/
noncomputable def genElts : List (GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K) :=
  I.gens1.attach.map (fun s => (toGL (unit1 hv s.2), 1)) ++
    I.gens2.attach.map (fun t => (1, toGL (unit2 hv t.2)))

theorem permRep_nil : PermRep 0 [] 1 := ⟨rfl, fun i => i.elim0⟩

theorem gensJ_rep : List.Forall₂ (PermRep ((allVecs I.field.p (iA I + iA I) I.budget).length + 0))
    (gensJ I) ((genElts hv).map (psi I (iBudget hv) hv.field)) := by
  unfold gensJ genElts
  rw [List.map_append]
  refine List.rel_append ?_ ?_
  · conv_lhs => rw [← List.attach_map_subtype_val I.gens1, List.map_map]
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun s _ => ?_
    refine pairPermK_rep (iBudget hv) (x := (bdGL ((eGL hv.field I.n).prodMap (eGL hv.field I.n)
      (toGL (unit1 hv s.2), 1)), 1)) ?_ permRep_nil
    rw [decMat_bdL, eMat_dec hv, decMat_idMatP, bdGL_val]
    simp [eGL, toGL_val]
  · conv_lhs => rw [← List.attach_map_subtype_val I.gens2, List.map_map]
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun t _ => ?_
    refine pairPermK_rep (iBudget hv) (x := (bdGL ((eGL hv.field I.n).prodMap (eGL hv.field I.n)
      (1, toGL (unit2 hv t.2))), 1)) ?_ permRep_nil
    rw [decMat_bdL, eMat_dec hv, decMat_idMatP, bdGL_val]
    simp [eGL, toGL_val]

omit [Fact I.field.p.Prime] in
theorem mem_genElts (x : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K) :
    x ∈ genElts hv ↔ x ∈ gensSet I I.gens1 ×ˢ {1} ∪ {1} ×ˢ gensSet I I.gens2 := by
  simp only [genElts, List.mem_append, List.mem_map, List.mem_attach, true_and, Subtype.exists,
    Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, gensSet, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨⟨s, hs, rfl⟩, rfl⟩
    · exact Or.inr ⟨rfl, ⟨t, ht, rfl⟩⟩
  · rintro (⟨⟨s, hs, h1⟩, h2⟩ | ⟨h1, ⟨t, ht, h2⟩⟩)
    · exact Or.inl ⟨s, hs, Prod.ext (Units.ext h1) h2.symm⟩
    · exact Or.inr ⟨t, ht, Prod.ext h1.symm (Units.ext h2)⟩

/-- **The group of `qInst` is `ψ(G₁ × G₂)`.** -/
theorem qH_eq : (qInst I).H = (I.G1.prod I.G2).map (psi I (iBudget hv) hv.field) := by
  have hok : PermsOK ((allVecs I.field.p (iA I + iA I) I.budget).length + 0) (gensJ I) := by
    intro l hl
    obtain ⟨σ, -, h⟩ := forall₂_exists_left (gensJ_rep hv) hl
    exact ⟨σ, h⟩
  show genGroup _ (gensJ I) = _
  rw [genGroup_eq_closure_decPerm hok, map_decPerm_of_forall₂ (gensJ_rep hv), IntersectInst.G1,
    IntersectInst.G2, closure_gensSet, closure_gensSet, ← closure_union_prod,
    MonoidHom.map_closure]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, (mem_genElts hv x).1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, (mem_genElts hv x).2 hx, rfl⟩

theorem qH_le_range : (qInst I).H ≤ (psi I (iBudget hv) hv.field).range := by
  rw [qH_eq hv]; exact Subgroup.map_le_range _ _

/-- The inverse of `ψ` on the group of `qInst`. -/
noncomputable def piJ : (qInst I).H →* GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K :=
  (MonoidHom.ofInjective (psi_injective I (iBudget hv) hv.field)).symm.toMonoidHom.comp
    (Subgroup.inclusion (qH_le_range hv))

theorem psi_piJ (h : (qInst I).H) : psi I (iBudget hv) hv.field (piJ hv h) = h.1 := by
  have := (MonoidHom.ofInjective (psi_injective I (iBudget hv) hv.field)).apply_symm_apply
    (Subgroup.inclusion (qH_le_range hv) h)
  exact congrArg Subtype.val this

/-- The representations of the group of `qInst` on `W₁` and `W₂`. -/
noncomputable def rho0 : (i : ℕ) → (qInst I).H →*
    Matrix (Fin ((qInst I).d i)) (Fin ((qInst I).d i)) (ZMod I.field.p)
  | 0 => (Units.coeHom _).comp ((eGL hv.field I.n).comp ((MonoidHom.fst _ _).comp (piJ hv)))
  | 1 => (Units.coeHom _).comp ((eGL hv.field I.n).comp ((MonoidHom.snd _ _).comp (piJ hv)))
  | _ + 2 => 1

theorem rho0_zero (h : (qInst I).H) :
    (rho0 hv 0 h : Matrix (Fin (iA I)) (Fin (iA I)) (ZMod I.field.p)) =
      eHom hv.field I.n ((piJ hv h).1 : Matrix (Fin I.n) (Fin I.n) I.field.K) := rfl

theorem rho0_one (h : (qInst I).H) :
    (rho0 hv 1 h : Matrix (Fin (iA I)) (Fin (iA I)) (ZMod I.field.p)) =
      eHom hv.field I.n ((piJ hv h).2 : Matrix (Fin I.n) (Fin I.n) I.field.K) := rfl

theorem piJ_eq {x : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K} {h : (qInst I).H}
    (hx : h.1 = psi I (iBudget hv) hv.field x) : piJ hv h = x :=
  psi_injective I (iBudget hv) hv.field ((psi_piJ hv h).trans hx)

theorem rho0_zero' {x : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K} {h : (qInst I).H}
    (hx : h.1 = psi I (iBudget hv) hv.field x) :
    (rho0 hv 0 h : Matrix (Fin (iA I)) (Fin (iA I)) (ZMod I.field.p)) =
      eHom hv.field I.n (x.1 : Matrix (Fin I.n) (Fin I.n) I.field.K) := by
  rw [rho0_zero, piJ_eq hv hx]

theorem rho0_one' {x : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K} {h : (qInst I).H}
    (hx : h.1 = psi I (iBudget hv) hv.field x) :
    (rho0 hv 1 h : Matrix (Fin (iA I)) (Fin (iA I)) (ZMod I.field.p)) =
      eHom hv.field I.n (x.2 : Matrix (Fin I.n) (Fin I.n) I.field.K) := by
  rw [rho0_one, piJ_eq hv hx]

omit [Fact I.field.p.Prime] in
theorem gensJ_length : (gensJ I).length = I.gens1.length + I.gens2.length := by simp [gensJ]

omit [Fact I.field.p.Prime] in
theorem genElts_length : (genElts hv).length = I.gens1.length + I.gens2.length := by
  simp [genElts]

omit [Fact I.field.p.Prime] in
/-- The generators and their matrices, entry by entry. -/
theorem gen_entry (j : ℕ) (hj : j < I.gens1.length + I.gens2.length) :
    (∃ (h1 : j < I.gens1.length), (genElts hv)[j]'(by rw [genElts_length]; exact hj) =
        (toGL (unit1 hv (List.getElem_mem h1)), 1) ∧
        (repsJ I).getD j [] = [eMat I I.gens1[j], idMatP I.field.p (iA I)]) ∨
    (∃ (h2 : j - I.gens1.length < I.gens2.length), I.gens1.length ≤ j ∧
      (genElts hv)[j]'(by rw [genElts_length]; exact hj) =
        (1, toGL (unit2 hv (List.getElem_mem h2))) ∧
      (repsJ I).getD j [] = [idMatP I.field.p (iA I), eMat I I.gens2[j - I.gens1.length]]) := by
  by_cases h1 : j < I.gens1.length
  · left
    refine ⟨h1, ?_, ?_⟩
    · simp only [genElts]
      rw [List.getElem_append_left (by simpa using h1)]
      simp
    · simp only [repsJ]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using h1)]
      simp
  · right
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [genElts]
      rw [List.getElem_append_right (by simpa using h1)]
      simp
    · simp only [repsJ]
      rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simpa using h1)]
      simp

omit [Fact I.field.p.Prime] in
theorem repsJ_length : (repsJ I).length = I.gens1.length + I.gens2.length := by simp [repsJ]

/-- **The representations have the listed values.** -/
theorem rho0_repOK : (qInst I).RepOK (decFp (qInst I).field.p) (rho0 hv) := by
  intro i hi j hj σ hσ
  have hj' : j < I.gens1.length + I.gens2.length := by rw [← gensJ_length]; exact hj
  have hrep := (List.forall₂_iff_get.1 (gensJ_rep hv)).2 j hj
    (by rw [List.length_map, genElts_length]; exact hj')
  simp only [List.get_eq_getElem, List.getElem_map] at hrep
  have hσψ : σ = psi I (iBudget hv) hv.field ((genElts hv)[j]'(by rw [genElts_length]; omega)) :=
    PermRep.unique hσ hrep
  subst hσψ
  have hi2 : i < 2 := hi
  have hrj : j < (repsJ I).length := by rw [repsJ_length]; exact hj'
  have hR : ((qInst I).reps.map fun r => decMat (decFp (qInst I).field.p) ((qInst I).d i)
      ((qInst I).d i) (r.getD i [])).getD j 1 = decMat (decFp I.field.p) ((qInst I).d i)
      ((qInst I).d i) (((repsJ I).getD j []).getD i []) := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hrj), List.getElem_map,
      List.getD_eq_getElem _ _ hrj]
    rfl
  rw [hR]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine Eq.trans (rho0_zero' hv rfl) ?_
    rcases gen_entry hv j hj' with ⟨h1, he, hr⟩ | ⟨h2, -, he, hr⟩
    · rw [he, hr]
      show _ = decMat (decFp I.field.p) (iA I) (iA I) (eMat I I.gens1[j])
      rw [eMat_dec hv, toGL_val]
    · rw [he, hr]
      show _ = decMat (decFp I.field.p) (iA I) (iA I) (idMatP I.field.p (iA I))
      rw [decMat_idMatP]
      exact map_one _
  · refine Eq.trans (rho0_one' hv rfl) ?_
    rcases gen_entry hv j hj' with ⟨h1, he, hr⟩ | ⟨h2, -, he, hr⟩
    · rw [he, hr]
      show _ = decMat (decFp I.field.p) (iA I) (iA I) (idMatP I.field.p (iA I))
      rw [decMat_idMatP]
      exact map_one _
    · rw [he, hr]
      show _ = decMat (decFp I.field.p) (iA I) (iA I) (eMat I I.gens2[j - I.gens1.length])
      rw [eMat_dec hv, toGL_val]

/-! ### Validity -/

omit [Fact I.field.p.Prime] in
include hv in
theorem wf_eMat (A : FMat) : WellFormedMat I.field.p 1 (iA I) (iA I) (eMat I A) := by
  refine ⟨by simp [eMat, FqLA.expandMat], fun r hr => ?_⟩
  simp only [eMat, FqLA.expandMat, List.mem_map, List.mem_range] at hr
  obtain ⟨s, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨t, -, rfl⟩ := he
  refine ⟨rfl, fun x hx => ?_⟩
  rw [List.mem_singleton] at hx
  subst hx
  rw [List.getD_eq_getElem?_getD]
  cases h : (FqLA.red I.field _)[s % I.field.deg]? with
  | none => exact hv.field.prime.pos
  | some y => exact FqLA.lt_of_mem_red hv.field (List.mem_of_getElem? h)

theorem wf_idMatP : WellFormedMat I.field.p 1 (iA I) (iA I) (idMatP I.field.p (iA I)) := by
  refine ⟨by simp [idMatP], fun r hr => ?_⟩
  simp only [idMatP, List.mem_map, List.mem_range] at hr
  obtain ⟨s, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨t, -, rfl⟩ := he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact md_lt _⟩

omit [Fact I.field.p.Prime] in
include hv in
theorem gensJ_ok : PermsOK ((allVecs I.field.p (iA I + iA I) I.budget).length + 0) (gensJ I) := by
  have := Fact.mk hv.field.prime
  intro l hl
  obtain ⟨σ, -, h⟩ := forall₂_exists_left (gensJ_rep hv) hl
  exact ⟨σ, h⟩

omit [Fact I.field.p.Prime] in
theorem qD : (qInst I).D = iA I * (iA I * 1) + 0 := rfl

omit [Fact I.field.p.Prime] in
theorem decVec_unitV' (i : Fin (qInst I).D) :
    decVec (decFp (qInst I).field.p) (qInst I).D (unitV (iA I * iA I) i) =
      fun j => if i = j then 1 else 0 := by
  have h2 : (qInst I).D = iA I * iA I := by rw [qD]; ring
  funext j
  have hj : (j : ℕ) < iA I * iA I := by have := j.2; omega
  simp only [decVec, unitV]
  rw [FqLA.getD_map_range _ _ _ hj]
  by_cases h : i = j
  · subst h; simp [decFp]
  · have h' : ¬ (j : ℕ) = i := fun h' => h (Fin.ext h'.symm)
    simp [h', h, decFp]

omit [Fact I.field.p.Prime] in
theorem qN_top : (qInst I).Nsp (decFp (qInst I).field.p) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have h2 : (qInst I).D = iA I * iA I := by rw [qD]; ring
  have hi : (i : ℕ) < iA I * iA I := by have := i.2; omega
  exact ⟨unitV (iA I * iA I) i, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, decVec_unitV' i⟩

omit [Fact I.field.p.Prime] in
theorem qP_bot : (qInst I).Psp (decFp (qInst I).field.p) = ⊥ := by
  simp [QTMTInst.Psp, spanVecs]

omit [Fact I.field.p.Prime] in
theorem zero_cocycle (ρ : (i : ℕ) → (qInst I).H →* Matrix (Fin ((qInst I).d i))
    (Fin ((qInst I).d i)) (ZMod (qInst I).field.p)) :
    (qInst I).CocycleOK (decFp (qInst I).field.p) ρ (fun _ => 0) := by
  refine ⟨fun _ => Submodule.zero_mem _, fun _ _ => by simp, fun j _ _ _ => ?_⟩
  have : decVec (decFp (qInst I).field.p) (qInst I).D (((qInst I).c).getD j []) = 0 := by
    funext k; simp [decVec, decFp]
  rw [this, sub_zero]
  exact Submodule.zero_mem _

theorem wf_vecL (X : FMat) : WellFormedVec I.field.p 1 (qInst I).D (vecL I.field.p (iA I) X) := by
  refine ⟨by simp [vecL, qD], fun e he => ?_⟩
  simp only [vecL, List.mem_map, List.mem_range] at he
  obtain ⟨k, -, rfl⟩ := he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact md_lt _⟩

include hv in
/-- **`qInst` is an instance of `def:QTMT-deg2`.** -/
theorem qInst_valid : (qInst I).ValidFp 2 := by
  refine ⟨hv.field.prime, rfl, ?_⟩
  refine
    { perms := gensJ_ok hv
      reps_len := by show (repsJ I).length = (gensJ I).length; rw [repsJ_length, gensJ_length]
      reps_wf := ?_
      rep := ⟨rho0 hv, rho0_repOK hv⟩
      factors := by
        intro c hc f hf
        simp only [shapeJ, List.mem_singleton] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp
      degree := by simp [shapeJ, TensorShape.degree]
      vecs_wf := ?_
      P_le_N := by rw [qP_bot]; exact bot_le
      invariant := fun ρ _ h => ⟨by rw [qN_top]; exact le_top, by rw [qP_bot]; simp⟩
      cocycle := fun ρ _ => ⟨fun _ => 0, zero_cocycle ρ⟩
      x_mem := by rw [qN_top]; trivial
      y_mem := by rw [qN_top]; trivial
      budget := ?_ }
  · intro r hr
    simp only [repsJ, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨s, -, rfl⟩ | ⟨t, -, rfl⟩
    · refine ⟨rfl, fun i hi => ?_⟩
      rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact wf_eMat hv s
      · exact wf_idMatP (I := I)
    · refine ⟨rfl, fun i hi => ?_⟩
      rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact wf_idMatP (I := I)
      · exact wf_eMat hv t
  · intro v hv'
    simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hv'
    rcases hv' with hv' | rfl | rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv'
      refine ⟨by simp [unitV, qD], fun e he => ?_⟩
      simp only [unitV, List.mem_map, List.mem_range] at he
      obtain ⟨i, -, rfl⟩ := he
      have hp := hv.field.prime.two_le
      refine ⟨rfl, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]
      show _ < I.field.p
      split_ifs <;> omega
    · exact wf_vecL (I := I) _
    · exact wf_vecL (I := I) _
  · show I.field.p ^ ((([0, 1] : List ℕ).length - 1) * [iA I, iA I].sum) ≤ I.budget
    have := iBudget hv
    simpa [two_mul] using this

end Valid

end GroupIso.W4DMisc
