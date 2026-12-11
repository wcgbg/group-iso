import GroupIso.ThreeTensor.Alg4.LowDefs
import GroupIso.ThreeTensor.Alg4.LowBlock

/-!
# The algebra of `W₂ ⊕ Z` in `cubic:low-presentation`: "Compute the simultaneous enveloping algebra on `W₂ ⊕ M` by matrix-span
closure." For a valid `HeadInst` `y`, representations `ρ` of `Ĥ` on the argument spaces and `ρN`
on the natural modules:

* `phi`: the representation `g ↦ diag(ρ_{W₂}(g), L_g)` of `Ĥ` on `W₂ ⊕ Z`;
* `decMat_genBlock`: the listed generator matrices `lowGens` decode to `phi` of the generators;
* `algSp`: the span of the computed basis `envBasis (lowGens …)`; it contains `1`
  (`one_mem_algSp`), is stable under left multiplication by every `phi g` (`phi_mul_mem_algSp`),
  and each of its elements is `Σ_g c_g phi g` for some `c ∈ F_p Ĥ` (`exists_gsum_of_mem_algSp`).
-/

namespace GroupIso.ThreeTensor.Alg4

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.ThreeTensor.Alg2 GroupIso.ThreeTensor.Alg3 Matrix

/-! ### Arithmetic -/

section Arith

variable {p : ℕ} [Fact p.Prime]

/-- The block-diagonal matrix decodes to `blockSum`. -/
theorem decMat_blockP (a b : ℕ) (X Y : FMat) :
    decMat (decFp p) (a + b) (a + b) (blockP p a b X Y) =
      blockSum (decMat (decFp p) a a X) (decMat (decFp p) b b Y) := by
  refine matrix_eq_of_mv fun i j => ?_
  rw [mv_blockSum]
  by_cases h : i < a + b ∧ j < a + b
  · rw [mv, dite_eq_left h]
    simp only [decMat, blockP]
    rw [getD_map_range _ _ h.1, getD_map_range _ _ h.2, decFp_singleton]
    by_cases hi : i < a <;> by_cases hj : j < a
    · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left hi, ite_eq_left hj, cast_md, mv,
        dite_eq_left (And.intro hi hj)]
      rfl
    · rw [ite_eq_left hi, ite_eq_right hj, ite_eq_left hi, ite_eq_right hj, Nat.cast_zero]
    · rw [ite_eq_right hi, ite_eq_left hj, ite_eq_right hi, ite_eq_left hj, Nat.cast_zero]
    · rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right hi, ite_eq_right hj, cast_md, mv,
        dite_eq_left (And.intro (by omega : i - a < b) (by omega : j - a < b))]
      rfl
  · rw [mv, dite_eq_right h]
    rcases not_and_or.1 h with h' | h'
    · rw [ite_eq_right (by omega : ¬ i < a)]
      split_ifs
      · rfl
      · exact (mv_of_le_left _ _ (by omega)).symm
    · split_ifs
      · exact (mv_of_le_right _ _ (by omega)).symm
      · rfl
      · rfl
      · exact (mv_of_le_right _ _ (by omega)).symm

/-- The listed matrices of a generator and their inverses (`rdGen`) are those of any
representation with the listed values on the generators. -/
theorem facOK_rdGen {m : ℕ} {gens : List (List ℕ)} {dims : List ℕ} {reps : List (List FMat)}
    (hlen : reps.length = gens.length)
    {ρ : (k : ℕ) → genGroup m gens →* Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}
    (hρ : ∀ k < dims.length, HomOnGens gens
      (reps.map fun r => decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (r.getD k [])) (ρ k))
    {j : ℕ} (hj : j < gens.length) {σ : Equiv.Perm (Fin m)} (hσ : PermRep m gens[j] σ) :
    FacOK p dims (rdGen p dims reps j).1 (rdGen p dims reps j).2
      (fun k => ρ k ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) := by
  set x : genGroup m gens := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
  have hjr : j < reps.length := hlen ▸ hj
  have hmat : ∀ k < dims.length, decMat (decFp p) (dims.getD k 0) (dims.getD k 0)
      (genMatQ p dims reps j k) = ρ k x := by
    intro k hk
    rw [hρ k hk j hj σ hσ]
    change decMat (decFp p) (dims.getD k 0) (dims.getD k 0)
      (normMatP p (dims.getD k 0) ((reps.getD j []).getD k [])) = _
    rw [decMat_normMatP, List.getD_eq_getElem (reps.map _) 1 (by simpa using hjr),
      List.getElem_map, List.getD_eq_getElem reps [] hjr]
  intro k
  by_cases hk : k < dims.length
  · have e1 : (rdGen p dims reps j).1.getD k [] = genMatQ p dims reps j k := by
      simp only [rdGen]; exact getD_map_range _ _ hk
    have e2 : (rdGen p dims reps j).2.getD k [] =
        matInvP p (dims.getD k 0) (genMatQ p dims reps j k) := by
      simp only [rdGen]; exact getD_map_range _ _ hk
    rw [e1, e2]
    refine ⟨hmat k hk, ?_⟩
    rw [decMat_matInvP (dims.getD k 0) (genMatQ p dims reps j k) (B := ρ k x⁻¹)
      (by rw [hmat k hk, ← map_mul, mul_inv_cancel, map_one]), hmat k hk]
  · exact facOK_zero' hk _

end Arith

/-! ### The representation on `W₂ ⊕ Z` -/

/-- `W₂`, as a tensor shape on the natural modules of `y`. -/
abbrev W2 (y : HeadInst) : TensorShape := shOfT (w2T y.natDims.length)

/-- `dim W₂`. -/
abbrev sW (y : HeadInst) : ℕ := shapeDim y.nd (W2 y)

theorem sW_eq (y : HeadInst) : sW y = w2Dim y.natDims := shapeDim_w2_eq y.natDims

section Sem

variable {y : HeadInst} (hy : y.Valid)

/-- **The representation `g ↦ diag(ρ_{W₂}(g), L_g)` of `Ĥ` on `W₂ ⊕ Z`.** -/
noncomputable def phi (hy : y.Valid)
    (ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p))
    (ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)) :
    y.base.H →* Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p) where
  toFun g := blockSum (shapeMat y.p y.nd (fun k => ρN k g) (W2 y)) (y.base.L ρ g)
  map_one' := by
    have : Fact y.p.Prime := ⟨hy.base.1⟩
    simp only [map_one]
    rw [shapeMat_one, L_one hy.base, blockSum_one]
  map_mul' g h := by
    have : Fact y.p.Prime := ⟨hy.base.1⟩
    simp only [map_mul]
    rw [shapeMat_mul, L_mul hy.base, blockSum_mul]

variable {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
  {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}

theorem phi_apply (g : y.base.H) :
    phi hy ρ ρN g = blockSum (shapeMat y.p y.nd (fun k => ρN k g) (W2 y)) (y.base.L ρ g) := rfl

variable (hρ : y.base.RepOK (decFp y.p) ρ) (hρN : y.NatRepOK ρN)

include hρ hρN in
/-- **The listed generator matrices decode to `phi` of the generators.** -/
theorem decMat_genBlock {j : ℕ} (hj : j < y.base.gens.length) {σ : Equiv.Perm (Fin y.base.m)}
    (hσ : PermRep y.base.m y.base.gens[j] σ) :
    decMat (decFp y.p) (sW y + y.base.D) (sW y + y.base.D) (genBlock y (sW y) y.base.D j) =
      phi hy ρ ρN ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  rw [genBlock, decMat_blockP, phi_apply]
  have hfacN : FacOK y.p y.natDims (rdGen y.p y.natDims y.natReps j).1
      (rdGen y.p y.natDims y.natReps j).2
      (fun k => ρN k ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) :=
    facOK_rdGen (ρ := ρN) hy.natReps_len (fun k hk => hρN k hk) hj hσ
  have hX := decMat_tensorMatP_untw hfacN (W2 y)
  rw [shapeT_shOfT, untwistT_w2T] at hX
  have hfac : FacOK y.base.field.p y.base.dims (rdGen y.p y.base.dims y.base.reps j).1
      (rdGen y.p y.base.dims y.base.reps j).2
      (fun k => ρ k ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) :=
    facOK_rdGen (ρ := ρ) hy.base.2.2.reps_len (fun k hk => hρ k hk) hj hσ
  have hY := decMat_lMat hy.base hfac
  rw [hY]
  exact congrArg (fun A => blockSum A _) hX

/-- The decoded generator matrices on `W₂ ⊕ Z`. -/
def genSet (y : HeadInst) :
    Set (Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)) :=
  {x | ∃ G ∈ lowGens y (sW y) y.base.D, decMat (decFp y.p) (sW y + y.base.D) (sW y + y.base.D) G = x}

include hρ hρN in
theorem genSet_subset_range : genSet y ⊆ Set.range (phi hy ρ ρN) := by
  rintro x ⟨G, hG, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hG
  have hj' := List.mem_range.1 hj
  obtain ⟨σ, hσ⟩ := hy.base.2.2.perms _ (List.getElem_mem hj')
  exact ⟨_, (decMat_genBlock hy hρ hρN hj' hσ).symm⟩

include hρ hρN in
/-- **`phi g` lies in the algebra generated by the listed generator matrices.** -/
theorem phi_mem_adjoin (g : y.base.H) :
    phi hy ρ ρN g ∈ Algebra.adjoin (ZMod y.p) (genSet y) := by
  obtain ⟨σ, hσ⟩ := g
  induction hσ using Subgroup.closure_induction with
  | mem σ hσ =>
    obtain ⟨l, hl, hσl⟩ := hσ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    refine Algebra.subset_adjoin ⟨genBlock y (sW y) y.base.D j,
      List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, ?_⟩
    exact decMat_genBlock hy hρ hρN hj hσl
  | one =>
    rw [show (⟨1, _⟩ : y.base.H) = 1 from rfl, map_one]
    exact Subalgebra.one_mem _
  | mul σ τ hσ hτ ihσ ihτ =>
    rw [show (⟨σ * τ, _⟩ : y.base.H) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ from rfl, map_mul]
    exact Subalgebra.mul_mem _ ihσ ihτ
  | inv σ hσ ih =>
    set x : y.base.H := ⟨σ, hσ⟩
    have e : (⟨σ⁻¹, y.base.H.inv_mem hσ⟩ : y.base.H) = x ^ (orderOf x - 1) := by
      rw [show (⟨σ⁻¹, y.base.H.inv_mem hσ⟩ : y.base.H) = x⁻¹ from rfl]
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rw [e, map_pow]
    exact Subalgebra.pow_mem _ ih _

include hρ hρN in
theorem adjoin_le_span :
    Subalgebra.toSubmodule (Algebra.adjoin (ZMod y.p) (genSet y)) ≤
      Submodule.span (ZMod y.p) (Set.range (phi hy ρ ρN)) := by
  rw [Algebra.adjoin_eq_span]
  refine Submodule.span_mono fun x hx => ?_
  have h : Submonoid.closure (genSet y) ≤ MonoidHom.mrange (phi hy ρ ρN) :=
    Submonoid.closure_le.2 fun z hz => by
      obtain ⟨g, hg⟩ := genSet_subset_range hy hρ hρN hz
      exact ⟨g, hg⟩
  obtain ⟨g, rfl⟩ := h hx
  exact ⟨g, rfl⟩

/-- The span of the computed basis of the algebra generated by the generator matrices. -/
def algSp (y : HeadInst) :
    Submodule (ZMod y.p) (Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)) :=
  spanM y.p (sW y + y.base.D) (envBasis y.p (sW y + y.base.D) (lowGens y (sW y) y.base.D))

include hy in
theorem algSp_eq : algSp y = Subalgebra.toSubmodule (Algebra.adjoin (ZMod y.p) (genSet y)) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  exact span_envBasis _

include hy in
theorem one_mem_algSp : (1 : Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)) ∈
    algSp y := by
  rw [algSp_eq hy]
  exact Subalgebra.one_mem _

include hρ hρN in
/-- **The algebra is stable under left multiplication by `phi g`.** -/
theorem phi_mul_mem_algSp (g : y.base.H)
    {b : Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)} (hb : b ∈ algSp y) :
    phi hy ρ ρN g * b ∈ algSp y := by
  rw [algSp_eq hy] at hb ⊢
  exact Subalgebra.mul_mem _ (phi_mem_adjoin hy hρ hρN g) hb

include hρ hρN in
/-- **Every element of the algebra is `Σ_g c_g phi g`** for an element `c` of the group
algebra. -/
theorem exists_gsum_of_mem_algSp
    {b : Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)} (hb : b ∈ algSp y) :
    ∃ c : y.base.H →₀ ZMod y.p, b = gsum c (phi hy ρ ρN) := by
  rw [algSp_eq hy] at hb
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (adjoin_le_span hy hρ hρN hb)
  exact ⟨c, hc.symm⟩

end Sem

end GroupIso.ThreeTensor.Alg4
