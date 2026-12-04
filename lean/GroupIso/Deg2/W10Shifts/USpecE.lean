import GroupIso.Deg2.W10Shifts.USpecD

/-!
# The affine target of the `ℓ`-values: the matrix `P`

* `annihilator`: for a list `us` of vectors, a basis `P` of the vectors orthogonal to `us`
  (`FpLA.kernel`) has kernel the span of `us`;
* `psiBlock`: the rows `psiS'` of an `I_0` summand act on `w` as `ℓ` on the first copy plus the
  corner on the second copy;
* `pL_spec`: `P X = 0` exactly when `X = Psi u` for a flattened vector `u` with
  `unflat u ∈ C ∩ condDen`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

/-! ### Vectors as lists and the annihilator -/

section Annihilator

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

/-- A vector over `F_p` as a list. -/
def vecL {n : ℕ} (u : Fin n → ZMod p) : FVec := List.ofFn fun i => [(u i).val]

theorem decVec_vecL {n : ℕ} (u : Fin n → ZMod p) : (V[n] (vecL u)) = u := by
  funext i
  simp only [decVec, vecL]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, decFp_singleton,
    ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
theorem decMat_row (A : FMat) (n m : ℕ) (i : Fin n) :
    (M[n, m] A) i = V[m] (A.getD i []) := rfl

/-- **The annihilator of the annihilator**: `P X = 0` exactly when `X` is in the span of `us`. -/
theorem annihilator (us : List FVec) (m : ℕ) (X : Fin m → ZMod p) :
    (M[(FpLA.kernel p us.length m us).length, m] (FpLA.kernel p us.length m us)) *ᵥ X = 0 ↔
      X ∈ Submodule.span (ZMod p) (Set.range fun i : Fin us.length => V[m] us[i]) := by
  set K := FpLA.kernel p us.length m us with hK
  set A := M[us.length, m] us with hA
  set B := M[K.length, m] K with hB
  set W := Submodule.span (ZMod p) (Set.range fun i : Fin us.length => V[m] us[i]) with hW
  have hrowA : ∀ i : Fin us.length, A i = V[m] us[i] := fun i => by
    rw [hA, decMat_row, List.getD_eq_getElem _ _ i.2]
    rfl
  have hrowB : ∀ k : Fin K.length, B k = V[m] K[k] := fun k => by
    rw [hB, decMat_row, List.getD_eq_getElem _ _ k.2]
    rfl
  have hker : LinearMap.ker A.mulVecLin =
      Submodule.span (ZMod p) (Set.range fun k : Fin K.length => V[m] K[k]) := by
    rw [hA, ← FpLA.kernel_span]
    simp only [spanVecs]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, List.getElem_mem k.2, rfl⟩
  have hli := FpLA.kernel_linearIndependent (p := p) us.length m us
  have hWB : W ≤ LinearMap.ker B.mulVecLin := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext k
    have hk : (V[m] K[k]) ∈ LinearMap.ker A.mulVecLin := by
      rw [hker]; exact Submodule.subset_span ⟨k, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk
    have := congrFun hk i
    simp only [mulVec, Pi.zero_apply] at this ⊢
    rw [hrowB, ← hrowA, dotProduct_comm]
    exact this
  have hdimK : K.length = Module.finrank (ZMod p) (LinearMap.ker A.mulVecLin) := by
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrankA : Module.finrank (ZMod p) (LinearMap.range A.mulVecLin) =
      Module.finrank (ZMod p) W := by
    rw [← Matrix.rank, Matrix.rank_eq_finrank_span_row, hW]
    have : Set.range A.row = Set.range (fun i : Fin us.length => V[m] us[i]) := by
      congr 1; funext i; exact hrowA i
    rw [this]
  have hrankB : Module.finrank (ZMod p) (LinearMap.range B.mulVecLin) = K.length := by
    rw [← Matrix.rank, Matrix.rank_eq_finrank_span_row]
    have : Set.range B.row = Set.range (fun k : Fin K.length => V[m] K[k]) := by
      congr 1; funext k; exact hrowB k
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  rw [Module.finrank_fin_fun] at hrnA hrnB
  have hEq : W = LinearMap.ker B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hWB (by omega)
  rw [hEq, LinearMap.mem_ker, Matrix.mulVecLin_apply]

end Annihilator

/-! ### The rows of `Psi` -/

section Psi

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v
local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A

theorem dotP_vecAddP {n : ℕ} (r₁ r₂ v : FVec) :
    ((dotP R.p n (vecAddP R.p n r₁ r₂) v : ℕ) : ZMod R.p) =
      ((dotP R.p n r₁ v : ℕ) : ZMod R.p) + ((dotP R.p n r₂ v : ℕ) : ZMod R.p) := by
  rw [cast_dotP, cast_dotP, cast_dotP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [vel, vecAddP]
  rw [getD_map_range _ _ l.2]
  simp only [List.headD_cons, cast_md, Nat.cast_add, add_mul]

omit hR in
theorem length_psiRows (summ : List SumPres) : (psiRows R.p summ).length = mBL summ := by
  simp [psiRows, psiS', mBL, sumN_eq, List.length_flatMap]

theorem decVec_mapDot' (A : FMat) {n : ℕ} (hA : A.length = n) (m : ℕ) (v : FVec) :
    (V[n] (A.map fun row => [dotP R.p m row v])) = (M[n, m] A) *ᵥ (V[m] v) := by
  subst hA
  exact decVec_mapDot A m v

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- **The rows of `Psi` of an `I_0` summand**: `ℓ` of the first copy plus the corner of the second
copy, in the coordinates `ιS`. -/
theorem psiBlock (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (j : Fin M.s)
    (hab : (M.S j).a = (M.S j).b) (w : FVec) :
    (V[degL (M.S j)] ((psiS' R.p M.summands j).map fun row =>
      [dotP R.p (mdimS M.summands) row w])) =
      ιS (M.S j) (hfield j).1 R.p (ellMat (M.S j).formMat (sqC hab (M.unflat (V[M.dim] w) j).1) +
        corner (M.S j).formMat (sqC hab (M.unflat (V[M.dim] w) j).2)) := by
  have e1 : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2
  have hle := W5Cl.off_add_size_le M j
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  have hmd : mdimS M.summands = M.dim := W6Cl.mdimS_eq M
  have key : M.off j + 2 * mS (M.S j) ≤ M.dim := by
    have := hle; rw [hsz] at this; exact this
  rw [W5Cl.unflat_fst (R := R), unflat_snd (R := R), ιS_add _ _ (hfield j).2,
    ← ellL_dec _ (hfield j).1 (hfield j).2 hab, ← j00L_dec _ (hfield j).1 (hfield j).2 hab]
  funext t
  simp only [psiS', e1, W5Cl.offM_eq, hmd, decVec, Pi.add_apply]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_map, List.getElem_range,
    decFp_singleton, dotP_vecAddP, dotP_padRow (by omega), dotP_padRow (by omega), cast_dotP,
    cast_dotP]
  simp only [mulVec, dotProduct, decMat]
  rfl

/-- **The relations of `C`**, as `F_p`-combinations of the listed relations. -/
theorem mem_relSub_iff (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (c : M.Amb) :
    c ∈ M.relSub R.p ↔ ∃ η : Fin M.rel.length → ZMod R.p,
      c = M.unflat (∑ t, η t • V[M.dim] M.rel[t]) := by
  have hP : ∀ j, (M.S j).field.p = R.p := fun j => (hfield j).2
  let U : (Fin M.dim → ZMod R.p) →+ M.Amb :=
    { toFun := M.unflat
      map_zero' := by
        have := W6Cl.unflat_add' M hP (0 : Fin M.dim → ZMod R.p) 0
        rw [add_zero] at this
        exact left_eq_add.mp this
      map_add' := W6Cl.unflat_add' M hP }
  have hU : ∀ v, U v = M.unflat v := fun _ => rfl
  have hsm : ∀ (a : ZMod R.p) (v : Fin M.dim → ZMod R.p), U (a • v) = a.val • U v := by
    intro a v
    rw [← map_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul (ZMod R.p), ZMod.natCast_zmod_val]
  constructor
  · intro hc
    induction hc using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hr
      refine ⟨Pi.single ⟨t, ht⟩ 1, ?_⟩
      rw [Finset.sum_eq_single ⟨t, ht⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
        (by simp), Pi.single_eq_same, one_smul]
      rfl
    | zero => exact ⟨0, by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        ← hU, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨η₁, rfl⟩ := hx
      obtain ⟨η₂, rfl⟩ := hy
      refine ⟨η₁ + η₂, ?_⟩
      simp only [← hU, ← map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    | neg x _ hx =>
      obtain ⟨η, rfl⟩ := hx
      refine ⟨-η, ?_⟩
      simp only [← hU, ← map_neg, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  · rintro ⟨η, rfl⟩
    rw [← hU, map_sum]
    refine AddSubgroup.sum_mem _ fun t _ => ?_
    rw [hsm]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure
      (show M.unflat (V[M.dim] M.rel[t]) ∈ {A | ∃ r ∈ M.rel, M.unflat (V[M.dim] r) = A} from
        ⟨_, List.getElem_mem t.2, rfl⟩)) _

omit [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
/-- The system `sysL` acts on the coefficients `η` as the rows `phiRows` on `Σ_t η_t r_t`. -/
theorem sysL_mulVec (η : Fin M.rel.length → ZMod R.p) :
    (M[(sysL R.p M.summands M.rel).length, M.rel.length] (sysL R.p M.summands M.rel)) *ᵥ η = 0 ↔
      ∀ row ∈ phiRows M.summands, ∑ k : Fin (mdimS M.summands), decFp R.p (row.getD k []) *
        (∑ t, η t • V[mdimS M.summands] M.rel[t]) k = 0 := by
  rw [mulVec_eq_zero_iff]
  simp only [sysL, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun row _ => ?_
  rw [iff_iff_eq]
  congr 1
  calc ∑ t : Fin M.rel.length, decFp R.p ((M.rel.map fun r =>
        [dotP R.p (mdimS M.summands) row r]).getD t []) * η t
      = ∑ t : Fin M.rel.length, (∑ k : Fin (mdimS M.summands),
          (vel row k : ZMod R.p) * vel M.rel[t] k) * η t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, decFp_singleton, cast_dotP]
        rfl
    _ = ∑ k : Fin (mdimS M.summands), (vel row k : ZMod R.p) *
          ∑ t : Fin M.rel.length, η t * vel M.rel[t] k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rfl

/-- **The matrix `P`**: `P X = 0` exactly when `X` is the tuple of
`ℓ`-values `Psi` of a flattened vector `w` with `unflat w ∈ C ∩ condDen`. -/
theorem pL_spec (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hk : ∀ j, (M.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b)
    (hJ : ∀ j, 4 ≤ (M.S j).kind → IsUnit (M.S j).formMat.det)
    (X : Fin (mBL M.summands) → ZMod R.p) :
    (M[(pL R.p M.summands M.rel).length, mBL M.summands] (pL R.p M.summands M.rel)) *ᵥ X = 0 ↔
      ∃ w : FVec, M.unflat (V[M.dim] w) ∈ M.relSub R.p ⊓ condDen M ∧
        X = V[mBL M.summands] ((psiRows R.p M.summands).map fun row =>
          [dotP R.p (mdimS M.summands) row w]) := by
  have hmd : mdimS M.summands = M.dim := W6Cl.mdimS_eq M
  rw [hmd]
  set Ψ := M[mBL M.summands, M.dim] (psiRows R.p M.summands) with hΨ
  let Rl : (Fin M.rel.length → ZMod R.p) →ₗ[ZMod R.p] (Fin M.dim → ZMod R.p) :=
    { toFun := fun η => ∑ t, η t • V[M.dim] M.rel[t]
      map_add' := fun η η' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c η => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum] }
  have hRl : ∀ η, Rl η = ∑ t, η t • V[M.dim] M.rel[t] := fun _ => rfl
  set Sys := M[(sysL R.p M.summands M.rel).length, M.rel.length] (sysL R.p M.summands M.rel)
    with hSys
  have hpsi : ∀ w : FVec, (V[mBL M.summands] ((psiRows R.p M.summands).map fun row =>
      [dotP R.p M.dim row w])) = Ψ *ᵥ (V[M.dim] w) :=
    fun w => decVec_mapDot' _ (length_psiRows _) M.dim w
  -- the span of the images
  have hspan : Submodule.span (ZMod R.p) (Set.range fun i : Fin (usL R.p M.summands M.rel).length =>
      V[mBL M.summands] (usL R.p M.summands M.rel)[i]) =
      Submodule.map (Ψ.mulVecLin ∘ₗ Rl) (LinearMap.ker Sys.mulVecLin) := by
    rw [← FpLA.setOf_mem_eq_range, hSys, ← FpLA.kernel_span, spanVecs, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_comp, Function.comp_apply,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [usL, csL, List.map_map, List.mem_map, Function.comp_apply, hmd] at hu
      obtain ⟨κ, hκ, rfl⟩ := hu
      refine ⟨V[M.rel.length] κ, ⟨κ, hκ, rfl⟩, ?_⟩
      rw [hpsi, combo_dec]
      rfl
    · rintro ⟨_, ⟨κ, hκ, rfl⟩, rfl⟩
      refine ⟨(psiRows R.p M.summands).map fun row => [dotP R.p M.dim row
        (combo R.p M.dim κ M.rel)], ?_, ?_⟩
      · simp only [usL, csL, List.map_map, List.mem_map, Function.comp_apply, hmd]
        exact ⟨κ, hκ, rfl⟩
      · rw [hpsi, combo_dec]
        rfl
  have hsys : ∀ η, η ∈ LinearMap.ker Sys.mulVecLin ↔ ∀ row ∈ phiRows M.summands,
      ∑ k : Fin M.dim, decFp R.p (row.getD k []) * Rl η k = 0 := by
    intro η
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hSys, sysL_mulVec, hmd]
    exact Iff.rfl
  have hphi := phiRows_iff M hfield hp2 hk hab hJ
  rw [hmd] at hphi
  have hdot : ∀ (row w : FVec), ((dotP R.p M.dim row w : ℕ) : ZMod R.p) =
      ∑ k : Fin M.dim, decFp R.p (row.getD k []) * (V[M.dim] w) k := by
    intro row w
    rw [cast_dotP]
    rfl
  rw [pL, annihilator, hspan, Submodule.mem_map]
  constructor
  · rintro ⟨η, hη, rfl⟩
    refine ⟨vecL (Rl η), AddSubgroup.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [mem_relSub_iff M hfield, decVec_vecL]
      exact ⟨η, rfl⟩
    · rw [← hphi]
      intro row hrow
      rw [hdot, decVec_vecL]
      exact (hsys η).1 hη row hrow
    · rw [hpsi, decVec_vecL]
      rfl
  · rintro ⟨w, hwCD, rfl⟩
    obtain ⟨hwC, hwD⟩ := AddSubgroup.mem_inf.1 hwCD
    obtain ⟨η, hη⟩ := (mem_relSub_iff M hfield _).1 hwC
    have hVw : (V[M.dim] w) = Rl η :=
      W6Cl.unflat_injective M (fun j => (hfield j).1) (fun j => (hfield j).2) rfl hη
    refine ⟨η, (hsys η).2 fun row hrow => ?_, ?_⟩
    · rw [← hVw, ← hdot]
      exact (hphi w).2 hwD row hrow
    · show Ψ *ᵥ Rl η = _
      rw [hpsi, hVw]

end Psi

end

end GroupIso.W10Shifts
